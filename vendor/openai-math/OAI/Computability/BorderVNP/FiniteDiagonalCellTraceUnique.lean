-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.CellPrivateTranslateScale
import OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
import OAI.Computability.BorderVNP.CellPacketPhysical
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.BranchIncidenceCount
import OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.VPVNP.RAMTapeWordSimple

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTraceAssignment.lean
section

/-! # Private assignments in the native cell-checker trace

Private wire guesses form a fixed-length prefix of the consumed choice tape.
External bits are deterministic and consume no choice. After fixing the prefix,
the signed sum of the remaining checker leaves is precisely the sparse
directory entry at that wire assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Compact

open VPVNP RAMTape BurstRAM RoutingISA RoutingISA.CompactMachine
open CellMacro CellMacro.Generator CellSparse
open private deterministic_run guess_decode setValues from OAI.Computability.BorderVNP.CellBytecode

/-- All successfully consumed bytecode tapes, with the Boolean terminal sign. -/
def instructionTraces (ops : List Op) (f : Flags) (v : List Bool) :=
  FieldReplay.leaves code CellMacro.negative (budget ops) (f,.fetch) (bank (stream ops) v [])

/-- A nonbranching opcode changes the flags and value stack without consuming a choice. -/
theorem deterministic (o : Op) (ho : o ≠ .guess) (ops : List Op) (f : Flags) (v : List Bool) :
    instructionTraces (o::ops) f v =
      instructionTraces ops (o.effect f v false).1 (o.effect f v false).2 := by
  obtain ⟨d,hd,run⟩ := deterministic_run o ho f (stream ops) v
  have h : budget ops ≤ budget (o::ops) - d := by simp [budget] at *; omega
  change FieldReplay.leaves code CellMacro.negative (budget (o::ops)) (f,.fetch)
    (bank (o.bits ++ stream ops) v []) = _
  rw [show budget (o::ops) = (budget (o::ops)-d)+d by simp [budget] at *; omega,FieldSelect.leaves_segment run]
  exact stableLeaves _ _ (CellMacro.execute ops _ _ _ le_rfl).1 h

private theorem literalPrefix (bits : List Bool) (ops : List Op) (f : Flags) (v : List Bool) :
    instructionTraces (bits.map Op.literal ++ ops) f v = instructionTraces ops f (bits.reverse ++ v) := by
  induction bits generalizing v with
  | nil => rfl
  | cons b bits ih =>
    rw [List.map_cons,List.cons_append,deterministic (.literal b) (by intro h; cases h)]
    simpa [Op.effect] using ih (b::v)

/-- A genuine guess consumes one leading bit and pushes precisely that bit. -/
theorem guess (ops : List Op) (f : Flags) (v : List Bool) (bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces (.guess::ops) f v ↔
      ∃ b tail, bs = b::tail ∧ (tail,sg) ∈ instructionTraces ops f (b::v) := by
  let n := budget ops
  have h : budget (.guess::ops) = (n+1+1)+2 := by simp [n,budget,Op.ticks]; omega
  change (bs,sg) ∈ FieldReplay.leaves code CellMacro.negative _ (f,.fetch)
    (bank (Op.guess.bits ++ stream ops) v []) ↔ _
  rw [h,FieldSelect.leaves_segment (guess_decode f (stream ops) v)]
  rw [FieldReplay.mem_choose_iff _ _ _ _ _ _ _ (show code (f,.choose) = _ from rfl)]
  simp only [FieldReplay.leaves,code,setValues]
  cases bs with
  | nil => simp
  | cons b bs => cases b <;> simp [instructionTraces,n,bank]

/-- The first bits in chronological order are exactly the private wire bits in
reverse address order. Every remaining bit belongs to the sparse validator. -/
theorem guess_prefix (k : ℕ) (ops : List Op) (f : Flags) (v bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces (List.replicate k .guess ++ ops) f v ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ instructionTraces ops f ((bs.take k).reverse ++ v) := by
  induction k generalizing v bs with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,guess]
    cases bs with
    | nil => simp
    | cons b bs => simp [ih,List.reverse_cons,List.append_assoc]

/-- The directory's traces conditioned on one particular wire assignment.
Its temporary guesses are still ordinary native choice tapes. -/
def assignmentTails (D : Directory) (e : List ℕ) (wires external : List Bool) :=
  instructionTraces (D.checkAssignment.expand e) ⟨true,false⟩ (wires ++ external)

private theorem program_eq (D : Directory) (k : ℕ) (e : List ℕ) :
    (D.program k).expand e = List.replicate k .guess ++ D.checkAssignment.expand e := by
  simp [Directory.program,Stmt.expand,NatExpr.eval,List.flatMap_def,List.map_const']

/-- Decode the true private-wire assignment and the exact remaining choice
tape from a successful trace of the fully seeded directory. -/
theorem directory_prefix (D : Directory) (k : ℕ) (external : List Bool) (e : List ℕ)
    (bs : List Bool) (sg : Bool) :
    (bs,sg) ∈ instructionTraces ((withExternal external (D.program k)).expand e) ⟨true,false⟩ [] ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ assignmentTails D e (bs.take k).reverse external := by
  rw [withExternal,expand_push,literalPrefix,List.reverse_reverse,List.append_nil,program_eq,guess_prefix]
  rfl

/-- Every returning native tape in the physical checker has the advertised
wire prefix and exactly one chronological residual tape. The converse
constructs a true private call trace for every such residual tape. -/
theorem native_assignment_iff {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (D : Directory) (k : ℕ) (external : List Bool) (e : List ℕ) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] [])
      (io [] [] (stream ((withExternal external (D.program k)).expand e)).reverse))
    (time : let ops := (withExternal external (D.program k)).expand e
      2*(3*((CompactFrame.pack w payload).length*w)+genCost+(2*(stream ops).length+1)+budget ops) ≤ n^25)
    (bs : List Bool) (sg : Bool) :
    (bs,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      k ≤ bs.length ∧ (bs.drop k,sg) ∈ assignmentTails D e (bs.take k).reverse external := by
  rw [packed_choices_iff gen n hw payload _ compiled time]
  exact directory_prefix D k external e bs sg

/-- A prescribed assignment and residual checker tape encode a unique full
native tape, including the order in which guessed wires are pushed onto the stack. -/
theorem native_assignment_encode {w : ℕ} (gen : Fragment IO) (n : ℕ) (hw : 0 < w)
    (payload : List Bool) (D : Directory) {k : ℕ} (external : List Bool) (e : List ℕ) {genCost : ℕ}
    (compiled : gen.Runs genCost (io payload [] [])
      (io [] [] (stream ((withExternal external (D.program k)).expand e)).reverse))
    (time : let ops := (withExternal external (D.program k)).expand e
      2*(3*((CompactFrame.pack w payload).length*w)+genCost+(2*(stream ops).length+1)+budget ops) ≤ n^25)
    (x : Fin k → Bool) (tail : List Bool) (sg : Bool) :
    ((List.ofFn x).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈ choices gen n (CompactFrame.pack w payload) ↔
      (tail,sg) ∈ assignmentTails D e (List.ofFn x) external := by
  rw [native_assignment_iff gen n hw payload D k external e compiled time]
  have hlen : (List.ofFn x).reverse.length = k := by simp
  have hd : ((List.ofFn x).reverse ++ tail).drop k = tail := by
    simpa only [hlen] using (List.drop_left (l₁ := (List.ofFn x).reverse) (l₂ := tail))
  have ht : ((List.ofFn x).reverse ++ tail).take k = (List.ofFn x).reverse := by
    simpa only [hlen] using (List.take_left (l₁ := (List.ofFn x).reverse) (l₂ := tail))
  simp [hd,ht]

/-- Native choices of the fixed typed directory translator and evaluator, with
the metadata parser, literal seeding and clock of the actual library slot. -/
theorem typed_native_assignment {w n : ℕ} (D : Directory) (k : ℕ) (external : List Bool)
    (width : 0 < w) (profile : D.ProfileWidths)
    (time : let payload := Packet.input D k external
      let ops := (withExternal external (D.program k)).expand []
      2*(3*((CompactFrame.pack w payload).length*w)+
        CompactPacket.generationCost 8 (Packet.bits D k) external (D.program k) (CellPrivate.translateClock D k)+
        (2*(stream ops).length+1)+budget ops) ≤ n^25)
    (x : Fin k → Bool) (tail : List Bool) (sg : Bool) :
    ((List.ofFn x).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
      choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k external)) ↔
      (tail,sg) ∈ assignmentTails D [] (List.ofFn x) external := by
  obtain ⟨t,ht,translation⟩ := CellPrivate.translate_run D k external profile
  obtain ⟨cost,hc,run⟩ := CompactPacket.driver_run CellPrivate.translate 8 3 (Packet.bits D k)
    external (D.program k) (D.program_fitsDepth k) translation
  apply native_assignment_encode _ n width _ D external [] run _ x tail sg
  dsimp only [Packet.input,CompactPacket.generationCost] at time hc ⊢
  omega

private theorem signedSum {K Q : Type} [DecidableEq K] (C : StackCode K Q) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) :
    (∑ p ∈ FieldReplay.leaves C neg t q s, TeamTape.haltWeight true p.2) = TeamStack.paths C neg t q s := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,FieldReplay.leaves]
  | succ t ih =>
    cases h : C q with
    | choose l r =>
      simp only [TeamStack.paths,FieldReplay.leaves,h,Finset.sum_disjUnion,Finset.sum_map]
      exact congrArg₂ (·+·) (ih l s) (ih r s)
    | halt a => cases a <;> simp [TeamStack.paths,FieldReplay.leaves,h,TeamTape.haltWeight]
    | _ => simp [TeamStack.paths,FieldReplay.leaves,h,ih]

/-- Summing actual residual native paths for one fixed wire assignment gives
its signed directory weight. Distinct wire assignments are separated before
any sum over the auxiliary checker choices. -/
theorem assignmentTails_sum (D : Directory) (e : List ℕ) (wires external : List Bool) :
    (∑ p ∈ assignmentTails D e wires external, TeamTape.haltWeight true p.2) =
      D.weight (lookup (wires ++ external)) := by
  rw [assignmentTails,instructionTraces,signedSum,(CellMacro.execute _ _ _ _ le_rfl).2,D.value_checkAssignment]
  simp [TeamTape.haltWeight]

end FiniteDiagonal.CellTrace.Compact

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTraceBurst.lean
section

/-! # A one-tape private field multiplier for the bit-major report burst

Each subtotal bit row visits the finite scalar table in order. A set bit multiplies
the current accumulator by the corresponding base. Between bit rows every base
is squared. The complete scan is finite control, including the accumulator ID.
The input is the ordinary terminated, padded compact RAM burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Burst

open VPVNP.RAMTape VPVNP.BurstRAM CellMacro.StackTape TeamPrivateTape RoutingISA

/-- Finite control of a framed, one-input-stack scanner. -/
inductive State (k f : ℕ) where
  | tag (next : Fin (k+1)) (powers : Fin k → Fin f) (acc : Fin f)
  | bit (next : Fin k) (powers : Fin k → Fin f) (acc : Fin f)
  | done (acc : Fin f)
  | reject
  deriving Fintype

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- The finite field IDs used by the scanner. -/
noncomputable abbrev idOf := Fintype.equivFin F

/-- Code scanning one framed subtotal bit at a time. Arithmetic takes place in the
finite transition table; no field operand is stored in an unbounded register. -/
noncomputable def code (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    StackCode (Fin 1) (State k (Fintype.card F))
  | .tag j powers acc =>
    if h : j.val < k then .pop 0 fun b => match b with
      | some true => .bit ⟨j.val,h⟩ powers acc
      | some false => .done acc
      | none => .reject
    else .goto (.tag 0 (fun i => idOf ((idOf.symm (powers i))^2)) acc)
  | .bit j powers acc => .pop 0 fun b => match b with
    | some set => .tag j.succ powers (if set then idOf (idOf.symm acc * idOf.symm (powers j)) else acc)
    | none => .reject
  | .done _ => .halt true
  | .reject => .halt false

/-- Field output attached to the one real successful terminal. -/
noncomputable def result : State k (Fintype.card F) → F
  | .done acc => idOf.symm acc
  | _ => 0

private abbrev store (xs : List Bool) : Stacks (Fin 1) := fun _ => xs

private theorem updateStore (xs ys : List Bool) : Function.update (store xs) 0 ys = store ys := by
  funext i
  exact Subsingleton.elim i 0 ▸ Function.update_self ..

private def framed (xs : List Bool) := xs.flatMap fun b => [true,b]

private theorem fieldFrame (xs tail : List Bool) :
    CompactFrame.frameBits xs ++ tail = framed xs ++ false :: tail := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa only [CompactFrame.frameBits,CellMacro.FieldDecoder.frame,List.cons_append,
      framed,List.flatMap_cons,List.cons_append,List.nil_append] using congrArg (true :: b :: ·) ih

private theorem readOne (j : Fin k) (v : Fin k → F) (acc : F) (b : Bool) (tail : List Bool) :
    StackRuns (code F k) 2 (.tag j.castSucc (fun i => idOf (v i)) (idOf acc)) (store (true :: b :: tail))
      (.tag j.succ (fun i => idOf (v i)) (idOf (acc * (if b then v j else 1)))) (store tail) := by
  refine .cons (.pop (by simp only [code,Fin.val_castSucc,dite_eq_left j.isLt]; rfl)) ?_
  simp only [store,List.head?_cons,List.tail_cons,updateStore]
  refine .cons (.pop rfl) ?_
  cases b <;> simp [List.head?_cons,List.tail_cons,Equiv.symm_apply_apply,updateStore,store]
  all_goals exact .nil ..

private theorem readPrefix (v : Fin k → F) (acc : F) (bits : Fin k → Bool) (j : ℕ) (hj : j ≤ k)
    (tail : List Bool) :
    StackRuns (code F k) (2*j) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (List.ofFn fun i : Fin j => bits (i.castLE hj)) ++ tail))
      (.tag ⟨j,by omega⟩ (fun i => idOf (v i)) (idOf (acc * ∏ i : Fin j, if bits (i.castLE hj) then v (i.castLE hj) else 1)))
      (store tail) := by
  induction j generalizing tail with
  | zero => simp [framed]; exact .nil ..
  | succ j ih =>
    let p : Fin k := ⟨j,by omega⟩
    have h := ih (by omega : j ≤ k) (true :: bits p :: tail)
    have := h.trans (readOne p v _ (bits p) tail)
    have hsmall (i : Fin j) : i.castSucc.castLE hj = i.castLE (by omega : j ≤ k) := rfl
    have hlast : (Fin.last j).castLE hj = p := rfl
    have hs : p.succ = (⟨j+1,by omega⟩ : Fin (k+1)) := rfl
    simpa only [List.ofFn_succ_last,framed,hsmall,hlast,hs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_assoc,List.cons_append,List.nil_append,Fin.prod_univ_castSucc,Nat.mul_succ,mul_assoc]
      using this

private theorem readRow (v : Fin k → F) (acc : F) (bits : Fin k → Bool) (tail : List Bool) :
    StackRuns (code F k) (2*k+1) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (List.ofFn bits) ++ tail))
      (.tag 0 (fun i => idOf ((v i)^2)) (idOf (acc * ∏ i, if bits i then v i else 1))) (store tail) := by
  let p := acc * ∏ i, if bits i then v i else 1
  have r := readPrefix v acc bits k (le_refl k) tail
  have last : StackRuns (code F k) 1 (.tag (Fin.last k) (fun i => idOf (v i)) (idOf p)) (store tail)
      (.tag 0 (fun i => idOf ((v i)^2)) (idOf p)) (store tail) :=
    .cons (.goto (by simp [code])) (.nil ..)
  exact r.trans last

/-- Bit-major report payload: every bit column visits all scalar IDs before the next column. -/
def payload {width : ℕ} (c : Fin width → Fin k → Bool) : List Bool :=
  (List.ofFn fun a => List.ofFn (c a)).flatten

private theorem readRows (v : Fin k → F) (acc : F) {width : ℕ} (c : Fin width → Fin k → Bool)
    (tail : List Bool) :
    StackRuns (code F k) ((2*k+1)*width) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (payload c) ++ tail))
      (.tag 0 (fun i => idOf ((v i)^(2^width))) (idOf (acc * ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i))))
      (store tail) := by
  induction width generalizing v acc with
  | zero => simp [payload,framed,FieldPowers.digits]; exact .nil ..
  | succ width ih =>
    let cv := fun i => if c 0 i then v i else 1
    have r := readRow v acc (c 0) (framed (payload (c ∘ Fin.succ)) ++ tail)
    have s := ih (fun i => (v i)^2) (acc * ∏ i, cv i) (c ∘ Fin.succ)
    have exp (i : Fin k) : (v i)^FieldPowers.digits (List.ofFn fun a => c a i) =
        cv i * ((v i)^2)^FieldPowers.digits (List.ofFn fun a : Fin width => c a.succ i) := by
      rw [List.ofFn_succ, FieldPowers.digits, pow_add, pow_mul]
      cases h : c 0 i <;> simp [cv,h]
    simp only [exp,Finset.prod_mul_distrib,← mul_assoc]
    simpa only [payload,List.ofFn_succ,List.flatten_cons,framed,List.flatMap_append,List.append_assoc,
      Function.comp_apply,pow_succ',pow_mul,Nat.mul_succ,Nat.add_comm] using r.trans s

/-- The finite table, input tape, symbol alphabet and initial scalar for the physical macro. -/
noncomputable def macroFor (v : Fin k → F) : TeamSite.Macro (Control (State k (Fintype.card F)) 1)
    (Option Bool) 1 CellDispatch.PrivateCell.symbolWidth where
  alphabet := CellDispatch.PrivateCell.alphabet
  digit := some
  inputTape := 0
  table := table (Equiv.refl (Fin 1)) (code F k) (fun _ => false)
  start := .ready (.tag 0 (fun i => idOf (v i)) (idOf 1))

/-- On a canonically packed count burst, the actual private call returns precisely one
terminal outcome, on the empty private tape. Its value is the product of all reported
powers, including when that scalar is zero. -/
theorem native_burst_return (hk : 0 < k) {w width : ℕ} (hw : 0 < w) (v : Fin k → F)
    (c : Fin width → Fin k → Bool) (extra : ℕ) (choices : List Bool) (z : F) :
    let M := macroFor v
    let burst := CompactFrame.pack w (payload c)
    let ticks := extra + ((2*k+1)*width + 2)
    FieldSelect.nativeReturn M.table M.alphabet.blank (terminalOutput result) (2*ticks) M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits burst)) choices = some z ↔
      choices = [] ∧ z = ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i) := by
  intro M burst ticks
  change FieldSelect.nativeReturn (table (Equiv.refl (Fin 1)) (code F k) _) none
    (terminalOutput result) _ (.ready _) (input none some _ _) _ = _ ↔ _
  rw [nativeReturn_iff]
  have hinput := CellMacro.StackTape.values_input (Equiv.refl (Fin 1)) (0 : Fin 1) (TeamPrivateCall.inputBits burst)
  change values (Equiv.refl (Fin 1)) (input none some M.inputTape (TeamPrivateCall.inputBits burst)) =
    Function.update (store []) 0 (TeamPrivateCall.inputBits burst) at hinput
  rw [hinput,updateStore,show burst = CompactFrame.pack w (payload c) from rfl,CompactFrame.inputBits_pack hw,fieldFrame]
  let prod := ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i)
  let pad := List.replicate (CompactFrame.padding w (payload c)) false
  have r := readRows v 1 c (false :: pad)
  have hterm : StackRuns (code F k) 1 (.tag 0 (fun i => idOf ((v i)^(2^width))) (idOf prod))
      (store (false :: pad)) (.done (idOf prod)) (store pad) := by
    refine .cons (.pop (by rw [code, dite_eq_left (show (0 : Fin (k+1)).val < k from hk)])) ?_
    simp only [store,List.head?_cons,List.tail_cons,updateStore]
    exact .nil ..
  rw [one_mul] at r
  have finished := r.trans hterm
  rw [show ticks = (extra+1) + ((2*k+1)*width+1) by dsimp [ticks]; omega,
    FieldSelect.leaves_segment finished]
  simp [FieldReplay.leaves,code,result,prod]

end FiniteDiagonal.CellTrace.Burst

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTraceCopied.lean
section

/-! # Connecting repeated field boxes to one private wire-guess prefix

The repeated box addresses each copy's interior and exterior wires together.
The private interpreter instead guesses one contiguous prefix. Guess the entire
repeated wire interval and use one strided equality record to tie every exterior
position to its delivered literal. The actual bit-major joint report follows
the delivered exterior bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse FieldDirectory VPVNP.RAMSerialization
open scoped Classical BigOperators

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits)

/-- The private edge lanes of one copy. -/
abbrev Internal := Σ e : N.Edge, Fin (N.width e)
/-- The supplied port lanes of one copy. -/
abbrev Supplied (bits : P → ℕ) := Σ p : P, Fin (bits p)

private noncomputable def index {copies : ℕ} (i : Fin copies) (wire : Wire N) : Fin (Copies.width N copies) :=
  finProdFinEquiv (i,wireNumber N wire)

/-- Every initial guessed bit is an interior or exterior lane of exactly one copy. -/
noncomputable def guessedEquiv (copies : ℕ) :
    (Fin copies → N.Assignment) × (Fin copies → Ports bits) ≃ (Fin (Copies.width N copies) → Bool) where
  toFun pair j :=
    let i := finProdFinEquiv.symm j
    match (wireNumber N).symm i.2 with
    | .inl ⟨e,k⟩ => pair.1 i.1 e k
    | .inr ⟨p,k⟩ => pair.2 i.1 p k
  invFun f := (fun i e k => f (index N i (.inl ⟨e,k⟩)), fun i p k => f (index N i (.inr ⟨p,k⟩)))
  left_inv := by
    rintro ⟨a,y⟩
    apply Prod.ext <;> funext i v k <;> simp only [index,Equiv.symm_apply_apply]
  right_inv := by
    intro g
    funext j
    obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨u,rfl⟩ := (wireNumber N).surjective k
    cases u <;> simp [index]

/-- Supplied lanes arrive in copy order, then the directory's exterior-bit order. -/
noncomputable def publicBits {copies : ℕ} (x : Fin copies → Ports bits) : List Bool :=
  List.ofFn fun j : Fin (copies * Fintype.card (Supplied bits)) =>
    let i := finProdFinEquiv.symm j
    let p := (Fintype.equivFin (Supplied bits)).symm i.2
    x i.1 p.1 p.2

variable {F : Type*} [Fintype F]

/-- Same payload as the single-tape field scalar multiplier. -/
def reportBits {w : ℕ} (c : Fin (Fintype.card F) → Fin w → Bool) :=
  Burst.payload fun i j => c j i

private theorem reportBits_eq {w : ℕ} (c : Fin (Fintype.card F) → Fin w → Bool) :
    reportBits c = List.ofFn fun j : Fin (w*Fintype.card F) =>
      c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := by
  rw [List.ofFn_mul]
  unfold reportBits Burst.payload
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  symm
  simpa only [finProdFinEquiv,Equiv.coe_fn_mk,Nat.add_comm,Nat.mul_comm] using
    congrArg (fun z : Fin w × Fin (Fintype.card F) => c z.2 z.1) (finProdFinEquiv.symm_apply_apply (i,j))

/-- The native external literal stack includes the delivered boundary and joint subtotal. -/
noncomputable def external {copies w : ℕ} (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :=
  publicBits x ++ reportBits c

/-- Source and destination of the repeated equality row tying each guessed exterior lane. -/
noncomputable def guessedPort : CellSparse.Port :=
  ⟨Fintype.card (Internal N),Fintype.card (Wire N),1⟩

/-- Beginning and stride of the corresponding delivered exterior lane. -/
noncomputable def deliveredPort (copies : ℕ) : CellSparse.Port :=
  ⟨Copies.width N copies,Fintype.card (Supplied bits),1⟩

/-- Both repetitions use a single stored table list and a single stored tie
record for all exterior lanes, independent of the multiplicity. -/
noncomputable def directory (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) : Directory :=
  let original := Copies.directory N sites table copies w
  { original with
    records := .equal copies (Fintype.card (Supplied bits)) (guessedPort N) (deliveredPort N copies) :: original.records
    reportedCounts := original.reportedCounts.map (List.map (copies * Fintype.card (Supplied bits) + ·)) }

private theorem lookupPrefix {k : ℕ} (f : Fin k → Bool) (tail : List Bool) (i : Fin k) :
    CellSparse.lookup (List.ofFn f ++ tail) i.val = f i := by
  simp only [CellSparse.lookup,List.head?_drop,List.getElem?_append_left (by simp : i.val < (List.ofFn f).length),
    List.getElem?_ofFn,dite_eq_left i.isLt,Fin.eta,Option.getD_some]

private theorem lookupSuffix {k : ℕ} (f : Fin k → Bool) (tail : List Bool) (i : ℕ) :
    CellSparse.lookup (List.ofFn f ++ tail) (k+i) = CellSparse.lookup tail i := by
  simp only [CellSparse.lookup,List.head?_drop,List.getElem?_append_right (by simp : (List.ofFn f).length ≤ k+i),
    List.length_ofFn,Nat.add_sub_cancel_left]

/-- Every physical wire address in the interpreter's stack agrees with the
repeated field-box bank. The supplied suffix remains present verbatim. -/
theorem lookup_guessed {copies : ℕ} (a : Fin copies → N.Assignment) (y : Fin copies → Ports bits) (tail : List Bool) :
    CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ tail) = Copies.bank N a y (CellSparse.lookup tail) := by
  funext j
  by_cases h : j < Copies.width N copies
  · let i : Fin (Copies.width N copies) := ⟨j,h⟩
    rw [lookupPrefix (guessedEquiv N copies (a,y)) tail i]
    simp only [Copies.bank,dite_eq_left h,FieldDirectory.bank,Fin.eta]
    rw [dite_eq_left ((finProdFinEquiv.symm (⟨j,h⟩ : Fin (copies*Fintype.card (Wire N)))).2.isLt)]
    rfl
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [lookupSuffix,Copies.bank,dite_eq_right (by omega),Nat.add_sub_cancel_left]

private theorem guessed_read {copies : ℕ} (a : Fin copies → N.Assignment) (y : Fin copies → Ports bits)
    (tail : List Bool) (i : Fin copies) (j : Fin (Fintype.card (Supplied bits))) :
    CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ tail) ((guessedPort N).atBit i.val j.val) =
      let p := (Fintype.equivFin (Supplied bits)).symm j
      y i p.1 p.2 := by
  let p := (Fintype.equivFin (Supplied bits)).symm j
  have pos : (guessedPort N).atBit i.val j.val = (index N i (.inr p)).val := by
    simp [guessedPort,CellSparse.Port.atBit,index,number_external,p,Nat.add_comm,Nat.mul_comm]; omega
  rw [pos,lookupPrefix]
  simp [guessedEquiv,index,p]

private theorem delivered_read {copies w : ℕ} (g : Fin (Copies.width N copies) → Bool)
    (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool)
    (i : Fin copies) (j : Fin (Fintype.card (Supplied bits))) :
    CellSparse.lookup (List.ofFn g ++ external x c) ((deliveredPort N copies).atBit i.val j.val) =
      let p := (Fintype.equivFin (Supplied bits)).symm j
      x i p.1 p.2 := by
  have pos : (deliveredPort N copies).atBit i.val j.val = Copies.width N copies + (finProdFinEquiv (i,j)).val := by
    simp [deliveredPort,CellSparse.Port.atBit,Nat.add_comm,Nat.mul_comm]; omega
  rw [pos,lookupSuffix,external,publicBits,lookupPrefix]
  let read := fun (u : Fin copies × Fin (Fintype.card (Supplied bits))) =>
    let p := (Fintype.equivFin (Supplied bits)).symm u.2
    x u.1 p.1 p.2
  exact congrArg read (finProdFinEquiv.symm_apply_apply (i,j))

/-- The one repeated public record admits precisely the guessed exterior
bits supplied on this actual external literal stack. -/
theorem ties_iff {copies w : ℕ} (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) :
    equalValid (CellSparse.lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c))
      copies (Fintype.card (Supplied bits)) (guessedPort N) (deliveredPort N copies) ↔ y = x := by
  constructor
  · intro h
    funext i p k
    let j := Fintype.equivFin (Supplied bits) ⟨p,k⟩
    have hj := h i.val i.isLt j.val j.isLt
    rw [guessed_read N a y _ i j,delivered_read N _ x c i j] at hj
    let ly := fun s : Supplied bits => y i s.1 s.2
    let lx := fun s : Supplied bits => x i s.1 s.2
    have he := (Fintype.equivFin (Supplied bits)).symm_apply_apply ⟨p,k⟩
    exact (congrArg ly he).symm.trans (hj.trans (congrArg lx he))
  · rintro rfl i hi j hj
    exact (guessed_read N a y _ ⟨i,hi⟩ ⟨j,hj⟩).trans (delivered_read N _ y c ⟨i,hi⟩ ⟨j,hj⟩).symm

/-- For every interior assignment there is exactly one aligned full guess
prefix, and every aligned prefix decodes to exactly one interior assignment. -/
noncomputable def alignedEquiv {copies w : ℕ} (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (Fin copies → N.Assignment) ≃ {g : Fin (Copies.width N copies) → Bool //
      equalValid (CellSparse.lookup (List.ofFn g ++ external x c)) copies (Fintype.card (Supplied bits))
        (guessedPort N) (deliveredPort N copies)} where
  toFun a := ⟨guessedEquiv N copies (a,x),(ties_iff N a x x c).mpr rfl⟩
  invFun g := ((guessedEquiv N copies).symm g.val).1
  left_inv := by intro a; simp
  right_inv := by
    rintro ⟨g,hg⟩
    obtain ⟨⟨a,y⟩,rfl⟩ := (guessedEquiv N copies).surjective g
    have hy := (ties_iff N a y x c).mp hg
    subst y
    apply Subtype.ext
    simp

/-- The shifted joint-report address reads exactly its bit in the suffix of the
actual interpreter stack and in the original repeated-box validator. -/
theorem report_read {copies w : ℕ} (g : Fin (Copies.width N copies) → Bool) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    lookup (List.ofFn g ++ external x c) (copies*Fintype.card (Supplied bits)+Copies.claimAddress N copies w v i) =
      c v i := by
  have h : copies*Fintype.card (Supplied bits)+Copies.claimAddress N copies w v i =
    Copies.width N copies + (copies*Fintype.card (Supplied bits)+(finProdFinEquiv (i,v)).val) := by
    unfold Copies.claimAddress; omega
  rw [h,lookupSuffix,external,publicBits,lookupSuffix,reportBits_eq]
  simp only [lookup,List.head?_drop,List.getElem?_ofFn,dite_eq_left (finProdFinEquiv (i,v)).isLt,
    Fin.eta,Option.getD_some]
  exact congrArg (fun z : Fin w × Fin (Fintype.card F) => c z.2 z.1) (finProdFinEquiv.symm_apply_apply (i,v))

private theorem wordShift (b old : ℕ → Bool) (shift : ℕ) (as : List ℕ)
    (h : ∀ i ∈ as, b (shift+i) = old i) :
    word b (as.map (shift+·)) = word old as := by
  induction as with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,word,word,h i List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

open private bank_claim from OAI.Computability.BorderVNP.FiniteCellCopiesScan

/-- The literal field-directory entry of an aligned guessed prefix is exactly
the original repeated-box entry. Every prefix with a false exterior guess
contributes zero, even if its guessed field counts happen to pass. -/
theorem directory_weight {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (directory N sites table copies w).weight
        (lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c)) =
      if y = x then (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) else 0 := by
  let b := lookup (List.ofFn (guessedEquiv N copies (a,y)) ++ external x c)
  let old := Copies.bank N a y (Copies.claimBits w c)
  let B := Copies.directory N sites table copies w
  let D := directory N sites table copies w
  let obs := (Copies.ids N sites table a y).map fun j => (false,some j)
  have hd : D.observations b = some obs := by
    change B.observations b = some obs
    dsimp only [b]
    rw [lookup_guessed]
    apply Copies.observations
  have ho : B.observations old = some obs := Copies.observations N sites table w a y (Copies.claimBits w c)
  have hguard : ((∀ r ∈ D.records, r.Valid D.boxes b) ↔ y = x) := by
    simpa [D,directory,Copies.directory,Record.Valid] using (ties_iff N a y x c)
  have recOld : ∀ r ∈ B.records, r.Valid B.boxes old := by simp [B,Copies.directory,Record.Valid]
  have hw (row : List ℕ) (hr : row ∈ B.reportedCounts) :
      word b (row.map (copies*Fintype.card (Supplied bits)+·)) = word old row := by
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hr
    apply wordShift
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact (report_read N _ x c v i).trans (bank_claim N a y c v i).symm
  have counts : (countsValid b D.reportedCounts obs ↔ countsValid old B.reportedCounts obs) := by
    change countsValid b (B.reportedCounts.map (List.map (copies*Fintype.card (Supplied bits)+·))) obs ↔ _
    constructor
    · rintro ⟨hr,hc⟩
      refine ⟨by simpa using hr,fun i => ?_⟩
      have hi := hc ⟨i.val,by simp⟩
      simpa only [Fin.getElem_fin,List.getElem_map,hw _ (List.getElem_mem _)] using hi
    · rintro ⟨hr,hc⟩
      refine ⟨by simpa using hr,fun i => ?_⟩
      have hi := hc ⟨i.val,by simpa using i.isLt⟩
      simpa only [Fin.getElem_fin,List.getElem_map,hw _ (List.getElem_mem _)] using hi
  by_cases hy : y = x
  · subst y
    change D.weight b = if x = x then B.weight old else 0
    have hg : ((∀ r ∈ D.records, r.Valid D.boxes b) ∧ countsValid b D.reportedCounts obs) ↔
      ((∀ r ∈ B.records, r.Valid B.boxes old) ∧ countsValid old B.reportedCounts obs) :=
      ⟨fun h => ⟨recOld,counts.mp h.2⟩,fun h => ⟨hguard.mpr rfl,counts.mpr h.2⟩⟩
    simp only [ite_true,Directory.weight,hd,ho,hg]
  · change D.weight b = if y = x then _ else 0
    have bad : ¬((∀ r ∈ D.records, r.Valid D.boxes b) ∧ countsValid b D.reportedCounts obs) := fun h => hy (hguard.mp h.1)
    simp only [ite_eq_right hy,Directory.weight,hd,ite_eq_right bad]

/-- Conditioning on the true interior and guessed boundary before summing
residual native checker tapes gives the guarded repeated-box entry. -/
theorem residual_sum {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (∑ p ∈ Compact.assignmentTails (directory N sites table copies w) [] (List.ofFn (guessedEquiv N copies (a,y)))
      (external x c), TeamTape.haltWeight true p.2) =
      if y = x then (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) else 0 :=
  (Compact.assignmentTails_sum ..).trans (directory_weight ..)

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTracePositive.lean
section

/-! # Exact cardinality of field-only checker traces

The repeated field directory contains only gadget factors. Each signed factor
pass therefore pushes a literal false before the sign instruction. All
successful native residual tapes have positive sign. Hence the signed value
zero or one is their actual cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory

private inductive PreservesSign : List Op → Prop where
  | nil : PreservesSign []
  | cons {o ops} (safe : o ≠ .sign) (tail : PreservesSign ops) : PreservesSign (o :: ops)
  | signFalse {ops} (tail : PreservesSign ops) : PreservesSign (.literal false :: .sign :: ops)

private theorem appendSafe {a b : List Op} (ha : PreservesSign a) (hb : PreservesSign b) : PreservesSign (a++b) := by
  induction ha with
  | nil => exact hb
  | cons safe _ ih => exact .cons safe ih
  | signFalse _ ih => exact .signFalse ih

private theorem flatSafe {A : Type*} (xs : List A) (f : A → List Op) (h : ∀ x ∈ xs, PreservesSign (f x)) :
    PreservesSign (xs.flatMap f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact appendSafe (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem preserves {ops : List Op} (h : PreservesSign ops) (f : Flags) (v bs : List Bool) (sg : Bool)
    (run : (bs,sg) ∈ Compact.instructionTraces ops f v) : sg = f.minus := by
  induction h generalizing f v bs with
  | nil =>
    cases h : f.ok <;> simp [Compact.instructionTraces,budget,stream,FieldReplay.leaves,code,CellMacro.bank,CellMacro.negative,h] at run
    exact run.2
  | cons safe tail ih =>
    rename_i o ops
    by_cases h : o = .guess
    · subst o
      obtain ⟨bit,rest,_,hr⟩ := (Compact.guess ops f v bs sg).mp run
      exact ih _ _ _ hr
    · rw [Compact.deterministic o h] at run
      have hi := ih _ _ _ run
      cases o <;> first | exact hi | contradiction
  | signFalse tail ih =>
    rw [Compact.deterministic (.literal false) (by decide),Compact.deterministic .sign (by decide)] at run
    simpa [Op.effect] using ih _ _ _ run

private def SafeStmt (s : Stmt) := ∀ e, PreservesSign (s.expand e)

private theorem fixed (o : Op) (h : o ≠ .sign) : SafeStmt (.fixed o) := fun _ => .cons h .nil

private theorem seq {a b : Stmt} (ha : SafeStmt a) (hb : SafeStmt b) : SafeStmt (.seq a b) :=
  fun e => appendSafe (ha e) (hb e)

private theorem loop {s : Stmt} (n : NatExpr) (hs : SafeStmt s) : SafeStmt (.loop n s) :=
  fun e => flatSafe _ _ (fun i _ => hs (i::e))

private theorem cond {s t : Stmt} (a b : NatExpr) (hs : SafeStmt s) (ht : SafeStmt t) : SafeStmt (.ifEq a b s t) := by
  intro e
  simp only [Stmt.expand]
  split <;> first | exact hs e | exact ht e

private theorem list (xs : List Stmt) (h : ∀ s ∈ xs, SafeStmt s) : SafeStmt (sequence xs) := by
  intro e
  rw [expand_sequence]
  exact flatSafe _ _ (fun i hi => h i hi e)

private theorem emitSafe (t : Term) (depth : ℕ) : SafeStmt (t.emit depth) := by
  have flipSafe : SafeStmt flip := seq (fixed _ (by decide)) (fixed _ (by decide))
  induction t generalizing depth with
  | lit b => exact fixed _ (by intro h; cases h)
  | wire a => exact fun e => .cons (by intro h; cases h) .nil
  | paramBit a i => exact fun e => .cons (by intro h; cases h) .nil
  | not t ih => exact seq (ih depth) flipSafe
  | and a b ha hb =>
    exact seq (ha depth) (seq (hb (depth+1)) (seq (fixed _ (by decide)) (seq flipSafe (fun _ => .nil))))
  | or a b ha hb =>
    exact seq (ha depth) (seq flipSafe (seq (hb (depth+1)) (seq flipSafe (seq (fixed _ (by decide)) (fun _ => .nil)))))

private theorem guardSafe (t : Term) : SafeStmt t.guard := seq (emitSafe t 0) (fixed _ (by decide))

private theorem signFalseSafe : SafeStmt (Term.lit false).sign := fun _ => .signFalse .nil

private theorem sweepSafe (body : FactorBody) (bs : List BoxBlock) (start : ℕ)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ ix off copy, SafeStmt (body f ix off copy)) :
    SafeStmt (sweep body bs start) := by
  induction bs generalizing start with
  | nil => exact fun _ => .nil
  | cons b bs ih =>
    apply seq _ (ih _ (fun u hu => h u (List.mem_cons_of_mem _ hu)))
    apply loop
    apply list
    intro s hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
    exact h b List.mem_cons_self z.1 (List.fst_mem_of_mem_zipIdx hz) _ _ _

private theorem totalsSafe (D : Directory) : SafeStmt D.countGuards := by
  apply seq (sweepSafe _ _ _ (fun _ _ f _ _ off _ => guardSafe _)) _
  apply list
  intro s hs
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
  apply seq (loop _ (fixed .guess (by decide))) _
  apply seq _ (loop _ (seq (fixed _ (by decide)) (seq (fixed _ (by decide)) (fixed _ (by decide)))))
  apply seq (loop _ (cond _ _ (guardSafe _) (guardSafe _))) _
  apply seq (sweepSafe _ _ _ (fun _ _ _ _ _ _ _ => loop _ (cond _ _ (guardSafe _) (guardSafe _)))) _
  exact loop _ (cond _ _ (guardSafe _) (guardSafe _))

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

private theorem fieldSafe {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) :
    SafeStmt (directory N sites table copies w).checkAssignment := by
  let D := directory N sites table copies w
  apply seq _ (seq _ (totalsSafe D))
  · exact seq (loop _ (loop _ (guardSafe _))) (seq (guardSafe _) (fun _ => .nil))
  · apply sweepSafe
    intro b hb f hf ix off copy
    change b ∈ [⟨0,copies,Fintype.card (Wire N),sites.map (FieldDirectory.factor N table)⟩] at hb
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
    exact seq (guardSafe _) signFalseSafe

/-- Every successfully consumed residual checker tape for the actual repeated
finite field directory has positive terminal sign. -/
theorem residual_positive {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (g : Fin (Copies.width N copies) → Bool) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool)
    (tail : List Bool) (sg : Bool)
    (run : (tail,sg) ∈ Compact.assignmentTails (directory N sites table copies w) [] (List.ofFn g) (external x c)) :
    sg = false := preserves (fieldSafe N sites table []) ⟨true,false⟩ _ tail sg run

/-- The number of residual tapes is exactly the integer entry. Thus the
physical checker has no cancelling or multiplicity-bearing auxiliary choices. -/
theorem residual_card {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    let traces := Compact.assignmentTails (directory N sites table copies w) []
      (List.ofFn (guessedEquiv N copies (a,y))) (external x c)
    (traces.card : ℤ) = if y = x then (Copies.directory N sites table copies w).weight
      (Copies.bank N a x (Copies.claimBits w c)) else 0 := by
  intro traces
  rw [← residual_sum N sites table a y x c]
  change (traces.card : ℤ) = ∑ p ∈ traces, TeamTape.haltWeight true p.2
  calc (traces.card : ℤ) = ∑ _ ∈ traces, (1 : ℤ) := by simp
       _ = _ := by
         apply Finset.sum_congr rfl
         rintro ⟨tail,sg⟩ h
         rw [residual_positive N sites table _ x c tail sg h]
         rfl

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTraceUnsigned.lean
section

/-! # Positive native auxiliary tapes for arbitrary unsigned sparse directories

Truth-table guards, unary tests, field gadget factors, repeated equalities and
profile constraints all preserve the sign of individual traces. This applies
to packed bottom boxes with zero padding and to inherited public guards.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open CellSparse CellMacro Copied
open OAI.Computability.BorderVNP.FiniteDiagonal.CellTrace.Copied (SafeStmt PreservesSign preserves guardSafe fixed seq loop cond list sweepSafe totalsSafe signFalseSafe)

/-- A stored factor has no signed entry table. -/
abbrev UnsignedFactor := Factor.SignFree

/-- Every stored factor in the directory preserves the sign of a passing trace. -/
abbrev UnsignedDirectory := Directory.SignFree

private theorem profileSafe (copies : ℕ) (selector : CellSparse.Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    SafeStmt (profileRow copies selector w hist routes) := by
  apply seq (loop _ (fixed .guess (by decide))) _
  apply seq _ (loop _ (seq (fixed _ (by decide)) (seq (fixed _ (by decide)) (fixed _ (by decide)))))
  apply seq (loop _ (guardSafe _)) _
  apply seq
  · apply list
    intro s hs
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hs
    exact seq (seq (loop _ (cond _ _ (guardSafe _) (guardSafe _)))
      (loop _ (loop _ (cond _ _ (guardSafe _) (guardSafe _))))) (guardSafe _)
  · apply list
    intro s hs
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
    exact seq (guardSafe _) (loop _ (loop _ (loop _ (guardSafe _))))

private theorem recordSafe (boxes : List (List Factor)) (r : Record) : SafeStmt (recordGuard boxes r) := by
  cases r with
  | zero | equal => exact loop _ (loop _ (guardSafe _))
  | box => exact guardSafe _
  | profile c s w h rs => exact profileSafe c s w h rs

private theorem safeFields (D : Directory) (h : UnsignedDirectory D) : SafeStmt D.checkAssignment := by
  apply seq _ (seq _ (totalsSafe D))
  · apply list
    intro s hs
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
    exact recordSafe _ _
  · apply sweepSafe
    intro b hb f hf ix off copy
    obtain ⟨r,hr,hb'⟩ := List.mem_filterMap.mp hb
    cases r with
    | zero | equal | profile => contradiction
    | box id base count stride =>
      obtain rfl := Option.some.inj hb'
      change f ∈ D.boxes.getD id [] at hf
      rw [List.getD_eq_getElem?_getD] at hf
      cases pick : D.boxes[id]? with
      | none => simp [pick] at hf
      | some box =>
        simp only [pick,Option.getD_some] at hf
        have safe := h box (List.mem_of_getElem? pick) f hf
        cases f with
        | sign => exact safe.elim
        | truth | gadget | unary => exact seq (guardSafe _) signFalseSafe

/-- No signed auxiliary cancellation is possible in the real bytecode traces
of an unsigned sparse field directory, including all profile and subtotal rows. -/
theorem unsigned_positive (D : Directory) (h : UnsignedDirectory D) (e : List ℕ) (wires ext tail : List Bool) (sg : Bool)
    (run : (tail,sg) ∈ Compact.assignmentTails D e wires ext) : sg = false :=
  preserves (safeFields D h e) ⟨true,false⟩ _ _ _ run

/-- Exact unsigned native tape count at a fixed initial wire assignment. -/
theorem unsigned_card (D : Directory) (h : UnsignedDirectory D) (e : List ℕ) (wires ext : List Bool) :
    ((Compact.assignmentTails D e wires ext).card : ℤ) = D.weight (lookup (wires ++ ext)) := by
  rw [← Compact.assignmentTails_sum D e wires ext]
  let T := Compact.assignmentTails D e wires ext
  change (T.card : ℤ) = ∑ p ∈ T, TeamTape.haltWeight true p.2
  calc (T.card : ℤ) = ∑ _ ∈ T, (1 : ℤ) := by simp
       _ = _ := by
         apply Finset.sum_congr rfl
         rintro ⟨tail,sg⟩ ht
         rw [unsigned_positive D h e wires ext tail sg ht]
         rfl

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTrace.lean
section

/-! # Native field factors of fully assigned sparse cells

A repeated site box has one physical subtotal report. On its unique passing
bit pattern, the fixed one-tape private scanner returns the actual product of
the selected fine-table entries. Its fetched event contributes that terminal
scalar to the physical program-counter-dependent path product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open Crossing VPVNP RAMTape BurstRAM FieldDirectory TeamPrivateTape FieldProcessor RoutingISA
open private prod_counted from OAI.Computability.BorderVNP.FiniteCellEvaluation

private theorem return_mono {Q Γ : Type} {V : Type*} {m : ℕ} (P : TapeTable Q Γ m) (blank : Γ)
    (weight : FieldSelect.Return Q Γ V m) {small big : ℕ} {q : Q} {s : Fin m → SymbolTape Γ}
    {bs : List Bool} {z : V} (h : FieldSelect.nativeReturn P blank weight small q s bs = some z)
    (hle : small ≤ big) : FieldSelect.nativeReturn P blank weight big q s bs = some z := by
  induction small generalizing big q s bs with
  | zero => simp [FieldSelect.nativeReturn] at h
  | succ t ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    cases hp : P q (fun i => (s i).head) with
    | halt => simpa only [FieldSelect.nativeReturn,hp] using h
    | one => simp only [FieldSelect.nativeReturn,hp] at h ⊢; exact ih h (by omega)
    | two =>
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,hp] at h
      | cons b bs =>
        simp only [FieldSelect.nativeReturn,hp] at h ⊢
        exact ih h (by omega)

variable {F : Type*} [Field F] [Fintype F] {k width w : ℕ}

/-- The actual scalar return from a packed RAM event, with any legal larger clock,
requires no private guesses and equals the field product of its count bits. -/
theorem returned_count_burst (hk : 0 < k) (hw : 0 < w) (v : Fin k → F)
    (c : Fin width → Fin k → Bool) (ev : TeamRAM.Event w) (fuel : ℕ)
    (clock : 2*((2*k+1)*width+2) ≤ fuel) (old : ev.old = CompactFrame.pack w (Burst.payload c)) (z : F) :
    FieldProcessor.returned (Burst.macroFor v) (terminalOutput Burst.result) fuel ev = some z ↔
      ev.choices = [] ∧ z = ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i) := by
  rw [FieldProcessor.returned,old]
  constructor
  · intro h
    apply (Burst.native_burst_return hk hw v c fuel ev.choices z).mp
    exact return_mono _ _ _ h (by omega)
  · intro h
    apply return_mono _ _ _ ((Burst.native_burst_return hk hw v c 0 ev.choices z).mpr h)
    simpa using clock

private theorem bitDigits {n : ℕ} (a : Fin n → Bool) :
    FieldPowers.digits (List.ofFn a) = ((RAMSerialization.wordBits n).symm a).val := by
  let x := (RAMSerialization.wordBits n).symm a
  have eq : List.ofFn a = BurstRAM.wordBits x :=
    congrArg List.ofFn ((RAMSerialization.wordBits n).apply_symm_apply a).symm
  rw [eq]
  have digits (xs : List Bool) : FieldPowers.digits xs = TapeWord.value xs := by
    induction xs <;> simp [FieldPowers.digits,TapeWord.value, *]
  rw [digits,TapeWord.value_wordBits]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {copies : ℕ} (sites : List N.Site) (tbl : N.Tables F) (a : Fin copies → N.Assignment)
  (x : Fin copies → Ports bits)

omit [Fintype P] in
/-- The report's exact IDs and multiplicities give the local entry product in copy and site order. -/
theorem counted_burst_product (c : Fin (Fintype.card F) → Fin width → Bool)
    (valid : ∀ j, (Copies.ids N sites tbl a x).count j.val = ((RAMSerialization.wordBits width).symm (c j)).val) :
    (∏ j, ((Fintype.equivFin F).symm j)^FieldPowers.digits (List.ofFn (c j))) =
      (Copies.entries N sites tbl a x).prod := by
  simp only [bitDigits,← valid]
  have inRange (i : ℕ) (hi : i ∈ Copies.ids N sites tbl a x) : i < Fintype.card F := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact Fin.isLt _
  rw [← prod_counted (Fintype.equivFin F).symm _ inRange]
  have he (z : F) : FieldPowers.entry (Fintype.equivFin F).symm (Fintype.equivFin F z).val = z := by
    simp [FieldPowers.entry]
  simp [Copies.ids,List.map_map,Function.comp_def,he]

/-- At every fixed set of internal cable words and external ports, precisely one
sparse count report passes. Its actual native burst execution contributes the
correct field product and consumes the empty private tape. -/
theorem unique_report_native (hw : 0 < w) (fit : copies*sites.length < 2^width) :
    ∃! c : Fin (Fintype.card F) → Fin width → Bool,
      CellSparse.countsValid (Copies.bank N a x (Copies.claimBits width c))
        (Copies.directory N sites tbl copies width).reportedCounts
        ((Copies.ids N sites tbl a x).map fun i => (false,some i)) ∧
      ∀ (ev : TeamRAM.Event w) fuel, 2*((2*Fintype.card F+1)*width+2) ≤ fuel →
        ev.old = CompactFrame.pack w (Burst.payload fun i j => c j i) →
        ∀ z : F, FieldProcessor.returned (Burst.macroFor (Fintype.equivFin F).symm)
          (terminalOutput Burst.result) fuel ev = some z ↔
          ev.choices = [] ∧ z = ∏ i : Fin copies, (sites.map (N.read tbl (a i) (x i))).prod := by
  obtain ⟨c,hc,unique⟩ := Copies.unique_claims N sites tbl width fit a x
  refine ⟨c,⟨hc,?_⟩,fun other ho => unique other ho.1⟩
  intro ev fuel clock old z
  rw [returned_count_burst Fintype.card_pos hw _ _ ev fuel clock old z]
  rw [counted_burst_product N sites tbl a x c ((Copies.counts_iff ..).mp hc), Copies.entries_prod]

/-- The fetched private invocation multiplies the remaining architectural path by the
selected scalar product. All register choices and reads in the continuation are retained. -/
theorem pathProduct_count_call {pc reg arg routines : ℕ}
    (v : Fin k → F) (hk : 0 < k) (hw : 0 < w) (c : Fin width → Fin k → Bool)
    (M : TeamOpcode.Program pc reg arg routines) (pub : Fin arg → Word w)
    (lib : Fin routines → TeamSite.Macro (CellMacro.StackTape.Control (Burst.State k (Fintype.card F)) 1)
      (Option Bool) 1 CellDispatch.PrivateCell.symbolWidth)
    (ret : FieldProcessor.Returns (CellMacro.StackTape.Control (Burst.State k (Fintype.card F)) 1) (Option Bool) F 1 routines)
    (fuel : ℕ) (s next : TeamOpcode.State w pc reg) (ev : TeamRAM.Event w) (es : List (TeamRAM.Event w))
    (routine : Fin routines) (addr len target) (tag : (TeamOpcode.prepare M pub s).1 = .call routine addr len target)
    (installed : lib routine = Burst.macroFor v) (out : ret routine = terminalOutput Burst.result)
    (adv : (M.fetch pub (TeamSiteEvents.macros lib fuel) s).advance ev.choices ev.old = some (next,ev.sign))
    (clock : 2*((2*k+1)*width+2) ≤ fuel) (old : ev.old = CompactFrame.pack w (Burst.payload c))
    (tape : ev.choices = []) :
    pathProduct M pub lib ret fuel s (ev::es) =
      (∏ i, (v i)^FieldPowers.digits (List.ofFn fun j => c j i)) * pathProduct M pub lib ret fuel next es := by
  have got := (returned_count_burst hk hw v c ev fuel clock old _).mpr ⟨tape,rfl⟩
  simp only [pathProduct,foldEvents,adv,tag,eventWeight,installed,out,got,Option.getD_some]

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTraceUnique.lean
section

/-! # Unique returning native field-cell choices and scalar product

For every interior assignment, the returning typed validator has one genuine
private residual tape and one joint count report. The bit-major scalar burst
on this report returns exactly the product of all original local entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Copied

open Crossing CellSparse CellMacro FieldDirectory RoutingISA RoutingISA.CompactMachine
open scoped Classical BigOperators
open private idFacts from OAI.Computability.BorderVNP.FiniteCellEvaluation

variable {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network d P bits) {F : Type*} [Fintype F]

/-- The charged clock of the actual typed private generator, decoder,
interpreter and burst load. -/
def FitsClock (D : Directory) (w n k : ℕ) (ext : List Bool) : Prop :=
  let ops := (withExternal ext (D.program k)).expand []
  2*(3*((CompactFrame.pack w (Packet.input D k ext)).length*w)+
    CompactPacket.generationCost 8 (Packet.bits D k) ext (D.program k) (CellPrivate.translateClock D k)+
    (2*(stream ops).length+1)+budget ops) ≤ n^25

/-- Actual membership of a prefixed returning choice tape in the fixed typed
cell macro, with the indicated terminal sign. -/
def Accepted {k : ℕ} (D : Directory) (w n : ℕ) (g : Fin k → Bool) (ext tail : List Bool) (sg : Bool) : Prop :=
  ((List.ofFn g).reverse ++ tail,TeamPrivateCall.sign (some sg)) ∈
    choices (CompactPacket.driver CellPrivate.translate 8 3) n (CompactFrame.pack w (Packet.input D k ext))

private theorem widths {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) :
    (directory N sites table copies w).ProfileWidths := by
  simp [Directory.ProfileWidths,directory,Copies.directory,Record.ProfileWidthOK]

/-- Check the actual count word for every scalar ID, across all copies. -/
def CorrectReport {copies w : ℕ} (sites : List N.Site) (table : N.Tables F) (a : Fin copies → N.Assignment)
    (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : Prop :=
  countsValid (Copies.bank N a x (Copies.claimBits w c)) (Copies.directory N sites table copies w).reportedCounts
    ((Copies.ids N sites table a x).map fun j => (false,some j))

private theorem entry {copies w : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    (Copies.directory N sites table copies w).weight (Copies.bank N a x (Copies.claimBits w c)) =
      if CorrectReport N sites table a x c then 1 else 0 := by
  let D := Copies.directory N sites table copies w
  let b := Copies.bank N a x (Copies.claimBits w c)
  have hr : ∀ r ∈ D.records, r.Valid D.boxes b := by simp [D,Copies.directory,Record.Valid]
  rw [Directory.weight,Copies.observations]
  change (if (∀ r ∈ D.records, r.Valid D.boxes b) ∧ CorrectReport N sites table a x c then _ else 0) = _
  simp only [and_iff_right hr,(idFacts _).2,Bool.false_eq_true,ite_false]

/-- A complete per-report classification of the true physical native outcomes.
An aligned wire prefix and correct report have a single returning tape, with
positive sign. Every other prefix/report pair has no returning tape. -/
theorem classify {copies width w n : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (y x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin width → Bool)
    (hw : 0 < w) (time : FitsClock (directory N sites table copies width) w n (Copies.width N copies) (external x c)) :
    let D := directory N sites table copies width
    let g := guessedEquiv N copies (a,y)
    let ext := external x c
    if y = x ∧ CorrectReport N sites table a x c then
      ∃! p : List Bool × Bool, Accepted D w n g ext p.1 p.2 ∧ p.2 = false
    else ∀ tail sg, ¬ Accepted D w n g ext tail sg := by
  intro D g ext
  let T := Compact.assignmentTails D [] (List.ofFn g) ext
  have iffMem (p : List Bool × Bool) : Accepted D w n g ext p.1 p.2 ↔ p ∈ T :=
    Compact.typed_native_assignment D _ ext hw (widths N sites table) time g p.1 p.2
  have count := residual_card N sites table a y x c
  change (T.card : ℤ) = _ at count
  rw [entry] at count
  split
  · rename_i good
    rw [ite_eq_left good.1,ite_eq_left good.2] at count
    have one : T.card = 1 := by exact_mod_cast count
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp one
    have hmem : p ∈ T := hp ▸ Finset.mem_singleton_self _
    refine ⟨p,⟨(iffMem p).mpr hmem,residual_positive N sites table g x c p.1 p.2 hmem⟩,?_⟩
    intro u hu
    simpa only [hp,Finset.mem_singleton] using (iffMem u).mp hu.1
  · rename_i bad
    have empty : T = ∅ := by
      apply Finset.card_eq_zero.mp
      by_cases hy : y = x
      · rw [ite_eq_left hy,ite_eq_right (fun h => bad ⟨hy,h⟩)] at count
        exact_mod_cast count
      · rw [ite_eq_right hy] at count
        exact_mod_cast count
    intro tail sg ha
    have h := (iffMem (tail,sg)).mp ha
    simp [empty] at h

/-- For each fixed true wire assignment there is precisely one joint count
report and one genuine auxiliary native tape. The scalar macro reads the
same report bits and returns the original product on every actual fetched event. -/
theorem unique_native {copies width w n : ℕ} [Field F] (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (hw : 0 < w) (fits : copies*sites.length < 2^width)
    (time : ∀ c : Fin (Fintype.card F) → Fin width → Bool,
      FitsClock (directory N sites table copies width) w n (Copies.width N copies) (external x c)) :
    let D := directory N sites table copies width
    let g := guessedEquiv N copies (a,x)
    ∃! pair : (Fin (Fintype.card F) → Fin width → Bool) × List Bool,
      Accepted D w n g (external x pair.1) pair.2 false ∧
      ∀ (ev : TeamRAM.Event w) fuel, 2*((2*Fintype.card F+1)*width+2) ≤ fuel →
        ev.old = CompactFrame.pack w (reportBits pair.1) →
        ∀ z : F, FieldProcessor.returned (Burst.macroFor (Fintype.equivFin F).symm)
          (terminalOutput Burst.result) fuel ev = some z ↔
          ev.choices = [] ∧ z = ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod := by
  intro D g
  obtain ⟨c,hc,uc⟩ := unique_report_native N sites table a x hw fits
  have good : CorrectReport N sites table a x c := hc.1
  have cl := classify N sites table a x x c hw (time c)
  rw [ite_eq_left (And.intro rfl good)] at cl
  obtain ⟨⟨tail,sg⟩,ht,ut⟩ := cl
  obtain rfl : sg = false := ht.2
  refine ⟨(c,tail),⟨ht.1,hc.2⟩,?_⟩
  rintro ⟨c',tail'⟩ h
  have good' : CorrectReport N sites table a x c' := by
    by_contra hn
    have absent := classify N sites table a x x c' hw (time c')
    rw [ite_eq_right (fun hg => hn hg.2)] at absent
    exact absent tail' false h.1
  have ce : c' = c := uc c' ⟨good',h.2⟩
  subst c'
  exact congrArg (fun p : List Bool × Bool => (c,p.1)) (ut (tail',false) ⟨h.1,rfl⟩)

end FiniteDiagonal.CellTrace.Copied

end BorderVNP
end Computability
end OAI

end
