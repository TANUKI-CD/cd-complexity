-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CellGeneratorDepth
import OAI.Computability.BorderVNP.CellFieldDecoder
import OAI.Computability.QuantumFactoring.RawListRange
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.CellPacketGeometryMarkers
import OAI.Computability.BorderVNP.PackedDeckMean

-- OAI/Computability/BorderVNP/CellLoopBound.lean
section

/-! # Decoding the loop trip count on private tapes

The number of copies comes in binary. Reversing its little-endian digits onto a framed
stack permits the existing doubling parser to prepare the unary iteration counter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

private def prepBody (b : Bool) : Routine (Fin 2) (Unit ⊕ Unit) :=
  (Routine.push 1 b).followedBy (Routine.push 1 true)

private def prepLoop :=
  Routine.popLoop 0 (fun _ => true) (prepBody false) (prepBody true)

private def prep : FiniteRoutine (Fin 2) :=
  .ofRoutine ((Routine.push 1 false).followedBy prepLoop)

private def two (x y : List Bool) : Stacks (Fin 2) := ![x,y]

private theorem two_right (x y : List Bool) : two x y 1 = y := rfl

private theorem setFirst (x y z : List Bool) : Function.update (two x y) 0 z = two z y := by
  funext i; fin_cases i <;> simp [two]

private theorem setSecond (x y z : List Bool) : Function.update (two x y) 1 z = two x z := by
  funext i; fin_cases i <;> simp [two]

private theorem prepBody_run (b : Bool) (x y : List Bool) :
    (prepBody b).Runs 2 (two x y) (two x (true :: b :: y)) := by
  apply Routine.Runs.followedBy (u := two x (b :: y)) (n := 1) (m := 1)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 b (two x y)
  · simpa only [setSecond,two_right] using Routine.runs_push 1 true (two x (b :: y))

private def tags : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: tags xs

private theorem tags_append (x y : List Bool) : tags (x++y) = tags x ++ tags y := by
  induction x with | nil => rfl | cons b x ih => simp [tags, ih]

private theorem frame_eq (x : List Bool) : FieldDecoder.frame x = tags x ++ [false] := by
  induction x with | nil => rfl | cons b x ih => simp [FieldDecoder.frame, tags, ih]

private theorem prepLoop_run (x y : List Bool) :
    prepLoop.Runs (3*x.length+1) (two x y) (two [] (tags x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => exact Routine.Runs.popLoop_empty _ _ _ _ (show two [] y 0 = [] from rfl)
  | cons b x ih =>
    rw [List.length_cons, Nat.mul_succ, show 3*x.length+3+1 = 1+2+(3*x.length+1) by omega,
      List.reverse_cons, tags_append, List.append_assoc]
    have body := prepBody_run b x y
    have pop : Function.update (two (b::x) y) 0 x = two x y := setFirst ..
    cases b
    · exact Routine.Runs.popLoop_false_continue (s := two (false::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)
    · exact Routine.Runs.popLoop_true_continue (s := two (true::x) y) 0 _ _ _ rfl rfl
        (pop ▸ body) (ih _)

private theorem prep_run (xs : List Bool) : prep.Runs (1+(3*xs.length+1)) (two xs [])
    (two [] (FieldDecoder.frame xs.reverse)) := by
  rw [frame_eq]
  apply Routine.Runs.followedBy (u := two xs [false])
  · simpa only [setSecond,two_right] using Routine.runs_push 1 false (two xs [])
  · exact prepLoop_run xs [false]

private theorem magnitude_append (xs ys : List Bool) (a : ℕ) :
    FieldDecoder.magnitude a (xs++ys) = FieldDecoder.magnitude (FieldDecoder.magnitude a xs) ys := by
  induction xs generalizing a with | nil => rfl | cons b xs ih => exact ih (2*a+b.toNat)

private theorem magnitude_reverse (xs : List Bool) :
    FieldDecoder.magnitude 0 xs.reverse = wordValue xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.reverse_cons, magnitude_append, ih]
    cases b <;> simp [FieldDecoder.magnitude, wordValue, Nat.add_comm]

variable {K : Type} [DecidableEq K]

private def ports (src : K) : Fin 2 → K ⊕ Bool := ![.inl src,.inr false]
private def fieldPorts (dst : K) : FieldDecoder.Port → K ⊕ Bool
  | .input => .inr false
  | .count => .inl dst
  | .scratch => .inr true

private def finished (q : FieldDecoder.Phase) := q == .done

/-- Binary source is consumed, destination receives one marker per iteration. -/
def loopBound (src dst : K) : Fragment K where
  Scratch := Bool
  body := (prep.onPorts (ports src)).followedBy
    (.ofStackCode FieldDecoder.code (fieldPorts dst) .tag finished)

private def middle (s : Stacks K) (src : K) (xs : List Bool) : Stacks (K ⊕ Bool) :=
  Sum.elim (Function.update s src []) (fun b => if b then [] else FieldDecoder.frame xs.reverse)

/-- The true number of loop iterations is decoded privately at cost proportional to the
digit length times the local trip count, including a zero bound. -/
theorem loopBound_run {src dst : K} (hd : src ≠ dst) (s : Stacks K) (a : ℕ)
    (hs : s src = a.bits) (ht : s dst = []) :
    ∃ d ≤ (7*a+8)*a.bits.length+3, (loopBound src dst).Runs d s
      (Function.update (Function.update s src []) dst (List.replicate a true)) := by
  let xs := a.bits
  have hm : FieldDecoder.magnitude 0 xs.reverse = a := (magnitude_reverse xs).trans (wordValue_bits a)
  have clock := FieldDecoder.steps_le 0 xs.reverse
  rw [hm, List.length_reverse] at clock
  refine ⟨(1+(3*xs.length+1))+FieldDecoder.steps 0 xs.reverse, ?_, ?_⟩
  · dsimp only [xs] at *
    rw [show 7*a+8 = 3+(7*a+5) by omega, Nat.add_mul]; omega
  apply FiniteRoutine.Runs.followedBy (t := middle s src xs)
  · have hp : Function.Injective (ports src) := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [ports]
    apply prep.runs_onPorts_framed hp (prep_run xs)
    · intro i; fin_cases i
      · exact hs
      · rfl
    · intro i; fin_cases i
      · exact Function.update_self ..
      · rfl
    · intro j hj
      rcases j with (k | b)
      · have hn : k ≠ src := fun he => hj 0 (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b with | true => rfl | false => exact (hj 1 rfl).elim
  · have r := FieldDecoder.run xs.reverse [] 0
    rw [List.append_nil, hm] at r
    have hp : Function.Injective (fieldPorts dst) := by
      intro i j h; cases i <;> cases j <;> simp_all [fieldPorts]
    have hn : ∀ q, finished q = true → (FieldDecoder.code q).returns = true := by
      intro q h; cases q <;> simp_all [finished, FieldDecoder.code, StackOp.returns]
    apply FiniteRoutine.runs_ofStackCode_framed (ports := fieldPorts dst) (normal := finished)
      hp rfl rfl hn r
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact (Function.update_of_ne hd.symm ..).trans ht
    · intro i; cases i with
      | input | scratch => rfl
      | count => exact Function.update_self ..
    · intro j hj
      rcases j with (k|b)
      · have hn : k ≠ dst := fun he => hj .count (congrArg Sum.inl he.symm)
        exact Function.update_of_ne hn ..
      · cases b
        · exact (hj .input rfl).elim
        · exact (hj .scratch rfl).elim

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLeafRead.lean
section

/-! # Emitting fixed instructions and indexed reads on the reversed bytecode stack

The fixed case consumes the instruction bits in their original order. For a
computed read offset, the generator privately decodes its binary magnitude,
then emits the instruction tag, the unary offset, and the terminating zero.
Neither emitter traverses any bytecode accumulated before the call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

private def reverseOnto {K : Type} (src dst : K) : Fragment K :=
  Fragment.plain (Structured.lower (reverse src dst))

private theorem reverseOnto_run {K : Type} [DecidableEq K] {src dst : K} (hd : src ≠ dst)
    (s : Stacks K) :
    ∃ t ≤ 4*(s src).length+2, (reverseOnto src dst).Runs t s
      (Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)) := by
  obtain ⟨t, ht, hr⟩ := Structured.run (eval_reverse hd s)
  exact ⟨t, by omega, Fragment.runs_plain hr⟩

/-- Copy an entire literal instruction from the row to the reversed output stream. -/
def fixedLeaf : Fragment IO := reverseOnto .row .out

/-- The time for a literal instruction depends only on the number of bits emitted. -/
theorem fixedLeaf_run (bits env out : List Bool) :
    ∃ t ≤ 4*bits.length+2, fixedLeaf.Runs t (io bits env out) (io [] env (bits.reverse ++ out)) := by
  obtain ⟨t, ht, hr⟩ := reverseOnto_run (src := IO.row) (dst := IO.out) (by decide) (io bits env out)
  refine ⟨t, ht, ?_⟩
  unfold fixedLeaf
  convert hr using 1
  funext j
  cases j <;> simp [io]

private abbrev Ports := IO ⊕ Unit
private abbrev rowPort : Ports := .inl .row
private abbrev outPort : Ports := .inl .out
private abbrev countPort : Ports := .inr ()

private def state (r e o c : List Bool) : Stacks Ports :=
  Sum.elim (io r e o) fun _ => c

private theorem setRow (r e o c x : List Bool) :
    Function.update (state r e o c) rowPort x = state x e o c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, rowPort]
  · simp [state, rowPort]

private theorem setCount (r e o c x : List Bool) :
    Function.update (state r e o c) countPort x = state r e o x := by
  funext i
  rcases i with j | ⟨⟩ <;> simp [state, countPort]

private theorem setOut (r e o c x : List Bool) :
    Function.update (state r e o c) outPort x = state r e x c := by
  funext i
  rcases i with j | ⟨⟩
  · cases j <;> simp [state, io, outPort]
  · simp [state, outPort]

private def pushOut (b : Bool) : Fragment Ports :=
  Fragment.plain (.ofRoutine (Routine.push outPort b))

private theorem pushOut_run (b : Bool) (r e o c : List Bool) :
    (pushOut b).Runs 1 (state r e o c) (state r e (b::o) c) := by
  have h := Routine.runs_push outPort b (state r e o c)
  rw [setOut] at h
  exact Fragment.runs_plain h

private def readHeader : Fragment Ports :=
  (pushOut true).seq ((pushOut true).seq (pushOut false))

private theorem readHeader_run (r e o c : List Bool) :
    readHeader.Runs 3 (state r e o c) (state r e (false::true::true::o) c) :=
  Fragment.runs_seq _ _ (pushOut_run true ..) (Fragment.runs_seq _ _ (pushOut_run true ..) (pushOut_run false ..))

private def emitRead : Fragment IO :=
  ((loopBound rowPort countPort).seq (readHeader.seq ((reverseOnto countPort outPort).seq (pushOut false)))).hide

private theorem emitRead_run (k : ℕ) (e o : List Bool) :
    ∃ t ≤ (7*k+8)*k.bits.length+4*k+9, emitRead.Runs t (io k.bits e o)
      (io [] e ((Op.read k).bits.reverse ++ o)) := by
  obtain ⟨a, ha, hdecode⟩ := loopBound_run (src := rowPort) (dst := countPort) (by decide)
    (state k.bits e o []) k rfl rfl
  rw [setRow, setCount] at hdecode
  let tag := false :: true :: true :: o
  obtain ⟨b, hb, htransfer⟩ := reverseOnto_run (src := countPort) (dst := outPort) (by decide)
    (state [] e tag (List.replicate k true))
  rw [setCount, setOut] at htransfer
  change b ≤ 4*(List.replicate k true).length+2 at hb
  rw [List.length_replicate] at hb
  change (reverseOnto countPort outPort).Runs b _ (state [] e ((List.replicate k true).reverse ++ tag) []) at htransfer
  rw [List.reverse_replicate] at htransfer
  have hlast := pushOut_run false [] e (List.replicate k true ++ tag) []
  have eqBits : false :: (List.replicate k true ++ tag) = (Op.read k).bits.reverse ++ o := by
    simp [Op.bits, tag, List.append_assoc]
  rw [eqBits] at hlast
  refine ⟨a+(3+(b+1)), by omega, Fragment.runs_hide ?_⟩
  exact Fragment.runs_seq _ _ hdecode (Fragment.runs_seq _ _ (readHeader_run ..)
    (Fragment.runs_seq _ _ htransfer hlast))

/-- Evaluate the address from the row and emit one unary-offset read instruction. -/
def readLeaf (evaluator : Fragment IO) : Fragment IO := evaluator.seq emitRead

/-- An indexed read pays for evaluating the address, decoding it to unary and
emitting that many markers. Its enclosing environment is preserved. -/
theorem readLeaf_run (evaluator : Fragment IO) (payload env out : List Bool) (k : ℕ) {te : ℕ}
    (he : evaluator.Runs te (io payload env out) (io k.bits env out)) :
    ∃ t ≤ te+(7*k+8)*k.bits.length+4*k+9, (readLeaf evaluator).Runs t
      (io payload env out) (io [] env ((Op.read k).bits.reverse ++ out)) := by
  obtain ⟨b, hb, hr⟩ := emitRead_run k env out
  exact ⟨te+b, by omega, Fragment.runs_seq _ _ he hr⟩

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellLoopIteration.lean
section

/-! # Executing one repetition of a sparse private command block

The body stays in one persistent private stack. The current binary index is prepended to
a working copy of the enclosing environment, and the child sees only the copied body,
its extended environment, and the shared reverse-output stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Private registers of one active loop, independent of its trip count. -/
inductive Aux where
  | limit | remaining | index | callRow | callEnv | temp
  deriving DecidableEq

instance : Fintype Aux := derive_fintype% _

/-- Local and enclosing ports used by a loop dispatch. -/
abbrev Ports := IO ⊕ Aux

/-- Stack contents at boundaries inside a repeated invocation. -/
structure Frame where
  /-- Compact repeated command body. -/
  row : List Bool
  /-- Encoded enclosing counter list. -/
  env : List Bool
  /-- Emitted instructions in reverse bit order. -/
  out : List Bool
  /-- Expression staging register. -/
  limit : List Bool := []
  /-- Number of outstanding copies, in unary. -/
  remaining : List Bool := []
  /-- Binary ordinal of the current copy. -/
  index : List Bool := []
  /-- Body copy passed to the child. -/
  callRow : List Bool := []
  /-- Lexical environment passed to the child. -/
  callEnv : List Bool := []
  /-- Temporary copy of the index to frame. -/
  temp : List Bool := []

/-- Port interpretation at an actual loop boundary. -/
def Frame.store (f : Frame) : Stacks Ports
  | .inl .row => f.row
  | .inl .env => f.env
  | .inl .out => f.out
  | .inr .limit => f.limit
  | .inr .remaining => f.remaining
  | .inr .index => f.index
  | .inr .callRow => f.callRow
  | .inr .callEnv => f.callEnv
  | .inr .temp => f.temp

/-- Change one named stack, with the remaining contents kept verbatim. -/
def Frame.set (f : Frame) (k : Ports) (w : List Bool) : Frame :=
  match k with
  | .inl .row => {f with row := w}
  | .inl .env => {f with env := w}
  | .inl .out => {f with out := w}
  | .inr .limit => {f with limit := w}
  | .inr .remaining => {f with remaining := w}
  | .inr .index => {f with index := w}
  | .inr .callRow => {f with callRow := w}
  | .inr .callEnv => {f with callEnv := w}
  | .inr .temp => {f with temp := w}

theorem Frame.update_store (f : Frame) (k : Ports) (w : List Bool) :
    Function.update f.store k w = (f.set k w).store := by
  funext i
  rcases k with k | k <;> rcases i with i | i <;> cases k <;> cases i <;> simp [store,set]

/-- Child port routing at a loop iteration. -/
def childPorts : IO → Ports
  | .row => .inr .callRow
  | .env => .inr .callEnv
  | .out => .inl .out

private theorem childPorts_inj : Function.Injective childPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [childPorts]

/-- A complete repeat body, down to deterministic stack instructions. -/
def iteration (child : Fragment IO) : Fragment Ports :=
  (Fragment.copyWord (.inl .row) (.inr .callRow)).seq <|
  (Fragment.copyWord (.inl .env) (.inr .callEnv)).seq <|
  (Fragment.copyWord (.inr .index) (.inr .temp)).seq <|
  (Fragment.prepend (.inr .temp) (.inr .callEnv)).seq <|
  (child.mount childPorts).seq <|
  (Fragment.erase (.inr .callEnv)).seq (Fragment.advance (.inr .index))

/-- The repeat body adds a linear allowance in the copied fields and binary index. -/
def overhead (body env : List Bool) (i : ℕ) : ℕ := 120*(body.length+env.length+i.bits.length+1)+120

/-- One iteration runs its child on the current index and leaves the next canonical index,
including at a binary carry. The saved body and all remaining iteration markers survive. -/
theorem iteration_run (child : Fragment IO) (body env out newOut remain : List Bool)
    (i : ℕ) {t : ℕ} (hchild : child.Runs t (io body (codeWord i.bits ++ env) out)
      (io [] (codeWord i.bits ++ env) newOut)) :
    let f : Frame := {row := body,env := env,out := out,remaining := remain,index := i.bits}
    ∃ d ≤ overhead body env i + t,
      (iteration child).Runs d f.store ({f with out := newOut, index := (i+1).bits}).store := by
  intro f
  let f₁ : Frame := {f with callRow := body}
  let f₂ : Frame := {f₁ with callEnv := env}
  let f₃ : Frame := {f₂ with temp := i.bits}
  let f₄ : Frame := {f₃ with temp := [], callEnv := codeWord i.bits ++ env}
  let f₅ : Frame := {f₄ with callRow := [], out := newOut}
  let f₆ : Frame := {f₅ with callEnv := []}
  obtain ⟨a,ha,ra⟩ := Fragment.copyWord_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .callRow) (by simp) f.store
  rw [Frame.update_store] at ra
  obtain ⟨b,hb,rb⟩ := Fragment.copyWord_run (src := (Sum.inl IO.env : Ports)) (dst := .inr .callEnv) (by simp) f₁.store
  rw [Frame.update_store] at rb
  obtain ⟨c,hc,rc⟩ := Fragment.copyWord_run (src := (Sum.inr Aux.index : Ports)) (dst := .inr .temp) (by simp) f₂.store
  rw [Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := Fragment.prepend_run (src := (Sum.inr Aux.temp : Ports)) (dst := .inr .callEnv) (by simp) f₃.store
  rw [Frame.update_store,Frame.update_store] at rd
  have re : (child.mount childPorts).Runs t f₄.store f₅.store := by
    apply child.runs_mount childPorts_inj hchild
    · intro k; cases k <;> rfl
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k|k <;> cases k <;> first | rfl | exact (hk .out rfl).elim | exact (hk .row rfl).elim
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .callEnv) f₅.store
  rw [Frame.update_store] at rg
  obtain ⟨j,hj,rj⟩ := Fragment.advance_run (.inr .index) f₆.store i rfl
  rw [Frame.update_store] at rj
  refine ⟨a+(b+(c+(d+(t+(g+j))))), ?_, ?_⟩
  · simp only [Frame.store, f, f₁, f₂, f₃, f₄, f₅, List.length_nil, mul_zero, add_zero,
      List.length_append, codeWord_length] at ha hb hc hd hg
    unfold overhead
    omega
  · exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ re (Fragment.runs_seq _ _ rg rj)))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketReader.lean
section

/-! # Finite-stack readers of literal cell-packet prefixes

Each reader consumes its own prefix and appends its canonical output in reverse order on an
independent stack. Three counter stacks suffice for the nested length-prefixed lists in the
packet. The running-time bound charges only the consumed prefix. An enclosing reader can keep
its loop count live across every child call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

/-- Public input, reverse output, three word-processing registers, and bounded nesting slots. -/
inductive Register where
  | input | output | control | digits | scratch | counter (k : Fin 3)
  deriving DecidableEq, Fintype

/-- Canonical state at a reader boundary. The caller owns the unused counter stacks. -/
def bank (src out : List Bool) (ct : Fin 3 → List Bool) : Store Register
  | .input => src
  | .output => out
  | .counter k => ct k
  | _ => []

/-- Actual per-field bit serialization, preserving the marker and binary terminator. -/
def wire (ns : List ℕ) := CellMacro.Generator.records (ns.map Nat.bits)

@[simp] theorem wire_nil : wire [] = [] := rfl

@[simp] theorem wire_cons (n : ℕ) (ns : List ℕ) :
    wire (n::ns) = true :: (codeWord n.bits ++ wire ns) := rfl

@[simp] theorem wire_append (ns ms : List ℕ) : wire (ns++ms) = wire ns ++ wire ms := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [ih, List.append_assoc]

/-- A program on fixed finite stacks; the declared counter slots are its only additional
clean-register requirements. The output accumulator and unread suffix may have any length. -/
structure Reader {α : Type} (src dst : α → List Bool) (clean : Finset (Fin 3)) where
  /-- Static finite program. -/
  program : Program Register
  /-- Absolute factor in its quadratic prefix-length clock. -/
  scale : ℕ
  /-- Exact operational behavior on any correctly serialized prefix. -/
  runs (a : α) (rest out : List Bool) (ct : Fin 3 → List Bool) (h : ∀ k ∈ clean, ct k = []) :
    ∃ c ≤ scale * ((src a).length+1)^2,
      Runs program (bank (src a ++ rest) out ct) (bank rest ((dst a).reverse ++ out) ct) c

namespace Reader

variable {α β : Type} {src dst src' dst' : α → List Bool} {K L : Finset (Fin 3)}

/-- Transport both physical encodings by pointwise equality. -/
def castCode (p : Reader src dst K) (hs : ∀ a, src a = src' a) (hd : ∀ a, dst a = dst' a) :
    Reader src' dst' K :=
  ⟨p.program,p.scale,fun a rest out ct h => by simpa only [← hs a, ← hd a] using p.runs a rest out ct h⟩

/-- Use a verified physical routine on a component of a structured payload. -/
def on (p : Reader src dst K) (f : β → α) : Reader (src ∘ f) (dst ∘ f) K :=
  ⟨p.program,p.scale,fun b => p.runs (f b)⟩

/-- Two consecutive prefix readers emit their outputs in chronological order. -/
def followed (p : Reader src dst K) (q : Reader src' dst' L) :
    Reader (fun a => src a ++ src' a) (fun a => dst a ++ dst' a) (K ∪ L) where
  program := .seq p.program q.program
  scale := p.scale+q.scale
  runs a rest out ct h := by
    obtain ⟨u,hu,ru⟩ := p.runs a (src' a ++ rest) out ct (fun k hk => h k (Finset.mem_union_left _ hk))
    obtain ⟨v,hv,rv⟩ := q.runs a rest ((dst a).reverse ++ out) ct (fun k hk => h k (Finset.mem_union_right _ hk))
    refine ⟨v+u,?_,?_⟩
    · simp only [List.length_append, Nat.add_mul]
      have hp := Nat.mul_le_mul_left p.scale (Nat.pow_le_pow_left (show (src a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      have hq := Nat.mul_le_mul_left q.scale (Nat.pow_le_pow_left (show (src' a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      omega
    · simpa only [List.append_assoc, List.reverse_append] using Runs.seq ru rv

/-- Emit a finite constant while leaving the input untouched. -/
def literal (w : List Bool) : Reader (fun _ : α => []) (fun _ => w) ∅ where
  program := pushWord .output w.reverse
  scale := w.length+1
  runs a rest out ct _ := by
    refine ⟨w.length+1,by simp,?_⟩
    have hr := pushWord_runs Register.output w.reverse (bank rest out ct)
    have he : Function.update (bank rest out ct) Register.output (w.reverse ++ out) = bank rest (w.reverse ++ out) ct := by
      funext k; cases k <;> rfl
    simpa only [List.nil_append, List.length_reverse, he, bank] using hr

/-- Strengthening the clean-counter precondition reuses the identical program and clock. -/
def reserve (p : Reader src dst K) (h : K ⊆ L) : Reader src dst L :=
  ⟨p.program,p.scale,fun a rest out ct hc => p.runs a rest out ct (fun k hk => hc k (h hk))⟩

end Reader

/-- A static expansion of each output symbol; a product or list frame adds one quote layer. -/
abbrev Emit := Bool → List Bool

/-- Push one CQF quote layer inside the current output-bit expansion. -/
def underQuote (emit : Emit) (b : Bool) : List Bool := emit true ++ emit b

/-- Translate the first component of a CQF pair and its delimiter at the parent quote depth. -/
theorem flatMap_quote (emit : Emit) (w : List Bool) :
    (quoteBits w).flatMap emit = w.flatMap (underQuote emit) ++ emit false := by
  induction w with
  | nil => simp
  | cons b bs ih => simp [ih, underQuote, List.append_assoc]

/-- Complete records as a list of nonempty prefixes have at least one bit per element. -/
theorem length_le_flat {α : Type} (src : α → List Bool) (xs : List α)
    (hp : ∀ x, 0 < (src x).length) : xs.length ≤ (xs.flatMap src).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := hp a
    omega

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketReadScalar.lean
section

/-! # Reading the actual binary word framing of a sparse packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)


private def view (s : Store Register) (dst : Register) (src acc token : List Bool) :=
  Function.update (Function.update (Function.update s Register.input src) dst acc) Register.control token

private theorem write_source (s : Store Register) (dst : Register) (hd : dst ≠ Register.input)
    (src acc token xs : List Bool) : Function.update (view s dst src acc token) Register.input xs = view s dst xs acc token := by
  funext k; by_cases hi : k = Register.input <;> by_cases h : k = dst <;> simp_all [view, Function.update]

private theorem write_target (s : Store Register) (dst : Register) (hd : dst ≠ Register.control)
    (src acc token xs : List Bool) : Function.update (view s dst src acc token) dst xs = view s dst src xs token := by
  funext k; by_cases h : k = dst <;> simp_all [view, Function.update]

private theorem write_token (s : Store Register) (dst : Register) (src acc token xs : List Bool) :
    Function.update (view s dst src acc token) Register.control xs = view s dst src acc xs := Function.update_idem ..

private def part (dst : Register) (emit : Emit) (b : Bool) : Program Register :=
  .seq (pushWord dst (emit b).reverse) (.push Register.control true)

private def tick (dst : Register) (emit : Emit) : Program Register :=
  .cases Register.input .skip (.cases Register.input .skip (part dst emit false) (part dst emit true)) .skip

private def wordLoop (dst : Register) (emit : Emit) : Program Register :=
  .loop Register.control (tick dst emit) (tick dst emit)

private def cost (emit : Emit) : List Bool → ℕ
  | [] => 4
  | b :: bs => cost emit bs + (emit b).length + 5

private theorem part_run (s : Store Register) (dst : Register) (hd : dst ≠ Register.control)
    (emit : Emit) (b : Bool) (src acc : List Bool) :
    Runs (part dst emit b) (view s dst src acc []) (view s dst src ((emit b).reverse ++ acc) [true])
      ((emit b).length+2) := by
  have hr := pushWord_runs dst (emit b).reverse (view s dst src acc [])
  simp only [view, Function.update_of_ne hd, Function.update_self, List.length_reverse] at hr
  change Runs _ _ (Function.update (view s dst src acc []) dst _) _ at hr
  rw [write_target s dst hd] at hr
  have ht := Runs.push (view s dst src ((emit b).reverse ++ acc) []) Register.control true
  rw [write_token] at ht
  change Runs _ _ (view s dst src ((emit b).reverse ++ acc) [true]) _ at ht
  have h := Runs.seq hr ht
  rw [show 1 + ((emit b).length+1) = (emit b).length+2 by omega] at h
  exact h

private theorem loop_run (s : Store Register) (dst : Register) (hi : dst ≠ Register.input) (hc : dst ≠ Register.control)
    (emit : Emit) (bs rest acc : List Bool) :
    Runs (wordLoop dst emit) (view s dst (codeWord bs ++ rest) acc [true])
      (view s dst rest ((bs.flatMap emit).reverse ++ acc) []) (cost emit bs) := by
  induction bs generalizing acc with
  | nil =>
    let u := view s dst (true :: rest) acc []
    have hr : Runs (tick dst emit) u (view s dst rest acc []) 2 := by
      apply Runs.cases_true (xs := rest)
      · simp [u,view,hi.symm]
      · simpa only [u,write_source s dst hi] using Runs.skip (view s dst rest acc [])
    apply Runs.loop_true (xs := []) (a := 2) (b := 1)
    · rfl
    · simpa only [u, codeWord, List.singleton_append, write_token] using hr
    · exact Runs.loop_nil rfl
  | cons b bs ih =>
    let src := codeWord bs ++ rest
    have hr : Runs (tick dst emit) (view s dst (false::b::src) acc [])
        (view s dst src ((emit b).reverse ++ acc) [true]) ((emit b).length+4) := by
      apply Runs.cases_false (xs := b::src)
      · simp [view,hi.symm]
      · rw [write_source s dst hi]
        cases b with
        | false => apply Runs.cases_false (xs := src) (by simp [view,hi.symm]); rw [write_source s dst hi]; exact part_run s dst hc emit false src acc
        | true => apply Runs.cases_true (xs := src) (by simp [view,hi.symm]); rw [write_source s dst hi]; exact part_run s dst hc emit true src acc
    have ht := ih ((emit b).reverse ++ acc)
    have hh := Runs.loop_true (p := tick dst emit) (xs := []) (s := view s dst (false::b::src) acc [true])
      (by rfl : view s dst (false::b::src) acc [true] Register.control = true :: []) (by simpa only [write_token] using hr) ht
    simpa only [src, cost, wordLoop, codeWord, List.cons_append, List.flatMap_cons,
      List.reverse_append, List.append_assoc, Nat.add_assoc] using hh

private theorem cost_bound (emit : Emit) (w : List Bool) :
    cost emit w+2 ≤ (max (emit false).length (emit true).length+6)*(w.length+1) := by
  induction w with
  | nil => simp [cost]
  | cons b bs ih =>
    have hb : (emit b).length ≤ max (emit false).length (emit true).length := by cases b <;> simp
    simp only [cost, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- Parse one row marker, its quoted binary payload and its terminator. The supplied static
map expands each payload bit directly to the appropriate output framing. -/
def readScalarCode (dst : Register) (emit : Emit) : Program Register :=
  .cases Register.input .skip .skip (.seq (.push Register.control true) (wordLoop dst emit))

/-- The scalar reader preserves the suffix, emits exactly the payload bits and returns its
control stack to empty. It can instead load the reversed payload onto the digit scratch stack. -/
theorem readScalarCode_runs (s : Store Register) (dst : Register) (hi : dst ≠ Register.input) (hc : dst ≠ Register.control)
    (emit : Emit) (w rest : List Bool) (hsrc : s Register.input = true :: (codeWord w ++ rest)) (hctrl : s Register.control = []) :
    ∃ c ≤ (max (emit false).length (emit true).length + 6)*(w.length+1),
    Runs (readScalarCode dst emit) s
      (Function.update (Function.update s Register.input rest) dst ((w.flatMap emit).reverse ++ s dst)) c := by
  have hv (src out : List Bool) : view s dst src out [] = Function.update (Function.update s Register.input src) dst out := by
    funext k; by_cases hk : k = Register.control <;> simp_all [view,Function.update, hc.symm]
  have hu : Function.update s Register.input (codeWord w ++ rest) = view s dst (codeWord w ++ rest) (s dst) [] := by
    rw [hv]
    have he : Function.update s Register.input (codeWord w ++ rest) dst = s dst := Function.update_of_ne hi ..
    rw [← he, Function.update_eq_self]
  have hr := loop_run s dst hi hc emit w rest (s dst)
  rw [hv] at hr
  have ht := Runs.push (view s dst (codeWord w ++ rest) (s dst) []) Register.control true
  rw [write_token] at ht
  change Runs _ _ (view s dst (codeWord w ++ rest) (s dst) [true]) _ at ht
  refine ⟨cost emit w+2,?_,?_⟩
  · exact cost_bound emit w
  · apply Runs.cases_true hsrc
    rw [hu]
    exact Runs.seq ht hr

/-- Uniform streaming reader for a scalar in the outer packet. -/
def scalarReader (emit : Emit) :
    Reader (fun n : ℕ => wire [n]) (fun n => n.bits.flatMap emit) ∅ where
  program := readScalarCode Register.output emit
  scale := max (emit false).length (emit true).length + 6
  runs n rest out ct _ := by
    let s := bank (wire [n] ++ rest) out ct
    obtain ⟨c,hc,hr⟩ := readScalarCode_runs s Register.output (by decide) (by decide) emit n.bits rest
      (by simp [s,bank]) rfl
    refine ⟨c,hc.trans (Nat.mul_le_mul_left _ ?_),?_⟩
    · simp [wire, CellMacro.Generator.records]
      nlinarith [Nat.zero_le (n.bits.length^2)]
    · convert hr using 1
      funext k; cases k <;> rfl

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellCQFCost.lean
section

/-! # Input-specific execution time of private Boolean-stack subroutines

The polynomial bundled with a procedure bounds every input of the specified length.
For the cell compiler, composition is charged at the actual intermediate words and only
the selected branch is executed. These bounds refer to runs of the installed program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f g : A → B}

/-- A clean execution of a procedure on one particular encoded input. -/
abbrev Ticks (p : Procedure ea eb f) (a : A) (t : ℕ) : Prop :=
  Runs p.program (singletonStore p.input (ea a)) (singletonStore p.output (eb (f a))) t

private theorem exists_ticks (p : Procedure ea eb f) (a : A) : ∃ t, Ticks p a t := by
  obtain ⟨t,_,ht⟩ := p.runs a
  exact ⟨t,ht⟩

/-- Actual number of finite-program transitions on this specific input. -/
noncomputable def cost (p : Procedure ea eb f) (a : A) : ℕ := by
  classical
  exact Nat.find (exists_ticks p a)

/-- The input-specific clock always comes with a clean operational derivation. -/
theorem ticks_cost (p : Procedure ea eb f) (a : A) : Ticks p a (cost p a) := by
  classical
  exact Nat.find_spec (exists_ticks p a)

/-- Any derived operational run is an upper bound for the input-specific clock. -/
theorem cost_le_of_ticks (p : Procedure ea eb f) {a : A} {t : ℕ} (h : Ticks p a t) : cost p a ≤ t := by
  classical
  exact Nat.find_min' (exists_ticks p a) h

/-- The declared worst-case polynomial remains available for genuinely small primitive inputs. -/
theorem cost_le_bound (p : Procedure ea eb f) (a : A) : cost p a ≤ p.bound.eval (ea a).length := by
  obtain ⟨t,ht,run⟩ := p.runs a
  exact (cost_le_of_ticks p run).trans ht

/-- Reuse the identical finite program on a single specified argument. The polynomial
certificate is the constant true time of this input. This permits reusing checked wrapper
bounds locally while charging the actual length of every intermediate word. -/
noncomputable def atInput (p : Procedure ea eb f) (a : A) :
    Procedure (fun _ : Unit => ea a) (fun _ : Unit => eb (f a)) (id : Unit → Unit) where
  K := p.K
  finiteK := p.finiteK
  decideK := p.decideK
  input := p.input
  output := p.output
  program := p.program
  bound := Polynomial.C (cost p a)
  runs _ := ⟨cost p a, by simp, ticks_cost p a⟩

/-- Rewriting the denotation leaves the installed procedure and exact clock untouched. -/
@[simp] theorem cost_congrFun (p : Procedure ea eb f) (h : ∀ a, f a = g a) (a : A) :
    cost (p.congrFun h) a = cost p a := by
  apply le_antisymm
  · apply cost_le_of_ticks
    change Runs p.program _ (singletonStore p.output (eb (g a))) _
    rw [← h a]
    exact ticks_cost p a
  · apply cost_le_of_ticks
    have ht := ticks_cost (p.congrFun h) a
    change Runs p.program _ (singletonStore p.output (eb (g a))) _ at ht
    rwa [← h a] at ht

/-- The actual word produced by the first procedure is what the composition copies.
All other transition counts add. -/
theorem cost_comp {C : Type} {ec : C → List Bool} {g : B → C} (q : Procedure eb ec g)
    (p : Procedure ea eb f) (a : A) :
    cost (q.comp p) a ≤ cost q (f a) + (4*(eb (f a)).length+2) + cost p a := by
  have hp := (ticks_cost p a).relabel (joinLeft p.K q.K) (fun _ => [])
  have hq := (ticks_cost q (f a)).relabel (joinRight p.K q.K) (fun _ => [])
  simp only [overlay_singleton] at hp hq
  have move := moveWord_runs (K := p.K ⊕ (q.K ⊕ Unit)) (Sum.inl p.output) (Sum.inr (Sum.inl q.input))
    (Sum.inr (Sum.inr ())) (by simp) (by simp) (by simp) (eb (f a))
  exact cost_le_of_ticks (q.comp p) (Runs.seq hp (Runs.seq move hq))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  Ticks
  cost
  ticks_cost
  cost_le_of_ticks
  cost_le_bound
  atInput
  cost_congrFun
  cost_comp)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBoxOrdinal.lean
section

/-! # Stable box numbers inside a merged cell

A site contributes its one-copy box list once, independently of the number of
invocations. A stable same-owner scan of these list lengths gives the site's
first box number in the cell packet. Both inherited lists and empty sites use
the same allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped BigOperators

variable {s k w : ℕ} {α : Type*}

private def entries (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :=
  List.ofFn fun i => if owner i = cell then boxes i else []

/-- One cell's merged box table in increasing public site-row order. -/
def table (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) : List α :=
  (entries owner boxes cell).flatten

/-- The first merged ordinal reserved for a site. -/
def base (owner count : Fin s → ℕ) (v : Fin s) : ℕ :=
  ∑ i, if owner i = owner v ∧ i < v then count i else 0

/-- The stable table is the concatenation of the sites owned by this cell. -/
theorem table_eq_filtered (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    table owner boxes cell = ((List.finRange s).filter fun i => owner i = cell).flatMap boxes := by
  unfold table entries
  rw [List.ofFn_eq_map]
  generalize List.finRange s = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases he : owner i = cell <;> simp [he,ih]

/-- The directory's public count includes all local list entries, even unused ones. -/
theorem table_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    (table owner boxes cell).length = ∑ i, if owner i = cell then (boxes i).length else 0 := by
  simp only [table,entries,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  apply Finset.sum_congr rfl
  intro i _
  split <;> rfl

private theorem before_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) :
    ((entries owner boxes (owner v)).take v.val).flatten.length =
      base owner (fun i => (boxes i).length) v := by
  rw [entries,List.length_flatten,List.map_take,List.map_ofFn,List.sum_take_ofFn,Finset.sum_filter,base]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < v <;> by_cases he : owner i = owner v <;> simp [h,he]

private theorem split_table (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) :
    let rows := entries owner boxes (owner v)
    table owner boxes (owner v) = (rows.take v.val).flatten ++
      (boxes v ++ (rows.drop (v.val+1)).flatten) := by
  intro rows
  have h : v.val < rows.length := by simp [rows,entries]
  have hv : rows[v.val] = boxes v := by simp [rows,entries]
  rw [← hv,← List.flatten_cons,← List.drop_eq_getElem_cons h,← List.flatten_append,List.take_append_drop]
  rfl

/-- Every local ordinal, relocated by the site prefix, lies in the merged table. -/
theorem index_lt (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) (j : Fin (boxes v).length) :
    base owner (fun i => (boxes i).length) v + j.val < (table owner boxes (owner v)).length := by
  rw [split_table,List.length_append,List.length_append,← before_length]
  have := j.isLt
  omega

/-- Reading the relocated number in the cell retrieves exactly the site's original entry. -/
theorem table_get (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) (j : Fin (boxes v).length) :
    (table owner boxes (owner v))[base owner (fun i => (boxes i).length) v + j.val]? =
      some ((boxes v).get j) := by
  rw [split_table,← before_length,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left j.isLt]
  exact getElem?_pos (boxes v) j.val j.isLt

/-- Input bit rows carry the owning cell and the number of one-copy box entries. -/
abbrev Input (s k w : ℕ) := Fin s × (Fin k ⊕ Fin w)

private def slot (s : ℕ) : Fin s ↪ Fin (2^Nat.clog 2 s) :=
  Fin.castLEEmb (Nat.le_pow_clog (by decide) _)

private def pad (u : Stable.Input (Nat.clog 2 s) k w) : Input s k w ⊕ Unit :=
  if h : u.1.val < s then .inl (⟨u.1.val,h⟩,u.2) else .inr ()

private noncomputable def source (s k w : ℕ) : Frame (Input s k w) (Stable.Input (Nat.clog 2 s) k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select pad

/-- Public Boolean circuit returning a base box number at each real site row. -/
noncomputable def frame (s k w : ℕ) : Frame (Input s k w) (Fin s × Fin w) :=
  ((Stable.frame (Nat.clog 2 s) k w).subst (source s k w)).select fun ij => (slot s ij.1,ij.2)

/-- Stable-sort and scan gates per padded site. -/
def laneCost (b k w : ℕ) : ℕ :=
  ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)

/-- The number of gates is linear in sites times a polynomial in the binary word widths. -/
theorem frame_size (s k w : ℕ) :
    (frame s k w).size ≤ 2 + 2*(s+1)*laneCost (Nat.clog 2 s) k w := by
  have h := Frame.step_size_le (Frame.initial (id : Input s k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  have hs : (source s k w).size ≤ 1 := by simpa [source] using h
  have hp : 2^Nat.clog 2 s ≤ 2*(s+1) := by
    by_cases hn : s = 0
    · simp [hn]
    · have hlt := layout_size (Fin s) (Fin 0) (by simpa using Nat.pos_of_ne_zero hn)
      simp only [Fintype.card_fin,Nat.add_zero] at hlt
      omega
  have hf : (Stable.frame (Nat.clog 2 s) k w).size ≤ 1 + 2^Nat.clog 2 s*laneCost (Nat.clog 2 s) k w :=
    Stable.frame_size _ _ _
  simp only [frame,Frame.select_size,Frame.subst_size]
  have hm := Nat.mul_le_mul_right (laneCost (Nat.clog 2 s) k w) hp
  omega

/-- Decoded owner word of one real input row. -/
def ownerWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inl j)

/-- Decoded one-copy box count, independent of the multiplicity of the local tensor. -/
def countWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inr j)

private theorem source_key (x : Input s k w → Bool) (i : Fin s) :
    Stable.key ((source s k w).eval x) (slot s i) = ownerWord x i := by
  simp [Stable.key,source,slot,pad,ownerWord,i.isLt]

private theorem source_count (x : Input s k w → Bool) (i : Fin s) :
    Stable.weight ((source s k w).eval x) (slot s i) = countWord x i := by
  simp [Stable.weight,source,slot,pad,countWord,i.isLt]

private theorem selected_sum (x : Input s k w → Bool) (pick : Fin (2^Nat.clog 2 s) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source s k w).eval x) i else 0) =
      ∑ u, if pick (slot s u) then countWord x u else 0 := by
  symm
  apply Fintype.sum_of_injective (slot s) (slot s).injective
  · intro i hi
    have hn : ¬ i.val < s := fun h => hi ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    have hzero : ∀ a, value (fun _ : Fin a => false) = 0 := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih => simp [value,ih]
    simp [Stable.weight,source,pad,hn,StatementCircuit.Expr.eval,hzero]
  · intro u
    rw [source_count]

/-- Two stable sorts and a segmented scan give the first ordinal of each input site. -/
theorem frame_value (x : Input s k w → Bool)
    (fits : ∀ c, (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w) (v : Fin s) :
    value (fun j => (frame s k w).eval x (v,j)) = base (ownerWord x) (countWord x) v := by
  let y := (source s k w).eval x
  have hfit (c : ℕ) : bucket (Stable.key y) (Stable.weight y) c < 2^w := by
    unfold bucket
    rw [selected_sum x (fun i => Stable.key y i = c)]
    simpa only [y,source_key] using fits c
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hfit,selected_sum x (fun i => Stable.key y i = Stable.key y (slot s v) ∧ i < slot s v)]
  simp only [y,source_key]
  rfl

/-- The actual public frame's number selects the intended box in the merged packet. -/
theorem frame_getD (x : Input s k w → Bool) (owner : Fin s → ℕ) (boxes : Fin s → List α)
    (ho : ∀ i, ownerWord x i = owner i) (hc : ∀ i, countWord x i = (boxes i).length)
    (room : ∀ c, (table owner boxes c).length < 2^w) (v : Fin s) (j : Fin (boxes v).length) (d : α) :
    (table owner boxes (owner v)).getD (value (fun b => (frame s k w).eval x (v,b)) + j.val) d =
      (boxes v).get j := by
  have hfit (c : ℕ) : (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w := by
    simpa only [ho,hc,table_length] using room c
  rw [frame_value x hfit,funext ho,funext hc,List.getD_eq_getElem?_getD,table_get,Option.getD_some]

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end
