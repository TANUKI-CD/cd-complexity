-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.CellPacketReadTags
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.CellGeneratorDepth
import OAI.Computability.QuantumFactoring.BitStackIncrement
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.QuantumFactoring.RawListRange
import OAI.Computability.BorderVNP.CellDirectoryLiteralLoops

-- OAI/Computability/BorderVNP/CellSparseExteriorPrivate.lean
section

/-! # Fixed private stack instructions for restoring omitted external zeros -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)
open private value_bits from OAI.Computability.BorderVNP.CellPacketReadTags

private def emptyCounters : Fin 3 → List Bool := fun _ => []

private abbrev ready (src out : List Bool) := bank src out emptyCounters

private theorem replaceInput (src out xs : List Bool) (ct : Fin 3 → List Bool) :
    Function.update (bank src out ct) .input xs = bank xs out ct := by
  funext r; cases r <;> rfl

private theorem replaceOutput (src out xs : List Bool) (ct : Fin 3 → List Bool) :
    Function.update (bank src out ct) .output xs = bank src xs ct := by
  funext r; cases r <;> rfl

private def readWord (dst : Register) : Program Register :=
  .seq (.push .input true) (readScalarCode dst (fun b => [b]))

private theorem readWord_run (dst : Register) (hi : dst ≠ .input) (hc : dst ≠ .control)
    (word rest acc : List Bool) (ct : Fin 3 → List Bool) :
    ∃ c ≤ 7*(word.length+1)+1, ExactQuantumFactoring.BitStackProgram.Runs (readWord dst) (bank (codeWord word++rest) acc ct)
      (Function.update (bank rest acc ct) dst (word.reverse++bank rest acc ct dst)) c := by
  let start := bank (codeWord word++rest) acc ct
  have first := ExactQuantumFactoring.BitStackProgram.Runs.push start Register.input true
  change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update start .input (true::(codeWord word++rest))) 1 at first
  rw [replaceInput] at first
  obtain ⟨t,ht,run⟩ := readScalarCode_runs (bank (true::(codeWord word++rest)) acc ct) dst hi hc
    (fun b => [b]) word rest rfl rfl
  rw [replaceInput] at run
  have same : bank (true::(codeWord word++rest)) acc ct dst = bank rest acc ct dst := by
    cases dst <;> simp_all [bank]
  have singleton (xs : List Bool) : (xs.flatMap (fun b => [b])) = xs := by
    induction xs with | nil => rfl | cons b xs ih => simp [ih]
  rw [singleton,same] at run
  exact ⟨t+1,by simpa using Nat.add_le_add_right ht 1,ExactQuantumFactoring.BitStackProgram.Runs.seq first run⟩

private def zeros : Program Register := .loop (.counter 0) (.push .output false) (.push .output false)

private theorem zeros_run (n : ℕ) (src acc : List Bool) :
    ExactQuantumFactoring.BitStackProgram.Runs zeros (bank src acc (Function.update emptyCounters 0 (List.replicate n true)))
      (ready src (List.replicate n false++acc)) (2*n+1) := by
  induction n generalizing acc with
  | zero =>
    simpa only [zeros,Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.nil_append,show Function.update emptyCounters 0 []=emptyCounters from
      Function.update_eq_self ..] using (ExactQuantumFactoring.BitStackProgram.Runs.loop_nil (p:=.push Register.output false) (q:=.push Register.output false)
      (show ready src acc (.counter 0)=[] from rfl))
  | succ n ih =>
    let ct := Function.update emptyCounters 0 (List.replicate n true)
    let start := bank src acc (Function.update emptyCounters 0 (List.replicate (n+1) true))
    have hs : start (.counter 0)=true::List.replicate n true := by simp [start,bank,List.replicate_succ]
    have ht : Function.update start (.counter 0) (List.replicate n true) = bank src acc ct := by
      funext r
      cases r <;> simp [start,bank,ct,Function.update]
      split <;> simp_all
    have pushed := ExactQuantumFactoring.BitStackProgram.Runs.push (bank src acc ct) Register.output false
    rw [show false::bank src acc ct .output=false::acc from rfl,replaceOutput] at pushed
    have next := ih (false::acc)
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_true (p:=.push Register.output false) hs (ht.symm ▸ pushed) next
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
    simpa only [zeros,start,List.replicate_succ',List.append_assoc,List.singleton_append] using loop

/-- Consume the framed binary gap and append that many zero bits to the private
reversed dense bank. Its work may depend on the restored size. -/
def gap : Program Register := .seq (readWord .digits) (.seq (countCode 0) zeros)

theorem gap_run (n : ℕ) (rest acc : List Bool) :
    ∃ t ≤ 32*(n+1)^2, ExactQuantumFactoring.BitStackProgram.Runs gap (ready (codeWord n.bits++rest) acc)
      (ready rest (List.replicate n false++acc)) t := by
  obtain ⟨c,hc,read⟩ := readWord_run .digits (by decide) (by decide) n.bits rest acc emptyCounters
  simp only [bank,List.append_nil] at read
  obtain ⟨t,ht,ct⟩ := countCode_runs 0 n rest acc emptyCounters rfl
  have run := ExactQuantumFactoring.BitStackProgram.Runs.seq read (ExactQuantumFactoring.BitStackProgram.Runs.seq ct (zeros_run n rest acc))
  have size : n.bits.length ≤ n := (value_bits n).2
  exact ⟨_,by nlinarith only [hc,ht,size,Nat.zero_le (n^2)],run⟩

private def live : Program Register := .seq gap (readWord .output)
private def last : Program Register := .seq gap (reverseMove .input .output)

/-- Consume live fragments until the final trailing-zero marker. The remaining
raw report suffix is moved verbatim, and all temporary counters are cleared. -/
def scan : Program Register := .loop .input last live

/-- Actual private cost allowance, including the final raw-report move. -/
def cost (width : ℕ) (tail : List Bool) : ℕ → List Span → ℕ
  | pos,[] => 32*((width-pos)+1)^2+2*tail.length+3
  | pos,s::ss => 32*((s.start-pos)+1)^2+7*(s.bits.length+1)+2+cost width tail s.stop ss

/-- Exact returned stack for every legitimate sparse input. Each code word is
parsed in sequence. No private data or checked multiplicity is guessed here. -/
theorem scan_run (width : ℕ) (tail : List Bool) (ss : List Span) (pos : ℕ) (acc : List Bool) :
    ∃ t ≤ cost width tail pos ss, ExactQuantumFactoring.BitStackProgram.Runs scan (ready (encode width tail pos ss) acc)
      (ready [] ((expand width tail pos ss).reverse++acc)) t := by
  induction ss generalizing pos acc with
  | nil =>
    obtain ⟨c,hc,r⟩ := gap_run (width-pos) tail acc
    let acc' := List.replicate (width-pos) false++acc
    have rev := reverseMove_runs Register.input Register.output (by decide) (ready tail acc')
    change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update (Function.update (ready tail acc') .input []) .output (tail.reverse++acc'))
      (2*tail.length+1) at rev
    rw [replaceInput,replaceOutput] at rev
    have rlast := ExactQuantumFactoring.BitStackProgram.Runs.seq r rev
    let rest := codeWord (width-pos).bits++tail
    have popped : Function.update (ready (encode width tail pos []) acc) .input rest = ready rest acc := replaceInput ..
    have body : ExactQuantumFactoring.BitStackProgram.Runs last
        (Function.update (ready (encode width tail pos []) acc) .input rest) (ready [] (tail.reverse++acc')) (2*tail.length+1+c) := by
      rw [popped]; exact rlast
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_false (q:=live)
      (show ready (encode width tail pos []) acc .input=false::rest from rfl)
      body (ExactQuantumFactoring.BitStackProgram.Runs.loop_nil (show ready [] (tail.reverse++acc') .input=[] from rfl))
    refine ⟨1+(2*tail.length+1+c)+1,by dsimp only [cost]; omega,?_⟩
    simpa only [scan,last,expand,List.reverse_append,List.reverse_replicate,List.append_assoc,acc'] using loop
  | cons s ss ih =>
    let rem := encode width tail s.stop ss
    let a' := List.replicate (s.start-pos) false++acc
    obtain ⟨c,hc,r⟩ := gap_run (s.start-pos) (codeWord s.bits++rem) acc
    obtain ⟨u,hu,copy⟩ := readWord_run .output (by decide) (by decide) s.bits rem a' emptyCounters
    change ExactQuantumFactoring.BitStackProgram.Runs _ _ (Function.update (ready rem a') .output (s.bits.reverse++a')) u at copy
    rw [replaceOutput] at copy
    obtain ⟨v,hv,again⟩ := ih s.stop (s.bits.reverse++a')
    let rest := codeWord (s.start-pos).bits++(codeWord s.bits++rem)
    have popped : Function.update (ready (encode width tail pos (s::ss)) acc) .input rest = ready rest acc :=
      replaceInput ..
    have begin : ready (encode width tail pos (s::ss)) acc .input = true::rest := by simp [encode,rem,rest,List.append_assoc,ready,bank]
    have loop := ExactQuantumFactoring.BitStackProgram.Runs.loop_true (p:=last) begin (popped.symm ▸ ExactQuantumFactoring.BitStackProgram.Runs.seq r copy) again
    refine ⟨v+(u+c)+1,by dsimp only [cost]; omega,?_⟩
    simpa only [scan,live,expand,List.reverse_append,List.reverse_replicate,List.append_assoc,a'] using loop

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorRestore.lean
section

/-! # Private restoration at the original typed translator's input port -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native CellMacro.Generator VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram


private def port : Register → IO ⊕ Register
  | .input => .inl .env
  | k => .inr k

private theorem port_inj : Function.Injective port := by
  intro i j eq
  cases i <;> cases j <;> simp_all [port]

/-- The original `env` port holds the compact external suffix at entry and the
dense logical input at return. All other ports and private registers are framed. -/
def restore : Fragment IO where
  Scratch := Register
  body := (PrivateProcedure.lower (.seq scan (reverseMove .output .input))).onPorts port

/-- The physical native stack routine restores all true input bits, inserting zeros
only inside omitted gaps. All temporary stacks are empty when the ordinary typed
compiler starts reading the retained original directory. -/
theorem restore_run (width pos : ℕ) (tail : List Bool) (spans : List Span) (metadata old : List Bool) :
    ∃ t ≤ cost width tail pos spans+2*(expand width tail pos spans).length+1,
      restore.Runs t (io metadata (encode width tail pos spans) old) (io metadata (expand width tail pos spans) old) := by
  let dense := expand width tail pos spans
  obtain ⟨t,ht,scanRun⟩ := scan_run width tail spans pos []
  simp only [List.append_nil] at scanRun
  have rev := reverseMove_runs Register.output Register.input (by decide) (ready [] dense.reverse)
  change ExactQuantumFactoring.BitStackProgram.Runs _ _
    (Function.update (Function.update (ready [] dense.reverse) .output []) .input (dense.reverse.reverse++[])) (2*dense.reverse.length+1) at rev
  have state : Function.update (Function.update (ready [] dense.reverse) .output []) .input dense = ready dense [] := by
    funext i; cases i <;> rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,state] at rev
  have h := PrivateProcedure.lower_runs (ExactQuantumFactoring.BitStackProgram.Runs.seq scanRun rev)
  refine ⟨(2*dense.length+1)+t,by dsimp only [dense]; omega,?_⟩
  apply (PrivateProcedure.lower _).runs_onPorts_framed port_inj h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) hi
    · cases i with
      | row | out => rfl
      | env => exact (hi .input rfl).elim
    · rfl

/-- The private clock is polynomial in the expanded local size. Positive-width
fragments ensure even a list of many tiny pieces fits the same local bound. -/
theorem restore_cost_le (width pos : ℕ) (tail : List Bool) (spans : List Span)
    (ordered : Ordered width pos spans) (positive : ∀ s ∈ spans, 0<s.bits.length) :
    cost width tail pos spans+2*(expand width tail pos spans).length+1 ≤ 100*(width+tail.length+1)^3 := by
  have calcCost {p : ℕ} (ss : List Span) (h : Ordered width p ss) (posBits : ∀ s ∈ ss, 0<s.bits.length) :
      cost width tail p ss ≤ 45*(width+1)^2*(width-p+1)+2*tail.length+3 := by
    induction ss generalizing p with
    | nil =>
      have le := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le width p) 1) 2
      have hi : 45*(width+1)^2 ≤ 45*(width+1)^2*(width-p+1) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [cost]; omega
    | cons s ss ih =>
      have start := h.1
      have stop := expand_length [] ss h.2
      simp only [List.length_nil,Nat.add_zero] at stop
      have used : s.stop ≤ width := by omega
      have t := ih h.2 (fun a ha => posBits a (List.mem_cons_of_mem _ ha))
      have length : s.bits.length ≤ width := by unfold Span.stop at used; omega
      have next : p < s.stop := by
        have := posBits s List.mem_cons_self
        unfold Span.stop; omega
      have step : width-s.stop+1+1 ≤ width-p+1 := by omega
      have slot := Nat.mul_le_mul_left (45*(width+1)^2) step
      rw [Nat.mul_succ] at slot
      have startWidth : s.start ≤ width := (Nat.le_add_right s.start s.bits.length).trans used
      have gap := Nat.pow_le_pow_left (Nat.add_le_add_right ((Nat.sub_le s.start p).trans startWidth) 1) 2
      have widthSq : width+1 ≤ (width+1)^2 := Nat.le_self_pow (by decide) _
      dsimp only [cost]
      omega
  have bound := calcCost spans ordered positive
  have len := expand_length tail spans ordered
  have cub := Nat.mul_le_mul_left (45*(width+1)^2) (Nat.add_le_add_right (Nat.sub_le width pos) 1)
  have mono := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right width tail.length) 1) 3
  have size : width+tail.length+1 ≤ (width+tail.length+1)^3 := Nat.le_self_pow (by decide) _
  rw [show 45*(width+1)^2*(width+1)=45*(width+1)^3 from by ring] at cub
  omega

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellDirectoryTyped.lean
section

/-! # Internal typed representation for the fixed private packet translator

A canonical packet is decoded once from its public transport framing. Finite
stack procedures use tagged sums for constructors and self-delimiting pairs
and lists for their variable data. None of these internal tags are additional
public advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Typed

open ExactQuantumFactoring.BitStackProgram

/-- Encodings of repeated scalar fields and Boolean table entries. -/
abbrev naturals := listCode Nat.bits
/-- Boolean table entry list encoding. -/
abbrev booleans := listCode Procedure.boolCode

/-- Internal triple for a port. -/
def portFields (p : Port) : ℕ × ℕ × ℕ := (p.base,p.copyStride,p.laneStride)

/-- Bit-stack tuple encoding of the physical port. -/
def port (p : Port) := prodCode Nat.bits (prodCode Nat.bits Nat.bits) (portFields p)

/-- Internal tuple for a profile route. -/
def routeFields (r : Route) : ℕ × ℕ × Port × Port := (r.term,r.lanes,r.original,r.compact)

/-- Bit-stack tuple encoding of a compact route. -/
def route (r : Route) := prodCode Nat.bits (prodCode Nat.bits (prodCode port port)) (routeFields r)

/-- Right-associated tagged union of the four private factor payloads. -/
abbrev FactorFields := (List ℕ × List Bool) ⊕ (List ℕ × List Bool) ⊕ (List ℕ × List ℕ) ⊕ (ℕ × Port)

/-- Tags for Boolean, sign, gadget, and unary-position factors, respectively. -/
def factorFields : Factor → FactorFields
  | .truth ws rs => .inl (ws,rs)
  | .sign ws rs => .inr (.inl (ws,rs))
  | .gadget ws rs => .inr (.inr (.inl (ws,rs)))
  | .unary i p => .inr (.inr (.inr (i,p)))

/-- Bit-stack encoding used for a private one-copy factor. -/
def factor (f : Factor) := sumCode (prodCode naturals booleans) (sumCode (prodCode naturals booleans)
  (sumCode (prodCode naturals naturals) (prodCode Nat.bits port))) (factorFields f)

/-- Right-associated tagged union of the four sparse public record payloads. -/
abbrev RecordFields := (ℕ × ℕ × Port) ⊕ (ℕ × ℕ × Port × Port) ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕
  (ℕ × Port × ℕ × List ℕ × List Route)

/-- Tags for zero, equality, site-box, and profile records, respectively. -/
def recordFields : Record → RecordFields
  | .zero c l p => .inl (c,l,p)
  | .equal c l p q => .inr (.inl (c,l,p,q))
  | .box id base c stride => .inr (.inr (.inl (id,base,c,stride)))
  | .profile c p w h rs => .inr (.inr (.inr (c,p,w,h,rs)))

/-- Bit-stack encoding of an individual public sparse record. -/
def record (r : Record) := sumCode (prodCode Nat.bits (prodCode Nat.bits port))
  (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode port port)))
    (sumCode (prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (prodCode Nat.bits (prodCode port (prodCode Nat.bits (prodCode naturals (listCode route))))))) (recordFields r)

/-- Typed encoding of the boxes, records and reported subtotal bit addresses. -/
def directory (D : Directory) := prodCode (listCode (listCode factor))
  (prodCode (listCode record) (listCode naturals)) (D.boxes,D.records,D.reportedCounts)

/-- Internal typed input for the physical private validator compiler. -/
def input : ℕ × Directory → List Bool := prodCode Nat.bits directory

end CellSparse.Packet.Typed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketTypedDecoder.lean
section

/-! # Physical decoder from the team packet to the private compiler's typed input

Ports, routes, factor and record tags, tables and repeated directories are read in their
actual transport order. The three list-counter stacks are reused sequentially and never
alias a live outer list. Final reversal returns the canonical CQF tuple on one clean stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private abbrev natRaw (n : ℕ) : List ℕ := [n]

private def natR : TypedReader natRaw Nat.bits ∅ := scalarReader

private theorem wire_pos_cons (n : ℕ) (ns : List ℕ) : 0 < (wire (n::ns)).length := by simp

private def portR : TypedReader port Typed.port ∅ := by
  let p := typedPair natR (typedPair natR natR)
  exact typedReserve (typedOn p Typed.portFields (src' := port) (dst' := Typed.port)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

private def routeR : TypedReader route Typed.route ∅ := by
  let p := typedPair natR (typedPair natR (typedPair portR portR))
  exact typedReserve (typedOn p Typed.routeFields (src' := route) (dst' := Typed.route)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

private abbrev inner : Finset (Fin 3) := {2}
private abbrev mid : Finset (Fin 3) := {1,2}

private def vectorR : TypedReader vector Typed.naturals inner := by
  let p := typedList 2 (binaryCountRoutine 2) natR (by simp) (fun n => wire_pos_cons n [])
  exact typedOn p id (fun xs => by simp [fieldList,vector]) (fun _ => rfl)

private def boolVectorR : TypedReader (fun xs : List Bool => vector (xs.map Bool.toNat)) Typed.booleans inner := by
  let p := typedList 2 (binaryCountRoutine 2) typedBoolean (by simp) (fun b => wire_pos_cons _ [])
  exact typedOn p id (fun xs => by
    simp only [fieldList, vector, List.length_map, List.cons.injEq, true_and, id_eq]
    induction xs with | nil => rfl | cons b bs ih => simp [ih]) (fun _ => rfl)

private def factorR : TypedReader factor Typed.factor inner := by
  let a := typedReserve (typedPair vectorR boolVectorR) (L := inner) (by simp)
  let c := typedReserve (typedPair vectorR vectorR) (L := inner) (by simp)
  let d := typedReserve (typedPair natR portR) (L := inner) (by simp)
  exact typedOn (typedTagged4 a a c d) Typed.factorFields
    (fun f => by cases f <;> simp [Typed.factorFields,tagFields,factor,natRaw])
    (fun _ => rfl)

private def routesR : TypedReader (fieldList route) (listCode Typed.route) inner :=
  typedList 2 (binaryCountRoutine 2) routeR (by simp) (fun r => wire_pos_cons _ _)

private def recordR : TypedReader record Typed.record inner := by
  let a := typedReserve (typedPair natR (typedPair natR portR)) (L := inner) (by simp)
  let b := typedReserve (typedPair natR (typedPair natR (typedPair portR portR))) (L := inner) (by simp)
  let c := typedReserve (typedPair natR (typedPair natR (typedPair natR natR))) (L := inner) (by simp)
  let d := typedReserve (typedPair natR (typedPair portR (typedPair natR (typedPair vectorR routesR))))
    (L := inner) (by simp)
  exact typedOn (typedTagged4 a b c d) Typed.recordFields
    (fun r => by cases r <;> simp [Typed.recordFields,tagFields,record,natRaw,List.append_assoc])
    (fun _ => rfl)

private def boxR : TypedReader (fieldList factor) (listCode Typed.factor) mid :=
  typedList 1 (binaryCountRoutine 1) factorR (by decide) (fun f => by cases f <;> exact wire_pos_cons _ _)

private def boxesR : TypedReader (fieldList (fieldList factor)) (listCode (listCode Typed.factor)) {0,1,2} :=
  typedList 0 (binaryCountRoutine 0) boxR (by decide) (fun fs => wire_pos_cons _ _)

private def recordsR : TypedReader (fieldList record) (listCode Typed.record) mid :=
  typedList 1 (binaryCountRoutine 1) recordR (by decide) (fun r => by cases r <;> exact wire_pos_cons _ _)

private def reportsR : TypedReader (fieldList vector) (listCode Typed.naturals) mid :=
  typedList 1 (binaryCountRoutine 1) vectorR (by decide) (fun ws => wire_pos_cons _ _)

private def directoryFields (d : Directory) :=
  fieldList (fieldList factor) d.boxes ++ fieldList record d.records ++ fieldList vector d.reportedCounts

private def directoryR : TypedReader directoryFields Typed.directory Finset.univ := by
  let p := typedPair boxesR (typedPair recordsR reportsR)
  exact typedReserve (typedOn p (fun d : Directory => (d.boxes,d.records,d.reportedCounts))
    (src' := directoryFields) (dst' := Typed.directory) (fun _ => by simp [directoryFields,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

/-- The full packet is read in its literal word order. The output is the canonical typed pair
of private-wire count and directory; all temporary counters are clear after the last field. -/
def packetReader : TypedReader (fun x : ℕ × Directory => words x.2 x.1) Typed.input Finset.univ :=
  typedReserve (typedOn (typedPair natR directoryR) id (src' := fun x : ℕ × Directory => words x.2 x.1)
    (dst' := Typed.input) (fun x => by simp [directoryFields,words,natRaw,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

private def physicalReader : Reader (fun x : ℕ × Directory => bits x.2 x.1) Typed.input Finset.univ :=
  (packetReader (fun b => [b])).castCode (fun _ => rfl) (fun _ => by simp)

/-- Explicit quadratic-clock clean-stack decoder, using a single final output reversal. -/
noncomputable def decoder : Procedure (fun x : ℕ × Directory => bits x.2 x.1) Typed.input id where
  K := Register
  finiteK := inferInstance
  decideK := inferInstance
  input := .input
  output := .input
  program := .seq physicalReader.program (reverseMove .output .input)
  bound := Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2
  runs x := by
    let src := bits x.2 x.1
    let out := Typed.input x
    let ct : Fin 3 → List Bool := fun _ => []
    obtain ⟨c,hc,hr⟩ := physicalReader.runs x [] [] ct (fun _ _ => rfl)
    simp only [List.append_nil] at hr
    change Runs _ (bank src [] ct) (bank [] out.reverse ct) c at hr
    have hlen := hr.length_le .output
    change out.reverse.length ≤ 0+c at hlen
    simp only [List.length_reverse, Nat.zero_add] at hlen
    have hfinish := reverseMove_runs (Register.output) Register.input (by decide) (bank [] out.reverse ct)
    have h₀ : bank src [] ct = singletonStore Register.input src := by funext k; cases k <;> rfl
    have h₁ : Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
        (out.reverse.reverse ++ []) = singletonStore Register.input out := by
      rw [List.reverse_reverse,List.append_nil]
      funext k; cases k <;> rfl
    change Runs _ _ (Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
      (out.reverse.reverse ++ [])) (2*out.reverse.length+1) at hfinish
    rw [h₁,List.length_reverse] at hfinish
    rw [h₀] at hr
    refine ⟨2*out.length+1+c,?_,Runs.seq hr hfinish⟩
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    change _ ≤ (3*physicalReader.scale+1)*(src.length+1)^2
    change c ≤ physicalReader.scale*(src.length+1)^2 at hc
    have hp := Nat.one_le_pow 2 (src.length+1) (by omega)
    rw [Nat.add_mul, Nat.one_mul,Nat.mul_assoc]
    omega

/-- The native private parser has a quadratic time polynomial in the public packet length. -/
theorem decoder_quadratic : ∃ C : ℕ, ∀ n : ℕ, decoder.bound.eval n = C*(n+1)^2 := by
  refine ⟨3*physicalReader.scale+1, fun n => ?_⟩
  change (Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2).eval n = _
  simp

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitWord.lean
section

/-! # Physical emitters for compact generator words

These procedures operate on actual finite Boolean stacks. The outer packet
transport and the specialized generator use the zero-tag framing of
`StackLanguage.codeWord`. It differs from the internal tuple framing used by
`BitStackProgram.Procedure`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord pairWord)

/-- A deterministic finite program printing an actual bit string. -/
abbrev Word {α : Type} (ea : α → List Bool) (f : α → List Bool) := Procedure ea id f

/-- Print a sparse statement with the native generator's fixed address depth. -/
abbrev Statement {α : Type} (ea : α → List Bool) (s : α → Stmt) :=
  Word ea (fun x => CellMacro.Generator.serialized 8 (s x))

/-- Print the padded address representation for every compile-time depth. -/
abbrev Address {α : Type} (ea : α → List Bool) (a : α → NatExpr) :=
  ∀ d, Word ea (fun x => CellMacro.Generator.exprBits d (a x))

/-- A Boolean expression can be printed at any supplied temporary stack depth. -/
abbrev Boolean {α : Type} (ea : α → List Bool) (a : α → Term) :=
  Statement (prodCode ea Nat.bits) (fun x => (a x.1).emit x.2)

variable {α : Type} {ea : α → List Bool} {a b : α → List Bool}

/-- Print two dynamically produced strings in order. -/
noncomputable def wordAppend (p : Word ea a) (q : Word ea b) : Word ea (fun x => a x ++ b x) :=
  Procedure.append.comp (p.pair q)

/-- Prepend a fixed command tag to the computed payload. -/
noncomputable def wordPrepend (tag : List Bool) (p : Word ea a) : Word ea (fun x => tag ++ a x) :=
  ((Procedure.prepend id tag).comp p).result (fun _ => rfl)

/-- A constant bit-string field. -/
noncomputable def constWord (w : List Bool) : Word ea (fun _ => w) := Procedure.constant _ _ w

private def frameLoop : Program (Fin 3) := .loop 0
  (.seq (.push 2 false) (.push 2 false)) (.seq (.push 2 false) (.push 2 true))

private theorem frameLoop_runs (s : Store (Fin 3)) :
    Runs frameLoop s (Function.update (Function.update s 0 []) 2 ((pairWord (s 0)).reverse ++ s 2))
      (3*(s 0).length+1) := by
  generalize hs : s 0 = xs at *
  induction xs generalizing s with
  | nil =>
    have h : Function.update (Function.update s 0 []) 2 ((pairWord []).reverse ++ s 2) = s := by
      simp only [RationalHitting.StackLanguage.pairWord_nil,List.reverse_nil,List.nil_append]
      rw [← hs,Function.update_eq_self,Function.update_eq_self]
    rw [h]
    exact Runs.loop_nil hs
  | cons x xs ih =>
    let u := Function.update s 0 xs
    let v := Function.update u 2 (x::false::u 2)
    have hv : v 0 = xs := by simp [v,u]
    have hb : Runs (.seq (.push 2 false) (.push 2 x)) u v 2 := by
      simpa only [Function.update_self,Function.update_idem] using
        Runs.seq (Runs.push u 2 false) (Runs.push (Function.update u 2 (false::u 2)) 2 x)
    have hh : Runs frameLoop s (Function.update (Function.update v 0 []) 2 ((pairWord xs).reverse ++ v 2))
        (3*xs.length+1+2+1) := by
      cases x
      · exact Runs.loop_false (a:=2) (b:=3*xs.length+1) hs hb (ih v hv)
      · exact Runs.loop_true (a:=2) (b:=3*xs.length+1) hs hb (ih v hv)
    convert hh using 1
    · funext k
      fin_cases k <;> simp [v,u,Function.update, List.append_assoc]

/-- A finite linear-time procedure for the exact native generator field framing. -/
noncomputable def codeWordP : Word id codeWord where
  K := Fin 3
  finiteK := inferInstance
  decideK := inferInstance
  input := 0
  output := 1
  program := .seq frameLoop (.seq (.push 2 true) (reverseMove 2 1))
  bound := Polynomial.C 7*Polynomial.X+Polynomial.C 5
  runs x := by
    let s := singletonStore (0 : Fin 3) x
    let u := Function.update (Function.update s 0 []) 2 ((pairWord x).reverse)
    let v := Function.update u 2 (true :: u 2)
    have h₀ : Runs frameLoop s u (3*x.length+1) := by
      simpa [s,u,singletonStore] using frameLoop_runs s
    have h := Runs.seq h₀ (Runs.seq (Runs.push u 2 true) (reverseMove_runs 2 1 (by decide) v))
    have hout : Function.update (Function.update v 2 []) 1 ((v 2).reverse ++ v 1) =
        singletonStore 1 (codeWord x) := by
      funext k
      fin_cases k <;> simp [s,u,v,singletonStore,Function.update,RationalHitting.StackLanguage.codeWord_pair]
    have hlen : (pairWord x).length = 2*x.length := by
      have hl := RationalHitting.StackLanguage.codeWord_length x
      rw [RationalHitting.StackLanguage.codeWord_pair,List.length_append] at hl
      simp only [List.length_singleton] at hl
      omega
    have ht : 2*(v 2).length+1+1+(3*x.length+1) = 7*x.length+5 := by
      simp only [v,u,Function.update_self,List.length_cons,List.length_reverse,hlen]
      omega
    rw [hout,ht] at h
    exact ⟨7*x.length+5,by simp,h⟩

/-- Frame one dynamically printed payload. -/
noncomputable def framed (p : Word ea a) : Word ea (fun x => codeWord (a x)) := codeWordP.comp p

/-- Record of one dynamic generator instruction. -/
noncomputable def singleRecord (p : Word ea a) :
    Word ea (fun x => CellMacro.Generator.records [a x]) :=
  (wordPrepend [true] (framed p)).congrFun (by intro x; simp [CellMacro.Generator.records])

/-- Framing commutes with concatenation of sparse instruction lists. -/
theorem records_append (xs ys : List (List Bool)) :
    CellMacro.Generator.records (xs ++ ys) = CellMacro.Generator.records xs ++ CellMacro.Generator.records ys := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [CellMacro.Generator.records, ih, List.append_assoc]

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitAddress.lean
section

/-! # Printing native arithmetic-address layouts on private stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
variable {f : β → α} {a b : α → NatExpr} {n : α → ℕ}

/-- Change the source of an address computation by an actual preprocessing procedure. -/
noncomputable def preAddr (p : Address ea a) (q : Procedure eb ea f) :
    Address eb (fun x => a (f x)) := fun d => (p d).comp q

/-- Print a fixed lexical index or other constant address template. -/
noncomputable def constAddr (ea : α → List Bool) (a : NatExpr) : Address ea (fun _ => a) :=
  fun d => constWord (exprBits d a)

private noncomputable def litHead (p : Procedure ea Nat.bits n) : Word ea (fun x => exprBits 0 (.lit (n x))) :=
  let raw : Word ea (fun x => (n x).bits) := p.result (fun _ => rfl)
  (wordPrepend (codeWord [false] ++ codeWord [false] ++ codeWord [false]) (framed raw)).congrFun (by
    intro x
    change _ = codeWord [false] ++ (codeWord [false] ++ (codeWord [false] ++ (codeWord (n x).bits ++ [])))
    simp [List.append_assoc])

/-- The private source field supplies the binary literal at every chosen output depth. -/
noncomputable def litAddr (p : Procedure ea Nat.bits n) : Address ea (fun x => .lit (n x))
  | 0 => litHead p
  | d+1 => (wordAppend (framed (litHead p))
      (constWord (codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)))).congrFun (fun _ => rfl)

private noncomputable def binAddr (op : NatExpr → NatExpr → NatExpr)
    (h0 : ∀ u v, exprBits 0 (op u v) = exprBits 0 (op (.lit 0) (.lit 0)))
    (hs : ∀ d u v, exprBits (d+1) (op u v) =
      codeWord (exprBits 0 (op (.lit 0) (.lit 0))) ++ (codeWord (exprBits d u) ++ exprBits d v))
    (p : Address ea a) (q : Address ea b) : Address ea (fun x => op (a x) (b x))
  | 0 => (constWord _).congrFun (fun _ => (h0 ..).symm)
  | d+1 => (wordPrepend (codeWord (exprBits 0 (op (.lit 0) (.lit 0))))
      (wordAppend (framed (p d)) (q d))).congrFun (fun _ => (hs ..).symm)

/-- Native expression serialization for a sum of two dynamic addresses. -/
noncomputable def addAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .add (a x) (b x)) :=
  binAddr NatExpr.add (fun _ _ => rfl) (fun _ _ _ => rfl) p q

/-- Native expression serialization for a product of two dynamic addresses. -/
noncomputable def mulAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .mul (a x) (b x)) :=
  binAddr NatExpr.mul (fun _ _ => rfl) (fun _ _ _ => rfl) p q

/-- Native expression serialization for truncated subtraction. -/
noncomputable def subAddr (p : Address ea a) (q : Address ea b) : Address ea (fun x => .sub (a x) (b x)) :=
  binAddr NatExpr.sub (fun _ _ => rfl) (fun _ _ _ => rfl) p q

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellEmitStatement.lean
section

/-! # Physically printing sparse statement constructors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator (serialized wire exprBits)
open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Emit a constant command or subprogram. -/
noncomputable def constStmt (ea : α → List Bool) (s : Stmt) : Statement ea (fun _ => s) :=
  constWord (serialized 8 s)

/-- Adjacent blocks are physically concatenated with no recursive sequence overhead. -/
noncomputable def seqStmt (p : Statement ea s) (q : Statement ea t) :
    Statement ea (fun x => .seq (s x) (t x)) :=
  (wordAppend p q).congrFun (fun x => by simp [serialized,wire,records_append])

/-- Emit a physical stack read with a computed sparse address. -/
noncomputable def readStmt (p : Address ea a) : Statement ea (fun x => .read (a x)) :=
  singleRecord (wordPrepend [false,false,true] (p 8))

/-- Emit the instruction that extracts one bit of a computed parameter. -/
noncomputable def bitStmt (p : Address ea a) (q : Address ea b) :
    Statement ea (fun x => .bit (a x) (b x)) :=
  singleRecord (wordPrepend [false,true] (wordAppend (framed (p 8)) (q 8)))

/-- Store a loop body once, with its dynamic iteration count in a separate binary field. -/
noncomputable def loopStmt (p : Address ea a) (q : Statement ea s) :
    Statement ea (fun x => .loop (a x) (s x)) :=
  singleRecord (wordPrepend [true,false] (wordAppend (framed (p 8)) q))

/-- Store both alternative sparse blocks and the native arithmetic equality test. -/
noncomputable def ifEqStmt (p : Address ea a) (q : Address ea b) (yes : Statement ea s)
    (no : Statement ea t) : Statement ea (fun x => .ifEq (a x) (b x) (s x) (t x)) :=
  let delta := addAddr (subAddr p q) (subAddr q p)
  singleRecord (wordPrepend [true,true] (wordAppend (framed (delta 8)) (wordAppend (framed yes) no)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellTypedRecordSize.lean
section

/-! # Encoded size of one isolated public wiring record

The variable integer fields cost their binary widths. The number of fields is
the true scalar count in the transport format, including the advertised
histogram values and the routes in the physical order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

/-- The raw scalar count of a profile header includes two list counts and eight
fields per route. -/
theorem record_profile_length (c : ℕ) (p : Port) (w : ℕ) (hs : List ℕ) (rs : List Route) :
    (record (.profile c p w hs rs)).length = 8 + hs.length + 8*rs.length := by
  have hr : (rs.flatMap route).length = 8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [route,port] at ih ⊢; omega
  simp [record,port,vector,fieldList,hr]; omega

private theorem list_length_le {T : Type} (e : T → List Bool) (xs : List T) (L : ℕ)
    (h : ∀ x ∈ xs, (e x).length ≤ L) : (listCode e xs).length ≤ xs.length*(2*L+2)+1 := by
  simpa using listCode_length_map_bound e id xs L h

private theorem port_length_le (p : Port) {U : ℕ} (hp : Profile.PortBound U p) :
    (Typed.port p).length ≤ 5*U.size+2 := by
  obtain ⟨hb,hc,hl⟩ := hp
  have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hl
  simp only [Typed.port,Typed.portFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

private theorem route_length_le (r : Route) {U : ℕ}
    (hr : r.term ≤ U ∧ r.lanes ≤ U ∧ Profile.PortBound U r.original ∧ Profile.PortBound U r.compact) :
    (Typed.route r).length ≤ 24*(U.size+1) := by
  have ht := Nat.size_le_size hr.1
  have hl := Nat.size_le_size hr.2.1
  have ho := port_length_le r.original hr.2.2.1
  have hc := port_length_le r.compact hr.2.2.2
  simp only [Typed.route,Typed.routeFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

/-- One record in the CQF procedure encoding has length linear in its actual
number of transported scalars and the maximum binary field width. -/
theorem typed_record_length (r : Record) {U : ℕ} (hu : RecordFields r U) :
    (Typed.record r).length ≤ 64*(record r).length*(U.size+1) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*6*(U.size+1); omega
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp; have := port_length_le q hq
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*9*(U.size+1); omega
  | box i b c s =>
    obtain ⟨_,hi,hb,hc,hs⟩ := hu
    have := Nat.size_le_size hi; have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hs
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*5*(U.size+1); omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,_,_,hp,hr⟩,hh⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hw; have := port_length_le p hp
    have hx := list_length_le Nat.bits hist U.size (fun x h => by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hh x h))
    have hz := list_length_le Typed.route rs (24*(U.size+1)) (fun r h => route_length_le r (hr r h))
    rw [record_profile_length]
    simp only [Typed.record,Typed.recordFields,Typed.naturals,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    nlinarith only [hx,hz,Nat.size_le_size hc,Nat.size_le_size hw,port_length_le p hp,
      Nat.zero_le (hist.length*U.size),Nat.zero_le (rs.length*U.size),Nat.zero_le U.size,Nat.zero_le hist.length,Nat.zero_le rs.length]

/-- For a fixed number of fields in each source record, only a logarithmic input
reaches the individual leaf serializer on that record. -/
theorem typed_record_length_of_field_count (D : Directory) (p : ℕ) {U B : ℕ}
    (h : RawFields D p U) (hrows : ∀ r ∈ D.records, (record r).length ≤ B) :
    ∀ r ∈ D.records, (Typed.record r).length ≤ 64*B*(U.size+1) := fun r hr =>
  (typed_record_length r (h.records r hr)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hrows _ hr)))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end
