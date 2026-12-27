-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeSortGatherWord
import OAI.Computability.VPVNP.RAMSortBlockSlices
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Computability.VPVNP.RAMValidatorPost
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.EvaluatorRadixDivision
import OAI.Computability.VPVNP.ProjectionDegree
import Mathlib.Data.Nat.Find
import OAI.Computability.VPVNP.LinearNormalizationTower
import Mathlib.Data.List.FinRange
import OAI.Computability.VPVNP.RAMSortPulse
import OAI.Computability.VPVNP.StructuredStackClock
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous

-- OAI/Computability/VPVNP/RAMTapeSortGatherScan.lean
section

/-! # Scanning to a unary record offset

Five invocations of the word mover remove a physical record. An offset loop
repeats this fixed subprogram for the records preceding the selected one.
All skipped bits accumulate in reverse order for restoration.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

open Routine

private def words (b : Buffer) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | n+1 => (word b).followedBy (words b n)

private theorem words_runs (b : Buffer) (w n : ℕ) (s : Stacks Port) (data tail : List Bool)
    (hlen : data.length = n*w) (hb : s .block = data ++ tail)
    (hw : s .width = List.replicate w true) (ht : s .widthBack = []) :
    (words b n).Runs (n*(6*w+2)+1) s
      (Function.update (Function.update s .block tail) b.dest (data.reverse ++ s b.dest)) := by
  induction n generalizing s data with
  | zero =>
    have hd : data = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst data
    simp only [List.nil_append] at hb
    simp only [words, Nat.zero_mul, Nat.zero_add, List.reverse_nil, List.nil_append, ← hb,
      Function.update_eq_self]
    exact runs_ret s
  | succ n ih =>
    let x := data.take w
    let xs := data.drop w
    have hs : x ++ xs = data := List.take_append_drop ..
    have hle : w ≤ data.length := by rw [hlen, Nat.succ_mul]; omega
    have hx : x.length = w := by simp [x, hle]
    have hxs : xs.length = n*w := by simp [xs, hlen, Nat.succ_mul]
    let mid := Function.update (Function.update s Port.block (xs ++ tail)) b.dest
      (x.reverse ++ s b.dest)
    have hm : s .block = x ++ (xs ++ tail) := by rw [← List.append_assoc, hs, hb]
    have first := word_runs b s x (xs++tail) hm (by rwa [hx]) ht
    have rest := ih mid xs hxs (by cases b <;> simp [mid, Buffer.dest])
      (by cases b <;> simp [mid, Buffer.dest, hw]) (by cases b <;> simp [mid, Buffer.dest, ht])
    have finish : Function.update (Function.update mid .block tail) b.dest (xs.reverse ++ mid b.dest) =
        Function.update (Function.update s .block tail) b.dest (data.reverse ++ s b.dest) := by
      rw [← hs, List.reverse_append, List.append_assoc]
      funext k
      cases b <;> cases k <;> simp [mid, Buffer.dest]
    rw [finish] at rest
    rw [hx] at first
    simpa only [words, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      FiniteRoutine.Runs.followedBy first rest

/-- Place the block, skipped prefix, selected record and output on their gather ports with
unary offset and width counters and empty width scratch. -/
def store (w i : ℕ) (block saved selected out : List Bool) : Stacks Port
  | .block => block
  | .offset => List.replicate i true
  | .width => List.replicate w true
  | .widthBack => []
  | .saved => saved
  | .recordBack => selected
  | .output => out

/-- The skipped prefix is saved bit-for-bit on a single reverse buffer. -/
def skip : FiniteRoutine Port := .ofRoutine
  (popLoop Port.offset (fun _ => true) (halt false) (words .skipped 5).body)

theorem skip_runs (w i : ℕ) (pre tail saved selected out : List Bool)
    (hlen : pre.length = i*(5*w)) :
    skip.Runs (i*(30*w+12)+1) (store w i (pre++tail) saved selected out)
      (store w 0 tail (pre.reverse++saved) selected out) := by
  induction i generalizing pre saved with
  | zero =>
    have h : pre = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst pre
    simp only [Nat.zero_mul, Nat.zero_add, List.nil_append, List.reverse_nil]
    exact Runs.popLoop_empty Port.offset (fun _ => true) (halt false) (words .skipped 5).body rfl
  | succ i ih =>
    let x := pre.take (5*w)
    let xs := pre.drop (5*w)
    have hs : x ++ xs = pre := List.take_append_drop ..
    have hle : 5*w ≤ pre.length := by rw [hlen, Nat.succ_mul i (5*w)]; omega
    have hx : x.length = 5*w := by simp [x, hle]
    have hxs : xs.length = i*(5*w) := by simp [xs, hlen, Nat.succ_mul]
    let start := store w (i+1) (pre++tail) saved selected out
    let one := store w i (pre++tail) saved selected out
    have head : start .offset = true :: List.replicate i true := List.replicate_succ
    have pop : Function.update start .offset (List.replicate i true) = one := by
      funext k
      cases k <;> rfl
    have hb := words_runs .skipped w 5 one x (xs++tail) hx
      (by change pre ++ tail = _; rw [← hs, List.append_assoc]) rfl rfl
    have hu : Function.update (Function.update one .block (xs++tail)) Buffer.skipped.dest
        (x.reverse ++ one Buffer.skipped.dest) = store w i (xs++tail) (x.reverse++saved) selected out := by
      funext k
      cases k <;> rfl
    rw [hu] at hb
    have rest := ih xs (x.reverse++saved) hxs
    have loop := Runs.popLoop_true_continue Port.offset (fun _ => true) (halt false)
      (words .skipped 5).body head rfl (by rw [pop]; exact hb) rest
    rw [show 1+(5*(6*w+2)+1)+(i*(30*w+12)+1) = (i+1)*(30*w+12)+1 by ring] at loop
    have hend : pre.reverse ++ saved = xs.reverse ++ (x.reverse ++ saved) := by
      rw [← hs, List.reverse_append, List.append_assoc]
    rw [hend]
    exact loop

/-- The selected record moves to its own reverse buffer, separate from the prefix. -/
def select : FiniteRoutine Port := words .selected 5

theorem select_runs (w i : ℕ) (data tail saved selected out : List Bool)
    (hlen : data.length = 5*w) :
    select.Runs (30*w+11) (store w i (data++tail) saved selected out)
      (store w i tail saved (data.reverse++selected) out) := by
  have h := words_runs .selected w 5 (store w i (data++tail) saved selected out) data tail hlen
    rfl rfl rfl
  have he : Function.update (Function.update (store w i (data++tail) saved selected out)
      .block tail) Buffer.selected.dest (data.reverse ++ selected) = store w i tail saved
      (data.reverse++selected) out := by
    funext k
    cases k <;> rfl
  change select.Runs _ _ (Function.update _ Buffer.selected.dest (data.reverse ++ selected)) at h
  rw [he, show 5*(6*w+2)+1 = 30*w+11 by ring] at h
  exact h

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortGather.lean
section

/-! # Fetching one record from an arbitrary physical sort block

The two reverse buffers restore the selected record and then the skipped
prefix. The selected record also goes to the operand stack in forward order.
The finite control depends only on the five-field record format. Neither the
word width nor the requested offset occurs in its states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

open Routine

private def emit (x : Bool) := (push Port.block x).followedBy (push Port.output x)

private def emitRecord : FiniteRoutine Port :=
  .ofRoutine (popLoop Port.recordBack (fun _ => true) (emit false) (emit true))

private def rewindPrefix : FiniteRoutine Port :=
  .ofRoutine (popLoop Port.saved (fun _ => true) (push Port.block false) (push Port.block true))

private theorem set_block (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .block val =
      store w i val saved selected out := by funext k; cases k <;> rfl

private theorem set_output (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .output val =
      store w i block saved selected val := by funext k; cases k <;> rfl

private theorem set_saved (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .saved val =
      store w i block val selected out := by funext k; cases k <;> rfl

private theorem set_recordBack (w i : ℕ) (block saved selected out val : List Bool) :
    Function.update (store w i block saved selected out) .recordBack val =
      store w i block saved val out := by funext k; cases k <;> rfl

private theorem emitRecord_runs (w i : ℕ) (block saved data out : List Bool) :
    emitRecord.Runs (3*data.length+1) (store w i block saved data out)
      (store w i (data.reverse++block) saved [] (data.reverse++out)) := by
  induction data generalizing block out with
  | nil =>
    exact Runs.popLoop_empty Port.recordBack (fun _ => true) (emit false) (emit true) rfl
  | cons b bs ih =>
    have pushB := runs_push Port.block b (store w i block saved bs out)
    have pushO := runs_push Port.output b (store w i (b::block) saved bs out)
    simp only [set_block, set_output, store] at pushB pushO
    have he := pushB.followedBy pushO
    have hh := Runs.popLoop_continue Port.recordBack (fun _ => true) (emit false) (emit true)
      (s := store w i block saved (b::bs) out) rfl rfl
      (by rw [set_recordBack]; cases b <;> exact he) (ih (b::block) (b::out))
    rw [show 1+(1+1)+(3*bs.length+1) = 3*(bs.length+1)+1 by omega] at hh
    simpa only [emitRecord, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.length_cons] using hh

private theorem rewindPrefix_runs (w i : ℕ) (block saved selected out : List Bool) :
    rewindPrefix.Runs (2*saved.length+1) (store w i block saved selected out)
      (store w i (saved.reverse++block) [] selected out) := by
  induction saved generalizing block with
  | nil =>
    exact Runs.popLoop_empty Port.saved (fun _ => true) (push Port.block false) (push Port.block true) rfl
  | cons b bs ih =>
    have hp := runs_push Port.block b (store w i block bs selected out)
    simp only [set_block, store] at hp
    have hh := Runs.popLoop_continue Port.saved (fun _ => true) (push Port.block false)
      (push Port.block true) (s := store w i block (b::bs) selected out) rfl rfl
      (by rw [set_saved]; cases b <;> exact hp) (ih (b::block))
    rw [show 1+1+(2*bs.length+1) = 2*(bs.length+1)+1 by omega] at hh
    simpa only [rewindPrefix, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.length_cons] using hh

/-- Consume a unary record offset, preserve its source block, and prepend the selected
record to the destination. All temporary stacks are cleared on return. -/
def fetch : FiniteRoutine Port :=
  ((skip.followedBy select).followedBy emitRecord).followedBy rewindPrefix

/-- Tick allowance to skip i five-word records, fetch the next one and restore both it and the
skipped prefix to the block. -/
def cost (i w : ℕ) := i*(40*w+12)+45*w+14

theorem fetch_runs (w i : ℕ) (s : Stacks Port) (pre data tail : List Bool)
    (hp : pre.length = i*(5*w)) (hd : data.length = 5*w)
    (hb : s .block = pre ++ data ++ tail) (hi : s .offset = List.replicate i true)
    (hw : s .width = List.replicate w true) (ht : s .widthBack = [])
    (hs : s .saved = []) (hr : s .recordBack = []) :
    fetch.Runs (cost i w) s
      (Function.update (Function.update s .offset []) .output (data ++ s .output)) := by
  have h₁ := skip_runs w i pre (data++tail) [] [] (s .output) hp
  have h₂ := select_runs w 0 data tail pre.reverse [] (s .output) hd
  have h₃ := emitRecord_runs w 0 tail pre.reverse data.reverse (s .output)
  have h₄ := rewindPrefix_runs w 0 (data++tail) pre.reverse [] (data++s .output)
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂ h₃ h₄
  have h := ((FiniteRoutine.Runs.followedBy h₁ h₂).followedBy h₃).followedBy h₄
  have hstart : store w i (pre ++ (data ++ tail)) [] [] (s .output) = s := by
    funext k
    cases k <;> simp [store, hb, hi, hw, ht, hs, hr, List.append_assoc]
  have hend : store w 0 (pre ++ (data ++ tail)) [] [] (data++s .output) =
      Function.update (Function.update s .offset []) .output (data++s .output) := by
    funext k
    cases k <;> simp [store, hb, hw, ht, hs, hr, List.append_assoc]
  rw [hstart, hend, hp, hd] at h
  unfold fetch
  convert h using 1
  unfold cost
  ring

open RAMSerialization

/-- In the physical block encoding the fetched bits are exactly the record slice,
including when the supplied bits encode a malformed record. -/
theorem fetch_slice_runs (H w : ℕ) (i : Fin (4*H)) (bits : Fin (RAMLayout.blockBits H w) → Bool)
    (s : Stacks Port) (hb : s .block = List.ofFn bits) (hi : s .offset = List.replicate i.val true)
    (hw : s .width = List.replicate w true) (ht : s .widthBack = [])
    (hs : s .saved = []) (hr : s .recordBack = []) :
    fetch.Runs (cost i.val w) s (Function.update (Function.update s .offset []) .output
      (List.ofFn (recordSlice H w bits i) ++ s .output)) := by
  let off := i.val*(5*w)
  let all := List.ofFn bits
  have hend : off+5*w ≤ all.length := by
    change i.val*(5*w)+5*w ≤ (List.ofFn bits).length
    rw [List.length_ofFn, RAMLayout.blockBits, Nat.mul_assoc, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ i.isLt
  have hpre : (all.take off).length = off := by simp [List.length_take, show off ≤ all.length by omega]
  have hdata : ((all.drop off).take (5*w)).length = 5*w := by
    simp [List.length_take, List.length_drop, show 5*w ≤ all.length-off by omega]
  have heq : (all.drop off).take (5*w) = List.ofFn (recordSlice H w bits i) := by
    apply List.ext_getElem (by simp [hdata])
    intro k hk _
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    unfold recordSlice
    apply congrArg bits
    apply Fin.ext
    simp only [off, Nat.mul_assoc]
  have split : s .block = all.take off ++ (all.drop off).take (5*w) ++ (all.drop off).drop (5*w) := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop, hb]
  have h := fetch_runs w i.val s (all.take off) ((all.drop off).take (5*w))
    ((all.drop off).drop (5*w)) hpre hdata split hi hw ht hs hr
  rwa [heq] at h

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortGatherPreserve.lean
section

/-! # Indexed sort lookup preserving the row counter

Copy the live row tally into the gather routine's private offset register
before fetching the record. The gather's width scratch is free during this
copy, and the original row tally is available to the next row instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

variable {K : Type}

/-- Copy the live unary row index into private scratch before fetching the record, preserving
the caller's index for the next operation. -/
def fetchPreserving (ports : Port → K) (index : K) : FiniteRoutine K :=
  (SuccessorFields.prependCopy index (ports .offset) (ports .widthBack)).followedBy
    (fetch.onPorts ports)

variable [DecidableEq K]

theorem fetchPreserving_runs (ports : Port → K) (hp : Function.Injective ports) (index : K)
    (hdist : ∀ j, index ≠ ports j) (w i : ℕ) (s : Stacks K) (pre data tail : List Bool)
    (hpre : pre.length = i*(5*w)) (hdata : data.length = 5*w)
    (hb : s (ports .block) = pre ++ data ++ tail) (hi : s index = List.replicate i true)
    (ho : s (ports .offset) = []) (hw : s (ports .width) = List.replicate w true)
    (ht : s (ports .widthBack) = []) (hs : s (ports .saved) = []) (hr : s (ports .recordBack) = []) :
    (fetchPreserving ports index).Runs (5*i+2 + cost i w) s
      (Function.update s (ports .output) (data++s (ports .output))) := by
  let m := Function.update s (ports .offset) (List.replicate i true)
  have copy := SuccessorFields.prependCopy_runs index (ports .offset) (ports .widthBack)
    (hdist _) (hdist _) (hp.ne (by decide)) s ht
  rw [hi, ho, List.append_nil, List.length_replicate] at copy
  have neq (p : Port) (h : p ≠ .offset) : m (ports p) = s (ports p) :=
    Function.update_of_ne (hp.ne h) ..
  have run := fetch_runs w i (m ∘ ports) pre data tail hpre hdata
    ((neq _ (by decide)).trans hb) (Function.update_self ..) ((neq _ (by decide)).trans hw)
    ((neq _ (by decide)).trans ht) ((neq _ (by decide)).trans hs) ((neq _ (by decide)).trans hr)
  have lifted : (fetch.onPorts ports).Runs (cost i w) m
      (Function.update s (ports .output) (data++s (ports .output))) := by
    apply fetch.runs_onPorts_framed hp run (fun _ => rfl)
    · intro j
      cases j <;> simp [m, Function.comp_def, hp.eq_iff, ho]
    · intro j hj
      simp [m, Ne.symm (hj .output), Ne.symm (hj .offset)]
  exact FiniteRoutine.Runs.followedBy copy lifted

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortRowPorts.lean
section

/-!
# Fetching comparison operands at one physical sorting row

The row traversal retains its unary row offset. A local stride additionally
fetches its XOR partner from the same materialized block. At a cross-site
stride the two remote fields are instead consumed as record streams.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open Boundary RAMSort RAMBoundary

/-- Stacks for a sorting row, including the current and next blocks, remote streams, row
offsets, comparator orientation, and validity flags. -/
inductive Port
  | current | next | crossSend | crossReceive | width | row | partner | orientation | localFlag
  | lookup | saved | widthBack | recordBack | left | right | savedLeft | savedRight | selectTmp | flags
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Which locally fetched record to stage, the current row's record or its partner's. -/
inductive Operand | first | other
  deriving DecidableEq

/-- Select the unary row offset or partner offset used to fetch this operand. -/
def Operand.index : Operand → Port | .first => .row | .other => .partner
/-- Select the left or right staging stack for the fetched operand. -/
def Operand.destination : Operand → Port | .first => .left | .other => .right

/-- Connect the block reader to the current block, scratch stacks, and this operand's
destination. -/
def fetchPorts (operand : Operand) : SortGather.Port → Port
  | .block => .current
  | .offset => .lookup
  | .width => .width
  | .widthBack => .widthBack
  | .saved => .saved
  | .recordBack => .recordBack
  | .output => operand.destination

/-- Fetch the indexed record from the current block while preserving the operand's offset. -/
def fetch (operand : Operand) : FiniteRoutine Port :=
  SortGather.fetchPreserving (fetchPorts operand) operand.index

/-- Scratch and the word-width register required by a materialized array lookup. -/
structure FetchReady (w : ℕ) (s : Stacks Port) : Prop where
  width : s .width = List.replicate w true
  lookup : s .lookup = []
  widthBack : s .widthBack = []
  saved : s .saved = []
  recordBack : s .recordBack = []

theorem fetch_runs {w B : ℕ} (o : Operand) (s : Stacks Port) (block : Fin B → RawSlot w)
    (i : Fin B) (hready : FetchReady w s) (hblock : s .current = blockBytes (List.ofFn block))
    (hidx : s o.index = List.replicate i.val true) :
    (fetch o).Runs (5*i.val+2+SortGather.cost i.val w) s
      (Function.update s o.destination (recordBytes (block i) ++ s o.destination)) := by
  let rows := List.ofFn block
  have hi : i.val < rows.length := by simp [rows]
  have hs := List.take_append_drop i.val rows
  rw [List.drop_eq_getElem_cons hi] at hs
  have he : s .current = blockBytes (rows.take i.val) ++ recordBytes (block i) ++
      blockBytes (rows.drop (i.val+1)) := by
    rw [hblock]
    have h := congrArg blockBytes hs
    simpa only [blockBytes, List.flatMap_append, List.flatMap_cons, rows, List.getElem_ofFn,
      List.append_assoc] using h.symm
  have hinj : Function.Injective (fetchPorts o) := by cases o <;> decide
  have hdis : ∀ j, o.index ≠ fetchPorts o j := by cases o <;> decide
  apply SortGather.fetchPreserving_runs _ hinj _ hdis w i.val s
    (blockBytes (rows.take i.val)) (recordBytes (block i)) (blockBytes (rows.drop (i.val+1)))
  · simp [rows]
  · exact length_recordBytes _
  · exact he
  · exact hidx
  · exact hready.lookup
  · exact hready.width
  · exact hready.widthBack
  · exact hready.saved
  · exact hready.recordBack

/-- The computed partner offset is private to one row. Discard it when
returning control to the outer traversal. -/
def clearPartner : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop Port.partner (fun _ => true) Routine.ret Routine.ret)

theorem clearPartner_runs (s : Stacks Port) :
    clearPartner.Runs (2*(s .partner).length+1) s (Function.update s .partner []) := by
  generalize hx : s .partner = xs
  induction xs generalizing s with
  | nil =>
    have he : Function.update s .partner [] = s := by rw [← hx, Function.update_eq_self]
    rw [he]
    simpa [clearPartner, FiniteRoutine.ofRoutine, FiniteRoutine.Runs] using Routine.Runs.popLoop_empty Port.partner (fun _ => true) Routine.ret Routine.ret hx
  | cons b xs ih =>
    let mid := Function.update s Port.partner xs
    have h := Routine.Runs.popLoop_continue Port.partner (fun _ => true) Routine.ret Routine.ret hx rfl
      (mid := mid) (n := 1) (by cases b <;> exact Routine.runs_ret mid)
      (ih mid (Function.update_self ..))
    rw [show 1+1+(2*xs.length+1) = 2*(xs.length+1)+1 by omega] at h
    simpa only [clearPartner, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.length_cons,
      mid, Function.update_idem] using h

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortBoundary.lean
section

/-! # The physical block moves between sorting layers

Before a cross-site layer, split the outgoing block off the incident stream.
The received block and all later fields stay in order on the incident stack.
After the row loop, release the previous local block and expose the accumulated
next block in increasing row order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortBoundary

open EvaluatorRadixDivision (reverseOnto reverseOnto_runs)

/-- Stacks holding the current and next blocks, sent and received incident data, word width,
slot count and two temporary buffers. -/
inductive Port where
  | current | next | crossSend | crossReceive | width | slots | scratch1 | scratch2
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

private def gatherPorts : SortGather.Port → Port
  | .block => .crossReceive
  | .offset => .scratch1
  | .width => .width
  | .widthBack => .crossSend
  | .saved => .scratch2
  | .recordBack => .current
  | .output => .next

private theorem injective_gatherPorts : Function.Injective gatherPorts := by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h

private def copySlots := SuccessorFields.prependCopy Port.slots .scratch1 .scratch2

/-- Separate the leading block of the incident stream in forward bit order. -/
def splitCross : FiniteRoutine Port :=
  (copySlots.followedBy (SortGather.skip.onPorts gatherPorts)).followedBy
    (reverseOnto .scratch2 .crossSend)

/-- Tick cost for separating a complete outgoing block of five-word records from the incident
stream and restoring it in forward bit order. -/
def splitCost (slots w : ℕ) := slots*(40*w+17)+4

theorem splitCross_runs (n w : ℕ) (s : Stacks Port) (data tail : List Bool)
    (hlen : data.length = n*(5*w)) (hb : s .crossReceive = data ++ tail)
    (hc : s .crossSend = []) (hw : s .width = List.replicate w true)
    (hn : s .slots = List.replicate n true) (ht : s .scratch1 = []) (hu : s .scratch2 = []) :
    splitCross.Runs (splitCost n w) s
      (Function.update (Function.update s .crossReceive tail) .crossSend data) := by
  let m := Function.update s Port.scratch1 (List.replicate n true)
  have copy := SuccessorFields.prependCopy_runs Port.slots .scratch1 .scratch2
    (by decide) (by decide) (by decide) s hu
  rw [hn, ht, List.append_nil, List.length_replicate] at copy
  let u := Function.update (Function.update s Port.crossReceive tail) .scratch2 data.reverse
  have move := SortGather.skip_runs w n data tail [] (s .current) (s .next) hlen
  simp only [List.append_nil] at move
  have lifted : (SortGather.skip.onPorts gatherPorts).Runs (n*(30*w+12)+1) m u := by
    apply SortGather.skip.runs_onPorts_framed injective_gatherPorts move
    · intro j
      cases j <;> simp [gatherPorts, SortGather.store, m, hb, hw, hu, hc]
    · intro j
      cases j <;> simp [gatherPorts, SortGather.store, u, ht, hw, hc]
    · intro j hj
      have h₁ := Ne.symm (hj .block)
      have h₂ := Ne.symm (hj .saved)
      have h₃ := Ne.symm (hj .offset)
      simp only [gatherPorts] at h₁ h₂ h₃
      simp [u, m, h₁, h₂, h₃]
  let out := Function.update (Function.update s Port.crossReceive tail) .crossSend data
  have rewind := reverseOnto_runs (src := Port.scratch2) (dst := .crossSend) (by decide) u out
    (by simp [out, hu]) (by simp [u, out, hc]) (by
      intro j h₁ h₂
      simp [u, out, h₁, h₂])
  simp only [u, Function.update_self, List.length_reverse, hlen] at rewind
  have h := (FiniteRoutine.Runs.followedBy copy lifted).followedBy rewind
  unfold splitCross copySlots
  convert h using 1
  unfold splitCost
  ring

private def clearCurrent : FiniteRoutine Port := .ofRoutine {
  entry := ()
  code := fun _ => .pop .current fun b => b.map fun _ => () }

private theorem clearCurrent_runs (s : Stacks Port) :
    clearCurrent.Runs ((s .current).length+1) s (Function.update s .current []) := by
  generalize hx : s Port.current = xs
  induction xs generalizing s with
  | nil =>
    have hp := StackStep.pop (s := s) (code := clearCurrent.body.standalone)
      (q := some clearCurrent.body.entry)
      (show clearCurrent.body.standalone (some clearCurrent.body.entry) =
          .pop .current (fun b => b.map fun _ => ()) from rfl)
    rw [hx] at hp
    exact .cons hp (.nil ..)
  | cons b xs ih =>
    have hp := StackStep.pop (s := s) (code := clearCurrent.body.standalone)
      (q := some clearCurrent.body.entry)
      (show clearCurrent.body.standalone (some clearCurrent.body.entry) =
          .pop .current (fun b => b.map fun _ => ()) from rfl)
    rw [hx] at hp
    have hr := ih (Function.update s .current xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hp hr

/-- Install the completed row outputs as the input of the following layer. -/
def advance : FiniteRoutine Port := clearCurrent.followedBy (reverseOnto .next .current)

theorem advance_runs (s : Stacks Port) :
    advance.Runs ((s .current).length + 2*(s .next).length + 2) s
      (Function.update (Function.update s .next []) .current (s .next).reverse) := by
  let m := Function.update s Port.current []
  let out := Function.update (Function.update s Port.next []) .current (s .next).reverse
  have move := reverseOnto_runs (src := Port.next) (dst := .current) (by decide) m out
    (by simp [out]) (by simp [out, m]) (by intro j h₁ h₂; simp [m, out, h₁, h₂])
  have h := FiniteRoutine.Runs.followedBy (clearCurrent_runs s) move
  change advance.Runs ((s .current).length+1+(2*(s .next).length+1)) s out at h
  exact (show (s .current).length+1+(2*(s .next).length+1) = (s .current).length+2*(s .next).length+2
    by omega) ▸ h

end RAMTape.SortBoundary

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CircuitSize.lean
section

/-!
# Minimum exact circuit size

Every formal polynomial has a division-free arithmetic circuit. Taking the
minimum over topologically ordered circuits therefore defines the gate count
`L_F` of §1, including zero-gate circuits for variables and field constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ τ : Type*} [CommRing R]

/-- A single scalar input is an output of a circuit with no binary gates. -/
def Circuit.constant (a : R) : Circuit R σ 0 := ⟨.nil, .const a⟩

/-- A single variable is an output of a circuit with no binary gates. -/
def Circuit.variable (i : σ) : Circuit R σ 0 := ⟨.nil, .var i⟩

@[simp] theorem Circuit.polynomial_constant (a : R) :
    (Circuit.constant a : Circuit R σ 0).polynomial = MvPolynomial.C a := rfl

@[simp] theorem Circuit.polynomial_variable (i : σ) :
    (Circuit.variable i : Circuit R σ 0).polynomial = MvPolynomial.X i := rfl

/-- Every multivariate polynomial is the formal output of a finite exact circuit. -/
theorem exists_circuit_polynomial (p : MvPolynomial σ R) :
    ∃ n, ∃ c : Circuit R σ n, c.polynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, Circuit.constant a, rfl⟩
  | add p q hp hq =>
    obtain ⟨n, c, rfl⟩ := hp
    obtain ⟨m, d, rfl⟩ := hq
    exact ⟨n + m + 1, Circuit.combine .add c d, Circuit.polynomial_combine ..⟩
  | mul_X p i hp =>
    obtain ⟨n, c, rfl⟩ := hp
    exact ⟨n + 0 + 1, Circuit.combine .mul c (Circuit.variable i),
      Circuit.polynomial_combine ..⟩

/-- The least number of binary addition, subtraction and multiplication gates
in a circuit computing `p` as a formal polynomial, with arbitrary scalar inputs. -/
noncomputable def circuitSize (p : MvPolynomial σ R) : ℕ := by
  classical
  exact Nat.find (exists_circuit_polynomial p)

theorem circuitSize_spec (p : MvPolynomial σ R) :
    ∃ c : Circuit R σ (circuitSize p), c.polynomial = p := by
  classical
  exact Nat.find_spec (exists_circuit_polynomial p)

theorem circuitSize_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    circuitSize p ≤ n ↔ ∃ m ≤ n, ∃ c : Circuit R σ m, c.polynomial = p := by
  classical
  exact Nat.find_le_iff (exists_circuit_polynomial p) n

theorem circuitSize_le_of_circuit {n : ℕ} (c : Circuit R σ n) :
    circuitSize c.polynomial ≤ n :=
  circuitSize_le_iff.mpr ⟨n, le_rfl, c, rfl⟩

@[simp] theorem circuitSize_C (a : R) : circuitSize (MvPolynomial.C (σ := σ) a) = 0 :=
  Nat.eq_zero_of_le_zero (circuitSize_le_of_circuit (Circuit.constant a))

@[simp] theorem circuitSize_X (i : σ) : circuitSize (MvPolynomial.X (R := R) i) = 0 :=
  Nat.eq_zero_of_le_zero (circuitSize_le_of_circuit (Circuit.variable i))

theorem circuitSize_binOp_le (op : BinOp) (p q : MvPolynomial σ R) :
    circuitSize (op.apply p q) ≤ circuitSize p + circuitSize q + 1 := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  obtain ⟨d, hd⟩ := circuitSize_spec q
  simpa only [Circuit.polynomial_combine, hc, hd] using
    circuitSize_le_of_circuit (Circuit.combine op c d)

/-- Replacing variables by variables or constants preserves an upper bound
on the number of binary gates, regardless of the field constants used. -/
theorem circuitSize_projection_le (φ : Projection R σ τ) (p : MvPolynomial σ R) :
    circuitSize (φ.hom p) ≤ circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  simpa only [Circuit.project_polynomial, hc] using circuitSize_le_of_circuit (c.subst φ id)

/-- Applying a scalar homomorphism to the output cannot increase its minimum gate count. -/
theorem circuitSize_map_le {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    circuitSize (MvPolynomial.map f p) ≤ circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  simpa only [Circuit.map_polynomial, hc] using circuitSize_le_of_circuit (c.mapConstants f)

/-- Section 1's reduction to one algebraically closed field. For a polynomial over
the prime field `k`, a lower bound over its algebraic closure `K` holds with the
same numerical value over every field extension `F` of `k`. -/
theorem circuitSize_descent_le {k K F : Type*} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [IsAlgClosed K] (p : MvPolynomial σ k) :
    circuitSize (MvPolynomial.map (algebraMap k K) p) ≤
      circuitSize (MvPolynomial.map (algebraMap k F) p) := by
  obtain ⟨c, hc⟩ := circuitSize_spec (MvPolynomial.map (algebraMap k F) p)
  obtain ⟨f, hf⟩ := c.exists_scalar_relabeling (K := K) p hc
  simpa only [hf] using circuitSize_le_of_circuit (c.mapConstants f)

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMChoices.lean
section

/-!
# Choosing the internal primed bits of Section 11

The first pass visits the `2Rn` endpoint positions in flattened address order. At
the designated endpoint of each shared bit it branches once and writes that choice
to scratch. All initial memory outside those writes is preserved. No consistency
test on a primed sorting or successor message is part of this pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {N w : ℕ}

/-- Designated positions in the order the first pass visits them. -/
def owners (own : Fin N → Bool) : List (Fin N) := (List.finRange N).filter own

@[simp] theorem mem_owners (own : Fin N → Bool) (i : Fin N) : i ∈ owners own ↔ own i = true := by
  simp [owners]

theorem owners_nodup (own : Fin N → Bool) : (owners own).Nodup := (List.nodup_finRange N).filter _

theorem owners_length_le (own : Fin N → Bool) : (owners own).length ≤ N := by
  simpa [owners] using List.length_filter_le own (List.finRange N)

/-- A simultaneous choice of the shared bits indexed by their unique owners. -/
abbrev Assignment (own : Fin N → Bool) := {i : Fin N // own i = true} → Bool

/-- Only the restriction to the designated positions is used. -/
def bitAt {own : Fin N → Bool} (f : Assignment own) (i : Fin N) : Bool :=
  if h : own i then f ⟨i, h⟩ else false

/-- Branch choices in ascending endpoint order. -/
def branches {own : Fin N → Bool} (f : Assignment own) : List Bool := (owners own).map (bitAt f)

/-- An exact-length branch stream is equivalent to the independent bit choices. -/
def branchEquiv (own : Fin N → Bool) :
    {bs : List Bool // bs.length = (owners own).length} ≃ Assignment own where
  toFun bs i := bs.val[(owners own).idxOf i.val]'((List.idxOf_lt_length_of_mem ((mem_owners own _).mpr i.property)).trans_eq bs.property.symm)
  invFun f := ⟨branches f, by simp [branches]⟩
  left_inv bs := by
    apply Subtype.ext
    apply List.ext_getElem (by simpa [branches] using bs.property.symm)
    intro i hi hj
    have hx : i < (owners own).length := bs.property ▸ hj
    have hown := (mem_owners own _).mp (List.getElem_mem (l := owners own) hx)
    simp [branches, bitAt, hown, (owners_nodup own).idxOf_getElem _ hx]
  right_inv f := by
    funext i
    simp [branches, bitAt, i.property]

/-- Control for the single call associated to a position. -/
inductive CellControl
  | visit
  | emit (bit : Bool)
  | done

/-- The classifier, scratch address and successor state are computed from the public
position. This call takes one instruction at an unselected cell and three at an owner. -/
def cellCall (own : Bool) (addr next : Word w) (bitWord : Bool → Word w) : BurstRAM.Program w CellControl where
  start _ := .visit
  step
    | .visit => if own then .branch CellControl.emit else .finish (some next)
    | .emit b => .write addr (bitWord b) .done
    | .done => .finish (some next)

@[simp] theorem execute_cell_owner (addr next : Word w) (bitWord : Bool → Word w)
    (m : Memory w) (b : Bool) :
    execute (cellCall true addr next bitWord) 3 .visit m [b] =
      some ⟨[.choice b, .write addr (bitWord b)], some next⟩ := rfl

@[simp] theorem execute_cell_skip (addr next : Word w) (bitWord : Bool → Word w) (m : Memory w) :
    execute (cellCall false addr next bitWord) 3 .visit m [] = some ⟨[], some next⟩ := rfl

/-- Scan the full endpoint list, retaining an exact branch stream. The address is
injective across all endpoints. The per-cell reports above implement its memory update. -/
def scan (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w) :
    List (Fin N) → List Bool → Memory w → Option (Memory w)
  | [], bits, m => if bits.isEmpty then some m else none
  | i :: cells, bits, m =>
    if own i then
      match bits with
      | [] => none
      | b :: bs => scan own addr bitWord cells bs (writeMemory m (addr i) (bitWord b))
    else scan own addr bitWord cells bits m

/-- Scan the entire input rectangle in order, consuming and storing one branch bit at each
designated owner and requiring the stream to be exhausted. -/
def firstPass (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (bits : List Bool) (m : Memory w) : Option (Memory w) :=
  scan own addr bitWord (List.finRange N) bits m

private theorem scan_accepts (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (cells : List (Fin N)) (bits : List Bool) (m : Memory w) :
    (scan own addr bitWord cells bits m).isSome ↔ bits.length = (cells.filter own).length := by
  induction cells generalizing bits m with
  | nil => cases bits <;> simp [scan]
  | cons i cells ih => cases h : own i <;> cases bits <;> simp [scan, h, ih]

/-- Both a short stream and a stream with extra branch choices reject. -/
theorem firstPass_accepts (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (bits : List Bool) (m : Memory w) :
    (firstPass own addr bitWord bits m).isSome ↔ bits.length = (owners own).length :=
  scan_accepts ..

/-- Accepted streams are in bijection with all assignments, for arbitrary initial memory. -/
def admissibleEquiv (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (m : Memory w) : {bs : List Bool // (firstPass own addr bitWord bs m).isSome} ≃ Assignment own :=
  (Equiv.subtypeEquivRight (fun bs ↦ firstPass_accepts own addr bitWord bs m)).trans (branchEquiv own)

/-- Each selected position receives its prescribed word, independent of old scratch contents. -/
def store (addr : Fin N ↪ Word w) (values : Fin N → Word w) :
    List (Fin N) → Memory w → Memory w
  | [], m => m
  | i :: cells, m => store addr values cells (writeMemory m (addr i) (values i))

private theorem scan_assignment (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (f : Fin N → Bool) (cells : List (Fin N)) (m : Memory w) :
    scan own addr bitWord cells ((cells.filter own).map f) m =
      some (store addr (bitWord ∘ f) (cells.filter own) m) := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih => cases h : own i <;> simp [scan, store, h, ih]

theorem firstPass_branches (own : Fin N → Bool) (addr : Fin N ↪ Word w) (bitWord : Bool → Word w)
    (f : Assignment own) (m : Memory w) :
    firstPass own addr bitWord (branches f) m = some (store addr (bitWord ∘ bitAt f) (owners own) m) :=
  scan_assignment ..

/-- Addresses outside the writes keep their original words, including all headers in
an address range disjoint from the scratch array. -/
theorem store_outside (addr : Fin N ↪ Word w) (values : Fin N → Word w) (cells : List (Fin N))
    (m : Memory w) (a : ℕ) (ha : ∀ i ∈ cells, a ≠ (addr i).val) :
    store addr values cells m a = m a := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    rw [store, ih _ (fun j hj ↦ ha j (List.mem_cons_of_mem _ hj))]
    simp [writeMemory, ha i (List.mem_cons_self ..)]

theorem store_at (addr : Fin N ↪ Word w) (values : Fin N → Word w) (cells : List (Fin N))
    (m : Memory w) {i : Fin N} (hi : i ∈ cells) : store addr values cells m (addr i).val = values i := by
  induction cells generalizing m with
  | nil => simp at hi
  | cons j cells ih =>
    by_cases hit : i ∈ cells
    · exact ih _ hit
    · have he : i = j := (List.mem_cons.mp hi).resolve_right hit
      subst j
      rw [store, store_outside]
      · simp [writeMemory]
      · intro j hj h
        exact hit (addr.injective (Fin.ext h) ▸ hj)

/-- A contiguous rectangular scratch region following the headers. -/
def scratchAddress (base : ℕ) (fit : base + N ≤ 2 ^ w) : Fin N ↪ Word w where
  toFun i := ⟨base + i.val, (Nat.add_lt_add_left i.isLt base).trans_le fit⟩
  inj' _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem store_header (base : ℕ) (fit : base + N ≤ 2 ^ w) (values : Fin N → Word w)
    (cells : List (Fin N)) (m : Memory w) {a : ℕ} (ha : a < base) :
    store (scratchAddress base fit) values cells m a = m a := by
  apply store_outside
  intro i _
  change a ≠ base + i.val
  omega

/-- A per-cell report, retaining the actual choice even when the overwritten word already
has the chosen value. `next` allows the caller to supply the encoded successor cursor. -/
def cellReport (own : Bool) (addr next : Word w) (bitWord : Bool → Word w) (b : Bool) : Report w :=
  ⟨if own then [.choice b, .write addr (bitWord b)] else [], some next⟩

theorem execute_cellReport (own : Bool) (addr next : Word w) (bitWord : Bool → Word w)
    (m : Memory w) (b : Bool) :
    execute (cellCall own addr next bitWord) 3 .visit m (if own then [b] else []) =
      some (cellReport own addr next bitWord b) := by cases own <;> rfl

/-- Genuine per-cell reports for the first pass in its cursor order. -/
def reports (own : Fin N → Bool) (addr : Fin N ↪ Word w) (next : Fin N → Word w)
    (bitWord : Bool → Word w) (f : Fin N → Bool) (cells : List (Fin N)) : List (Report w) :=
  cells.map (fun i ↦ cellReport (own i) (addr i) (next i) bitWord (f i))

/-- Replaying the actual event reports gives exactly the scratch updates. -/
theorem after_reports (own : Fin N → Bool) (addr : Fin N ↪ Word w) (next : Fin N → Word w)
    (bitWord : Bool → Word w) (f : Fin N → Bool) (cells : List (Fin N)) (m : Memory w) :
    after m ((reports own addr next bitWord f cells).map Report.events).flatten =
      store addr (bitWord ∘ f) (cells.filter own) m := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    cases h : own i <;>
      simpa [reports, cellReport, h, store, after, update] using ih (m := _)

/-- The paper charges one unit to start every call and one for every scratch write. -/
theorem reports_cost (own : Fin N → Bool) (addr : Fin N ↪ Word w) (next : Fin N → Word w)
    (bitWord : Bool → Word w) (f : Fin N → Bool) (cells : List (Fin N)) :
    RAMBuckets.cost Report.probes (reports own addr next bitWord f cells) =
      cells.length + (cells.filter own).length := by
  induction cells with
  | nil => rfl
  | cons i cells ih =>
    cases h : own i <;>
      simp [reports, cellReport, h, RAMBuckets.cost, Report.probes, countProbes] at ih ⊢ <;> omega

/-- At most one write probe and one call per cell. Unselected cells only use their call. -/
theorem firstPass_budget (own : Fin N → Bool) :
    (List.finRange N).length = N ∧ (owners own).length ≤ N ∧
      (List.finRange N).length + (owners own).length ≤ 2*N := by
  have := owners_length_le own
  simp only [List.length_finRange]
  exact ⟨trivial, this, by omega⟩

end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMCopy.lean
section

/-!
# Assembling the inputs to the primed parses

The second pass of Section 11 copies the prescribed literal or a word from its designated
source to each rectangular output position. The first-pass scratch and header addresses
are separate from the output region. The machine copies the bits even when the assembled
primed message would fail a validator at a primed site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {N w : ℕ}

/-- The value of a copied input cell is either an immediate word or a word read from external
memory. -/
inductive CopySource (w : ℕ)
  | literal (value : Word w)
  | fetch (address : Word w)

/-- Read the indicated word, or take the literal without an external probe. -/
def CopySource.get (m : Memory w) : CopySource w → Word w
  | .literal v => v
  | .fetch a => m a.val

/-- The source addresses carrying choices and headers are disjoint from the output array. -/
def CopySeparated (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) : Prop :=
  ∀ i j a, source i = .fetch a → a ≠ dest j

private theorem get_writeMemory (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (hsep : CopySeparated dest source) (m : Memory w) (i j : Fin N) (v : Word w) :
    CopySource.get (writeMemory m (dest j) v) (source i) = CopySource.get m (source i) := by
  cases h : source i with
  | literal => rfl
  | fetch a =>
    have ha : a.val ≠ (dest j).val := fun h' ↦ hsep i j a h (Fin.ext h')
    simp [CopySource.get, writeMemory, ha]

/-- The copy loop reads each input from the current memory. -/
def scanCopies (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) :
    List (Fin N) → Memory w → Memory w
  | [], m => m
  | i :: cells, m => scanCopies dest source cells (writeMemory m (dest i) (CopySource.get m (source i)))

/-- Assemble all endpoint positions in ascending rectangular address order. -/
def secondPass (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) (m : Memory w) : Memory w :=
  scanCopies dest source (List.finRange N) m

/-- Because the output does not overwrite a source, every read sees the word left by
initialization or by the first pass. -/
theorem scanCopies_store (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (hsep : CopySeparated dest source) (cells : List (Fin N)) (m : Memory w) :
    scanCopies dest source cells m = store dest (fun i ↦ CopySource.get m (source i)) cells m := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    rw [scanCopies, store, ih]
    congr 1
    funext j
    exact get_writeMemory dest source hsep m j i _

theorem secondPass_at (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) (m : Memory w)
    (hsep : CopySeparated dest source) (i : Fin N) :
    secondPass dest source m (dest i).val = CopySource.get m (source i) := by
  rw [secondPass, scanCopies_store dest source hsep]
  exact store_at _ _ _ _ (by simp)

/-- Every address outside the assembled array keeps its initial value, even in a layout
where some source addresses overlap with output addresses. -/
theorem secondPass_outside (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) (m : Memory w)
    (a : ℕ) (ha : ∀ i, a ≠ (dest i).val) : secondPass dest source m a = m a := by
  have h (cells : List (Fin N)) (mem : Memory w) : scanCopies dest source cells mem a = mem a := by
    induction cells generalizing mem with
    | nil => rfl
    | cons i cells ih => rw [scanCopies, ih]; simp [writeMemory, ha]
  exact h _ _

/-- Private control for one item: fetch a source if necessary, write the word, then
return the next public cursor. -/
inductive CopyControl (w : ℕ)
  | visit
  | write (value : Word w)
  | done

/-- One deterministic burst that obtains a source word, writes it to the destination and
returns the next cursor. -/
def copyCall (src : CopySource w) (dest next : Word w) : BurstRAM.Program w (CopyControl w) where
  start _ := .visit
  step
    | .visit => match src with
      | .literal v => .write dest v .done
      | .fetch a => .read a CopyControl.write
    | .write v => .write dest v .done
    | .done => .finish (some next)

/-- Exact copy trace and successor cursor, including a source read when the word comes from
memory. -/
def copyReport (src : CopySource w) (dest next : Word w) (m : Memory w) : Report w :=
  ⟨match src with
    | .literal v => [.write dest v]
    | .fetch a => [.read a (m a.val), .write dest (m a.val)], some next⟩

/-- Each deterministic call finishes in at most three elementary RAM instructions. -/
theorem execute_copyCall (src : CopySource w) (dest next : Word w) (m : Memory w) :
    execute (copyCall src dest next) 3 .visit m [] = some (copyReport src dest next m) := by
  cases src <;> rfl

theorem after_copyReport (src : CopySource w) (dest next : Word w) (m : Memory w) :
    after m (copyReport src dest next m).events = writeMemory m dest (CopySource.get m src) := by
  cases src <;> rfl

/-- Reports generated by the actual memory reads and writes of the loop. -/
def copyReports (dest : Fin N ↪ Word w) (source : Fin N → CopySource w) (next : Fin N → Word w) :
    List (Fin N) → Memory w → List (Report w)
  | [], _ => []
  | i :: cells, m => copyReport (source i) (dest i) (next i) m ::
    copyReports dest source next cells (writeMemory m (dest i) (CopySource.get m (source i)))

/-- Replaying the reports exactly implements the second-pass memory update. -/
theorem after_copyReports (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (next : Fin N → Word w) (cells : List (Fin N)) (m : Memory w) :
    after m ((copyReports dest source next cells m).map Report.events).flatten =
      scanCopies dest source cells m := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    simp only [copyReports, List.map_cons, List.flatten_cons, scanCopies]
    rw [show ∀ es tail, after m (es ++ tail) = after (after m es) tail by simp [after]]
    rw [after_copyReport, ih]

/-- All recorded reads use their actual values in external memory. -/
theorem correct_copyReports (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (next : Fin N → Word w) (cells : List (Fin N)) (m : Memory w) :
    Correct m ((copyReports dest source next cells m).map Report.events).flatten := by
  induction cells generalizing m with
  | nil => trivial
  | cons i cells ih =>
    cases h : source i <;>
      simp [copyReports, h, copyReport, CopySource.get, Correct, update, ih]

/-- One call and at most two probes per position, regardless of the copied values. -/
theorem copyReports_cost_le (dest : Fin N ↪ Word w) (source : Fin N → CopySource w)
    (next : Fin N → Word w) (cells : List (Fin N)) (m : Memory w) :
    RAMBuckets.cost Report.probes (copyReports dest source next cells m) ≤ 3 * cells.length := by
  induction cells generalizing m with
  | nil => rfl
  | cons i cells ih =>
    have h := ih (writeMemory m (dest i) (CopySource.get m (source i)))
    have hp : (copyReport (source i) (dest i) (next i) m).probes ≤ 2 := by
      cases source i <;> simp [copyReport, Report.probes, countProbes]
    simp only [copyReports, RAMBuckets.cost, List.length_cons]
    omega

end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMLayout.lean
section

/-!
# The rectangle of primed input positions

Sections 9.2 and 11 fix two consecutive groups with the same literal program
prefix. Every row of the rectangle consists of that prefix, the site address,
four header and cut bits, the incident ports, and zero padding. Only a middle
cut bit at the first group or an existing send port is a branch location.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout RAMSerialization

/-- Lengths of the pair's supplied header arrays. -/
structure Lengths where
  /-- Number of bits in the index of each of the two consecutive groups. -/
  index : ℕ
  /-- Number of advice bits supplied in the pair's common header. -/
  advice : ℕ
  /-- Number of supplied cut bits on the incoming side of the first group. -/
  leftCut : ℕ
  /-- Number of shared cut bits chosen between the first and second groups. -/
  middleCut : ℕ
  /-- Number of supplied cut bits on the outgoing side of the second group. -/
  rightCut : ℕ
  /-- Number of header words reserved for each of the left and right cut arrays. -/
  cutCapacity : ℕ
  leftFit : leftCut ≤ cutCapacity
  rightFit : rightCut ≤ cutCapacity

/-- Public fixed offsets of one-bit-per-word header fields. -/
inductive Header (L : Lengths)
  | group (g : Fin 2) (i : Fin L.index)
  | advice (i : Fin L.advice)
  | leftCut (i : Fin L.leftCut)
  | rightCut (i : Fin L.rightCut)
  deriving DecidableEq

/-- Size of the reserved header in words. Three cut lengths precede two group indices, the
advice and two outer cut arrays. -/
def Header.count (L : Lengths) := 3 + 2*L.index + L.advice + 2*L.cutCapacity

/-- Physical word address of a supplied header bit, using one word per bit and the reserved
stride between the outer cuts. -/
def Header.address {L : Lengths} (j : Header L) : Fin (Header.count L) :=
  match j with
  | .group g i => ⟨3 + g.val * L.index + i.val, by
      rcases (show g.val = 0 ∨ g.val = 1 by have := g.isLt; omega) with hg | hg <;>
        simp [hg, Header.count] <;> omega⟩
  | .advice i => ⟨3 + 2*L.index + i.val, by unfold Header.count; omega⟩
  | .leftCut i => ⟨3 + 2*L.index + L.advice + i.val, by have := L.leftFit; unfold Header.count; omega⟩
  | .rightCut i => ⟨3 + 2*L.index + L.advice + L.cutCapacity + i.val, by have := L.rightFit; unfold Header.count; omega⟩

/-- Index a complete internal assignment, allowing every value on all
directed transcript bits as well as on the middle cut. -/
abbrev Internal (L : Lengths) (r H w : ℕ) :=
  (Fin L.middleCut) ⊕ (Fin 2 × RAMLayout.SharedBit r H w)

/-- A site in the pair of primed groups, identified by its group and its `r`-bit site index. -/
abbrev Site (r : ℕ) := Fin 2 × Fin (2^r)

/-- The five parts of a row, in the paper's order. -/
abbrev Field (P r H w pad : ℕ) :=
  Fin P ⊕ Fin r ⊕ Fin 4 ⊕ RAMLayout.Slot r H w ⊕ Fin pad

/-- One bit position in the input rectangle, specified by a group, a site and a field within
that site's row. -/
abbrev Cell (P r H w pad : ℕ) := Site r × Field P r H w pad

/-- The position within a row has exactly the arithmetic offset obtained by
concatenating its fields. -/
def fieldIndex (P r H w pad : ℕ) :
    Field P r H w pad ≃ Fin (P+(r+(4+(width r H w+pad)))) :=
  let ports := ((offset r H w).sumCongr (Equiv.refl (Fin pad))).trans finSumFinEquiv
  let header := ((Equiv.refl (Fin 4)).sumCongr ports).trans finSumFinEquiv
  let address := ((Equiv.refl (Fin r)).sumCongr header).trans finSumFinEquiv
  ((Equiv.refl (Fin P)).sumCongr address).trans finSumFinEquiv

/-- Row-major flattening for the two groups, all their sites and all their
bit positions. -/
def cellIndex (P r H w pad : ℕ) : Cell P r H w pad ≃
    Fin ((2 * 2^r) * (P+(r+(4+(width r H w+pad))))) :=
  (finProdFinEquiv.prodCongr (fieldIndex P r H w pad)).trans finProdFinEquiv

variable {P r H w pad : ℕ} {L : Lengths}

/-- Prefix and address are private literals. The only external probes in a
row position are a prescribed header read or a read at a chosen endpoint. -/
inductive Ref (L : Lengths) (r H w : ℕ)
  | literal (value : Bool)
  | header (j : Header L)
  | shared (b : Internal L r H w)

/-- Resolve the four bits following the address. Beyond a supplied field's
length the bit is a literal zero. -/
def headerRef (L : Lengths) (g : Fin 2) (v : Fin (2^r)) (i : Fin 4) : Ref L r H w :=
  match i.val with
  | 0 => if h : v.val < L.index then .header (.group g ⟨v.val,h⟩) else .literal false
  | 1 => if h : v.val < L.advice then .header (.advice ⟨v.val,h⟩) else .literal false
  | 2 => if g = 0 then
      if h : v.val < L.leftCut then .header (.leftCut ⟨v.val,h⟩) else .literal false
    else if h : v.val < L.middleCut then .shared (.inl ⟨v.val,h⟩) else .literal false
  | _ => if g = 0 then
      if h : v.val < L.middleCut then .shared (.inl ⟨v.val,h⟩) else .literal false
    else if h : v.val < L.rightCut then .header (.rightCut ⟨v.val,h⟩) else .literal false

/-- Resolve a row bit to a literal, a supplied header bit or an internal shared bit. Padding
and missing ports resolve to zero. -/
def cellRef (L : Lengths) (prefixBits : Fin P → Bool) (c : Cell P r H w pad) : Ref L r H w :=
  match c.2 with
  | .inl p => .literal (prefixBits p)
  | .inr (.inl a) => .literal (RAMSerialization.wordBits r c.1.2 a)
  | .inr (.inr (.inl i)) => headerRef L c.1.1 c.1.2 i
  | .inr (.inr (.inr (.inl port))) =>
    match hs : source (c.1.2, port) with
    | none => .literal false
    | some u => .shared (.inr (c.1.1, ⟨u, source_shared hs⟩))
  | .inr (.inr (.inr (.inr _))) => .literal false

/-- Read the Boolean value of a row reference using the supplied header and the assignment to
internal bits. -/
def Ref.value (hdr : Header L → Bool) (bits : Internal L r H w → Bool) : Ref L r H w → Bool
  | .literal b => b
  | .header j => hdr j
  | .shared j => bits j

/-- Only the outgoing middle-cut slot of group zero and existing send slots
are visited as binary branches during the first pass. -/
def cellOwner (L : Lengths) (c : Cell P r H w pad) : Bool :=
  match c.2 with
  | .inr (.inr (.inl j)) => decide (j = 3 ∧ c.1.1 = 0 ∧ c.1.2.val < L.middleCut)
  | .inr (.inr (.inr (.inl port))) => decide (IsSend (c.1.2, port))
  | _ => false

private def owner (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) : Cell P r H w pad :=
  match b with
  | .inl v => ((0, ⟨v.val, v.isLt.trans_le hmid⟩), .inr (.inr (.inl 3)))
  | .inr (g, port) => ((g, port.val.1), .inr (.inr (.inr (.inl port.val.2))))

private theorem owner_designated (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) :
    cellOwner L (owner (P := P) (pad := pad) hmid b) = true := by
  rcases b with v | ⟨g, port⟩
  · simp [owner, cellOwner, v.isLt]
  · simpa [owner, cellOwner] using port.property

private def ownerBit (c : {c : Cell P r H w pad // cellOwner L c = true}) : Internal L r H w := by
  rcases c with ⟨⟨⟨g,v⟩, p | (a | (i | (port | padbit)))⟩, hc⟩
  · simp [cellOwner] at hc
  · simp [cellOwner] at hc
  · simp [cellOwner] at hc
    exact .inl ⟨v.val,hc.2.2⟩
  · exact .inr (g, ⟨(v,port), by simpa [cellOwner] using hc⟩)
  · simp [cellOwner] at hc

/-- A bijection, including multiplicities, from the bits in (9.4) to the
exact cells where the first-pass RAM makes a branch. -/
def ownerEquiv (P pad : ℕ) (hmid : L.middleCut ≤ 2^r) :
    Internal L r H w ≃ {c : Cell P r H w pad // cellOwner L c = true} where
  toFun b := ⟨owner hmid b, owner_designated hmid b⟩
  invFun := ownerBit
  left_inv b := by
    rcases b with v | ⟨g, port⟩
    · rfl
    · rfl
  right_inv c := by
    rcases c with ⟨⟨⟨g,v⟩, p | (a | (i | (port | padbit)))⟩, hc⟩
    · simp [cellOwner] at hc
    · simp [cellOwner] at hc
    · obtain ⟨rfl,rfl,hv⟩ : i = 3 ∧ g = 0 ∧ v.val < L.middleCut := by simpa [cellOwner] using hc
      rfl
    · rfl
    · simp [cellOwner] at hc

/-- Physical cell that stores one chosen bit, for second-pass random access. -/
def chosenAddress (P pad : ℕ) (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) :=
  cellIndex P r H w pad ((ownerEquiv P pad hmid b).val)

end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMRows.lean
section

/-!
# Full coefficient-machine inputs of the two primed groups

Resolving the rectangular scratch or header reference at each bit position
reproduces the exact tape in Section 9.2. The equality is for all shared bit
assignments. The raw sort and successor messages are never parsed here.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM RAMLayout RAMSerialization

variable {n r H w : ℕ} {L : Lengths}

/-- Number of trailing zero bits after the program prefix, site address, four header bits and
incident ports in a length-`n` input row. -/
def padding (p : UniversalMachine.Program) (n r H w : ℕ) : ℕ :=
  n - ((UniversalMachine.programPrefix p).length + (r + 4 + width r H w))

/-- Positions in a complete primed input row, including the actual program prefix and the
trailing padding for length `n`. -/
abbrev RowField (p : UniversalMachine.Program) (n r H w : ℕ) :=
  Field (UniversalMachine.programPrefix p).length r H w (padding p n r H w)

/-- Identify the typed fields of a fitting primed input row with their bit positions in the
length-`n` tape. -/
def rowIndex (p : UniversalMachine.Program) (hf : ProcessorInput.Fits p n r H w) :
    RowField p n r H w ≃ Fin n :=
  (fieldIndex ..).trans (finCongr (by unfold padding ProcessorInput.Fits at *; omega))

/-- The untested incident bits of a primed group are precisely its assigned
sending bits, copied to their matching ports and clamped at missing ports. -/
def incident (bits : Internal L r H w → Bool) (u : Site r) (j : Fin (width r H w)) : Bool :=
  (assignmentEquiv r H w (fun t ↦ bits (.inr (u.1,t)))).val (u.2, (offset r H w).symm j)

/-- The four one-bit header fields as they appear on a primed tape. -/
def siteHeader (hdr : Header L → Bool) (bits : Internal L r H w → Bool) (u : Site r) :
    ProcessorInput.Header := fun j ↦ (headerRef L u.1 u.2 j).value hdr bits

/-- Full `n`-bit input whose ordered parses occur in (9.4). -/
def input (p : UniversalMachine.Program) (hf : ProcessorInput.Fits p n r H w) (hdr : Header L → Bool)
    (bits : Internal L r H w → Bool) (u : Site r) : Fin n → Bool :=
  ProcessorInput.encode p n u.2 (siteHeader hdr bits u) (incident bits u) hf

private theorem port_value {p : UniversalMachine.Program} (prefixBits : Fin (UniversalMachine.programPrefix p).length → Bool)
    (hdr : Header L → Bool) (bits : Internal L r H w → Bool) (u : Site r) (port : Slot r H w) :
    (cellRef (pad := padding p n r H w) L prefixBits
      (u, .inr (.inr (.inr (.inl port))))).value hdr bits = incident bits u (offset r H w port) := by
  simp only [incident, Equiv.symm_apply_apply]
  change _ = ((source (u.2,port)).map _).getD false
  simp only [cellRef]
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i v h
    conv_rhs => rw [h]
    change bits (.inr (u.1,⟨v,source_shared h⟩)) =
      (if hv : IsSend v then bits (.inr (u.1,⟨v,hv⟩)) else false)
    rw [dite_eq_left (source_shared h)]

private theorem payload_at (p : UniversalMachine.Program) (v : Fin (2^r)) (head : ProcessorInput.Header)
    (inc : Fin (width r H w) → Bool) {j : ℕ} (hj : j < r + 4 + width r H w) :
    (ProcessorInput.tape p n v head inc)[(UniversalMachine.programPrefix p).length + j]? =
      (ProcessorInput.payload v head inc)[j]? := by
  rw [ProcessorInput.tape, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hj)]

/-- Every position enumerated by the counter agrees with the universal
machine's actual input, including the literal self-delimiting prefix and all
trailing padding. -/
theorem input_at (p : UniversalMachine.Program) (hf : ProcessorInput.Fits p n r H w)
    (hdr : Header L → Bool) (bits : Internal L r H w → Bool) (u : Site r) (f : RowField p n r H w) :
    input p hf hdr bits u (rowIndex p hf f) =
      (cellRef L (UniversalMachine.programPrefix p).get (u, f)).value hdr bits := by
  let pref := UniversalMachine.programPrefix p
  let head := siteHeader hdr bits u
  let inc := incident bits u
  let i := rowIndex p hf f
  have he : (ProcessorInput.tape p n u.2 head inc)[i.val]? = some (input p hf hdr bits u i) := by
    rw [List.getElem?_eq_getElem (by rw [ProcessorInput.length_tape p _ head inc hf]; exact i.isLt)]
    rfl
  apply Option.some.inj
  rw [← he]
  rcases f with j | (a | (t | (port | pad)))
  · change (ProcessorInput.tape p n u.2 head inc)[j.val]? = some (pref.get j)
    rw [ProcessorInput.tape, List.getElem?_append_left j.isLt, List.getElem?_eq_getElem j.isLt]
    rfl
  · change (ProcessorInput.tape p n u.2 head inc)[pref.length + a.val]? = some (wordBits r u.2 a)
    rw [payload_at p u.2 head inc (by have := a.isLt; omega)]
    exact ProcessorInput.payload_address ..
  · change (ProcessorInput.tape p n u.2 head inc)[pref.length + (r + t.val)]? = some (head t)
    rw [payload_at p u.2 head inc (by have := t.isLt; omega)]
    exact ProcessorInput.payload_header ..
  · change (ProcessorInput.tape p n u.2 head inc)[pref.length + (r + (4 + (offset r H w port).val))]? =
      some ((cellRef L pref.get (u, .inr (.inr (.inr (.inl port))))).value hdr bits)
    rw [port_value (n := n), payload_at p u.2 head inc (by have := (offset r H w port).isLt; omega),
      ← Nat.add_assoc]
    exact ProcessorInput.payload_incident ..
  · change (ProcessorInput.tape p n u.2 head inc)[pref.length + (r + (4 + (width r H w + pad.val)))]? =
      some false
    rw [ProcessorInput.tape, List.getElem?_append_right (by change pref.length ≤ _; omega),
      Nat.add_sub_cancel_left, List.getElem?_append_right (by rw [ProcessorInput.length_payload]; omega),
      ProcessorInput.length_payload]
    have hp := pad.isLt
    change pad.val < padding p n r H w at hp
    have heq : r + (4 + (width r H w + pad.val)) - (r+4+width r H w) = pad.val := by omega
    rw [heq, List.getElem?_eq_getElem (by simpa [padding] using hp)]
    simp

end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LinearNormalizationDirection.lean
section

/-!
# Choosing a direction for linear Noether normalization

Over an infinite field the highest homogeneous part of a nonzero polynomial
has a nonzero value on some vector whose first coordinate is nonzero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

/-- A monomial of maximal degree survives in the top homogeneous component. -/
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h

/-- Choose a direction avoiding both the coordinate hyperplane and the zero set
of the highest homogeneous part. -/
theorem exists_direction {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ≠ 0) :
    ∃ v : Fin (n + 1) → K, v 0 ≠ 0 ∧ eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  by_contra! h
  apply mul_ne_zero (X_ne_zero (R := K) (0 : Fin (n + 1))) (topComponent_ne_zero hp)
  apply MvPolynomial.funext
  intro v
  by_cases hv : v 0 = 0
  · simp [hv]
  · simp [h v hv]

end LinearNormalization

end VPVNP
end Computability
end OAI

end
