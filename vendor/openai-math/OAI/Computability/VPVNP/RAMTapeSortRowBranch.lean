-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.LinearNormalizationDirection
import OAI.Computability.VPVNP.RAMTapeSortField
import OAI.Computability.VPVNP.ParseEvents
import OAI.Computability.VPVNP.GradedComponents
import OAI.Computability.VPVNP.RAMTapeISASemantics
import OAI.Computability.VPVNP.StructuredStackCall

-- OAI/Computability/VPVNP/RAMTapeSortRowModel.lean
section

/-!
# Register layout and outcomes for a physical compare-exchange row

A local partner is fetched from the current block. At a cross-site layer
the outgoing block is compared with the site’s current records and the
incoming partner record supplies the other comparator operand. The flags
are retained in reverse chronological order, just as the output records are.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

/-- Source of the right comparison operand, either the fetched local partner, the outgoing
record, or the incoming record. -/
inductive RightSource | localRegister | outgoing | incoming
  deriving DecidableEq

/-- Select the row stack holding the right operand for this source. -/
def RightSource.port : RightSource → Port
  | .localRegister => .right
  | .outgoing => .crossSend
  | .incoming => .crossReceive

/-- Wire a record comparator into the row stacks, sending its output to the next block and its
validity bit to the flags stack. -/
def comparePorts (src : RightSource) : Sorter.Port → Port
  | .left => .left
  | .right => src.port
  | .width => .width
  | .widthBack => .widthBack
  | .savedLeft => .savedLeft
  | .savedRight => .savedRight
  | .tmp => .selectTmp
  | .next => .next
  | .valid => .flags

theorem comparePorts_injective (src : RightSource) : Function.Injective (comparePorts src) := by
  cases src <;> decide

variable {w B : ℕ}

/-- Choose the smaller or larger raw record according to the comparator orientation, choosing
the first on a minimum tie and the second on a maximum tie. -/
def chosen (keepMin : Bool) (a b : RawSlot w) : RawSlot w :=
  if Sorter.leDecision (Sorter.expected a b) == keepMin then a else b

/-- Test that both raw slots have canonical record tags. -/
def selectOK (a b : RawSlot w) : Bool :=
  Sorter.canonical (fun i => SuccessorTags.Tag.ofNat (a i).val) &&
    Sorter.canonical (fun i => SuccessorTags.Tag.ofNat (b i).val)

/-- Test canonicality of both slots and equality according to the record comparator. -/
def verifyOK (a b : RawSlot w) : Bool := selectOK a b && Sorter.equalDecision (Sorter.expected a b)

/-- All sources of a prepared row except the two cross-site streams. -/
structure Ready (s : Stacks Port) (block : Fin B → RawSlot w) (i j : Fin B)
    (localStride keepMin : Bool) : Prop extends FetchReady w s where
  block_eq : s .current = blockBytes (List.ofFn block)
  row_eq : s .row = List.replicate i.val true
  partner_eq : s .partner = List.replicate j.val true
  orientation : s .orientation = [keepMin]
  localFlag : s .localFlag = [localStride]
  left : s .left = []
  right : s .right = []
  savedLeft : s .savedLeft = []
  savedRight : s .savedRight = []
  selectTmp : s .selectTmp = []

/-- Terminal register values of one row. A cross-site row pushes its verify
flag first and its select flag second. -/
def result (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (sent : Option (RawSlot w)) (sendTail receiveTail : List Bool) : Stacks Port
  | .partner | .orientation | .localFlag => []
  | .next => (recordBytes (chosen keepMin a b)).reverse ++ s .next
  | .flags => selectOK a b :: (sent.elim (s .flags) (fun x => verifyOK a x :: s .flags))
  | .crossSend => sendTail
  | .crossReceive => receiveTail
  | p => s p

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortLayerRowsModel.lean
section

/-!
# Streams after a prefix of sorting rows

The local record array is immutable during one layer. The selected records
accumulate in reverse bit order and the row checks accumulate in reverse
row order. At a cross-site stride the unread messages are suffixes of the
supplied outgoing and incoming fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- Right comparator operand at a row, obtained from the partner in the local block for a local
stride and from the received row for a cross-site stride. -/
def other (s : Stage (h+d)) (current recv : Wires h (RawSlot w)) (i : Word h) : RawSlot w :=
  if s.stride < h then current (peerIndex s i) else recv i

/-- Output record at this row after comparing it with its partner and applying the stage's
minimum-or-maximum orientation. -/
def selected (s : Stage (h+d)) (v : Word d) (current recv : Wires h (RawSlot w))
    (i : Word h) : RawSlot w :=
  SortRow.chosen (keepMin s v i) (current i) (other s current recv i)

/-- Per-row validity bits checking both operands' formats and, on a cross-site stride, equality
of the sent record with the current row. -/
def checks (s : Stage (h+d)) (current send recv : Wires h (RawSlot w)) (i : Word h) : List Bool :=
  SortRow.selectOK (current i) (other s current recv i) ::
    (if s.stride < h then [] else [SortRow.verifyOK (current i) (send i)])

/-- The pending suffix for a given direction. On a local stride the following
fields have not been consumed. -/
def pending (s : Stage (h+d)) (field : Wires h (RawSlot w)) (tail : List Bool) (k : ℕ) : List Bool :=
  if s.stride < h then tail else blockBytes ((List.ofFn field).drop k) ++ tail

/-- Bits of the first k chosen records in reverse order prepended to the existing next-block
stack. -/
def pushed (f : Wires h (RawSlot w)) (next : List Bool) (k : ℕ) : List Bool :=
  (blockBytes ((List.ofFn f).take k)).reverse ++ next

/-- Flags for the first k completed rows, stacked in reverse row order ahead of earlier flags. -/
def latched (f : Word h → List Bool) (flags : List Bool) (k : ℕ) : List Bool :=
  ((List.ofFn f).take k).reverse.flatten ++ flags

theorem pending_cross {s : Stage (h+d)} (hj : ¬s.stride < h) (field : Wires h (RawSlot w))
    (tail : List Bool) (i : Word h) :
    pending s field tail i.val = recordBytes (field i) ++ pending s field tail (i.val+1) := by
  have hi : i.val < (List.ofFn field).length := by simp
  simp [pending, hj, List.drop_eq_getElem_cons hi, blockBytes, List.append_assoc]

theorem pushed_succ (f : Wires h (RawSlot w)) (next : List Bool) (i : Word h) :
    pushed f next (i.val+1) = (recordBytes (f i)).reverse ++ pushed f next i.val := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp [pushed, List.take_succ_eq_append_getElem hi, blockBytes, List.append_assoc]

theorem latched_succ (f : Word h → List Bool) (flags : List Bool) (i : Word h) :
    latched f flags (i.val+1) = f i ++ latched f flags i.val := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp [latched, List.take_succ_eq_append_getElem hi, List.append_assoc]

/-- Ambient state between callbacks, with all address and record scratch free. -/
def prefixBank (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) (k : ℕ) : Stacks Data :=
  bank v s.phase s.stride w (blockBytes (List.ofFn current)) (pushed (selected s v current recv) next k)
    (pending s send sendTail k) (pending s recv recvTail k) (latched (checks s current send recv) flags k)

/-- The incident stream at layer entry, beginning with the stage's record block exactly when
the stride crosses sites. -/
def fieldsBefore (s : Stage (h+d)) (field : Wires h (RawSlot w)) (tail : List Bool) :=
  if s.stride < h then tail else blockBytes (List.ofFn field) ++ tail

theorem prefixBank_zero (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    prefixBank s v current send recv next sendTail recvTail flags 0 =
      bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags := by
  simp [prefixBank, pushed, pending, latched, fieldsBefore, blockBytes]

theorem prefixBank_all (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    prefixBank s v current send recv next sendTail recvTail flags (2^h) =
      bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags) := by
  have ht {α : Type} (f : Word h → α) : (List.ofFn f).take (2^h) = List.ofFn f :=
    List.take_of_length_le (by simp)
  have hd {α : Type} (f : Word h → α) : (List.ofFn f).drop (2^h) = [] :=
    List.drop_eq_nil_of_le (by simp)
  simp [prefixBank, pushed, pending, latched, ht, hd, blockBytes]

/-- The counter pass and the two physical record lookups per row have a quadratic
bound in the local row count, with linear dependence on the two widths. -/
def budget (h d w a j : ℕ) : ℕ :=
  6*h+7 + 2^h*(SortRowAddress.budget h d a j + 4096*(2^h+1)*(w+1) + 4*h+6)

theorem budget_le (s : Stage (h+d)) :
    budget h d w s.phase s.stride ≤ 8192*(2^h+1)^2*(h+d+w+1) := by
  let N := 2^h
  let m := h+d+w+1
  have ha := s.phase_le
  have hj := s.stride_lt
  have hm : 1 ≤ m := by dsimp [m]; omega
  let C := (N+1)*m
  have hn : 1 ≤ N+1 := Nat.succ_pos _
  have hnm : h+d+w+1 ≤ C := Nat.le_mul_of_pos_left m hn
  have hnn : N ≤ C := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hm)
  have hmul : (N+1)*(w+1) ≤ C := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
  have hstep : SortRowAddress.budget h d s.phase s.stride + 4096*(N+1)*(w+1) + 4*h+6 ≤
      8192*((N+1)*m) := by
    unfold SortRowAddress.budget
    rw [Nat.mul_assoc 4096]
    change 28*h+16*d+6*s.phase+12*s.stride+7*N+29 + 4096*((N+1)*(w+1)) + 4*h+6 ≤ 8192*C
    omega
  have hsmall : 6*h+7 ≤ 8192*C := by omega
  calc
    budget h d w s.phase s.stride ≤ 8192*((N+1)*m) + N*(8192*((N+1)*m)) :=
      Nat.add_le_add hsmall (Nat.mul_le_mul_left N hstep)
    _ = 8192*(N+1)^2*m := by ring

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortLayerRowsPost.lean
section

/-!
# Installing a record comparison in the row traversal

The partner offset and decision bits produced by the address routine satisfy
the record routine's input conditions. A comparison changes the pending
output, exchange streams and flags. The traversal retains its binary and
unary row indices for the subsequent increment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

/-- The address computation has prepared all record operands and scratch stacks. -/
theorem prepared_ready {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (block : Word h → RawSlot w) (next send recv flags : List Bool) :
    SortRow.Ready
      (prepared s v i (bank v s.phase s.stride w (blockBytes (List.ofFn block)) next send recv flags) ∘ rowPorts)
      block i (peerIndex s i) (decide (s.stride < h)) (keepMin s v i) := by
  constructor <;> first | rfl | constructor <;> rfl

/-- Install a record routine's execution on the layer ports. The next row
will see the selected record and flags at the heads of their reverse streams. -/
theorem row_run {h d w t : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (cur next send recv flags : List Bool) (a b : RawSlot w) (sent : Option (RawSlot w))
    (sendTail recvTail : List Bool) (prog : FiniteRoutine SortRow.Port)
    (hr : let rs := prepared s v i (bank v s.phase s.stride w cur next send recv flags) ∘ rowPorts
          prog.Runs t rs (SortRow.result rs (keepMin s v i) a b sent sendTail recvTail)) :
    (prog.onPorts rowPorts).Runs t
      (prepared s v i (bank v s.phase s.stride w cur next send recv flags))
      (SortOffsets.visit (bank v s.phase s.stride w cur
        ((recordBytes (SortRow.chosen (keepMin s v i) a b)).reverse ++ next) sendTail recvTail
        (SortRow.selectOK a b :: sent.elim flags (fun x => SortRow.verifyOK a x :: flags))) i) := by
  apply FiniteRoutine.runs_onPorts_framed _ rowPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with (r | e) | f
    · cases r <;> first | rfl | exact (hp .next rfl).elim
                            | exact (hp .crossSend rfl).elim | exact (hp .crossReceive rfl).elim
                            | exact (hp .partner rfl).elim | exact (hp .orientation rfl).elim
                            | exact (hp .localFlag rfl).elim | exact (hp .flags rfl).elim
    · cases e <;> rfl
    · rfl

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortReplayRow.lean
section

/-! # Comparison outcomes and flags on one physical sorting row -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

/-- Return the operand chosen by a minimum or maximum comparison, with the
same equality convention as the finite comparator. -/
def pick (keepMin : Bool) (a b : OrderedSlot (Word w)) : OrderedSlot (Word w) :=
  if decide (a ≤ b) == keepMin then a else b

theorem parsed_chosen (hw : 2 ≤ w) (keepMin : Bool) (a b : RawSlot w) :
    parsedSlot hw (SortRow.chosen keepMin a b) = pick keepMin (parsedSlot hw a) (parsedSlot hw b) := by
  simp only [SortRow.chosen, Sorter.leDecision_eq hw, pick]
  split <;> rfl

theorem chosen_canonical (hw : 2 ≤ w) (keepMin : Bool) {a b : RawSlot w}
    (ha : Canonical hw a) (hb : Canonical hw b) : Canonical hw (SortRow.chosen keepMin a b) := by
  unfold SortRow.chosen
  split <;> assumption

theorem selectOK_iff (hw : 2 ≤ w) (a b : RawSlot w) :
    SortRow.selectOK a b = true ↔ Canonical hw a ∧ Canonical hw b := by
  simp only [SortRow.selectOK, Bool.and_eq_true, canonical_observed hw]

theorem verifyOK_iff (hw : 2 ≤ w) (a b : RawSlot w) :
    SortRow.verifyOK a b = true ↔ (Canonical hw a ∧ Canonical hw b) ∧ a = b := by
  simp only [SortRow.verifyOK, Bool.and_eq_true, selectOK_iff hw, Sorter.equalDecision_eq, decide_eq_true_eq]

private def rowBit (s : Stage (h+d)) (v : Fin (2^d)) (i : Fin (2^h)) : Bool :=
  let g := v.val*2^h+i.val
  g.testBit s.stride == g.testBit s.phase

private theorem bit_eq (s : Stage (h+d)) (v : Fin (2^d)) (i : Fin (2^h)) :
    (decide ((wireIndex h v.val i.val).eval < (wirePartner h v.val i.val s.stride).eval) ==
      decide ((directionBit h v.val i.val s.phase).eval = 0)) = rowBit s v i := by
  rw [wireIndex_eval, wirePartner_eval, directionBit_eval, orientation]
  rfl

variable (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
  (cur : Wires h (OrderedSlot (Word w))) (i : Fin (2^h))

theorem cross_ok (hc : h ≤ s.stride) :
    (scanRow hw raw s v cur i).ok = true ↔
      Canonical hw (fieldWords w raw s 0 i) ∧ Canonical hw (fieldWords w raw s 1 i) ∧
      parsedSlot hw (fieldWords w raw s 0 i) = cur i := by
  simp only [scanRow, hc, dite_true, readSlot_eq, compareSlots_result]
  by_cases ho : Canonical hw (fieldWords w raw s 0 i) <;>
    by_cases hi : Canonical hw (fieldWords w raw s 1 i) <;>
    simp [ho, hi, Bool.and_eq_true]
  rw [ite_eq_left ho, Option.getD_some]
  exact ⟨fun h => ⟨ho,hi,le_antisymm h.1.2 h.2⟩,
    fun h => ⟨⟨⟨ho,hi⟩,h.2.2.le⟩,h.2.2.ge⟩⟩

theorem cross_value (hc : h ≤ s.stride) (hi : Canonical hw (fieldWords w raw s 1 i)) :
    (scanRow hw raw s v cur i).slot =
      pick ((v.val*2^h+i.val).testBit s.stride == (v.val*2^h+i.val).testBit s.phase)
        (cur i) (parsedSlot hw (fieldWords w raw s 1 i)) := by
  simp only [scanRow, hc, dite_true, readSlot_eq]
  change (if (compareSlots _ _).1 == _ then cur i else _) = _
  rw [compareSlots_result, bit_eq, ite_eq_left hi, Option.getD_some]
  rfl

theorem local_ok (hc : s.stride < h) : (scanRow hw raw s v cur i).ok = true := by
  simp [scanRow, Nat.not_le.mpr hc]

theorem local_value (hc : s.stride < h) :
    (scanRow hw raw s v cur i).slot =
      pick ((v.val*2^h+i.val).testBit s.stride == (v.val*2^h+i.val).testBit s.phase)
        (cur i) (cur ⟨partner s.stride i, partner_lt i.isLt hc⟩) := by
  simp only [scanRow, Nat.not_le.mpr hc, dite_false]
  change (if (compareSlots _ _).1 == _ then cur i else _) = _
  rw [compareSlots_result, bit_eq]
  rfl

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortReplayLayer.lean
section

/-! # One materialized sorting layer agrees with the checked RAM replay

The machine compares arbitrary fixed-width record fields. Its initially
canonical local block supplies the left operand at every row. If every
new row flag passes, the next block is canonical and parses to the checked
replay's next block. The acceptance test also covers malformed incident fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMBoundary SortLayerRows

variable {h d w : ℕ}

/-- The current block of raw five-word rows and the accumulated Boolean validity flags of the
physical replay. -/
abbrev State (h w : ℕ) := Wires h (RawSlot w) × List Bool

/-- Replay one bitonic stage using its incident send and receive fields, replacing the local
block by the selected rows and accumulating their checks. -/
def update (raw : ℕ → Bool) (v : Word d) (x : State h w) (s : Stage (h+d)) : State h w :=
  let send := fieldWords w raw s 0
  let recv := fieldWords w raw s 1
  (selected s v x.1 recv, (List.ofFn (SortLayerRows.checks s x.1 send recv)).reverse.flatten ++ x.2)

/-- Parse every raw five-word row in a physical block to the ordered slot used in the checked
sorting replay. -/
abbrev decoded (hw : 2 ≤ w) (x : Wires h (RawSlot w)) : Wires h (OrderedSlot (Word w)) :=
  fun i => parsedSlot hw (x i)

/-- Each raw row of this block is exactly the canonical encoding of its parsed slot. -/
abbrev CanonicalBlock (hw : 2 ≤ w) (x : Wires h (RawSlot w)) := ∀ i, Canonical hw (x i)

private theorem checks_row (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (hcur : CanonicalBlock hw cur) (i : Word h) :
    (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1) i).all id = true ↔
      (scanRow hw raw s v (decoded hw cur) i).ok = true := by
  by_cases hc : s.stride < h
  · rw [local_ok hw raw s v _ i hc]
    simp only [SortLayerRows.checks, other, hc, ite_true, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, selectOK_iff hw]
    exact ⟨fun _ => trivial, fun _ => ⟨hcur _, hcur _⟩⟩
  · rw [cross_ok hw raw s v _ i (Nat.le_of_not_gt hc)]
    simp only [SortLayerRows.checks, other, hc, ite_false, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, Bool.and_eq_true, selectOK_iff hw, verifyOK_iff hw]
    constructor
    · rintro ⟨⟨_, hi⟩, ⟨_, ho⟩, he⟩
      exact ⟨ho, hi, congrArg (parsedSlot hw) he.symm⟩
    · rintro ⟨ho, hi, he⟩
      exact ⟨⟨hcur i, hi⟩, ⟨hcur i, ho⟩, ((parsed_eq_iff hw ho (hcur i)).mp he).symm⟩

private theorem accepted_row (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (i : Word h)
    (hp : (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1) i).all id = true) :
    let result := selected s v cur (fieldWords w raw s 1) i
    Canonical hw result ∧ parsedSlot hw result = (scanRow hw raw s v (decoded hw cur) i).slot := by
  have hsel := (selectOK_iff hw ..).mp (Bool.and_eq_true_iff.mp hp).1
  refine ⟨chosen_canonical hw _ hsel.1 hsel.2, ?_⟩
  by_cases hc : s.stride < h
  · rw [local_value hw raw s v _ i hc]
    simp only [selected, parsed_chosen, other, hc, ite_true, peerIndex, dite_true, keepMin]
  · have hi : Canonical hw (fieldWords w raw s 1 i) := by simpa only [other, hc, ite_false] using hsel.2
    rw [cross_value hw raw s v _ i (Nat.le_of_not_gt hc) hi]
    simp only [selected, parsed_chosen, other, hc, ite_false, keepMin]

private theorem all_rows {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).all p = true ↔ ∀ i, p (f i) = true := by
  simp [List.all_eq_true, List.mem_ofFn]

private theorem new_flags (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (hcur : CanonicalBlock hw cur) :
    (List.ofFn (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1))).reverse.flatten.all id =
      (scanLayer hw raw s v (decoded hw cur)).ok := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_flatten, List.all_reverse, all_rows]
  simp only [scanLayer, Vector.getElem_ofFn, all_rows, id_eq]
  exact forall_congr' (checks_row hw raw s v cur hcur)

/-- Existing failure flags are retained even when this layer sees arbitrary bits. -/
theorem update_retains (raw : ℕ → Bool) (v : Word d) (x : State h w) (s : Stage (h+d))
    (hp : (update raw v x s).2.all id = true) : x.2.all id = true := by
  simp only [update, List.all_append, Bool.and_eq_true] at hp
  exact hp.2

theorem update_flags (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (x : State h w)
    (s : Stage (h+d)) (hcur : CanonicalBlock hw x.1) :
    (update raw v x s).2.all id =
      (x.2.all id && (scanLayer hw raw s v (decoded hw x.1)).ok) := by
  simp only [update, List.all_append, new_flags hw raw s v x.1 hcur]
  exact Bool.and_comm ..

theorem update_output (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (x : State h w)
    (s : Stage (h+d)) (hp : (update raw v x s).2.all id = true) :
    CanonicalBlock hw (update raw v x s).1 ∧
      decoded hw (update raw v x s).1 = (scanLayer hw raw s v (decoded hw x.1)).block := by
  simp only [update, List.all_append, Bool.and_eq_true, List.all_flatten, List.all_reverse, all_rows] at hp
  have rows := fun i => accepted_row hw raw s v x.1 i (hp.1 i)
  exact ⟨fun i => (rows i).1, funext fun i => by simp only [scanLayer, Vector.getElem_ofFn, update, decoded]; exact (rows i).2⟩

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortReplay.lean
section

/-! # Acceptance and output of the chronological physical sorting replay

A failed check is retained through every remaining stage, irrespective of
the later messages. On a successful prefix the physical block is canonical,
so the next stage starts from the exact block of the checked word-work scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

theorem fold_retains (raw : ℕ → Bool) (v : Word d) (ss : List (Stage (h+d))) (x : State h w)
    (hp : (ss.foldl (update raw v) x).2.all id = true) : x.2.all id = true := by
  induction ss generalizing x with
  | nil => exact hp
  | cons s ss ih => exact update_retains raw v x s (ih _ hp)

/-- Starting from any canonical local block and any saved check flags, both
sort scans have the same acceptance. When they pass, parsing the physical
output gives the replayed record array. -/
theorem fold_spec (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (ss : List (Stage (h+d)))
    (x : State h w) (hcur : CanonicalBlock hw x.1) :
    let final := ss.foldl (update raw v) x
    let checked := scanStages hw raw v ss (decoded hw x.1)
    (final.2.all id = (x.2.all id && checked.ok)) ∧
      (final.2.all id = true → CanonicalBlock hw final.1 ∧ decoded hw final.1 = checked.block) := by
  induction ss generalizing x with
  | nil =>
    exact ⟨(Bool.and_true _).symm, fun _ => ⟨hcur,rfl⟩⟩
  | cons s ss ih =>
    let y := update raw v x s
    let layer := scanLayer hw raw s v (decoded hw x.1)
    have hy : y.2.all id = (x.2.all id && layer.ok) := update_flags hw raw v x s hcur
    change ((ss.foldl (update raw v) y).2.all id =
        (x.2.all id && (layer.ok && (scanStages hw raw v ss layer.block).ok))) ∧
      ((ss.foldl (update raw v) y).2.all id = true →
        CanonicalBlock hw (ss.foldl (update raw v) y).1 ∧
        decoded hw (ss.foldl (update raw v) y).1 = (scanStages hw raw v ss layer.block).block)
    rw [← Bool.and_assoc, ← hy]
    by_cases hgood : y.2.all id = true
    · obtain ⟨hcanon, hblock⟩ := update_output hw raw v x s hgood
      have ht := ih y hcanon
      change decoded hw y.1 = layer.block at hblock
      rw [← hblock]
      exact ht
    · have hfinal : (ss.foldl (update raw v) y).2.all id = false := by
        cases he : (ss.foldl (update raw v) y).2.all id
        · rfl
        · exact (hgood (fold_retains raw v ss y he)).elim
      have hold : y.2.all id = false := by cases he : y.2.all id <;> simp_all
      simp only [hold, hfinal, Bool.false_and, Bool.false_eq_true, false_implies, and_self]

variable {e : ℕ}

/-- For the actual incident messages, passing the physical rows checks both
canonicality and the typed send constraints at this site. -/
theorem fold_messages (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (b : RAMLayout.SendArrays d (2^e) w)
    (v : Word d) (x : State (2+e) w) (hcur : CanonicalBlock hw x.1) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    (ss.foldl (update (sortIncident b v) v) x).2.all id = true ↔
      x.2.all id = true ∧ SortCanonical hw hc b v ∧ RAMSort.checks v ss
        (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends)
        (decoded hw x.1) := by
  dsimp only
  rw [(fold_spec hw (sortIncident b v) v _ x hcur).1, Bool.and_eq_true, sortScan_messages hw hc b v]

/-- On passing physical messages the output supplied to the predecessor
test is the sorted record block of the typed distributed validator. -/
theorem fold_messages_output (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (b : RAMLayout.SendArrays d (2^e) w)
    (v : Word d) (x : State (2+e) w) (hcur : CanonicalBlock hw x.1) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let final := ss.foldl (update (sortIncident b v) v) x
    final.2.all id = true →
      (fun i => (parsedSlot hw (final.1 i)).record) =
        outputAt (unpackMessages (parseMessages hw hc b)).memory v (decoded hw x.1) := by
  intro ss final hp
  have hblock := ((fold_spec hw (sortIncident b v) v ss x hcur).2 hp).2
  have hcan := ((fold_messages hw hc b v x hcur).mp hp).2.1
  exact (congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) => fun i => (f i).record) hblock).trans
    (sortScan_output hw hc b v (decoded hw x.1) hcan)

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortReplayInput.lean
section

/-! # Initial physical records of the sorting replay

A completed local transcript contributes its initialization and probe records
in their original order. The emitter then fills every remaining slot with
the canonical empty record. Its output bytes are exactly the input block for
the finite layer traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary Boundary

variable {w : ℕ}

/-- Initial five-word records at all row indices of a site, including empty slots. -/
def emittedBlock (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) : Wires (2+e) (RawSlot w) :=
  fun i => (recordFormat hw).words (RecordBuffer.slots (2^e) records (recordPosition e i))

theorem emittedBlock_canonical (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) :
    CanonicalBlock hw (emittedBlock hw e records) := by
  intro i
  simp [Canonical, emittedBlock, Format.parse_words]

theorem recordBytes_words (hw : 2 ≤ w) (r : Option (WordRecord w)) :
    recordBytes ((recordFormat hw).words r) = List.ofFn ((recordFormat hw).encode r) := by
  have h := (SuccessorFields.raw_eq_flatten_words ((recordFormat hw).encode r)).symm
  simpa only [recordBytes, recordWords, Format.encode, Equiv.symm_apply_apply] using h

theorem emittedBlock_bytes (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) :
    blockBytes (List.ofFn (emittedBlock hw e records)) =
      List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) records)) := by
  rw [RecordBuffer.block_serialized]
  simp only [blockBytes, RecordBuffer.serialized, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [record_width])
  intro j hj hk
  simp only [List.getElem_ofFn, Function.comp_apply, emittedBlock, recordBytes_words]
  rfl

/-- The exact physical output of the record-emission routine supplies the
initial block of the finite sort without any data conversion. -/
theorem close_emittedBlock {hw : 2 ≤ w} {e : ℕ} {records : List (WordRecord w)}
    {s : Stacks RecordBuffer.Port} (h : RecordBuffer.Holds hw (2^e) records s) :
    RecordBuffer.close.Runs ((4*2^e-records.length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (blockBytes (List.ofFn (emittedBlock hw e records)))) := by
  rw [emittedBlock_bytes]
  exact h.close

/-- When the records came from this site's report stream, their checked
parse is the typed validator's local input array. -/
theorem decoded_emittedBlock (hw : 2 ≤ w) {e v start : ℕ} (header : ℕ → Word w)
    (rs : List (Report w)) (records : List (WordRecord w))
    (he : records.map WordRecord.record = initRecord header v :: probeRecords start rs) :
    decoded hw (emittedBlock hw e records) = localRecords header e v start rs := by
  funext i
  have hh := RecordBuffer.slots_eq_localRecords header rs records he i
  cases eqn : localRecords header e v start rs i with
  | mk r =>
    rw [eqn] at hh
    simp only [decoded, emittedBlock, parsedSlot, Format.parse_words]
    exact congrArg OrderedSlot.mk hh

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortOneStageModel.lean
section

/-! # The incident stream and cost of one physical sorting layer -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- The next two physical blocks precede the remaining stream at a cross-site layer. -/
def stream (s : Stage (h+d)) (send recv : Wires h (RawSlot w)) (tail : List Bool) : List Bool :=
  if s.stride < h then tail else blockBytes (List.ofFn send) ++ (blockBytes (List.ofFn recv) ++ tail)

theorem prepare_runs (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (tail flags : List Bool) :
    ∃ t ≤ 6*h+8+SortBoundary.splitCost (2^h) w,
      prepare.Runs t (bank v s.phase s.stride w h (blockBytes (List.ofFn current)) [] []
        (stream s send recv tail) flags)
        (bank v s.phase s.stride w h (blockBytes (List.ofFn current)) []
          (SortLayerRows.fieldsBefore s send []) (SortLayerRows.fieldsBefore s recv tail) flags) := by
  by_cases hl : s.stride < h
  · simp only [stream, SortLayerRows.fieldsBefore, hl, ↓reduceIte]
    exact ⟨_, by omega, prepare_local v s.phase s.stride w h _ _ _ hl⟩
  · simp only [stream, SortLayerRows.fieldsBefore, hl, ↓reduceIte, List.append_nil]
    exact ⟨_, by omega, prepare_cross v s.phase s.stride w h _ _ _ _ (by omega) (by simp)⟩

/-- A common bound for all stages, covering split, row visits, and block reversal. -/
def budget (h d w : ℕ) :=
  6*h+8 + SortBoundary.splitCost (2^h) w + 8192*(2^h+1)^2*(h+d+w+1) + 3*(2^h*(5*w)) + 2

theorem budget_le (h d w : ℕ) : budget h d w ≤ 16384*(2^h+1)^2*(h+d+w+1) := by
  let n := 2^h
  let m := h+d+w+1
  have hnm : n*(w+1) ≤ (n+1)^2*m := by
    gcongr
    · calc
        n ≤ (n+1)*1 := by simp
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
        _ = _ := (pow_two _).symm
    · dsimp [m]; omega
  have hbase : m ≤ (n+1)^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have hn : n ≤ n*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hw : n*w ≤ n*(w+1) := Nat.mul_le_mul_left _ (by omega)
  change 6*h+8 + (n*(40*w+17)+4) + 8192*(n+1)^2*m + 3*(n*(5*w)) + 2 ≤ 16384*(n+1)^2*m
  rw [Nat.mul_add, show n*(40*w) = 40*(n*w) by ring, show n*(5*w) = 5*(n*w) by ring,
    Nat.mul_assoc 8192, Nat.mul_assoc 16384, Nat.mul_comm n 17]
  dsimp only [m] at hbase ⊢
  dsimp only [m] at hnm
  omega

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortClock.lean
section

/-! # Pathwise clock for the physical sorting passes -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM Filter

/-- Includes every phase update, row scan, split and array reversal. -/
def ticks (h d w : ℕ) :=
  (h+d)*((SortOneStage.budget h d w+6)*(h+d)+5)+1

/-- The sorting part of the physical stack computation fits a fixed power
when the address and word lengths fit in `n` and the block has at most
eight records per input bit. -/
theorem ticks_le {n h d w : ℕ} (hn : 4000010 ≤ n) (hb : 2^h ≤ 8*n)
    (ha : h+d ≤ n) (hw : w ≤ n) : ticks h d w ≤ n^6 := by
  have h₁ : (2^h+1)^2 ≤ (9*n)^2 := Nat.pow_le_pow_left (by omega) _
  have h₂ : h+d+w+1 ≤ 3*n := by omega
  have hl := (SortOneStage.budget_le h d w).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 16384 h₁) h₂)
  have hp : SortOneStage.budget h d w + 6 ≤ 4000000*n^3 := by
    rw [show 16384*(9*n)^2*(3*n)=3981312*n^3 by ring] at hl
    have hpos : 0 < n^3 := pow_pos (by omega) _
    omega
  calc
    ticks h d w ≤ n*((4000000*n^3)*n+5)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.mul_le_mul hp ha) _)) _
    _ = 4000000*n^5 + 5*n + 1 := by ring
    _ ≤ 4000010*n^5 := by
      have hsmall : n ≤ n^5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1 ≤ 5)
      omega
    _ ≤ n^6 := by rw [show n^6=n*n^5 by ring]; exact Nat.mul_le_mul_right _ hn

/-- In the paper's live construction the constant `B` only affects the
length threshold. The bound applies to every raw incident assignment. -/
theorem eventually_ticks_le (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e, 2^e ≤ 2*n →
      ticks (2+e) (addressWidth B n) ((addressWidth B n + 10)^4) ≤ n^6 := by
  filter_upwards [eventually_word_stage_le B (B+4), eventually_ge_atTop 4000010] with n hstage hn e he
  have hd : addressWidth B n ≤ B*(n.log2+1) := Nat.mul_le_mul_left _ (clog_le_log2_succ n)
  have hpower : 2^e ≤ 2^(Nat.clog 2 n + 1) :=
    he.trans (by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1 < 2) n))
  have hbits := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpower
  have hst : 2+e+addressWidth B n ≤ (B+4)*(n.log2+1) := by
    rw [Nat.add_mul]
    have := clog_le_log2_succ n
    omega
  obtain ⟨hw, ha⟩ := hstage _ _ hd hst
  exact ticks_le hn (by rw [pow_add]; omega) ha hw

end RAMTape.SortStages

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortRecordCode.lean
section

/-! # Returning stack routines for sorting, selecting and validating two complete records -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary

/-- Select either a record-equality check or a sorting comparison that retains the designated
minimum or maximum. -/
inductive Mode where
  | verify | select (keepMin : Bool)
  deriving DecidableEq, Fintype

/-- Post-comparison transfer through the saved operands, temporary staging and next-block
output, including the discard and verification cases. -/
inductive Route where
  | verifyLeft | verifyRight | discardOther (takeLeft : Bool) | saved (takeLeft : Bool) | staged
  deriving DecidableEq, Fintype

/-- The stack to drain at this cleanup or transfer step. -/
def Route.src : Route → Port
  | .verifyLeft => .savedLeft
  | .verifyRight => .savedRight
  | .discardOther left => if left then .savedRight else .savedLeft
  | .saved left => if left then .savedLeft else .savedRight
  | .staged => .tmp

/-- Destination for a moved bit, using staging and then the next block for the selected
operand. Verification and discard routes drop the bit. -/
def Route.dst : Route → Option Port
  | .saved _ => some .tmp
  | .staged => some .next
  | _ => none

/-- Control of a five-field comparator, retaining the observed fields, cleanup route and
Boolean verdict through the final return. -/
inductive State where
  | field (i : Fin 5) (info : RecordInfo) (s : FieldState)
  | clean (route : Route) (ok : Bool)
  | put (route : Route) (ok bit : Bool)
  | emit (ok : Bool)
  | done
  deriving DecidableEq, Fintype

/-- Choose the next cleanup, staging or verdict state after exhausting the current route's
source stack. -/
def Route.after (ok : Bool) : Route → State
  | .verifyLeft => .clean .verifyRight ok
  | .verifyRight | .staged => .emit ok
  | .discardOther left => .clean (.saved left) ok
  | .saved _ => .clean .staged ok

/-- Check that each scanned five-word operand is a canonical encoded record. -/
def bothCanonical (info : RecordInfo) : Bool :=
  canonical (fun i ↦ (info i).left) && canonical (fun i ↦ (info i).right)

/-- After all fields are scanned, choose the operand-transfer route and verdict for equality
checking or minimum/maximum selection. -/
def cleanup (mode : Mode) (info : RecordInfo) : State :=
  match mode with
  | .verify => .clean .verifyLeft (bothCanonical info && equalDecision info)
  | .select keepMin => .clean (.discardOther (leDecision info == keepMin)) (bothCanonical info)

private def emptyInfo : RecordInfo := fun _ ↦ ⟨.zero,.zero,.eq⟩

/-- Save the observation for the completed field, then start the next field or proceed to
cleanup after field five. -/
def fieldExit (mode : Mode) (j : Fin 5) (f : RecordInfo) (s : WordState) : State :=
  let newInfo := Function.update f j (observe s)
  if h : j.val + 1 < 5 then .field ⟨j.val+1,h⟩ newInfo (.tick WordState.start)
  else cleanup mode newInfo

/-- Execute the field comparisons, drain or transfer the saved records, and emit the validity
bit for the selected mode. -/
def recordCode (mode : Mode) : StackCode Port State
  | .field j info (.done s) => .goto (fieldExit mode j info s)
  | .field j info s => (fieldCode s).rename id (.field j info)
  | .clean route ok => .pop route.src fun x ↦ x.elim (route.after ok) fun bit ↦
      if route.dst.isSome then .put route ok bit else .clean route ok
  | .put route ok bit => .push (route.dst.getD .tmp) bit (.clean route ok)
  | .emit ok => .push .valid ok .done
  | .done => .halt true

/-- Start at field zero with empty field observations and an initial word comparison state. -/
def entry : State := .field 0 emptyInfo (.tick WordState.start)

/-- Package the five-field record comparator as a returning finite routine for the chosen mode. -/
def routine (mode : Mode) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (recordCode mode) id entry (fun s ↦ decide (s = .done))

/-- Sort two raw records and stage the requested minimum or maximum with a canonical-format
verdict. -/
def select (keepMin : Bool) : FiniteRoutine Port := routine (.select keepMin)
/-- Consume both records and emit the verdict that they are canonical and equal in all fields. -/
def verify : FiniteRoutine Port := routine .verify

/-- Validity flag for a sorting selection, requiring both operands to be canonically encoded. -/
def selectOK {w : ℕ} (a b : RawSlot w) : Bool := bothCanonical (expected a b)
/-- Validity flag for checking a transmitted copy, requiring canonical encodings and equal
words in all five fields. -/
def verifyOK {w : ℕ} (a b : RawSlot w) : Bool := selectOK a b && equalDecision (expected a b)

/-- The raw operand selected by the record order and the wire's minimum-or-maximum direction. -/
def chosen {w : ℕ} (keepMin : Bool) (a b : RawSlot w) : RawSlot w :=
  if leDecision (expected a b) == keepMin then a else b

/-- The returned validity bit for a comparison checks both five-word encodings. -/
theorem selectOK_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    selectOK a b = true ↔ (∃ r, (RAMSerialization.recordFormat hw).words r = a) ∧
      ∃ r, (RAMSerialization.recordFormat hw).words r = b := by
  simp only [selectOK, bothCanonical, expected, Bool.and_eq_true, canonical_iff hw]

/-- The outgoing field must be exactly the same canonical five words as
the staged local record. -/
theorem verifyOK_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    verifyOK a b = true ↔ (∃ r, (RAMSerialization.recordFormat hw).words r = a) ∧ a = b := by
  rw [verifyOK, Bool.and_eq_true, selectOK_iff hw, equalDecision_eq, decide_eq_true_iff]
  constructor
  · exact fun h ↦ ⟨h.1.1, h.2⟩
  · rintro ⟨h,rfl⟩; exact ⟨⟨h,h⟩,rfl⟩

/-- The selected bit string represents the requested comparator output
even when a malformed slot was presented and its validity bit is false. -/
theorem chosen_parsed {w : ℕ} (hw : 2 ≤ w) (keepMin : Bool) (a b : RawSlot w) :
    RAMSort.parsedSlot hw (chosen keepMin a b) =
      if keepMin then min (RAMSort.parsedSlot hw a) (RAMSort.parsedSlot hw b)
      else max (RAMSort.parsedSlot hw a) (RAMSort.parsedSlot hw b) := by
  unfold chosen
  rw [leDecision_eq hw]
  by_cases he : RAMSort.parsedSlot hw a ≤ RAMSort.parsedSlot hw b
  · cases keepMin <;> simp [he]
  · have hr := le_of_not_ge he
    cases keepMin <;> simp [he,min_eq_right hr,max_eq_left hr]

private theorem install_id (base small : Stacks Port) : installStacks id base small = small := by
  funext p
  exact installStacks_at Function.injective_id base small p

private def prefixInfo (n : ℕ) (f : RecordInfo) : RecordInfo :=
  fun i ↦ if i.val < n then f i else emptyInfo i

private def position (mode : Mode) (f : RecordInfo) (n : ℕ) : State :=
  if h : n < 5 then .field ⟨n,h⟩ (prefixInfo n f) (.tick WordState.start) else cleanup mode f

private theorem fieldExit_eq {w : ℕ} (mode : Mode) (j : Fin 5) (a b : RawSlot w) (s : WordState)
    (hobs : observe s = expected a b j) :
    fieldExit mode j (prefixInfo j.val (expected a b)) s = position mode (expected a b) (j.val+1) := by
  let f := expected a b
  have hf : Function.update (prefixInfo j.val f) j (observe s) = prefixInfo (j.val+1) f := by
    funext k
    by_cases he : k = j
    · subst k; simp [prefixInfo, hobs, f]
    · have hn : k.val ≠ j.val := fun hv ↦ he (Fin.ext hv)
      have hlt : k.val < j.val + 1 ↔ k.val < j.val := by omega
      simp [Function.update_of_ne he, prefixInfo, hlt]
  change fieldExit mode j (prefixInfo j.val f) s = position mode f (j.val+1)
  unfold fieldExit
  rw [hf]
  unfold position
  split
  · rfl
  · have hall : prefixInfo (j.val+1) f = f := by
      funext k
      have hk := k.isLt
      simp [prefixInfo, show k.val < j.val+1 by omega]
    simp [hall]

private theorem field_run (mode : Mode) {w : ℕ} (a b : RawSlot w) (j : Fin 5) (base : Bank) :
    StackRuns (recordCode mode) (8*w+3) (position mode (expected a b) j.val)
      {base with left := wordBits (a j) ++ base.left, right := wordBits (b j) ++ base.right, width := List.replicate w true, widthBack := []}.stacks
      (position mode (expected a b) (j.val+1))
      {base with width := List.replicate w true, widthBack := [], savedLeft := (wordBits (a j)).reverse ++ base.savedLeft, savedRight := (wordBits (b j)).reverse ++ base.savedRight}.stacks := by
  let f := expected a b
  have hr := field_runs WordState.start base (wordBits (a j)) (wordBits (b j)) (by simp)
  have hl := hr.lift (target := recordCode mode) id Function.injective_id (.field j (prefixInfo j.val f))
    (fun _ ↦ []) (fun q hq ↦ by cases q <;> first | rfl | contradiction)
  simp only [install_id, length_wordBits] at hl
  rw [position, dite_eq_left j.isLt]
  have hx := fieldExit_eq mode j a b _ (observe_fold a b j)
  exact hl.trans (.cons (.goto (show recordCode mode _ = .goto _ from congrArg StackOp.goto hx)) (.nil ..))

private theorem bytes_fields {w : ℕ} (a : RawSlot w) :
    Boundary.recordBytes a = wordBits (a 0) ++ (wordBits (a 1) ++ (wordBits (a 2) ++
      (wordBits (a 3) ++ wordBits (a 4)))) := by
  rw [Boundary.recordBytes, Boundary.recordWords, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- The five-word pass consumes exactly two records and preserves their
complete bit strings on the two save stacks. -/
theorem record_run (mode : Mode) {w : ℕ} (a b : RawSlot w) (base : Bank) :
    StackRuns (recordCode mode) (5*(8*w+3)) entry
      {base with left := Boundary.recordBytes a ++ base.left, right := Boundary.recordBytes b ++ base.right, width := List.replicate w true, widthBack := []}.stacks
      (cleanup mode (expected a b))
      {base with width := List.replicate w true, widthBack := [], savedLeft := (Boundary.recordBytes a).reverse ++ base.savedLeft, savedRight := (Boundary.recordBytes b).reverse ++ base.savedRight}.stacks := by
  let go (j : Fin 5) (lt rt ls rs : List Bool) :=
    field_run mode a b j {base with left := lt, right := rt, savedLeft := ls, savedRight := rs}
  let n := 8*w+3
  rw [show 5*(8*w+3) = n+(n+(n+(n+n))) by omega]
  simp only [bytes_fields, List.append_assoc, List.reverse_append]
  refine (go 0 _ _ base.savedLeft base.savedRight).trans ?_
  refine (go 1 _ _ _ _).trans ?_
  refine (go 2 _ _ _ _).trans ?_
  refine (go 3 _ _ _ _).trans ?_
  let saved (z : RawSlot w) (s : List Bool) := (wordBits (z 3)).reverse ++
    ((wordBits (z 2)).reverse ++ ((wordBits (z 1)).reverse ++ ((wordBits (z 0)).reverse ++ s)))
  exact go 4 base.left base.right (saved a base.savedLeft) (saved b base.savedRight)

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortRowProgram.lean
section

/-!
# The fixed finite stack control for one sorting row

The public address routine delivers the local-stride and orientation bits.
A local row fetches both operands from the current array. A cross-site row
verifies the sent copy and then combines a freshly fetched local record
with the receive. The two physical incident streams are consumed only by
the corresponding cross-site operations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

/-- Run the row comparator on the chosen right operand and retain the minimum or maximum as
directed. -/
def select (src : RightSource) (keepMin : Bool) : FiniteRoutine Port :=
  (Sorter.select keepMin).onPorts (comparePorts src)

/-- Compare the staged local record with the outgoing record and emit the verification flag. -/
def verify : FiniteRoutine Port := Sorter.verify.onPorts (comparePorts .outgoing)

/-- Pop the public comparator orientation and consume the two staged
records. A missing address decision rejects. -/
def oriented (src : RightSource) : FiniteRoutine Port :=
  .ofRoutine (Routine.popCase Port.orientation (Routine.halt false) (select src false).body
    (select src true).body)

/-- Fetch the current row and its local partner, then apply the comparison in the requested
orientation. -/
def localPass : FiniteRoutine Port :=
  (fetch .first).followedBy ((fetch .other).followedBy (oriented .localRegister))

/-- Verify the outgoing copy against the current row, fetch that row again, and compare it with
the incoming partner. -/
def crossPass : FiniteRoutine Port :=
  (fetch .first).followedBy (verify.followedBy ((fetch .first).followedBy (oriented .incoming)))

private def branch : FiniteRoutine Port :=
  .ofRoutine (Routine.popCase Port.localFlag (Routine.halt false) crossPass.body localPass.body)

/-- Dispatch on the local-stride flag, execute the corresponding row pass, and clear the
partner offset. -/
def program : FiniteRoutine Port := branch.followedBy clearPartner

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortLayerRowsProgram.lean
section

/-!
# Composing the address, record and counter controls for one sorting layer
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

/-- Compute the partner and comparison direction from the row address, then execute the record
routine on that row. -/
def row : FiniteRoutine Port :=
  (SortRowAddress.routine.onPorts addressPorts).followedBy (SortRow.program.onPorts rowPorts)

/-- Use the finite row iterator to execute the address and record routines at every row in the
layer. -/
def program : FiniteRoutine Port := SortOffsets.routine row

variable {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
  (next sendTail recvTail flags : List Bool)

/-- The physical record subroutine consumes the two field heads precisely on
a nonlocal stride. The next unread message offsets are the suffixes at `i+1`. -/
def recordVisit (i : Word h) : Prop :=
  let data := prefixBank s v current send recv next sendTail recvTail flags i.val
  let rs := prepared s v i data ∘ rowPorts
  ∃ t ≤ 4096*(2^h+1)*(w+1), SortRow.program.Runs t rs
    (SortRow.result rs (keepMin s v i) (current i) (other s current recv i)
      (if s.stride < h then none else some (send i))
      (pending s send sendTail (i.val+1)) (pending s recv recvTail (i.val+1)))

/-- Each address preparation reaches the exact inputs of the record routine.
The outputs update all four streams for the subsequent row. -/
theorem visit_run (i : Word h) (hr : recordVisit s v current send recv next sendTail recvTail flags i) :
    let data := prefixBank s v current send recv next sendTail recvTail flags
    ∃ t ≤ SortRowAddress.budget h d s.phase s.stride + 4096*(2^h+1)*(w+1),
      row.Runs t (SortOffsets.visit (data i.val) i) (SortOffsets.visit (data (i.val+1)) i) := by
  let cur := blockBytes (List.ofFn current)
  let output := pushed (selected s v current recv) next i.val
  let ss := pending s send sendTail i.val
  let rr := pending s recv recvTail i.val
  let fs := latched (checks s current send recv) flags i.val
  obtain ⟨t,ht,ha⟩ := address_run s v i cur output ss rr fs
  obtain ⟨u,hu,hrec⟩ := hr
  have hrun := row_run s v i cur output ss rr fs (current i) (other s current recv i)
    (if s.stride < h then none else some (send i)) (pending s send sendTail (i.val+1))
    (pending s recv recvTail (i.val+1)) SortRow.program hrec
  have he :
      SortRow.selectOK (current i) (other s current recv i) ::
        (if s.stride < h then none else some (send i)).elim fs (fun x => SortRow.verifyOK (current i) x :: fs) =
      checks s current send recv i ++ fs := by
    by_cases hj : s.stride < h <;> simp [checks,hj]
  rw [he] at hrun
  refine ⟨_, Nat.add_le_add ht hu, ?_⟩
  simpa only [row, cur, output, ss, rr, fs, prefixBank, pushed_succ, latched_succ, selected] using
    (FiniteRoutine.Runs.followedBy ha hrun)

/-- The concrete counter traversal consumes the message blocks and accumulates
the selected rows and their flags. -/
theorem runs_of_visits
    (hr : ∀ i, recordVisit s v current send recv next sendTail recvTail flags i) :
    ∃ t ≤ budget h d w s.phase s.stride, program.Runs t
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags) h)
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags)) h) := by
  have hrun := SortOffsets.runs row (prefixBank s v current send recv next sendTail recvTail flags) h
    (SortRowAddress.budget h d s.phase s.stride + 4096*(2^h+1)*(w+1))
    (fun i => visit_run s v current send recv next sendTail recvTail flags i (hr i))
  simpa only [budget, program, prefixBank_zero, prefixBank_all] using hrun

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortCompare.lean
section

/-! # Return values and exact costs of the physical sorting comparator -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open RAMBoundary

private theorem discard_run (mode : Mode) (r : Route) (ok : Bool) (hd : r.dst = none)
    (s : Stacks Port) (xs : List Bool) :
    StackRuns (recordCode mode) (xs.length + 1) (.clean r ok) (Function.update s r.src xs)
      (r.after ok) (Function.update s r.src []) := by
  induction xs with
  | nil =>
    refine StackRuns.cons (.pop rfl) ?_
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none, Function.update_idem]
    exact .nil ..
  | cons x xs ih =>
    refine StackRuns.cons (.pop rfl) ?_
    simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem, hd, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ih

private def pair (s : Stacks Port) (src dst : Port) (x y : List Bool) : Stacks Port :=
  Function.update (Function.update s src x) dst y

private theorem move_run (mode : Mode) (r : Route) (ok : Bool) (dst : Port)
    (hd : r.dst = some dst) (hne : r.src ≠ dst) (s : Stacks Port) (xs ys : List Bool) :
    StackRuns (recordCode mode) (2*xs.length+1) (.clean r ok) (pair s r.src dst xs ys)
      (r.after ok) (pair s r.src dst [] (xs.reverse ++ ys)) := by
  have getSrc (a b : List Bool) : pair s r.src dst a b r.src = a := by simp [pair, hne]
  have getDst (a b : List Bool) : pair s r.src dst a b dst = b := by simp [pair]
  have setSrc (a b c : List Bool) : Function.update (pair s r.src dst a b) r.src c =
      pair s r.src dst c b := by simp only [pair]; rw [Function.update_comm hne.symm, Function.update_idem]
  have setDst (a b c : List Bool) : Function.update (pair s r.src dst a b) dst c =
      pair s r.src dst a c := by simp [pair]
  induction xs generalizing ys with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, List.reverse_nil, List.nil_append]
    refine StackRuns.cons (.pop rfl) ?_
    simp only [getSrc, List.head?_nil, List.tail_nil, Option.elim_none, setSrc]
    exact .nil ..
  | cons x xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine StackRuns.cons (.pop rfl) ?_
    simp only [getSrc, List.head?_cons, List.tail_cons, Option.elim_some, setSrc,
      hd, Option.isSome_some, ite_true]
    refine StackRuns.cons (.push rfl) ?_
    simp only [hd, Option.getD_some, getDst, setDst]
    exact ih (x :: ys)

private theorem discard_bank (mode : Mode) (r : Route) (ok : Bool) (hd : r.dst = none) (s : Bank) :
    StackRuns (recordCode mode) ((s.stacks r.src).length+1) (.clean r ok) s.stacks
      (r.after ok) (s.update r.src []).stacks := by
  simpa only [Function.update_eq_self, Bank.update_stacks] using discard_run mode r ok hd s.stacks (s.stacks r.src)

private theorem move_bank (mode : Mode) (r : Route) (ok : Bool) (dst : Port)
    (hd : r.dst = some dst) (hne : r.src ≠ dst) (s : Bank) :
    StackRuns (recordCode mode) (2*(s.stacks r.src).length+1) (.clean r ok) s.stacks
      (r.after ok) ((s.update r.src []).update dst ((s.stacks r.src).reverse ++ s.stacks dst)).stacks := by
  simpa only [pair, Function.update_eq_self, Bank.update_stacks] using
    move_run mode r ok dst hd hne s.stacks (s.stacks r.src) (s.stacks dst)

private theorem emit_run (mode : Mode) (ok : Bool) (b : Bank) :
    StackRuns (recordCode mode) 1 (.emit ok) b.stacks .done {b with valid := ok :: b.valid}.stacks := by
  refine StackRuns.cons (.push rfl) ?_
  rw [Bank.update_stacks]; exact .nil ..

/-- Isolate two records, leaving the supplied tails and destination history
untouched until they are needed. -/
def ready {w : ℕ} (a b : RawSlot w) (s : Bank) : Bank :=
  {s with left := Boundary.recordBytes a ++ s.left, right := Boundary.recordBytes b ++ s.right,
          width := List.replicate w true, widthBack := [], savedLeft := [], savedRight := [], tmp := []}

/-- A clean return bank with the new validity bit. The caller may latch
this bit or reject as soon as it is false. -/
def returned (w : ℕ) (s : Bank) (ok : Bool) (bytes : List Bool) : Bank :=
  {s with width := List.replicate w true, widthBack := [], savedLeft := [], savedRight := [], tmp := [],
          next := bytes ++ s.next, valid := ok :: s.valid}

private def saved {w : ℕ} (a b : RawSlot w) (s : Bank) : Bank :=
  {s with width := List.replicate w true, widthBack := [], savedLeft := (Boundary.recordBytes a).reverse,
          savedRight := (Boundary.recordBytes b).reverse, tmp := []}

private theorem scan_saved (mode : Mode) {w : ℕ} (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode mode) (5*(8*w+3)) entry (ready a b s).stacks
      (cleanup mode (expected a b)) (saved a b s).stacks := by
  simpa only [ready,saved,List.append_nil] using
    record_run mode a b {s with savedLeft := [], savedRight := [], tmp := []}

private theorem returning (mode : Mode) (k : ℕ) (s t : Bank)
    (h : StackRuns (recordCode mode) k entry s.stacks .done t.stacks) :
    (routine mode).Runs k s.stacks t.stacks := by
  apply FiniteRoutine.runs_ofStackCode_framed (ports := id) Function.injective_id
    (normal := fun q ↦ decide (q = State.done)) (entry := entry) (exit := .done)
    (by rfl) (by rfl) (fun q hq ↦ by obtain rfl := of_decide_eq_true hq; rfl) h
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact fun j hj ↦ (hj j rfl).elim

/-- Verifying an outgoing slot compares all five raw words and rejects
noncanonical records through the returned bit. No input values affect its clock. -/
theorem verify_runs {w : ℕ} (a b : RawSlot w) (s : Bank) :
    verify.Runs (50*w+18) (ready a b s).stacks (returned w s (verifyOK a b) []).stacks := by
  let ok := verifyOK a b
  let start := saved a b s
  let x := start.update .savedLeft []
  let y := x.update .savedRight []
  have h₀ := scan_saved .verify a b s
  have h₁ := discard_bank .verify .verifyLeft ok rfl start
  have h₂ := discard_bank .verify .verifyRight ok rfl x
  have h₃ := emit_run .verify ok y
  have hh := h₀.trans (h₁.trans (h₂.trans h₃))
  simp only [Route.src, start, x, saved, Bank.update, Bank.stacks, List.length_reverse,
    Boundary.length_recordBytes] at hh
  apply returning
  convert hh using 1 <;> first | rfl | omega

private theorem select_left {w : ℕ} (keepMin ok : Bool) (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode (.select keepMin)) (25*w+4) (.clean (.discardOther true) ok) (saved a b s).stacks
      .done (returned w s ok (Boundary.recordBytes a).reverse).stacks := by
  let mode := Mode.select keepMin
  let start := saved a b s
  let x := start.update .savedRight []
  let y := (x.update .savedLeft []).update .tmp ((x.stacks .savedLeft).reverse ++ x.stacks .tmp)
  let z := (y.update .tmp []).update .next ((y.stacks .tmp).reverse ++ y.stacks .next)
  have hd := discard_bank mode (.discardOther true) ok rfl start
  have hm := move_bank mode (.saved true) ok .tmp rfl (by decide) x
  have hn := move_bank mode .staged ok .next rfl (by decide) y
  have he := emit_run mode ok z
  have hh := hd.trans (hm.trans (hn.trans he))
  simp only [start,x,y,z,saved,Bank.update,Bank.stacks,Route.src,ite_true,List.length_reverse,
    List.reverse_reverse,List.append_nil,Boundary.length_recordBytes] at hh
  convert hh using 1 <;> first | rfl | omega

private theorem select_right {w : ℕ} (keepMin ok : Bool) (a b : RawSlot w) (s : Bank) :
    StackRuns (recordCode (.select keepMin)) (25*w+4) (.clean (.discardOther false) ok) (saved a b s).stacks
      .done (returned w s ok (Boundary.recordBytes b).reverse).stacks := by
  let mode := Mode.select keepMin
  let start := saved a b s
  let x := start.update .savedLeft []
  let y := (x.update .savedRight []).update .tmp ((x.stacks .savedRight).reverse ++ x.stacks .tmp)
  let z := (y.update .tmp []).update .next ((y.stacks .tmp).reverse ++ y.stacks .next)
  have hd := discard_bank mode (.discardOther false) ok rfl start
  have hm := move_bank mode (.saved false) ok .tmp rfl (by decide) x
  have hn := move_bank mode .staged ok .next rfl (by decide) y
  have he := emit_run mode ok z
  have hh := hd.trans (hm.trans (hn.trans he))
  simp only [start,x,y,z,saved,Bank.update,Bank.stacks,Route.src,Bool.false_eq_true,ite_false,
    List.length_reverse,List.reverse_reverse,List.append_nil,Boundary.length_recordBytes] at hh
  convert hh using 1 <;> first | rfl | omega

/-- Select the comparator output and append its reversed five-word encoding
to the backward destination block. All scratch stacks are empty on return. -/
theorem select_runs {w : ℕ} (keepMin : Bool) (a b : RawSlot w) (s : Bank) :
    (select keepMin).Runs (65*w+19) (ready a b s).stacks
      (returned w s (selectOK a b) (Boundary.recordBytes (chosen keepMin a b)).reverse).stacks := by
  apply returning
  rw [show 65*w+19 = 5*(8*w+3)+(25*w+4) by omega]
  apply (scan_saved (.select keepMin) a b s).trans
  by_cases h : (leDecision (expected a b) == keepMin) = true
  · simpa [cleanup,h,chosen,selectOK] using select_left keepMin (selectOK a b) a b s
  · have hf := Bool.eq_false_iff.mpr h
    simpa [cleanup,hf,chosen,selectOK] using select_right keepMin (selectOK a b) a b s

end RAMTape.Sorter

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortRowCompare.lean
section

/-!
# Executing a comparator at a local or cross-site sorting row

The selected source determines which physical stream supplies the right
record. Verification consumes the outgoing copy. Selection prepends the
chosen record in reverse bit order to the next block, and both operations
push their validity bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

/-- The comparator starts with w unary width markers and empty width scratch, saved operand
buffers and selection staging. -/
structure CompareReady (w : ℕ) (s : Stacks Port) : Prop where
  width : s .width = List.replicate w true
  widthBack : s .widthBack = []
  savedLeft : s .savedLeft = []
  savedRight : s .savedRight = []
  selectTmp : s .selectTmp = []

/-- The caller retains the unread part of both operands. -/
def compareResult (s : Stacks Port) (src : RightSource) (lt rt chunk : List Bool) (flag : Bool) :
    Stacks Port := fun p =>
  if p = .left then lt else if p = src.port then rt else if p = .next then chunk ++ s .next else
    if p = .flags then flag :: s .flags else s p

private def bank (s : Stacks Port) (lt rt : List Bool) : Sorter.Bank :=
  ⟨lt, rt, [], [], [], [], [], s .next, s .flags⟩

private theorem lift_compare {w n : ℕ} (r : FiniteRoutine Sorter.Port) (src : RightSource)
    (s : Stacks Port) (a b : RawSlot w) (lt rt chunk : List Bool) (flag : Bool) (ready : CompareReady w s)
    (hl : s .left = recordBytes a ++ lt) (hr : s src.port = recordBytes b ++ rt)
    (run : r.Runs n (Sorter.ready a b (bank s lt rt)).stacks
      (Sorter.returned w (bank s lt rt) flag chunk).stacks) :
    (r.onPorts (comparePorts src)).Runs n s (compareResult s src lt rt chunk flag) := by
  obtain ⟨hw, hwb, hsl, hsr, ht⟩ := ready
  apply FiniteRoutine.runs_onPorts_framed r (comparePorts_injective src) run
  · intro p
    cases p <;> first | rfl | assumption
  · intro p
    cases src <;> cases p <;> first | rfl | assumption
  · intro p h
    have h₁ : p ≠ .left := Ne.symm (h .left)
    have h₂ : p ≠ src.port := Ne.symm (h .right)
    have h₃ : p ≠ .next := Ne.symm (h .next)
    have h₄ : p ≠ .flags := Ne.symm (h .valid)
    simp only [compareResult, h₁, h₂, h₃, h₄, ite_false]

/-- Verify a cross-site send against the local slot, retaining its unread tail. -/
theorem verify_runs {w : ℕ} (s : Stacks Port) (a b : RawSlot w) (lt rt : List Bool)
    (ready : CompareReady w s) (hl : s .left = recordBytes a ++ lt)
    (hr : s .crossSend = recordBytes b ++ rt) :
    verify.Runs (50*w+18) s (compareResult s .outgoing lt rt [] (verifyOK a b)) :=
  lift_compare Sorter.verify .outgoing s a b lt rt [] (verifyOK a b) ready hl hr
    (Sorter.verify_runs a b (bank s lt rt))

/-- Execute a known comparator orientation on two prepared operand streams. -/
theorem select_runs {w : ℕ} (src : RightSource) (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (lt rt : List Bool) (ready : CompareReady w s) (hl : s .left = recordBytes a ++ lt)
    (hr : s src.port = recordBytes b ++ rt) :
    (select src keepMin).Runs (65*w+19) s
      (compareResult s src lt rt (recordBytes (chosen keepMin a b)).reverse (selectOK a b)) :=
  lift_compare (Sorter.select keepMin) src s a b lt rt (recordBytes (chosen keepMin a b)).reverse
    (selectOK a b) ready hl hr (Sorter.select_runs keepMin a b (bank s lt rt))

/-- Reading the public orientation takes one instruction before selection. -/
theorem oriented_runs {w : ℕ} (src : RightSource) (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (lt rt : List Bool) (ready : CompareReady w s) (hkeep : s .orientation = [keepMin])
    (hl : s .left = recordBytes a ++ lt) (hr : s src.port = recordBytes b ++ rt) :
    (oriented src).Runs (65*w+20) s (compareResult (Function.update s .orientation []) src lt rt
      (recordBytes (chosen keepMin a b)).reverse (selectOK a b)) := by
  let t := Function.update s .orientation []
  have ht : CompareReady w t :=
    ⟨ready.width, ready.widthBack, ready.savedLeft, ready.savedRight, ready.selectTmp⟩
  have hr' : t src.port = recordBytes b ++ rt := by cases src <;> exact hr
  have hs := select_runs src t keepMin a b lt rt ht hl hr'
  cases keepMin with
  | false => exact Routine.runs_popCase_false Port.orientation _ _ _ hkeep hs
  | true => exact Routine.runs_popCase_true Port.orientation _ _ _ hkeep hs

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortRowBranch.lean
section

/-!
# Dispatching and closing a comparison row

The public local-stride bit selects the corresponding row pass. The
private partner cursor is emptied when that pass returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

theorem program_of_local {s m : Stacks Port} {t : ℕ} (hflag : s .localFlag = [true])
    (h : localPass.Runs t (Function.update s .localFlag []) m) :
    program.Runs (t+1+(2*(m .partner).length+1)) s (Function.update m .partner []) := by
  apply FiniteRoutine.Runs.followedBy (a := _) (b := clearPartner) (s := s) (t := m)
  · exact Routine.runs_popCase_true Port.localFlag (Routine.halt false) crossPass.body localPass.body hflag h
  · exact clearPartner_runs m

theorem program_of_cross {s m : Stacks Port} {t : ℕ} (hflag : s .localFlag = [false])
    (h : crossPass.Runs t (Function.update s .localFlag []) m) :
    program.Runs (t+1+(2*(m .partner).length+1)) s (Function.update m .partner []) := by
  apply FiniteRoutine.Runs.followedBy (a := _) (b := clearPartner) (s := s) (t := m)
  · exact Routine.runs_popCase_false Port.localFlag (Routine.halt false) crossPass.body localPass.body hflag h
  · exact clearPartner_runs m

/-- One row visits at most two records of its block, verifies at most one
outgoing field, and selects one of its two operands. -/
theorem rowCost_le {i j B w : ℕ} (hi : i ≤ B) (hj : j ≤ B) :
    (5*i+2+SortGather.cost i w) + (50*w+18) + (5*j+2+SortGather.cost j w) +
      (65*w+20) + 1 + (2*B+1) ≤ 4096*(B+1)*(w+1) := by
  have hiw := Nat.mul_le_mul_right (40*w+12) hi
  have hjw := Nat.mul_le_mul_right (40*w+12) hj
  unfold SortGather.cost
  ring_nf at hiw hjw ⊢
  omega

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end
