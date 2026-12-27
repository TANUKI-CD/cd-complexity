-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.CellSparseExteriorNative
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.RoutingISANativeTags

-- OAI/Computability/BorderVNP/CubeHostScatterIncidence.lean
section

/-! # The native host bit clock is controlled by the physical team's raw group load

Every real copied endpoint belongs to its team's coordinate group. The two
endpoints of a cable can belong to the same group, which accounts for the
factor two when passing from endpoint incidences to the manuscript's raw load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical Finset

private def twoEnds {n d : ℕ} (i : Fin (n+1)) (u : Fin d) (p : Label (n+1) d × Label (n+1) d) : ℕ :=
  (if p.1 i = u then 1 else 0) + (if p.2 i = u then 1 else 0)

private theorem sum_by_bin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (bin : α → β) (w : α → ℕ) (cost : β → ℕ) :
    (∑ a, w a*cost (bin a)) = ∑ p, (∑ a, if bin a = p then w a else 0)*cost p := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

private theorem ends_le_raw {n d r : ℕ} (i : Fin (n+1)) (u : Fin d)
    (bin : Fin r → Label (n+1) d × Label (n+1) d) (w : Fin r → ℕ) (S : ℕ)
    (cap : ∀ p, Physical.load bin w p ≤ S) :
    (∑ e, w e*twoEnds i u (bin e)) ≤ 2*groupRaw S i u := by
  rw [sum_by_bin,Fintype.sum_prod_type]
  simp only [groupRaw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro t _
  have h : (∑ e, if bin e = (s,t) then w e else 0) ≤ S := cap (s,t)
  by_cases hs : s i = u <;> by_cases ht : t i = u <;>
    simp [twoEnds,hs,ht] <;> omega

/-- Width of a row that actually crosses cells; padding and already absorbed rows
can be retained in the public numbering without consuming any group capacity. -/
def Layout.liveWidth (l : Layout) (before : ℕ → ℕ) (j : Fin l.count) :=
  if l.cell before j false = l.cell before j true then 0 else l.width before j

/-- Compute the native endpoint count from the physical group owners and padded capacity.
The owner agreement is required only on live crossing cables with positive width. -/
theorem Layout.incident_le_raw {n d S : ℕ} (l : Layout) (before : ℕ → ℕ) (i : Fin (n+1))
    (pair : Fin l.count → Label (n+1) d × Label (n+1) d) (owner : Fin d → ℕ)
    (cap : ∀ p, Physical.load pair (l.liveWidth before) p ≤ S)
    (owners : ∀ j : Fin l.count, l.width before j ≠ 0 → l.cell before j false ≠ l.cell before j true →
      l.owner before j false = owner ((pair j).1 i) ∧ l.owner before j true = owner ((pair j).2 i)) :
    l.incident before ≤ 2 * ∑ u : Fin d, if owner u = l.team then groupRaw S i u else 0 := by
  have bit (j : Fin l.count) (s : Bool) :
      l.bits before j s = if owner ((if s then (pair j).2 else (pair j).1) i) = l.team then
          l.liveWidth before j else 0 := by
    by_cases zero : l.width before j = 0
    · simp [Layout.bits,Layout.Owned,Layout.liveWidth,zero]
    by_cases same : l.cell before j false = l.cell before j true
    · simp [Layout.bits,Layout.Owned,Layout.liveWidth,same]
    · obtain ⟨hs,ht⟩ := owners j zero same
      cases s <;> simp [Layout.bits,Layout.Owned,Layout.liveWidth,zero,same,hs,ht]
  have per (j : Fin l.count) :
      l.bits before j false+l.bits before j true =
        ∑ u : Fin d, if owner u = l.team then l.liveWidth before j*twoEnds i u (pair j) else 0 := by
    simp_rw [twoEnds,mul_add,ite_add_zero]
    rw [Finset.sum_add_distrib,bit j false,bit j true]
    have once (x : Fin d) : (∑ u : Fin d, if owner u = l.team then
        if x = u then l.liveWidth before j else 0 else 0) = if owner x = l.team then l.liveWidth before j else 0 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro u _ h
        simp [Ne.symm h]
      · simp
    simp [mul_ite,once]
  rw [Layout.incident,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin l.count, ∑ u : Fin d,
        if owner u = l.team then l.liveWidth before j*twoEnds i u (pair j) else 0 := Finset.sum_congr rfl fun j _ => per j
    _ = ∑ u : Fin d, if owner u = l.team then (∑ j, l.liveWidth before j*twoEnds i u (pair j)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      split <;> simp_all
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      split_ifs
      · exact ends_le_raw i u pair _ S cap
      · simp

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskBuilder.lean
section

/-! # Native producer of the compact owned-cell task table

All teams reconstruct the same sparse cell order. A team writes each call's
public owner column, but emits the seven initializer words only for its own
cells. The descriptor bases and ends are two actual inverse-sort lookups.
The live external buffer and its bit length come from the cell-bank directory
and the compiled compact assignment allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Public bases for one execution of the cell-task producer. -/
structure Layout where
  /-- Start of the extended shared frame. -/
  frame : ℕ
  /-- Identity of the executing team. -/
  team : ℕ
  /-- Number of public cell rows. -/
  cells : ℕ
  /-- Number of public cable slots preceding the supplied-width section. -/
  cables : ℕ
  /-- Start of the global three-word owner/call directory. -/
  calls : ℕ
  /-- Start of the two-word owner and supplied-bank rows. -/
  banks : ℕ
  /-- Start of the combined endpoint-offset and supplied-width output. -/
  offsets : ℕ
  /-- Start of this team's compact seven-word initializer task directory. -/
  tasks : ℕ
  /-- Pointer in frame word 92 to the eight fixed allocation parameters. -/
  control : ℕ
  /-- Start of the sorted descriptor word output. -/
  sorted : ℕ
  /-- Padded number of descriptor words, preceding their inverse row ordinals. -/
  padded : ℕ
  /-- Raw ordinal of the first stop marker, after cell starts and all chunk words. -/
  stops : ℕ
  /-- Temporary bit arena for the packet builder. -/
  scratch : ℕ
  /-- Arena of compact bursts retained until the dispatch pass. -/
  bursts : ℕ
  /-- Reserved address span between two scratch starts. -/
  scratchStride : ℕ
  /-- Reserved address span between two burst starts. -/
  burstStride : ℕ
  /-- Array of actual compact report/use tail lengths produced for these cells. -/
  tails : ℕ

/-- Current owner selected by the physical two-word placement table. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) := mem (l.banks+2*c)

/-- Start of the output owner, argument-address and word-length triple. -/
def Layout.call (l : Layout) (c : ℕ) := l.calls+3*c

/-- The seven task words consumed by the private packet initializer. -/
def Layout.row (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  let inv := l.sorted+l.padded
  [l.sorted+mem (inv+c)+1, l.sorted+mem (inv+(l.stops+c)), mem (l.banks+2*c+1),
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c), l.scratch+l.scratchStride*c,
    l.bursts+l.burstStride*c, l.call c]

/-- Number of owned tasks strictly before the named global cell. -/
def Layout.before (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => l.before mem c + if l.owner mem c = l.team then 1 else 0

/-- Each of the first cells contributes at most one task. -/
theorem Layout.before_le (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : l.before mem c ≤ c := by
  induction c with
  | zero => rfl
  | succ i ih => simp only [before]; split <;> omega

/-- Addresses used to read current ownership, supplied bit length and the two sorted markers. -/
def Layout.inputAt (l : Layout) (c a : ℕ) : Prop :=
  a = l.banks+2*c ∨ a = l.banks+2*c+1 ∨ a = l.offsets+2*l.cables+c ∨
  a = l.sorted+l.padded+c ∨ a = l.sorted+l.padded+(l.stops+c) ∨ a = l.tails+c

/-- Every store of the task directory, owner columns, or final task count. -/
def Layout.outputAt (l : Layout) (a : ℕ) : Prop :=
  (l.tasks ≤ a ∧ a < l.tasks+7*l.cells) ∨ (∃ c < l.cells, a = l.call c) ∨ a = l.frame+90

/-- The actual frame words and the fixed task-builder allocation header. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Frame entries supplied by the placement, bank and call stages. -/
  outer : mem l.frame=l.team ∧ mem (l.frame+7)=l.cables ∧ mem (l.frame+14)=l.calls ∧
    mem (l.frame+15)=l.cells ∧ mem (l.frame+72)=l.banks ∧ mem (l.frame+87)=l.offsets ∧
    mem (l.frame+89)=l.tasks ∧ mem (l.frame+92)=l.control
  /-- The eight allocation words at the indirect control base. -/
  header : mem l.control=l.sorted ∧ mem (l.control+1)=l.padded ∧ mem (l.control+2)=l.stops ∧
    mem (l.control+3)=l.scratch ∧ mem (l.control+4)=l.bursts ∧
    mem (l.control+5)=l.scratchStride ∧ mem (l.control+6)=l.burstStride ∧ mem (l.control+7)=l.tails

/-- Numerical room for all native address arithmetic and separation of task rows from sources. -/
structure Layout.Room (l : Layout) (mem : ℕ → ℕ) (w : ℕ) : Prop where
  /-- Header addresses and constants fit the machine word. -/
  frame : l.frame+112 < 2^w
  /-- The indirect header is readable. -/
  control : l.control+8 < 2^w
  /-- End of the owner/call triples. -/
  calls : l.calls+3*l.cells < 2^w
  /-- End of the two-word owner/bank table. -/
  banks : l.banks+2*l.cells < 2^w
  /-- End of the supplied bit count array. -/
  offsets : l.offsets+2*l.cables+l.cells < 2^w
  /-- All per-cell tail extent words are addressable. -/
  tails : l.tails+l.cells < 2^w
  /-- The supplied width and measured report tail fit on each owned cell. -/
  external : ∀ c < l.cells, l.owner mem c = l.team → mem (l.offsets+2*l.cables+c)+mem (l.tails+c) < 2^w
  /-- One-past-the-end of the compact task table even if every cell belongs to this team. -/
  tasks : l.tasks+7*l.cells < 2^w
  /-- Both descriptor arrays fit the machine word. -/
  sorted : l.sorted+2*l.padded < 2^w
  /-- Start and stop markers are actual rows in the inverse descriptor array. -/
  markers : l.cells ≤ l.stops ∧ l.stops+l.cells ≤ l.padded
  /-- Returned descriptor marker ranks lie in the padded array. -/
  ranks : ∀ c < l.cells, mem (l.sorted+l.padded+c) < l.padded ∧
    mem (l.sorted+l.padded+(l.stops+c)) < l.padded
  /-- Allocated scratch starts fit for all cells. -/
  scratch : l.scratch+l.scratchStride*l.cells < 2^w
  /-- Allocated burst starts fit for all cells. -/
  bursts : l.bursts+l.burstStride*l.cells < 2^w
  /-- Every future read of the cell scan is disjoint from the task producer's stores. -/
  input : ∀ c < l.cells, ∀ a, l.inputAt c a → ¬l.outputAt a
  /-- Owner columns and the frame stay outside the compact task table. -/
  ownerTasks : l.calls+3*l.cells ≤ l.tasks ∨ l.tasks+7*l.cells ≤ l.calls
  /-- The frame stays outside both populated output arrays. -/
  outputs : l.frame+112 ≤ l.calls ∧ l.frame+112 ≤ l.tasks

/-- Fixed small indirect header loads, using register 61 as the control pointer. -/
private def controlWord (r : Reg) (f : Word 8) : Code :=
  .block [.constant 63 f, .binary .add 62 61 63, .load r 62]

/-- Fetch the immutable shared frame and header, and initialize both row cursors. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 0,readFrame 5 62 63 15,readFrame 6 62 63 14,
  readFrame 7 62 63 72,readFrame 8 62 63 87,readFrame 60 62 63 7,
  .binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 61 62 63 92,controlWord 9 0,controlWord 10 1,.binary .add 10 9 10,
  controlWord 11 2,controlWord 12 3,controlWord 13 4,controlWord 14 5,controlWord 15 6,
  readFrame 16 62 63 89,.publicWord 17 0,.constant 63 90,.binary .add 17 17 63,
  .copy 18 0,.copy 19 0,controlWord 0 7]

/-- Resolve all word fields from the original sparse placement and sorted output.
Only an owned cell combines its supplied width and report tail. The owner is register 21, the task write pointer is 20, and the task words are 24 through 30. -/
def gather : Code := .block [
  .constant 20 7,.binary .mul 20 20 19,.binary .add 20 16 20,
  .binary .mul 31 2 18,.binary .add 31 7 31,.load 21 31,.binary .add 31 31 1,.load 26 31,
  .binary .add 31 10 18,.load 24 31,.binary .add 24 9 24,.binary .add 24 24 1,
  .binary .add 31 11 18,.binary .add 31 10 31,.load 25 31,.binary .add 25 9 25,
  .binary .add 31 8 18,.load 27 31,.binary .add 31 0 18,.load 32 31,
  .ifEq 21 4 (.binary .add 27 27 32) .nop,
  .binary .mul 28 14 18,.binary .add 28 12 28,.binary .mul 29 15 18,.binary .add 29 13 29,
  .binary .mul 30 3 18,.binary .add 30 6 30]

/-- Write a populated seven-word row, then advance the owned-row cursor. -/
def emit : Code := .seq (pushWords [24,25,26,27,28,29,30]) (.binary .add 19 19 1)

/-- Store the selected words and advance the global cell counter. -/
def commitRow : Code := .seq (.store 30 21) (.seq (.ifEq 21 4 emit .nop) (.binary .add 18 18 1))

/-- Publish the global owner and emit the local task exactly for its designated team. -/
def body : Code := .seq gather commitRow

/-- The owner-filtered task producer, including publication of frame word 90. -/
def program : Code := .seq setup (.seq (.whileLt 18 5 body) (.store 17 19))

/-- The first twenty register readings at the boundary of a loop iteration. -/
def Layout.regValue (l : Layout) (i j : ℕ) (r : Reg) : ℕ :=
  [l.tails,1,2,3,l.team,l.cells,l.calls,l.banks,l.offsets+2*l.cables,l.sorted,
    l.sorted+l.padded,l.stops,l.scratch,l.bursts,l.scratchStride,l.burstStride,
    l.tasks,l.frame+90,i,j].getD r.val 0

/-- Values surviving until the next row and the two current row counters. -/
def Layout.Ready (l : Layout) (i j : ℕ) (z : NatState) : Prop :=
  ∀ r : Reg, r.val < 20 → z.reg r = l.regValue i j r

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskMemory.lean
section

/-! # Memory image and ownership of the native task builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

/-- Natural-word image of a run of consecutive scalar stores. -/
def putNat (mem : ℕ → ℕ) (base : ℕ) : List ℕ → ℕ → ℕ
  | [] => mem
  | v::vs => putNat (Function.update mem base v) (base+1) vs

/-- Stores preserve addresses on either side of their half-open interval. -/
theorem putNat_outside (mem : ℕ → ℕ) (base a : ℕ) (values : List ℕ)
    (h : a < base ∨ base+values.length ≤ a) : putNat mem base values a = mem a := by
  induction values generalizing mem base with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at h
    rw [putNat,ih (Function.update mem base v) (base+1) (by omega),Function.update_of_ne (by omega : a ≠ base)]

/-- Read back a word of the exact emitted row. -/
theorem putNat_read (mem : ℕ → ℕ) (base : ℕ) (values : List ℕ) (i : Fin values.length) :
    putNat mem base values (base+i.val) = values[i] := by
  induction values generalizing mem base with
  | nil => exact i.elim0
  | cons v vs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,putNat]
      rw [putNat_outside _ _ _ _ (Or.inl (by omega)),Function.update_self]
      rfl
    · simpa [putNat,Nat.add_assoc,Nat.add_comm 1] using ih (Function.update mem base v) (base+1) j

/-- Chronological shared-memory image through all cells before the given cursor. -/
def Layout.image (l : Layout) (original : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => original
  | c+1 =>
    let m := Function.update (l.image original c) (l.call c) (l.owner original c)
    if l.owner original c = l.team then putNat m (l.tasks+7*l.before original c) (l.row original c) else m

/-- Exact native image after publishing the populated task count. -/
def Layout.published (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (l.image mem l.cells) (l.frame+90) (l.before mem l.cells)

private theorem row_len (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : (l.row mem c).length = 7 := rfl

/-- Any address not reserved for this stage is still present at every iteration. -/
theorem Layout.image_outside (l : Layout) (mem : ℕ → ℕ) (i : ℕ) (hi : i ≤ l.cells)
    (a : ℕ) (h : ¬l.outputAt a) : l.image mem i a = mem a := by
  induction i with
  | zero => rfl
  | succ c ih =>
    have hc : c < l.cells := by omega
    have old : a ≠ l.call c := fun hh => h (Or.inr (Or.inl ⟨c,hc,hh⟩))
    have region : a < l.tasks ∨ l.tasks+7*l.cells ≤ a := by
      by_contra! hn
      exact h (Or.inl hn)
    have hj := l.before_le mem c
    rw [image]
    split
    · rw [putNat_outside _ _ _ _ (by rw [row_len]; omega),Function.update_of_ne old,ih (by omega)]
    · rw [Function.update_of_ne old,ih (by omega)]

/-- The actual addresses consulted by a cell gather still have their original values. -/
theorem Layout.image_input {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {i c a : ℕ} (hi : i ≤ l.cells) (hc : c < l.cells) (ha : l.inputAt c a) :
    l.image mem i a = mem a := l.image_outside mem i hi a (room.input c hc a ha)

/-- A previously emitted task remains strictly before all subsequent task starts. -/
theorem Layout.before_strict (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (h : i < j) (ho : l.owner mem i = l.team) :
    l.before mem i < l.before mem j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst j; simp [before,ho]
    · exact (ih (by omega)).trans_le (by rw [before]; omega)

private theorem ownerOutside {w : ℕ} (l : Layout) {mem : ℕ → ℕ} (room : l.Room mem w)
    {c i : ℕ} (hc : c < l.cells) (hi : i < l.cells) :
    l.call c < l.tasks+7*l.before mem i ∨ l.tasks+7*l.before mem i+7 ≤ l.call c := by
  have := l.before_le mem i
  rcases room.ownerTasks with h|h <;> unfold Layout.call <;> omega

/-- All global call rows receive the actual owner, including rows owned by another team. -/
theorem Layout.image_owner {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) : l.image mem i (l.call c) = l.owner mem c := by
  induction i with
  | zero => omega
  | succ i ih =>
    have stable := ownerOutside l room (c := c) (i := i) (by omega) (by omega)
    rw [image]
    split
    · rw [putNat_outside _ _ _ _ (by rwa [row_len])]
      by_cases eq : c=i
      · subst c; exact Function.update_self ..
      · rw [Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.call i),ih (by omega) (by omega)]
    · by_cases eq : c=i
      · subst c; exact Function.update_self ..
      · rw [Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.call i),ih (by omega) (by omega)]

/-- Read any word of a previously emitted seven-word row in the compact local table. -/
theorem Layout.image_word {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) (ho : l.owner mem c=l.team) (b : Fin 7) :
    l.image mem i (l.tasks+7*l.before mem c+b.val) = (l.row mem c)[b.val]'(by rw [row_len]; exact b.isLt) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have size := l.before_le mem c
    have idx := b.isLt
    have apart : l.tasks+7*l.before mem c+b.val ≠ l.call i := by
      rcases room.ownerTasks with ha|ha <;> unfold Layout.call <;> omega
    by_cases eq : c = i
    · subst i
      rw [image,ite_eq_left ho]
      exact putNat_read _ _ (l.row mem c) ⟨b.val,by rw [row_len]; exact b.isLt⟩
    · have lt := l.before_strict mem (show c < i by omega) ho
      rw [image]
      split
      · rw [putNat_outside _ _ _ _ (Or.inl (by omega)),Function.update_of_ne apart,ih (by omega) (by omega)]
      · rw [Function.update_of_ne apart,ih (by omega) (by omega)]

/-- Every populated local task index is produced by an owned global cell. -/
theorem Layout.before_surjective (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (hj : j < l.before mem i) :
    ∃ c < i, l.owner mem c=l.team ∧ l.before mem c=j := by
  induction i with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
    by_cases prev : j < l.before mem i
    · obtain ⟨c,hc,hh⟩ := ih prev
      exact ⟨c,by omega,hh⟩
    · have own : l.owner mem i=l.team := by by_contra hn; simp [before,hn,prev] at hj
      have := by simpa [before,own] using hj
      exact ⟨i,by omega,own,by omega⟩

/-- Unique owned global cell at every emitted task ordinal. -/
theorem Layout.before_unique (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (hj : j < l.before mem i) :
    ∃! c, c < i ∧ l.owner mem c=l.team ∧ l.before mem c=j := by
  obtain ⟨c,hc,ho,he⟩ := l.before_surjective mem hj
  refine ⟨c,⟨hc,ho,he⟩,?_⟩
  rintro d ⟨_,hd,hj'⟩
  rcases lt_trichotomy d c with h|h|h
  · have := l.before_strict mem h hd; omega
  · exact h
  · have := l.before_strict mem h ho; omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACellControlRows.lean
section

/-! # Native cell headers for the weighted sidecar scan and supplemental descriptor writer

The six-word sidecar header is available before any private report multiplicity
is read. Its two range ends refer to the true sorted original-bundle array.
The companion four-word row names the supplemental stream, counters and merged
record count. Both arrays use exactly the task builder's global ownership order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open TypedTaskBuilder Packing.Directory.ISA VPVNP.BurstRAM

/-- Fixed scalar header fields, supplementing the base task-builder allocation. -/
structure Layout extends TypedTaskBuilder.Layout where
  /-- Number of grouped live port rows before the per-cell private end column. -/
  ports : ℕ
  /-- Pointer in frame word 65 to those two-word live port rows. -/
  live : ℕ
  /-- Compact four-word supplemental control table. -/
  four : ℕ
  /-- Per-cell supplemental stream arena. -/
  supplemental : ℕ
  /-- Reserved supplemental stream words per cell. -/
  stride : ℕ
  /-- Two actual counters per cell, record count followed by encoded word count. -/
  counters : ℕ
  /-- One scratch word per cell for the merged count. -/
  merged : ℕ
  /-- Actual length of the uniform public list of gadget subtotal address vectors. -/
  reportWords : ℕ
  /-- Compact six-word original-site sidecar header table. -/
  six : ℕ
  /-- True first and past bundle ordinals per global cell from the public geometry sort. -/
  ranges : ℕ

/-- Four operands for the sparse typed packet supplemental writer. -/
def Layout.rowFour (l : Layout) (c : ℕ) : List ℕ :=
  [l.supplemental+l.stride*c,l.counters+2*c,l.merged+c,l.reportWords]

/-- Six operands for the actual owned-cell original-bundle scan. -/
def Layout.rowSix (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  [c,mem (l.banks+2*c+1),mem (l.offsets+2*l.cables+c),mem (l.live+2*l.ports+c),
    mem (l.ranges+2*c),mem (l.ranges+2*c+1)]

/-- Public outer and indirect fields read by the fused producer. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Ownership, real cell directory, and placement array pointers. -/
  frame : mem l.frame=l.team ∧ mem (l.frame+15)=l.cells ∧ mem (l.frame+72)=l.banks ∧
    mem (l.frame+87)=l.offsets ∧ mem (l.frame+7)=l.cables ∧ mem (l.frame+65)=l.live ∧
    mem (l.frame+1)*mem (l.frame+67)=l.ports ∧ mem (l.frame+92)=l.control
  /-- Frame-92 header words 11 through 18. -/
  control : mem (l.control+11)=l.four ∧ mem (l.control+12)=l.supplemental ∧
    mem (l.control+13)=l.stride ∧ mem (l.control+14)=l.counters ∧ mem (l.control+15)=l.merged ∧
    mem (l.control+16)=l.reportWords ∧ mem (l.control+17)=l.six ∧ mem (l.control+18)=l.ranges

/-- Physical input words consulted during one global-cell iteration. -/
def Layout.inputs (l : Layout) (c a : ℕ) : Prop :=
  a=l.banks+2*c ∨ a=l.banks+2*c+1 ∨ a=l.offsets+2*l.cables+c ∨ a=l.live+2*l.ports+c ∨
    a=l.ranges+2*c ∨ a=l.ranges+2*c+1

/-- Address spans written by the two compact control tables or their common count. -/
def Layout.outputs (l : Layout) (a : ℕ) : Prop :=
  (l.four ≤ a ∧ a < l.four+4*l.cells) ∨ (l.six ≤ a ∧ a < l.six+6*l.cells) ∨ a=l.frame+90

/-- Word bounds and disjoint live memory ranges. -/
structure Layout.Room (l : Layout) (w : ℕ) : Prop where
  /-- The two true scalar headers. -/
  frame : l.frame+112 < 2^w ∧ l.control+19 < 2^w
  /-- End of the four live input arrays. -/
  input : l.banks+2*l.cells < 2^w ∧ l.offsets+2*l.cables+l.cells < 2^w ∧
    l.live+2*l.ports+l.cells < 2^w ∧ l.ranges+2*l.cells < 2^w
  /-- End of the two returned tables. -/
  result : l.four+4*l.cells < 2^w ∧ l.six+6*l.cells < 2^w
  /-- Reserved supplement, counter, and merged-count addresses. -/
  fields : l.supplemental+l.stride*l.cells < 2^w ∧ l.counters+2*l.cells < 2^w ∧ l.merged+l.cells < 2^w
  /-- Reads of live control data never alias the two populated output arrays. -/
  inputApart : ∀ c < l.cells, ∀ a, l.inputs c a → ¬l.outputs a
  /-- Compact tables are disjoint and lie after the frame. -/
  outputApart : (l.four+4*l.cells ≤ l.six ∨ l.six+6*l.cells ≤ l.four) ∧ l.frame+112 ≤ l.four ∧ l.frame+112 ≤ l.six

/-- Memory after processing the cells before the cursor. -/
def Layout.image (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => mem
  | c+1 =>
    if l.owner mem c=l.team then
      let j := l.before mem c
      let z := putNat (l.image mem c) (l.six+6*j) (l.rowSix mem c)
      putNat z (l.four+4*j) (l.rowFour c)
    else l.image mem c

/-- The common populated count is written into frame word 90. -/
def Layout.published (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (l.image mem l.cells) (l.frame+90) (l.before mem l.cells)

private def indirect (r : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 61 63,.load r 62]

/-- Fetch the shared bases and initialize the global and compact ordinals. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 4,.constant 4 6,
  readFrame 5 62 63 0,readFrame 6 62 63 15,readFrame 7 62 63 72,
  readFrame 8 62 63 87,readFrame 60 62 63 7,.binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 9 62 63 65,readFrame 59 62 63 1,readFrame 60 62 63 67,.binary .mul 60 59 60,
  .binary .mul 60 2 60,.binary .add 9 9 60,
  readFrame 61 62 63 92,indirect 10 18,indirect 11 11,indirect 12 12,indirect 13 13,
  indirect 14 14,indirect 15 15,indirect 16 16,indirect 17 17,.copy 18 0,.copy 19 0]

/-- Read the real cell, its range of original bundles, and the four fixed supplemental operands. -/
def gather : Code := .block [
  .copy 22 18,.binary .mul 32 2 18,.binary .add 33 7 32,.load 21 33,
  .binary .add 33 33 1,.load 23 33,.binary .add 33 8 18,.load 24 33,.binary .add 33 9 18,.load 25 33,
  .binary .add 33 10 32,.load 26 33,.binary .add 33 33 1,.load 27 33,
  .binary .mul 28 13 18,.binary .add 28 12 28,.binary .add 29 14 32,.binary .add 30 15 18,.copy 31 16]

/-- Set the current compact output cursor and copy one fixed group of fields. -/
def pushAt (stride base : Reg) (rs : List Reg) : Code :=
  .seq (.block [.binary .mul 20 stride 19,.binary .add 20 base 20]) (pushWords rs)

/-- Write both compact owned rows, advancing the local cursor once. -/
def emit : Code :=
  .seq (pushAt 4 17 [22,23,24,25,26,27]) (.seq (pushAt 3 11 [28,29,30,31]) (.binary .add 19 19 1))

/-- One iteration always advances its public cell cursor. -/
def commit : Code := .seq (.ifEq 21 5 emit .nop) (.binary .add 18 18 1)

/-- One gather followed by the ownership branch. -/
def body : Code := .seq gather commit

/-- Return the actual compact owned-cell count to the shared frame. -/
def finish : Code := .block [.publicWord 62 0,.constant 63 90,.binary .add 62 62 63,.store 62 19]

/-- Complete deterministic pre-sidecar producer. -/
def program : Code := .seq setup (.seq (.whileLt 18 6 body) finish)

/-- The nineteen controls and the compact row count in the twenty low registers. -/
def Layout.regValue (l : Layout) (i j : ℕ) (r : Reg) : ℕ :=
  [0,1,2,4,6,l.team,l.cells,l.banks,l.offsets+2*l.cables,l.live+2*l.ports,l.ranges,
    l.four,l.supplemental,l.stride,l.counters,l.merged,l.reportWords,l.six,i,j].getD r.val 0

/-- Low registers at a global-cell boundary. -/
def Layout.Ready (l : Layout) (i j : ℕ) (z : NatState) : Prop :=
  ∀ r : Reg, r.val < 20 → z.reg r=l.regValue i j r

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACellControlGather.lean
section

/-! # Exact row fields for the pre-sidecar native scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM TypedTaskBuilder

/-- Physical register values produced at the current global cell. -/
structure Layout.Gathered (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : Prop where
  /-- The low immutable registers and cursors. -/
  ready : l.Ready i j z
  /-- Team owning the actual cell. -/
  owner : z.reg 21=l.owner mem i
  /-- Live original-bundle scan row. -/
  six : [22,23,24,25,26,27].map z.reg=l.rowSix mem i
  /-- Supplemental packet writer row. -/
  four : [28,29,30,31].map z.reg=l.rowFour i

set_option maxHeartbeats 1200000 in
/-- Each physical field comes from the declared memory or its fixed scalar offset. -/
theorem gather_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (mem : ℕ → ℕ) (fit : l.Room w) (i j : ℕ) (hi : i < l.cells)
    (ready : l.Ready i j (.ofWords s m)) (read : ∀ a, l.inputs i a → readings m a=mem a) :
    BoundedRun pub mac gather s m gather.slots (fun z => l.Gathered mem i j z ∧ z.mem=readings m) := by
  let z := NatState.ofWords s m
  have hr := ready
  unfold Layout.Ready at hr
  have safe : gather.fixedSafe w (readings pub) z := by
    change gather.fixedSafe w (readings pub) (.ofWords s m)
    simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue]
    have := fit.fields; have := fit.input
    have := Nat.mul_le_mul_left l.stride hi.le
    omega
  apply (gather.runFixed pub mac s m safe).mono le_rfl
  rintro t rfl
  have regs (r : Reg) (h : r.val < 20) : readings s r=l.regValue i j r := ready r h
  have h1 := read _ (.inl rfl)
  have h2 := read _ (.inr (.inl rfl))
  have h3 := read _ (.inr (.inr (.inl rfl)))
  have h4 := read _ (.inr (.inr (.inr (.inl rfl))))
  have h5 := read _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  have h6 := read _ (.inr (.inr (.inr (.inr (.inr rfl)))))
  refine ⟨⟨fun r h => (Code.fixedEval_protected gather (readings pub) z (by decide) r h).trans (ready r h),?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    regs,Layout.regValue,Layout.rowSix,Layout.rowFour,TypedTaskBuilder.Layout.owner,NatState.ofWords,h1,h2,h3,h4,h5,h6]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskOwnership.lean
section

/-! # Compact local task ordinals and the full set of owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open scoped Classical

variable (l : Layout) (mem : ℕ → ℕ)

/-- Global cells owned by the executing team. -/
abbrev Owned := {c : Fin l.cells // l.owner mem c.val=l.team}

/-- Map a global owned cell to its native local task-table position. -/
noncomputable def ownedOrder : Owned l mem ≃ Fin (l.before mem l.cells) :=
  let f (c : Owned l mem) : Fin (l.before mem l.cells) :=
    ⟨l.before mem c.val.val,l.before_strict mem c.val.isLt c.property⟩
  Equiv.ofBijective f ⟨by
    intro a b h
    have he : l.before mem a.val.val = l.before mem b.val.val := congrArg Fin.val h
    apply Subtype.ext; apply Fin.ext
    rcases lt_trichotomy a.val.val b.val.val with h|h|h
    · have := l.before_strict mem h a.property; omega
    · exact h
    · have := l.before_strict mem h b.property; omega,
    by intro j; obtain ⟨c,hc,ho,hj⟩ := l.before_surjective mem j.isLt; exact ⟨⟨⟨c,hc⟩,ho⟩,Fin.ext hj⟩⟩

/-- The global cell referred to by a task of the compact local scan. -/
noncomputable def globalCell (j : ℕ) : ℕ :=
  if h : j < l.before mem l.cells then ((ownedOrder l mem).symm ⟨j,h⟩).val.val else 0

/-- Within the true table each decoded cell is owned and has precisely the requested local ordinal. -/
theorem global_spec {j : ℕ} (hj : j < l.before mem l.cells) :
    globalCell l mem j < l.cells ∧ l.owner mem (globalCell l mem j)=l.team ∧
      l.before mem (globalCell l mem j)=j := by
  rw [globalCell,dite_eq_left hj]
  let u := (ownedOrder l mem).symm ⟨j,hj⟩
  exact ⟨u.val.isLt,u.property,congrArg Fin.val ((ownedOrder l mem).apply_symm_apply ⟨j,hj⟩)⟩

/-- Every owned global cell points back to its unique emitted task row. -/
theorem global_at {c : ℕ} (hc : c < l.cells) (ho : l.owner mem c=l.team) :
    globalCell l mem (l.before mem c)=c := by
  let u : Owned l mem := ⟨⟨c,hc⟩,ho⟩
  rw [globalCell,dite_eq_left (l.before_strict mem hc ho)]
  exact congrArg (fun v : Owned l mem => v.val.val) ((ownedOrder l mem).symm_apply_apply u)

/-- Exact per-team work, data lengths, or other additive charges reindexed by global owner. -/
theorem sum_owned {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ j : Fin (l.before mem l.cells), f (globalCell l mem j.val)) =
      ∑ c : Fin l.cells, if l.owner mem c.val=l.team then f c.val else 0 := by
  rw [← (ownedOrder l mem).sum_comp]
  have he (u : Owned l mem) : globalCell l mem ((ownedOrder l mem) u).val = u.val.val :=
    global_at l mem u.val.isLt u.property
  simp only [he]
  rw [← Finset.sum_filter,Finset.sum_subtype (p := fun c : Fin l.cells => l.owner mem c.val=l.team) _
    (fun _ => by simp) (fun c => f c.val)]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACellControlMemory.lean
section

/-! # Physical contents of the compact six- and four-word tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open TypedTaskBuilder VPVNP.BurstRAM CellPacket

variable (l : Layout) (mem : ℕ → ℕ)

private theorem lenSix (i : ℕ) : (l.rowSix mem i).length=6 := rfl
private theorem lenFour (i : ℕ) : (l.rowFour i).length=4 := rfl

/-- Physical input data survive all the compact header stores. -/
theorem image_outside {i a : ℕ} (hi : i ≤ l.cells) (ha : ¬l.outputs a) : l.image mem i a=mem a := by
  induction i with
  | zero => rfl
  | succ c ih =>
    have idx := l.before_le mem c
    have hc : c < l.cells := by omega
    have f : a < l.four ∨ l.four+4*l.cells ≤ a := by by_contra! hn; exact ha (.inl hn)
    have s : a < l.six ∨ l.six+6*l.cells ≤ a := by by_contra! hn; exact ha (.inr (.inl hn))
    rw [Layout.image]; split
    · rw [putNat_outside _ _ _ _ (by rw [lenFour]; omega),putNat_outside _ _ _ _ (by rw [lenSix]; omega)]
      exact ih (by omega)
    · exact ih (by omega)

variable {w : ℕ} (fit : l.Room w)
include fit

/-- Both compact records of a processed cell remain at their true owned ordinal. -/
theorem image_rows {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) (own : l.owner mem c=l.team) :
    WordsAt (l.image mem i) (l.six+6*l.before mem c) (l.rowSix mem c) ∧
    WordsAt (l.image mem i) (l.four+4*l.before mem c) (l.rowFour c) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have ci := l.before_le mem c
    have ii := l.before_le mem i
    have sep6 (k : Fin (l.rowSix mem c).length) :
        l.six+6*l.before mem c+k.val < l.four+4*l.before mem i ∨
        l.four+4*l.before mem i+(l.rowFour i).length ≤ l.six+6*l.before mem c+k.val := by
      have lim : k.val < 6 := k.isLt
      rw [lenFour]
      rcases fit.outputApart.1 with hh|hh <;> omega
    have sep4 (k : Fin (l.rowFour c).length) :
        l.four+4*l.before mem c+k.val < l.six+6*l.before mem i ∨
        l.six+6*l.before mem i+(l.rowSix mem i).length ≤ l.four+4*l.before mem c+k.val := by
      have lim : k.val < 4 := k.isLt
      rw [lenSix]
      rcases fit.outputApart.1 with hh|hh <;> omega
    by_cases same : c=i
    · subst i
      rw [Layout.image,ite_eq_left own]
      constructor
      · intro k
        rw [putNat_outside _ _ _ _ (sep6 k)]
        exact putNat_read _ _ _ k
      · exact fun k => putNat_read _ _ _ k
    · have lower := l.before_strict mem (show c < i by omega) own
      have ⟨sx,fx⟩ := ih (by omega) (by omega)
      rw [Layout.image]
      split
      · constructor
        · intro k
          have lim : k.val < 6 := k.isLt
          rw [putNat_outside _ _ _ _ (sep6 k),putNat_outside _ _ _ _ (Or.inl (by omega))]
          exact sx k
        · intro k
          have lim : k.val < 4 := k.isLt
          rw [putNat_outside _ _ _ _ (Or.inl (by omega)),putNat_outside _ _ _ _ (sep4 k)]
          exact fx k
      · exact ⟨sx,fx⟩

/-- The published local count addresses exactly both streams, with genuine global ownership.
This includes owned cells whose original-bundle interval is empty. -/
theorem published_rows {j : ℕ} (hj : j < l.before mem l.cells) :
    let c := globalCell l.toLayout mem j
    WordsAt (l.published mem) (l.six+6*j) (l.rowSix mem c) ∧
    WordsAt (l.published mem) (l.four+4*j) (l.rowFour c) := by
  intro c
  obtain ⟨hc,own,rk⟩ := global_spec l.toLayout mem hj
  have ⟨sx,fx⟩ := image_rows l mem fit hc le_rfl own
  change l.before mem c=j at rk
  constructor
  · intro k
    have hh : l.six+6*j+k.val ≠ l.frame+90 := by have := fit.outputApart.2.2; omega
    rw [Layout.published,Function.update_of_ne hh,← rk]
    exact sx k
  · intro k
    have hh : l.four+4*j+k.val ≠ l.frame+90 := by have := fit.outputApart.2.1; omega
    rw [Layout.published,Function.update_of_ne hh,← rk]
    exact fx k

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACellControlSetup.lean
section

/-! # Load the length-only cell control allocation header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM


private theorem indirectEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect d f).fixedEval pub z = ⟨Function.update
      (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 61+f.val)) d
      (z.mem (z.reg 61+f.val)),z.mem⟩ := by
  simp (config := {decide:=true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

set_option maxHeartbeats 2200000 in
/-- The fixed setup recovers all registers directly from the extended shared frame. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (f : l.Fields (readings m)) (fit : l.Room w) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready 0 0 z ∧ z.mem=readings m) := by
  have hf : readings pub 0=l.frame := hp
  obtain ⟨⟨t,c,b,o,eb,lp,mul,ctl⟩,⟨o4,ss,sd,cnt,mg,rp,o6,rg⟩⟩ := f
  have fs (d : Reg) (a : Word 8) (z : NatState) (ha : a.val ≤ 92) :
      (readFrame d 62 63 a).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by rw [hf]; have := fit.frame.1; omega)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      readFrame_fixedEval,indirect,addressOpFits,addressOp,NatState.ofWords,hf,o,eb,lp,mul,ctl,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 92),fs _ _ _ (by decide : (15 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (72 : Word 8).val ≤ 92),fs _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (7 : Word 8).val ≤ 92),fs _ _ _ (by decide : (65 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (1 : Word 8).val ≤ 92),fs _ _ _ (by decide : (67 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (92 : Word 8).val ≤ 92)]
    have := fit.frame; have := fit.input
    have hw : 0 < w := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst w; norm_num at *
    have := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro r h
    rcases r with ⟨r,hr⟩; change r < 20 at h
    interval_cases r <;> simp (config := {decide:=true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirectEval,NatState.ofWords,addressOp,Layout.regValue,hf,t,c,b,o,eb,lp,mul,ctl,o4,ss,sd,cnt,mg,rp,o6,rg]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirectEval,NatState.ofWords]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskGather.lean
section

/-! # Reading a typed initializer row from the actual sorted descriptor return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- The part of shared memory observed by one row gather. -/
def Layout.Reads (l : Layout) (original mem : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a, l.inputAt i a → mem a = original a

/-- Computed output fields of a gather, retaining the immutable low register bank. -/
structure Layout.Gathered (l : Layout) (original : ℕ → ℕ) (i j : ℕ) (z : NatState) : Prop where
  /-- The row cursors and base registers. -/
  ready : l.Ready i j z
  /-- Next compact seven-word start. -/
  next : z.reg 20 = l.tasks+7*j
  /-- Public owner used for the native comparison. -/
  owner : z.reg 21 = l.owner original i
  /-- Exact seven words consumed by the packet initializer. -/
  fields : l.owner original i=l.team → [24,25,26,27,28,29,30].map z.reg = l.row original i
  /-- Address of the global owner column. -/
  call : z.reg 30 = l.call i

private theorem observed (l : Layout) (mem : ℕ → ℕ) (i : ℕ) (z : NatState) (hs : l.Reads mem z.mem i) :
    z.mem (l.banks+2*i) = mem (l.banks+2*i) ∧
    z.mem (l.banks+2*i+1) = mem (l.banks+2*i+1) ∧
    z.mem (l.offsets+2*l.cables+i) = mem (l.offsets+2*l.cables+i) ∧
    z.mem (l.sorted+l.padded+i) = mem (l.sorted+l.padded+i) ∧
    z.mem (l.sorted+l.padded+(l.stops+i)) = mem (l.sorted+l.padded+(l.stops+i)) ∧ z.mem (l.tails+i) = mem (l.tails+i) :=
  ⟨hs _ (.inl rfl),hs _ (.inr (.inl rfl)),hs _ (.inr (.inr (.inl rfl))),
    hs _ (.inr (.inr (.inr (.inl rfl)))),hs _ (.inr (.inr (.inr (.inr (.inl rfl))))),hs _ (.inr (.inr (.inr (.inr (.inr rfl)))))⟩

set_option maxHeartbeats 1600000 in
/-- All seven output columns are arithmetic and addressed loads of the current input rows. -/
theorem gather_eval (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (i j : ℕ) (z : NatState)
    (hr : l.Ready i j z) (hs : l.Reads mem z.mem i) :
    l.Gathered mem i j (gather.fixedEval pub z) ∧ (gather.fixedEval pub z).mem = z.mem := by
  have hv := hr
  unfold Layout.Ready at hv
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := observed l mem i z hs
  refine ⟨⟨fun r h => (Code.fixedEval_protected gather pub z (by decide) r h).trans (hr r h),?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases own : mem (l.banks+2*i)=l.team <;> simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.evalNat,own,
    addressOp,hv,Layout.regValue,Layout.owner,Layout.call,Layout.row,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
/-- Every actual pointer and intermediate product is within the machine word. -/
theorem gather_safe {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    (pub : Arg → ℕ) (i j : ℕ) (z : NatState) (hi : i < l.cells) (hj : j ≤ i)
    (hr : l.Ready i j z) (hs : l.Reads mem z.mem i) :
    gather.fixedSafe w pub z := by
  unfold Layout.Ready at hr
  obtain ⟨h1,_,h3,h4,h5,h6⟩ := observed l mem i z hs
  obtain ⟨rank0,rank1⟩ := room.ranks i hi
  have := room.frame
  have := room.calls
  have := room.banks
  have := room.tails
  have := room.offsets
  have := room.tasks
  have := room.sorted
  have := room.markers
  have ss := Nat.mul_le_mul_left l.scratchStride hi.le
  have sb := Nat.mul_le_mul_left l.burstStride hi.le
  have := room.scratch
  have := room.bursts
  by_cases own : mem (l.banks+2*i)=l.team
  · have extent := room.external i hi own
    simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue,h1,h3,h4,h5,h6,own]
    omega
  · simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue,h1,h3,h4,h5,h6,own]
    omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskStep.lean
section

/-! # Native memory stores and the ownership branch of one cell task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

private theorem pushEval (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (a : ℕ)
    (one : z.reg 1=1) (ptr : z.reg 20=a) (apart : ∀ r ∈ rs, r ≠ 20) :
    (pushWords rs).fixedEval pub z =
      ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩ := by
  induction rs generalizing a z with
  | nil =>
    simp only [pushWords,Code.fixedEval,Code.evalNat,List.length_nil,Nat.add_zero,List.map_nil,putNat,← ptr,
      Function.update_eq_self]
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (a+1),Function.update z.mem a (z.reg r)⟩
    have hmap : rs.map z'.reg = rs.map z.reg := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (apart v (List.mem_cons_of_mem r hv)) ..
    have h := ih z' (a+1) (by simp [z',one]) (by simp [z'])
      (fun v hv => apart v (List.mem_cons_of_mem _ hv))
    rw [hmap] at h
    simp only [pushWords,Code.fixedEval,Code.evalNat,addressOp,one,ptr,List.length_cons,List.map_cons,putNat]
    simpa only [z',Function.update_idem,Nat.add_right_comm a 1 rs.length,Nat.add_assoc] using h

private theorem pushSafe (rs : List Reg) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (one : z.reg 1=1) (room : z.reg 20+rs.length < 2^w) : (pushWords rs).fixedSafe w pub z := by
  induction rs generalizing z with
  | nil => trivial
  | cons r rs ih =>
    let z' : NatState := ⟨Function.update z.reg 20 (z.reg 20+1),Function.update z.mem (z.reg 20) (z.reg r)⟩
    have h := ih z' (by simp [z',one]) (by simpa [z',Nat.add_assoc,Nat.add_comm 1] using room)
    simp only [pushWords,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,addressOp,addressOpFits,one,true_and]
    exact ⟨by simp only [List.length_cons] at room; omega,h⟩

private theorem ready_update (l : Layout) (i j k : ℕ) (z : NatState) (hr : l.Ready i j z)
    (out : NatState) (ht : ∀ r : Reg, r.val < 20 → r ≠ 18 → r ≠ 19 → out.reg r=z.reg r)
    (hi : out.reg 18=i+1) (hj : out.reg 19=k) : l.Ready (i+1) k out := by
  intro r hh
  by_cases a : r=18
  · subst r
    exact hi
  by_cases b : r=19
  · subst r
    exact hj
  rw [ht r hh a b,hr r hh]
  rcases r with ⟨r,rr⟩
  change r < 20 at hh
  interval_cases r <;> first | rfl | contradiction

private abbrev seven : List Reg := [24,25,26,27,28,29,30]

private def writeOwner (l : Layout) (original : ℕ → ℕ) (i : ℕ) (z : NatState) : NatState :=
  ⟨z.reg,Function.update z.mem (l.call i) (l.owner original i)⟩

private def afterEmit (l : Layout) (original : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.tasks+7*j
  ⟨Function.update (Function.update z.reg 20 (a+7)) 19 (j+1),putNat z.mem a (l.row original i)⟩

private theorem emit_eval (l : Layout) (original : ℕ → ℕ) (pub : Arg → ℕ)
    (i j : ℕ) (z : NatState) (h : l.Gathered original i j z) (own : l.owner original i=l.team) :
    emit.fixedEval pub z = afterEmit l original i j z := by
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have cursor : z.reg 19=j := h.ready 19 (by decide)
  have push := pushEval seven pub z (l.tasks+7*j) one h.next (by decide)
  rw [show seven.map z.reg = l.row original i from h.fields own] at push
  change (Code.binary .add 19 19 1).fixedEval pub ((pushWords seven).fixedEval pub z) = _
  rw [push]
  simp (config := {decide:=true}) [Code.fixedEval,Code.evalNat,addressOp,afterEmit,seven,one,cursor]

private theorem emit_safe {w : ℕ} (l : Layout) (original : ℕ → ℕ) (pub : Arg → ℕ)
    (i j : ℕ) (z : NatState) (h : l.Gathered original i j z) (fit : l.tasks+7*j+7 < 2^w) :
    emit.fixedSafe w pub z := by
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have cursor : z.reg 19=j := h.ready 19 (by decide)
  have push := pushEval seven pub z (l.tasks+7*j) one h.next (by decide)
  change (pushWords seven).fixedSafe w pub z ∧
    (Code.binary .add 19 19 1).fixedSafe w pub ((pushWords seven).fixedEval pub z)
  refine ⟨pushSafe seven pub z w one (by change z.reg 20+7 < _; rwa [h.next]),?_⟩
  rw [push]
  simp (config := {decide:=true}) [Code.fixedSafe,Code.safeReadOnly,addressOpFits,one,cursor]
  omega

private theorem commit_effect {w : ℕ} (l : Layout) (original : ℕ → ℕ) (room : l.Room original w)
    (pub : Arg → ℕ) (i : ℕ) (hi : i < l.cells) (z : NatState)
    (hg : l.Gathered original i (l.before original i) z) (hm : z.mem=l.image original i) :
    commitRow.fixedSafe w pub z ∧
    l.Ready (i+1) (l.before original (i+1)) (commitRow.fixedEval pub z) ∧
    (commitRow.fixedEval pub z).mem=l.image original (i+1) := by
  let j := l.before original i
  let u := writeOwner l original i z
  have hu : (Code.store 30 21).fixedEval pub z = u := by simp only [Code.fixedEval,hg.call,hg.owner,u,writeOwner]
  have gu : l.Gathered original i j u := ⟨hg.ready,hg.next,hg.owner,hg.fields,hg.call⟩
  let branch : Code := .ifEq 21 4 emit .nop
  let v := branch.fixedEval pub u
  have own : u.reg 21=l.owner original i := hg.owner
  have team : u.reg 4=l.team := hg.ready 4 (by decide)
  have idx : u.reg 18=i := hg.ready 18 (by decide)
  have cur : u.reg 19=j := hg.ready 19 (by decide)
  have one : u.reg 1=1 := hg.ready 1 (by decide)
  have ev : v = if l.owner original i=l.team then afterEmit l original i j u else u := by
    change (if u.reg 21=u.reg 4 then emit.fixedEval pub u else (Code.nop.fixedEval pub u)) = _
    rw [own,team]
    split
    · exact emit_eval l original pub i j u gu (by assumption)
    · rfl
  have hj := l.before_le original i
  have fits : l.tasks+7*j+7 < 2^w := by change l.tasks+7*l.before original i+7 < _; have := room.tasks; omega
  have sb : branch.fixedSafe w pub u := by
    change (if u.reg 21=u.reg 4 then emit.fixedSafe w pub u else Code.nop.fixedSafe w pub u)
    rw [own,team]; split
    · exact emit_safe l original pub i j u gu fits
    · trivial
  have keep (r : Reg) (h19 : r ≠ 19) (h20 : r ≠ 20) : v.reg r=u.reg r := by
    rw [ev]
    split <;> simp [afterEmit,h19,h20]
  have idx' := (keep 18 (by decide) (by decide)).trans idx
  have one' := (keep 1 (by decide) (by decide)).trans one
  have last : v.reg 19=l.before original (i+1) := by
    rw [ev,Layout.before]
    split <;> simp [afterEmit,cur,j]
  have mv : v.mem=l.image original (i+1) := by
    rw [ev,Layout.image]
    split <;> simp [afterEmit,u,writeOwner,hm,j]
  have fin : commitRow.fixedEval pub z = ⟨Function.update v.reg 18 (i+1),v.mem⟩ := by
    change (Code.binary .add 18 18 1).fixedEval pub
      (branch.fixedEval pub ((Code.store 30 21).fixedEval pub z)) = _
    rw [hu]
    change (Code.binary .add 18 18 1).fixedEval pub v = _
    simp only [Code.fixedEval,Code.evalNat,addressOp,idx',one']
  have safe : commitRow.fixedSafe w pub z := by
    change True ∧ branch.fixedSafe w pub ((Code.store 30 21).fixedEval pub z) ∧
      (Code.binary .add 18 18 1).fixedSafe w pub (branch.fixedEval pub ((Code.store 30 21).fixedEval pub z))
    rw [hu]
    refine ⟨trivial,sb,?_⟩
    change v.reg 18 + v.reg 1 < 2^w
    rw [idx',one']; have := room.calls; omega
  rw [fin]
  refine ⟨safe,ready_update l i j _ u gu.ready _ ?_ ?_ ?_,mv⟩
  · intro r rr h18 h19
    have h20 : r ≠ 20 := fun e => by subst r; exact (by decide : ¬ (20 : Reg).val < 20) rr
    exact (Function.update_of_ne h18 ..).trans (keep r h19 h20)
  · change Function.update v.reg (18 : Reg) (i+1) 18 = i+1
    simp
  · change Function.update v.reg (18 : Reg) (i+1) 19 = l.before original (i+1)
    rw [Function.update_of_ne (by decide : (19 : Reg) ≠ 18)]
    exact last

/-- One actual iteration writes the public owner and conditionally adds one typed task.
Only source addresses of the current cell need to agree with the original memory. -/
theorem body_step {w : ℕ} (l : Layout) (original : ℕ → ℕ) (room : l.Room original w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (i : ℕ) (hi : i < l.cells) (s : Bank w) (m : Memory w)
    (hr : l.Ready i (l.before original i) (.ofWords s m)) (hm : readings m = l.image original i) :
    BoundedRun pub mac body s m body.slots (fun z =>
      l.Ready (i+1) (l.before original (i+1)) z ∧ z.mem=l.image original (i+1)) := by
  let j := l.before original i
  let z := NatState.ofWords s m
  have hs : l.Reads original z.mem i := by
    intro a ha; change readings m a=original a
    rw [hm]; exact l.image_input original room hi.le hi ha
  have safe := gather_safe l original room (readings pub) i j z hi (l.before_le original i) hr hs
  have first := (gather.runFixed pub mac s m safe).mono le_rfl (fun out eqn => eqn ▸
    gather_eval l original (readings pub) i j z hr hs)
  apply first.seq
  rintro t mt ⟨hg,hmem⟩
  have h := commit_effect l original room (readings pub) i hi (.ofWords t mt) hg (hmem.trans hm)
  exact (commitRow.runFixed pub mac t mt h.1).mono le_rfl (fun out eqn => eqn ▸ h.2)

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACellControlEmit.lean
section

/-! # Emitting both sparse control tables in one ownership branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM Packing.Directory.ISA TypedTaskBuilder
open OAI.Computability.BorderVNP.RoutingISA.TypedTaskBuilder (pushEval pushSafe)

private def written (z : NatState) (a : ℕ) (rs : List Reg) : NatState :=
  ⟨Function.update z.reg 20 (a+rs.length),putNat z.mem a (rs.map z.reg)⟩

private theorem pushAt_run (pub : Arg → ℕ) (z : NatState) (w : ℕ) (stride base : Reg) (rs : List Reg)
    (one : z.reg 1=1) (hb : base ≠ 20) (hr : ∀ r ∈ rs, r ≠ 20)
    (fit : z.reg base+z.reg stride*z.reg 19+rs.length < 2^w) :
    let a := z.reg base+z.reg stride*z.reg 19
    (pushAt stride base rs).fixedSafe w pub z ∧ (pushAt stride base rs).fixedEval pub z=written z a rs := by
  intro a
  let g : Code := .block [.binary .mul 20 stride 19,.binary .add 20 base 20]
  let u : NatState := ⟨Function.update z.reg 20 a,z.mem⟩
  have first : g.fixedEval pub z=u := by
    simp (config := {decide:=true}) [g,Code.block,Code.fixedEval,Code.evalNat,addressOp,hb,u,a]
  have safe : g.fixedSafe w pub z := by
    simp (config := {decide:=true}) [g,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hb]
    omega
  change (g.fixedSafe w pub z ∧ (pushWords rs).fixedSafe w pub (g.fixedEval pub z)) ∧
    (pushWords rs).fixedEval pub (g.fixedEval pub z)=_
  rw [first]
  have h1 : u.reg 1=1 := by simp [u,one]
  have ptr : u.reg 20=a := by simp [u]
  have map : rs.map u.reg=rs.map z.reg := by apply List.map_congr_left; intro r h; exact Function.update_of_ne (hr r h) ..
  refine ⟨⟨safe,pushSafe rs pub u w h1 (by rwa [ptr])⟩,?_⟩
  rw [pushEval rs pub u a h1 ptr hr,map]
  simp only [written,u,Function.update_idem]

private abbrev rs6 : List Reg := [22,23,24,25,26,27]
private abbrev rs4 : List Reg := [28,29,30,31]

private def both (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : NatState :=
  let a := l.six+6*j
  let b := l.four+4*j
  ⟨Function.update (Function.update z.reg 20 (b+4)) 19 (j+1),
    putNat (putNat z.mem a (l.rowSix mem i)) b (l.rowFour i)⟩

/-- The native branch writes exactly the six and four public fields in their designated spans. -/
private theorem emit_exact (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (w i j : ℕ)
    (z : NatState) (h : l.Gathered mem i j z) (hj : j < l.cells) (fit : l.Room w) :
    emit.fixedSafe w pub z ∧ emit.fixedEval pub z=both l mem i j z := by
  let u := written z (l.six+6*j) rs6
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have jj : z.reg 19=j := h.ready 19 (by decide)
  have six : z.reg 17=l.six := h.ready 17 (by decide)
  have k6 : z.reg 4=6 := h.ready 4 (by decide)
  have x := pushAt_run pub z w 4 17 rs6 one (by decide) (by decide) (by
    rw [six,k6,jj]; change l.six+6*j+6 < 2^w; have := fit.result.2; omega)
  rw [six,k6,jj] at x
  have y4 : u.reg 3=4 := by simpa (config := {decide:=true}) [u,written,Layout.regValue] using h.ready 3 (by decide)
  have yb : u.reg 11=l.four := by simpa (config := {decide:=true}) [u,written,Layout.regValue] using h.ready 11 (by decide)
  have yj : u.reg 19=j := by simpa [u,written] using jj
  have y1 : u.reg 1=1 := by simpa [u,written] using one
  have y := pushAt_run pub u w 3 11 rs4 y1 (by decide) (by decide) (by
    rw [yb,y4,yj]; change l.four+4*j+4 < 2^w; have := fit.result.1; omega)
  rw [yb,y4,yj] at y
  let v := written u (l.four+4*j) rs4
  have finalJ : v.reg 19=j := by simpa [v,written] using yj
  have final1 : v.reg 1=1 := by simpa [v,written] using y1
  have map4 : rs4.map u.reg=l.rowFour i := by simpa (config := {decide:=true}) [rs4,u,written] using h.four
  let a := pushAt 4 17 rs6
  let b := pushAt 3 11 rs4
  change (a.fixedSafe w pub z ∧ b.fixedSafe w pub (a.fixedEval pub z) ∧
    (Code.binary .add 19 19 1).fixedSafe w pub (b.fixedEval pub (a.fixedEval pub z))) ∧
    (Code.binary .add 19 19 1).fixedEval pub (b.fixedEval pub (a.fixedEval pub z))=_
  have ax : a.fixedEval pub z=u := x.2
  have by' : b.fixedEval pub u=v := y.2
  rw [ax,by']
  refine ⟨⟨x.1,y.1,?_⟩,?_⟩
  · change v.reg 19+v.reg 1 < 2^w
    rw [finalJ,final1]; have := fit.result.1; omega
  · simp only [Code.fixedEval,Code.evalNat,addressOp,finalJ,final1]
    change NatState.mk (Function.update (Function.update u.reg 20 (l.four+4*j+rs4.length)) 19 (j+1))
      (putNat u.mem (l.four+4*j) (rs4.map u.reg)) = _
    rw [map4]
    simp only [both,u,written,h.six,Function.update_idem,rs4,List.length_cons,List.length_nil]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskSetup.lean
section

/-! # Native setup for the owned cell-task table scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM


private theorem controlEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (controlWord d f).fixedEval pub z = ⟨Function.update
      (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 61+f.val)) d
        (z.mem (z.reg 61+f.val)),z.mem⟩ := by
  simp (config := {decide:=true}) [controlWord,Code.block,Code.fixedEval,Code.evalNat,addressOp]

set_option maxHeartbeats 2000000 in
/-- Load the public directory and allocation headers without writing any shared word. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val = l.frame) (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready 0 0 z ∧ z.mem=readings m) := by
  have hpub : readings pub 0 = l.frame := hp
  obtain ⟨⟨ft,fm,fc,fn,fb,fo,fr,fh⟩,⟨h0,h1,h2,h3,h4,h5,h6,h7⟩⟩ := fields
  have fs (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by rw [hpub]; have := room.frame; omega)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,addressOpFits,addressOp,NatState.ofWords,hpub,ft,fm,fc,fn,fb,fo,fr,fh,
      h0,h1,h2,h3,h4,h5,h6,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 92),fs _ _ _ (by decide : (15 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (14 : Word 8).val ≤ 92),fs _ _ _ (by decide : (72 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (87 : Word 8).val ≤ 92),fs _ _ _ (by decide : (7 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (92 : Word 8).val ≤ 92),fs _ _ _ (by decide : (89 : Word 8).val ≤ 92),controlWord]
    have := room.frame
    have := room.control
    have := room.sorted
    have := room.offsets
    have hw : 0 < w := by by_contra! z; have := Nat.eq_zero_of_le_zero z; subst w; norm_num at *
    have hpow := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro r hr
    rcases r with ⟨r,hr'⟩
    change r < 20 at hr
    interval_cases r <;> simp (config := {decide:=true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,controlEval,NatState.ofWords,addressOp,Layout.regValue,hpub,ft,fm,fc,fn,fb,fo,fr,fh,h0,h1,h2,h3,h4,h5,h6,h7]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,controlEval,NatState.ofWords]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedTaskProgram.lean
section

/-! # End-to-end native execution of the typed cell-task producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed word-RAM table publishes the true compact local task count and every
global owner. Its work is bounded by a fixed number of ordinary ticks per public cell. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (hp : (pub 0).val=l.frame)
    (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    BoundedRun pub mac program s m (setup.slots+l.cells*(body.slots+1)+2)
      (fun z => z.mem=l.published (readings m)) := by
  let original := readings m
  let P := fun i (z : NatState) => l.Ready i (l.before original i) z ∧ z.mem=l.image original i
  have runSetup := (setup_run pub mac s m l hp fields room).mono le_rfl (Q := P 0) (fun _ h => h)
  have loop (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.whileLt 18 5 body) u mu (l.cells*(body.slots+1)+1) (P l.cells) := by
    apply run_counted_loop pub mac 18 5 body l.cells body.slots P _ _ 0 (Nat.zero_le _) u mu start
    · intro i z h
      exact ⟨h.1 18 (by decide),h.1 5 (by decide)⟩
    · intro i hi z mz h
      exact body_step l original room pub mac i hi z mz h.1 h.2
  have tail (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.seq (.whileLt 18 5 body) (.store 17 19)) u mu (l.cells*(body.slots+1)+1+1)
        (fun z => z.mem=l.published original) := by
    apply (loop u mu start).seq
    rintro v mv ⟨ready,eqmem⟩
    have addr : (.ofWords v mv : NatState).reg 17=l.frame+90 := ready 17 (by decide)
    have len : (.ofWords v mv : NatState).reg 19=l.before original l.cells := ready 19 (by decide)
    apply ((Code.store 17 19).runFixed pub mac v mv trivial).mono le_rfl
    rintro out rfl
    simp only [Code.fixedEval,addr,len,eqmem,Layout.published]
  exact (runSetup.seq tail).mono (by omega) (fun _ h => h)

/-- The machine produces a unique positive, deterministic trace with no private choices
while building the task table. -/
theorem native_program {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (hp : (pub 0).val=l.frame)
    (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    ∃ es t mt, Runs pub mac program s m es t mt ∧ readings mt=l.published (readings m) ∧
      traceCost es ≤ setup.slots+l.cells*(body.slots+1)+2 ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs=es ∧ bits=es.map TeamRAM.Event.choices) := by
  obtain ⟨es,t,mt,run,cost,output⟩ := program_run pub mac s m l hp fields room
  refine ⟨es,t,mt,run,output,cost,run.unsigned_events (by decide),?_⟩
  intro bits fs
  rw [Code.execute_iff_runs (by decide : program.withoutAccept=true)]
  constructor
  · rintro ⟨⟨u,mu,r⟩,hbits⟩
    obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) run
    exact ⟨rfl,hbits.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,run⟩,rfl⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportOrder.lean
section

/-! # The native report row order is the filtered list of global cell numbers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

variable (l : Layout) (mem : ℕ → ℕ)

/-- At each global cursor the compact rows already filled are exactly the
owned cells below that cursor, in increasing order. -/
theorem globalCell_prefix (c : ℕ) (hc : c ≤ l.cells) :
    (List.ofFn fun i : Fin (l.before mem c) => globalCell l mem i.val) =
      (List.range c).filter fun a => decide (l.owner mem a=l.team) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have before := ih (Nat.le_of_succ_le hc)
    rw [List.range_succ,List.filter_append]
    by_cases owned : l.owner mem c=l.team
    · have extend : l.before mem (c+1)=l.before mem c+1 := by simp only [Layout.before,ite_eq_left owned]
      simp only [extend,List.ofFn_succ',Fin.val_cast,Fin.val_castSucc,Fin.val_last,List.concat_eq_append]
      rw [before,global_at l mem hc owned]
      simp [owned]
    · simp [Layout.before,owned,before]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end
