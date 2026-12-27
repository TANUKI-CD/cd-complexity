-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.CellPacketDispatch
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import OAI.Computability.BorderVNP.PackedGridPaddingBudget

-- OAI/Computability/BorderVNP/CubePhysicalOperandLedger.lean
section

/-! # Native sparse operand subtotals on one fully assigned physical path

The unary operands read the reported use bits. A merged private cell checks its externally
supplied count words against its observed table IDs. Every routed cube vertex contributes
one ID from the actual cube table. Finite orderings retain the physical row order while
counting every routed source once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries DiagonalTallyMaterialize DiagonalTallyScatter
open scoped BigOperators Classical

/-- One reported unary bit and its three native address sources. -/
structure UseRead where
  /-- Address of the parameter coordinate. -/
  parameterAddr : ℕ
  /-- Address of the binary place. -/
  placeAddr : ℕ
  /-- Pointer to the bit-address list. -/
  referenceAddr : ℕ
  /-- Address of the delivered and checked use bit. -/
  bitAddr : ℕ
  /-- Value read at the checked use-bit address. -/
  bit : Bool

/-- Runtime addresses for the one-unit operand of a routed packet vertex. -/
structure PacketRead where
  /-- Address filled by the packet table lookup. -/
  idAddr : ℕ
  /-- Address of the constant zero word. -/
  zeroAddr : ℕ
  /-- Address of the reference to the constant-one bit. -/
  referenceAddr : ℕ
  /-- Address of the constant-one bit. -/
  oneAddr : ℕ

/-- A passing sparse cell and its ordered original-site observations. The bank, directory,
reported word addresses and per-site observation lists refer to this one private assignment. -/
structure CellRead (Site : Type*) (U : ℕ) where
  /-- Number of original sites in this physical cell. -/
  count : ℕ
  /-- Ordered site list from the public geometry. -/
  order : Fin count ≃ Site
  /-- Merged directory of boxes, physical wiring and reported count addresses. -/
  directory : CellSparse.Directory
  /-- Fully assigned private and incoming bit bank. -/
  bank : ℕ → Bool
  /-- A count is supplied for every genuine gadget ID. -/
  reportLength : directory.reportedCounts.length = U
  /-- One site's observations of signs and selected table IDs. -/
  observed : Site → List (Bool × Option ℕ)
  /-- The actual checker reads the ordered concatenation of the site observations. -/
  reads : directory.observations bank = some ((List.ofFn order).flatMap observed)
  /-- The actual signed assignment passes the cell checker. -/
  pass : directory.weight bank ≠ 0
  /-- Address of the zero word used by the count descriptors. -/
  zeroAddr : ℕ
  /-- Beginning of the address list for a gadget's count word. -/
  references : Fin U → ℕ

/-- The actual operand for the specified gadget's reported count. -/
def CellRead.operand {Site : Type*} {U : ℕ} (c : CellRead Site U) (H : ℕ) (g : Fin U) : Operand :=
  countOperand H c.zeroAddr (c.references g) c.directory c.bank (g.cast c.reportLength.symm)

/-- A passing private call makes the public operand equal the sum of its actual original
site ID frequencies, without consulting any of the associated field scalar values. -/
theorem CellRead.operand_pair {Site : Type*} [Fintype Site] {U : ℕ} (c : CellRead Site U)
    (H : ℕ) (g : Fin U) :
    (c.operand H g).pair = (H+g.val,∑ v : Site, ((c.observed v).filterMap Prod.snd).count g.val) := by
  have eq := CellSparse.merged_countOperand_pair c.directory c.bank (List.ofFn c.order) c.observed
    c.reads c.pass H c.zeroAddr (c.references g) (g.cast c.reportLength.symm)
  change _ = (H+g.val,_) at eq
  unfold operand
  rw [eq,List.map_ofFn,List.sum_ofFn]
  exact congrArg (Prod.mk (H+g.val)) (c.order.sum_comp (fun v => ((c.observed v).filterMap Prod.snd).count g.val))

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
variable (tags : N.Tables (Entry (Fin H) (Fin U))) (x : Ports bits)
variable (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
variable (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
variable (a : Path N cell n d blocks b h K s) (t : Fin T)

/-- The actual three chronological lists of owned sources on the currently chosen
minimizing coordinate. Any public ordering of the same rows is permitted. -/
structure Orders where
  /-- Number of owned unary occurrences. -/
  nUse : ℕ
  /-- Number of owned cells. -/
  nCell : ℕ
  /-- Number of owned packet vertices. -/
  nVertex : ℕ
  /-- Every original power slot processed by this team, once. -/
  uses : Fin nUse ≃ {i // routedPowerOwner tags words label team a i = t}
  /-- Every host cell processed by this team, once. -/
  cells : Fin nCell ≃ {c // pathCellOwner label team a c = t}
  /-- Every physical cube vertex processed by this team, once. -/
  vertices : Fin nVertex ≃ {v // pathOwner label team a (.inr v) = t}

variable (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Native operand list for this team's three actual source tables. Cell count fields
come directly from the private checker and packet offsets use their exact lookup IDs. -/
noncomputable def operands : List Operand :=
  (List.ofFn fun j => let i := (o.uses j).val
    let z := uses i
    unaryOperand z.parameterAddr z.placeAddr z.referenceAddr z.bitAddr i.2.1.val i.2.2.val z.bit) ++
  (List.ofFn fun j => List.ofFn fun g : Fin U => (cells (o.cells j).val).operand H g).flatten ++
  (List.ofFn fun j => let pv := (o.vertices j).val
    let z := packets pv
    packetOperand H z.idAddr z.zeroAddr z.referenceAddr z.oneAddr (pathPacketID pos a pv).val)

private theorem inc_sum (base coord : ℕ) (xs : List Operand) :
    incrementAt base (base+coord) (xs.map Operand.pair) =
      (xs.map (fun z => if z.pair.1 = coord then z.pair.2 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [incrementAt,ih]

omit [Fintype Cell] [DecidableEq Cell] in
/-- One physical descriptor is consumed per unary slot, per cell and gadget ID,
and per routed cube vertex. -/
theorem operands_length :
    (operands tags pos words label team a t o uses cells packets).length = o.nUse + o.nCell*U + o.nVertex := by
  simp [operands,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.add_assoc]

omit [Fintype Cell] in
/-- Every generated operand addresses one of the H parameter or U scalar coordinates. -/
theorem operands_coordinates (op : Operand)
    (hm : op ∈ operands tags pos words label team a t o uses cells packets) : op.pair.1 < H+U := by
  unfold operands at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      rw [unaryOperand_pair]
      exact ((o.uses i).val.2.1.isLt).trans_le (Nat.le_add_right ..)
    · obtain ⟨xs,hx,hy⟩ := List.mem_flatten.mp hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨g,rfl⟩ := List.mem_ofFn.mp hy
      rw [CellRead.operand_pair]
      exact Nat.add_lt_add_left g.isLt H
  · obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hm
    rw [packetOperand_pair]
    exact Nat.add_lt_add_left (pathPacketID pos a (o.vertices v).val).isLt H

/-- Actual descriptors may relocate bit addresses and order cell rows differently.
The resulting subtotal depends only on the permutation of their computed coordinate
and increment pairs, while the native execution uses the real descriptor order. -/
theorem increment_pair_perm {xs ys : List Operand} (perm : (xs.map Operand.pair).Perm (ys.map Operand.pair))
    (base c : ℕ) :
    incrementAt base (base+c) (xs.map Operand.pair) = incrementAt base (base+c) (ys.map Operand.pair) := by
  rw [inc_sum,inc_sum]
  simpa only [List.map_map,Function.comp_def] using
    (perm.map (fun z : ℕ × ℕ => if z.1 = c then z.2 else 0)).sum_eq

/-- Exact native subtotal of a physical team at every parameter or gadget coordinate.
The only value identifications concern original site observations and individually
checked use bits. -/
theorem increment_eq_row (base : ℕ) (j : Fin (H+U))
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    incrementAt base (base+j.val) ((operands tags pos words label team a t o uses cells packets).map Operand.pair) =
      physicalRow slot tags x pos words label team a t j := by
  rw [inc_sum]
  simp only [operands,List.map_append,List.sum_append,List.map_flatten,List.sum_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_def,unaryOperand_pair,packetOperand_pair,CellRead.operand_pair,siteID]
  refine Fin.addCases ?_ ?_ j
  · intro p
    simp only [Fin.val_castAdd,physicalRow,Fin.append_left]
    have beyond (g : Fin U) : H+g.val ≠ p.val := by omega
    simp only [ite_eq_right (beyond _),Finset.sum_const_zero,add_zero]
    rw [routedParameterRow,← o.uses.sum_comp (fun i => routedPower slot tags x words a i.val p)]
    apply Finset.sum_congr rfl
    intro i _
    simp [routedPower,slotPower,Finsupp.single_apply,Fin.ext_iff,useBit]
  · intro g
    simp only [Fin.val_natAdd,physicalRow,Fin.append_right]
    have earlier (p : Fin H) : p.val ≠ H+g.val := by omega
    simp only [ite_eq_right (earlier _),Finset.sum_const_zero,zero_add,Nat.add_right_inj,←Fin.ext_iff,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [pathTally_counts_eq_cells_packets,← o.cells.sum_comp (fun c => pathCellCounts slot tags x a c.val g),
      ← o.vertices.sum_comp (fun v => if pathPacketID pos a v.val = g then 1 else 0)]
    rfl

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalNativeTally.lean
section

/-! # The native allocated subtotal program serializes the physical path's monomial data

The native common prefix is expressed using current physical owners. After each local
row is checked, its column totals supply the original mathematical parameter powers and
gadget multiplicities at the exact little-endian addresses used by the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM
open DiagonalTallyMaterialize RoutingISA
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Actual RAM execution from the operand directory and physical broadcast. The low-to-high
word bits at the end are the totals of the physical path tally for this same assignment.
This remains valid when the selected gadget scalar is zero in the ambient field. -/
theorem allocate_path_tallies (arena : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state : Bank w) (mem : Memory w) (ptr : ℕ) (hT : arena.teams = T) (dim : arena.dim = H+U)
    (own : arena.team = t.val)
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    ∀ os : List Operand, (os.map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) →
    let rows := fun (i : Fin arena.teams) (j : Fin arena.dim) =>
      physicalRow slot tags x pos words label team a (Fin.cast hT i) (Fin.cast dim j)
    arena.seed pub mem ptr → arena.Fits w (pub 0).val → (pub 0).val+101 < 2^w →
    supplied mem arena.fresh ptr os →
    (∀ q, operandReads ptr os q → outsidePointers (pub 0).val q) →
    (∀ q, arena.raw≤q → q<arena.raw+(arena.teams*arena.dim)*arena.width → outsidePointers (pub 0).val q) →
    arena.count = o.nUse + o.nCell*U + o.nVertex →
    DiagonalTallyBits.WordsAt mem arena.raw (DiagonalTallyRAM.broadcast arena.width rows) →
    (∀ i c, rows i c < 2^arena.width) → (∀ c, ∑ i, rows i c < 2^w) →
    ∃ es z mz, Runs pub mac allocateAndEvaluate state mem es z mz ∧
      traceCost es ≤ allocateTallies.slots + arena.work w os ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c : Fin (H+U), ∀ j<w, mz ((arena.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro os perm rows seed fit dir ops sep raw count bits rowFit sumFit
  have localCounts (c : Fin arena.dim) : arena.localRow os c.val = rows ⟨arena.team,fit.team⟩ c := by
    have castTeam : Fin.cast hT ⟨arena.team,fit.team⟩ = t := Fin.ext own
    unfold rows
    rw [castTeam]
    exact (increment_pair_perm perm arena.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets arena.frame.localBase
        (Fin.cast dim c) useBit siteID)
  obtain ⟨es,z,mz,run,cost,good,result⟩ := allocateAndEvaluate_natural_runs arena pub mac state mem os ptr rows
    seed fit dir ops sep raw ((by simpa only [List.length_map] using perm.length_eq : os.length =
      (operands tags pos words label team a t o uses cells packets).length).trans
      ((operands_length tags pos words label team a t o uses cells packets).trans count.symm))
    (fun op hm => by
      obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
      rw [←eq,dim]
      exact operands_coordinates tags pos words label team a t o uses cells packets other ho)
    bits localCounts rowFit sumFit
  refine ⟨es,z,mz,run,cost,good,fun c j hj => ?_⟩
  have value := result (Fin.cast dim.symm c) j hj
  have eq : (∑ i, rows i (Fin.cast dim.symm c)) =
      ∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c := by
    change (∑ i, physicalRow slot tags x pos words label team a ((finCongr hT) i) (Fin.cast dim (Fin.cast dim.symm c))) = _
    rw [Fin.cast_cast,Fin.cast_eq_self,(finCongr hT).sum_comp (fun i => physicalRow slot tags x pos words label team a i c),
      sum_physicalRow]
  exact value.trans (congrArg (fun z : ℕ => word w (z.testBit j).toNat) eq)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalMergedCellRead.lean
section

/-! # Constructing a routed cell readout from its actual original site directories

A stable physical site order fixes the prefix used to relocate each local box ordinal.
The selected merged box is the same original table and therefore the same observation
at every copy. The resulting CellRead supplies the exact reported count operand used
by the native tally program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open CellSparse
variable {Site : Type*} {count U : ℕ}

/-- Offset of a site's first box in the stable merged list of all original tables. -/
def boxOffset (order : Fin count ≃ Site) (source : Site → Directory) (v : Site) : ℕ :=
  (((List.ofFn order).take (order.symm v).val).flatMap fun j => (source j).boxes).length

private theorem split_site (order : Fin count ≃ Site) (v : Site) :
    List.ofFn order = (List.ofFn order).take (order.symm v).val ++ v ::
      (List.ofFn order).drop ((order.symm v).val+1) := by
  let i := order.symm v
  have hi : i.val < (List.ofFn order).length := by rw [List.length_ofFn]; exact i.isLt
  calc
    _ = (List.ofFn order).take i.val ++ (List.ofFn order).drop i.val := (List.take_append_drop ..).symm
    _ = _ := by rw [List.drop_eq_getElem_cons hi,List.getElem_ofFn]; simp [i]

/-- Reading a relocated local box ordinal in the physical merged table gives the
source site's original factors, at their original address within the site's box list. -/
theorem boxOffset_lookup (order : Fin count ≃ Site) (source : Site → Directory) (v : Site)
    (k : ℕ) (hk : k < (source v).boxes.length) :
    ((List.ofFn order).flatMap fun j => (source j).boxes).getD (boxOffset order source v+k) [] =
      (source v).boxes.getD k [] := by
  let before := ((List.ofFn order).take (order.symm v).val).flatMap fun j => (source j).boxes
  let after := ((List.ofFn order).drop ((order.symm v).val+1)).flatMap fun j => (source j).boxes
  have eq : (List.ofFn order).flatMap (fun j => (source j).boxes) = before ++ (source v).boxes ++ after := by
    conv_lhs => rw [split_site order v,List.flatMap_append,List.flatMap_cons]
    exact List.append_assoc .. |>.symm
  change ((List.ofFn order).flatMap fun j => (source j).boxes).getD (before.length+k) [] = _
  rw [eq,List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getD_append _ _ _ _ hk]

/-- Merge the per-site source tables and rows with all ordinal relocations calculated
from their actual order. The reported count words occur only once per whole cell. -/
def mergedReadDirectory (order : Fin count ≃ Site) (source : Site → Directory)
    (reports : Fin U → List ℕ) : Directory :=
  Directory.mergeSites (List.ofFn order) (fun j => (source j).boxes)
    (fun j => (source j).records.map (Record.rebaseBox (boxOffset order source j))) (List.ofFn reports)

/-- Original site readbacks construct the complete physical cell readout directly.
There is no assumed merged count or assumed equality of local versus merged box IDs. -/
def CellRead.ofMerged (order : Fin count ≃ Site) (source : Site → Directory)
    (reports : Fin U → List ℕ) (bank : ℕ → Bool) (observed : Site → List (Bool × Option ℕ))
    (localFit : ∀ v, ∀ r ∈ (source v).records, r.BoxRefFits (source v).boxes.length)
    (reads : ∀ v, (source v).observations bank = some (observed v))
    (passing : (mergedReadDirectory order source reports).weight bank ≠ 0)
    (zeroAddr : ℕ) (references : Fin U → ℕ) : CellRead Site U where
  count := count
  order := order
  directory := mergedReadDirectory order source reports
  bank := bank
  reportLength := List.length_ofFn
  observed := observed
  reads := Directory.mergeSites_observations (List.ofFn order) source (boxOffset order source)
    (List.ofFn reports) bank observed (fun v _ => localFit v)
    (fun v _ => boxOffset_lookup order source v) (fun v _ => reads v)
  pass := passing
  zeroAddr := zeroAddr
  references := references

/-- If the original site's factor consists of the paid-site reads, their physical
gadget frequencies coincide with its complete tagged product for every numbered ID. -/
theorem paid_readback {Param : Type*} {m : ℕ} (selected : Fin m → Fin U) (g : Fin U) :
    ((List.ofFn fun i => (false,some (selected i).val)).filterMap Prod.snd).count g.val =
      (Diagonal.CellEntries.counters (∏ i, Diagonal.CellEntries.gadget (Param := Param) (selected i))).2 g :=
  Packing.PaidPhysical.observed_count selected ⟨Fin.val,Fin.val_injective⟩ g

/-- For a successful merged call, the integer sign is the product of the physical
site signs. In particular the positive checks and scalar-position reads of the tagged
grid and paid sites leave the passing assignment weight equal to one. -/
theorem CellRead.weight_one {Site : Type*} {U : ℕ} (c : CellRead Site U)
    (positive : ∀ v, ((c.observed v).map Prod.fst).foldl Bool.xor false = false) :
    c.directory.weight c.bank = 1 := by
  have merged (sites : List Site) : ((sites.flatMap c.observed).map Prod.fst).foldl Bool.xor false = false := by
    induction sites with
    | nil => rfl
    | cons v vs ih => simp [List.flatMap_cons,positive,ih]
  have nonzero := c.pass
  unfold Directory.weight at nonzero ⊢
  rw [c.reads] at nonzero ⊢
  simp only [merged, Bool.false_eq_true, ite_false] at nonzero ⊢
  split <;> simp_all

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCellProduct.lean
section

/-! # Reindexing the native owned-cell products over all private assignments

On each team the actual address test decides which directory rows are called.
With a faithful ordinal for the cells and the common ownership data, multiplying
these row products visits each cell once. Expanding its checked signed private
sum then enumerates one complete assignment of all the cell-local wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM CompactMachine CellMacro CellSparse
open scoped BigOperators Classical

variable {w : ℕ} {Cell : Type*} [Fintype Cell]

private theorem prod_filter {A R : Type*} [CommMonoid R] (p : A → Bool) (f : A → R) (xs : List A) :
    ((xs.filter p).map f).prod = (xs.map fun i => if p i then f i else 1).prod := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : p i <;> simp [h,ih]

/-- The true native owned-row product can be read in any finite naming of the same cells.
The unowned rows are inspected but contribute the multiplicative unit. -/
theorem Frame.ownedRows_product (f : Frame) (m : Memory w) (order : Fin f.count ≃ Cell)
    (value : ℕ → ℤ) (owner : Cell → ℕ) (amount : Cell → ℤ)
    (ownerAt : ∀ i : Fin f.count, (m (f.address i.val)).val = owner (order i))
    (valueAt : ∀ i : Fin f.count, owner (order i) = f.team → value i.val = amount (order i)) :
    ((f.ownedRows m 0 f.count).map value).prod = ∏ c, if owner c = f.team then amount c else 1 := by
  rw [ownedRows,prod_filter]
  have rangeEq : List.range' 0 f.count = List.ofFn (fun i : Fin f.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [rangeEq,List.map_ofFn,List.prod_ofFn,←order.prod_comp (fun c => if owner c = f.team then amount c else 1)]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_def,decide_eq_true_eq,ownerAt]
  split <;> first | rfl | exact valueAt _ ‹_›

/-- Multiplying the true row products on all teams gives precisely one factor for
each global cell. An unowned row can have arbitrary contents on that team. -/
theorem all_ownedRows_product {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∏ c, (cells c).weight := by
  have row (t : Fin T) := (frames t).ownedRows_product (mem t) (order t) (fun i => (rows t i).weight)
    (fun c => (owner c).val) (fun c => (cells c).weight) (ownerAt t)
    (fun i eq => congrArg CellInput.weight (cellAt t i (Fin.ext (eq.trans (teamAt t)))))
  simp_rw [row,teamAt,←Fin.ext_iff]
  rw [Finset.prod_comm]
  simp

/-- The product of native cell call weights expands into one sum over all independent
private bit assignments. Each directory reads exactly those bits followed by its fixed
external data. -/
theorem all_ownedRows_private_sum {T : ℕ} (frames : Fin T → Frame) (mem : Fin T → Memory w)
    (order : ∀ t, Fin (frames t).count ≃ Cell) (owner : Cell → Fin T)
    (rows : Fin T → ℕ → CellInput) (cells : Cell → CellInput)
    (teamAt : ∀ t, (frames t).team = t.val)
    (ownerAt : ∀ t (i : Fin (frames t).count), ((mem t) ((frames t).address i.val)).val = (owner (order t i)).val)
    (cellAt : ∀ t (i : Fin (frames t).count), owner (order t i) = t → rows t i.val = cells (order t i)) :
    (∏ t : Fin T, (((frames t).ownedRows (mem t) 0 (frames t).count).map fun i => (rows t i).weight).prod) =
      ∑ z : (c : Cell) → Fin (cells c).privateWires → Bool,
        ∏ c, (cells c).directory.weight (lookup (List.ofFn (z c) ++ (cells c).external)) := by
  rw [all_ownedRows_product frames mem order owner rows cells teamAt ownerAt cellAt]
  simp only [CellInput.weight,Finset.prod_univ_sum,Fintype.piFinset_univ]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointCellProducts.lean
section

/-! # Expansion of the actual per-team preparations and owned sparse cell sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO}
    {Prefix : Fin teams → Type} [∀ u, Fintype (Prefix u)]
    (pub : Fin teams → Arg → Word w) (mem : ∀ u, Prefix u → Memory w)
    (rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a))

/-- Physical cell IDs for one tuple of completed preparations. Each team
sees its actual directory and executes exactly the rows of its own group. -/
structure JoinedCells (a : ∀ u, Prefix u) where
  /-- The cell names of this profile's attained network. -/
  Cell : Type
  [finite : Fintype Cell]
  /-- Native row enumeration at each team. -/
  order : ∀ u, Fin (Frame.ofMemory (pub u) (mem u (a u))).count ≃ Cell
  /-- Chosen owner of each cell, after the true selector-length declaration. -/
  owner : Cell → Fin teams
  /-- Exact sparse private cell input at its owning team. -/
  cells : Cell → CellInput
  /-- The stored team number equals the running team. -/
  teamAt : ∀ u, (Frame.ofMemory (pub u) (mem u (a u))).team = u.val
  /-- The native ownership test sees the actual group owner's number. -/
  ownerAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    (mem u (a u) ((Frame.ofMemory (pub u) (mem u (a u))).address i.val)).val = (owner (order u i)).val
  /-- The physically supplied generated input on each owned row is this cell's input. -/
  cellAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    owner (order u i) = u → (rows u (a u)).cell i.val = cells (order u i)

attribute [instance] JoinedCells.finite

section

variable {pub mem rows}

/-- The actual guessed interior bit vectors in every cell of this prepared
profile, in the order consumed by its generated sparse statement. -/
abbrev JoinedCells.Private {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a) :=
  (c : J.Cell) → Fin (J.cells c).privateWires → Bool

/-- Signed output of the private cell programs on those precise guessed
bits followed by the true external argument wires. -/
noncomputable def JoinedCells.privateWeight {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a)
    (z : J.Private) : ℤ :=
  ∏ c, (J.cells c).directory.weight (CellSparse.lookup (List.ofFn (z c) ++ (J.cells c).external))

end

/-- All true preparation rows and their private cell inputs can be summed
globally before evaluating the tally continuation. Each cell contributes
once regardless of the number of teams and of its current public owner. -/
theorem joint_private_sum (state : ∀ u, Prefix u → ℤ) (reader : ∀ u, Prefix u → ℤ)
    (joint : ∀ a : ∀ u, Prefix u, JoinedCells pub mem rows a) :
    (∏ u : Fin teams, ∑ a : Prefix u, state u a * ((rows u a).product * reader u a)) =
    ∑ a : ∀ u, Prefix u, ∑ z : (joint a).Private,
      (∏ u, state u (a u)) * (joint a).privateWeight z * (∏ u, reader u (a u)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro a _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  let J := joint a
  have cell := all_ownedRows_private_sum (fun u => Frame.ofMemory (pub u) (mem u (a u)))
    (fun u => mem u (a u)) J.order J.owner (fun u => (rows u (a u)).cell) J.cells J.teamAt J.ownerAt J.cellAt
  change _ * ((∏ u, (rows u (a u)).product) * _) = _
  change (∏ u, (rows u (a u)).product) = ∑ z : J.Private, J.privateWeight z at cell
  rw [cell,← mul_assoc,Finset.mul_sum,Finset.sum_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalNativeClaims.lean
section

/-! # A common subtotal broadcast is forced by the actual allocated native team paths

The data conditions describe the RAM before allocation. Every returning native path reads
the words and claims of that original memory. Once the physical team rows have passed,
there is only one possible common subtotal broadcast; the post-call continuation uses the
same event trace and final state as the actual allocated tally instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand supplied)
open private force_field from OAI.Computability.BorderVNP.PackedDirectoryLoop

variable {w : ℕ}

/-- Data in the genuine pre-allocation memory used by the compiled subtotal allocator. -/
structure AllocationInput (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- The real source counts, width, team and allocation base. -/
  seed : a.seed pub m p
  /-- Actual arithmetic and scratch bounds. -/
  fit : a.Fits w (pub 0).val
  /-- The extended-frame fields are addressable. -/
  frameFit : (pub 0).val+101 < 2^w
  /-- Every descriptor has its actual stored coordinate, place and digit words. -/
  operands : supplied m a.fresh p os
  /-- The allocation does not overwrite any operand-source word. -/
  operandsDisjoint : ∀ q, operandReads p os q → outsidePointers (pub 0).val q
  /-- All common-broadcast source bits are preserved by allocation. -/
  broadcastDisjoint : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q
  /-- The physical descriptor count matches its list. -/
  count : os.length = a.count
  /-- Each coordinate is in the tally array. -/
  coords : ∀ o∈os, o.pair.1 < a.dim
  /-- All local integer increments fit the machine words. -/
  sums : ∀ c<a.dim, a.localRow os c < 2^w
  /-- The common fields are actual words of the allocated input tape. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- There is one field for every team and coordinate. -/
  number : xs.length = a.teams*a.dim
  /-- Each broadcast field has the chosen bit width. -/
  lengths : ∀ bs∈xs, bs.length = a.width

/-- Converse for the entire allocator followed by its true tally evaluator. This
forces the caller's row even when the common broadcast is an arbitrary guess. -/
theorem allocateAndEvaluate_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac allocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, word w (a.localRow os c) = claimWord a.frame xs a.team c := by
  obtain ⟨bs,u,mu,first,_,image,dir,out,ptr⟩ := allocateTallies_runs a pub mac s m p h.seed h.fit h.frameFit
  obtain ⟨v,mv,_,_,_,alloc,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,eqm⟩ := alloc.unique_of_deterministic (by decide) first
  subst v
  subst mv
  exact evaluateTallies_sound a pub mac u mu os xs p
    (a.source_after_allocation pub m mu os xs p h.fit image dir out ptr h.operands h.operandsDisjoint
      h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths) tail

/-- A shared guess accepted by every actual allocator and subtotal program is exactly
the canonical encoding of their physical natural rows, bit for bit. -/
theorem broadcast_of_allocated_runs {R d width : ℕ} (rows : Fin R → Fin d → ℕ)
    (xs : List (List Bool)) (length : xs.length = R*d) (sizes : ∀ bs∈xs, bs.length = width)
    (widthFit : width ≤ w) (rowFit : ∀ i c, rows i c < 2^width) (arenas : Fin R → Arena)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8) (state : Fin R → Bank w)
    (mem : Fin R → Memory w) (os : Fin R → List Operand) (ptr : Fin R → ℕ)
    (dim : ∀ i, (arenas i).dim = d) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, AllocationInput (arenas i) (pub i) (mem i) (os i) xs (ptr i))
    (actual : ∀ i (c : Fin d), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) allocateAndEvaluate (state i) (mem i) es t mt) :
    xs = broadcast width rows := by
  apply force_field rows widthFit rowFit xs length sizes
  intro i j
  obtain ⟨es,t,mt,run⟩ := returns i
  have h := allocateAndEvaluate_sound (arenas i) (pub i) (mac i) (state i) (mem i) (os i) xs
    (ptr i) (source i) run j.val (j.isLt.trans_eq (dim i).symm)
  rw [team i,claimWord_fieldWord _ (dim i) xs i j,actual] at h
  exact h.symm

/-- The allocator, materializer, clear and subtotal completion are exactly the same
chronological instructions as the native evaluator's post-call continuation. -/
theorem allocateAndEvaluate_iff_finish {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} :
    Runs pub mac allocateAndEvaluate s m es t mt ↔
      Runs pub mac (Evaluator.finishExpansion (.seq allocateTallies prepareTallies)) s m es t mt := by
  constructor
  · intro r
    obtain ⟨_,_,xs,_,rfl,first,tail⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,ys,zs,rfl,second,last⟩ := Runs.seq_iff.mp tail
    simpa only [Evaluator.finishExpansion,List.append_assoc] using (first.seq second).seq last
  · intro r
    obtain ⟨_,_,_,zs,rfl,both,last⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,xs,ys,rfl,first,second⟩ := Runs.seq_iff.mp both
    simpa only [allocateAndEvaluate,evaluateTallies,List.append_assoc] using first.seq (second.seq last)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalCellOperandOrder.lean
section

/-! # The actual descriptor order of a processor's tally scanner

The writer emits each owned cell's reported counts before that cell's unary
positions, then emits its routed cube lookups. Moving the unary rows to the
front for the mathematical sum preserves the multiset of coordinate and value
pairs, even when many copies report the same parameter or a zero increment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.TapeWord DiagonalTallyMaterialize

/-- The actual source parameter, exponent and use bit of one marked copy. -/
def ReportBundle.usePair (b : ReportBundle) (i : Fin b.useCount) : ℕ × ℕ :=
  ((b.source i).parameter,if b.uses i then 2^(b.source i).place else 0)

/-- The true ordered sequence of binary increments for all marked copies in a cell. -/
def ReportCell.usePairs {l : ReportLayout} (c : ReportCell l) : List (ℕ × ℕ) :=
  c.bundles.flatMap fun b => List.ofFn b.usePair

/-- The checked little-endian gadget count fields of the same cell. -/
def ReportCell.countPairs {l : ReportLayout} (c : ReportCell l) : List (ℕ × ℕ) :=
  List.ofFn fun g : Fin l.gadgets => (l.parameters+g.val,value (List.ofFn (c.counts g)))

/-- Indirect RAM pointers, which advance separately at each bundle, give the designated
binary increment for each actual chronological report. -/
theorem bundleOperands_pairs (bs : List ReportBundle) (q : ReportCursor) (a : ℕ) :
    (bundleOperands bs q a).map Operand.pair = bs.flatMap (fun b => List.ofFn b.usePair) := by
  induction bs generalizing q a with
  | nil => rfl
  | cons b bs ih =>
    simp only [bundleOperands,List.map_append,List.map_ofFn,List.flatMap_cons,ih]
    exact congrArg (· ++ _) (congrArg List.ofFn (funext fun i =>
      unaryOperand_pair _ _ _ _ _ _ (b.uses i)))

/-- Every count operand uses its physical absolute source addresses and decodes the
same little-endian bits the private directory checked. -/
theorem ReportCell.operand_pairs {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.operands q).map Operand.pair = c.countPairs ++ c.usePairs := by
  rw [ReportCell.operands,List.map_append,List.map_ofFn,bundleOperands_pairs]
  exact congrArg (· ++ _) (congrArg List.ofFn (funext fun g => (c.countFrame q).count_pair g (c.counts g)))

/-- Reorder the emitted absolute-address descriptors of all owned cells, preserving
every repeated pair. The native writer itself still traverses the cells in order. -/
theorem cellOperands_pairs_perm {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    ((cellOperands cs q).map Operand.pair).Perm
      (cs.flatMap ReportCell.usePairs ++ cs.flatMap ReportCell.countPairs) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    rw [cellOperands,List.map_append,ReportCell.operand_pairs]
    simp only [List.flatMap_cons,List.append_assoc]
    let swap : (c.countPairs ++ (c.usePairs ++ cs.flatMap ReportCell.usePairs)).Perm
        ((c.usePairs ++ cs.flatMap ReportCell.usePairs) ++ c.countPairs) := List.perm_append_comm
    have moved := swap.append_right (cs.flatMap ReportCell.countPairs)
    apply (List.Perm.append_left _ (List.Perm.append_left _ (ih (c.after q)))).trans
    simpa only [List.append_assoc] using moved

variable {l : ReportLayout} {Site : Type*} [Fintype Site]
    (c : ReportCell l) (cell : Cube.Physical.NativeLedger.CellRead Site l.gadgets)
    (fields : cell.directory.reportedCounts = countFields (c.privateWires+c.supplied) l.gadgets l.countWidth)
    (source : ∀ g j, c.counts g j = cell.bank (c.privateWires+c.supplied+g.val*l.countWidth+j.val))

include source fields in
/-- The physical scanner's absolute-address count row agrees with the relative private
directory's reported field, and therefore with the sum of this cell's original site IDs. -/
theorem countPair_siteSum (g : Fin l.gadgets) (q : ReportCursor) :
    ((c.countFrame q).countRow g (c.counts g)).pair =
      (l.parameters+g.val,∑ v : Site, ((cell.observed v).filterMap Prod.snd).count g.val) := by
  have valid : CellSparse.countsValid cell.bank cell.directory.reportedCounts
      ((List.ofFn cell.order).flatMap cell.observed) := by
    by_contra hn
    apply cell.pass
    simp [CellSparse.Directory.weight,cell.reads,hn]
  rw [show c.counts g = fun j => cell.bank (c.privateWires+c.supplied+g.val*l.countWidth+j.val)
    from funext (source g)]
  refine ((c.countFrame q).count_pair_checked g _ cell.bank cell.directory fields _ valid).trans ?_
  rw [CellSparse.count_site_ids,List.map_ofFn,List.sum_ofFn]
  exact congrArg (Prod.mk _) (cell.order.sum_comp (fun v => ((cell.observed v).filterMap Prod.snd).count g.val))

/-- Source ordinal of a physical unary report, distinguishing cells, bundle occurrences,
and every original position/copy pair even when the stored values agree. -/
abbrev UseOccurrence {l : ReportLayout} (cs : List (ReportCell l)) :=
  (i : Fin cs.length) × (j : Fin cs[i].bundles.length) × Fin cs[i].bundles[j].useCount

/-- The parameter and binary increment read at this genuine report position. -/
def occurrencePair {l : ReportLayout} (cs : List (ReportCell l)) (u : UseOccurrence cs) : ℕ × ℕ :=
  cs[u.1].bundles[u.2.1].usePair u.2.2

private theorem count_flatMap {α β : Type*} [BEq β] (xs : List α) (f : α → List β) (p : β) :
    (xs.flatMap f).count p = ∑ i : Fin xs.length, (f xs[i]).count p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (List.flatMap f (x::xs)).count p = ∑ i : Fin (xs.length+1), (f (x::xs)[i]).count p
    rw [List.flatMap_cons,List.count_append,Fin.sum_univ_succ,ih]
    rfl

private theorem count_ofFn {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] {n : ℕ} (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.count_cons,ih]
    simp only [beq_iff_eq]
    by_cases h : f 0 = x
    · rw [h]; simp only [ite_true]; omega
    · simp only [h,ite_false,Nat.add_zero,Nat.zero_add]

/-- Exact resource charge of the physical sparse report stream. -/
theorem occurrence_card {l : ReportLayout} (cs : List (ReportCell l)) :
    Fintype.card (UseOccurrence cs) = ∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length,
      cs[i].bundles[j].useCount := by
  simp only [UseOccurrence,Fintype.card_sigma,Fintype.card_fin]

/-- Moving actual report rows to any enumeration of their original power slots preserves
the exact coordinate/value pairs, including repeated and rejected-bit contributions. -/
theorem usePairs_perm {l : ReportLayout} {Slots : Type*} [Fintype Slots] {n : ℕ}
    (cs : List (ReportCell l)) (source : UseOccurrence cs ≃ Slots)
    (order : Fin n ≃ Slots) (read : Slots → ℕ × ℕ)
    (aligned : ∀ u, occurrencePair cs u = read (source u)) :
    (cs.flatMap ReportCell.usePairs).Perm (List.ofFn fun j => read (order j)) := by
  apply List.perm_iff_count.mpr
  intro p
  let term (u : Slots) : ℕ := if read u = p then 1 else 0
  have natural : (cs.flatMap ReportCell.usePairs).count p =
      ∑ u : UseOccurrence cs, if occurrencePair cs u = p then 1 else 0 := by
    simp only [count_flatMap,ReportCell.usePairs,count_ofFn,UseOccurrence,Fintype.sum_sigma,occurrencePair]
    congr 1
  rw [natural,count_ofFn]
  simp_rw [aligned]
  exact (source.sum_comp term).trans (order.sum_comp term).symm

/-- The same incidence identification gives a uniform upper bound on the number of
actual unary descriptor writes, without scanning every parameter at every cell. -/
theorem useCount_le {l : ReportLayout} {Slots : Type*} [Fintype Slots]
    (cs : List (ReportCell l)) (source : UseOccurrence cs ↪ Slots) :
    (∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) ≤ Fintype.card Slots :=
  (occurrence_card cs).symm.le.trans (Fintype.card_le_of_injective _ source.injective)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalAlignedClaims.lean
section

/-! # Common tally claims at the length-only native output address

The runtime descriptor count determines the beginning of the temporary records.
The machine aligns frame word 34 there before running its real allocator. Every
accepting trace therefore checks the same original operand words and forces the
same global broadcast at the length-only entry query address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand supplied)
open private force_field from OAI.Computability.BorderVNP.PackedDirectoryLoop
open private supplied_unchanged from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

variable {w : ℕ}

/-- Data in the genuine pre-allocation memory used by the compiled subtotal allocator. -/
structure AlignedAllocationInput (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- The real source counts, width, team and allocation base. -/
  seed : a.alignedSeed pub m p
  /-- Actual arithmetic and scratch bounds. -/
  fit : a.Fits w (pub 0).val
  /-- The extended-frame fields are addressable. -/
  frameFit : (pub 0).val+101 < 2^w
  /-- Every descriptor has its actual stored coordinate, place and digit words. -/
  operands : supplied m a.fresh p os
  /-- The allocation does not overwrite any operand-source word. -/
  operandsDisjoint : ∀ q, operandReads p os q → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34
  /-- All common-broadcast source bits are preserved by allocation. -/
  broadcastDisjoint : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34
  /-- The physical descriptor count matches its list. -/
  count : os.length = a.count
  /-- Each coordinate is in the tally array. -/
  coords : ∀ o∈os, o.pair.1 < a.dim
  /-- All local integer increments fit the machine words. -/
  sums : ∀ c<a.dim, a.localRow os c < 2^w
  /-- The common fields are actual words of the allocated input tape. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- There is one field for every team and coordinate. -/
  number : xs.length = a.teams*a.dim
  /-- Each broadcast field has the chosen bit width. -/
  lengths : ∀ bs∈xs, bs.length = a.width

/-- The actual single-pointer write converts all the supplied pre-alignment evidence
into the ordinary allocator's input conditions on its genuine new memory. -/
theorem AlignedAllocationInput.after_align {a : Arena} {pub : Arg → Word w} {m mu : Memory w}
    {os : List Operand} {xs : List (List Bool)} {p : ℕ} (h : AlignedAllocationInput a pub m os xs p)
    (image : readings mu = Function.update (readings m) ((pub 0).val+34) a.fresh) :
    AllocationInput a pub mu os xs p := by
  have keep (j : ℕ) (hj : j ≠ (pub 0).val+34) : mu j = m j := by
    apply Fin.ext
    change readings mu j = readings m j
    rw [image,Function.update_of_ne hj]
  refine ⟨a.seed_after_align pub m mu p h.seed image,h.fit,h.frameFit,?_,
    fun j hj => (h.operandsDisjoint j hj).1,fun j h₁ h₂ => (h.broadcastDisjoint j h₁ h₂).1,
    h.count,h.coords,h.sums,?_,h.number,h.lengths⟩
  · exact supplied_unchanged m mu p a.fresh os h.operands (fun j hj => keep j (h.operandsDisjoint j hj).2)
  · apply DiagonalTallyBits.words_congr m mu a.raw a.width xs h.raw h.lengths
    intro j hlo hhi
    rw [h.number] at hhi
    exact keep j (h.broadcastDisjoint j hlo hhi).2

/-- Every accepting aligned native path checks the row of the actual team's natural
increments. The temporary record pointer comes from this path's true operand count. -/
theorem alignedAllocateAndEvaluate_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, word w (a.localRow os c) = claimWord a.frame xs a.team c := by
  have room : (pub 0).val+35 < 2^w := (Nat.add_lt_add_left (by decide : 35<101) _).trans h.frameFit
  obtain ⟨_,u,mu,first,_,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1 room
    (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  obtain ⟨v,mv,_,_,_,align,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,eqm⟩ := align.unique_of_deterministic (by decide) first
  subst v
  subst mv
  exact allocateAndEvaluate_sound a pub mac u mu os xs p (h.after_align image) tail

/-- A shared guess accepted by every actual allocator and subtotal program is exactly
the canonical encoding of their physical natural rows, bit for bit. -/
theorem broadcast_of_aligned_runs {R d width : ℕ} (rows : Fin R → Fin d → ℕ)
    (xs : List (List Bool)) (length : xs.length = R*d) (sizes : ∀ bs∈xs, bs.length = width)
    (widthFit : width ≤ w) (rowFit : ∀ i c, rows i c < 2^width) (arenas : Fin R → Arena)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8) (state : Fin R → Bank w)
    (mem : Fin R → Memory w) (os : Fin R → List Operand) (ptr : Fin R → ℕ)
    (dim : ∀ i, (arenas i).dim = d) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, AlignedAllocationInput (arenas i) (pub i) (mem i) (os i) xs (ptr i))
    (actual : ∀ i (c : Fin d), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) alignedAllocateAndEvaluate (state i) (mem i) es t mt) :
    xs = broadcast width rows := by
  apply force_field rows widthFit rowFit xs length sizes
  intro i j
  obtain ⟨es,t,mt,run⟩ := returns i
  have h := alignedAllocateAndEvaluate_sound (arenas i) (pub i) (mac i) (state i) (mem i) (os i) xs
    (ptr i) (source i) run j.val (j.isLt.trans_eq (dim i).symm)
  rw [team i,claimWord_fieldWord _ (dim i) xs i j,actual] at h
  exact h.symm

/-- Aligned evaluation and the actual native finish expansion preserve the entire chronological
event tape and final state, including the preliminary frame-pointer update. -/
theorem alignedAllocateAndEvaluate_iff_finish {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} :
    Runs pub mac alignedAllocateAndEvaluate s m es t mt ↔
      Runs pub mac (Evaluator.finishExpansion (.seq alignTallies (.seq allocateTallies prepareTallies))) s m es t mt := by
  constructor
  · intro r
    obtain ⟨_,_,first,_,rfl,align,other⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,middle,last,rfl,prepare,done⟩ := Runs.seq_iff.mp (allocateAndEvaluate_iff_finish.mp other)
    simpa only [Evaluator.finishExpansion,List.append_assoc] using (align.seq prepare).seq done
  · intro r
    obtain ⟨_,_,_,last,rfl,both,done⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,first,middle,rfl,align,prepare⟩ := Runs.seq_iff.mp both
    simpa only [alignedAllocateAndEvaluate,List.append_assoc] using align.seq
      (allocateAndEvaluate_iff_finish.mpr (prepare.seq done))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalAlignedTally.lean
section

/-! # The length-aligned native subtotal program serializes the physical path's monomial data

The native common prefix is expressed using current physical owners. After each local
row is checked, its column totals supply the original mathematical parameter powers and
gadget multiplicities at the exact little-endian addresses used by the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM
open DiagonalTallyMaterialize RoutingISA
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- Actual aligned RAM execution from the operand directory and physical broadcast. The low-to-high
word bits at the end are the totals of the physical path tally for this same assignment.
This remains valid when the selected gadget scalar is zero in the ambient field. -/
theorem aligned_path_tallies (arena : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state : Bank w) (mem : Memory w) (ptr : ℕ) (hT : arena.teams = T) (dim : arena.dim = H+U)
    (own : arena.team = t.val)
    (useBit : ∀ i, (uses i).bit = words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v = c}) g,
      (((cells c).observed v).filterMap Prod.snd).count g.val =
        (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g) :
    ∀ os : List Operand, (os.map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) →
    let rows := fun (i : Fin arena.teams) (j : Fin arena.dim) =>
      physicalRow slot tags x pos words label team a (Fin.cast hT i) (Fin.cast dim j)
    arena.alignedSeed pub mem ptr → arena.Fits w (pub 0).val → (pub 0).val+101 < 2^w →
    supplied mem arena.fresh ptr os →
    (∀ q, operandReads ptr os q → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34) →
    (∀ q, arena.raw≤q → q<arena.raw+(arena.teams*arena.dim)*arena.width → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34) →
    arena.count = o.nUse + o.nCell*U + o.nVertex →
    DiagonalTallyBits.WordsAt mem arena.raw (DiagonalTallyRAM.broadcast arena.width rows) →
    (∀ i c, rows i c < 2^arena.width) → (∀ c, ∑ i, rows i c < 2^w) →
    ∃ es z mz, Runs pub mac alignedAllocateAndEvaluate state mem es z mz ∧
      traceCost es ≤ alignTallies.slots+allocateTallies.slots + arena.work w os ∧
      (∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0) ∧
      ∀ c : Fin (H+U), ∀ j<w, mz ((arena.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro os perm rows seed fit dir ops sep raw count bits rowFit sumFit
  have localCounts (c : Fin arena.dim) : arena.localRow os c.val = rows ⟨arena.team,fit.team⟩ c := by
    have castTeam : Fin.cast hT ⟨arena.team,fit.team⟩ = t := Fin.ext own
    unfold rows
    rw [castTeam]
    exact (increment_pair_perm perm arena.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets arena.frame.localBase
        (Fin.cast dim c) useBit siteID)
  obtain ⟨es,z,mz,run,cost,good,result⟩ := alignedAllocateAndEvaluate_natural_runs arena pub mac state mem os ptr rows
    seed fit dir ops sep raw ((by simpa only [List.length_map] using perm.length_eq : os.length =
      (operands tags pos words label team a t o uses cells packets).length).trans
      ((operands_length tags pos words label team a t o uses cells packets).trans count.symm))
    (fun op hm => by
      obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
      rw [←eq,dim]
      exact operands_coordinates tags pos words label team a t o uses cells packets other ho)
    bits localCounts rowFit sumFit
  refine ⟨es,z,mz,run,cost,good,fun c j hj => ?_⟩
  have value := result (Fin.cast dim.symm c) j hj
  have eq : (∑ i, rows i (Fin.cast dim.symm c)) =
      ∑ i : Fin T, tallyRow (pathTally slot tags x pos words label team a) i c := by
    change (∑ i, physicalRow slot tags x pos words label team a ((finCongr hT) i) (Fin.cast dim (Fin.cast dim.symm c))) = _
    rw [Fin.cast_cast,Fin.cast_eq_self,(finCongr hT).sum_comp (fun i => physicalRow slot tags x pos words label team a i c),
      sum_physicalRow]
  exact value.trans (congrArg (fun z : ℕ => word w (z.testBit j).toNat) eq)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalReportLedger.lean
section

/-! # The complete emitted report and cube descriptor list has the physical path tally

A private cell checks its own reported digit addresses while the scanner uses
absolute RAM addresses. The two operands are compared only by their coordinate
and natural value. The proof also permits repeated, equal cube IDs and zero
unary increments at different true report positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries DiagonalTallyMaterialize DiagonalTallyCellReports
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets)))
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)

/-- The actual compact team-cell enumeration used by its native report writer. -/
noncomputable abbrev teamReports := List.ofFn fun j => reports (o.cells j).val

omit [DecidableEq Cell] [Fintype Cell] in
/-- Every checked physical count row has the same arithmetic content as the
relative digit words of the merged private checker. -/
theorem reportCountPairs (c : Cell)
    (fields : (cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (data : ∀ g j, (reports c).counts g j =
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (q : ReportCursor) :
    (reports c).countPairs = List.ofFn fun g => ((cells c).operand l.parameters g).pair := by
  apply congrArg List.ofFn
  funext g
  let f := (reports c).countFrame q
  exact (f.count_pair g ((reports c).counts g)).symm.trans
    ((countPair_siteSum (reports c) (cells c) fields data g q).trans ((cells c).operand_pair l.parameters g).symm)

omit [Fintype Cell] [DecidableEq Cell] in
/-- The true native chronological descriptor list can be used directly in
the allocated natural tally theorem. Its reported count fields are forced by the
passing private directory, its unary slots are identified once each in the physical
sidecars and its last words are the actual routed packet lookups. -/
theorem emittedPairs_perm (q : ReportCursor) (cube : Fin o.nVertex → Operand)
    (source : UseOccurrence (teamReports tags words label team a t o reports) ≃
      {i // routedPowerOwner tags words label team a i = t})
    (align : ∀ u, let i := (source u).val
      occurrencePair (teamReports tags words label team a t o reports) u =
        (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c, (cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (data : ∀ c g j, (reports c).counts g j =
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (lookup : ∀ j, (cube j).pair = (l.parameters+(pathPacketID pos a (o.vertices j).val).val,1)) :
    ((cellOperands (teamReports tags words label team a t o reports) q ++ List.ofFn cube).map Operand.pair).Perm
      ((operands tags pos words label team a t o uses cells packets).map Operand.pair) := by
  let cs := teamReports tags words label team a t o reports
  let val := fun i : {i // routedPowerOwner tags words label team a i = t} =>
    (i.val.2.1.val,if (uses i.val).bit then 2^i.val.2.2.val else 0)
  have hu := usePairs_perm cs source o.uses val align
  have hc : cs.flatMap ReportCell.countPairs =
      (List.ofFn fun j => List.ofFn fun g => ((cells (o.cells j).val).operand l.parameters g).pair).flatten := by
    rw [List.flatMap_def,List.map_ofFn]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact reportCountPairs cells reports _ (fields _) (data _) q
  have hp : (List.ofFn cube).map Operand.pair =
      List.ofFn fun j => (l.parameters+(pathPacketID pos a (o.vertices j).val).val,1) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext lookup)
  rw [List.map_append,hp,operands]
  simp only [List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,unaryOperand_pair,packetOperand_pair]
  apply List.Perm.append_right
  apply (cellOperands_pairs_perm cs q).trans
  rw [hc]
  exact hu.append_right _

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalChronologicalUseRead.lean
section

/-! # Addressing a numbered power slot at its actual native report occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open DiagonalTallyCellReports DiagonalTallyMaterialize
open scoped Classical

variable {l : ReportLayout}

/-- The physical cursor before this cell and bundle, including all preceding
count fields and listed copies. All four addresses are the ones used by the
native unary operand writer. -/
def occurrenceRead (reports : List (ReportCell l)) (start : ReportCursor) (u : UseOccurrence reports) : UseRead :=
  let cell := reports[u.1]
  let bundle := cell.bundles[u.2.1]
  let q := (reports.take u.1.val).foldl (fun q c => c.after q) start
  let earlier := cell.bundles.take u.2.1.val
  let atBundle := earlier.foldl ReportCursor.afterBundle (q.afterCounts l)
  let atBit := cell.external+cell.supplied+l.gadgets*l.countWidth+(earlier.map ReportBundle.useCount).sum
  let param := atBundle.packed+3*(u.2.2.val/bundle.header.copies)+1
  ⟨param,param+1,atBundle.refs+u.2.2.val,atBit+u.2.2.val,bundle.uses u.2.2⟩

/-- A zero increment at a real report position is equivalent to a false use
bit, since every binary place has positive weight. -/
theorem occurrenceRead_bit {reports : List (ReportCell l)} (start : ReportCursor) (u : UseOccurrence reports)
    (param place : ℕ) (active : Bool)
    (pair : occurrencePair reports u = (param,if active then 2^place else 0)) :
    (occurrenceRead reports start u).bit = active := by
  have value := congrArg Prod.snd pair
  let b := reports[u.1].bundles[u.2.1]
  change (if b.uses u.2.2 then 2^(b.source u.2.2).place else 0) =
    (if active then 2^place else 0) at value
  change b.uses u.2.2=active
  cases h : b.uses u.2.2 <;> cases active <;> simp_all
  exact (Nat.ne_of_lt (Nat.two_pow_pos place)) value

variable {Team Slot : Type*} (owner : Slot → Team) (reports : Team → List (ReportCell l))
    (cursor : Team → ReportCursor) (source : ∀ t,UseOccurrence (reports t) ≃ {i : Slot // owner i=t})

/-- Decode each slot in the report list of the processor that currently owns
its physical site. This retains the actual bit pointer even when that bit is zero. -/
noncomputable def ownedOccurrenceRead (i : Slot) : UseRead :=
  occurrenceRead (reports (owner i)) (cursor (owner i)) ((source (owner i)).symm ⟨i,rfl⟩)

/-- Agreement at each emitted position supplies the native use bit for every
mathematical slot, through the inverse of its actual owning report directory. -/
theorem ownedOccurrenceRead_bit (param place : Slot → ℕ) (active : Slot → Bool)
    (aligned : ∀ t u, let i := (source t u).val
      occurrencePair (reports t) u = (param i,if active i then 2^(place i) else 0))
    (i : Slot) : (ownedOccurrenceRead owner reports cursor source i).bit = active i := by
  let u := (source (owner i)).symm ⟨i,rfl⟩
  have pair := aligned (owner i) u
  dsimp only at pair
  rw [show (source (owner i) u).val=i by exact congrArg Subtype.val ((source (owner i)).apply_symm_apply _)] at pair
  exact occurrenceRead_bit _ u _ _ _ pair

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalOwnedReportSlots.lean
section

/-! # Inverting the actual stable owner directory of unary reports

An owned cell's bundle rows are the stable filter of original source ordinals
by the final cell. Within a source the native ordinal is the original sidecar
position followed by the copy index. Inverting both tables gives exactly the
routed original slots owned by the chosen team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BundleDirectory
open scoped Classical

variable {l : ReportLayout} {N C copies : ℕ} {Team Slots : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c = t})
    (bundle : Fin N → ReportBundle)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (sourceRows owner (cells i).val.val).map bundle)

/-- Physical cell row and local original bundle row. -/
abbrev OwnedBundle {l : ReportLayout} (cs : List (ReportCell l)) :=
  (i : Fin cs.length) × Fin cs[i].bundles.length

/-- The exact stable source-filter lookup, including repeated header or sidecar payloads. -/
noncomputable def ownedBundleEquiv : OwnedBundle cs ≃ {r : Fin N // team (owner r) = t} := by
  let localOrd (i : Fin cs.length) : Fin cs[i].bundles.length ≃ {r : Fin N // owner r = (cells i).val} :=
    (finCongr (by rw [grouped i,List.length_map])).trans
      (((List.nodup_finRange N).filter _).getEquiv (sourceRows owner (cells i).val.val) |>.trans
        (Equiv.subtypeEquivRight fun r => mem_sourceRows.trans Fin.ext_iff.symm))
  exact (Equiv.sigmaCongrRight localOrd).trans
    ((Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // team c = t} => {r : Fin N // owner r = c.val}) cells).trans
      (Equiv.sigmaSubtypeFiberEquivSubtype owner (fun _ => Iff.rfl)))

/-- The typed report data at a stable bundle row are the original source data of
that precise ordinal, even when different origins have identical headers. -/
theorem ownedBundleEquiv_read (r : OwnedBundle cs) :
    cs[r.1].bundles[r.2] = bundle ((ownedBundleEquiv cs owner team t cells bundle grouped r).val) := by
  let i := r.1
  let j := r.2
  let src := sourceRows owner (cells i).val.val
  have len : cs[i].bundles.length = src.length := (congrArg List.length (grouped i)).trans (List.length_map ..)
  have fit : j.val < src.length := j.isLt.trans_le len.le
  change cs[i].bundles[j.val] = bundle (src[j.val]'fit)
  have eq := congrArg (fun xs : List ReportBundle => xs[j.val]?) (grouped i)
  change cs[i].bundles[j.val]? = (src.map bundle)[j.val]? at eq
  have hl : cs[i].bundles[j.val]? = some cs[i].bundles[j.val] := List.getElem?_eq_getElem j.isLt
  have hr : src[j.val]? = some src[j.val] := List.getElem?_eq_getElem fit
  rw [hl,List.getElem?_map,hr] at eq
  exact Option.some.inj eq


variable (slotRow : Slots → Fin N)

private def slotsBySource :
    (Σ r : {r : Fin N // team (owner r) = t}, Fin copies × {v : Slots // slotRow v = r.val}) ≃
      (Fin copies × {v : Slots // team (owner (slotRow v)) = t}) where
  toFun u := ⟨u.2.1,⟨u.2.2.val,(congrArg (team ∘ owner) u.2.2.property).trans u.1.property⟩⟩
  invFun u := ⟨⟨slotRow u.2.val,u.2.property⟩,u.1,⟨u.2.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨r,hr⟩,c,⟨v,hv⟩⟩
    change slotRow v = r at hv
    subst r
    rfl
  right_inv := fun _ => rfl

/-- Invert the actual stable per-team cell rows, the original one-copy sidecar
and the row-major copy offset. The two small hypotheses concern only the original
bundle header and one-copy source list. -/
noncomputable def ownedUseEquiv
    (clone : ∀ r, (bundle r).header.copies = copies)
    (mark : ∀ r, Fin (bundle r).positions.length ≃ {v : Slots // slotRow v = r}) :
    UseOccurrence cs ≃ (Fin copies × {v : Slots // team (owner (slotRow v)) = t}) := by
  let row := ownedBundleEquiv cs owner team t cells bundle grouped
  let pos (r : OwnedBundle cs) : Fin cs[r.1].bundles[r.2].useCount ≃
      Fin copies × {v : Slots // slotRow v = (row r).val} := by
    let b := cs[r.1].bundles[r.2]
    have matchRow : b = bundle (row r).val := ownedBundleEquiv_read cs owner team t cells bundle grouped r
    have c : b.header.copies = copies := (congrArg (fun z : ReportBundle => z.header.copies) matchRow).trans (clone _)
    let p := (finCongr (congrArg (fun z : ReportBundle => z.positions.length) matchRow)).trans (mark _)
    exact finProdFinEquiv.symm.trans ((p.prodCongr (finCongr c)).trans (Equiv.prodComm _ _))
  exact ((Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrRight pos)).trans
    ((Equiv.sigmaCongrLeft (β := fun r : {r : Fin N // team (owner r) = t} =>
      Fin copies × {v : Slots // slotRow v = r.val}) row).trans (slotsBySource owner team t slotRow))

include cells grouped in
/-- The native writer's actual sparse-copy charge is bounded by all original power
slots over all copies, and equals precisely this team's owned subset. -/
theorem ownedUseCount [Fintype Slots] (clone : ∀ r, (bundle r).header.copies = copies)
    (mark : ∀ r, Fin (bundle r).positions.length ≃ {v : Slots // slotRow v = r}) :
    (∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) =
      copies * Fintype.card {v : Slots // team (owner (slotRow v)) = t} := by
  rw [← occurrence_card cs,Fintype.card_congr (ownedUseEquiv cs owner team t cells bundle grouped slotRow clone mark),
    Fintype.card_prod,Fintype.card_fin]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportOwnedAllocation.lean
section

/-! # Realizing the report reservation bounds from the stable global bundle directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA Packing.BundleDirectory

variable {l : ReportLayout} {N C : ℕ} {Team : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t})
    (source : Fin N → ReportBundle)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)

include cells grouped in
/-- The total number of visited bundles is the cardinality of the team's genuine
source rows. Each global source ordinal contributes at most one row. -/
theorem ownedBundleCount_le : (cs.map fun c => c.bundles.length).sum ≤ N := by
  let e := ownedBundleEquiv cs owner team t cells source grouped
  have cap := Fintype.card_le_of_injective (fun u : OwnedBundle cs => (e u).val)
    (Subtype.val_injective.comp e.injective)
  rw [← Fin.sum_univ_fun_getElem]
  simpa only [OwnedBundle,Fintype.card_sigma,Fintype.card_fin,Fin.getElem_fin] using cap

include cells grouped in
/-- Physical weighted-copy count across the owned rows is at most the total over
genuine global sources. This allows unequal clone multiplicities. -/
theorem teamWeighted_le_sources : teamWeighted cs ≤ ∑ r, (source r).useCount := by
  classical
  let e := ownedBundleEquiv cs owner team t cells source grouped
  have read (u : OwnedBundle cs) :
      cs[u.1].bundles[u.2].useCount=(source (e u).val).useCount :=
    congrArg ReportBundle.useCount (ownedBundleEquiv_read cs owner team t cells source grouped u)
  have eq : teamWeighted cs = ∑ u : OwnedBundle cs, (source (e u).val).useCount := by
    simp_rw [← read]
    rw [show (∑ u : OwnedBundle cs, cs[u.1].bundles[u.2].useCount) =
      ∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount from Fintype.sum_sigma _]
    simp_rw [show ∀ i : Fin cs.length, (∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) =
      weightedCopies cs[i].bundles from fun i => Fin.sum_univ_fun_getElem ..]
    exact (Fin.sum_univ_fun_getElem cs (fun c => weightedCopies c.bundles)).symm
  rw [eq,e.sum_comp (fun u => (source u.val).useCount)]
  let selected := Finset.univ.filter (fun r => team (owner r)=t)
  calc
    _ = ∑ r ∈ selected, (source r).useCount := (Finset.sum_subtype selected
      (p := fun r => team (owner r)=t) (by simp [selected]) (fun r => (source r).useCount)).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- For the real source slots and a common clone multiplicity the global bound
is exactly the number of copies times the size of the one-copy marked-slot set. -/
theorem source_uses_eq_copies {Slots : Type*} [Fintype Slots] (row : Slots → Fin N) (copies : ℕ)
    (clone : ∀ r, (source r).header.copies=copies)
    (marks : ∀ r, Fin (source r).positions.length ≃ {v : Slots // row v=r}) :
    (∑ r, (source r).useCount)=copies*Fintype.card Slots := by
  classical
  have pos (r : Fin N) : (source r).positions.length=Fintype.card {v : Slots // row v=r} := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (marks r)
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv row)
  rw [Fintype.card_sigma] at total
  simp_rw [ReportBundle.useCount,clone,pos]
  rw [← Finset.sum_mul,total,Nat.mul_comm]

/-- A length-only stride can reserve one six-word zero row and nine words per
marked position for each original bundle of the individual global cell. -/
theorem supplementWords_le (bs : List ReportBundle) (W : ℕ) (marks : ∀ b∈bs,b.positions.length ≤ W) :
    supplementWords bs ≤ bs.length*(9*W+6) := by
  induction bs with
  | nil => simp [supplementWords]
  | cons b bs ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp marks
    have rest := ih tail
    unfold supplementWords at rest ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul bs.length]
    omega

/-- Instantiate every report output reservation from the native owned-cell
numbering, stable original bundle rows and their true global volume bounds. -/
theorem ReportAllocation.of_sourceRows_le (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (frame control h H body zeroAddr : ℕ) (cs : List (ReportCell (reportLayout pre post frame control h H body zeroAddr)))
    {N C : ℕ} (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t}) (source : Fin N → ReportBundle)
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)
    (physical : C ≤ banks.cells) (bankCells : banks.cells ≤ pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride)
    (supp : ∀ v : Fin C, supplementWords ((sourceRows owner v.val).map source) ≤ pre.bound.supplementStride)
    (bundles : N ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    ReportAllocation pre post banks (reportLayout pre post frame control h H body zeroAddr) cs post.reportCursor := by
  obtain ⟨ix,num⟩ := ownedIndex_of_equiv team t cells numbers
  let cast : Fin C ↪ Fin banks.cells := ⟨Fin.castLE physical,Fin.castLE_injective physical⟩
  refine ⟨bankCells,postCells,frameBefore,bankBefore,preBefore,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨ix.trans cast,num⟩,receive,?_,
    (ownedBundleCount_le cs owner team t cells source grouped).trans bundles,?_,
    (teamWeighted_le_sources cs owner team t cells source grouped).trans copies⟩
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (grouped ⟨i,hi⟩) ▸ supp (cells ⟨i,hi⟩).val
  · intro c hc b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    change b∈cs[(⟨i,hi⟩ : Fin cs.length)].bundles at hb
    rw [grouped,List.mem_map] at hb
    obtain ⟨r,_,rfl⟩ := hb
    exact marks r

/-- Specialization where the physical and padded cell counts coincide. -/
theorem ReportAllocation.of_sourceRows (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (frame control h H body zeroAddr : ℕ) (cs : List (ReportCell (reportLayout pre post frame control h H body zeroAddr)))
    {N C : ℕ} (cellLimit : C ≤ pre.bound.cells) (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t}) (source : Fin N → ReportBundle)
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)
    (bankCells : banks.cells=pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride)
    (supp : ∀ v : Fin C, supplementWords ((sourceRows owner v.val).map source) ≤ pre.bound.supplementStride)
    (bundles : N ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    ReportAllocation pre post banks (reportLayout pre post frame control h H body zeroAddr) cs post.reportCursor :=
  ReportAllocation.of_sourceRows_le pre post banks frame control h H body zeroAddr cs owner team t cells source
    numbers grouped (bankCells ▸ cellLimit) bankCells.le postCells frameBefore bankBefore preBefore
    receive supp bundles marks copies

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
