-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.CubeGroupChargeBounds
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.CubeHostScatterCoupling
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.CubeMeanPacked
import Mathlib.Data.Finset.Sort
import OAI.Computability.BorderVNP.ShortenEpochLocality
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead

-- OAI/Computability/BorderVNP/CubeSharedRowsPhysical.lean
section

/-! # The shared seven-word records of a passing physical cube declaration

A strict symbol pair reserves its entire selector prefix and the bits crossing
the chosen cut. The two endpoint views belong to the teams found by the joint
weight scan. Each group charges the incident lists, its arriving data, and one
millionth of its raw padded wire load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical RoutingISA.CubeLengths VPVNP.MotifBase

variable {n d blocks K h : ℕ}

/-- The physical selector prefix followed by the checked crossing bits of a distinct pair. -/
def reserved (blocks K h : ℕ) (D : LengthDeclaration n d) (p : Symbols d) : ℕ :=
  rowSelectorBits n d blocks K h D.1 (Sym2.mk p.val.1 p.val.2) + D.2 (Sym2.mk p.val.1 p.val.2) D.1

/-- Every shared list is charged once to each of its two incident groups. -/
def incident (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) : ℕ :=
  ∑ p : Symbols d, if s = p.val.1 ∨ s = p.val.2 then reserved blocks K h D p else 0

/-- Total width of data descriptors arriving at one symbol group. -/
def dataAt {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (i : Fin (n+1)) (s : Fin d) : ℕ :=
  ∑ a, if recv a i = s then width a else 0

/-- The actual Section 8.2 joint group weights in native fixed-point units. -/
def groupWords {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (blocks K h b : ℕ) (D : LengthDeclaration n d) (j : ℕ) : ℕ :=
  if hj : j < d then TeamNative.scaledWeight (incident blocks K h D ⟨j,hj⟩)
    (dataAt recv width D.1 ⟨j,hj⟩) (groupRaw (blocks*(h*b)) D.1 ⟨j,hj⟩) else 0

/-- Dividing the stored weight by the common scale gives the paper's rational charge. -/
theorem groupWords_weight {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (blocks K h b : ℕ) (D : LengthDeclaration n d) (j : Fin d) :
    TeamNative.unscale (groupWords recv width blocks K h b D j.val) =
      incident blocks K h D j + dataAt recv width D.1 j + (groupRaw (blocks*(h*b)) D.1 j : ℚ)/1000000 := by
  simpa only [groupWords,dite_eq_left j.isLt] using TeamNative.unscale_scaledWeight
    (incident blocks K h D j) (dataAt recv width D.1 j) (groupRaw (blocks*(h*b)) D.1 j)

/-- Both endpoints, including two groups assigned to the same team, incur the width charge. -/
theorem sum_incident (blocks K h : ℕ) (D : LengthDeclaration n d) :
    (∑ s, incident blocks K h D s) = 2 * ∑ p, reserved blocks K h D p := by
  simp only [incident,Finset.sum_comm (γ := Fin d),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have he : p.val.1 ≠ p.val.2 := p.property.ne
  have split (s : Fin d) :
      (if s = p.val.1 ∨ s = p.val.2 then reserved blocks K h D p else 0) =
      (if s = p.val.1 then reserved blocks K h D p else 0) +
      (if s = p.val.2 then reserved blocks K h D p else 0) := by
    by_cases a : s = p.val.1
    · subst s; simp [he]
    · simp [a]
  simp [split,Finset.sum_add_distrib,two_mul]

/-- Every data descriptor is charged to the unique group of its destination label. -/
theorem sum_dataAt {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (i : Fin (n+1)) : (∑ s, dataAt recv width i s) = ∑ a, width a := by
  simp only [dataAt,Finset.sum_comm (γ := Fin d)]
  simp

/-- The shared writer's actual declaration inputs, including the closed selector prefix. -/
structure DeclarationFields (l : Layout) (mem : ℕ → ℕ) (blocks K h : ℕ) (D : LengthDeclaration n d) : Prop where
  /-- The shared group count equals the symbol alphabet size. -/
  groups : l.groups = d
  /-- All physical directions occur in each declared row. -/
  axes : l.axes = n+1
  /-- The grouping uses the declared coordinate word. -/
  axis : l.axis = D.1.val
  /-- The square array holds the declared unordered-pair widths. -/
  stored : StoredRows mem l.lengths D.2
  /-- Fixed-length selector prefix of each strict row. -/
  selectors : l.selectors =
    2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h

/-- A physical row reserves exactly the packet selectors followed by the real cut bits. -/
theorem DeclarationFields.width {l : Layout} {mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (f : DeclarationFields l mem blocks K h D) (p : Symbols d) :
    l.selectors + l.crossWidth mem p.val.1 p.val.2 = reserved blocks K h D p := by
  have hs := f.stored p.val.1 p.val.2 D.1
  rw [entryOrder_val,ite_eq_left p.property.le] at hs
  rw [← Nat.add_assoc] at hs
  rw [Layout.crossWidth,f.axes,f.axis,f.groups,hs,f.selectors,reserved,Owned.strict_rowSelectorBits]

/-- All seven output words of an actual strict pair: tag, both greedy owners, the
physical length, source word, and both ordered destination buffers. -/
theorem Layout.Image.physicalRow {l : Layout} {orig before mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (image : l.Image before (l.dataCount+l.groups.choose 2) mem)
    (fields : DeclarationFields l before blocks K h D)
    (team : TeamNative.Layout) (ws : ℕ → ℕ) (tables : TeamNative.Tables team ws orig team.groups before)
    (teamGroups : team.groups = d) (teamOwners : l.owners = team.owners) (p : Symbols d) (j : Fin 7) :
    mem (l.address (l.rowIndex p.val.1 p.val.2)+j.val) =
      ![0,(TeamNative.owner team.r ws p.val.1).val,(TeamNative.owner team.r ws p.val.2).val,
        reserved blocks K h D p,0,l.view p.val.1 p.val.2,l.view p.val.2 p.val.1] j := by
  have hdst : p.val.2.val < l.groups := fields.groups ▸ p.val.2.isLt
  rw [image.rows _ hdst _ p.property (l.index_lt p.property hdst),Layout.row,
    fields.width p,teamOwners,tables.owners _ (teamGroups ▸ p.val.1.isLt),
    tables.owners _ (teamGroups ▸ p.val.2.isLt)]

/-- On a passing broadcast the shared width uses the actual subtotal of the
selected packets and singletons at the least minimizing coordinate. -/
theorem reserved_passing (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (pass : passesLengths b s select D) (p : Symbols d) :
    reserved blocks K h D p = rowSelectorBits n d blocks K h (chosen b s select) (Sym2.mk p.val.1 p.val.2) +
      subtotals itemRow (crossCount b s select) (chosen b s select) (Sym2.mk p.val.1 p.val.2) (chosen b s select) := by
  rw [(passesLengths_iff ..).mp pass]
  rfl

/-- Read the public crossing words using the grouping coordinate of the selected path. -/
def decoded (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) : LengthDeclaration n d :=
  (chosen b s select,fun r i => readCode _ (raw.2 r i))

/-- The broadcast check forces the coordinate and every declared physical row. -/
theorem decoded_passes (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw) :
    readCode _ raw.1 = (decoded b s select raw).1.val ∧ passesLengths b s select (decoded b s select raw) := by
  obtain ⟨i,hi,passes⟩ := hp
  have eq : i = chosen b s select := congrArg Prod.fst ((passesLengths_iff ..).mp passes)
  subst i
  exact ⟨hi,passes⟩

/-- Reading the output of the shared pass on a passing broadcast gives the owners
chosen from the physical joint weights and the selector-plus-crossing payload of
the selected path. Both endpoint addresses use the ordered symbol-pair banks. -/
theorem Layout.Image.passingBroadcast {l : Layout} {orig before mem : ℕ → ℕ}
    (image : l.Image before (l.dataCount+l.groups.choose 2) mem)
    {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw)
    (fields : DeclarationFields l before blocks K h (decoded b s select raw))
    (team : TeamNative.Layout) (tables : TeamNative.Tables team
      (groupWords recv width blocks K h b (decoded b s select raw)) orig team.groups before)
    (teamGroups : team.groups = d) (teamOwners : l.owners = team.owners) (p : Symbols d) (j : Fin 7) :
    let ws := groupWords recv width blocks K h b (decoded b s select raw)
    let i := chosen b s select
    let r := Sym2.mk p.val.1 p.val.2
    mem (l.address (l.rowIndex p.val.1 p.val.2)+j.val) =
      ![0,(TeamNative.owner team.r ws p.val.1).val,(TeamNative.owner team.r ws p.val.2).val,
        rowSelectorBits n d blocks K h i r + subtotals itemRow (crossCount b s select) i r i,
        0,l.view p.val.1 p.val.2,l.view p.val.2 p.val.1] j := by
  rw [image.physicalRow fields team _ tables teamGroups teamOwners p j]
  rw [reserved_passing b s select _ (decoded_passes b s select raw hp).2]


end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeSharedRowsCharge.lean
section

/-! # Total group charge for the emitted strict-pair records of Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical VPVNP.MotifBase
variable {n d blocks K h : ℕ}

/-- The strict rows exhaust the selected cut width and all packet selectors.
The omitted diagonal rows have no selector or crossing bit on this cut. -/
theorem sum_reserved (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ p : Symbols d, reserved blocks K h D p) = cutWidth b s select (chosen b s select) +
      Fintype.card (Packet n d blocks)*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  rw [← reserved_sum b s select D hp]
  let f (p : Symbols d) := Sym2.sortEquiv.symm ⟨p.val,p.property.le⟩
  have inj : Function.Injective f := by
    intro p q eq
    exact Subtype.ext (congrArg (fun x : {q : Fin d × Fin d // q.1 ≤ q.2} => x.val) (Sym2.sortEquiv.symm.injective eq))
  apply Fintype.sum_of_injective f inj
  · intro r hr
    let v := Sym2.sortEquiv r
    have eq : Sym2.mk v.val.1 v.val.2 = r := Sym2.sortEquiv.symm_apply_apply r
    have diag : r.IsDiag := by
      rw [← eq,Sym2.mk_isDiag_iff]
      apply v.property.antisymm
      by_contra! lt
      exact hr ⟨⟨v.val,lt⟩,eq⟩
    have d0 : D.2 r D.1 = 0 := by
      rw [(passesLengths_iff ..).mp hp]
      exact diagonal_row_width b s select _ r diag
    rw [d0,diagonal_row_selectors _ _ _ _ _ _ _ diag,Nat.zero_add]
  · intro p
    exact Nat.add_comm ..

/-- All groups together charge the original padded width at most twice. -/
theorem sum_groupRaw_le (S : ℕ) (i : Fin (n+1)) :
    (∑ s : Fin d, groupRaw S i s) ≤ 2*(S*(d^(n+1))^2) := by
  cases d with
  | zero => simp
  | succ k =>
    apply Nat.le_of_mul_le_mul_right (c := k+1)
    · rw [Finset.sum_mul]
      have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => groupRaw_le S i (j : Fin (k+1)))
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm (k+1)] using bound
    · omega

/-- In native units, the total joint weight is bounded by twice the selected
communication, the actual total incoming data, and twice the original raw width.
This is the combinatorial bound on page 30 before applying the numerical scales. -/
theorem total_groupWords_le {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ j : Fin d, groupWords recv width blocks K h b D j) ≤
      1000000*(2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h) +
        ∑ a, width a) + 2*(blocks*(h*b)*(d^(n+1))^2) := by
  simp only [groupWords,dite_eq_left (Fin.isLt _),TeamNative.scaledWeight,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  change 1000000*((∑ j : Fin d, incident blocks K h D j) + ∑ j : Fin d, dataAt recv width D.1 j) +
    (∑ j : Fin d, groupRaw (blocks*(h*b)) D.1 j) ≤ _
  rw [sum_incident,sum_reserved b s select D hp,sum_dataAt]
  exact Nat.add_le_add_left (sum_groupRaw_le _ _) _

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupWeightSemantic.lean
section

/-! # Physical meaning of the native group-weight histogram

The native pass reads the crossing and selector lengths of every incident shared
list. A packed cell contributes its incoming data to its grouping symbol. The
raw term counts all original padded wires in packets and singletons meeting that
symbol, including the wires pinned to zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA.CubeLengths Finset

variable {l : Layout} {mem : ℕ → ℕ} {n blocks K h : ℕ}

/-- Public dimensions and table contents consumed by the three weight scans. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (blocks b K h : ℕ)
    (D : LengthDeclaration n l.groups) (label : Fin l.cells → Label (n+1) l.groups)
    {A : Type*} [Fintype A] (recv : A → Fin l.cells) (w : A → ℕ) : Prop where
  /-- Number of cube coordinates and the ordinal selected in the declaration. -/
  axes : l.axes = n+1
  axis : l.axis = D.1.val
  /-- The same crossing table as the physical length checks. -/
  rows : StoredRows mem l.rows D.2
  /-- Header length of the fixed-format selectors in one strict row. -/
  selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
    VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- Public padding dimensions. -/
  alphabet : l.alphabet = l.groups^(n+1)
  blockCount : l.blocks = blocks
  blockWidth : l.blockWidth = h*b
  /-- The actual little-endian product label of each packed cell. -/
  labels : ∀ c, mem (l.labels+c.val) = (finFunctionFinEquiv (label c)).val
  /-- Every incoming delivery contributes its actual width at its receiving cell. -/
  demands : ∀ c : Fin l.cells, mem (l.demands+c.val) = ∑ a, if recv a = c then w a else 0

variable {A : Type*} [Fintype A] {b : ℕ} {D : LengthDeclaration n l.groups}
variable {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
variable (image : PhysicalImage l mem blocks b K h D label recv w)
include image

private theorem row_word (s t : Fin l.groups) :
    mem (l.rowAddr s.val t.val) = D.2 (Sym2.mk s t) D.1 := by
  by_cases he : s ≤ t
  · have eq := image.rows s t D.1
    rw [entryOrder_val,ite_eq_left he] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_left (show s.val ≤ t.val from he),max_eq_right (show s.val ≤ t.val from he)] using eq
  · have hle := le_of_not_ge he
    have eq := image.rows t s D.1
    rw [entryOrder_val,ite_eq_left hle] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_right (show t.val ≤ s.val from hle),max_eq_left (show t.val ≤ s.val from hle),
      (show Sym2.mk t s = Sym2.mk s t from Sym2.eq_swap)] using eq

private theorem selector_word (s t : Fin l.groups) (hne : s ≠ t) :
    l.selectors = rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s t) := by
  rw [image.selectors]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Owned.strict_rowSelectorBits K h D.1 ⟨(s,t),hlt⟩).symm
  · rw [(show Sym2.mk s t = Sym2.mk t s from Sym2.eq_swap)]
    exact (Owned.strict_rowSelectorBits K h D.1 ⟨(t,s),hgt⟩).symm

/-- All ordered row reads directed into one symbol give exactly the incident lists. -/
theorem PhysicalImage.shared_eq (s : Fin l.groups) :
    l.sharedTotal mem (l.groups*l.groups) s.val = incidentWidth blocks K h D s := by
  let value := fun p : Fin l.groups × Fin l.groups => if p.1 = s ∧ s ≠ p.2 then
    D.2 (Sym2.mk s p.2) D.1 + rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s p.2) else 0
  have read (q : Fin (l.groups*l.groups)) :
      l.rowCharge mem q.val s.val = value (finProdFinEquiv.symm q) := by
    let p : Fin l.groups × Fin l.groups := finProdFinEquiv.symm q
    have hf : p.1.val = q.val / l.groups := rfl
    have hs : p.2.val = q.val % l.groups := rfl
    change _ = value p
    simp only [Layout.rowCharge,← hf,← hs,ne_eq,Fin.val_inj,value]
    split
    · exact congrArg₂ Nat.add (row_word image s p.2) (selector_word image s p.2 ‹_ ∧ _›.2)
    · rfl
  calc
    l.sharedTotal mem (l.groups*l.groups) s.val = ∑ q : Fin (l.groups*l.groups), l.rowCharge mem q.val s.val :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ p, value p := Fintype.sum_equiv finProdFinEquiv.symm _ _ read
    _ = incidentWidth blocks K h D s := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single s]
      · apply sum_congr rfl
        intro t _
        by_cases hst : s = t <;> simp [value,hst]
      · intro t ht
        simp [value,ht]

/-- The native division and remainder read the chosen coordinate of the actual label. -/
theorem PhysicalImage.symbol_eq (c : Fin l.cells) :
    l.symbol mem c.val = (label c D.1).val := by
  rw [Layout.symbol,image.labels,Layout.place,image.axis]
  exact congrArg (fun f : Label (n+1) l.groups => (f D.1).val)
    (finFunctionFinEquiv.symm_apply_apply (label c))

/-- All cell-demand reads for a group count exactly the bits delivered to it. -/
theorem PhysicalImage.data_eq (s : Fin l.groups) :
    l.dataTotal mem l.cells s.val = incomingWidth label recv w D.1 s := by
  change (∑ c ∈ range l.cells, l.dataCharge mem c s.val) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Layout.dataCharge,image.symbol_eq,Fin.val_inj,image.demands]
  have summands (c : Fin l.cells) :
      (if label c D.1 = s then ∑ a, if recv a = c then w a else 0 else 0) =
        ∑ a, if recv a = c then (if label (recv a) D.1 = s then w a else 0) else 0 := by
    by_cases hc : label c D.1 = s
    · rw [ite_eq_left hc]
      apply sum_congr rfl
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
    · rw [ite_eq_right hc]
      symm
      apply sum_eq_zero
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
  simp_rw [summands]
  rw [sum_comm]
  simp [incomingWidth]

/-- Closed header arithmetic counts the actual padded wires touching the symbol. -/
theorem PhysicalImage.raw_eq (s : Fin l.groups) :
    l.raw = groupRaw (blocks*(h*b)) D.1 s := by
  have hd : 0 < l.groups := Nat.zero_lt_of_lt s.isLt
  have cancel : l.groups^(n+1)/l.groups = l.groups^n := by
    rw [pow_succ, Nat.mul_div_cancel _ hd]
  rw [Layout.raw,image.alphabet,image.blockCount,image.blockWidth,cancel,groupRaw_eq]

/-- The millionfold native weight equals the paper's three actual costs. -/
theorem PhysicalImage.weight_eq (s : Fin l.groups) :
    l.weight mem s.val = TeamNative.scaledWeight (incidentWidth blocks K h D s)
      (incomingWidth label recv w D.1 s) (groupRaw (blocks*(h*b)) D.1 s) := by
  rw [Layout.weight,image.shared_eq,image.data_eq,image.raw_eq s]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupPhysicalRows.lean
section

/-! # Group-weight words for the strict shared-record schedule

The square declaration matrix is scanned in both orders. The physical emitter
visits each increasing pair once. For a fixed group, its neighboring symbols
correspond bijectively to the emitted records incident to that group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

variable {n d blocks K h : ℕ}

private def neighborRow (s : Fin d) (t : {t : Fin d // s ≠ t}) : Symbols d :=
  if h : s < t.val then ⟨(s,t.val),h⟩ else ⟨(t.val,s),lt_of_le_of_ne (le_of_not_gt h) t.property.symm⟩

private theorem neighborRow_pair (s : Fin d) (t : {t : Fin d // s ≠ t}) :
    Sym2.mk (neighborRow s t).val.1 (neighborRow s t).val.2 = Sym2.mk s t.val := by
  unfold neighborRow
  split <;> first | rfl | exact Sym2.eq_swap

/-- The square-matrix histogram reads exactly the lengths of the strict shared
records charged by the emitter, including co-located team endpoints. -/
theorem incidentWidth_eq_strict (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) :
    incidentWidth blocks K h D s = SharedRows.incident blocks K h D s := by
  let width (r : Sym2 (Fin d)) := D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r
  let cost (p : Symbols d) := if s = p.val.1 ∨ s = p.val.2 then SharedRows.reserved blocks K h D p else 0
  have injective : Function.Injective (neighborRow s) := by
    intro x y hxy
    apply Subtype.ext
    apply (Sym2.mkEmbedding s).injective
    exact (neighborRow_pair s x).symm.trans ((congrArg (fun p : Symbols d => Sym2.mk p.val.1 p.val.2) hxy).trans
      (neighborRow_pair s y))
  have uncovered (p : Symbols d) (miss : p ∉ Set.range (neighborRow s)) : cost p = 0 := by
    apply ite_eq_right
    rintro (hp|hp)
    · subst s
      exact miss ⟨⟨p.val.2,p.property.ne⟩,Subtype.ext (by simp [neighborRow,p.property])⟩
    · subst s
      exact miss ⟨⟨p.val.1,p.property.ne'⟩,Subtype.ext (by simp [neighborRow,p.property.not_gt])⟩
  have hit (t : {t : Fin d // s ≠ t}) : width (Sym2.mk s t.val) = cost (neighborRow s t) := by
    have belongs : s = (neighborRow s t).val.1 ∨ s = (neighborRow s t).val.2 := by
      unfold neighborRow
      split <;> simp
    simp only [cost,ite_eq_left belongs,SharedRows.reserved,neighborRow_pair,width,add_comm]
  calc
    incidentWidth blocks K h D s = ∑ t : {t : Fin d // s ≠ t}, width (Sym2.mk s t.val) := by
      rw [← sum_subtype (univ.filter fun t : Fin d => s ≠ t) (fun _ => by simp)
        (fun t => width (Sym2.mk s t)),sum_filter]
      simp only [incidentWidth,ne_eq,ite_not,width]
    _ = ∑ p, cost p := Fintype.sum_of_injective (neighborRow s) injective _ cost uncovered hit
    _ = _ := rfl

/-- The exact group words read for routing are the integer joint costs used by
the least-load pass. Both physical enumerations use the same original deliveries. -/
theorem PhysicalImage.weight_eq_groupWords {l : Layout} {mem : ℕ → ℕ} {b : ℕ}
    {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (image : PhysicalImage l mem blocks b K h D label recv w) (s : Fin l.groups) :
    l.weight mem s.val = SharedRows.groupWords (label ∘ recv) w blocks K h b D s.val := by
  rw [image.weight_eq,incidentWidth_eq_strict,SharedRows.groupWords,dite_eq_left s.isLt]
  rfl

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeDirectedIntervalPhysical.lean
section

/-! # Physical addresses recovered by the directed interval pass

The physical enumeration skips the internal cables and padding of the processed
directory. Their contribution to every prefix is zero. The native ordinal of
each crossing is therefore its start in the physical slot embedding, even when
distinct endpoint cells have the same product label.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing

/-- Enumerate the occupied rows of a padded directory in increasing address order. -/
theorem exists_ordered_rows {E : Type*} [Fintype E] {c : ℕ} (addr : E ↪ Fin c) :
    ∃ (ord : E ≃ Fin (Fintype.card E)) (row : Fin (Fintype.card E) ↪o Fin c),
      ∀ e, row (ord e) = addr e := by
  classical
  let s := Finset.univ.map addr
  have hcard : s.card = Fintype.card E := by simp [s]
  let loc (e : E) : s := ⟨addr e, Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩⟩
  have hloc : Function.Bijective loc := by
    constructor
    · intro e f h
      exact addr.injective (congrArg Subtype.val h)
    · rintro ⟨r, hr⟩
      obtain ⟨e, _, he⟩ := Finset.mem_map.mp hr
      exact ⟨e, Subtype.ext he⟩
  refine ⟨(Equiv.ofBijective loc hloc).trans (s.orderIsoOfFin hcard).symm.toEquiv,
    s.orderEmbOfFin hcard, fun e => ?_⟩
  change ((s.orderIsoOfFin hcard) ((s.orderIsoOfFin hcard).symm (loc e))).val = addr e
  rw [OrderIso.apply_symm_apply]

/-- Row-major address of a pair in the RAM square. -/
def pairCode {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) : ℕ :=
  (enc u.1).val*z + (enc u.2).val

private theorem pairCode_eq {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) :
    pairCode enc u = (finProdFinEquiv (enc u.1,enc u.2)).val := by
  dsimp [pairCode,finProdFinEquiv]
  ac_rfl

/-- Different ordered label pairs have different addresses. -/
theorem pairCode_injective {L : Type*} {z : ℕ} (enc : L ↪ Fin z) :
    Function.Injective (pairCode enc) := by
  intro u v h
  simp only [pairCode_eq] at h
  have hv := finProdFinEquiv.injective (Fin.ext h)
  exact Prod.ext (enc.injective (congrArg Prod.fst hv)) (enc.injective (congrArg Prod.snd hv))

/-- A pair address lies within the native square width table. -/
theorem pairCode_lt {L : Type*} {z : ℕ} (enc : L ↪ Fin z) (u : L × L) :
    pairCode enc u < z^2 := by
  rw [pairCode_eq, pow_two]
  exact (finProdFinEquiv (enc u.1,enc u.2)).isLt

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable {N : Network D P bits} {cell : N.Site → Cell}
variable {l : Layout} {before mem : ℕ → ℕ}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
variable {code : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {enc : Label (n+1) d ↪ Fin l.alphabet}

/-- Physical interpretation of the input columns. Rows outside the crossings may
be internal to a cell or zero-width padding. -/
structure PhysicalRows (N : Network D P bits) (cell : N.Site → Cell) (l : Layout)
    (before : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin m) (row : Fin m ↪o Fin l.count)
    (code : Cell ↪ ℕ) (label : Cell → Label (n+1) d) (enc : Label (n+1) d ↪ Fin l.alphabet) : Prop where
  /-- The live row retains both cell names and its width. A zero-width cable
  may instead occupy an internal or empty dummy row. -/
  cable : ∀ i,
    (l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
      l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
      l.width before (row i) = crossWidth N cell (ord.symm i)) ∨
    ((l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0) ∧
      crossWidth N cell (ord.symm i) = 0)
  /-- The cell table contains the chosen product-label code. -/
  labels : ∀ c, before (l.labels + code c) = (enc (label c)).val
  /-- All positive-width cables between distinct cells occur in the enumeration. -/
  holes : ∀ r : Fin l.count, r ∉ Set.range row →
    l.src before r = l.dst before r ∨ l.width before r = 0

private abbrev pairs (N : Network D P bits) (cell : N.Site → Cell) (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) := cablePair ord (crossSrc N cell) (crossDst N cell) label

private abbrev widths (N : Network D P bits) (cell : N.Site → Cell) (ord : N.CrossingEdge cell ≃ Fin m) :=
  crossWidth N cell ∘ ord.symm

private def weight (l : Layout) (before : ℕ → ℕ) (key i : ℕ) :=
  if l.src before i ≠ l.dst before i ∧ l.key before i = key then l.width before i else 0

variable (h : PhysicalRows N cell l before ord row code label enc)

include h in
private theorem PhysicalRows.columns (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.src before (row i) = code (crossSrc N cell (ord.symm i)) ∧
    l.dst before (row i) = code (crossDst N cell (ord.symm i)) ∧
    l.width before (row i) = crossWidth N cell (ord.symm i) :=
  (h.cable i).resolve_right fun z => hw.ne' z.2

include h in
private theorem PhysicalRows.live (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.src before (row i) ≠ l.dst before (row i) := by
  rw [(h.columns i hw).1, (h.columns i hw).2.1]
  exact fun e => (ord.symm i).property (code.injective e)

include h in
/-- A live row uses the physical endpoint labels in their original order. -/
theorem PhysicalRows.key (i : Fin m) (hw : 0 < crossWidth N cell (ord.symm i)) :
    l.key before (row i) = pairCode enc (cablePair ord (crossSrc N cell) (crossDst N cell) label i) := by
  simp only [Layout.key, (h.columns i hw).1, (h.columns i hw).2.1, h.labels, pairCode, cablePair]

include h in
private theorem PhysicalRows.weight_eq (u : Label (n+1) d × Label (n+1) d) (i : Fin m) :
    weight l before (pairCode enc u) (row i) = binWidth (pairs N cell ord label) (widths N cell ord) u i := by
  by_cases hw : 0 < crossWidth N cell (ord.symm i)
  · simp [weight, h.live i hw, h.key i hw, (pairCode_injective enc).eq_iff, binWidth, (h.columns i hw).2.2]
  · have hz := Nat.eq_zero_of_not_pos hw
    have empty : l.src before (row i) = l.dst before (row i) ∨ l.width before (row i) = 0 :=
      (h.cable i).elim (fun col => Or.inr (col.2.2.trans hz)) And.left
    rcases empty with hs | hs <;> simp [weight,binWidth,widths,hs,hz]

include h in
private theorem PhysicalRows.emptyWeight (k : ℕ) (r : Fin l.count) (hr : r ∉ Set.range row) :
    weight l before k r = 0 := by
  rcases h.holes r hr with eq | zero <;> simp [weight, *]

include h in
/-- The final square table stores the exact physical bit count in each directed label bin. -/
theorem PhysicalRows.image_load (image : l.Image before l.count mem) (u : Label (n+1) d × Label (n+1) d) :
    mem (l.widths + pairCode enc u) =
      load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) u := by
  rw [image.widths _ (pairCode_lt enc u)]
  change (∑ r ∈ Finset.range l.count, weight l before (pairCode enc u) r) = _
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_of_injective row row.injective _ _
    (h.emptyWeight (pairCode enc u)) (fun i => (h.weight_eq u i).symm)).symm

include h in
/-- The start stored at a crossing row equals the physical prefix in the compact cable order. -/
theorem PhysicalRows.image_intervalStart (image : l.Image before l.count mem) (e : Fin m)
    (hw : 0 < crossWidth N cell (ord.symm e)) :
    mem (l.ordinals + (row e).val) =
      intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) e := by
  let u := pairs N cell ord label e
  rw [image.ordinals _ (row e).isLt, Layout.ordinal, ite_eq_right (h.live e hw), h.key e hw]
  change (∑ r ∈ Finset.range (row e).val, weight l before (pairCode enc u) r) = _
  rw [← Fin.sum_univ_eq_sum_range]
  let earlier (i : Fin e.val) : Fin (row e).val :=
    ⟨(row (Fin.castLE e.isLt.le i)).val, row.strictMono (show Fin.castLE e.isLt.le i < e from i.isLt)⟩
  have inj : Function.Injective earlier := by
    intro i j he
    have hv := congrArg (fun k : Fin (row e).val => k.val) he
    have hr := row.injective (Fin.ext hv : row (Fin.castLE e.isLt.le i) = row (Fin.castLE e.isLt.le j))
    exact Fin.ext (congrArg (fun k : Fin m => k.val) hr)
  apply (Fintype.sum_of_injective earlier inj _ _ ?_ ?_).symm
  · intro r hr
    let x : Fin l.count := ⟨r.val,r.isLt.trans (row e).isLt⟩
    apply h.emptyWeight (pairCode enc u) x
    rintro ⟨j, hj⟩
    have he : row j < row e := hj ▸ r.isLt
    have lt : j < e := row.lt_iff_lt.mp he
    apply hr
    exact ⟨⟨j.val,lt⟩, Fin.ext (congrArg (fun k : Fin l.count => k.val) hj)⟩
  · intro i
    exact (h.weight_eq u (Fin.castLE e.isLt.le i)).symm

include h in
/-- The native RAM values determine the full bin and offset of every real crossing bit. -/
theorem PhysicalRows.packedSlot (image : l.Image before l.count mem) (blocks bc : ℕ) (cap)
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := packedSlotEmbedding N cell ord label blocks bc cap ⟨e,j⟩
    l.key before (row (ord e)) = pairCode enc s.1 ∧
      s.2.val = mem (l.ordinals + (row (ord e)).val) + j.val := by
  obtain ⟨hp, hs⟩ := packedSlot_address N cell ord label blocks bc cap e j
  have hw : 0 < crossWidth N cell (ord.symm (ord e)) := by
    rw [ord.symm_apply_apply]; exact Nat.zero_lt_of_lt j.isLt
  constructor
  · rw [hp, h.key _ hw, cablePair, ord.symm_apply_apply]
  · exact (h.image_intervalStart image (ord e) hw) ▸ hs

/-- The native directory recovers the incident-row chooser's actual balanced embedding. -/
theorem PhysicalRows.meanPackedSlot [Fintype Cell] [DecidableEq Cell] {A : Type*} [Fintype A]
    (recv : A → Cell) (dataWidth : A → ℕ) (cs : List Cell) (nodup : cs.Nodup)
    (cover : cs.toFinset = Finset.univ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (rows : PhysicalRows N cell l before ord row code (meanPackedLabel N cell recv dataWidth cs n d hd) enc)
    (image : l.Image before l.count mem) (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let s := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb budget ⟨e,j⟩
    l.key before (row (ord e)) = pairCode enc s.1 ∧
      s.2.val = mem (l.ordinals + (row (ord e)).val) + j.val :=
  rows.packedSlot image _ _ _ e j

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketPrefixSteps.lean
section

/-! # Native histogram and prefix-scan instructions for sparse interval rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The count field in the header is one word after the start field. -/
def Layout.countAddr (l : Layout) (c : ℕ) := l.pairs + (c+c) + 1

/-- The first word of a cell header holds its exclusive prefix. -/
def Layout.startAddr (l : Layout) (c : ℕ) := l.pairs + (c+c)

/-- All caller-visible register values and all memory outside the two writable arrays survive. -/
structure Layout.Preserved (l : Layout) (before z : NatState) : Prop where
  ready : l.Ready z
  root : z.reg 0 = before.reg 0
  frame : ∀ a, (a < l.pairs ∨ l.pairs+2*l.cells ≤ a) →
    (a < l.cursors ∨ l.cursors+l.cells ≤ a) → z.mem a = before.mem a

/-- Postcondition after counting and exclusive prefixing, before stable scatter. -/
structure Layout.PrefixReady (l : Layout) (tag : Fin l.rows → Fin l.cells)
    (before z : NatState) : Prop extends l.Preserved before z where
  counts : ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c
  starts : ∀ c : Fin l.cells, z.mem (l.startAddr c.val) = start tag c.val
  cursors : ∀ c : Fin l.cells, z.mem (l.cursors+c.val) = start tag c.val

/-- One cell's histogram entry is zeroed before the input scan. -/
def clearStep : Code := .block [
  .constant 11 1, .constant 12 0, .binary .add 13 10 10, .binary .add 13 5 13,
  .binary .add 13 13 11, .store 13 12, .binary .add 10 10 11]

/-- Read the cell from a four-word row and increment the selected histogram word. -/
def countStep : Code := .block [
  .constant 11 1, .constant 12 4, .binary .mul 13 12 10, .binary .add 13 2 13, .load 14 13,
  .binary .add 13 14 14, .binary .add 13 5 13, .binary .add 13 13 11, .load 14 13,
  .binary .add 14 14 11, .store 13 14, .binary .add 10 10 11]

/-- Install the exclusive prefix in the header and cursor, then add this cell's count. -/
def scanStep : Code := .block [
  .constant 11 1, .binary .add 12 10 10, .binary .add 12 5 12, .binary .add 13 12 11,
  .load 13 13, .store 12 15, .binary .add 14 7 10, .store 14 15,
  .binary .add 15 15 13, .binary .add 10 10 11]

private theorem ready_fixed (l : Layout) {z : NatState} (h : l.Ready z) (c : Code)
    (pub : Arg → ℕ) (keep : c.protects 8 = true) : l.Ready (c.fixedEval pub z) := by
  obtain ⟨h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨(c.fixedEval_protected pub z keep 2 (by decide)).trans h2,
    (c.fixedEval_protected pub z keep 3 (by decide)).trans h3,
    (c.fixedEval_protected pub z keep 4 (by decide)).trans h4,
    (c.fixedEval_protected pub z keep 5 (by decide)).trans h5,
    (c.fixedEval_protected pub z keep 6 (by decide)).trans h6,
    (c.fixedEval_protected pub z keep 7 (by decide)).trans h7⟩

/-- A protected fragment whose writes stay in the two working arrays preserves the caller. -/
theorem preserved_fixed {l : Layout} {before z : NatState} (p : l.Preserved before z)
    (c : Code) (pub : Arg → ℕ) (keep : c.protects 8 = true)
    (unchanged : ∀ a, (a < l.pairs ∨ l.pairs+2*l.cells ≤ a) →
      (a < l.cursors ∨ l.cursors+l.cells ≤ a) → (c.fixedEval pub z).mem a = z.mem a) :
    l.Preserved before (c.fixedEval pub z) := by
  exact ⟨ready_fixed _ p.ready c pub keep, (c.fixedEval_protected pub z keep 0 (by decide)).trans p.root,
    fun a hp hc => (unchanged a hp hc).trans (p.frame a hp hc)⟩

/-- Clearing a cell executes within its straight-line slot bound, with exactly one memory write. -/
theorem clearStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (c : Fin l.cells)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = c.val) :
    BoundedRun pub mac clearStep s m clearStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = c.val+1 ∧
      z.mem = Function.update (readings m) (l.countAddr c.val) 0) := by
  let z := NatState.ofWords s m
  change z.reg 10 = c.val at idx
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  have bounds := fit.pairEnd
  have cap := fit.cellCount
  have hi := c.isLt
  have safe : clearStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, pair, idx]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (clearStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (clearStep.fixedEval (readings pub) z).mem =
      Function.update z.mem (l.countAddr c.val) 0 := by
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, idx, Layout.countAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp _ => ?_), ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.countAddr c.val by unfold Layout.countAddr; omega)]
  · change (clearStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]

/-- A prefix cursor cannot exceed the total number of input records. -/
theorem prior_le_rows {n cells : ℕ} (tag : Fin n → Fin cells) (i : ℕ) (c : Fin cells) :
    prior tag i c ≤ n := by
  simpa only [prior, Crossing.Profile.prefixCount, Fintype.card_fin] using ((Crossing.Profile.positions tag c).filter (fun j => j.val < i)).card_le_univ

/-- Each input step increments its cell in place, preserving the source quadruples. -/
theorem countStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (tag : Fin l.rows → Fin l.cells)
    (i : Fin l.rows) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = i.val)
    (cell : readings m (l.quads+4*i.val) = (tag i).val)
    (seen : readings m (l.countAddr (tag i).val) = prior tag i.val (tag i)) :
    BoundedRun pub mac countStep s m countStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = i.val+1 ∧
      z.mem = Function.update (readings m) (l.countAddr (tag i).val) (prior tag i.val (tag i)+1)) := by
  let z := NatState.ofWords s m
  change z.reg 10 = i.val at idx
  have quad : z.reg 2 = l.quads := p.ready.1
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  change z.mem (l.quads+4*i.val) = (tag i).val at cell
  change z.mem (l.pairs+((tag i).val+(tag i).val)+1) = _ at seen
  have bQ := fit.quadEnd
  have bP := fit.pairEnd
  have bR := fit.rowCount
  have bL := fit.literals
  have hi := i.isLt
  have hc := (tag i).isLt
  have lim := prior_le_rows tag (i.val+1) (tag i)
  rw [prior_step, ite_eq_left rfl] at lim
  have safe : countStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, quad, pair, idx, cell, seen]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (countStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (countStep.fixedEval (readings pub) z).mem =
      Function.update z.mem (l.countAddr (tag i).val) (prior tag i.val (tag i)+1) := by
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, quad, pair, idx, cell, seen, Layout.countAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp _ => ?_), ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.countAddr (tag i).val by unfold Layout.countAddr; omega)]
  · change (countStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]

/-- Every cell prefix is bounded by the total histogram. -/
theorem start_le_rows {n cells : ℕ} (tag : Fin n → Fin cells) {k : ℕ} (hk : k ≤ cells) :
    start tag k ≤ n := by
  apply le_trans (b := start tag cells) _ (le_of_eq (start_end tag))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk) (fun _ _ _ => Nat.zero_le _)

/-- A prefix step publishes both starting addresses and advances the accumulator. -/
theorem scanStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (tag : Fin l.rows → Fin l.cells)
    (c : Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = c.val)
    (acc : (s 15).val = start tag c.val) (seen : readings m (l.countAddr c.val) = count tag c) :
    BoundedRun pub mac scanStep s m scanStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = c.val+1 ∧ z.reg 15 = start tag (c.val+1) ∧
      z.mem = Function.update (Function.update (readings m) (l.startAddr c.val) (start tag c.val))
        (l.cursors+c.val) (start tag c.val)) := by
  let z := NatState.ofWords s m
  change z.reg 10 = c.val at idx
  change z.reg 15 = start tag c.val at acc
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  have curs : z.reg 7 = l.cursors := p.ready.2.2.2.2.2
  change z.mem (l.pairs+(c.val+c.val)+1) = _ at seen
  have bP := fit.pairEnd
  have bC := fit.cursorEnd
  have bN := fit.cellCount
  have bR := fit.rowCount
  have hi := c.isLt
  have sumFits := start_le_rows tag (k := c.val+1) c.isLt
  rw [start_step tag c] at sumFits
  have safe : scanStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, pair, curs, idx, seen, acc]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (scanStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (scanStep.fixedEval (readings pub) z).mem =
      Function.update (Function.update z.mem (l.startAddr c.val) (start tag c.val))
        (l.cursors+c.val) (start tag c.val) := by
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, curs, idx, acc, Layout.startAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp hcur => ?_), ?_, ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.cursors+c.val by omega),
      Function.update_of_ne (show a ≠ l.startAddr c.val by unfold Layout.startAddr; omega)]
  · change (scanStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]
  · change (scanStep.fixedEval (readings pub) z).reg 15 = _
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, idx, seen, acc, start_step tag c]

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketPrefix.lean
section

/-! # Executing stable counting-sort header construction in linear work -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clear and count the histogram, reset the accumulator, then prefix-scan the cells. -/
def prefixProgram : Code := (forEach 10 4 clearStep).seq ((forEach 10 3 countStep).seq
  ((Code.constant 15 0).seq (forEach 10 4 scanStep)))

private theorem reset_preserves {l : Layout} {before z : NatState} (p : l.Preserved before z)
    (pub : Arg → ℕ) {r : Reg} (hr : 8 ≤ r.val) :
    l.Preserved before ((Code.constant r 0).fixedEval pub z) :=
  preserved_fixed p _ _ (by simpa [Code.protects] using hr) (fun _ _ _ => rfl)

private theorem run_clear {l : Layout} {w : ℕ} (fit : l.Fits w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (preserved : l.Preserved before (.ofWords s m)) :
    BoundedRun pub mac (forEach 10 4 clearStep) s m (2+l.cells*(clearStep.slots+1)) (fun z =>
      l.Preserved before z ∧ ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = 0) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧
    ∀ c : Fin l.cells, c.val < i → z.mem (l.countAddr c.val) = 0
  apply (forEach_run pub mac 10 4 clearStep l.cells clearStep.slots I s m ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1,fun c => h.2.2 c c.isLt⟩
  · refine ⟨reset_preserves preserved _ (by decide), ?_, fun c hc => by omega⟩
    simp [Code.fixedEval, Code.evalNat]
  · intro i z h
    exact ⟨h.2.1,h.1.ready.2.2.1⟩
  · intro c t mt h
    apply (clearStep_run fit c pub mac t mt h.1 h.2.1).mono le_rfl
    rintro z ⟨p, idx, mem⟩
    refine ⟨p,idx,fun d hd => ?_⟩
    by_cases same : d = c
    · subst d; rw [mem, Function.update_self]
    · have ne : d.val ≠ c.val := fun he => same (Fin.ext he)
      rw [mem, Function.update_of_ne (show l.countAddr d.val ≠ l.countAddr c.val by
        unfold Layout.countAddr; omega)]
      exact h.2.2 d (by omega)

private theorem run_count {l : Layout} {w : ℕ} (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {before : NatState}
    (input : ∀ i, before.mem (l.quads+4*i.val) = (tag i).val)
    (preserved : l.Preserved before (.ofWords s m))
    (cleared : ∀ c : Fin l.cells, readings m (l.countAddr c.val) = 0) :
    BoundedRun pub mac (forEach 10 3 countStep) s m (2+l.rows*(countStep.slots+1)) (fun z =>
      l.Preserved before z ∧ ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧
    ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = prior tag i c
  apply (forEach_run pub mac 10 3 countStep l.rows countStep.slots I s m ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1,fun c => (h.2.2 c).trans (prior_end tag c)⟩
  · refine ⟨reset_preserves preserved _ (by decide), ?_, fun c => (cleared c).trans (prior_zero tag c).symm⟩
    simp [Code.fixedEval, Code.evalNat]
  · intro i z h
    exact ⟨h.2.1,h.1.ready.2.1⟩
  · intro i t mt h
    have hcell : readings mt (l.quads+4*i.val) = (tag i).val := by
      have hi := i.isLt
      apply (h.1.frame _ ?_ ?_).trans (input i)
      · rcases fit.qp with hp|hp <;> omega
      · rcases fit.qc with hc|hc <;> omega
    apply (countStep_run fit tag i pub mac t mt h.1 h.2.1 hcell (h.2.2 _)).mono le_rfl
    rintro z ⟨p,idx,mem⟩
    refine ⟨p,idx,fun c => ?_⟩
    rw [prior_step, mem]
    by_cases same : tag i = c
    · subst c; simp
    · have ne : c.val ≠ (tag i).val := fun he => same (Fin.ext he.symm)
      rw [Function.update_of_ne (show l.countAddr c.val ≠ l.countAddr (tag i).val by
        unfold Layout.countAddr; omega), ite_eq_right same, Nat.add_zero]
      exact h.2.2 c

private theorem run_scan {l : Layout} {w : ℕ} (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {before : NatState} (preserved : l.Preserved before (.ofWords s m))
    (counts : ∀ c : Fin l.cells, readings m (l.countAddr c.val) = count tag c) :
    BoundedRun pub mac ((Code.constant 15 0).seq (forEach 10 4 scanStep)) s m
      (1+(2+l.cells*(scanStep.slots+1))) (l.PrefixReady tag before) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧ z.reg 15 = start tag i ∧
    (∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c) ∧
    ∀ c : Fin l.cells, c.val < i → z.mem (l.startAddr c.val) = start tag c.val ∧
      z.mem (l.cursors+c.val) = start tag c.val
  apply ((Code.constant 15 0).runFixed pub mac s m (by simp [Code.fixedSafe, Code.safeReadOnly])).seq
  intro t mt eq
  apply (forEach_run pub mac 10 4 scanStep l.cells scanStep.slots I t mt ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1, h.2.2.2.1, fun c => (h.2.2.2.2 c c.isLt).1, fun c => (h.2.2.2.2 c c.isLt).2⟩
  · rw [eq]
    refine ⟨reset_preserves (reset_preserves preserved _ (by decide)) _ (by decide), ?_, ?_, counts,
      fun c hc => by omega⟩
    · simp [Code.fixedEval, Code.evalNat]
    · simp (config := {decide := true}) [Code.fixedEval, Code.evalNat, start_zero]
  · intro i z h
    exact ⟨h.2.1, h.1.ready.2.2.1⟩
  · intro c u mu h
    apply (scanStep_run fit tag c pub mac u mu h.1 h.2.1 h.2.2.1 (h.2.2.2.1 c)).mono le_rfl
    rintro z ⟨p,idx,acc,mem⟩
    have hc := c.isLt
    refine ⟨p,idx,acc,?_,?_⟩
    · intro d
      have hd := d.isLt
      have apartC : l.countAddr d.val ≠ l.cursors+c.val := by
        unfold Layout.countAddr
        rcases fit.pc with hh|hh <;> omega
      rw [mem, Function.update_of_ne apartC, Function.update_of_ne
        (show l.countAddr d.val ≠ l.startAddr c.val by unfold Layout.countAddr Layout.startAddr; omega)]
      exact h.2.2.2.1 d
    · intro d hd
      have lim := d.isLt
      have apartS : l.startAddr d.val ≠ l.cursors+c.val := by
        unfold Layout.startAddr
        rcases fit.pc with hh|hh <;> omega
      rw [mem, Function.update_of_ne apartS]
      by_cases same : d = c
      · subst d; simp
      · have ne : d.val ≠ c.val := fun he => same (Fin.ext he)
        have apartD : l.cursors+d.val ≠ l.startAddr c.val := by
          unfold Layout.startAddr
          rcases fit.pc with hh|hh <;> omega
        rw [Function.update_of_ne (show l.startAddr d.val ≠ l.startAddr c.val by unfold Layout.startAddr; omega),
          Function.update_of_ne (show l.cursors+d.val ≠ l.cursors+c.val by omega),
          Function.update_of_ne apartD]
        exact h.2.2.2.2 d (by omega)

/-- The three native passes initialize every directory pair and scatter cursor in linear work.
The source quadruples, output triple arena, and all other caller memory are preserved. -/
theorem prefixProgram_run {w : ℕ} (l : Layout) (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (payload : Fin l.rows → Fin 3 → ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (input : l.Input tag payload (readings m)) :
    BoundedRun pub mac prefixProgram s m (7+19*l.cells+13*l.rows)
      (l.PrefixReady tag (.ofWords s m)) := by
  let before := NatState.ofWords s m
  have p : l.Preserved before before := ⟨ready, rfl, fun _ _ _ => rfl⟩
  have hr := (run_clear fit pub mac s m p).seq (fun t mt h =>
    (run_count fit tag pub mac t mt input.cell h.1 h.2).seq (fun u mu h' =>
      run_scan fit tag pub mac u mu h'.1 h'.2))
  apply hr.mono _ (fun _ h => h)
  change (2+l.cells*(7+1))+((2+l.rows*(12+1))+(1+(2+l.cells*(10+1)))) ≤ _
  omega

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketScatterStep.lean
section

/-! # The fixed ordinary word-RAM scatter of one sparse interval triple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the four source words before storing the three payload words. The cell
cursor is the next record index inside its stable bucket. -/
def scatterStep : Code := .block [
  .constant 24 4,.binary .mul 14 24 13,.binary .add 14 2 14,.load 15 14,
  .binary .add 16 7 15,.load 17 16,.constant 24 3,.binary .mul 18 24 17,.binary .add 18 6 18,
  .constant 11 1,.binary .add 14 14 11,.load 19 14,.binary .add 14 14 11,.load 20 14,
  .binary .add 14 14 11,.load 21 14,
  .store 18 19,.binary .add 18 18 11,.store 18 20,.binary .add 18 18 11,.store 18 21,
  .binary .add 17 17 11,.store 16 17,.binary .add 13 13 11]

/-- The complete shared memory image of one iteration. -/
def scatterWrites (mem : ℕ → ℕ) (base cursor next : ℕ) (p : Fin 3 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update mem base (p 0))
    (base+1) (p 1)) (base+2) (p 2)) cursor next

private theorem fit_addresses {l : Layout} {w : ℕ} (fit : l.Fits w) (i next : Fin l.rows) (c : Fin l.cells) :
    l.quads+4*i.val+3 < 2^w ∧ l.triples+3*next.val+2 < 2^w ∧ l.cursors+c.val < 2^w := by
  have hi := i.isLt; have hn := next.isLt; have hc := c.isLt
  obtain ⟨_,_,_,q,_,t,u,_⟩ := fit
  omega

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (payload : Fin l.rows → Fin 3 → ℕ)

/-- Actual bounded native execution of one scatter row. All persistent registers
and all memory outside its four stores retain their previous values. -/
theorem scatterStep_run (fit : l.Fits w) (i : Fin l.rows) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i.val)
    (input : l.Input tag payload (readings m))
    (cursor : readings m (l.cursors+(tag i).val) = (dest tag i).val) :
    BoundedRun pub macros scatterStep s m scatterStep.slots (fun z =>
      z.reg 13 = i.val+1 ∧ (∀ j : Reg, j.val < 10 → z.reg j = (s j).val) ∧
      z.mem = scatterWrites (readings m) (l.triples+3*(dest tag i).val) (l.cursors+(tag i).val)
        ((dest tag i).val+1) (payload i)) := by
  obtain ⟨hq,_,_,_,ht,hc⟩ := ready
  change readings s 2 = l.quads at hq
  change readings s 6 = l.triples at ht
  change readings s 7 = l.cursors at hc
  change readings s 13 = i.val at idx
  have tagRead := input.cell i
  have f0 : readings m (l.quads+(4*i.val+1)) = payload i 0 := by simpa [Nat.add_assoc] using input.field i 0
  have f1 : readings m (l.quads+(4*i.val+2)) = payload i 1 := by simpa [Nat.add_assoc] using input.field i 1
  have f2 : readings m (l.quads+(4*i.val+3)) = payload i 2 := by simpa [Nat.add_assoc] using input.field i 2
  obtain ⟨qin,tin,cin⟩ := fit_addresses fit i (dest tag i) (tag i)
  have rowFit := fit.rowCount
  have dw := (dest tag i).isLt
  have iw := i.isLt
  have cw := fit.literals
  have hw : w ≠ 0 := by rintro rfl; norm_num at cw
  have safe : scatterStep.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,NatState.ofWords,addressOp,addressOpFits,hq,ht,hc,idx,tagRead,cursor,hw]
    repeat' apply And.intro <;> omega
  apply (scatterStep.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,fun j hj => scatterStep.fixedEval_protected (readings pub) (.ofWords s m) (by decide : scatterStep.protects 10 = true) j hj,?_⟩
  · simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
      addressOp,idx]
  · simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
      addressOp,hq,ht,hc,idx,tagRead,cursor,f0,f1,f2,scatterWrites,Nat.add_assoc]

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketScatter.lean
section

/-! # Stable native scatter into consecutive per-cell triples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An address is outside this half-open allocation. -/
def Outside (a size addr : ℕ) : Prop := addr < a ∨ a+size ≤ addr

private theorem outside_of_apart {a n b m i : ℕ} (h : apart a n b m) (hi : i < n) :
    Outside b m (a+i) := by rcases h with h|h <;> unfold Outside <;> omega

/-- All words outside the two scatter destinations retain their initial contents. -/
def Layout.Unchanged (l : Layout) (before after : ℕ → ℕ) : Prop :=
  ∀ addr, Outside l.triples (3*l.rows) addr → Outside l.cursors l.cells addr → after addr = before addr

theorem Layout.Unchanged.input {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ}
    {before after} {w : ℕ} (h : l.Unchanged before after) (fit : l.Fits w) (input : l.Input tag p before) :
    l.Input tag p after := by
  have eq (i : Fin l.rows) (j : ℕ) (hj : j < 4) :
      after (l.quads+4*i.val+j) = before (l.quads+4*i.val+j) := by
    rw [Nat.add_assoc]
    have lt : 4*i.val+j < 4*l.rows := by have := i.isLt; omega
    exact h _ (outside_of_apart fit.qt lt) (outside_of_apart fit.qc lt)
  refine ⟨fun i => (eq i 0 (by decide)).trans (input.cell i),fun i j => ?_⟩
  rw [Nat.add_assoc,eq i (1+j.val) (by have := j.isLt; omega),← Nat.add_assoc]
  exact input.field i j

private theorem read_other (mem : ℕ → ℕ) (base cursor next addr : ℕ) (p : Fin 3 → ℕ)
    (slot : Outside base 3 addr) (away : addr ≠ cursor) :
    scatterWrites mem base cursor next p addr = mem addr := by
  have h0 : addr ≠ base := by rcases slot with h|h <;> omega
  have h1 : addr ≠ base+1 := by rcases slot with h|h <;> omega
  have h2 : addr ≠ base+2 := by rcases slot with h|h <;> omega
  simp [scatterWrites,Function.update_of_ne,h0,h1,h2,away]

private theorem read_field (mem : ℕ → ℕ) (base cursor next : ℕ) (p : Fin 3 → ℕ)
    (j : Fin 3) (apart : base+j.val ≠ cursor) :
    scatterWrites mem base cursor next p (base+j.val) = p j := by
  fin_cases j <;> simp_all [scatterWrites,Function.update_of_ne]

variable {l : Layout} (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)

/-- At prefix length i the cell cursor is its exclusive base plus the occurrences
read so far. All earlier physical triples are already at their stable addresses. -/
structure ScatterState (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  cursor : ∀ c : Fin l.cells, mem (l.cursors+c.val) = start tag c.val + prior tag i c
  written : ∀ j : Fin l.rows, j.val < i → ∀ k : Fin 3,
    mem (l.triples+3*(dest tag j).val+k.val) = p j k
  other : l.Unchanged before mem

theorem ScatterState.first {before : ℕ → ℕ} (starts : ∀ c : Fin l.cells, before (l.cursors+c.val) = start tag c.val) :
    ScatterState tag p before 0 before :=
  ⟨fun c => by rw [prior_zero,Nat.add_zero,starts],fun _ h => by omega,fun _ _ _ => rfl⟩

theorem ScatterState.next {w : ℕ} (fit : l.Fits w) (i : Fin l.rows) {before mem : ℕ → ℕ}
    (old : ScatterState tag p before i.val mem) :
    ScatterState tag p before (i.val+1) (scatterWrites mem (l.triples+3*(dest tag i).val) (l.cursors+(tag i).val)
      ((dest tag i).val+1) (p i)) := by
  let dst := (dest tag i).val
  have di : dst < l.rows := (dest tag i).isLt
  have sep (j : Fin l.rows) (k : Fin 3) (c : Fin l.cells) : l.triples+3*j.val+k.val ≠ l.cursors+c.val := by
    rw [Nat.add_assoc]
    exact apart_ne fit.tc (by have := j.isLt; have := k.isLt; omega) c.isLt
  constructor
  · intro c
    rw [prior_step]
    by_cases eq : tag i = c
    · subst c
      simp only [scatterWrites,Function.update_self,ite_true,dest_val]
      omega
    · have neq : l.cursors+c.val ≠ l.cursors+(tag i).val := by
        intro h; exact eq (Fin.ext (Nat.add_left_cancel h).symm)
      have out : Outside (l.triples+3*dst) 3 (l.cursors+c.val) := by
        have h := fit.tc; have hc := c.isLt
        rcases h with h|h <;> unfold Outside <;> omega
      rw [read_other mem _ _ _ _ _ out neq,ite_eq_right eq,Nat.add_zero,old.cursor]
  · intro j hj k
    by_cases eq : j = i
    · subst j; exact read_field mem _ _ _ (p i) k (sep (dest tag i) k (tag i))
    · have ne : (dest tag j).val ≠ dst := by
        intro same; exact eq ((dest tag).injective (Fin.ext same))
      have oldi : j.val < i.val := by have := Fin.val_ne_of_ne eq; omega
      have out : Outside (l.triples+3*dst) 3 (l.triples+3*(dest tag j).val+k.val) := by
        have hk := k.isLt; unfold Outside; omega
      rw [read_other mem _ _ _ _ _ out (sep (dest tag j) k (tag i)),old.written j oldi]
  · intro addr ha hb
    have out : Outside (l.triples+3*dst) 3 addr := by rcases ha with h|h <;> unfold Outside <;> omega
    have away : addr ≠ l.cursors+(tag i).val := by have := (tag i).isLt; rcases hb with h|h <;> omega
    exact (read_other mem _ _ _ _ _ out away).trans (old.other addr ha hb)

/-- Scatter the chronological quadruple directory once, copying only its three
actual words per retained interval and charging one constant per input row. -/
def scatter : Code := forEach 13 3 scatterStep

/-- Native postcondition giving exact stable output, final cursors, the untouched
physical source and every unrelated memory address, including both cell header words. -/
theorem scatter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (fit : l.Fits w) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (input : l.Input tag p (readings m)) (starts : ∀ c : Fin l.cells, readings m (l.cursors+c.val) = start tag c.val) :
    BoundedRun pub macros scatter s m (2+l.rows*(scatterStep.slots+1)) (fun z =>
      l.Ready z ∧ z.reg 0 = (s 0).val ∧ ScatterState tag p (readings m) l.rows z.mem) := by
  let I (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.reg 0 = (s 0).val ∧
    ScatterState tag p (readings m) i z.mem
  have init : I 0 ((Code.constant 13 0).fixedEval (readings pub) (.ofWords s m)) := by
    simpa (config := {decide := true}) [I,Layout.Ready,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using
      And.intro ready (ScatterState.first tag p starts)
  have step (i : Fin l.rows) (t : Bank w) (mt : Memory w) (h : I i.val (.ofWords t mt)) :
      BoundedRun pub macros scatterStep t mt scatterStep.slots (I (i.val+1)) := by
    obtain ⟨rd,idx,r0,prev⟩ := h
    have cursor := (prev.cursor (tag i)).trans (dest_val tag i).symm
    apply (scatterStep_run pub macros l tag p fit i t mt rd idx (prev.other.input fit input) cursor).mono le_rfl
    rintro z ⟨idx',low,mem⟩
    refine ⟨?_,idx',(low 0 (by decide)).trans r0,mem ▸ prev.next tag p fit i⟩
    rcases rd with ⟨a,b,c,d,e,f⟩
    exact ⟨(low 2 (by decide)).trans a,(low 3 (by decide)).trans b,(low 4 (by decide)).trans c,
      (low 5 (by decide)).trans d,(low 6 (by decide)).trans e,(low 7 (by decide)).trans f⟩
  apply (forEach_run pub macros 13 3 scatterStep l.rows scatterStep.slots I s m init
    (fun _ _ h => ⟨h.2.1,h.1.2.1⟩) step).mono le_rfl
  exact fun _ h => ⟨h.1,h.2.2.1,h.2.2.2⟩

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketProgram.lean
section

/-! # The actual linear-time stable bucket program on the sparse input fragment stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM


/-- The same fixed evaluator code reads the real controller, constructs its cell
headers and writes every occupied input interval exactly once. -/
def program : Code := setup.seq (prefixProgram.seq scatter)

/-- Native postcondition of the three passes on the initialized physical memory. -/
structure Result (l : Layout) (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)
    (before z : NatState) : Prop where
  ready : l.Ready z
  root : z.reg 0 = before.reg 0
  starts : ∀ c : Fin l.cells, z.mem (l.pairs+2*c.val) = start tag c.val
  counts : ∀ c : Fin l.cells, z.mem (l.pairs+2*c.val+1) = count tag c
  cursors : ∀ c : Fin l.cells, z.mem (l.cursors+c.val) = start tag c.val + count tag c
  fields : ∀ i : Fin l.rows, ∀ j : Fin 3, z.mem (l.triples+3*(dest tag i).val+j.val) = p i j
  other : ∀ a, Outside l.pairs (2*l.cells) a → Outside l.triples (3*l.rows) a →
    Outside l.cursors l.cells a → z.mem a = before.mem a

/-- Reading a cell's contiguous output slice yields exactly its original
subsequence of triples, in the order supplied by the native fragment emitter. -/
theorem Result.stable {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ} {before z}
    (h : Result l tag p before z) (c : Fin l.cells) :
    (List.finRange (count tag c)).map (fun k => fun j : Fin 3 =>
      z.mem (l.triples+3*(start tag c.val+k.val)+j.val)) =
        ((List.finRange l.rows).filter (fun i => tag i = c)).map p := by
  rw [← stable_cell tag p c]
  apply List.map_congr_left
  intro k _
  funext j
  have hr := h.fields ((dest tag).symm (cellPos tag c k)) j
  rwa [Equiv.apply_symm_apply,cellPos_val] at hr

private theorem prefixInput {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ}
    {w : ℕ} {z before : NatState} (fit : l.Fits w) (h : l.PrefixReady tag before z)
    (input : l.Input tag p before.mem) : l.Input tag p z.mem := by
  have read (i : Fin l.rows) (j : ℕ) (hj : j < 4) :
      z.mem (l.quads+4*i.val+j) = before.mem (l.quads+4*i.val+j) := by
    have bound : 4*i.val+j < 4*l.rows := by have := i.isLt; omega
    rw [Nat.add_assoc]
    exact h.frame _ (outside_of_apart fit.qp bound) (outside_of_apart fit.qc bound)
  refine ⟨fun i => (read i 0 (by decide)).trans (input.cell i),fun i j => ?_⟩
  rw [Nat.add_assoc,read i (1+j.val) (by have := j.isLt; omega),← Nat.add_assoc]
  exact input.field i j

/-- The fully linked code has a constant cost per occupied fragment and per cell,
with no cost proportional to the logical input width or sparse address gaps. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ) (frame ctl : ℕ)
    (fit : l.Fits w) (input : l.Input tag p (readings m)) (addr : readings pub 0 = frame)
    (hdr : l.Header frame ctl (readings m)) (fr : frame+92 < 2^w) (cr : ctl+33 < 2^w) :
    BoundedRun pub macros program s m (31+19*l.cells+38*l.rows) (Result l tag p (.ofWords s m)) := by
  have load := setup_run pub macros s m l frame ctl addr hdr fr cr
  have all := load.seq (Q:=Result l tag p (.ofWords s m)) (t:=(7+19*l.cells+13*l.rows)+(2+l.rows*(scatterStep.slots+1)))
    (fun b mb header => by
      obtain ⟨rd,root,mem⟩ := header
      change readings mb = readings m at mem
      have inp : l.Input tag p (readings mb) := mem ▸ input
      apply (prefixProgram_run l fit tag p pub macros b mb rd inp).seq
      intro c mc pf
      have pass := scatter_run tag p pub macros fit c mc pf.ready (prefixInput fit pf inp) pf.cursors
      apply pass.mono le_rfl
      rintro z ⟨endReady,endRoot,h⟩
      have keep (k : Fin l.cells) (offset : ℕ) (ho : offset < 2) :
          z.mem (l.pairs+2*k.val+offset) = readings mc (l.pairs+2*k.val+offset) := by
        have bound : 2*k.val+offset < 2*l.cells := by have := k.isLt; omega
        rw [Nat.add_assoc]
        exact h.other _ (outside_of_apart fit.pt bound) (outside_of_apart fit.pc bound)
      refine ⟨endReady,endRoot.trans (pf.root.trans root),?_,?_,?_,fun i => h.written i i.isLt,?_⟩
      · intro k
        have base := pf.starts k
        change readings mc (l.startAddr k.val) = _ at base
        rw [Layout.startAddr,← two_mul] at base
        exact (keep k 0 (by decide)).trans base
      · intro k
        have b := pf.counts k
        change readings mc (l.countAddr k.val) = _ at b
        rw [Layout.countAddr,← two_mul] at b
        exact (keep k 1 (by decide)).trans b
      · intro k
        rw [h.cursor,prior_end]
      · intro a pa ta ca
        exact (h.other a ta ca).trans ((pf.frame a pa ca).trans (congrFun mem a)))
  apply all.mono _ (fun _ h => h)
  change 22+((7+19*l.cells+13*l.rows)+(2+l.rows*(24+1))) ≤ _
  omega

/-- All passes are ordinary deterministic native instructions and reach the
enclosing evaluator's continuation. -/
theorem program_control : program.deterministic = true ∧ program.withoutAccept = true := by decide

/-- Every chronological step is positive and consumes no private choice bit. -/
theorem program_unsigned : program.unsigned = true := by decide

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketWordImage.lean
section

/-! # Every memory word after the stable fragment bucket

The bucket program writes two header words per cell, three fragment fields
per sorted row, and a cursor per cell. This gives a single computed RAM image
for the following task builder, including the words outside all three tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (fields : Fin l.rows → Fin 3 → ℕ)

/-- Complete physical output of the stable bucket, as a function of the input
memory, the directed owner tags and the three actual fragment fields. -/
def Layout.wordImage (before : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : l.pairs ≤ a ∧ a < l.pairs+2*l.cells then
    let c : Fin l.cells := ⟨(a-l.pairs)/2,by omega⟩
    if (a-l.pairs)%2=0 then start tag c.val else count tag c
  else if h : l.triples ≤ a ∧ a < l.triples+3*l.rows then
    let i : Fin l.rows := ⟨(a-l.triples)/3,by omega⟩
    let j : Fin 3 := ⟨(a-l.triples)%3,Nat.mod_lt _ (by decide)⟩
    fields ((dest tag).symm i) j
  else if h : l.cursors ≤ a ∧ a < l.cursors+l.cells then
    let c : Fin l.cells := ⟨a-l.cursors,by omega⟩
    start tag c.val + count tag c
  else before a

/-- The native bucket result fixes the complete word memory used by all
subsequent stages, including when either of the output tables is empty. -/
theorem Result.memory {before after : NatState} (result : Result l tag fields before after) :
    after.mem = l.wordImage tag fields before.mem := by
  funext a
  unfold Layout.wordImage
  split
  · rename_i h
    let c : Fin l.cells := ⟨(a-l.pairs)/2,by omega⟩
    split
    · rename_i even
      have pos : l.pairs+2*c.val=a := by dsimp [c]; omega
      exact (congrArg after.mem pos.symm).trans (result.starts c)
    · rename_i odd
      have pos : l.pairs+2*c.val+1=a := by dsimp [c]; omega
      exact (congrArg after.mem pos.symm).trans (result.counts c)
  · rename_i noHeader
    split
    · rename_i h
      let i : Fin l.rows := ⟨(a-l.triples)/3,by omega⟩
      let j : Fin 3 := ⟨(a-l.triples)%3,Nat.mod_lt _ (by decide)⟩
      have word := result.fields ((dest tag).symm i) j
      rw [Equiv.apply_symm_apply] at word
      have pos : l.triples+3*i.val+j.val=a := by dsimp [i,j]; omega
      exact (congrArg after.mem pos.symm).trans word
    · rename_i noTriple
      split
      · rename_i h
        let c : Fin l.cells := ⟨a-l.cursors,by omega⟩
        have pos : l.cursors+c.val=a := by dsimp [c]; omega
        exact (congrArg after.mem pos.symm).trans (result.cursors c)
      · rename_i noCursor
        apply result.other
        all_goals unfold Outside; omega

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyCountChecked.lean
section

/-! # Reindexing an accepted private count into the absolute external report bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.TapeWord CellSparse DiagonalTallyCellReports

private theorem word_eq_value (bank : ℕ → Bool) (xs : List ℕ) :
    CellSparse.word bank xs=value (xs.map bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : bank a <;> simp [CellSparse.word,value,e,ih]

/-- The native count operand of a passing cell counts the corresponding observed
ID at its absolute external addresses. The cell check itself uses private-bank indices. -/
theorem Frame.count_pair_checked (f : Frame) (g : Fin f.gadgets) (base : ℕ) (bank : ℕ → Bool)
    (D : Directory) (fields : D.reportedCounts=countFields base f.gadgets f.width)
    (obs : List (Bool × Option ℕ)) (valid : countsValid bank D.reportedCounts obs) :
    (f.countRow g (fun j => bank (base+g.val*f.width+j.val))).pair =
      (f.parameters+g.val,(obs.filterMap Prod.snd).count g.val) := by
  rw [fields] at valid
  let a : Fin (countFields base f.gadgets f.width).length := ⟨g.val,by simp⟩
  have hg := valid.2 a
  simp [a,word_eq_value,countFields,List.map_ofFn,Function.comp_def] at hg
  rw [f.count_pair,hg]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end
