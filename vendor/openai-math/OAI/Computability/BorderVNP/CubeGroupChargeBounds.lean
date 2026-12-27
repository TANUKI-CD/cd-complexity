-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeFirstMinimum
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import Mathlib.Data.Sym.Card
import OAI.Computability.BorderVNP.CubeCableChoice
import Mathlib.Data.Sym.Sym2.Order

-- OAI/Computability/BorderVNP/CubePhysicalDeclaration.lean
section

/-! # Declaring the pair rows for the selected physical cube packets

A packet contributes to the row indexed by the two symbols of its subcube
at the proposed grouping coordinate. A singleton contributes to the row of
its own two endpoint symbols, which can coincide. For each candidate cut
the count uses the actual selected edge widths, independently of the
proposed grouping. Consequently the declared least minimizer and every row
entry are uniquely forced on each passing computation path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Each entity to which one public declaration row is assigned. -/
abbrev Item (n d blocks width : ℕ) := Packet n d blocks ⊕ SingleSlot n d blocks width

/-- The unordered pair of groups for a packet or singleton. The diagonal
rows retain the singleton wires with co-located endpoint groups. -/
def itemRow {width : ℕ} (i : Fin (n+1)) : Item n d blocks width → Sym2 (Fin d)
  | .inl p => Sym2.mk (p.1.1 i).val.1 (p.1.1 i).val.2
  | .inr z => Sym2.mk (z.1.val.1 i) (z.1.val.2 i)

/-- The actual label of each cube vertex belongs to the packet's symbol row. -/
theorem vertex_mem_row {width : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) (v : Vertex (n+1)) :
    vertexLabel p v i ∈ itemRow i (.inl p : Item n d blocks width) := by
  simp only [itemRow, Sym2.mem_iff, vertexLabel]
  split <;> simp

/-- Both original endpoint symbols of a singleton belong to its single assigned row. -/
theorem singleton_mem_row {width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) :
    z.1.val.1 i ∈ itemRow i (.inr z : Item n d blocks width) ∧
      z.1.val.2 i ∈ itemRow i (.inr z : Item n d blocks width) :=
  ⟨Sym2.mem_mk_left .., Sym2.mem_mk_right ..⟩

/-- A selected packet contributes precisely its internal edges in the cut
direction. A retained singleton contributes its one bit if its symbols differ. -/
def crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Item n d blocks (h*b) → Fin (n+1) → ℕ
  | .inl p, j => ∑ v : Vertex (n+1), payload (onEdge s) (select p).2 (v,j)
  | .inr z, j => (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat

/-- Counting all internal cube edges whose placed labels differ gives the
packet's declared directional contribution. -/
theorem packet_crossCount (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ e : Edge (n+1),
      if vertexLabel p (head e) j ≠ vertexLabel p e.1 j then payload (onEdge s) (select p).2 e else 0 := by
  simp [crossCount, vertexLabel_head_eq_iff, Fintype.sum_prod_type]

/-- Total actual width crossing a candidate coordinate. -/
def cutWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) : ℕ :=
  ∑ a : Item n d blocks (h*b), crossCount b s select a j

/-- The public tie-breaking choice of the first minimum directional width. -/
def chosen (b s : ℕ) (select : Packet n d blocks → Selector n K h) : Fin (n+1) :=
  firstMinimum (cutWidth b s select)

/-- Coordinate and all unordered symbol-pair row lengths advertised on the broadcast. -/
abbrev LengthDeclaration (n d : ℕ) :=
  Fin (n+1) × (Sym2 (Fin d) → Fin (n+1) → ℕ)

/-- The actual public checks for a profile's selected packet summands. -/
def passesLengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) : Prop :=
  passes itemRow (crossCount b s select) D

/-- The column totals of any proposed coordinate are independent of that
proposal and equal the actual number of crossing bits. -/
theorem sum_pair_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) :
    (∑ r : Sym2 (Fin d), subtotals itemRow (crossCount b s select) i r j) =
      cutWidth b s select j :=
  sum_subtotals _ _ _ _

/-- The passing declaration has exactly the first minimum and the local rows
computed from the selected summands, including all same-symbol rows. -/
theorem passesLengths_iff (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) :
    passesLengths b s select D ↔
      D = (chosen b s select, subtotals itemRow (crossCount b s select) (chosen b s select)) := by
  constructor
  · rintro ⟨hrows,hmin⟩
    have hi : D.1 = chosen b s select := by
      simpa only [hrows,sum_pair_lengths,chosen] using hmin
    exact Prod.ext hi (by ext r j; rw [hrows,hi])
  · rintro rfl
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [sum_pair_lengths, chosen]

/-- For every tuple of packet selectors there is precisely one passing row
array and grouping coordinate. This does not change the number of paths. -/
theorem existsUnique_lengths (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    ∃! D : LengthDeclaration n d, passesLengths b s select D :=
  existsUnique_declaration _ _

/-- Every packet meets two different symbols in the proposed grouping, even
when its orientation is reversed or its selected internal width is zero. -/
theorem packet_row_not_diag {width : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) :
    ¬(itemRow i (.inl p : Item n d blocks width)).IsDiag := by
  rw [itemRow, Sym2.mk_isDiag_iff]
  exact (p.1.1 i).property.ne

/-- A same-symbol declaration row has no bits crossing that grouping cut.
It can still contain local singleton slots or data. -/
theorem diagonal_row_width (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (r : Sym2 (Fin d)) (hr : r.IsDiag) :
    subtotals itemRow (crossCount b s select) i r i = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases he : itemRow i a = r
  · rw [ite_eq_left he]
    rw [← he] at hr
    cases a with
    | inl p => exact (packet_row_not_diag i p hr).elim
    | inr z =>
      rw [itemRow, Sym2.mk_isDiag_iff] at hr
      simp [crossCount,hr]
  · exact ite_eq_right he

/-- The length of the selector prefix in a pair's shared list. This depends on
the grouping coordinate and packet family but not on the actual selector words. -/
def rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d)) : ℕ :=
  ∑ p : Packet n d blocks, if itemRow i (.inl p : Item n d blocks 0) = r
    then VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h else 0

/-- Selector broadcasts occur only in off-diagonal symbol rows. -/
theorem diagonal_row_selectors (n d blocks K h : ℕ) (i : Fin (n+1)) (r : Sym2 (Fin d))
    (hr : r.IsDiag) : rowSelectorBits n d blocks K h i r = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right fun e => packet_row_not_diag i p (e ▸ hr)

/-- Summing the row selector lengths counts precisely one fixed-width selector
word per packet. -/
theorem sum_rowSelectorBits (n d blocks K h : ℕ) (i : Fin (n+1)) :
    (∑ r, rowSelectorBits n d blocks K h i r) =
      Fintype.card (Packet n d blocks) * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  rw [Finset.sum_comm]
  simp

/-- All local checks force every advertised row entry to fit inside its
physical column width. -/
theorem declared_entry_le (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) (r : Sym2 (Fin d)) (j : Fin (n+1)) :
    D.2 r j ≤ cutWidth b s select j := by
  rw [hp.1 r j, ← sum_pair_lengths b s select D.1 j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) D.1 row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-- Attach the unique passing declaration to each original path. The path's
selector tuple determines all rows and the coordinate. Forgetting the
declaration is the exact inverse, even when several paths choose equal selectors. -/
def declareEquiv {A : Type*} (b s : ℕ) (selectors : A → Packet n d blocks → Selector n K h) :
    A ≃ ((a : A) × {D : LengthDeclaration n d // passesLengths b s (selectors a) D}) where
  toFun a := ⟨a, ⟨_, (passesLengths_iff b s (selectors a) _).mpr rfl⟩⟩
  invFun := Sigma.fst
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨a,D⟩
    exact congrArg (Sigma.mk a) (Subtype.ext ((passesLengths_iff _ _ _ _).mp D.property).symm)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalDeclarationBudget.lean
section

/-! # The physical communication budget for the declared cut

The singleton bits are enumerated once for each ordered label pair and each
padded offset. Packet contributions come from the widths of the edges of the
selected ordinary summand. Identifying the two finite sums with the loads of
Section 8.2 applies (8.1) to the concrete least minimizing coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical BigOperators

/-- Counting the individual retained bit slots that change the coordinate
is exactly the singleton load defined by counting destinations per source. -/
theorem singleSlot_cross_sum (n d blocks width : ℕ) (j : Fin (n+1)) :
    (∑ z : SingleSlot n d blocks width, (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) =
      singletonLoad n d blocks width j := by
  let single (p : Label (n+1) d × Label (n+1) d) := ¬∀ i, p.1 i ≠ p.2 i
  let cost (p : Label (n+1) d × Label (n+1) d) := (blocks*width) * (decide (p.1 j ≠ p.2 j)).toNat
  change (∑ z : {p // single p} × Fin (blocks*width), (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) = _
  rw [Fintype.sum_prod_type]
  change (∑ p : {p // single p}, ∑ _ : Fin (blocks*width), (decide (p.val.1 j ≠ p.val.2 j)).toNat) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ z : {p // single p}, cost z.val) = _
  rw [← Finset.sum_subtype (p := single) (Finset.univ.filter single) (fun _ => by simp) cost,
    Finset.sum_filter, Fintype.sum_prod_type]
  unfold singletonLoad
  apply Finset.sum_congr rfl
  intro u _
  have hc : ((singletons u).filter fun v => u j ≠ v j).card =
      ∑ v ∈ singletons u, if u j ≠ v j then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun v : Label (n+1) d => u j ≠ v j) (singletons u)).symm
  rw [hc, Finset.mul_sum, singletons, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  change (if single (u,v) then cost (u,v) else 0) =
    (if ∃ i, v i = u i then blocks*width*(if u j ≠ v j then 1 else 0) else 0)
  have hs : single (u,v) ↔ ∃ i, v i = u i := by simp [single, eq_comm]
  by_cases ha : single (u,v)
  · rw [ite_eq_left ha, ite_eq_left (hs.mp ha)]
    by_cases he : u j = v j <;> simp [cost, he]
  · rw [ite_eq_right ha, ite_eq_right (mt hs.mpr ha)]

variable {n d blocks K h : ℕ}

/-- The width computed by the physical declaration is the sum of the actual
selected edge load and the retained singleton load. -/
theorem cutWidth_eq_load (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    (cutWidth b s select j : ℝ) =
      edgeLoad (fun p e => (payload (onEdge s) (select p).2 e : ℝ)) j + singletonLoad n d blocks (h*b) j := by
  unfold cutWidth
  rw [Fintype.sum_sum_type]
  simp only [crossCount, singleSlot_cross_sum, edgeLoad, Nat.cast_add, Nat.cast_sum]

/-- Equation (8.1) for the grouping coordinate in the unique passing physical
declaration, including one fixed selector encoding per packet. -/
theorem chosen_coordinate_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ)) :
    (cutWidth b s select (chosen b s select) : ℝ) +
        ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := coordinate_budget n d blocks (h*b) hd hη
    (fun p e => (payload (onEdge s) (select p).2 e : ℝ))
    (fun _ => (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ))
    (fun p => hwidth (select p).2) (fun _ => hsel)
  rw [← cutWidth_eq_load b s select i] at hi
  have hm : cutWidth b s select (chosen b s select) ≤ cutWidth b s select i := firstMinimum_le _ i
  exact (add_le_add_left (Nat.cast_le.mpr hm) _).trans hi

/-- Every field admits arbitrarily large block widths and ordinary antipodal
packet identities whose true selectors satisfy the physical declaration budget
for every positive alphabet size and every block count. -/
theorem exists_identity_with_chosen_budget (F : Type*) [Field F] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h ∧
      ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
        (cutWidth b s select (chosen b s select) : ℝ) +
          ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
        padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hident, hsel, hw⟩ := antipodal_wire_identity F n B η hη
  exact ⟨b, h, K, s, hB, hb, hK, hident,
    fun _ _ hd select => chosen_coordinate_budget b s select hd hη.le hw hsel⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPackets.lean
section

/-! # Enumerating the packets assigned to a single unordered row

Fixing the two symbols at the grouping coordinate leaves one pair of symbols
at each other coordinate, an orientation, and a block. A numeric counter scans
those fields in mixed radix. Its only rejected counters have an equal or
decreasing symbol pair. Thus the scan cost uses just the remaining coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Number of counter positions scanned for one strict symbol row. -/
def packetTrials (n d blocks : ℕ) : ℕ := (d*d)^n * 2 * blocks

variable {n d blocks : ℕ}

/-- The explicit mixed-radix fields. The block is least significant, followed
by the orientation bit and the pairs at the other coordinates in order. -/
def packetDigits (n d blocks : ℕ) : Fin (packetTrials n d blocks) ≃
    ((Fin n → Fin d × Fin d) × Bool) × Fin blocks :=
  let pairs : Fin ((d*d)^n) ≃ (Fin n → Fin d × Fin d) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv.symm)
  finProdFinEquiv.symm.trans
    ((finProdFinEquiv.symm.trans (pairs.prodCongr finTwoEquiv)).prodCongr (Equiv.refl _))

/-- Validity is checked on just the remaining coordinates. -/
def packetTrialValid (t : Fin (packetTrials n d blocks)) : Prop :=
  ∀ j, ((packetDigits n d blocks t).1.1 j).1 < ((packetDigits n d blocks t).1.1 j).2

instance (t : Fin (packetTrials n d blocks)) : Decidable (packetTrialValid t) :=
  inferInstanceAs (Decidable (∀ j, ((packetDigits n d blocks t).1.1 j).1 <
    ((packetDigits n d blocks t).1.1 j).2))

/-- The arithmetic readout for every field of the counter. -/
theorem packetDigits_values (t : Fin (packetTrials n d blocks)) :
    let x := packetDigits n d blocks t
    x.2.val = t.val % blocks ∧
    x.1.2 = decide (t.val / blocks % 2 = 1) ∧
    ∀ j : Fin n, let v := t.val / blocks / 2 / (d*d)^j.val % (d*d)
                 (x.1.1 j).1.val = v / d ∧ (x.1.1 j).2.val = v % d := by
  refine ⟨rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
  change ((_ : Fin 2) == 1) = _
  rw [Bool.eq_iff_iff]
  simp [Fin.ext_iff, Fin.modNat, Fin.divNat]

/-- Valid counter positions correspond bijectively to packets whose grouping
coordinate is the designated strict pair. The inverse removes that coordinate
and encodes the remaining digits. -/
def packetRowEquiv (i : Fin (n+1)) (s : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃
      {p : Packet n d blocks // p.1.1 i = s} where
  toFun t :=
    let x := packetDigits n d blocks t.val
    ⟨((i.insertNth (α := fun _ => Symbols d) s (fun j => ⟨x.1.1 j, t.property j⟩), x.1.2), x.2),
      by simp only [Fin.insertNth_apply_same]⟩
  invFun p :=
    let x := (((fun j => (p.val.1.1 (i.succAbove j)).val), p.val.1.2), p.val.2)
    ⟨(packetDigits n d blocks).symm x, by
      intro j
      simp only [Equiv.apply_symm_apply]
      exact (p.val.1.1 (i.succAbove j)).property⟩
  left_inv t := by
    apply Subtype.ext
    apply (packetDigits n d blocks).injective
    simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove]
  right_inv p := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change i.insertNth (α := fun _ => Symbols d) s (i.removeNth p.val.1.1) = p.val.1.1
    exact (Fin.insertNth_eq_iff (α := fun _ => Symbols d)).mpr ⟨p.property.symm, rfl⟩

/-- The executable owned-row scan skips precisely the invalid digits. -/
def packetTrial (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    Option (Packet n d blocks) :=
  if h : packetTrialValid t then some (packetRowEquiv i s ⟨t,h⟩).val else none

/-- An unordered row test on a packet is the same as comparing its increasing
coordinate pair with the row's increasing representative. -/
theorem packet_itemRow_eq_iff {width : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (p : Packet n d blocks) :
    itemRow i (.inl p : Item n d blocks width) = Sym2.mk s.val.1 s.val.2 ↔ p.1.1 i = s := by
  change Sym2.mk _ _ = Sym2.mk _ _ ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h₁,h₂⟩)
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · have h := (p.1.1 i).property
      rw [h₁, h₂] at h
      exact (s.property.not_gt h).elim
  · intro h
    exact Or.inl ⟨congrArg (fun v : Symbols d => v.val.1) h,
      congrArg (fun v : Symbols d => v.val.2) h⟩

/-- The scan returns each physical packet assigned to this row exactly once
and emits no packet from a different row. -/
theorem packetTrial_exactly_once {width : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (p : Packet n d blocks) :
    (∃! t, packetTrial i s t = some p) ↔
      itemRow i (.inl p : Item n d blocks width) = Sym2.mk s.val.1 s.val.2 := by
  rw [packet_itemRow_eq_iff]
  constructor
  · rintro ⟨t,ht,_⟩
    unfold packetTrial at ht
    split at ht
    · exact (Option.some.inj ht) ▸ (packetRowEquiv i s ⟨t,‹_›⟩).property
    · contradiction
  · intro hp
    let u := (packetRowEquiv (blocks := blocks) i s).symm ⟨p,hp⟩
    have hu : packetRowEquiv i s u = ⟨p,hp⟩ := Equiv.apply_symm_apply ..
    refine ⟨u.val, ?_, ?_⟩
    · simp only [packetTrial, dite_eq_left u.property, hu]
    · intro t ht
      unfold packetTrial at ht
      split at ht
      · rename_i hv
        have he : packetRowEquiv i s ⟨t,hv⟩ = packetRowEquiv i s u :=
          hu ▸ Subtype.ext (Option.some.inj ht)
        exact congrArg Subtype.val ((packetRowEquiv i s).injective he)
      · contradiction

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedPacketCount.lean
section

/-! # The closed selector length of a symbol row

Fixing the increasing symbol pair removes precisely one cube coordinate.
Every remaining coordinate contributes one of the two-element symbol sets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Number of increasing coordinate pairs of alphabet symbols. -/
theorem card_symbols (d : ℕ) : Fintype.card (Symbols d) = d.choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin]
    using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin d)))

private def fixedPackets (i : Fin (n+1)) (s : Symbols d) :
    (((Fin n → Symbols d) × Bool) × Fin blocks) ≃ {p : Packet n d blocks // p.1.1 i = s} where
  toFun x := ⟨((i.insertNth (α := fun _ => Symbols d) s x.1.1, x.1.2),x.2), by simp⟩
  invFun p := ((i.removeNth p.val.1.1,p.val.1.2),p.val.2)
  left_inv x := by simp only [Fin.removeNth_insertNth]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact Fin.insertNth_eq_iff.mpr ⟨p.property.symm,rfl⟩

/-- The strict row contains exactly one packet for each combination of other
coordinate pairs, orientation and block. -/
theorem card_packets_row (i : Fin (n+1)) (s : Symbols d) :
    Fintype.card {p : Packet n d blocks // p.1.1 i = s} = 2*blocks*(d.choose 2)^n := by
  rw [← Fintype.card_congr (fixedPackets i s)]
  simp [card_symbols, Nat.mul_comm, Nat.mul_assoc]

/-- The exact selector prefix in each off-diagonal row; its length is independent
of the selected packet summands and the grouping coordinate. -/
theorem strict_rowSelectorBits (K h : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    rowSelectorBits n d blocks K h i (Sym2.mk s.val.1 s.val.2) =
      2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  simp_rw [packet_itemRow_eq_iff i s]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_packets_row]
  rfl

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalDeclarationWords.lean
section

/-! # Fixed binary words for the physical length declaration

Before reading any selectors, all parties know a uniform upper bound on every
advertised row length. The coordinate and all row entries are encoded by
fixed-width words. Every selector tuple admits exactly one passing broadcast
bit assignment, even when the available code space exceeds the legal range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.MotifBase VPVNP.RAMSerialization
open scoped Classical

variable {n d blocks K h : ℕ}

/-- Public bound on any column, independent of the choices of summands. -/
def declarationCap (n d blocks b h s : ℕ) : ℕ :=
  Fintype.card (Packet n d blocks)*(h*s) + Fintype.card (SingleSlot n d blocks (h*b))

/-- Every directional width is bounded by the sum of all selected supply-edge
widths and all retained singleton slots. The latter upper bound is public. -/
theorem cutWidth_le_cap (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    cutWidth b s select j ≤ declarationCap n d blocks b h s := by
  have packet (p : Packet n d blocks) : crossCount b s select (.inl p) j ≤ h*s := by
    rw [packet_crossCount]
    calc
      _ ≤ ∑ e, payload (onEdge s) (select p).2 e :=
        Finset.sum_le_sum fun _ _ => by split <;> omega
      _ = h*s := by unfold payload; rw [Finset.sum_comm]; simp [onEdge]
  have single (z : SingleSlot n d blocks (h*b)) : crossCount b s select (.inr z) j ≤ 1 :=
    Bool.toNat_le _
  rw [cutWidth, Fintype.sum_sum_type]
  simpa only [declarationCap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_one] using
    Nat.add_le_add (Finset.sum_le_sum (s := (Finset.univ : Finset (Packet n d blocks))) (fun p _ => packet p))
      (Finset.sum_le_sum (s := (Finset.univ : Finset (SingleSlot n d blocks (h*b)))) (fun z _ => single z))

/-- One raw fixed-width binary word for a public range of size `limit`. -/
abbrev Code (limit : ℕ) := Fin (Nat.clog 2 limit) → Bool

/-- Decode a raw public word, including the integers outside the intended range. -/
def readCode (limit : ℕ) (a : Code limit) : ℕ := ((wordBits _).symm a).val

/-- Encode an in-range integer in the fixed number of binary places. -/
def writeCode (limit x : ℕ) (hx : x < limit) : Code limit :=
  wordBits _ ⟨x, hx.trans_le (Nat.le_pow_clog (by decide : 1 < 2) limit)⟩

private theorem read_write (limit x : ℕ) (hx : x < limit) :
    readCode limit (writeCode limit x hx) = x := by simp [readCode, writeCode]

private theorem read_injective (limit : ℕ) : Function.Injective (readCode limit) :=
  Fin.val_injective.comp (wordBits (Nat.clog 2 limit)).symm.injective

/-- A broadcast of one coordinate and one word for each symbol row and each cut. -/
abbrev Broadcast (n d cap : ℕ) :=
  Code (n+1) × (Sym2 (Fin d) → Fin (n+1) → Code (cap+1))

/-- Check the coordinate's range, decode all row entries, and run the genuine
physical declaration checks. Those checks reject surplus row codes as well. -/
def passesBroadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (a : Broadcast n d (declarationCap n d blocks b h s)) : Prop :=
  ∃ i : Fin (n+1), readCode _ a.1 = i.val ∧
    passesLengths b s select (i,fun r j => readCode _ (a.2 r j))

/-- The unique candidate that the local row checks and least-minimizer check
accept. The width and position of every field are fixed before the selectors. -/
def broadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    Broadcast n d (declarationCap n d blocks b h s) :=
  let i := chosen b s select
  let D : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  have hp : passesLengths b s select D := (passesLengths_iff ..).mpr rfl
  (writeCode _ i.val i.isLt, fun r j => writeCode _ (D.2 r j)
    (Nat.lt_succ_of_le ((declared_entry_le b s select D hp r j).trans (cutWidth_le_cap b s select j))))

/-- Equality of raw broadcasts follows from the values of every checked word. -/
theorem passesBroadcast_iff (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (a : Broadcast n d (declarationCap n d blocks b h s)) :
    passesBroadcast b s select a ↔ a = broadcast b s select := by
  constructor
  · rintro ⟨i,hi,hp⟩
    have he := (passesLengths_iff b s select _).mp hp
    have hrow := congrArg Prod.snd he
    have hic : i = chosen b s select := congrArg Prod.fst he
    apply Prod.ext
    · apply read_injective
      simpa only [broadcast,read_write,hic] using hi
    · funext r j
      apply read_injective
      simpa only [broadcast,read_write] using congrFun (congrFun hrow r) j
  · rintro rfl
    refine ⟨chosen b s select, ?_, ?_⟩
    · simp only [broadcast,read_write]
    · apply (passesLengths_iff ..).mpr
      simp only [broadcast,read_write]

/-- Precisely one passing raw bit assignment exists, including for singleton
or empty row ranges and non-power-of-two numbers of groups. -/
theorem unique_passing_broadcast (b s : ℕ) (select : Packet n d blocks → Selector n K h) :
    ∃! a : Broadcast n d (declarationCap n d blocks b h s), passesBroadcast b s select a :=
  ⟨broadcast b s select, (passesBroadcast_iff ..).mpr rfl,
    fun _ ha => (passesBroadcast_iff ..).mp ha⟩

/-- Guessing all physical declaration words and rejecting invalid broadcasts
preserves every original path weight exactly once. -/
theorem sum_passing_broadcast {R : Type*} [AddCommMonoid R]
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (w : R) :
    (∑ a : Broadcast n d (declarationCap n d blocks b h s),
      if passesBroadcast b s select a then w else 0) = w := by
  simp [passesBroadcast_iff]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalScheduleBudget.lean
section

/-! # Bound on the lengths actually read from the broadcast

Each pair reserves its selector prefix followed by its crossing words.
For a passing raw broadcast their sum is bounded by equation (8.1).
The bound concerns the decoded fields used for the physical schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- The sum of reserved row lengths agrees exactly with the selected cut
and the single selector word used by each packet. -/
theorem reserved_sum (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ r, (D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r)) =
      cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  obtain rfl := (passesLengths_iff _ _ _ _).mp hp
  simp only [Finset.sum_add_distrib, sum_pair_lengths, sum_rowSelectorBits]

/-- At the advertised grouping coordinate, the total number of bits reserved
by the passing broadcast obeys the paper's communication bound. -/
theorem broadcast_schedule_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw) :
    ∃ i : Fin (n+1), readCode _ raw.1 = i.val ∧
      ((∑ r, (readCode _ (raw.2 r i) + rowSelectorBits n d blocks K h i r) : ℕ) : ℝ) ≤
        padded n d blocks (h*b)*(2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i,hi,hD⟩ := hp
  refine ⟨i,hi,?_⟩
  rw [reserved_sum _ _ _ (i,fun r j => readCode _ (raw.2 r j)) hD]
  simpa only [Nat.cast_add,Nat.cast_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    chosen_coordinate_budget b s select hd hη hwidth hsel

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedSingletons.lean
section

/-! # Enumerating the singleton slots in a declaration row

At a fixed grouping coordinate and a fixed orientation of the row, a
candidate supplies independent source and destination labels on the other
coordinates. It is a singleton exactly when the reconstructed labels share
a coordinate. Every accepted pair has a consecutive interval of bit offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks width : ℕ}

/-- Number of source and destination candidates for one orientation of a row. -/
def singlePairTrials (n d : ℕ) : ℕ := d^n * d^n

/-- The counter first splits into independent numeric labels, each then read
in little-endian base `d`. -/
def singleOtherLabels (n d : ℕ) : Fin (singlePairTrials n d) ≃ Label n d × Label n d :=
  finProdFinEquiv.symm.trans (finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm)

/-- Source is the quotient by the label count and destination is its remainder. -/
theorem singleOtherLabels_values (t : Fin (singlePairTrials n d)) (j : Fin n) :
    ((singleOtherLabels n d t).1 j).val = t.val / d^n / d^j.val % d ∧
    ((singleOtherLabels n d t).2 j).val = t.val % d^n / d^j.val % d :=
  ⟨rfl, rfl⟩

private def fixedLabel (i : Fin (n+1)) (a : Fin d) :
    Label n d ≃ {x : Label (n+1) d // x i = a} where
  toFun u := ⟨i.insertNth (α := fun _ => Fin d) a u, Fin.insertNth_apply_same (α := fun _ => Fin d) i a u⟩
  invFun x := i.removeNth x.val
  left_inv u := Fin.removeNth_insertNth (α := fun _ => Fin d) i a u
  right_inv x := Subtype.ext ((Fin.insertNth_eq_iff (α := fun _ => Fin d)).mpr ⟨x.property.symm,rfl⟩)

/-- Reconstruct the two whole labels by inserting the specified source and
destination symbols at the grouping coordinate. -/
def singleOrderedPairs (i : Fin (n+1)) (a b : Fin d) : Fin (singlePairTrials n d) ≃
    {x : Label (n+1) d × Label (n+1) d // x.1 i = a ∧ x.2 i = b} :=
  (singleOtherLabels n d).trans (((fixedLabel i a).prodCongr (fixedLabel i b)).trans
    Equiv.subtypeProdEquivProd.symm)

/-- Keep the reconstructed labels if they agree in some coordinate. -/
def singleTrialValid (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) : Prop :=
  ¬∀ j, (singleOrderedPairs i a b t).val.1 j ≠ (singleOrderedPairs i a b t).val.2 j

instance (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    Decidable (singleTrialValid i a b t) :=
  inferInstanceAs (Decidable (¬∀ j, (singleOrderedPairs i a b t).val.1 j ≠
    (singleOrderedPairs i a b t).val.2 j))

/-- At distinct grouping symbols the shared symbol must be found among the
other coordinates. On a diagonal row every candidate passes this test. -/
theorem singleTrialValid_iff (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    singleTrialValid i a b t ↔ a = b ∨
      ∃ j, (singleOtherLabels n d t).1 j = (singleOtherLabels n d t).2 j := by
  change (¬∀ j, i.insertNth (α := fun _ => Fin d) a (singleOtherLabels n d t).1 j ≠
    i.insertNth (α := fun _ => Fin d) b (singleOtherLabels n d t).2 j) ↔ _
  rw [Fin.forall_iff_succAbove i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, not_and_or, not_not,
    not_forall]

/-- The candidates that pass the pair test, each repeated over the available
physical bit offsets in that pair. -/
abbrev SingleScan (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :=
  {t : Fin (singlePairTrials n d) // singleTrialValid i a b t} × Fin (blocks*width)

/-- Exact enumeration of the singleton slots belonging to one orientation
of the row. The bit index is carried unchanged. -/
def singleOrderedEquiv (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    SingleScan blocks width i a b ≃
      {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} where
  toFun u :=
    let p := singleOrderedPairs i a b u.1.val
    ⟨(⟨p.val,u.1.property⟩,u.2),p.property⟩
  invFun z :=
    let p := (⟨z.val.1.val,z.property⟩ : {x : Label (n+1) d × Label (n+1) d //
      x.1 i = a ∧ x.2 i = b})
    (⟨(singleOrderedPairs i a b).symm p, by
      unfold singleTrialValid
      rw [Equiv.apply_symm_apply]
      exact z.val.1.property⟩, z.val.2)
  left_inv u := Prod.ext (Subtype.ext ((singleOrderedPairs i a b).symm_apply_apply u.1.val)) rfl
  right_inv z := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

/-- The executable ordered scan emits the accepted singleton at its given offset. -/
def singleTrial (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (bit : Fin (blocks*width)) : Option (SingleSlot n d blocks width) :=
  if h : singleTrialValid i a b t then some (singleOrderedEquiv blocks width i a b (⟨t,h⟩,bit)).val
  else none

/-- Reading a candidate yields the specified physical bit exactly when both
whole labels and the unchanged bit offset match. -/
theorem singleTrial_some_iff (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (bit : Fin (blocks*width)) (z : SingleSlot n d blocks width) :
    singleTrial i a b t bit = some z ↔ (singleOrderedPairs i a b t).val = z.1.val ∧ bit = z.2 := by
  unfold singleTrial
  split
  · rw [Option.some.injEq]
    change (⟨_,_⟩,bit) = z ↔ _
    rw [Prod.ext_iff, Subtype.ext_iff]
  · rename_i h
    constructor
    · intro he
      contradiction
    · rintro ⟨he,_⟩
      exact (h (by unfold singleTrialValid; rw [he]; exact z.1.property)).elim

private theorem singleRow_iff (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b ↔
    (z.1.val.1 i = a ∧ z.1.val.2 i = b) ∨ (z.1.val.1 i = b ∧ z.1.val.2 i = a) :=
  Sym2.eq_iff

/-- An off-diagonal unordered row receives exactly two disjoint ordered
enumerations. The inverse selects the orientation from the source symbol. -/
def singleStrictRowEquiv (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    SingleScan blocks width i a b ⊕ SingleScan blocks width i b a ≃
      {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b} :=
  (Equiv.sumCongr (singleOrderedEquiv blocks width i a b) (singleOrderedEquiv blocks width i b a)).trans
    { toFun := fun
        | .inl z => ⟨z.val,(singleRow_iff i a b z.val).mpr (.inl z.property)⟩
        | .inr z => ⟨z.val,(singleRow_iff i a b z.val).mpr (.inr z.property)⟩
      invFun := fun z => if h : z.val.1.val.1 i = a then
        .inl ⟨z.val, ((singleRow_iff i a b z.val).mp z.property).resolve_right
          (fun h' => hab (h.symm.trans h'.1))⟩
        else .inr ⟨z.val, ((singleRow_iff i a b z.val).mp z.property).resolve_left
          (fun h' => h h'.1)⟩
      left_inv := by
        rintro (z | z)
        · simp only [dite_eq_left z.property.1]
        · have h : z.val.1.val.1 i ≠ a := fun h => hab (h.symm.trans z.property.1)
          simp only [dite_eq_right h]
      right_inv := by
        intro z
        by_cases h : z.val.1.val.1 i = a
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h] }

/-- On a diagonal row a single ordered scan enumerates each physical singleton
exactly once, with no duplication from swapping two identical symbols. -/
def singleDiagRowEquiv (blocks width : ℕ) (i : Fin (n+1)) (a : Fin d) :
    SingleScan blocks width i a a ≃
      {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = Sym2.mk a a} :=
  (singleOrderedEquiv blocks width i a a).trans (Equiv.subtypeEquivRight fun z => by
    rw [singleRow_iff, or_self])

private theorem singleScan_card_le (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    Fintype.card (SingleScan blocks width i a b) ≤ singlePairTrials n d * (blocks*width) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (singleTrialValid i a b)

/-- For a strict unordered row, two ordered scans suffice, even if every
candidate pair passes. -/
theorem singleStrictRow_card_le (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    Fintype.card {z : SingleSlot n d blocks width //
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b} ≤
        2 * (singlePairTrials n d * (blocks*width)) := by
  rw [← Fintype.card_congr (singleStrictRowEquiv blocks width i a b hab), Fintype.card_sum, two_mul]
  exact Nat.add_le_add (singleScan_card_le blocks width i a b) (singleScan_card_le blocks width i b a)

/-- The diagonal row requires only one ordered scan. -/
theorem singleDiagRow_card_le (blocks width : ℕ) (i : Fin (n+1)) (a : Fin d) :
    Fintype.card {z : SingleSlot n d blocks width //
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a a} ≤ singlePairTrials n d * (blocks*width) := by
  rw [← Fintype.card_congr (singleDiagRowEquiv blocks width i a)]
  exact singleScan_card_le blocks width i a a

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedScanBudget.lean
section

/-! # Charging the owned-row scanner to its physical packets and singleton bits

Every counter position costs its address preparation and branch overhead. The
callback is charged only at accepted positions. For packets the padded scan is
within a dimension-dependent factor of the physical row. For singletons the
outer scan has at most the squared label count of candidates and the inner bit
loop costs a constant per actual bit in the oriented row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

open Finset

variable {n d blocks : ℕ}

private theorem pairSquare (k : ℕ) : (k+2)*(k+2) ≤ 4*((k+2).choose 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (k+2+1)*(k+2+1) ≤ 4*((k+2+1).choose 2)
    rw [Nat.choose_succ_succ' (k+2) 1, Nat.choose_one_right]
    nlinarith

/-- At most four padded trials per strict symbol choice are needed in each
free coordinate. The orientation and block fields are already exact. -/
theorem packetTrials_le_four_pow_card (i : Fin (n+1)) (pair : Symbols d) :
    packetTrials n d blocks ≤ 4^n * Fintype.card {p : Packet n d blocks // p.1.1 i = pair} := by
  have hd : 2 ≤ d := by
    have h := pair.property
    have hb := pair.val.2.isLt
    change pair.val.1.val < pair.val.2.val at h
    omega
  have hpair := pairSquare (d-2)
  rw [Nat.sub_add_cancel hd] at hpair
  rw [packetTrials, card_packets_row]
  calc
    _ ≤ (4*d.choose 2)^n * 2 * blocks :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpair _))
    _ = _ := by rw [mul_pow]; ring

/-- Two independent tail labels range over at most the square of the full
product-label count. -/
theorem singlePairTrials_le_labels_sq (n d : ℕ) (hd : 0 < d) :
    singlePairTrials n d ≤ (d^(n+1))^2 := by
  have h : d^n ≤ d^(n+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hd
  simpa only [singlePairTrials, pow_two] using Nat.mul_le_mul h h

/-- Split the variable-cost sum in the native `rowLoop_run` allowance into
one charge per counter and the callback sum over exactly the emitted counters. -/
theorem rowLoop_sum_le (N prep : ℕ) (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (valid : Fin N → Prop) [DecidablePred valid] (he : ∀ t : Fin N, emit t.val = true ↔ valid t) :
    (∑ t ∈ range N, (prep+3 + if emit t then cost t else 1)) ≤
      N*(prep+4) + ∑ t : {t : Fin N // valid t}, cost t.val.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ t : Fin N, (prep+4 + if valid t then cost t.val else 0) := by
      apply sum_le_sum
      intro t _
      by_cases h : valid t
      · simp only [(he t).mpr h, ite_true, h]
        omega
      · have hf : emit t.val = false := Bool.eq_false_iff.mpr ((he t).not.mpr h)
        simp [h,hf]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_subtype_eq_sum_filter]
      simp

/-- The complete packet row loop, including its final guard, pays for the
actual callback at each uniquely represented packet. -/
theorem packet_rowLoop_budget (i : Fin (n+1)) (pair : Symbols d) (prep : ℕ)
    (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (he : ∀ t : Fin (packetTrials n d blocks), emit t.val = true ↔ packetTrialValid t) :
    (∑ t ∈ range (packetTrials n d blocks), (prep+3 + if emit t then cost t else 1)) + 1 ≤
      4^n * Fintype.card {p : Packet n d blocks // p.1.1 i = pair} * (prep+4) +
        (∑ p : {p : Packet n d blocks // p.1.1 i = pair}, cost ((packetRowEquiv i pair).symm p).val.val) + 1 := by
  apply Nat.add_le_add_right
  refine (rowLoop_sum_le _ prep emit cost packetTrialValid he).trans ?_
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (packetTrials_le_four_pow_card i pair)
  · exact ((packetRowEquiv i pair).symm.sum_comp (fun t => cost t.val.val)).symm.le

/-- The inner bit loops at accepted pairs contribute exactly one copy of the
per-bit allowance for each singleton slot in the oriented physical row. -/
theorem singleScan_bit_sum (blocks width perBit : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    (∑ _t : {t : Fin (singlePairTrials n d) // singleTrialValid i a b t}, blocks*width*perBit) =
      Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} * perBit := by
  rw [← Fintype.card_congr (singleOrderedEquiv blocks width i a b), Fintype.card_prod, Fintype.card_fin]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]

/-- For a singleton pair the bit loop uses two initial/final ticks and at
most `callback+2` per bit. Failed pairs incur only the outer scan overhead.
The last tick is the final row guard. -/
theorem single_rowLoop_budget (blocks width prep callback : ℕ) (i : Fin (n+1)) (a b : Fin d)
    (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (he : ∀ t : Fin (singlePairTrials n d), emit t.val = true ↔ singleTrialValid i a b t)
    (hc : ∀ t : Fin (singlePairTrials n d), singleTrialValid i a b t →
      cost t.val ≤ 2 + blocks*width*(callback+2)) :
    (∑ t ∈ range (singlePairTrials n d), (prep+3 + if emit t then cost t else 1)) + 1 ≤
      (d^(n+1))^2 * (prep+6) +
        Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} *
          (callback+2) + 1 := by
  let T := {t : Fin (singlePairTrials n d) // singleTrialValid i a b t}
  have hT : Fintype.card T ≤ singlePairTrials n d := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (singleTrialValid i a b)
  have charge : (∑ t : T, cost t.val.val) ≤
      singlePairTrials n d * 2 +
      Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} * (callback+2) := by
    calc
      _ ≤ ∑ _t : T, (2 + blocks*width*(callback+2)) := sum_le_sum fun t _ => hc _ t.property
      _ = _ + _ := sum_add_distrib
      _ ≤ _ := Nat.add_le_add (by simpa using Nat.mul_le_mul_right 2 hT)
        (singleScan_bit_sum blocks width (callback+2) i a b).le
  apply Nat.add_le_add_right
  refine (rowLoop_sum_le _ prep emit cost (singleTrialValid i a b) he).trans ?_
  calc
    _ ≤ singlePairTrials n d * (prep+4) + _ := Nat.add_le_add_left charge _
    _ = singlePairTrials n d * (prep+6) + _ := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _
      (singlePairTrials_le_labels_sq n d (Nat.zero_lt_of_lt a.isLt))) _

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupRawExact.lean
section

/-! # Exact raw-wire charge of a symbol group

Every ordered label pair has the same padded width. A wire with both ends in a
group contributes once. This gives the inclusion-exclusion count used by the
public group-weight program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Count the padded ordered wires with at least one endpoint in the group. -/
theorem groupRaw_eq {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :
    groupRaw S i s = S * d^n * (2*d^(n+1) - d^n) := by
  let inside := fun u : Label (n+1) d => u i = s
  let A := univ.filter inside
  let B := univ.filter fun u => ¬inside u
  have ha : A.card = d^n := card_fixed_symbol i s
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  have hab : d^n + B.card = d^(n+1) := by
    simpa only [← ha, A, B, card_univ, hc] using card_filter_add_card_filter_not (s := univ) inside
  let ends := fun u : Label (n+1) d => ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0
  have hA : (∑ u ∈ A, ends u) = A.card * (d^(n+1)*S) := by
    have h u (hu : u ∈ A) : ends u = d^(n+1)*S := by
      have hi : u i = s := (mem_filter.mp hu).2
      simp [ends,hi,hc]
    simp only [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id]
  have hB : (∑ u ∈ B, ends u) = B.card * (d^n*S) := by
    have h u (hu : u ∈ B) : ends u = d^n*S := by
      have hi : u i ≠ s := (mem_filter.mp hu).2
      simp only [ends,hi,false_or]
      rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_fixed_symbol]
    simp only [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id]
  change ∑ u, ends u = _
  rw [← sum_filter_add_sum_filter_not univ inside ends, hA, hB, ha,
    show 2*d^(n+1)-d^n = d^(n+1)+B.card by omega]
  ring

namespace Physical

variable {n d blocks width : ℕ}

private abbrev Pieces (n d blocks width : ℕ) :=
  (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width

private def pieceRow (i : Fin (n+1)) : Pieces n d blocks width → Sym2 (Fin d)
  | .inl (p, _, _) => itemRow i (.inl p : Item n d blocks width)
  | .inr z => itemRow i (.inr z)

private theorem slot_meets (i : Fin (n+1)) (s : Fin d) (a : Pieces n d blocks width) :
    let z := (splitSlot n d blocks width).symm a
    (z.1.1 i = s ∨ z.1.2 i = s) ↔ s ∈ pieceRow i a := by
  rcases a with ⟨p,v,j⟩ | z
  · change _ ↔ s ∈ Sym2.mk (p.1.1 i).val.1 (p.1.1 i).val.2
    rw [Sym2.mem_iff]
    let corner := Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k))
    change ((if corner i then (p.1.1 i).val.2 else (p.1.1 i).val.1) = s ∨
      (if corner i then (p.1.1 i).val.1 else (p.1.1 i).val.2) = s) ↔ _
    cases corner i <;> simp [eq_comm,or_comm]
  · change (z.1.val.1 i = s ∨ z.1.val.2 i = s) ↔ s ∈ Sym2.mk (z.1.val.1 i) (z.1.val.2 i)
    simp [Sym2.mem_iff,eq_comm]

/-- The charge in the actual packet and singleton inventory equals the incidence
count of the original padded slots. Each incident packet contributes all its
antipodal words and each incident singleton contributes one bit. -/
theorem item_raw_eq_groupRaw (i : Fin (n+1)) (s : Fin d) :
    (∑ p : Packet n d blocks, if s ∈ itemRow i (.inl p : Item n d blocks width)
        then 2^n*width else 0) +
      (∑ z : SingleSlot n d blocks width, if s ∈ itemRow i (.inr z) then 1 else 0) =
    groupRaw (blocks*width) i s := by
  let w := fun z : Slot n d blocks width => if z.1.1 i = s ∨ z.1.2 i = s then 1 else 0
  let f := fun a : Pieces n d blocks width => if s ∈ pieceRow i a then 1 else 0
  have eq : ∑ a, f a = ∑ z, w z :=
    Fintype.sum_equiv (splitSlot n d blocks width).symm f w fun a => by
      simp only [f,w,slot_meets]
  have hf : ∑ a, f a = _ := Fintype.sum_sum_type f
  rw [hf, Fintype.sum_prod_type (fun a : Packet n d blocks × (Vertex n × Fin width) => f (.inl a))] at eq
  have hw (uv : Label (n+1) d × Label (n+1) d) :
      (∑ j : Fin (blocks*width), w (uv,j)) = if uv.1 i = s ∨ uv.2 i = s then blocks*width else 0 := by
    by_cases h : uv.1 i = s ∨ uv.2 i = s <;> simp [w,h]
  have hp (p : Packet n d blocks) :
      (∑ v : Vertex n × Fin width, f (.inl (p,v))) =
        if s ∈ itemRow i (.inl p : Item n d blocks width) then 2^n*width else 0 := by
    by_cases h : s ∈ itemRow i (.inl p : Item n d blocks width) <;>
      simp [f,pieceRow,h,Vertex]
  rw [Fintype.sum_prod_type w] at eq
  simp_rw [hp,hw] at eq
  rw [Fintype.sum_prod_type (fun uv : Label (n+1) d × Label (n+1) d =>
    if uv.1 i = s ∨ uv.2 i = s then blocks*width else 0)] at eq
  exact eq

end Physical

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalGroupLoad.lean
section

/-! # Communication and delivery widths at a grouping symbol -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- The shared lists incident to a symbol. A same-symbol row has no shared list. -/
def incidentWidth {n d : ℕ} (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) :=
  ∑ t : Fin d, if s = t then 0 else
    D.2 (Sym2.mk s t) D.1 + rowSelectorBits n d blocks K h D.1 (Sym2.mk s t)

/-- All delivery bits whose receiving cell is in a specified symbol group. -/
def incomingWidth {n d : ℕ} {Cell A : Type*} [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (w : A → ℕ) (i : Fin (n+1)) (s : Fin d) :=
  ∑ a, if label (recv a) i = s then w a else 0

/-- A label's unit-bit delivery count equals the sum of the actual widths of
the delivery descriptors at that label. -/
theorem datum_load_eq_widths {n d : ℕ} {Cell A : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (w : A → ℕ) (u : Label (n+1) d) :
    Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label =
      ∑ a, if label (recv a) = u then (w a : ℝ) else 0 := by
  simp only [Balancing.load,Balancing.hit,Balancing.datum,Finset.mem_singleton,forall_eq]
  rw [Balancing.sum_bits w (fun a => if label (recv a) = u then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeGroupChargeBounds.lean
section

/-! # Total and per-group communication costs of the physical schedule

The two groups incident to a shared list each pay its full length. The incoming
data use the balanced-label counts. The original padded wires can contribute
to at most two groups.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Finset VPVNP VPVNP.MotifBase

variable {n d blocks K h : ℕ}

private theorem sum_sorted (v : Sym2 (Fin d) → ℕ) :
    (∑ s : Fin d, ∑ t : Fin d, if s ≤ t then v (Sym2.mk s t) else 0) = ∑ r, v r := by
  let sorted := fun p : Fin d × Fin d => p.1 ≤ p.2
  let value := fun p : Fin d × Fin d => v (Sym2.mk p.1 p.2)
  rw [← Fintype.sum_prod_type (fun p : Fin d × Fin d => if sorted p then value p else 0)]
  rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
  exact Fintype.sum_equiv Sym2.sortEquiv.symm _ v fun _ => rfl

/-- Each reserved shared list is charged to its two distinct endpoint groups. -/
theorem sum_incidentWidth (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ u, incidentWidth blocks K h D u) =
      2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h) := by
  let v (r : Sym2 (Fin d)) := D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r
  let part (u t : Fin d) := if u ≤ t then v (Sym2.mk u t) else 0
  have split (u t : Fin d) : (if u = t then 0 else v (Sym2.mk u t)) = part u t + part t u := by
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · simp [part,hlt.le,hlt.not_ge,hlt.ne]
    · have diag : (Sym2.mk u u).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      have hv : v (Sym2.mk u u) = 0 := by
        dsimp only [v]
        rw [hp.1,diagonal_row_width b s select D.1 _ diag,
          diagonal_row_selectors n d blocks K h D.1 _ diag,Nat.zero_add]
      simp [part,hv]
    · simp [part,hgt.le,hgt.not_ge,hgt.ne',show Sym2.mk t u = Sym2.mk u t from Sym2.eq_swap]
  have eq : (∑ u, ∑ t, part u t) = ∑ r, v r := sum_sorted v
  change (∑ u : Fin d, ∑ t, if u = t then 0 else v (Sym2.mk u t)) = _
  simp_rw [split, sum_add_distrib]
  rw [sum_comm (f := fun u t => part t u),eq,← two_mul]
  exact congrArg (2*·) (reserved_sum b s select D hp)

private theorem row_fiber_le {T : Type*} [Fintype T] (s : Fin d)
    (row : T → Sym2 (Fin d)) (w : T → ℕ) :
    (∑ t, ∑ a, if row a = Sym2.mk s t then w a else 0) ≤
      ∑ a, if s ∈ row a then w a else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  by_cases found : ∃ t, row a = Sym2.mk s t
  · obtain ⟨u,hu⟩ := found
    have eq (t : Fin d) : Sym2.mk s u = Sym2.mk s t ↔ u = t :=
      (Sym2.mkEmbedding s).injective.eq_iff
    simp [hu,eq]
  · have miss (t : Fin d) : row a ≠ Sym2.mk s t := fun h => found ⟨t,h⟩
    simp [miss]

/-- The fixed packet format bounds the incident lists of each group by its raw
load times the largest local expansion factor. Singletons require one bit. -/
theorem incidentWidth_le_raw (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (pass : passesLengths b s select D) (u : Fin d)
    (M : ℕ) (hM : 1 ≤ M)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b))) :
    incidentWidth blocks K h D u ≤ M * groupRaw (blocks*(h*b)) D.1 u := by
  let sel := MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  let pr := fun p : Packet n d blocks => itemRow D.1 (.inl p : Item n d blocks (h*b))
  let sr := fun z : SingleSlot n d blocks (h*b) => itemRow D.1 (.inr z)
  let pw := fun p : Packet n d blocks => crossCount b s select (.inl p) D.1 + sel
  let sw := fun z : SingleSlot n d blocks (h*b) => crossCount b s select (.inr z) D.1
  have row (r : Sym2 (Fin d)) : D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r =
      (∑ p, if pr p = r then pw p else 0) + (∑ z, if sr z = r then sw z else 0) := by
    rw [pass.1,subtotals,Fintype.sum_sum_type,rowSelectorBits,add_right_comm]
    apply congrArg (· + ∑ z, if sr z = r then sw z else 0)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hrow : pr p = r
    · change (if pr p = r then _ else 0) + (if pr p = r then _ else 0) = _
      simp [hrow,pw,sel]
    · change (if pr p = r then _ else 0) + (if pr p = r then _ else 0) = _
      simp [hrow]
  have packetBound (p : Packet n d blocks) : pw p ≤ M*(2^n*(h*b)) := by
    have bound : crossCount b s select (.inl p) D.1 ≤ h*s := by
      rw [packet_crossCount]
      calc
        _ ≤ ∑ e, payload (onEdge s) (select p).2 e :=
          sum_le_sum fun _ _ => by split <;> omega
        _ = h*s := by unfold payload; rw [sum_comm]; simp [onEdge]
    exact (Nat.add_le_add_right bound sel).trans packet
  have singleBound (z : SingleSlot n d blocks (h*b)) : sw z ≤ M := (Bool.toNat_le _).trans hM
  calc
    incidentWidth blocks K h D u ≤ ∑ t, ((∑ p, if pr p = Sym2.mk u t then pw p else 0) +
        ∑ z, if sr z = Sym2.mk u t then sw z else 0) := by
      apply sum_le_sum
      intro t _
      by_cases hut : u = t
      · rw [ite_eq_left hut]; exact Nat.zero_le _
      · rw [ite_eq_right hut,row]
    _ ≤ (∑ p, if u ∈ pr p then pw p else 0) + (∑ z, if u ∈ sr z then sw z else 0) := by
      rw [sum_add_distrib]
      exact Nat.add_le_add (row_fiber_le u pr pw) (row_fiber_le u sr sw)
    _ ≤ M*((∑ p, if u ∈ pr p then 2^n*(h*b) else 0) + (∑ z, if u ∈ sr z then 1 else 0)) := by
      rw [Nat.mul_add,Finset.mul_sum,Finset.mul_sum]
      apply Nat.add_le_add
      · apply sum_le_sum
        intro p _
        by_cases hu : u ∈ pr p <;> simp [hu,packetBound]
      · apply sum_le_sum
        intro z _
        by_cases hu : u ∈ sr z <;> simp [hu,singleBound]
    _ = _ := congrArg (M*·) (item_raw_eq_groupRaw D.1 u)

variable {Cell A : Type*} [Fintype A]

/-- Each incoming datum is charged once, to its own receiving group. -/
theorem sum_incomingWidth (label : Cell → Label (n+1) d) (recv : A → Cell)
    (w : A → ℕ) (i : Fin (n+1)) : (∑ s, incomingWidth label recv w i s) = ∑ a, w a := by
  unfold incomingWidth
  rw [sum_comm]
  simp

/-- Balancing each complete label bounds all data in a symbol group by `4W/d`. -/
theorem incomingWidth_le [Fintype Cell] [DecidableEq Cell] (label : Cell → Label (n+1) d) (recv : A → Cell)
    (w : A → ℕ) (i : Fin (n+1)) (s : Fin d) (W : ℝ)
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label ≤
      4*W/(d^(n+1) : ℕ)) : (incomingWidth label recv w i s : ℝ) ≤ 4*W/d := by
  let labels := univ.filter fun u : Label (n+1) d => u i = s
  let bits := fun u : Label (n+1) d =>
    Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label
  have bits_eq u : bits u = ∑ a, if label (recv a) = u then (w a : ℝ) else 0 :=
    datum_load_eq_widths label recv w u
  have eq : (incomingWidth label recv w i s : ℝ) = ∑ u ∈ labels, bits u := by
    simp only [bits_eq,incomingWidth,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases h : label (recv a) i = s <;> simp [labels,h]
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt s.isLt
  calc
    _ = ∑ u ∈ labels, bits u := eq
    _ ≤ ∑ _u ∈ labels, 4*W/(d^(n+1) : ℕ) := sum_le_sum fun u _ => balanced u
    _ = 4*W/d := by
      have card : labels.card = d^n := card_fixed_symbol i s
      simp only [sum_const,nsmul_eq_mul,card,Nat.cast_pow,pow_succ]
      field_simp
      push_cast
      ring

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
