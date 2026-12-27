-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.PermanentRegroup
import OAI.Computability.VPVNP.SpectralRealizable
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Lemmata.FockCircuits.BasisAction
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.Embedding
import OAI.Computability.VPVNP.QueryTape
import OAI.Computability.VPVNP.WireGeodesic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- OAI/Computability/VPVNP/ContractionValue.lean
section

/-!
# Supremum of spectral values of center contractions

In the proof of Theorem 2.4 of *VP and VNP differ over every field*, the
center contraction may use any covector, including on products of several
wires. Its supremal spectral value is monotone under local restrictions.
Direct sums separate into independent blocks, and an embedded old factor
can be evaluated separately.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Supremum over all covectors on the center, before acting at the old parties. -/
noncomputable def contractionValue (T : Tensor.{u,v,0} k (Option J)) : ℝ≥0 :=
  ⨆ ξ, F.value (contractCenter T ξ)

/-- A common bound for all contractions depends only on the dimensions at the old parties. -/
theorem contractionValues_bddAbove [Nonempty J] (T : Tensor.{u,v,0} k (Option J)) :
    BddAbove (Set.range (fun ξ ↦ F.value (contractCenter T ξ))) := by
  refine ⟨((∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) : ℝ≥0), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact F.value_le_basis_product (contractCenter T ξ)

variable [Nonempty J]

theorem value_le_contractionValue (T : Tensor.{u,v,0} k (Option J)) (ξ : T.Basis none → k) :
    F.value (contractCenter T ξ) ≤ F.contractionValue T :=
  le_ciSup (F.contractionValues_bddAbove T) ξ

theorem contractionValue_le_basis_product (T : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue T ≤ (∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) :=
  ciSup_le fun ξ ↦ F.value_le_basis_product (contractCenter T ξ)

/-- The real least upper bound used in the root-limit estimates. -/
theorem isLUB_contractionValue (T : Tensor.{u,v,0} k (Option J)) :
    IsLUB (Set.range (fun ξ ↦ (F.value (contractCenter T ξ) : ℝ))) (F.contractionValue T : ℝ) := by
  rw [contractionValue, NNReal.coe_iSup]
  apply isLUB_ciSup
  refine ⟨(F.contractionValue T : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue T ξ)

/-- A restriction can only decrease the supremal contraction value. -/
theorem contractionValue_mono {Y X : Tensor.{u,v,0} k (Option J)} (h : Restricts Y X) :
    F.contractionValue X ≤ F.contractionValue Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := contractCenter_restricts h ξ
  exact (F.monotone hη).trans (F.value_le_contractionValue Y η)

omit [Nonempty J] in
/-- Each contraction of a zero array is zero. -/
theorem contractionValue_zero (T : Tensor.{u,v,0} k (Option J)) (hT : T.coeff = 0) :
    F.contractionValue T = 0 := by
  apply le_antisymm _ bot_le
  apply ciSup_le
  intro ξ
  apply (F.value_zero _ ?_).le
  funext x
  simp [contractCenter, hT]

/-- Contracting the unit by the all-ones covector attains the dimensional upper bound. -/
theorem contractionValue_unit : F.contractionValue unit = 1 := by
  apply le_antisymm
  · refine (F.contractionValue_le_basis_product _).trans_eq ?_
    change ((∏ _ : J, Fintype.card PUnit.{1} : ℕ) : ℝ≥0) = 1
    simp
  · have hu : contractCenter (unit.{u,v,0} (k := k) (J := Option J)) (fun _ ↦ 1) = unit := by
      unfold contractCenter unit
      congr 1
      funext x
      simp
    rw [← F.value_unit, ← hu]
    exact F.value_le_contractionValue _ _

/-- A nonzero extended tensor has a center contraction of supremal value at least one. -/
theorem one_le_contractionValue (T : Tensor.{u,v,0} k (Option J)) (hT : T.coeff ≠ 0) :
    1 ≤ F.contractionValue T := by
  rw [← F.contractionValue_unit]
  exact F.contractionValue_mono (restricts_unit_of_ne_zero T hT)

/-- The two blocks of the center admit independent covectors, so the
supremum of contractions is additive on direct sums. -/
theorem contractionValue_directSum (T U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (directSum T U) = F.contractionValue T + F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_directSum, F.value_directSum]
    exact add_le_add (F.value_le_contractionValue T _) (F.value_le_contractionValue U _)
  · apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, contractionValue, NNReal.coe_iSup]
    apply ciSup_add_ciSup_le
    intro ξ η
    have h := F.value_le_contractionValue (directSum T U) (Sum.elim ξ η)
    rw [contractCenter_directSum T U (Sum.elim ξ η), F.value_directSum] at h
    change F.value (contractCenter T ξ) + F.value (contractCenter U η) ≤ F.contractionValue _ at h
    simpa only [contractionValue, NNReal.coe_iSup, NNReal.coe_add] using (NNReal.coe_le_coe.mpr h)

omit [Nonempty J] in
/-- A spectral extension dominates every old contraction of an extended tensor. -/
theorem contractionValue_le_extension (H : SpectralPoint k (Option J))
    (hH : ∀ T, H.value (embedOld T) = F.value T) (U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue U ≤ H.value U := by
  apply ciSup_le
  intro ξ
  rw [← hH]
  exact H.monotone (restricts_embedOld_contractCenter U ξ)

/-- The unit center leg on an embedded old tensor can be contracted with coefficient one. -/
theorem contractionValue_embedOld (T : Tensor.{u,v,0} k J) :
    F.contractionValue (embedOld T) = F.value T := by
  apply le_antisymm
  · exact ciSup_le fun ξ ↦ F.monotone (restricts_contractCenter_embedOld T ξ)
  · have h := F.value_le_contractionValue (embedOld T) (fun _ ↦ 1)
    rwa [contractCenter_embedOld_one] at h

/-- Embedded old tensors multiply the contraction value by their spectral value. -/
theorem contractionValue_old_product (T : Tensor.{u,v,0} k J) (U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (tensorProduct (embedOld T) U) = F.value T * F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_old_product, F.value_tensorProduct]
    exact mul_le_mul_right (F.value_le_contractionValue U _) _
  · apply NNReal.mul_iSup_le
    intro η
    have h := F.value_le_contractionValue (tensorProduct (embedOld T) U) (fun z ↦ η z.2)
    rwa [contractCenter_old_product, F.value_tensorProduct] at h

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExteriorLevels.lean
section

/-!
# Finite exterior levels for wire relocation

The two summands in Appendix A.2 factor through the neighboring exterior
levels. The restricted creation and contraction matrices retain the integral
anticommutation identity in their ordered subset bases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.ExteriorLevels

open Lemmata.FockCircuits

/-- The coordinate indices for the degree-`b` exterior power on `Q` generators. -/
def Level (Q b : ℕ) := {s : Finset (Fin Q) // s.card = b}

instance (Q b : ℕ) : DecidableEq (Level Q b) :=
  inferInstanceAs (DecidableEq {s : Finset (Fin Q) // s.card = b})

instance (Q b : ℕ) : Fintype (Level Q b) :=
  inferInstanceAs (Fintype {s : Finset (Fin Q) // s.card = b})

@[simp] theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  calc
    Fintype.card (Level Q b) = Fintype.card {s : Finset (Fin Q) // s.card = b} :=
      Fintype.card_congr (Equiv.refl _)
    _ = Q.choose b := by
      simpa only [Fintype.card_fin] using Fintype.card_finset_len (α := Fin Q) b

/-- Realize bounded generator indices as natural-number indices. -/
def indexSet {Q b : ℕ} (s : Level Q b) : Finset ℕ := s.val.map Fin.valEmbedding

@[simp] theorem card_indexSet {Q b : ℕ} (s : Level Q b) : (indexSet s).card = b :=
  (Finset.card_map _).trans s.property

@[simp] theorem mem_indexSet {Q b : ℕ} (s : Level Q b) (i : Fin Q) :
    i.val ∈ indexSet s ↔ i ∈ s.val :=
  Finset.mem_map' _

theorem lt_of_mem_indexSet {Q b i : ℕ} (s : Level Q b) (hi : i ∈ indexSet s) : i < Q := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact j.isLt

theorem indexSet_injective {Q b : ℕ} : Function.Injective (@indexSet Q b) := by
  intro s t h
  exact Subtype.ext (Finset.map_injective Fin.valEmbedding h)

variable (R : Type*) [CommRing R]

/-- Rectangular matrix of an exterior operator between two finite levels. -/
noncomputable def entry {Q a b : ℕ} (f : Fock R →ₗ[R] Fock R)
    (β : Level Q b) (α : Level Q a) : R :=
  (Fock.basis R).repr (f (Fock.basis R (indexSet α))) (indexSet β)

private theorem level_expansion {Q b : ℕ} (x : Fock R)
    (hx : x = 0 ∨ ∃ (γ : Level Q b) (c : R), x = c • Fock.basis R (indexSet γ)) :
    ∑ γ : Level Q b, (Fock.basis R).repr x (indexSet γ) • Fock.basis R (indexSet γ) = x := by
  classical
  rcases hx with rfl | ⟨δ, c, rfl⟩
  · simp
  · rw [Finset.sum_eq_single δ]
    · simp
    · intro γ _ hγ
      simp [Ne.symm (indexSet_injective.ne hγ)]
    · simp

private theorem create_level {Q b : ℕ} (i : Fin Q) (α : Level Q b) :
    Fock.create R i (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q (b+1)) (c : R),
        Fock.create R i (Fock.basis R (indexSet α)) = c • Fock.basis R (indexSet γ) := by
  classical
  by_cases hi : i ∈ α.val
  · exact Or.inl (Fock.create_basis_of_mem R ((mem_indexSet α i).2 hi))
  · obtain ⟨ε, hε⟩ := Fock.create_basis_of_not_mem R (i := i.val) ((mem_indexSet α i).not.mpr hi)
    let γ : Level Q (b+1) := ⟨insert i α.val, by rw [Finset.card_insert_of_notMem hi, α.property]⟩
    have hγ : indexSet γ = insert i.val (indexSet α) := Finset.map_insert Fin.valEmbedding _ _
    exact Or.inr ⟨γ, (ε.val : R), by rw [hγ, hε, Units.smul_def, Int.cast_smul_eq_zsmul]⟩

private theorem contract_level {Q b : ℕ} (i : Fin Q) (α : Level Q b) :
    Fock.contract R i (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q (b-1)) (c : R),
        Fock.contract R i (Fock.basis R (indexSet α)) = c • Fock.basis R (indexSet γ) := by
  classical
  by_cases hi : i ∈ α.val
  · obtain ⟨ε, hε⟩ := Fock.contract_basis_of_mem R ((mem_indexSet α i).2 hi)
    let γ : Level Q (b-1) := ⟨α.val.erase i, by rw [Finset.card_erase_of_mem hi, α.property]⟩
    have hγ : indexSet γ = (indexSet α).erase i.val := by
      exact Finset.map_erase Fin.valEmbedding α.val i
    exact Or.inr ⟨γ, (ε.val : R), by rw [hγ, hε, Units.smul_def, Int.cast_smul_eq_zsmul]⟩
  · exact Or.inl (Fock.contract_basis_of_not_mem R ((mem_indexSet α i).not.mpr hi))

private theorem entry_comp {Q a b c : ℕ} (f g : Fock R →ₗ[R] Fock R)
    (β : Level Q c) (α : Level Q a)
    (hg : g (Fock.basis R (indexSet α)) = 0 ∨
      ∃ (γ : Level Q b) (r : R), g (Fock.basis R (indexSet α)) = r • Fock.basis R (indexSet γ)) :
    ∑ γ : Level Q b, entry R f β γ * entry R g γ α =
      entry R (f.comp g) β α := by
  let ev := ((Fock.basis R).coord (indexSet β)).comp f
  have hx := congrArg ev (level_expansion R _ hg)
  simp only [map_sum, map_smul, smul_eq_mul] at hx
  simpa only [entry, ev, LinearMap.comp_apply, Module.Basis.coord_apply, mul_comm] using hx

/-- Equation (A.1) in the bounded subset basis. The two intermediate sums
have `Q.choose (b+1)` and `Q.choose (b-1)` terms, respectively. -/
theorem matrix_car {Q b : ℕ} (i j : Fin Q) (β α : Level Q b) :
    (∑ γ : Level Q (b+1), entry R (Fock.contract R j) β γ * entry R (Fock.create R i) γ α) +
    (∑ γ : Level Q (b-1), entry R (Fock.create R i) β γ * entry R (Fock.contract R j) γ α) =
      if i = j ∧ β = α then 1 else 0 := by
  classical
  rw [entry_comp R _ _ _ _ (create_level R i α), entry_comp R _ _ _ _ (contract_level R j α)]
  have h := congrArg ((Fock.basis R).coord (indexSet β))
    (Fock.contract_create_add_create_contract R j i (Fock.basis R (indexSet α)))
  simp only [map_add, Module.Basis.coord_apply] at h
  unfold entry
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h]
  by_cases hij : i = j
  · subst j
    simp [Finsupp.single_apply, indexSet_injective.eq_iff, eq_comm]
  · simp [Ne.symm (Fin.val_injective.ne hij), hij]

/-- A single pair of integer matrix families gives (A.1) after base change
to any commutative ring, including fields of characteristic two. -/
theorem int_matrix_car {Q b : ℕ} (i j : Fin Q) (β α : Level Q b) :
    (∑ γ : Level Q (b+1), (entry ℤ (Fock.contract ℤ j) β γ : R) *
      (entry ℤ (Fock.create ℤ i) γ α : R)) +
    (∑ γ : Level Q (b-1), (entry ℤ (Fock.create ℤ i) β γ : R) *
      (entry ℤ (Fock.contract ℤ j) γ α : R)) =
      if i = j ∧ β = α then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (matrix_car ℤ i j β α)
  simpa only [map_add, map_sum, map_mul, apply_ite, map_one, map_zero, Int.coe_castRingHom] using h

/-- Contracting the old marked index against the two orders in (A.1) gives
the original coefficient at the new index times the identity wire. -/
theorem matrix_car_apply {Q b : ℕ} (T : Fin Q → R) (i : Fin Q) (β α : Level Q b) :
    (∑ j, T j * ∑ γ : Level Q (b+1),
      entry R (Fock.contract R j) β γ * entry R (Fock.create R i) γ α) +
    (∑ j, T j * ∑ γ : Level Q (b-1),
      entry R (Fock.create R i) β γ * entry R (Fock.contract R j) γ α) =
      if β = α then T i else 0 := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, matrix_car]
  by_cases h : β = α <;> simp [h]

end WireTensor.ExteriorLevels

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MarkedExteriorBound.lean
section

/-! # Finite exterior bound for a marked tensor

In Appendix A.2 the degree-`h` exterior identity gives two orders of the
creation and contraction operators. Placing the old marked index at opposite
endpoints bounds the two orders by wire costs through degrees `h+1` and `h-1`.
The matrices are the same integral matrices over every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open ExteriorLevels Lemmata.FockCircuits

/-- The finite, unpowered inequality underlying the relocation estimate in
Lemma A.1. The parties `x`, `a`, and `b` may coincide. -/
theorem value_marked_exterior_bound {k J : Type*} [Field k] [Fintype J]
    (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)] {Q h : ℕ}
    (hh : 1 ≤ h) (hQ : h < Q) (x a b : J) (T : ((j : J) → B j) → Fin Q → k) :
    (F.value (marked B (Fin Q) x T) : ℝ) * (Q.choose h : ℝ) ^ F.wireDistance a b ≤
      F.value (marked B (Fin Q) b T) * (Q.choose h : ℝ) ^ F.wireDistance a x *
        (Q.choose (h + 1) : ℝ) ^ F.wireDistance x b +
      F.value (marked B (Fin Q) a T) * (Q.choose (h - 1) : ℝ) ^ F.wireDistance a x *
        (Q.choose h : ℝ) ^ F.wireDistance x b := by
  classical
  have : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
  have level_nonempty (r : ℕ) (hr : r ≤ Q) : Nonempty (Level Q r) :=
    Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos hr)
  have : Nonempty (Level Q h) := level_nonempty h hQ.le
  have : Nonempty (Level Q (h + 1)) := level_nonempty _ hQ
  have : Nonempty (Level Q (h - 1)) := level_nonempty _ (by omega)
  let createUp (i : Fin Q) (α : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.create ℤ i) z α
  let contractDown (j : Fin Q) (β : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.contract ℤ j) β z
  let contractLow (j : Fin Q) (α : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.contract ℤ j) z α
  let createBack (i : Fin Q) (β : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.create ℤ i) β z
  let P i j β α := ∑ z, createUp i α z * contractDown j β z
  let M i j β α := ∑ z, contractLow j α z * createBack i β z
  have hcar (i j : Fin Q) (β α : Level Q h) : P i j β α + M i j β α =
      if i = j ∧ β = α then 1 else 0 := by
    simpa only [P, M, createUp, contractDown, contractLow, createBack, mul_comm] using
      int_matrix_car k i j β α
  have hsplit := NNReal.coe_le_coe.mpr
    (value_marked_wire_le_split F B (Fin Q) (Level Q h) x a b T P M (fun i j β α ↦ by
      by_cases he : i = j ∧ β = α <;> simpa only [he, ite_true, ite_false] using hcar i j β α))
  rw [NNReal.coe_mul, NNReal.coe_add, F.value_wire_equiv a b (Fintype.equivFin (Level Q h)),
    F.value_wire_eq_rpow a b Fintype.card_pos, card_level] at hsplit
  have hp := F.value_splitMarkedTerm_le_plus B (Fin Q) (Level Q h) (Level Q (h + 1))
    x a b b T P createUp contractDown (fun _ _ _ _ ↦ rfl)
  have hm := F.value_splitMarkedTerm_le_minus B (Fin Q) (Level Q h) (Level Q (h - 1))
    x a b a T M contractLow createBack (fun _ _ _ _ ↦ rfl)
  simpa only [card_level, F.wireDistance_self, F.wireDistance_comm b x, Real.rpow_zero,
    one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hsplit.trans (add_le_add hp hm)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MarkedRelocation.lean
section

/-!
# Relocation of one marked tensor index

In Lemma A.1 of *VP and VNP differ over every field*, exterior multiplication
and contraction on the marked index split its product with a wire. Dividing
by the wire value leaves two ratios of adjacent exterior dimensions. Their
bounds over tensor powers yield geometric interpolation of the endpoint
values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open WireGeometry
open scoped NNReal

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

private theorem divide_exterior_wire {x y z h p m u t : ℝ} (hh : 0 < h)
    (hp : 0 ≤ p) (hm : 0 ≤ m)
    (bound : x * h ^ t ≤ y * h ^ (u * t) * p ^ ((1 - u) * t) +
      z * m ^ (u * t) * h ^ ((1 - u) * t)) :
    x ≤ y * (p / h) ^ ((1 - u) * t) + z * (m / h) ^ (u * t) := by
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hh t)).mp
  calc
    x * h ^ t ≤ _ := bound
    _ = (y * (p / h) ^ ((1 - u) * t) + z * (m / h) ^ (u * t)) * h ^ t := by
      rw [show h ^ t = h ^ (u * t) * h ^ ((1 - u) * t) by rw [← Real.rpow_add hh]; congr 1; ring]
      rw [Real.div_rpow hp hh.le, Real.div_rpow hm hh.le]
      field_simp

private theorem geometric_bound_of_equal_values {x y z u : ℝ} (hx : 0 < x)
    (hy : x = y) (hz : x = z) : x ≤ y ^ (1 - u) * z ^ u := by
  rw [← hy, ← hz, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]

/-- Lemma A.1. Placing a marked tensor index at a fractional point gives a
spectral value bounded by the weighted geometric mean of the endpoint
placements. The bound also holds for zero coefficient arrays. -/
theorem value_marked_atFraction_le (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a b c : J)
    (T : ((j : J) → B j) → I → k) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hfrac : @AtFraction J F.wirePseudoMetric a b u c) :
    (F.value (marked B I c T) : ℝ) ≤
      (F.value (marked B I a T) : ℝ) ^ (1 - u) * (F.value (marked B I b T) : ℝ) ^ u := by
  classical
  let v (j : J) : ℝ := F.value (marked B I j T)
  change v c ≤ v a ^ (1 - u) * v b ^ u
  have hnonneg (j : J) : 0 ≤ v j := (F.value _).coe_nonneg
  by_cases hz : F.value (marked B I c T) = 0
  · have hc : v c = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hz
    rw [hc]
    exact mul_nonneg (Real.rpow_nonneg (hnonneg a) _) (Real.rpow_nonneg (hnonneg b) _)
  have hpos (j : J) : 0 < v j := by
    apply lt_of_le_of_ne (hnonneg j)
    intro h
    exact hz ((F.value_marked_eq_zero_iff B I j c T).mp (NNReal.eq h.symm))
  have hI : Nonempty I := by
    rcases isEmpty_or_nonempty I with h | h
    · exact False.elim <| hz <| F.value_zero _ (funext fun x ↦ isEmptyElim ((x c).2 rfl))
    · exact h
  have hIpos := Fintype.card_pos (α := I)
  obtain ⟨hac, hcb⟩ := hfrac
  change F.wireDistance a c = u * F.wireDistance a b at hac
  change F.wireDistance c b = (1 - u) * F.wireDistance a b at hcb
  by_cases ht : F.wireDistance a b = 0
  · rw [ht, mul_zero] at hac hcb
    exact geometric_bound_of_equal_values (hpos c)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_dist_zero B I a c T hac).symm)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_dist_zero B I c b T hcb))
  by_cases hOne : Fintype.card I = 1
  · exact geometric_bound_of_equal_values (hpos c)
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_card_one B I c a T hOne))
      (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_marked_eq_of_card_one B I c b T hOne))
  have ht' : 0 < F.wireDistance a b := lt_of_le_of_ne (F.wireDistance_nonneg _ _) (Ne.symm ht)
  have hq : 2 ≤ Fintype.card I := by omega
  obtain ⟨hs₀, hs₁⟩ := relocation_log_bounds hq (hpos b) (hpos a) ht'
    (F.value_marked_move_le B I a b T) (by
      rw [F.wireDistance_comm a b]
      exact F.value_marked_move_le B I b a T)
  apply relocation_of_power_bounds hq (hpos b) (hpos a) ht' hu₀ hu₁ hs₀ hs₁
  intro n _ h hh hQ
  let Bn (j : J) := Fin n → B j
  let Q := Fintype.card I ^ n
  let Tn (x : (j : J) → Bn j) (i : Fin Q) := markedPowerTable n T x ((markedPowerIndex I n).symm i)
  have hv (j : J) : (F.value (marked Bn (Fin Q) j Tn) : ℝ) = v j ^ n := by
    simpa only [Bn, Q, Tn, v, NNReal.coe_pow] using
      congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (F.value_markedPower_fin B I j T n)
  have bound := F.value_marked_exterior_bound Bn hh hQ c a b Tn
  rw [hv, hv, hv, hac, hcb] at bound
  obtain ⟨hposH, _, _⟩ := VPVNP.ExteriorLevelRates.choose_adjacent_pos hh hQ
  exact divide_exterior_wire (by exact_mod_cast hposH) (by positivity) (by positivity) bound

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TwoMarkedTransport.lean
section

/-!
# Transporting two marked tensor indices

The two marked factors in Appendix A.3 may be placed at coincident parties.
To relocate one of them, keep the other as part of the background basis.
The two regroupings preserve every coefficient.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical

universe u v
variable {k : Type u} {J : Type v} (B : J → Type) [∀ j, Fintype (B j)]
    (I K : Type) [Fintype I] [Fintype K]
    (T : ((j : J) → B j) → I → K → k)

/-- An array with a marked row at `a` and a marked column at `b`. -/
noncomputable def twoMarked (a b : J) : Tensor k J where
  Basis j := B j × (j = a → I) × (j = b → K)
  finiteBasis _ := inferInstance
  coeff x := T (fun j ↦ (x j).1) ((x a).2.1 rfl) ((x b).2.2 rfl)

/-- View the second marked leg as part of the background. -/
def holdSecond (b : J) (x : (j : J) → B j × (j = b → K)) (i : I) : k :=
  T (fun j ↦ (x j).1) i ((x b).2 rfl)

/-- View the first marked leg as part of the background. -/
def holdFirst (a : J) (x : (j : J) → B j × (j = a → I)) (j : K) : k :=
  T (fun t ↦ (x t).1) ((x a).2 rfl) j

theorem twoMarked_coeff_eq_zero_iff [Zero k] (a b : J) :
    (twoMarked B I K T a b).coeff = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext x i j
    exact congrFun h (fun t ↦ (x t, fun _ ↦ i, fun _ ↦ j))
  · intro h
    subst T
    rfl

variable [Fintype J] [Field k]

theorem twoMarked_first_mutual (a b : J) :
    let P := twoMarked B I K T a b
    let U := marked (fun j ↦ B j × (j = b → K)) I a (holdSecond B I K T b)
    Restricts P U ∧ Restricts U P := by
  let e (j : J) : (B j × (j = b → K)) × (j = a → I) ≃ B j × (j = a → I) × (j = b → K) :=
    { toFun x := (x.1.1, x.2, x.1.2)
      invFun x := ((x.1, x.2.2), x.2.1)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

theorem twoMarked_second_mutual (a b : J) :
    let P := twoMarked B I K T a b
    let U := marked (fun j ↦ B j × (j = a → I)) K b (holdFirst B I K T a)
    Restricts P U ∧ Restricts U P := by
  exact restricts_of_reindex
    (fun j ↦ Equiv.prodAssoc (B j) (j = a → I) (j = b → K)) (fun _ ↦ rfl)

/-- With trivial background and the identity coefficient table, the two
marked legs give the equality wire at their chosen parties. -/
theorem twoMarked_wire_mutual (a b : J) :
    let W := twoMarked (fun _ : J ↦ Unit) I I (fun _ i j ↦ if i = j then (1 : k) else 0) a b
    Restricts W (wire a b I) ∧ Restricts (wire a b I) W := by
  let e (j : J) : (j = a → I) × (j = b → I) ≃ Unit × (j = a → I) × (j = b → I) :=
    { toFun x := ((), x)
      invFun x := x.2
      left_inv _ := rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

/-- Combining first-index and second-index relocation bounds gives the four
independent endpoint weights of (A.4). -/
theorem twoMarked_independent_bound (F : SpectralPoint k J)
    (a b : Bool → J) (c d : J) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (first : (F.value (twoMarked B I K T c d) : ℝ) ≤
      (F.value (twoMarked B I K T (a false) d) : ℝ) ^ (1-u) *
      (F.value (twoMarked B I K T (a true) d) : ℝ) ^ u)
    (second : ∀ i, (F.value (twoMarked B I K T (a i) d) : ℝ) ≤
      (F.value (twoMarked B I K T (a i) (b false)) : ℝ) ^ (1-v) *
      (F.value (twoMarked B I K T (a i) (b true)) : ℝ) ^ v) :
    (F.value (twoMarked B I K T c d) : ℝ) ≤ ∏ i : Bool, ∏ j : Bool,
      (F.value (twoMarked B I K T (a i) (b j)) : ℝ) ^
        ((SpectralGeometry.independentCoupling hu hv).mass i j) := by
  have h₀ := Real.rpow_le_rpow (by positivity) (second false) (sub_nonneg.mpr hu.2)
  have h₁ := Real.rpow_le_rpow (by positivity) (second true) hu.1
  have h := first.trans (mul_le_mul h₀ h₁ (by positivity) (by positivity))
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h
  simp only [Fintype.prod_bool, SpectralGeometry.independentCoupling, Bool.false_eq_true,
    ↓reduceIte]
  simpa only [mul_comm, mul_assoc, mul_left_comm] using h

/-- Equation (A.4). Relocation of each mark bounds the value at the two
fractional points by the independent product of all four endpoint values. -/
theorem SpectralPoint.value_twoMarked_atFraction_le (F : SpectralPoint k J)
    (a b : Bool → J) (c d : J) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hc : @WireGeometry.AtFraction _ F.wirePseudoMetric (a false) (a true) u c)
    (hd : @WireGeometry.AtFraction _ F.wirePseudoMetric (b false) (b true) v d) :
    (F.value (twoMarked B I K T c d) : ℝ) ≤ ∏ i : Bool, ∏ j : Bool,
      (F.value (twoMarked B I K T (a i) (b j)) : ℝ) ^
        ((SpectralGeometry.independentCoupling hu hv).mass i j) := by
  apply twoMarked_independent_bound B I K T F a b c d hu hv
  · simp only [F.value_eq_of_mutual (twoMarked_first_mutual B I K T _ d)]
    exact F.value_marked_atFraction_le _ I _ _ _ _ hu.1 hu.2 hc
  · intro i
    simp only [F.value_eq_of_mutual (twoMarked_second_mutual B I K T (a i) _)]
    exact F.value_marked_atFraction_le _ K _ _ _ _ hv.1 hv.2 hd

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TwoMarkedSplit.lean
section

/-!
# Tensor nodes in the endpoint-coupling split

Appendix A.3 splits the first marked index while retaining the second.
The exterior column and row become background indices at the fixed endpoints,
so that a child is again a two-marked table with both marks free to move.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v

/-- A coefficient table with two movable indices and a finite background
basis at each party. The background may grow at successive splits. -/
structure TwoMarkedNode (k : Type u) (J : Type v) (I K : Type) where
  /-- Finite background basis at each party, separate from the two movable indices of the node. -/
  Basis : J → Type
  finiteBasis : ∀ j, Fintype (Basis j)
  /-- Tensor coefficients indexed by a background basis assignment and the two independently
  marked indices. -/
  coeff : ((j : J) → Basis j) → I → K → k

attribute [instance] TwoMarkedNode.finiteBasis

namespace TwoMarkedNode

variable {k : Type u} {J : Type v} {I K : Type} [Fintype I] [Fintype K]

/-- Place the two indices without moving any background index. -/
noncomputable def place (W : TwoMarkedNode k J I K) (a b : J) : Tensor k J :=
  twoMarked W.Basis I K W.coeff a b

/-- The root table is the identity on a pair of marked indices. -/
noncomputable def wire [Zero k] [One k] (q : ℕ) : TwoMarkedNode k J (Fin q) (Fin q) where
  Basis _ := Unit
  finiteBasis _ := inferInstance
  coeff _ i j := @ite k (i = j) (Classical.propDecidable _) 1 0

/-- Contract the old first index against the last argument of the operator.
Its column lives at `a₀`, its row at `a₁`, and the new first index can be
placed anywhere. -/
noncomputable def child [CommSemiring k] (W : TwoMarkedNode k J I K) (a₀ a₁ : J)
    {H : Type} [Fintype H] (operator : H → H → I → I → k) : TwoMarkedNode k J I K where
  Basis j := W.Basis j × (j = a₀ → H) × (j = a₁ → H)
  finiteBasis _ := inferInstance
  coeff x i l := ∑ j, W.coeff (fun p => (x p).1) j l *
    operator ((x a₁).2.2 rfl) ((x a₀).2.1 rfl) i j

/-- `true` chooses contraction after creation. The intermediate level is
one higher on that branch and one lower on the `false` branch. -/
noncomputable def exteriorOperator [CommRing k] {q : ℕ} (b : ℕ) (branch : Bool)
    (β α : Level q b) (i j : Fin q) : k :=
  if branch then
    ∑ γ : Level q (b+1), entry k (Fock.contract k j) β γ * entry k (Fock.create k i) γ α
  else
    ∑ γ : Level q (b-1), entry k (Fock.create k i) β γ * entry k (Fock.contract k j) γ α

/-- One exterior split in the binary tree of Appendix A.3. -/
noncomputable def exteriorChild [CommRing k] {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (a₀ a₁ : J) (b : ℕ) (branch : Bool) : TwoMarkedNode k J (Fin q) K :=
  W.child a₀ a₁ (exteriorOperator b branch)

variable [Fintype J] [Field k]

theorem value_wire (F : SpectralPoint k J) (q : ℕ) (a b : J) :
    F.value ((wire q).place a b) = F.value (WireTensor.wire a b (Fin q)) :=
  F.value_eq_of_mutual (twoMarked_wire_mutual (k := k) (Fin q) a b)

/-- At each placement the sum of the two child arrays represents the parent
times the identity wire on the exterior level. -/
theorem value_exterior_split {q : ℕ} (F : SpectralPoint k J) (W : TwoMarkedNode k J (Fin q) K)
    (a₀ a₁ x y : J) (b : ℕ) :
    F.value (W.place x y) * F.value (WireTensor.wire a₀ a₁ (Level q b)) ≤
      F.value ((W.exteriorChild a₀ a₁ b true).place x y) +
      F.value ((W.exteriorChild a₀ a₁ b false).place x y) := by
  let P := (W.exteriorChild a₀ a₁ b true).place x y
  let M := (W.exteriorChild a₀ a₁ b false).place x y
  let Z := Tensor.mk P.Basis P.finiteBasis (fun z => P.coeff z + M.coeff z)
  let U := tensorProduct (W.place x y) (WireTensor.wire a₀ a₁ (Level q b))
  let e (j : J) : Z.Basis j ≃ U.Basis j :=
    { toFun z := ((z.1.1, z.2), z.1.2)
      invFun z := ((z.1.1, z.2), z.1.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  have h : Restricts U Z ∧ Restricts Z U := by
    apply restricts_of_reindex e
    intro z
    let α := (z a₀).1.2.1 rfl
    let β := (z a₁).1.2.2 rfl
    let i := (z x).2.1 rfl
    let t (j : Fin q) := W.coeff (fun p => (z p).1.1) j ((z y).2.2 rfl)
    change (∑ j, t j * exteriorOperator b true β α i j) +
      (∑ j, t j * exteriorOperator b false β α i j) =
      t i * (@ite k (α = β) (Classical.propDecidable _) 1 0)
    simp only [exteriorOperator, ↓reduceIte, Bool.false_eq_true]
    rw [matrix_car_apply]
    by_cases h : α = β <;> simp [h, eq_comm]
  rw [← F.value_tensorProduct, F.value_eq_of_mutual h]
  exact F.value_add_le (B := P.Basis) P.coeff M.coeff

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MarkedEndpointOperation.lean
section

/-!
# Acting at a single endpoint of a marked tensor

Appendix A.3 places both exterior operators at the same endpoint of the first
marked leg. One wire supplies the exterior index held by the other endpoint.
The second marked leg and all background indices pass through unchanged.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open scoped Classical

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

private def markedPairEquiv (B : J → Type) (I K : Type) (p y : J) :
    ((∀ j, B j) × I × K) ≃ ((j : J) → B j × (j = p → I) × (j = y → K)) where
  toFun v j := (v.1 j, fun _ ↦ v.2.1, fun _ ↦ v.2.2)
  invFun z := (fun j ↦ (z j).1, (z p).2.1 rfl, (z y).2.2 rfl)
  left_inv _ := rfl
  right_inv z := by
    funext j
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    all_goals funext h; subst j; rfl

private def wirePairEquiv (H : Type) (s p : J) :
    (H × H) ≃ ((j : J) → (j = s → H) × (j = p → H)) where
  toFun v _ := (fun _ ↦ v.1, fun _ ↦ v.2)
  invFun z := ((z s).1 rfl, (z p).2 rfl)
  left_inv _ := rfl
  right_inv z := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

namespace TwoMarkedNode

variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]
  (W : TwoMarkedNode k J I K) (op : H → H → I → I → k)

/-- Apply the matrix to the old marked leg at the row endpoint, using a wire to
supply the column index. Coincident endpoints are allowed. -/
theorem child_same_right_restriction (s p y : J) :
    Restricts (tensorProduct (W.place p y) (WireTensor.wire s p H))
      ((W.child s p op).place p y) := by
  let P := W.place p y
  let U := tensorProduct P (WireTensor.wire s p H)
  let V := (W.child s p op).place p y
  let L (j : J) (o : V.Basis j) (z : U.Basis j) : k :=
    (if o.1.1 = z.1.1 ∧ o.2.2 = z.1.2.2 ∧ o.1.2.1 = z.2.1 then 1 else 0) *
      (if h : j = p then op (o.1.2.2 h) (z.2.2 h) (o.2.1 h) (z.1.2.1 h) else 1)
  refine ⟨L, ?_⟩
  funext o
  let e : (((∀ j, W.Basis j) × I × K) × (H × H)) ≃ ((j : J) → U.Basis j) :=
    ((markedPairEquiv W.Basis I K p y).prodCongr (wirePairEquiv H s p)).trans
      (Equiv.arrowProdEquivProdArrow J P.Basis (WireTensor.wire (k := k) s p H).Basis).symm
  let f (z : (j : J) → U.Basis j) := (∏ j, L j (o j) (z j)) * U.coeff z
  let bg (j : J) := (o j).1.1
  let idx := (o p).2.1 rfl
  let second := (o y).2.2 rfl
  let col := (o s).1.2.1 rfl
  let row := (o p).1.2.2 rfl
  have eval (b : ∀ j, W.Basis j) (old : I) (v : K) (r t : H) :
      f (e ((b,old,v),(r,t))) =
        (if bg = b ∧ second = v ∧ col = r then 1 else 0) *
          op row t idx old * (W.coeff b old v * (if r = t then 1 else 0)) := by
    change (∏ j, (if (o j).1.1 = b j ∧ (o j).2.2 = (fun _ ↦ v) ∧ (o j).1.2.1 = (fun _ ↦ r)
      then (1 : k) else 0) *
        (if h : j = p then op ((o j).1.2.2 h) t ((o j).2.1 h) old else 1)) *
      (W.coeff b old v * (if r = t then 1 else 0)) = _
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    have hp : (∀ j, (o j).1.1 = b j ∧ (o j).2.2 = (fun _ ↦ v) ∧ (o j).1.2.1 = (fun _ ↦ r)) ↔
        bg = b ∧ second = v ∧ col = r := by
      constructor
      · intro h
        exact ⟨funext (fun j ↦ (h j).1), congrFun (h y).2.1 rfl, congrFun (h s).2.2 rfl⟩
      · rintro ⟨rfl,rfl,rfl⟩ j
        refine ⟨rfl, ?_, ?_⟩
        all_goals funext h; subst j; rfl
    simp only [hp]
    rw [Fintype.prod_dite_eq']
  change (∑ z, f z) = V.coeff o
  rw [← e.sum_comp f]
  simp_rw [Fintype.sum_prod_type, eval]
  simp [ite_mul, mul_ite, ite_and, V, place, twoMarked, child, bg, col, row, idx, second,
    mul_comm]

/-- At the column endpoint, swap the two exterior legs before applying the matrix. -/
theorem child_same_left_restriction (s p y : J) :
    Restricts (tensorProduct (W.place s y) (WireTensor.wire s p H))
      ((W.child s p op).place s y) := by
  have h := W.child_same_right_restriction (fun α β ↦ op β α) p s y
  refine ((Restricts.refl _).tensorProduct (wire_swap s p H).1).trans (h.trans ?_)
  let P := (W.child p s (fun α β ↦ op β α)).place s y
  let V := (W.child s p op).place s y
  let e (j : J) : V.Basis j ≃ P.Basis j :=
    { toFun z := ((z.1.1, z.1.2.2, z.1.2.1), z.2)
      invFun z := ((z.1.1, z.1.2.2, z.1.2.1), z.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  exact (restricts_of_reindex (T := P) (U := V) e (fun _ ↦ rfl)).1

/-- Both operators can act at either endpoint. The single exterior wire costs
its dimension raised to the distance between the two fixed endpoints. -/
theorem value_child_same_le (F : SpectralPoint k J) (s p x y : J) (hx : x = s ∨ x = p)
    (hH : 0 < Fintype.card H) :
    (F.value ((W.child s p op).place x y) : ℝ) ≤
      (F.value (W.place x y) : ℝ) * (Fintype.card H : ℝ) ^ F.wireDistance s p := by
  have h : Restricts (tensorProduct (W.place x y) (WireTensor.wire s p H))
      ((W.child s p op).place x y) := by
    rcases hx with rfl | rfl
    · exact W.child_same_left_restriction op _ _ _
    · exact W.child_same_right_restriction op _ _ _
  have hb := NNReal.coe_le_coe.mpr (F.monotone h)
  rwa [F.value_tensorProduct, NNReal.coe_mul, F.value_wire_equiv _ _ (Fintype.equivFin H),
    F.value_wire_eq_rpow _ _ hH] at hb

end TwoMarkedNode
end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TwoMarkedSplitBounds.lean
section

/-!
# Endpoint estimates for the children of an exterior split

The second marked index is held in the background when applying the local
operations of Appendix A.2 to a child from Appendix A.3.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.TwoMarkedNode

open scoped Classical
open ExteriorLevels Lemmata.FockCircuits

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J]
variable {I K H : Type} [Fintype I] [Fintype K] [Fintype H]

/-- Regroup the second marked index with the background so that the child
has precisely the three movable roles used in the one-mark exterior split. -/
theorem child_splitMarkedTerm_mutual (W : TwoMarkedNode k J I K) (s p x y : J)
    (op : H → H → I → I → k) :
    let P := (W.child s p op).place x y
    let V := splitMarkedTerm (fun j => W.Basis j × (j = y → K)) I H x s p
      (holdSecond W.Basis I K W.coeff y) (fun i j β α => op β α i j)
    Restricts P V ∧ Restricts V P := by
  let P := (W.child s p op).place x y
  let V := splitMarkedTerm (fun j => W.Basis j × (j = y → K)) I H x s p
    (holdSecond W.Basis I K W.coeff y) (fun i j β α => op β α i j)
  let e (j : J) : V.Basis j ≃ P.Basis j :=
    { toFun z := ((z.1.1, z.2 (some false), z.2 (some true)), z.2 none, z.1.2)
      invFun z := ((z.1.1, z.2.2), fun r => match r with
        | none => z.2.1
        | some false => z.1.2.1
        | some true => z.1.2.2)
      right_inv _ := rfl
      left_inv z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext r
        rcases r with _ | (_ | _) <;> rfl }
  exact restricts_of_reindex e (fun _ => rfl)

/-- The ordinary endpoint bound uses the exterior level itself as the
identity wire for either child. -/
theorem value_exteriorChild_same_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (s i j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b s).place (A i) (B j)) : ℝ) ≤
      (q.choose b : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A i) (B j)) : ℝ) := by
  have hi : A i = A false ∨ A i = A true := by cases i <;> simp
  have hH : 0 < Fintype.card (Level q b) := by
    rw [card_level]
    exact Nat.choose_pos hbq.le
  simpa only [exteriorChild, card_level, mul_comm] using
    W.value_child_same_le (exteriorOperator b s) F (A false) (A true) (A i) (B j) hi hH

private theorem level_nonempty {q b : ℕ} (h : b ≤ q) : Nonempty (Level q b) :=
  Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos h)

/-- At the column endpoint the positive branch is supplied from the row
endpoint through the level one degree higher. -/
theorem value_exteriorChild_plus_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b true).place (A false) (B j)) : ℝ) ≤
      (q.choose (b+1) : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A true) (B j)) : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Level q b) := level_nonempty hbq.le
  have : Nonempty (Level q (b+1)) := level_nonempty hbq
  let op := exteriorOperator (k := k) (q := q) b true
  have hc := F.value_eq_of_mutual (W.child_splitMarkedTerm_mutual (A false) (A true)
    (A false) (B j) op)
  have hp := F.value_eq_of_mutual (twoMarked_first_mutual W.Basis (Fin q) K W.coeff (A true) (B j))
  change (F.value ((W.child (A false) (A true) op).place (A false) (B j)) : ℝ) ≤
    _ * (F.value (twoMarked W.Basis (Fin q) K W.coeff (A true) (B j)) : ℝ)
  rw [hc, hp]
  have h := F.value_splitMarkedTerm_le_plus (fun p => W.Basis p × (p = B j → K))
    (Fin q) (Level q b) (Level q (b+1)) (A false) (A false) (A true) (A true)
    (holdSecond W.Basis (Fin q) K W.coeff (B j)) (fun i l β α => op β α i l)
    (fun i α z => entry k (Fock.create k i) z α)
    (fun l β z => entry k (Fock.contract k l) β z)
    (fun _ _ _ _ => by simp [op, exteriorOperator, mul_comm])
  simpa only [card_level, F.wireDistance_self, Real.rpow_zero, one_mul, mul_comm] using h

/-- At the row endpoint the negative branch is supplied from the column
endpoint through the level one degree lower. -/
theorem value_exteriorChild_minus_le {q : ℕ} (W : TwoMarkedNode k J (Fin q) K)
    (F : SpectralPoint k J) (A B : Bool → J) (b : ℕ) (hbq : b < q) (j : Bool) :
    (F.value ((W.exteriorChild (A false) (A true) b false).place (A true) (B j)) : ℝ) ≤
      (q.choose (b-1) : ℝ) ^ F.wireDistance (A false) (A true) *
        (F.value (W.place (A false) (B j)) : ℝ) := by
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Level q b) := level_nonempty hbq.le
  have : Nonempty (Level q (b-1)) := level_nonempty (by omega)
  let op := exteriorOperator (k := k) (q := q) b false
  have hc := F.value_eq_of_mutual (W.child_splitMarkedTerm_mutual (A false) (A true)
    (A true) (B j) op)
  have hp := F.value_eq_of_mutual (twoMarked_first_mutual W.Basis (Fin q) K W.coeff (A false) (B j))
  change (F.value ((W.child (A false) (A true) op).place (A true) (B j)) : ℝ) ≤
    _ * (F.value (twoMarked W.Basis (Fin q) K W.coeff (A false) (B j)) : ℝ)
  rw [hc, hp]
  have h := F.value_splitMarkedTerm_le_minus (fun p => W.Basis p × (p = B j → K))
    (Fin q) (Level q b) (Level q (b-1)) (A true) (A false) (A true) (A false)
    (holdSecond W.Basis (Fin q) K W.coeff (B j)) (fun i l β α => op β α i l)
    (fun l α z => entry k (Fock.contract k l) z α)
    (fun i β z => entry k (Fock.create k i) β z)
    (fun _ _ _ _ => by simp [op, exteriorOperator, mul_comm])
  simpa only [card_level, F.wireDistance_self, Real.rpow_zero, one_mul, mul_comm] using h

end WireTensor.TwoMarkedNode

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/WireCoupling.lean
section

/-!
# Coupling the endpoint choices of two spectral wire intervals

The recursive split in Appendix A.3 keeps the two marked legs open at every
node. Dividing by the product of the ancestor diagonal-wire values gives a
subadditive binary tree, whose endpoint values obey the shrinking cost tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open SpectralGeometry

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- The four pairwise distances between the endpoint choices. -/
noncomputable def wireEndpointTable (A B : Bool → J) : EndpointTable :=
  fun i j => F.wireDistance (A i) (B j)

theorem wireEndpointTable_gap (A B : Bool → J) (j : Bool) :
    |columnGap (F.wireEndpointTable A B) j| ≤ F.wireDistance (A false) (A true) := by
  apply abs_le.mpr
  change -F.wireDistance (A false) (A true) ≤
      F.wireDistance (A false) (B j) - F.wireDistance (A true) (B j) ∧
      F.wireDistance (A false) (B j) - F.wireDistance (A true) (B j) ≤
      F.wireDistance (A false) (A true)
  have h₀ := F.wireDistance_triangle (A true) (A false) (B j)
  rw [F.wireDistance_comm (A true) (A false)] at h₀
  have h₁ := F.wireDistance_triangle (A false) (A true) (B j)
  constructor <;> linarith

private theorem endpoint_cost_eq_of_zero {u v : ℝ} (A B : Bool → J)
    (ht : F.wireDistance (A false) (A true) = 0) (ρ π : EndpointCoupling u v) :
    ρ.cost (F.wireEndpointTable A B) = π.cost (F.wireEndpointTable A B) := by
  have hgap (j) : columnGap (F.wireEndpointTable A B) j = 0 :=
    abs_nonpos_iff.mp (ht ▸ F.wireEndpointTable_gap A B j)
  apply sub_eq_zero.mp
  simp only [coupling_cost_sub, hgap, sub_self, mul_zero]

/-- The two-mark tensor at a path in the exterior split tree. Each level is
chosen from the endpoint table *before* the new branch is taken. -/
private noncomputable def couplingNode (q : ℕ) (t : ℝ) (A : Bool → J) (M : EndpointTable)
    (p : List Bool) : TwoMarkedNode k J (Fin q) (Fin q) :=
  p.reverseRecOn (TwoMarkedNode.wire q) fun pre branch W =>
    W.exteriorChild (A false) (A true) (couplingLevel q t (leafTable M pre)) branch

/-- Product of the values of the exterior-level wires along the ancestry. -/
private noncomputable def ancestry (q : ℕ) (t : ℝ) (M : EndpointTable) (p : List Bool) : ℝ :=
  p.reverseRecOn 1 fun pre _ D => D * (q.choose (couplingLevel q t (leafTable M pre)) : ℝ) ^ t

private theorem ancestry_pos {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {M : EndpointTable} (hgap : ∀ j, |columnGap M j| ≤ t) (p : List Bool) :
    0 < ancestry q t M p := by
  induction p using List.reverseRecOn with
  | nil => simp [ancestry]
  | append_singleton p b ih =>
    have hlev := couplingLevel_bounds hq ht (leafTable_columnGap_mem M p hgap)
    have hn := Nat.choose_pos hlev.2.1.le
    simpa only [ancestry, List.reverseRecOn_concat] using mul_pos ih
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) t)

private theorem level_wire_value (A : Bool → J) {q b : ℕ} (hb : b ≤ q) :
    (F.value (WireTensor.wire (A false) (A true) (ExteriorLevels.Level q b)) : ℝ) =
    (q.choose b : ℝ) ^ F.wireDistance (A false) (A true) := by
  rw [F.value_wire_equiv _ _ (Fintype.equivFin _), ExteriorLevels.card_level]
  exact F.value_wire_eq_rpow _ _ (Nat.choose_pos hb)

private theorem normalized_same {x y D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (h : x ≤ H*y) : x / (D*H) ≤ y/D := by
  apply (div_le_div_iff₀ (mul_pos hD hH) hD).2
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hD.le

private theorem normalized_cross {x y D H C t : ℝ} (hD : 0 < D) (hH : 0 < H) (hC : 0 ≤ C)
    (h : x ≤ C ^ t * y) : x / (D * H ^ t) ≤ (C/H) ^ t * (y/D) := by
  have ht := Real.rpow_pos_of_pos hH t
  rw [Real.div_rpow hC hH.le, div_mul_div_comm, mul_comm (H ^ t) D]
  exact div_le_div_of_nonneg_right h (mul_pos hD ht).le

private theorem normalized_split {x y z D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (h : x*H ≤ y+z) : x/D ≤ y/(D*H) + z/(D*H) := by
  rw [← add_div, div_le_div_iff₀ hD (mul_pos hD hH)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right h hD.le

private theorem coupling_wire_power_bound {q : ℕ} (hq : 2 ≤ q)
    (A B : Bool → J) (c x : J) {u v : ℝ} (ρ π : EndpointCoupling u v)
    (ht : 0 < F.wireDistance (A false) (A true))
    (independent : ∀ W : TwoMarkedNode k J (Fin q) (Fin q), (F.value (W.place c x) : ℝ) ≤
      ∏ i, ∏ j, (F.value (W.place (A i) (B j)) : ℝ) ^ ρ.mass i j)
    (a : ℕ) :
    (q : ℝ) ^ F.wireDistance c x ≤ (2 : ℝ) ^ a *
      (q : ℝ) ^ (π.cost (F.wireEndpointTable A B) + 2 * F.wireDistance (A false) (A true) * (1/2)^a) := by
  let t := F.wireDistance (A false) (A true)
  let M := F.wireEndpointTable A B
  let W (p : List Bool) := couplingNode (k := k) q t A M p
  let D (p : List Bool) := ancestry q t M p
  let b (p : List Bool) := couplingLevel q t (leafTable M p)
  let H (p : List Bool) := (q.choose (b p) : ℝ) ^ t
  let V (p : List Bool) (i j : J) := (F.value ((W p).place i j) : ℝ) / D p
  have hgap : ∀ j, |columnGap M j| ≤ t := F.wireEndpointTable_gap A B
  have hD (p) : 0 < D p := ancestry_pos hq ht hgap p
  have hb (p) : 1 ≤ b p ∧ b p < q := by
    obtain ⟨h₁, h₂, _⟩ := couplingLevel_bounds hq ht (leafTable_columnGap_mem M p hgap)
    exact ⟨h₁, h₂⟩
  have hdim (p) : 0 < (q.choose (b p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hb p).2.le)
  have hH (p) : 0 < H p := Real.rpow_pos_of_pos (hdim p) t
  have hV (p : List Bool) (s : Bool) (i j : J) : V (p ++ [s]) i j =
      (F.value (((W p).exteriorChild (A false) (A true) (b p) s).place i j) : ℝ) / (D p * H p) := by
    simp only [V, W, D, H, b, couplingNode, ancestry, List.reverseRecOn_concat]
  have hroot (i j : J) : V [] i j = (q : ℝ) ^ F.wireDistance i j := by
    simp only [V, W, D, couplingNode, ancestry, List.reverseRecOn_nil, div_one, TwoMarkedNode.value_wire]
    exact F.value_wire_eq_rpow _ _ (by omega)
  have hend := endpoint_tree_bounds hq ht a M hgap (fun p i j => V p (A i) (B j))
    (fun p i j => div_nonneg (NNReal.coe_nonneg _) (hD p).le) (fun i j => (hroot (A i) (B j)).le)
    (fun p _ s i j => by
      rw [hV]
      exact normalized_same (hD p) (hH p) ((W p).value_exteriorChild_same_le F A B (b p) (hb p).2 s i j))
    (fun p _ j => by
      rw [hV]
      exact normalized_cross (hD p) (hdim p) (Nat.cast_nonneg _)
        ((W p).value_exteriorChild_plus_le F A B (b p) (hb p).2 j))
    (fun p _ j => by
      rw [hV]
      exact normalized_cross (hD p) (hdim p) (Nat.cast_nonneg _)
        ((W p).value_exteriorChild_minus_le F A B (b p) (hb p).2 j))
  rw [← hroot c x]
  apply coupling_tree_bound ρ π M hgap (by exact_mod_cast (show 1 ≤ q by omega)) a (fun p => V p c x)
  · intro p _
    rw [hV, hV]
    apply normalized_split (hD p) (hH p)
    have h := TwoMarkedNode.value_exterior_split F (W p) (A false) (A true) c x (b p)
    have h' := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_mul, NNReal.coe_add, F.level_wire_value A (hb p).2.le] at h'
    exact h'
  · intro p hp
    exact normalized_endpoint_product_bound ρ (by exact_mod_cast (show 0 < q by omega)) (hD p)
      (fun _ _ => NNReal.coe_nonneg _) (independent (W p)) (hend p hp.le)

/-- The two-mark independent product inequality implies the bound for every endpoint coupling. -/
theorem wireDistance_endpointCoupling_of_product_bound (A B : Bool → J) (c x : J)
    {u v : ℝ} (ρ π : EndpointCoupling u v)
    (independent : ∀ q : ℕ, 2 ≤ q → ∀ W : TwoMarkedNode k J (Fin q) (Fin q),
      (F.value (W.place c x) : ℝ) ≤
      ∏ i, ∏ j, (F.value (W.place (A i) (B j)) : ℝ) ^ ρ.mass i j) :
    F.wireDistance c x ≤ π.cost (F.wireEndpointTable A B) := by
  rcases (F.wireDistance_nonneg (A false) (A true)).eq_or_lt with hzero | ht
  · have val (i j : J) : (F.value ((TwoMarkedNode.wire 2).place i j) : ℝ) = (2 : ℝ) ^ F.wireDistance i j := by
      rw [TwoMarkedNode.value_wire]
      exact F.value_wire_eq_rpow _ _ (by decide : 0 < 2)
    have h := normalized_endpoint_product_bound (N := F.wireEndpointTable A B) (D := 1)
      ρ (by norm_num : (0 : ℝ) < 2) (by norm_num) (fun _ _ => NNReal.coe_nonneg _)
      (independent 2 (by decide) (TwoMarkedNode.wire 2))
      (fun i j => by simp only [div_one, val, wireEndpointTable]; rfl)
    rw [div_one, val, F.endpoint_cost_eq_of_zero A B hzero.symm ρ π] at h
    exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  · apply le_of_dyadic_amplification
    intro a n hn
    have hq : 2 ≤ (2:ℕ)^n := (le_refl 2).trans
      (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hn)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      F.coupling_wire_power_bound hq A B c x ρ π ht (independent _ hq) a

/-- Equation (A.3). Every coupling of the endpoint choices bounds the
distance between the two fractional points. -/
theorem wireDistance_endpointCoupling (A B : Bool → J) (c x : J) {u v : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hc : @WireGeometry.AtFraction J F.wirePseudoMetric (A false) (A true) u c)
    (hx : @WireGeometry.AtFraction J F.wirePseudoMetric (B false) (B true) v x)
    (π : EndpointCoupling u v) :
    F.wireDistance c x ≤ π.cost (F.wireEndpointTable A B) := by
  apply F.wireDistance_endpointCoupling_of_product_bound A B c x (independentCoupling hu hv) π
  intro q _ W
  exact F.value_twoMarked_atFraction_le W.Basis (Fin q) (Fin q) W.coeff A B c x hu hv hc hx

/-- Pair the first endpoints and the second endpoints with equal interval parameter. -/
private def diagonalCoupling {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) : EndpointCoupling u u where
  mass i j := if i = j then (if i then u else 1-u) else 0
  nonneg i j := by cases i <;> cases j <;> simp [hu.1, hu.2]
  row₀ := by simp
  row₁ := by simp
  col₀ := by simp
  col₁ := by simp

/-- Lemma 2.2. Interpolating at the same fraction on two wire intervals
bounds the distance by the correspondingly weighted endpoint distances. -/
theorem fractionTransport :
    @WireGeometry.FractionTransport J F.wirePseudoMetric := by
  intro a b c d x y t ht₀ ht₁ hx hy
  let A (i : Bool) := if i then b else a
  let B (i : Bool) := if i then d else c
  have ht := And.intro ht₀ ht₁
  have e := F.wireDistance_endpointCoupling A B x y ht ht hx hy (diagonalCoupling ht)
  change F.wireDistance x y ≤ (1-t) * F.wireDistance a c + t * F.wireDistance b d
  simpa only [EndpointCoupling.cost, wireEndpointTable, A, B, diagonalCoupling,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero] using e

end WireTensor.SpectralPoint

namespace WireGeometry

/-- The spectral transport inequality passes to every jointly realizable
finite configuration by cancellation of the realization's positive scale. -/
theorem realizable_fractionTransport {k X : Type*} [Field k] [PseudoMetricSpace X]
    (hX : RealizableConfigurations k X) : FractionTransport X :=
  fractionTransport_of_realizable (fun _ _ _ F => F.fractionTransport) hX

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralSectorMap.lean
section

/-!
# Interpolation on a sector of the spectral wire geometry

Section 4.1 constructs a sector from two constant-speed segments or rays
whose distance at parameter `r` equals `c * r`. Equation (2.2) forces
affine interpolation of sector coordinates to trace a constant-speed segment.
Taking the radial parameter set to be `Icc 0 R` gives a triangle, and taking
it to be `Ici 0` gives the entire quadrant.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

variable {X : Type*} [PseudoMetricSpace X]

/-- Coordinates in the nonnegative quadrant with radius in `S`. -/
def sectorDomain (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ S}

/-- Convexity of the radial interval gives convexity of the sector. -/
theorem sectorDomain_convex {S : Set ℝ} (hS : Convex ℝ S) : Convex ℝ (sectorDomain S) := by
  intro p hp q hq u v hu hv huv
  refine ⟨add_nonneg (mul_nonneg hu hp.1) (mul_nonneg hv hq.1),
    add_nonneg (mul_nonneg hu hp.2.1) (mul_nonneg hv hq.2.1), ?_⟩
  change u*p.1+v*q.1 + (u*p.2+v*q.2) ∈ S
  rw [show u*p.1+v*q.1 + (u*p.2+v*q.2) = u*(p.1+p.2)+v*(q.1+q.2) by ring]
  exact hS hp.2.2 hq.2.2 hu hv huv

theorem sectorRatio_mem (p : ℝ × ℝ) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    0 ≤ p.2 / (p.1 + p.2) ∧ p.2 / (p.1 + p.2) ≤ 1 :=
  ⟨div_nonneg hp₂ (add_nonneg hp₁ hp₂), div_le_one_of_le₀ (by linarith) (add_nonneg hp₁ hp₂)⟩

theorem sectorRatio_mul (p : ℝ × ℝ) (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    p.2 / (p.1 + p.2) * (p.1 + p.2) = p.2 := by
  by_cases h : p.1 + p.2 = 0
  · have : p.2 = 0 := by linarith
    simp [this]
  · exact div_mul_cancel₀ _ h

/-- The point at fraction `v / (u + v)` on the chord joining the two rays at radius `u + v`.
The total function is used only on its sector domain. -/
noncomputable def sectorPoint (hf : HasFractions X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  if hp : 0 ≤ p.1 ∧ 0 ≤ p.2 then
    (hf (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2))
      (sectorRatio_mem p hp.1 hp.2).1 (sectorRatio_mem p hp.1 hp.2).2).choose
  else a 0

theorem sectorPoint_radial_fraction (hf : HasFractions X) (a b : ℝ → X) (p : ℝ × ℝ)
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) :
    AtFraction (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2)) (sectorPoint hf a b p) := by
  rw [sectorPoint, dite_eq_left ⟨hp₁, hp₂⟩]
  exact Exists.choose_spec _

/-- Distances from the two ends of the chord at the given radius. -/
theorem sectorPoint_boundary_distances (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p : ℝ × ℝ} (hp : p ∈ sectorDomain S) :
    dist (a (p.1 + p.2)) (sectorPoint hf a b p) = c * p.2 ∧
    dist (sectorPoint hf a b p) (b (p.1 + p.2)) = c * p.1 := by
  obtain ⟨h₁, h₂⟩ := sectorPoint_radial_fraction hf a b p hp.1 hp.2.1
  rw [hc _ hp.2.2] at h₁ h₂
  have he := sectorRatio_mul p hp.1 hp.2.1
  constructor <;> linarith only [h₁, h₂, congrArg (c * ·) he]

/-- The horizontal coordinate axis agrees, up to distance zero, with the first ray. -/
theorem sectorPoint_axis_left (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {r : ℝ} (hr : 0 ≤ r) (hS : r ∈ S) : dist (a r) (sectorPoint hf a b (r, 0)) = 0 := by
  have hp : (r, 0) ∈ sectorDomain S := ⟨hr, le_rfl, by simpa using hS⟩
  simpa using (sectorPoint_boundary_distances hf a b hc hp).1

/-- The vertical coordinate axis agrees, up to distance zero, with the second ray. -/
theorem sectorPoint_axis_right (hf : HasFractions X) (a b : ℝ → X)
    {S : Set ℝ} {c : ℝ} (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {r : ℝ} (hr : 0 ≤ r) (hS : r ∈ S) : dist (sectorPoint hf a b (0, r)) (b r) = 0 := by
  have hp : (0, r) ∈ sectorDomain S := ⟨le_rfl, hr, by simpa using hS⟩
  simpa using (sectorPoint_boundary_distances hf a b hc hp).2

/-- A constant-speed boundary ray carries affine combinations of parameters to fractions. -/
private theorem ray_fraction {S : Set ℝ} {a : ℝ → X} {A : ℝ}
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    {r s t : ℝ} (hr : r ∈ S) (hs : s ∈ S) (hm : (1 - t) * r + t * s ∈ S)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtFraction (a r) (a s) t (a ((1-t)*r+t*s)) := by
  constructor
  · rw [ha _ hr _ hm, ha _ hr _ hs, show r - ((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht]
    ring
  · rw [ha _ hm _ hs, ha _ hr _ hs, show (1-t)*r+t*s - s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
    ring

/-- Interpolating the coordinates of any two points in the sector interpolates their
images at the same fraction. This applies to both boundary and interior points. -/
theorem sectorPoint_atFraction (hf : HasFractions X) (hT : FractionTransport X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r - s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    AtFraction (sectorPoint hf a b p) (sectorPoint hf a b q) t
      (sectorPoint hf a b ((1-t) • p + t • q)) := by
  let v := (1-t) • p + t • q
  have v₁ : v.1 = (1-t)*p.1+t*q.1 := rfl
  have v₂ : v.2 = (1-t)*p.2+t*q.2 := rfl
  have vr : v.1+v.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [v₁, v₂]; ring
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hm := hS hp.2.2 hq.2.2 h₀ ht (show 1-t+t = 1 by ring)
  have hv : v ∈ sectorDomain S :=
    ⟨add_nonneg (mul_nonneg h₀ hp.1) (mul_nonneg ht hq.1),
     add_nonneg (mul_nonneg h₀ hp.2.1) (mul_nonneg ht hq.2.1), vr ▸ hm⟩
  have hva := ray_fraction ha hp.2.2 hq.2.2 hm ht ht'
  have hvb := ray_fraction hb hp.2.2 hq.2.2 hm ht ht'
  rw [← vr] at hva hvb
  obtain ⟨w, hw⟩ := hf (sectorPoint hf a b p) (sectorPoint hf a b q) t ht ht'
  have hu := hT ht ht' hva hw
  have hz := hT ht ht' hw hvb
  obtain ⟨hap, hbp⟩ := sectorPoint_boundary_distances hf a b hc hp
  obtain ⟨haq, hbq⟩ := sectorPoint_boundary_distances hf a b hc hq
  rw [hap, haq] at hu
  rw [hbp, hbq] at hz
  have htri := dist_triangle (a (v.1 + v.2)) w (b (v.1 + v.2))
  rw [hc _ hv.2.2] at htri
  have hwf : AtFraction (a (v.1+v.2)) (b (v.1+v.2)) (v.2/(v.1+v.2)) w := by
    have hu' : dist (a (v.1+v.2)) w ≤ c*v.2 := hu.trans_eq (by rw [v₂]; ring)
    have hz' : dist w (b (v.1+v.2)) ≤ c*v.1 := hz.trans_eq (by rw [v₁]; ring)
    have hmul := congrArg (c * ·) (sectorRatio_mul v hv.1 hv.2.1)
    constructor <;> rw [hc _ hv.2.2] <;> linarith only [hu', hz', htri, hmul]
  have hrat := sectorRatio_mem v hv.1 hv.2.1
  have hwH := hwf.dist_eq_zero_of_transport hT hrat.1 hrat.2
    (sectorPoint_radial_fraction hf a b v hv.1 hv.2.1)
  constructor
  · exact (PseudoMetricSpace.dist_eq_of_dist_zero _ hwH).symm.trans hw.1
  · rw [dist_comm]
    exact (PseudoMetricSpace.dist_eq_of_dist_zero _ hwH).symm.trans ((dist_comm _ _).trans hw.2)

/-- Exact distance between two fractions of the same chord, before passing to the metric
quotient. -/
private theorem chord_distance_of_le (hf : HasFractions X) (hT : FractionTransport X)
    {a b x y : X} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hx : AtFraction a b s x) (hy : AtFraction a b t y) :
    dist x y = (t - s) * dist a b := by
  let k := s / t
  have hk : 0 ≤ k := div_nonneg hs (hs.trans hst)
  have hk' : k ≤ 1 := div_le_one_of_le₀ hst (hs.trans hst)
  have hkt : k * t = s := by
    by_cases h : t = 0
    · have : s = 0 := by linarith
      simp [k, h, this]
    · exact div_mul_cancel₀ _ h
  obtain ⟨w, hw⟩ := hf a y k hk hk'
  have haw : dist a w = s * dist a b := by rw [hw.1, hy.1, ← mul_assoc, hkt]
  have hwy : dist w y = (t-s) * dist a b := by
    rw [hw.2, hy.1]
    linarith only [congrArg (· * dist a b) hkt]
  have hwb : AtFraction a b s w := by
    refine ⟨haw, ?_⟩
    linarith only [haw, hwy, hy.2, dist_triangle a w b, dist_triangle w y b]
  have hzero := hx.dist_eq_zero_of_transport hT hs (hst.trans ht) hwb
  rw [dist_comm x y, PseudoMetricSpace.dist_eq_of_dist_zero y hzero, dist_comm y w, hwy]

theorem AtFraction.chord_distance (hf : HasFractions X) (hT : FractionTransport X)
    {a b x y : X} {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : AtFraction a b s x) (hy : AtFraction a b t y) :
    dist x y = |s-t| * dist a b := by
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact chord_distance_of_le hf hT hs h ht' hx hy
  · rw [dist_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
    exact chord_distance_of_le hf hT ht h hs' hy hx

/-- A uniform continuity estimate comparing two slices. In particular it has no denominator
at the vertex of the sector. -/
theorem sectorPoint_distance_le (hf : HasFractions X) (hT : FractionTransport X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ}
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r - s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain S) (hq : q ∈ sectorDomain S) :
    dist (sectorPoint hf a b p) (sectorPoint hf a b q) ≤
      (max A B + |c|) * |(p.1+p.2) - (q.1+q.2)| + |c| * |p.2-q.2| := by
  let r := p.1+p.2
  let R := q.1+q.2
  let s := p.2/r
  let t := q.2/R
  have hs := sectorRatio_mem p hp.1 hp.2.1
  have ht := sectorRatio_mem q hq.1 hq.2.1
  have hsr : s*r = p.2 := sectorRatio_mul p hp.1 hp.2.1
  have htR : t*R = q.2 := sectorRatio_mul q hq.1 hq.2.1
  have hR : 0 ≤ R := add_nonneg hq.1 hq.2.1
  obtain ⟨w, hw⟩ := hf (a R) (b R) s hs.1 hs.2
  have hrad := hT hs.1 hs.2 (sectorPoint_radial_fraction hf a b p hp.1 hp.2.1) hw
  rw [ha _ hp.2.2 _ hq.2.2, hb _ hp.2.2 _ hq.2.2] at hrad
  have hrad' : dist (sectorPoint hf a b p) w ≤ max A B * |r-R| := by
    apply hrad.trans
    change (1-s) * (A * |r-R|) + s * (B * |r-R|) ≤ _
    rw [← mul_assoc, ← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (le_max_left A B) (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left (le_max_right A B) hs.1]
  have hchord := hw.chord_distance hf hT hs.1 hs.2 ht.1 ht.2
    (sectorPoint_radial_fraction hf a b q hq.1 hq.2.1)
  rw [hc _ hq.2.2] at hchord
  change dist w (sectorPoint hf a b q) = |s-t| * (c*R) at hchord
  have hrat : |s-t| * R ≤ |r-R| + |p.2-q.2| := by
    calc
      |s-t| * R = |s*R-t*R| := by rw [← sub_mul, abs_mul, abs_of_nonneg hR]
      _ ≤ |s*R-s*r| + |s*r-t*R| := abs_sub_le _ _ _
      _ = s*|r-R| + |p.2-q.2| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs.1, abs_sub_comm R r, hsr, htR]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hs.2 (abs_nonneg (r-R))]
  have hchord' : dist w (sectorPoint hf a b q) ≤ |c| * (|r-R|+|p.2-q.2|) := by
    calc
      _ = c * (|s-t| * R) := by rw [hchord]; ring
      _ ≤ |c| * (|s-t| * R) := mul_le_mul_of_nonneg_right (le_abs_self c)
        (mul_nonneg (abs_nonneg _) hR)
      _ ≤ _ := mul_le_mul_of_nonneg_left hrat (abs_nonneg _)
  change _ ≤ (max A B + |c|)*|r-R| + |c| *|p.2-q.2|
  linarith only [dist_triangle (sectorPoint hf a b p) w (sectorPoint hf a b q), hrad', hchord']

/-- The sector map is continuous on the closed triangle or quadrant, including its vertex. -/
theorem sectorPoint_continuousOn (hf : HasFractions X) (hT : FractionTransport X)
    {a b : ℝ → X} {A B c : ℝ} {S : Set ℝ}
    (ha : ∀ r ∈ S, ∀ s ∈ S, dist (a r) (a s) = A * |r - s|)
    (hb : ∀ r ∈ S, ∀ s ∈ S, dist (b r) (b s) = B * |r - s|)
    (hc : ∀ r ∈ S, dist (a r) (b r) = c * r) :
    ContinuousOn (sectorPoint hf a b) (sectorDomain S) := by
  intro q hq
  apply tendsto_iff_dist_tendsto_zero.mpr
  let g (p : ℝ × ℝ) := (max A B + |c|) * |(p.1+p.2) - (q.1+q.2)| + |c| * |p.2-q.2|
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) (g := g)
  · exact Filter.Eventually.mono self_mem_nhdsWithin fun _ hp ↦
      sectorPoint_distance_le hf hT ha hb hc hp hq
  · have hg : Continuous g := by unfold g; fun_prop
    simpa [g] using (hg.continuousWithinAt (s := sectorDomain S) (x := q)).tendsto

end WireGeometry

end VPVNP
end Computability
end OAI

end
