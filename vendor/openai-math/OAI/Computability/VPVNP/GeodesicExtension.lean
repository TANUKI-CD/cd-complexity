-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.SpectralSectorMap
import OAI.Computability.VPVNP.ExtensionAmplification
import OAI.Computability.VPVNP.WireGeodesic
import OAI.Computability.VPVNP.SpectralRealizable
import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.Computability.VPVNP.SpectralMatching
import OAI.Computability.VPVNP.FlatteningKronecker
import OAI.Computability.VPVNP.QueryTape
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import OAI.Computability.VPVNP.PermanentRegroup

-- OAI/Computability/VPVNP/SplitWires.lean
section

/-!
# Contraction of a split pair of wires

In the first case of Theorem 2.4 of *VP and VNP differ over every field*,
the added party is the common endpoint of two bundles of binary wires.
Contracting with one covector gives a rectangular matrix on the old parties.
The identity covector on equal-size bundles recovers the old equality wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

/-- Two wire bundles with a common new endpoint and outside endpoints `a` and `b`. -/
noncomputable def splitWires (a b : J) (I K : Type w) [Fintype I] [Fintype K] :
    Tensor k (Option J) :=
  tensorProduct (wire none (some a) I) (wire none (some b) K)

/-- The center keeps one independent index for each bundle. -/
def splitCenterEquiv (a b : J) (I K : Type w) [Fintype I] [Fintype K] :
    I × K ≃ (splitWires (k := k) a b I K).Basis none where
  toFun z := ((fun _ ↦ z.1, fun h ↦ nomatch h), (fun _ ↦ z.2, fun h ↦ nomatch h))
  invFun z := (z.1.1 rfl, z.2.1 rfl)
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext h
    all_goals first | rfl | cases h

/-- The old legs keep just the corresponding outside endpoint indices. -/
def splitLeafEquiv (a b : J) (I K : Type w) [Fintype I] [Fintype K] (j : J) :
    (j = a → I) × (j = b → K) ≃ (splitWires (k := k) a b I K).Basis (some j) where
  toFun z := (((fun h : some j = none ↦ nomatch h), fun h ↦ z.1 (Option.some.inj h)),
              ((fun h : some j = none ↦ nomatch h), fun h ↦ z.2 (Option.some.inj h)))
  invFun z := (fun h ↦ z.1.2 (congrArg some h), fun h ↦ z.2.2 (congrArg some h))
  left_inv _ := rfl
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext h
    all_goals first | rfl | cases h

/-- In endpoint bases a covector is a rectangular matrix of independent entries. -/
def splitMatrix (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k) : Matrix I K k :=
  fun i j ↦ ξ (splitCenterEquiv a b I K (i, j))

/-- Exact readout of the matrix supplied by the center covector. -/
theorem contractCenter_splitWires_coeff (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k)
    (x : (j : J) → (splitWires (k := k) a b I K).Basis (some j)) :
    (contractCenter (splitWires a b I K) ξ).coeff x =
      splitMatrix a b I K ξ ((x a).1.2 rfl) ((x b).2.2 rfl) := by
  classical
  let f (c : (splitWires (k := k) a b I K).Basis none) :=
    ξ c * (splitWires (k := k) a b I K).coeff (withCenter c x)
  change (∑ c, f c) = _
  rw [← (splitCenterEquiv (k := k) a b I K).sum_comp f, Fintype.sum_prod_type]
  change (∑ i : I, ∑ j : K, ξ (splitCenterEquiv a b I K (i, j)) *
    ((if i = (x a).1.2 rfl then 1 else 0) * if j = (x b).2.2 rfl then 1 else 0)) = _
  simp [mul_ite, splitMatrix]

/-- A tensor power of an equality wire is one wire whose index is the tuple
of the individual edge indices. -/
theorem wire_power_mutual [Fintype J] (a b : J) (I : Type w) [Fintype I] (n : ℕ) :
    Restricts (wire (k := k) a b (Fin n → I)) (tensorPowerFin n (wire a b I)) ∧
      Restricts (tensorPowerFin n (wire (k := k) a b I)) (wire a b (Fin n → I)) := by
  classical
  let e (j : J) : (Fin n → (j = a → I) × (j = b → I)) ≃
      (j = a → Fin n → I) × (j = b → Fin n → I) :=
    { toFun := fun z ↦ (fun h i ↦ (z i).1 h, fun h i ↦ (z i).2 h)
      invFun := fun z i ↦ (fun h ↦ z.1 h i, fun h ↦ z.2 h i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro x
  simp only [tensorPowerFin, wire, Fintype.prod_boole, funext_iff]
  split_ifs <;> first | rfl | contradiction

/-- The split monomial before regrouping the parallel binary factors. -/
noncomputable def binarySplit (a b : J) (u v : ℕ) : Tensor.{u,v,0} k (Option J) :=
  tensorProduct (tensorPowerFin u (wire none (some a) (Fin 2)))
    (tensorPowerFin v (wire none (some b) (Fin 2)))

/-- Regrouping powers of two binary wires into the two dyadic bundles. -/
theorem binary_splitWires_mutual [Fintype J] (a b : J) (u v : ℕ) :
    let M := binarySplit (k := k) a b u v
    let S := splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))
    Restricts S M ∧ Restricts M S := by
  classical
  have bundle (j : J) (n : ℕ) :
      let W := wire (k := k) none (some j) (Fin (2 ^ n))
      let P := tensorPowerFin n (wire (k := k) none (some j) (Fin 2))
      Restricts W P ∧ Restricts P W := by
    let e : (Fin n → Fin 2) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
    have h := wire_power_mutual (k := k) none (some j) (Fin 2) n
    exact ⟨(wire_restricts_of_embedding _ _ e.toEmbedding).trans h.1,
      h.2.trans (wire_restricts_of_embedding _ _ e.symm.toEmbedding)⟩
  exact ⟨(bundle a u).1.tensorProduct (bundle b v).1, (bundle a u).2.tensorProduct (bundle b v).2⟩

/-- Contraction gives exactly the matrix tensor after local basis changes at the leaves. -/
theorem splitWires_matrix_mutual [Fintype J] (a b : J) (I K : Type w) [Fintype I] [Fintype K]
    (ξ : (splitWires (k := k) a b I K).Basis none → k) :
    let T := contractCenter (splitWires a b I K) ξ
    let M := matrixTensor a b (splitMatrix a b I K ξ)
    Restricts T M ∧ Restricts M T := by
  apply restricts_of_reindex (splitLeafEquiv a b I K)
  intro x
  exact (contractCenter_splitWires_coeff a b I K ξ (fun j ↦ splitLeafEquiv a b I K j (x j))).symm

/-- Conversely every matrix on the two outside endpoints occurs as a center contraction. -/
theorem exists_splitWires_matrix [Fintype J] (a b : J) {I K : Type w} [Fintype I] [Fintype K]
    (M : Matrix I K k) :
    ∃ ξ, Restricts (contractCenter (splitWires a b I K) ξ) (matrixTensor a b M) ∧
      Restricts (matrixTensor a b M) (contractCenter (splitWires a b I K) ξ) := by
  let e := splitCenterEquiv (k := k) a b I K
  let ξ := fun c ↦ M (e.symm c).1 (e.symm c).2
  have hM : splitMatrix a b I K ξ = M := by
    ext i j
    change M (e.symm (e (i, j))).1 (e.symm (e (i, j))).2 = M i j
    rw [e.symm_apply_apply]
  exact ⟨ξ, by simpa only [hM] using splitWires_matrix_mutual a b I K ξ⟩

/-- Embedding an old wire preserves both endpoint bases and adds a trivial
factor at the center. This identifies old and enlarged wire values. -/
theorem embedOld_wire_mutual [Fintype J] (a b : J) (I : Type) [Fintype I] :
    Restricts (embedOld (wire (k := k) a b I)) (wire (some a) (some b) I) ∧
      Restricts (wire (k := k) (some a) (some b) I) (embedOld (wire a b I)) := by
  let e (j : Option J) :
      (wire (k := k) (some a) (some b) I).Basis j ≃ (embedOld (wire (k := k) a b I)).Basis j :=
    match j with
    | none =>
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ ((fun h ↦ nomatch h), fun h ↦ nomatch h)
        left_inv := fun z ↦ by apply Prod.ext <;> funext h <;> cases h
        right_inv := fun _ ↦ rfl }
    | some j =>
      { toFun := fun z ↦ (fun h ↦ z.1 (congrArg some h), fun h ↦ z.2 (congrArg some h))
        invFun := fun z ↦ (fun h ↦ z.1 (Option.some.inj h), fun h ↦ z.2 (Option.some.inj h))
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro x
  rfl

section Field

variable {k : Type u} [Field k]

/-- Rank bound for the contraction matrix of the two dyadic bundles. -/
theorem rank_splitMatrix_le (a b : J) (u v : ℕ)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (splitMatrix a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ).rank ≤ 2 ^ min u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    exact Matrix.rank_le_height _
  · rw [min_eq_right h]
    exact Matrix.rank_le_width _

namespace SpectralPoint

variable [Fintype J]
variable (F : SpectralPoint k J)

/-- An extension on all old tensors restricts to the original wire pseudometric
at every pair of old parties. -/
theorem wireDistance_extension (H : SpectralPoint k (Option J))
    (extendsOld : ∀ T, H.value (embedOld T) = F.value T) (a b : J) :
    H.wireDistance (some a) (some b) = F.wireDistance a b := by
  apply congrArg (fun z : NNReal ↦ Real.log (z : ℝ) / Real.log 2)
  exact (H.value_eq_of_mutual (embedOld_wire_mutual a b (Fin 2))).symm.trans (extendsOld _)

private theorem dyadic_wire_value (a b : J) (n : ℕ) :
    (F.value (wire a b (Fin (2 ^ n))) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * F.wireDistance a b) := by
  rw [F.value_wire_eq_rpow a b (by positivity), Real.rpow_natCast_mul (by norm_num)]
  norm_cast

/-- The contracted value is bounded by the wire with the smaller dimension. -/
theorem value_splitWires_le_min (a b : J) (u v : ℕ)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (F.value (contractCenter (splitWires a b (Fin (2 ^ u)) (Fin (2 ^ v))) ξ) : ℝ) ≤
      (2 : ℝ) ^ ((min u v : ℕ) * F.wireDistance a b) := by
  let M := splitMatrix a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ
  have hm := (splitWires_matrix_mutual a b (Fin (2 ^ u)) (Fin (2 ^ v)) ξ).2
  rcases le_total u v with h | h
  · rw [min_eq_left h, ← F.dyadic_wire_value]
    exact_mod_cast F.monotone ((wire_restricts_matrixTensor_left a b M).trans hm)
  · rw [min_eq_right h, ← F.dyadic_wire_value]
    exact_mod_cast F.monotone ((wire_restricts_matrixTensor_right a b M).trans hm)

/-- Every joint center covector obeys the split target for arbitrary prescribed
nonnegative lengths whose sum equals the old wire distance. -/
theorem value_splitWires_le (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b)
    (ξ : (splitWires (k := k) a b (Fin (2 ^ u)) (Fin (2 ^ v))).Basis none → k) :
    (F.value (contractCenter (splitWires a b (Fin (2 ^ u)) (Fin (2 ^ v))) ξ) : ℝ) ≤
      (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  apply (F.value_splitWires_le_min a b u v ξ).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← hs, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left u v) h₁)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right u v) h₂)

/-- With equal bundle widths the identity covector attains the split target. -/
theorem exists_splitWires_value_eq (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ ξ, (F.value (contractCenter (splitWires a b (Fin (2 ^ n)) (Fin (2 ^ n))) ξ) : ℝ) =
      (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  obtain ⟨ξ, h⟩ := exists_splitWires_matrix a b (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) k)
  rw [matrixTensor_one] at h
  rw [← mul_add, hs, ← F.dyadic_wire_value]
  exact ⟨ξ, congrArg (fun z : NNReal ↦ (z : ℝ)) (F.value_eq_of_mutual h)⟩

/-- The same bound for a monomial in the original binary wire generators times any
embedded old tensor. The covector can couple all binary indices. -/
theorem value_binarySplit_monomial_le (T : Tensor.{u,v,0} k J) (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b)
    (ξ : (tensorProduct (embedOld T) (binarySplit a b u v)).Basis none → k) :
    (F.value (contractCenter (tensorProduct (embedOld T) (binarySplit a b u v)) ξ) : ℝ) ≤
      (F.value T : ℝ) * (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  rw [contractCenter_old_product, F.value_tensorProduct, NNReal.coe_mul]
  apply mul_le_mul_of_nonneg_left _ (F.value T).coe_nonneg
  obtain ⟨η, hη⟩ := contractCenter_restricts (binary_splitWires_mutual (k := k) a b u v).1
    (fun y ↦ ξ (PUnit.unit, y))
  exact (NNReal.coe_le_coe.mpr (F.monotone hη)).trans (F.value_splitWires_le a b u v h₁ h₂ hs η)

/-- Equal multiplicities attain the monomial target, with the embedded old factor
passing through the contraction. -/
theorem exists_binarySplit_monomial_eq (T : Tensor.{u,v,0} k J) (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ ξ, (F.value (contractCenter (tensorProduct (embedOld T) (binarySplit a b n n)) ξ) : ℝ) =
      (F.value T : ℝ) * (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  obtain ⟨η, hη⟩ := F.exists_splitWires_value_eq a b n hs
  obtain ⟨ξ, hξ⟩ := contractCenter_restricts (binary_splitWires_mutual (k := k) a b n n).2 η
  refine ⟨fun y ↦ ξ y.2, le_antisymm (F.value_binarySplit_monomial_le T a b n n h₁ h₂ hs _) ?_⟩
  rw [contractCenter_old_product, F.value_tensorProduct, NNReal.coe_mul, ← hη]
  exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (F.monotone hξ)) (F.value T).coe_nonneg

/-- The upper bound holds for the supremum of all joint contractions. -/
theorem contractionValue_binarySplit_monomial_le [Nonempty J]
    (T : Tensor.{u,v,0} k J) (a b : J) (u v : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    (F.contractionValue (tensorProduct (embedOld T) (binarySplit a b u v)) : ℝ) ≤
      (F.value T : ℝ) * (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  apply (F.isLUB_contractionValue _).2
  rintro _ ⟨ξ, rfl⟩
  exact F.value_binarySplit_monomial_le T a b u v h₁ h₂ hs ξ

/-- The supremum for equal multiplicities is the target itself. -/
theorem contractionValue_binarySplit_monomial_eq [Nonempty J]
    (T : Tensor.{u,v,0} k J) (a b : J) (n : ℕ) {l₁ l₂ : ℝ}
    (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (hs : l₁ + l₂ = F.wireDistance a b) :
    (F.contractionValue (tensorProduct (embedOld T) (binarySplit a b n n)) : ℝ) =
      (F.value T : ℝ) * (2 : ℝ) ^ ((n : ℝ) * l₁ + (n : ℝ) * l₂) := by
  apply le_antisymm (F.contractionValue_binarySplit_monomial_le T a b n n h₁ h₂ hs)
  obtain ⟨ξ, hξ⟩ := F.exists_binarySplit_monomial_eq T a b n h₁ h₂ hs
  rw [← hξ]
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue _ ξ)

end SpectralPoint

namespace RestrictionClass

variable [Fintype J]

/-- On restriction classes the two bundles are the corresponding monomial
in the two added generators. -/
@[simp] theorem ofTensor_binarySplit (a b : J) (u v : ℕ) :
    ofTensor (binarySplit (k := k) a b u v) =
      (ofTensor (wire none (some a) (Fin 2))) ^ u * (ofTensor (wire none (some b) (Fin 2))) ^ v := by
  simp only [binarySplit, ofTensor_tensorProduct, ofTensor_tensorPowerFin]

end RestrictionClass

end Field

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ContractionClass.lean
section

/-!
# Center contractions on restriction classes

The supremal contraction value descends to the extended-party restriction
classes. Its additivity evaluates the copy multiplicities on both sides of
the comparison in Theorem 2.4. Multiplication by an embedded old tensor
can also be evaluated, even with an arbitrary covector on the other factor.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J] (F : SpectralPoint k J)

/-- Real-valued supremal contraction on classes, preserving finite direct sums. -/
noncomputable def contractionClassValue : RestrictionClass k (Option J) →+ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.contractionValue T : ℝ)) (fun _ _ h ↦
    congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (le_antisymm (F.contractionValue_mono h.2)
      (F.contractionValue_mono h.1)))
  map_zero' := by
    change (F.contractionValue (diagonal (Fin 0)) : ℝ) = 0
    rw [F.contractionValue_zero]
    · rfl
    · funext x
      exact Fin.elim0 (x none)
  map_add' x y := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective x
    obtain ⟨U, rfl⟩ := ofTensor_surjective y
    change (F.contractionValue (directSum T U) : ℝ) = F.contractionValue T + F.contractionValue U
    rw [F.contractionValue_directSum, NNReal.coe_add]

@[simp] theorem contractionClassValue_ofTensor (T : Tensor.{u,v,0} k (Option J)) :
    F.contractionClassValue (ofTensor T) = (F.contractionValue T : ℝ) := rfl

theorem contractionClassValue_monotone : Monotone F.contractionClassValue := by
  intro x y h
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact NNReal.coe_le_coe.mpr (F.contractionValue_mono ((ofTensor_le_iff T U).mp h))

@[simp] theorem contractionClassValue_one : F.contractionClassValue 1 = 1 := by
  change (F.contractionValue unit : ℝ) = 1
  rw [F.contractionValue_unit, NNReal.coe_one]

theorem contractionClassValue_nonneg (x : RestrictionClass k (Option J)) :
    0 ≤ F.contractionClassValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact NNReal.coe_nonneg _

theorem one_le_contractionClassValue {x : RestrictionClass k (Option J)} (hx : x ≠ 0) :
    1 ≤ F.contractionClassValue x := by
  rw [← F.contractionClassValue_one]
  exact F.contractionClassValue_monotone (orderBounds.one_le hx)

/-- A natural-number copy factor gives that many times the single value. -/
@[simp] theorem contractionClassValue_copies (n : ℕ) (x : RestrictionClass k (Option J)) :
    F.contractionClassValue ((n : RestrictionClass k (Option J)) * x) = n * F.contractionClassValue x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- Evaluating a class with an embedded old factor leaves only the
contraction value of the remaining extended-party class. -/
theorem contractionClassValue_old_product (x : RestrictionClass k J) (y : RestrictionClass k (Option J)) :
    F.contractionClassValue (embedOldClass x * y) = ofSpectralPoint F x * F.contractionClassValue y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  rw [embedOldClass_ofTensor, ← ofTensor_tensorProduct, contractionClassValue_ofTensor,
    F.contractionValue_old_product, NNReal.coe_mul, contractionClassValue_ofTensor, ofSpectralPoint_ofTensor]

/-- A center leg of dimension one preserves the old spectral point on classes. -/
@[simp] theorem contractionClassValue_embedOldClass (x : RestrictionClass k J) :
    F.contractionClassValue (embedOldClass x) = ofSpectralPoint F x := by
  simpa only [mul_one, F.contractionClassValue_one] using F.contractionClassValue_old_product x 1

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TensorExtensionMatching.lean
section

/-!
# Prescribing added tensor values while extending the entire old spectrum

For the two cases of Theorem 2.4, the finite set of required generators
consists of the added star or the two added wires. The generator family
also contains every nonzero old restriction class. Multiplication folds
the old factors into one class before the contraction estimates are used.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open Filter Topology
namespace WireTensor.SpectralPoint

open RestrictionClass
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]
variable (F : SpectralPoint k J)

/-- The contraction estimates for a finite family of added tensors imply
that one spectral point matches their prescribed values and extends the
original point on all old tensors. -/
theorem exists_extension_matching_of_rank {E : Type*} [Fintype E] [Nonempty E]
    (rank : RestrictionClass k (Option J) →+* ℕ) (hrank : Monotone rank)
    (extra : E → RestrictionClass k (Option J)) (cost : E → ℝ)
    (hExtra : ∀ i, extra i ≠ 0) (hcost : ∀ i, 0 < cost i)
    (upper : ∀ (x : RestrictionClass k J) (n : E → ℕ),
      F.contractionClassValue (embedOldClass x * ∏ i, extra i ^ n i) ≤
        ofSpectralPoint F x * ∏ i, cost i ^ n i)
    (balanced : ∀ (x : RestrictionClass k J) (e : ℕ), 0 < e →
      Tendsto (fun m : ℕ ↦ F.contractionClassValue ((embedOldClass x * ∏ i, extra i ^ e) ^ m)
        ^ (m : ℝ)⁻¹) atTop (𝓝 (ofSpectralPoint F x * ∏ i, cost i ^ e))) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      ∀ i, ofSpectralPoint H (extra i) = cost i := by
  classical
  let : CharZero (RestrictionClass k (Option J)) := rank.charZero
  let Old := {x : RestrictionClass k J // x ≠ 0}
  let old : Old → RestrictionClass k J := Subtype.val
  let emb := (embedOldClass (k := k) (J := J)).toMonoidHom
  let eval := (ofSpectralPoint F).toMonoidHom
  let G : Old ⊕ E → RestrictionClass k (Option J) := Sum.elim (emb ∘ old) extra
  let target : Old ⊕ E → ℝ := Sum.elim (eval ∘ old) cost
  let required : Finset (Old ⊕ E) := Finset.univ.image Sum.inr
  have hG : ∀ i, G i ≠ 0 := by
    rintro (i | i)
    · change embedOldClass i.val ≠ 0
      exact fun h ↦ i.property (embedOldClass_injective (h.trans (map_zero _).symm))
    · exact hExtra i
  have ht : ∀ i, 0 < target i := by
    rintro (i | i)
    · have h := ofSpectralPoint_monotone F (orderBounds.one_le i.property)
      rw [map_one] at h
      exact zero_lt_one.trans_le h
    · exact hcost i
  have hmonomial (d : (Old ⊕ E) →₀ ℕ) :
      F.contractionClassValue (d.prod fun i n ↦ G i ^ n) ≤ d.prod fun i n ↦ target i ^ n := by
    dsimp only [G, target]
    rw [Spectral.fold_generatorMonomial emb old extra, Spectral.fold_generatorMonomial eval old cost]
    exact upper (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) (fun i ↦ d (.inr i))
  have hbalanced (s : Finset (Old ⊕ E)) (hs : required ⊆ s) (e : ℕ) (he : 0 < e) :
      Tendsto (fun m : ℕ ↦ F.contractionClassValue ((∏ i : s, G i ^ e) ^ m) ^ (m : ℝ)⁻¹)
        atTop (𝓝 (∏ i : s, target i ^ e)) := by
    have hall (i : E) : Sum.inr i ∈ s := hs (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hGfold := (Finset.prod_coe_sort s (fun i ↦ G i ^ e)).trans
      (Spectral.fold_generatorBalanced emb old extra s e hall)
    have htargetfold := (Finset.prod_coe_sort s (fun i ↦ target i ^ e)).trans
      (Spectral.fold_generatorBalanced eval old cost s e hall)
    rw [hGfold, htargetfold]
    exact balanced _ e he
  obtain ⟨H, hH, hmatch⟩ := Spectral.exists_matching_spectral_point orderBounds rank hrank G hG
    target ht required (Finset.univ_nonempty.image _) F.contractionClassValue
    F.contractionClassValue_monotone F.contractionClassValue_nonneg (fun x y ↦ (map_add _ x y).le)
    F.contractionClassValue_copies hmonomial hbalanced
  refine ⟨toSpectralPoint H hH, ?_, fun i ↦ ?_⟩
  · intro T
    apply NNReal.coe_injective
    change H (embedOldClass (ofTensor T)) = ofSpectralPoint F (ofTensor T)
    by_cases hz : ofTensor T = 0
    · rw [hz, map_zero, map_zero, map_zero]
    · exact hmatch (.inl ⟨ofTensor T, hz⟩)
  · obtain ⟨T, hT⟩ := ofTensor_surjective (extra i)
    rw [← hT, ofSpectralPoint_ofTensor, coe_toSpectralPoint_value, hT]
    exact hmatch (.inr i)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TensorFlatteningPoint.lean
section

/-!
# Flattening rank as a tensor spectral point

For a party set with at least two elements, separating any one party
from the rest gives an additive, multiplicative, restriction-monotone rank.
Appendix A.1 uses this natural-valued homomorphism on restriction classes
to exclude the negative order unit from the comparison cone.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]

/-- The matrix rank across a single-party cut, on mutual restriction classes. -/
noncomputable def flatteningRankHom (a : J) : RestrictionClass k J →+* ℕ where
  toFun := Quotient.lift (fun T => (flattening a T).rank)
    (fun _ _ h => le_antisymm (flattening_rank_mono a h.2) (flattening_rank_mono a h.1))
  map_zero' := by
    change (flattening a (diagonal (k := k) (Fin 0))).rank = 0
    apply flattening_zero_rank
    funext x
    exact (x a).elim0
  map_one' := flattening_unit_rank a
  map_add' x y := by
    obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
    obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
    exact flattening_directSum_rank a T U
  map_mul' x y := by
    obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
    obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
    exact (flattening_product_rank a T U).trans (rank_kronecker _ _)

@[simp] theorem flatteningRankHom_ofTensor (a : J) (T : Tensor.{u,v,0} k J) :
    flatteningRankHom a (RestrictionClass.ofTensor T) = (flattening a T).rank := rfl

theorem flatteningRankHom_monotone (a : J) : Monotone (flatteningRankHom (k := k) a) := by
  intro x y h
  obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
  obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
  exact flattening_rank_mono a ((RestrictionClass.ofTensor_le_iff T U).1 h)

/-- The spectral point measuring the rank across the chosen cut. -/
noncomputable def flatteningPoint (a : J) : SpectralPoint k J :=
  RestrictionClass.toSpectralPoint ((Nat.castRingHom ℝ).comp (flatteningRankHom a))
    (fun _ _ h => Nat.cast_le.mpr (flatteningRankHom_monotone a h))

@[simp] theorem coe_flatteningPoint_value (a : J) (T : Tensor.{u,v,0} k J) :
    ((flatteningPoint a).value T : ℝ) = (flattening a T).rank := rfl

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SplitWireExtension.lean
section

/-!
# Prescribing both distances to a new party

For the two new generators of Theorem 2.4(1), the contraction supremum of
any monomial is at most its prescribed value. Equal exponents on the two
new generators give equality at every power.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.SpectralPoint

open RestrictionClass Filter
open scoped Topology

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]
variable (F : SpectralPoint k J)

private noncomputable def splitWireClass (a b : J) (i : Bool) : RestrictionClass k (Option J) :=
  ofTensor (wire none (some (if i then b else a)) (Fin 2))

private noncomputable def splitWireTarget (l₁ l₂ : ℝ) (i : Bool) : ℝ :=
  (2 : ℝ) ^ (if i then l₂ else l₁)

private theorem splitWireTarget_mul (l₁ l₂ : ℝ) (u v : ℕ) :
    splitWireTarget l₁ l₂ false ^ u * splitWireTarget l₁ l₂ true ^ v =
      (2 : ℝ) ^ ((u : ℝ) * l₁ + (v : ℝ) * l₂) := by
  simp only [splitWireTarget, Bool.false_eq_true, ↓reduceIte]
  rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  ring

private theorem splitClass_upper (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (u v : ℕ) :
    F.contractionClassValue (embedOldClass x * (splitWireClass a b false ^ u *
        splitWireClass a b true ^ v)) ≤
      ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ u * splitWireTarget l₁ l₂ true ^ v) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  simp only [splitWireClass, Bool.false_eq_true, ↓reduceIte, ← ofTensor_binarySplit,
    embedOldClass_ofTensor, ← ofTensor_tensorProduct, F.contractionClassValue_ofTensor,
    ofSpectralPoint_ofTensor, splitWireTarget_mul]
  exact F.contractionValue_binarySplit_monomial_le T a b u v h₁ h₂ hs

private theorem splitClass_balanced (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e : ℕ) :
    F.contractionClassValue (embedOldClass x * (splitWireClass a b false ^ e *
        splitWireClass a b true ^ e)) =
      ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ e * splitWireTarget l₁ l₂ true ^ e) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  simp only [splitWireClass, Bool.false_eq_true, ↓reduceIte, ← ofTensor_binarySplit,
    embedOldClass_ofTensor, ← ofTensor_tensorProduct, F.contractionClassValue_ofTensor,
    ofSpectralPoint_ofTensor, splitWireTarget_mul]
  exact F.contractionValue_binarySplit_monomial_eq T a b e h₁ h₂ hs

private theorem splitClass_power (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e m : ℕ) :
    F.contractionClassValue ((embedOldClass x * (splitWireClass a b false ^ e *
        splitWireClass a b true ^ e)) ^ m) =
      (ofSpectralPoint F x * (splitWireTarget l₁ l₂ false ^ e * splitWireTarget l₁ l₂ true ^ e)) ^ m := by
  simpa only [mul_pow, ← pow_mul, map_pow] using
    F.splitClass_balanced a b h₁ h₂ hs (x ^ m) (e * m)

private theorem splitWireClass_ne_zero (a b : J) (i : Bool) :
    splitWireClass (k := k) a b i ≠ 0 := by
  let W := wire (k := k) none (some (if i then b else a)) (Fin 2)
  change ofTensor W ≠ 0
  intro hz
  have he := congrFun ((ofTensor_eq_zero_iff _).mp hz) (fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0))
  have h : W.coeff (fun _ ↦ (fun _ ↦ 0, fun _ ↦ 0)) ≠ 0 := by simp [W, wire]
  exact h he

private theorem splitClass_upper_prod (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (n : Bool → ℕ) :
    F.contractionClassValue (embedOldClass x * ∏ i, splitWireClass a b i ^ n i) ≤
      ofSpectralPoint F x * ∏ i, splitWireTarget l₁ l₂ i ^ n i := by
  simp only [Fintype.prod_bool]
  rw [mul_comm (splitWireClass a b true ^ _), mul_comm (splitWireTarget l₁ l₂ true ^ _)]
  exact F.splitClass_upper a b h₁ h₂ hs x (n false) (n true)

private theorem splitClass_limit (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) (x : RestrictionClass k J) (e : ℕ) :
    Tendsto (fun m : ℕ ↦
      F.contractionClassValue ((embedOldClass x * ∏ i, splitWireClass a b i ^ e) ^ m) ^ (m : ℝ)⁻¹)
      atTop (𝓝 (ofSpectralPoint F x * ∏ i, splitWireTarget l₁ l₂ i ^ e)) := by
  simp only [Fintype.prod_bool]
  rw [mul_comm (splitWireClass a b true ^ _), mul_comm (splitWireTarget l₁ l₂ true ^ _)]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  rw [F.splitClass_power a b h₁ h₂ hs x e m]
  symm
  apply Real.pow_rpow_inv_natCast _ hm.ne'
  have hx : 0 ≤ ofSpectralPoint F x := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective x
    exact NNReal.coe_nonneg _
  exact mul_nonneg hx (mul_nonneg (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
    (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))

/-- A spectral value prescribed as a power of two fixes the corresponding wire distance. -/
private theorem wireDistance_eq_of_target {J' : Type*} [Fintype J'] (H : SpectralPoint k J')
    (i j : J') (l : ℝ) (h : (H.value (wire i j (Fin 2)) : ℝ) = (2 : ℝ) ^ l) :
    H.wireDistance i j = l := by
  change Real.log (H.value (wire i j (Fin 2))) / Real.log 2 = l
  rw [h, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

omit [Nonempty J] in
/-- Theorem 2.4(1). An added party can realize prescribed nonnegative portions of
the old wire distance while preserving the value of every old tensor. -/
theorem exists_split_extension (a b : J) {l₁ l₂ : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂)
    (hs : l₁ + l₂ = F.wireDistance a b) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      H.wireDistance (some a) none = l₁ ∧ H.wireDistance none (some b) = l₂ := by
  let : Nonempty J := ⟨a⟩
  obtain ⟨H, hold, hmatch⟩ := F.exists_extension_matching_of_rank
    (flatteningRankHom (k := k) (none : Option J)) (flatteningRankHom_monotone _)
    (splitWireClass a b) (splitWireTarget l₁ l₂) (splitWireClass_ne_zero a b)
    (fun _ ↦ Real.rpow_pos_of_pos (by norm_num) _) (F.splitClass_upper_prod a b h₁ h₂ hs)
    (fun x e _ ↦ F.splitClass_limit a b h₁ h₂ hs x e)
  refine ⟨H, hold, ?_, wireDistance_eq_of_target H _ _ _ (hmatch true)⟩
  rw [H.wireDistance_comm]
  exact wireDistance_eq_of_target H _ _ _ (hmatch false)

omit [Nonempty J] in
/-- The fractional-point form of exact extension, used when adjoining points
for the geodesic completion in Corollary 2.5. -/
theorem exists_fraction_extension (a b : J) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ H : SpectralPoint k (Option J), (∀ T, H.value (embedOld T) = F.value T) ∧
      @WireGeometry.AtFraction (Option J) H.wirePseudoMetric (some a) (some b) t none := by
  have hd := F.wireDistance_nonneg a b
  obtain ⟨H, hold, hleft, hright⟩ := F.exists_split_extension a b
    (mul_nonneg ht hd) (mul_nonneg (sub_nonneg.mpr ht') hd) (by ring)
  refine ⟨H, hold, ?_⟩
  change H.wireDistance (some a) none = t * H.wireDistance (some a) (some b) ∧
    H.wireDistance none (some b) = (1 - t) * H.wireDistance (some a) (some b)
  rw [F.wireDistance_extension H hold]
  exact ⟨hleft, hright⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralMidpointTower.lean
section

/-!
# The countable union of finite spectral midpoint extensions

For Corollary 2.5, retain the original parties and index the new parties by
their creation times. A pair is scheduled at arbitrarily late stages, so a
stage at which both parties already exist adds their midpoint. Old distances
are preserved at every subsequent stage. Every finite list therefore has
its full distance matrix in one finite spectrum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u

private def TowerStage (J : Type) : ℕ → Type
  | 0 => J
  | n + 1 => Option (TowerStage J n)

@[instance_reducible] private def stageFintype {J : Type} [Fintype J] : (n : ℕ) → Fintype (TowerStage J n)
  | 0 => inferInstanceAs (Fintype J)
  | n + 1 => @instFintypeOption _ (stageFintype n)

private theorem stageNontrivial {J : Type} [Nontrivial J] : (n : ℕ) → Nontrivial (TowerStage J n)
  | 0 => inferInstanceAs (Nontrivial J)
  | n + 1 => by
    let : Nontrivial (TowerStage J n) := stageNontrivial n
    exact inferInstanceAs (Nontrivial (Option (TowerStage J n)))

attribute [local instance] stageFintype stageNontrivial

variable {J : Type}

/-- A party named by its creation time first exists at the next stage. -/
private def birth : J ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr m => m + 1

open scoped Classical in
private noncomputable def representative [Inhabited J] : (n : ℕ) → J ⊕ ℕ → TowerStage J n
  | 0, x => x.elim (fun j : J ↦ j) (fun _ ↦ (default : J))
  | n + 1, x => if x = Sum.inr n then none else some (representative n x)

private theorem representative_old [Inhabited J] {x : J ⊕ ℕ} {n : ℕ} (hx : birth x ≤ n) :
    representative (n + 1) x = some (representative n x) := by
  have hne : x ≠ Sum.inr n := by rintro rfl; simp [birth] at hx
  simp [representative, hne]
  rfl

private theorem representative_new [Inhabited J] (n : ℕ) :
    representative (J := J) (n + 1) (.inr n) = none := by
  simp [representative]
  rfl

/-- The left unpairing coordinate encodes the pair and the right coordinate
can be chosen arbitrarily large. -/
private def scheduled [Encodable J] [Inhabited J] (n : ℕ) : (J ⊕ ℕ) × (J ⊕ ℕ) :=
  (Encodable.decode (α := (J ⊕ ℕ) × (J ⊕ ℕ)) n.unpair.1).getD (.inl default, .inl default)

private theorem scheduled_late [Encodable J] [Inhabited J] (x y : J ⊕ ℕ) :
    ∃ n, birth x ≤ n ∧ birth y ≤ n ∧ scheduled n = (x, y) := by
  let m := max (birth x) (birth y)
  let n := Nat.pair (Encodable.encode (x,y)) m
  exact ⟨n, (le_max_left _ _).trans (Nat.right_le_pair _ m),
    (le_max_right _ _).trans (Nat.right_le_pair _ m), by simp [scheduled, n]⟩

variable {k : Type u} [Field k] [Fintype J] [Inhabited J] [Encodable J]

private noncomputable def extendAt {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    SpectralPoint k (Option A) :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose

private theorem extendAt_spec {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    (∀ T, (extendAt G a b).value (embedOld T) = G.value T) ∧
    (extendAt G a b).wireDistance (some a) none = G.wireDistance a b / 2 ∧
    (extendAt G a b).wireDistance none (some b) = G.wireDistance a b / 2 :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose_spec

private noncomputable def stagePoint (F : SpectralPoint k J) :
    (n : ℕ) → SpectralPoint k (TowerStage J n)
  | 0 => F
  | n + 1 => extendAt (stagePoint F n) (representative n (scheduled n).1) (representative n (scheduled n).2)

private noncomputable def stageDist (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ) : ℝ :=
  (stagePoint F n).wireDistance (representative n x) (representative n y)

private theorem stageDist_stable (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ)
    (hx : birth x ≤ n) (hy : birth y ≤ n) : stageDist F (n+1) x y = stageDist F n x y := by
  simp only [stageDist, representative_old hx, representative_old hy]
  exact (stagePoint F n).wireDistance_extension _ (extendAt_spec _ _ _).1 _ _

private theorem stage_midpoint (F : SpectralPoint k J) (x y : J ⊕ ℕ) :
    ∃ n, birth x ≤ n ∧ birth y ≤ n ∧
      stageDist F (n+1) x (.inr n) = stageDist F n x y / 2 ∧
      stageDist F (n+1) (.inr n) y = stageDist F n x y / 2 := by
  obtain ⟨n, hx, hy, hpair⟩ := scheduled_late x y
  refine ⟨n, hx, hy, ?_⟩
  simp only [stageDist, representative_old hx, representative_old hy, representative_new, stagePoint, hpair]
  exact (extendAt_spec _ _ _).2

end WireTensor


namespace WireTensor.SpectralPoint

universe u

attribute [local instance] stageFintype stageNontrivial

open VPVNP.SpectralGeometry VPVNP.WireGeometry

variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nontrivial J]

/-- The finite spectral pseudometric extends to a countable pseudometric
space with a midpoint for each pair. Each finite configuration of the new
space occurs, with scale one, in a finite spectral point. -/
theorem exists_midpoint_tower (F : SpectralPoint k J) :
    ∃ M : PseudoMetricSpace (J ⊕ ℕ),
      (∀ a b : J, @dist (J ⊕ ℕ) M.toDist (.inl a) (.inl b) = F.wireDistance a b) ∧
      @RealizableConfigurations k _ _ M ∧ ∀ a b, ∃ z, @AtFraction _ M a b (1 / 2) z := by
  classical
  let : Encodable J := Fintype.toEncodable J
  let : Inhabited J := Classical.inhabited_of_nonempty inferInstance
  let M := unionPseudoMetric birth (stageDist F) (stageDist_stable F)
    (fun n _ ↦ (stagePoint F n).wireDistance_self _)
    (fun n _ _ ↦ (stagePoint F n).wireDistance_comm _ _)
    (fun n _ _ _ ↦ (stagePoint F n).wireDistance_triangle _ _ _)
  refine ⟨M, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro m f
    obtain ⟨n, _, hn⟩ := unionDist_finite_stage (stageDist_stable F) f
    exact ⟨{ Parties := TowerStage J n, spectrum := stagePoint F n, scale := 1,
             scale_pos := zero_lt_one, label := fun i ↦ representative n (f i),
             distances := fun i j ↦ (hn i j).trans (one_mul _).symm }⟩
  · intro x y
    obtain ⟨n, hx, hy, hl, hr⟩ := stage_midpoint F x y
    refine ⟨.inr n, ?_⟩
    have hn : birth (J := J) (.inr n) ≤ n + 1 := le_rfl
    change unionDist birth (stageDist F) x (.inr n) = (1 / 2) * unionDist birth (stageDist F) x y ∧
      unionDist birth (stageDist F) (.inr n) y = (1 - 1 / 2) * unionDist birth (stageDist F) x y
    rw [unionDist_eq_stage (stageDist_stable F) hx hy,
      unionDist_eq_stage (stageDist_stable F) (Nat.le_succ_of_le hx) hn,
      unionDist_eq_stage (stageDist_stable F) hn (Nat.le_succ_of_le hy), hl, hr]
    constructor <;> ring

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TensorSpectralComparison.lean
section

/-!
# Strict spectral comparison for tensor restrictions

Lemma 2.1 turns strict comparison at all spectral points into local linear
maps on every tensor power. The same number of copies of the supply tensor
works for every power. A flattening at a single party supplies the required
natural-valued rank on mutual-restriction classes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open RestrictionClass

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]

/-- One integer copy bound gives genuine local linear restrictions for all
powers, whenever all spectral points strictly prefer the supply tensor. -/
theorem tensor_strict_spectral_comparison
    {X Y : Tensor.{u,v,0} k J} (hY : Y.coeff ≠ 0)
    (h : ∀ F : SpectralPoint k J, F.value X < F.value Y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ,
      Restricts (tensorProduct (diagonal (Fin K)) (tensorPowerFin m Y)) (tensorPowerFin m X) := by
  let a := Classical.choice (inferInstance : Nonempty J)
  let rank := flatteningRankHom (k := k) a
  let : CharZero (RestrictionClass k J) := rank.charZero
  have h' (F : RestrictionClass k J →+* ℝ) (hF : Monotone F) : F (ofTensor X) < F (ofTensor Y) :=
    h (toSpectralPoint F hF)
  obtain ⟨K, hK, hpow⟩ := Spectral.strict_spectral_comparison orderBounds rank (flatteningRankHom_monotone a)
    (fun hy => hY ((ofTensor_eq_zero_iff Y).mp hy)) h'
  refine ⟨K, hK, fun m => (ofTensor_le_iff _ _).mp ?_⟩
  simpa only [ofTensor_tensorProduct, ofTensor_diagonal_fin, ofTensor_tensorPowerFin] using hpow m

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GeodesicExtension.lean
section

/-!
# The geodesic completion of a spectral wire pseudometric

Corollary 2.5 of *VP and VNP differ over every field* first forms the union
of successive midpoint extensions, then takes its metric completion.
The transport inequality guarantees that midpoints of Cauchy endpoint
sequences converge. Closure of finite configurations preserves spectral
realizability in the completion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

/-- Fractional points in a space with spectral transport form a unique
constant-speed geodesic between any two endpoints. -/
theorem existsUnique_segment {X : Type*} [MetricSpace X] (hf : HasFractions X)
    (ht : FractionTransport X) (a b : X) :
    ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  apply SpectralGeometry.existsUnique_constantSpeedSegment _ a b
  intro x y t
  obtain ⟨z, hz⟩ := hf x y t t.property.1 t.property.2
  exact ⟨z, hz, fun _ hw ↦ atFraction_unique ht t.property.1 t.property.2 hw hz⟩

/-- Any distance-preserving map of a pseudometric space into a metric space
induces an isometric embedding of the quotient identifying points at distance
zero. -/
theorem exists_separationQuotient_isometry {A X : Type*} [PseudoMetricSpace A] [MetricSpace X]
    (e : A → X) (he : ∀ a b, dist (e a) (e b) = dist a b) :
    ∃ f : SeparationQuotient A → X, Isometry f ∧ ∀ a, f (.mk a) = e a := by
  let f := SeparationQuotient.lift e (fun x y h ↦ dist_eq_zero.mp ((he x y).trans h.dist_eq_zero))
  refine ⟨f, Isometry.of_dist_eq ?_, fun _ ↦ rfl⟩
  intro x y
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk y
  exact he a b

/-- The completion step of Corollary 2.5, using six-point spectral transport
for Lemma 2.2. The isometric map sends exactly the pairs at wire distance
zero to the same point. -/
theorem exists_geodesic_completion_of_wire_transport {k : Type*} [Field k]
    {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J)
    (hwire : ∀ (K : Type) [Fintype K] [Nontrivial K] (G : SpectralPoint k K),
      @FractionTransport K G.wirePseudoMetric) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasFractions X ∧ FractionTransport X ∧
      ∀ a b : X, ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
        ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  obtain ⟨M, hJ, hR, hm⟩ := F.exists_midpoint_tower
  let : PseudoMetricSpace (J ⊕ ℕ) := M
  let X := UniformSpace.Completion (J ⊕ ℕ)
  have hX : RealizableConfigurations k X := fun n p ↦ RealizableUpToScale.completion (hR n) p
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hX
  have hmid := midpoints_of_dense_isometry ((↑) : J ⊕ ℕ → X)
    UniformSpace.Completion.coe_isometry UniformSpace.Completion.denseRange_coe hm
    (fractionTransport_of_realizable hwire hR)
  have hf : HasFractions X := by
    intro x y t ht ht'
    apply SpectralGeometry.exists_fractionalPoint_of_midpoints _ x y ht ht'
    intro a b
    obtain ⟨z, hl, hr⟩ := hmid a b
    exact ⟨z, by linarith only [hl], by linarith only [hr]⟩
  exact ⟨X, inferInstance, inferInstance, fun a ↦ ((Sum.inl a : J ⊕ ℕ) : X),
    fun a b ↦ (UniformSpace.Completion.dist_eq _ _).trans (hJ a b),
    hX, hf, hT, existsUnique_segment hf hT⟩

/-- Corollary 2.5. Every finite spectral wire pseudometric embeds, after
identifying zero distances, into a complete geodesic space whose finite
configurations are realizable up to scale. Equation (2.2) holds throughout
the extension and the geodesic between each pair is unique. -/
theorem exists_geodesic_completion {k : Type*} [Field k]
    {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasFractions X ∧ FractionTransport X ∧
      ∀ a b : X, ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
        ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b :=
  exists_geodesic_completion_of_wire_transport F (fun _ _ _ G ↦ G.fractionTransport)

end WireGeometry

end VPVNP
end Computability
end OAI

end
