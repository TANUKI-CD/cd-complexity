-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.FiniteIntervalExtension
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.StudentHeight
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
import OAI.LinearAlgebra.SpectralBooks.Selector
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Interval.Finset.Nat
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport
import Mathlib.Data.Fintype.EquivFin

-- OAI/LinearAlgebra/SpectralBooks/WireCutRank.lean
section

/-! # Matrix rank of a wire across a cut -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

namespace Crossing

variable {I K : Type*} [Fintype I] [Field K] (s : I → Prop) [DecidablePred s]

/-- The cut matrix of a sum of basis tensors factors through a matrix index for
the labels of the summands. -/
theorem cutMatrix_rank_basisTensor_le {A : I → Type*} [∀ i, Fintype (A i)]
    {L : Type*} [Fintype L] (term : L → ∀ i, A i) :
    (cutMatrix s (basisTensor (F := K) term)).rank ≤ Fintype.card L := by
  classical
  let P : Matrix (∀ i : {i // s i}, A i) L K := fun x a ↦
    if x = (cutEquiv s A (term a)).1 then 1 else 0
  let Q : Matrix L (∀ i : {i // ¬ s i}, A i) K := fun a y ↦
    if y = (cutEquiv s A (term a)).2 then 1 else 0
  have fac : cutMatrix s (basisTensor (F := K) term) = P * Q := by
    ext x y
    simp only [Matrix.mul_apply, cutMatrix, basisTensor]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hx : x = (cutEquiv s A (term a)).1 <;>
      simp only [Equiv.symm_apply_eq, Prod.ext_iff, P, Q, hx] <;> simp
  rw [fac]
  exact (Matrix.rank_mul_le_left _ _).trans P.rank_le_card_width

namespace Wire

variable (e : Wire I)

private def sideTerm (a : Fin e.width → Bool) (j : {i // s i}) : e.Leg j :=
  e.basisTerm a j

omit [Fintype I] [DecidablePred s] in
private theorem sideTerm_injective (h : s e.left ∨ s e.right) :
    Function.Injective (sideTerm s e) := by
  intro a b he
  funext t
  rcases h with hl | hr
  · exact congrFun (congrFun he ⟨e.left, hl⟩) ⟨t, Or.inl rfl⟩
  · exact congrFun (congrFun he ⟨e.right, hr⟩) ⟨t, Or.inr rfl⟩

private theorem side_card_le_one (hl : ¬ s e.left) (hr : ¬ s e.right) :
    Fintype.card (∀ i : {i // s i}, e.Leg i) ≤ 1 := by
  apply Fintype.card_le_one_iff.mpr
  intro a b
  funext j t
  rcases t.property with h | h
  · exact (hl (h ▸ j.property)).elim
  · exact (hr (h ▸ j.property)).elim

/-- A wire on the same side of a cut has flattening rank one. A cut separating
the endpoints has one independent row and column for every bit string. -/
theorem cutMatrix_rank_basisTensor :
    (cutMatrix s (basisTensor (F := K) e.basisTerm)).rank =
      if (s e.left ↔ s e.right) then 1 else 2 ^ e.width := by
  classical
  let M := cutMatrix s (basisTensor (F := K) e.basisTerm)
  let row := sideTerm s e
  let col := sideTerm (fun i ↦ ¬ s i) e
  have entry (a b : Fin e.width → Bool) :
      M (row a) (col b) = ∑ c, if row a = row c ∧ col b = col c then 1 else (0 : K) := by
    simp only [M, cutMatrix, basisTensor]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Equiv.symm_apply_eq, Prod.ext_iff]
    rfl
  have nz (a : Fin e.width → Bool) : M (row a) (col a) = 1 := by
    have inj (b : Fin e.width → Bool) : row a = row b ∧ col a = col b ↔ a = b := by
      constructor
      · rintro ⟨h, h'⟩
        by_cases hl : s e.left
        · exact sideTerm_injective s e (Or.inl hl) h
        · exact sideTerm_injective (fun i ↦ ¬s i) e (Or.inl hl) h'
      · rintro rfl
        exact ⟨rfl, rfl⟩
    simp [entry, inj]
  change M.rank = _
  split_ifs with same
  · apply le_antisymm
    · by_cases hl : s e.left
      · exact M.rank_le_card_width.trans (side_card_le_one (fun i ↦ ¬s i) e
          (not_not.mpr hl) (not_not.mpr (same.mp hl)))
      · exact M.rank_le_card_height.trans (side_card_le_one s e hl (hl ∘ same.mpr))
    · let a : Fin e.width → Bool := fun _ ↦ false
      have one : M.submatrix (fun _ : Unit ↦ row a) (fun _ : Unit ↦ col a) = 1 := by
        ext x y
        cases x
        cases y
        simpa [Matrix.one_apply, Matrix.submatrix] using nz a
      have h := M.rank_submatrix_le (fun _ : Unit ↦ row a) (fun _ : Unit ↦ col a)
      simpa [one] using h
  · have hr : Function.Injective row := sideTerm_injective s e (by tauto)
    have hc : Function.Injective col := sideTerm_injective (fun i ↦ ¬s i) e (by tauto)
    have diag : M.submatrix row col = 1 := by
      ext a b
      by_cases h : a = b
      · subst b
        simpa [Matrix.submatrix, Matrix.one_apply] using nz a
      · have off (c) : ¬(row a = row c ∧ col b = col c) :=
          fun hc' ↦ h ((hr hc'.1).trans (hc hc'.2).symm)
        simp [Matrix.submatrix, entry, off, h]
    apply le_antisymm
    · simpa using cutMatrix_rank_basisTensor_le (K := K) s e.basisTerm
    · simpa [diag] using M.rank_submatrix_le row col

open SiteTensor

/-- The width-bit equality tensor on the two endpoints, with scalar legs elsewhere. -/
def raw (K : Type*) [CommSemiring K] (e : Wire I) : Raw.{0} I K :=
  ⟨e.Leg, fun _ ↦ inferInstance, basisTensor e.basisTerm⟩

variable [Nonempty I] [Nonempty {i // s i}] [Nonempty {i // ¬s i}]

/-- A proper cut evaluates an internal wire to one and a crossing wire to its dimension. -/
theorem cutSpectrum_raw :
    (cutSpectrum s K).val (ofRaw (e.raw K)) =
      if (s e.left ↔ s e.right) then 1 else (2 : ℝ≥0) ^ e.width := by
  rw [cutSpectrum_ofRaw]
  change ((cutMatrix s (basisTensor (F := K) e.basisTerm)).rank : ℝ≥0) = _
  rw [cutMatrix_rank_basisTensor]
  split_ifs <;> simp

/-- The logarithmic cut price counts the number of bits crossing the cut at the given scale. -/
theorem rawLogPrice_cutSpectrum (c : ℝ) :
    rawLogPrice (cutSpectrum s K) c (e.raw K) =
      if (s e.left ↔ s e.right) then 0 else c * e.width := by
  rw [rawLogPrice, cutSpectrum_raw]
  split_ifs <;> simp [Real.logb_pow]

end Wire
end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WireWidthClass.lean
section

/-! # Factorization of a wire by its width

The coefficient is the indicator of equality of the two endpoint strings.
Separating the bits in every local coordinate realizes a width-`m` wire as
the `m`th tensor power of the one-bit wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical BigOperators
noncomputable section

namespace Crossing.Wire

open SiteTensor

variable {I : Type*}

/-- A wire enforces equality, bit for bit, at its two endpoints. -/
theorem raw_coeff [Fintype I] (K : Type*) [CommSemiring K] (e : Wire I) (x : ∀ i, e.Leg i) :
    (e.raw K).coeff x = if (fun t : Fin e.width => x e.left ⟨t, Or.inl rfl⟩) =
      (fun t : Fin e.width => x e.right ⟨t, Or.inr rfl⟩) then 1 else 0 := by
  let l := fun t : Fin e.width => x e.left ⟨t, Or.inl rfl⟩
  let r := fun t : Fin e.width => x e.right ⟨t, Or.inr rfl⟩
  have he (s : Fin e.width → Bool) : x = e.basisTerm s ↔ l = s ∧ r = s := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨hl, hr⟩
      funext i ⟨t, hi⟩
      rcases hi with rfl | rfl
      · exact congrFun hl t
      · exact congrFun hr t
  change (e.raw K).coeff x = if l = r then 1 else 0
  simp only [raw, basisTensor, he]
  by_cases h : l = r
  · simp [h]
  · have hn (s) : ¬(l = s ∧ r = s) := fun ⟨hl, hr⟩ => h (hl.trans hr.symm)
    simp [h, hn]

private def widthLegEquiv (e : Wire I) (m : ℕ) (i : I) :
    ({e with width := m} : Wire I).Leg i ≃ (Fin m → ({e with width := 1} : Wire I).Leg i) where
  toFun x j t := x ⟨j, t.2⟩
  invFun y t := y t.1 ⟨0, t.2⟩
  left_inv _ := rfl
  right_inv y := by
    funext j t
    exact congrArg (y j) (Subtype.ext (Subsingleton.elim _ _))

/-- Decomposing both endpoint strings into their individual bits identifies
the wire class with the corresponding semiring power, including width zero. -/
theorem ofRaw_setWidth_eq_pow [Fintype I] [Nonempty I] (F : Type*) [Field F] (e : Wire I)
    (m : ℕ) : ofRaw (({e with width := m} : Wire I).raw F) =
      ofRaw (({e with width := 1} : Wire I).raw F) ^ m := by
  let b : Wire I := {e with width := 1}
  let d : Wire I := {e with width := m}
  change ofRaw (d.raw F) = ofRaw (b.raw F) ^ m
  rw [← ofRaw_groupedPower m (b.raw F).coeff]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (widthLegEquiv e m)
  intro x
  change (d.raw F).coeff x = ∏ j : Fin m, (b.raw F).coeff (fun i => widthLegEquiv e m i (x i) j)
  rw [raw_coeff F d (fun i => x i)]
  simp_rw [raw_coeff]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro he j
    funext t
    exact congrFun he j
  · intro he
    funext j
    exact congrFun (he j) 0

private theorem binaryEnds_injective (e : Wire I) :
    Function.Injective (![e.left, e.right] : Fin 2 → I) := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [e.distinct, Ne.symm e.distinct]

/-- The binary diagonal before grouping the two labelled endpoints. -/
private theorem binary_diagonal_coeff (F : Type*) [Field F] (y : Fin 2 → Fin 2) :
    (Raw.diagonal (Fin 2) F (Fin 2)).coeff y = if y 0 = y 1 then 1 else 0 := by
  have he (t : Fin 2) : y = (fun _ => t) ↔ y 0 = t ∧ y 1 = t := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      funext j
      fin_cases j <;> assumption
  by_cases h : y 0 = y 1
  · simp [Raw.diagonal, he, h]
  · have hn (t) : ¬(y 0 = t ∧ y 1 = t) := fun ⟨h0, h1⟩ => h (h0.trans h1.symm)
    simp [Raw.diagonal, he, h, hn]

private def endpointFiberEquiv (e : Wire I) (i : I) :
    {j : Fin 2 // ![e.left, e.right] j = i} ≃ {_t : Fin 1 // i = e.left ∨ i = e.right} := by
  let f (j : {j : Fin 2 // ![e.left, e.right] j = i}) :
      {_t : Fin 1 // i = e.left ∨ i = e.right} := ⟨0, by
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b _
    exact Subtype.ext (binaryEnds_injective e (a.property.trans b.property.symm))
  · rintro ⟨t, ht⟩
    rcases ht with rfl | rfl
    · exact ⟨⟨0, rfl⟩, Subtype.ext (Subsingleton.elim _ _)⟩
    · exact ⟨⟨1, rfl⟩, Subtype.ext (Subsingleton.elim _ _)⟩

/-- Grouping the two labelled slots of the binary diagonal at their endpoints
produces the one-bit wire restriction class, with unit-dimensional slots away
from the endpoints. -/
theorem ofRaw_binary_eq_group_diagonal [Fintype I] (F : Type*) [Field F] (e : Wire I) :
    ofRaw (({e with width := 1} : Wire I).raw F) =
      ofRaw ((Raw.diagonal (Fin 2) F (Fin 2)).group ![e.left, e.right]) := by
  let b : Wire I := {e with width := 1}
  let E (i : I) := (endpointFiberEquiv e i).symm.arrowCongr finTwoEquiv.symm
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent E
  intro x
  let a := x e.left ⟨0, Or.inl rfl⟩
  let c := x e.right ⟨0, Or.inr rfl⟩
  let y (j : Fin 2) : Fin 2 := E (![e.left, e.right] j) (x _) ⟨j, rfl⟩
  change (b.raw F).coeff x = (Raw.diagonal (Fin 2) F (Fin 2)).coeff y
  rw [raw_coeff F b (fun i => x i), binary_diagonal_coeff]
  have h0 : y 0 = finTwoEquiv.symm a := by rfl
  have h1 : y 1 = finTwoEquiv.symm c := by rfl
  simp only [h0, h1, Equiv.apply_eq_iff_eq]
  congr 1
  apply propext
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext t
    simpa only [Subsingleton.elim t 0] using h

end Crossing.Wire

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WirePowerClass.lean
section

/-!
# Restriction classes of direct sums of wire powers

The source of the local linear maps in the crossing construction has one copy
tag at each site, one wire tag per factor, and one equality string for each
selected wire. These coefficient coordinates give the multiple of a semiring
power that occurs in strict spectral comparison.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

open SiteTensor

variable {I : Type*} [Fintype I] [Nonempty I] (F : Type*) [Field F]

/-- Tagging every local basis with a common copy index realizes an additive
multiple of the restriction class. -/
theorem ofRaw_copiesBasis {S : Type} [Fintype S] {A : I → Type} [∀ i, Fintype (A i)]
    (term : S → ∀ i, A i) (k : ℕ) :
    ofRaw (I := I) (K := F) ⟨fun i ↦ Fin k × A i, fun _ ↦ inferInstance,
      basisTensor (copiesBasis term k)⟩ =
      k • ofRaw (I := I) (K := F) ⟨A, inferInstance, basisTensor term⟩ := by
  have h := basisTensor_paired_eq_mul (K := F) (fun (r : Fin k) (_ : I) ↦ r) term
    (copiesBasis term k) (fun i ↦ Equiv.refl (Fin k × A i)) (fun _ _ _ ↦ rfl)
  rw [h, nsmul_eq_mul, ← ofRaw_diagonal_fin_eq_natCast I F k]
  congr 1
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun _ ↦ Equiv.refl (Fin k))
  intro x
  simp only [basisTensor, Raw.diagonal]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> first | rfl | contradiction

/-- Choosing a basis term independently in each of the copies realizes the
semiring tensor power. -/
theorem ofRaw_powerBasis {S : Type} [Fintype S] {A : I → Type} [∀ i, Fintype (A i)]
    (term : S → ∀ i, A i) (j : ℕ) :
    ofRaw (I := I) (K := F) ⟨fun i ↦ Fin j → A i, fun _ ↦ inferInstance,
      basisTensor (powerBasis term j)⟩ =
      ofRaw (I := I) (K := F) ⟨A, inferInstance, basisTensor term⟩ ^ j := by
  have he : basisTensor (F := F) (powerBasis term j) = groupedPower j (basisTensor term) :=
    funext (basisTensor_power term j)
  rw [he, ofRaw_groupedPower]

/-- The concrete local-coordinate source in strict spectral comparison is
the indicated additive multiple of the power of the sum of wire classes. -/
theorem ofRaw_copiesOfWirePower {E : Type} [Fintype E] (wires : E → Wire I) (k j : ℕ) :
    ofRaw (I := I) (K := F) ⟨fun i ↦ Fin k × (Fin j → Σ e, (wires e).Leg i),
      fun _ ↦ inferInstance, copiesOfWirePower (F := F) wires k j⟩ =
      k • (∑ e, ofRaw ((wires e).raw F)) ^ j := by
  rw [copiesOfWirePower, ofRaw_copiesBasis, ofRaw_powerBasis]
  exact congrArg (fun z : TensorClass.{0} I F ↦ k • z ^ j)
    (SiteTensor.ofRaw_sumBasis (I := I) (A := fun e ↦ (wires e).Leg) (K := F) (fun e ↦ (wires e).basisTerm))

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CrossingWireClass.lean
section

/-!
# The crossing as a product of ordinary wires

The coefficient tensor with equality constraints on the diameters is the
tensor product, in the semiring of marked-site tensors, of those diameter
wires. Thus every normalized spectral point evaluates it as their product.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Group local coordinates of finitely many, possibly different, factors. -/
def Raw.finProduct {n : ℕ} (T : Fin n → Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => ∀ j, (T j).Leg i, fun _ => inferInstance,
    fun x => ∏ j, (T j).coeff (fun i => x i j)⟩

/-- Grouping the factors represents their product in the restriction semiring. -/
theorem ofRaw_finProduct {n : ℕ} (T : Fin n → Raw.{v} I K) :
    ofRaw (Raw.finProduct T) = ∏ j, ofRaw (T j) := by
  classical
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i => Equiv.equivPUnit ((j : Fin 0) → (T j).Leg i))
    intro x
    change ∏ j : Fin 0, (T j).coeff (fun i => x i j) = 1
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih, ← ofRaw_mul]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i => (Fin.consEquiv (fun j => (T j).Leg i)).symm)
    intro x
    exact Fin.prod_univ_succ _

end SiteTensor

namespace Crossing

open SiteTensor

variable {D : ℕ}

/-- The marked diameter wire of width `m`. -/
def diameterWire (i : Fin D) (m : ℕ) : Wire (AxisSite D) :=
  ⟨some (i, false), some (i, true), by simp, m⟩

/-- The crossing tensor as a finite-site raw tensor. -/
def crossingRaw (F : Type*) [Field F] (D m : ℕ) : Raw.{0} (AxisSite D) F where
  Leg := AxisLeg m
  finiteLeg
    | none => inferInstanceAs (Fintype Unit)
    | some _ => inferInstanceAs (Fintype (BitString m))
  coeff := crossingTensor F D m

private def diameterLegEquiv (m : ℕ) (p : AxisSite D) :
    (∀ i : Fin D, (diameterWire i m).Leg p) ≃ AxisLeg m p :=
  match p with
  | none =>
    { toFun := fun _ => ()
      invFun := fun _ _ _ => false
      left_inv := fun _ => by funext i t; rcases t.2 with h | h <;> cases h
      right_inv := fun _ => rfl }
  | some (i, b) =>
    { toFun := fun x t => x i ⟨t, by cases b <;> simp [diameterWire]⟩
      invFun := fun u _ t => u t.1
      left_inv := fun x => by
        funext j t
        rcases t with ⟨v, ht⟩
        rcases ht with h | h <;> cases h <;> rfl
      right_inv := fun _ => rfl }

/-- The grouped product of diameter wires is precisely the crossing array. -/
theorem ofRaw_crossingRaw (F : Type*) [Field F] (D m : ℕ) :
    ofRaw (crossingRaw F D m) = ∏ i : Fin D, ofRaw ((diameterWire i m).raw F) := by
  rw [← ofRaw_finProduct]
  symm
  apply Quotient.sound
  apply Raw.reindex_equivalent (diameterLegEquiv m)
  intro x
  change ∀ p : AxisSite D, ∀ i : Fin D, (diameterWire i m).Leg p at x
  change (∏ i : Fin D, ((diameterWire i m).raw F).coeff (fun p => x p i)) = _
  change _ = ∏ i : Fin D, equalityEntry F
    (diameterLegEquiv m _ (x (some (i, false)))) (diameterLegEquiv m _ (x (some (i, true))))
  apply Finset.prod_congr rfl
  intro i _
  exact Wire.raw_coeff F (diameterWire i m) (fun p => x p i)

/-- Separate bits give independent copies of the unit-width crossing. -/
theorem ofRaw_crossingRaw_eq_pow (F : Type*) [Field F] (D m : ℕ) :
    ofRaw (crossingRaw F D m) = ofRaw (crossingRaw F D 1) ^ m := by
  rw [ofRaw_crossingRaw, ofRaw_crossingRaw, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Wire.ofRaw_setWidth_eq_pow F (diameterWire i 1) m

/-- Multiplying the bit width corresponds to a tensor power. -/
theorem ofRaw_crossingRaw_mul_width (F : Type*) [Field F] (D m j : ℕ) :
    ofRaw (crossingRaw F D (m * j)) = ofRaw (crossingRaw F D m) ^ j := by
  rw [ofRaw_crossingRaw_eq_pow F D (m * j), ofRaw_crossingRaw_eq_pow F D m, pow_mul]

/-- Assigning the zero string everywhere is a nonzero coefficient of a wire. -/
theorem Wire.raw_coeff_ne_zero {I : Type*} [Fintype I] (F : Type*) [Field F] (e : Wire I) :
    (e.raw F).coeff ≠ 0 := by
  intro h
  have hh := congrFun h (e.basisTerm (fun _ => false))
  change (e.raw F).coeff (e.basisTerm (fun _ => false)) = (0 : F) at hh
  rw [Wire.raw_coeff] at hh
  simp [Wire.basisTerm] at hh

/-- The crossing with equal zero strings on every diameter has coefficient one. -/
theorem crossingRaw_coeff_ne_zero (F : Type*) [Field F] (D m : ℕ) :
    (crossingRaw F D m).coeff ≠ 0 := by
  let x : ∀ p : AxisSite D, AxisLeg m p := fun p =>
    match p with
    | none => ()
    | some _ => fun _ => false
  intro h
  have hz := congrFun h x
  change (∏ i : Fin D, equalityEntry F (fun _ : Fin m => false) (fun _ => false)) = 0 at hz
  simp [equalityEntry] at hz

/-- The crossing price at unit width is the sum of all diameter wire prices. -/
theorem logb_crossingRaw_one_eq_sum (F : Type*) [Field F] {D : ℕ}
    (φ : normalizedSpectrum (fun a b : TensorClass.{0} (AxisSite D) F => a ≤ b)) :
    Real.logb 2 (φ.val (ofRaw (crossingRaw F D 1)) : ℝ) =
      ∑ i, Real.logb 2 (φ.val (ofRaw ((diameterWire i 1).raw F)) : ℝ) := by
  change Real.logb 2 ((normalizedSpectrum.toRingHom φ) (ofRaw (crossingRaw F D 1)) : ℝ) = _
  rw [ofRaw_crossingRaw, map_prod, NNReal.coe_prod]
  apply Real.logb_prod
  intro i _
  apply ne_of_gt
  change 0 < (φ.val (ofRaw ((diameterWire i 1).raw F)) : ℝ)
  apply NNReal.coe_pos.mpr
  apply spectral_value_pos φ
  exact fun h => (Wire.raw_coeff_ne_zero F _) ((ofRaw_eq_zero_iff _).mp h)

end Crossing
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PortWiringClass.lean
section

/-! # The tensor class of an arbitrary finite port wiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph

open SiteTensor
open scoped Classical BigOperators

variable {V E : Type} (G : PortGraph V E) (K : Type*) [Field K] [Fintype V] [Nonempty V]
    [Fintype E] (A : E → Type) [∀ e, Fintype (A e)]

/-- One leg per vertex records exactly the wire values at all of its ports. -/
def rawWiring : Raw.{0} V K where
  Leg := G.State A
  finiteLeg _ := inferInstance
  coeff := G.wiring A

/-- An individual wire is the common-label diagonal on its two endpoints. -/
def edgeRaw (e : E) : Raw.{0} V K :=
  (Raw.diagonal (Fin 2) K (A e)).group ![G.tail e, G.head e]

private def endBit (j : Fin 2) : Bool := j != 0

private def endIndex : Bool → Fin 2
  | false => 0
  | true => 1

private theorem bit_index (b : Bool) : endBit (endIndex b) = b := by cases b <;> rfl

private theorem index_bit (j : Fin 2) : endIndex (endBit j) = j := by fin_cases j <;> rfl

omit [Fintype V] [Nonempty V] [Fintype E] in
private theorem vertex_bit (e : E) (j : Fin 2) :
    G.vertex e (endBit j) = ![G.tail e, G.head e] j := by fin_cases j <;> rfl

private def splitPorts (v : V) : G.State A v ≃ ((e : E) → (G.edgeRaw K A e).Leg v) where
  toFun x e j := x ⟨(e,endBit j.val),(G.vertex_bit e j.val).trans j.property⟩
  invFun y p := y p.val.1 ⟨endIndex p.val.2, by
    rw [← G.vertex_bit, bit_index]; exact p.property⟩
  left_inv x := by
    funext ⟨⟨e,b⟩,h⟩
    cases b <;> rfl
  right_inv x := by
    funext e j
    dsimp
    exact congrArg (x e) (Subtype.ext (index_bit _))

omit [Fintype V] [Nonempty V] [Fintype E] in
private theorem edgeRaw_split_coeff (x : (i : V) → G.State A i) (e : E) :
    (G.edgeRaw K A e).coeff (fun i => G.splitPorts K A i (x i) e) =
      if x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then 1 else 0 := by
  let s : Fin 2 → A e := ![x (G.tail e) ⟨(e,false),rfl⟩, x (G.head e) ⟨(e,true),rfl⟩]
  have he : (G.edgeRaw K A e).coeff (fun i => G.splitPorts K A i (x i) e) =
      (Raw.diagonal (Fin 2) K (A e)).coeff s := by
    apply congrArg (Raw.diagonal (Fin 2) K (A e)).coeff
    funext i
    fin_cases i <;> rfl
  rw [he, Raw.diagonal_coeff_at (0 : Fin 2)]
  simp [s, Fin.forall_fin_two, eq_comm]

/-- The local port test tensor is exactly the tensor product of the independent
wires, including loops and parallel edges. -/
theorem ofRaw_rawWiring :
    ofRaw (G.rawWiring K A) = ∏ e, ofRaw (G.edgeRaw K A e) := by
  let j := (Fintype.equivFin E).symm
  rw [← Equiv.prod_comp j (fun e => ofRaw (G.edgeRaw K A e)), ← ofRaw_finProduct]
  apply ofRaw_eq_iff.mpr
  let eqv (v : V) := (G.splitPorts K A v).trans (Equiv.piCongrLeft' _ j.symm)
  apply Raw.reindex_equivalent (X := G.rawWiring K A)
    (Y := Raw.finProduct (fun i => G.edgeRaw K A (j i))) eqv
  intro (x : (i : V) → G.State A i)
  change G.wiring A x = ∏ i, (G.edgeRaw K A (j i)).coeff (fun v => G.splitPorts K A v (x v) (j i))
  simp_rw [edgeRaw_split_coeff]
  rw [Equiv.prod_comp j (fun e => if x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then (1:K) else 0)]
  simp only [wiring, Fintype.prod_boole]
  split_ifs <;> trivial

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralCrossingShortening.lean
section

/-! # Shortening the actual crossing from a spectral price gap -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal Classical
noncomputable section

namespace Crossing

open SiteTensor

variable {F : Type*} [Field F]

/-- A semiring inequality with a sum of wires on the right gives ordinary
matrix restriction in the coordinate format used by the network expansion. -/
theorem restrictsWirePower_of_le {I : Type*} [Fintype I] [Nonempty I] {E : Type} [Fintype E]
    (R : Raw.{0} I F) (wires : E → Wire I) (k j : ℕ)
    (h : ofRaw R ≤ k • (∑ e, ofRaw ((wires e).raw F)) ^ j) :
    RestrictsWirePower R.coeff wires k j := by
  rw [← ofRaw_copiesOfWirePower F wires k j] at h
  exact ofRaw_le_iff.mp h

/-- Normalized spectral evaluations on the concrete `2D+1`-site tensor semiring. -/
abbrev AxisSpectrum (F : Type*) [Field F] (D : ℕ) :=
  normalizedSpectrum (S := TensorClass.{0} (AxisSite D) F) (· ≤ ·)

/-- The log price of a binary identity wire at the indicated pair of sites. -/
def pairLogPrice {D : ℕ} (e : AxisPair D) (φ : AxisSpectrum F D) : ℝ :=
  Real.logb 2 (φ.val (ofRaw ((axisWire e 1).raw F)) : ℝ)

/-- The log price of the crossing with one bit on every diameter. -/
def crossingLogPrice {D : ℕ} (φ : AxisSpectrum F D) : ℝ :=
  Real.logb 2 (φ.val (ofRaw (crossingRaw F D 1)) : ℝ)

/-- Strict comparison on the normalized spectrum supplies the concrete copy/power
restriction once the integral widths give a price gap. -/
theorem wirePower_restriction_of_log_cover {D : ℕ} [Nonempty (AxisPair D)]
    (m : ℕ) (b : AxisPair D → ℕ)
    (hcover : ∀ φ : AxisSpectrum F D, ∃ e, (m : ℝ) * crossingLogPrice φ < b e * pairLogPrice e φ) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : ℕ, 0 < j →
      RestrictsWirePower (crossingTensor F D (m * j)) (fun e => axisWire e (b e)) k j := by
  have hn : ofRaw (crossingRaw F D 1) ≠ 0 :=
    fun h => crossingRaw_coeff_ne_zero F D 1 ((ofRaw_eq_zero_iff _).mp h)
  have hw (e : AxisPair D) : ofRaw ((axisWire e 1).raw F) ≠ 0 :=
    fun h => Wire.raw_coeff_ne_zero F _ ((ofRaw_eq_zero_iff _).mp h)
  obtain ⟨k, hk, h⟩ := strict_comparison_of_log_power_cover
    (strictSpectralComparison (AxisSite D) F) _ hn hw m b hcover
  refine ⟨k, hk, fun j hj => restrictsWirePower_of_le (crossingRaw F D (m * j)) _ k j ?_⟩
  have he (e : AxisPair D) : ofRaw ((axisWire e (b e)).raw F) =
      ofRaw ((axisWire e 1).raw F) ^ b e := Wire.ofRaw_setWidth_eq_pow F (axisWire e 1) _
  simpa only [ofRaw_crossingRaw_mul_width, ofRaw_crossingRaw_eq_pow F D m, he] using h j hj

/-- The shortening half of the missing-flat construction needs only strict
spectral comparison and the stated geometric gap at every normalized point. -/
theorem exists_shortenedCrossing_of_spectral_gap {D : ℕ} (hD : 2 ≤ D)
    (gap : ∀ φ : AxisSpectrum F D, ∃ e, crossingLogPrice φ < (2 * D / axisLength e) * pairLogPrice e φ) :
    ∃ n : ℕ, 0 < n ∧ ShortenedCrossing F D n := by
  let _ : CompactSpace (AxisSpectrum F D) := isCompact_iff_compactSpace.mp isCompact_spectrum
  let i : Fin D := ⟨0, by omega⟩
  have : Nonempty (AxisPair D) := ⟨⟨Sym2.mk none (some (i, true)), by simp⟩⟩
  apply exists_shortenedCrossing hD pairLogPrice crossingLogPrice _ _ _ gap
  · exact fun m _ b _ => wirePower_restriction_of_log_cover m b
  · exact fun e => continuous_log_price (ofRaw_one_le_of_nonzero _ (Wire.raw_coeff_ne_zero F _))
  · exact continuous_log_price (ofRaw_one_le_of_nonzero _ (crossingRaw_coeff_ne_zero F D 1))
  · intro e φ
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast one_le_raw_spectralValue φ _ (Wire.raw_coeff_ne_zero F _)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CrossingPacket.lean
section

/-!
# Straightening one packet of crossing wires

When every normalized point assigns the crossing a value at most the larger
of the two noncrossing pairings, a direct sum gives a strict comparison even
at points where the crossing saturates the four-point inequality. Expansion
of a power trades the crossing packet for two side pairings whose widths
add to the original packet width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The source classes `X,A,B` may be any three nonzero tensors. For the
four marked sites they are respectively the crossing and the two side
pairings, each initially of width one. -/
theorem exists_relative_packet (X A B : TensorClass.{v} I K) (hX : X ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (four : ∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop),
      f.val X ≤ max (f.val A) (f.val B)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ b : ℕ, 0 < b ∧ ∀ R : Raw.{v} I K, ofRaw R = X^b →
      ∃ L : ℕ, (L:ℝ) ≤ (2:ℝ)^(σ*b) ∧ ∃ z : Fin L → (∀ i, R.Leg i) → K,
        R.coeff = ∑ l, z l ∧ ∀ l, ∃ u v : ℕ, u + v = b ∧ ofRaw {R with coeff := z l} ≤ A^u * B^v := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / σ)
  have hk' : 2 < σ*k := by simpa [mul_comm] using (div_lt_iff₀ hσ).mp hk
  have hkpos : 0 < k := by
    exact_mod_cast (div_pos (by norm_num : (0:ℝ) < 2) hσ).trans hk
  have nz : A^k + B^k ≠ 0 := by
    intro h
    apply pow_ne_zero k hA
    apply le_antisymm _ (zero_le_tensor _)
    calc
      A^k ≤ A^k + B^k := by simpa using add_mono (le_refl (A^k)) (zero_le_tensor (B^k))
      _ = 0 := h
  have gap (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
      f.val (X ^ k) < f.val (A^k + B^k) := by
    let φ := normalizedSpectrum.toRingHom f
    change φ (X^k) < φ (A^k + B^k)
    rw [map_add, map_pow, map_pow, map_pow]
    have apos : 0 < φ A := spectral_value_pos f hA
    have bpos : 0 < φ B := spectral_value_pos f hB
    rcases le_max_iff.mp (four f) with h | h
    · exact (pow_le_pow_left' h k).trans_lt (lt_add_of_pos_right _ (pow_pos bpos k))
    · exact (pow_le_pow_left' h k).trans_lt (lt_add_of_pos_left _ (pow_pos apos k))
  obtain ⟨C, hC, hp⟩ := strictSpectralComparison I K (X^k) (A^k+B^k) (pow_ne_zero k hX) nz gap
  let P := Fin C × (Fin C → Bool)
  let e := Fintype.equivFin P
  let factors (w : Fin C → Bool) (t : Fin C) := if w t then A^k else B^k
  let S (p : P) := ∏ t, factors p.2 t
  have hs : C • ((A^k + B^k)^C) = ∑ p, S p := by
    change _ = ∑ p : Fin C × (Fin C → Bool), ∏ t, if p.2 t then A^k else B^k
    rw [Fintype.sum_prod_type]
    simp_rw [← Fintype.prod_sum (fun (_ : Fin C) (b : Bool) => if b then A^k else B^k)]
    simp
  refine ⟨k*C, Nat.mul_pos hkpos hC, fun R hR => ?_⟩
  obtain ⟨z, hz, hu⟩ := images_of_le_sum R S (by rw [hR, ← hs, pow_mul]; exact hp C hC)
  have hcost : (Fintype.card P:ℝ) ≤ (2:ℝ)^(σ*((k*C:ℕ):ℝ)) := by
    have hpow : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast (Nat.lt_two_pow_self (n:=C)).le
    calc
      _ = C * (2:ℝ)^C := by simp [P]
      _ ≤ (2:ℝ)^C * (2:ℝ)^C := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2:ℝ)^(2*(C:ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2), two_mul]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg _)
  refine ⟨Fintype.card P,hcost,z ∘ e.symm, hz.trans (Fintype.sum_equiv e _ _ fun p => by simp), ?_⟩
  intro l
  let w := (e.symm l).2
  let left := (Finset.univ : Finset (Fin C)).filter (fun i => w i = true)
  let right := (Finset.univ : Finset (Fin C)).filter (fun i => ¬w i = true)
  have hc : left.card + right.card = C := by
    simpa [left, right] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin C)))
      (fun i => w i = true)
  refine ⟨k * left.card, k * right.card, by rw [← Nat.mul_add, hc], (hu (e.symm l)).trans_eq ?_⟩
  change (∏ t, if w t then A^k else B^k) = _
  rw [Finset.prod_ite]
  simp [left, right, pow_mul]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/TreeWirePacket.lean
section

/-! # Tree straightening for a packet of two crossing wires

Each wire is the two-site equality tensor grouped at its actual endpoints.
At cyclically ordered terminals `a,b,c,d` the crossing pairs `a,c` and
`b,d`. The two side matchings pair `a,b` with `c,d` and `a,d` with `b,c`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] (K : Type*) [Field K]

/-- Two independent equality tensors of dimension `q`, on the pairs
`(i,j)` and `(k,l)` with the other tensor legs trivial. -/
def wireMatching (q : ℕ) (i j k l : I) : Raw.{0} I K :=
  ((Raw.diagonal (Fin 2) K (Fin q)).group ![i, j]).mul
    ((Raw.diagonal (Fin 2) K (Fin q)).group ![k, l])

/-- A width-`m` matching has the class of `m` independent binary matchings. -/
theorem ofRaw_wireMatching_pow (i j k l : I) (m : ℕ) :
    ofRaw (wireMatching K (2 ^ m) i j k l) = ofRaw (wireMatching K 2 i j k l) ^ m := by
  simp only [wireMatching, ofRaw_mul, ofRaw_group_diagonal_fin_pow, mul_pow]

omit [Fintype I] [Nonempty I] in
private theorem grouped_bitWire_ne_zero (i j : I) :
    ((Raw.diagonal (Fin 2) K (Fin 2)).group ![i, j]).coeff ≠ 0 := by
  apply ((Raw.diagonal (Fin 2) K (Fin 2)).group_ne_zero_iff _).mpr
  intro h
  have hh := congrFun h (fun _ => (0 : Fin 2))
  change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ => (0 : Fin 2)) = (0 : K) at hh
  simp [Raw.diagonal, funext_iff] at hh

private theorem ofRaw_wireMatching_ne_zero (i j k l : I) : ofRaw (wireMatching K 2 i j k l) ≠ 0 := by
  rw [wireMatching, ofRaw_mul]
  exact mul_ne_zero (fun h => grouped_bitWire_ne_zero K i j ((ofRaw_eq_zero_iff _).mp h))
    (fun h => grouped_bitWire_ne_zero K k l ((ofRaw_eq_zero_iff _).mp h))

private theorem log_wireMatching
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (i j k l : I) :
    Real.logb 2 (φ.val (ofRaw (wireMatching K 2 i j k l)) : ℝ) =
      rawWireDistance φ 1 i j + rawWireDistance φ 1 k l := by
  simpa only [wireMatching, rawWireDistance, rawLogPrice, one_mul] using
    rawLogPrice_mul φ 1 _ _ (grouped_bitWire_ne_zero K i j) (grouped_bitWire_ne_zero K k l)

/-- Tree's four-point inequality on binary wire prices bounds the spectral
value of the crossing by the larger value of the two adjacent matchings. -/
theorem wireMatching_le_max_of_fourPoint
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I)
    (four : rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c)) :
    φ.val (ofRaw (wireMatching K 2 a c b d)) ≤
      max (φ.val (ofRaw (wireMatching K 2 a b c d))) (φ.val (ofRaw (wireMatching K 2 a d b c))) := by
  simp only [← log_wireMatching] at four
  have pos (i j k l : I) : 0 < (φ.val (ofRaw (wireMatching K 2 i j k l)) : ℝ) := by
    exact_mod_cast spectral_value_pos φ (ofRaw_wireMatching_ne_zero K i j k l)
  rw [le_max_iff] at four ⊢
  rcases four with h | h
  · left
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (pos a c b d) (pos a b c d)).mp h
  · right
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (pos a c b d) (pos a d b c)).mp h

/-- A packet of parallel crossing wires decomposes with the prescribed
overhead into local linear images of the two adjacent matchings. -/
def HasWirePacket (a b c d : I) (σ : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    let R := wireMatching K (2 ^ m) a c b d
    ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧ ∃ z : Fin L → (∀ i, R.Leg i) → K,
      R.coeff = ∑ l, z l ∧ ∀ l, ∃ u v : ℕ, u + v = m ∧
        ({R with coeff := z l} : Raw I K).Restricts
          ((wireMatching K (2 ^ u) a b c d).mul (wireMatching K (2 ^ v) a d b c))

/-- At any tolerance `σ > 0` some packet of crossing bits is an ordinary
sum of at most `2^(σ*m)` local linear images of adjacent matchings. In each
summand the two side widths add to the original width `m`. -/
theorem exists_tree_wire_packet (a b c d : I)
    (tree : ∀ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
        max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
            (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c)) {σ : ℝ} (hσ : 0 < σ) :
    HasWirePacket K a b c d σ := by
  obtain ⟨m, hm, hp⟩ := exists_relative_packet _ _ _
    (ofRaw_wireMatching_ne_zero K a c b d) (ofRaw_wireMatching_ne_zero K a b c d)
    (ofRaw_wireMatching_ne_zero K a d b c) (fun φ => wireMatching_le_max_of_fourPoint K φ a b c d
      (tree φ)) hσ
  obtain ⟨L, hL, z, hz, hrestr⟩ := hp _ (ofRaw_wireMatching_pow K a c b d m)
  refine ⟨m, hm, L, hL, z, hz, fun l => ?_⟩
  obtain ⟨u, v, huv, hr⟩ := hrestr l
  refine ⟨u, v, huv, ofRaw_le_iff.mp ?_⟩
  simpa only [ofRaw_mul, ofRaw_wireMatching_pow] using hr

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StraighteningCount.lean
section

/-!
# Counting leaves in the straightening procedure

Replacing one packet of `m` bits branches at most `2^(σm)` times and lowers
the integral potential by at least `m` along every branch. The actual packet
width and the children can depend on the current graph. A terminal expansion
costs a fixed factor for the bounded-width wires that still cross.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- Iterate direct-sum comparisons, with bounds on the number of sources and
on each source's incident widths. `bounded y x` records the latter condition,
and `good` is the noncrossing predicate. -/
theorem straightening_count_of_steps {S R : Type*} [AddCommMonoid R] [Preorder R]
    [IsOrderedAddMonoid R] (tensor : S → R) (potential : S → ℕ)
    (good : S → Prop) (bounded : S → S → Prop)
    (trans : ∀ {u v w}, bounded u v → bounded v w → bounded u w) {σ D : ℝ} (hσ : 0 ≤ σ)
    (step : ∀ x : S,
      (∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^D ∧
        (∀ i, good (terms i) ∧ bounded (terms i) x) ∧ tensor x ≤ ∑ i, tensor (terms i)) ∨
      (∃ m : ℕ, 0 < m ∧ ∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^(σ*m) ∧
        (∀ i, potential (terms i) + m ≤ potential x ∧ bounded (terms i) x) ∧
        tensor x ≤ ∑ i, tensor (terms i))) (x : S) :
    ∃ (L : ℕ) (terms : Fin L → S), (L:ℝ) ≤ (2:ℝ)^(σ * potential x + D) ∧
      (∀ i, good (terms i) ∧ bounded (terms i) x) ∧ tensor x ≤ ∑ i, tensor (terms i) := by
  induction h : potential x using Nat.strong_induction_on generalizing x with
  | h d ih =>
    rcases step x with ⟨L,t,hL,ht,hs⟩ | ⟨m, hm, L, t, hL, ht, hs⟩
    · refine ⟨L, t, hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), ht, hs⟩
      linarith only [mul_nonneg hσ (Nat.cast_nonneg (α := ℝ) d)]
    · have smaller (i : Fin L) : potential (t i) < d := by
        have := (ht i).1
        omega
      choose size leaf hcount hleaf hcomp using fun i => ih _ (smaller i) _ rfl
      let P := (i : Fin L) × Fin (size i)
      let fam (p : P) := leaf p.1 p.2
      let e := Fintype.equivFin P
      let b := (2:ℝ)^(σ * ((d:ℝ)-m) + D)
      have hb (i : Fin L) : (size i : ℝ) ≤ b := by
        apply (hcount i).trans
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ hσ
        have hpm : potential (t i) + m ≤ d := (ht i).1.trans_eq h
        have hh : (potential (t i):ℝ) + m ≤ d := by exact_mod_cast hpm
        linarith
      refine ⟨Fintype.card P, fam ∘ e.symm, ?_, fun i => ⟨(hleaf _ _).1,
        trans (hleaf _ _).2 (ht _).2⟩, ?_⟩
      · calc
          (Fintype.card P:ℝ) = ∑ i, (size i : ℝ) := by simp [P]
          _ ≤ ∑ _i : Fin L, b := Finset.sum_le_sum fun i _ => hb i
          _ = L*b := by simp
          _ ≤ (2:ℝ)^(σ*m)*b := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by norm_num) _)
          _ = _ := by
            dsimp [b]
            rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
            congr 1
            ring
      · calc
          tensor x ≤ ∑ i, tensor (t i) := hs
          _ ≤ ∑ i, ∑ j, tensor (leaf i j) := Finset.sum_le_sum fun i _ => hcomp i
          _ = ∑ p : P, tensor (fam p) := (Fintype.sum_sigma (fun p : P => tensor (fam p))).symm
          _ = _ := Fintype.sum_equiv e _ _ fun p => by simp

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarTreeNames.lean
section

/-! # Canonical rooted tree certificates for planar port graphs

This is the distance-and-naming step of the proof of the map-labels lemma.
The distance tests force the graph distance. The least port leading closer
to the root determines one parent edge, even in the presence of parallel edges.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*}

/-- A zero test, a unit difference bound on edges, and descent at every nonroot. -/
structure DistanceChecks (G : SimpleGraph V) (r : V) (d : V → ℕ) : Prop where
  zero : ∀ v, d v = 0 ↔ v = r
  step : ∀ ⦃v w⦄, G.Adj v w → d v ≤ d w + 1
  descend : ∀ v, v ≠ r → ∃ w, G.Adj v w ∧ d w < d v

/-- True graph distances satisfy all three local tests on a connected graph. -/
theorem distanceChecks_dist {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    DistanceChecks G r (fun v => G.dist v r) := by
  refine ⟨fun v => hG.dist_eq_zero_iff, ?_, ?_⟩
  · intro v w hvw
    simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hvw, add_comm] using
      hG.dist_triangle (u := v) (v := w) (w := r)
  · intro v hne
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons e p =>
      exact ⟨_, e, (G.dist_le p).trans_lt (by simp [← hp])⟩

/-- Local descent provides a path to the root, and successive edge bounds
bound the recorded distance by the length of every such path. -/
theorem DistanceChecks.eq_dist {G : SimpleGraph V} {r : V} {d : V → ℕ} (h : DistanceChecks G r d) :
    d = fun v => G.dist v r := by
  have path_le {v w : V} (p : G.Walk v w) : d v ≤ p.length + d w := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have := h.step e
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have descend (v : V) : ∃ p : G.Walk v r, p.length ≤ d v := by
    induction v using (measure d).wf.induction with
    | h v ih =>
      by_cases he : v = r
      · subst v; exact ⟨.nil, Nat.zero_le _⟩
      obtain ⟨w, e, hw⟩ := h.descend v he
      obtain ⟨p, hp⟩ := ih _ hw
      exact ⟨p.cons e, by simpa only [SimpleGraph.Walk.length_cons] using (by omega : p.length + 1 ≤ d v)⟩
  funext v
  obtain ⟨p,hp⟩ := descend v
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm (by simpa [hq, (h.zero r).mpr rfl] using path_le q) ((G.dist_le p).trans hp)

/-- The far endpoint of a port's oriented wire. -/
def otherEnd (G : PortGraph V E) {v : V} (p : G.Port v) : V := G.vertex p.1.1 (!p.1.2)

private theorem exists_port_of_adj (G : PortGraph V E) {v w : V}
    (h : (underlying G.tail G.head).Adj v w) : ∃ p : G.Port v, otherEnd G p = w := by
  obtain ⟨_, e, ⟨ht, hh⟩ | ⟨hh, ht⟩⟩ := h
  · exact ⟨⟨(e, false), ht⟩, hh⟩
  · exact ⟨⟨(e, true), ht⟩, hh⟩

/-- The selected parent port leads closer and has the least local number among
all ports doing so. -/
def IsParentPort (G : PortGraph V E) (portNum : (v : V) → G.Port v → ℕ) (d : V → ℕ)
    (v : V) (p : G.Port v) : Prop :=
  d (otherEnd G p) < d v ∧ ∀ q : G.Port v, d (otherEnd G q) < d v → portNum v p ≤ portNum v q

theorem existsUnique_parentPort (G : PortGraph V E) (portNum : (v : V) → G.Port v → ℕ)
    (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
    (hd : DistanceChecks (underlying G.tail G.head) r d) (v : V) (hne : v ≠ r) :
    ∃! p, IsParentPort G portNum d v p := by
  classical
  obtain ⟨w, h, hw⟩ := hd.descend v hne
  obtain ⟨p, hp⟩ := exists_port_of_adj G h
  let desc := fun (n : ℕ) => ∃ q : G.Port v, portNum v q = n ∧ d (otherEnd G q) < d v
  have hex : ∃ n, desc n := ⟨_, p, rfl, hp ▸ hw⟩
  obtain ⟨q, hq, hlt⟩ := Nat.find_spec hex
  have hmin : IsParentPort G portNum d v q :=
    ⟨hlt, fun q' hq' => hq ▸ Nat.find_min' hex ⟨q', rfl, hq'⟩⟩
  exact ⟨q, hmin, fun q' hq' => hinj v (le_antisymm (hq'.2 q hlt) (hmin.2 q' hq'.1))⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPortParents.lean
section

/-! # Parent edges and child order from numbered ports

At each nonroot the least port leading closer to the root fixes the parent
edge. The port at its other end gives the child's place in the parent's
local order. Both ends retain their wire and orientation, including on
graphs with loops and parallel wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open scoped Classical

variable {V E : Type*} (G : PortGraph V E)

/-- The port of the same wire at its opposite end. -/
def reversePort {v : V} (p : G.Port v) : G.Port (otherEnd G p) :=
  ⟨(p.val.1, !p.val.2), rfl⟩

@[simp] theorem otherEnd_reversePort {v : V} (p : G.Port v) :
    otherEnd G (reversePort G p) = v := by
  simpa [otherEnd, reversePort] using p.property

variable (portNum : (v : V) → G.Port v → ℕ)
  (hinj : ∀ v, Function.Injective (portNum v)) {r : V} {d : V → ℕ}
  (hd : DistanceChecks (underlying G.tail G.head) r d)

/-- The port with the least number among those leading toward the root. -/
noncomputable def canonicalParentPort (v : V) (hv : v ≠ r) : G.Port v :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose

theorem canonicalParentPort_spec (v : V) (hv : v ≠ r) :
    IsParentPort G portNum d v (canonicalParentPort G portNum hinj hd v hv) :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose_spec.1

theorem eq_canonicalParentPort (v : V) (hv : v ≠ r) (p : G.Port v)
    (hp : IsParentPort G portNum d v p) : p = canonicalParentPort G portNum hinj hd v hv :=
  (existsUnique_parentPort G portNum hinj hd v hv).choose_spec.2 p hp

/-- Follow the canonical port toward the root; the root is its own parent. -/
noncomputable def canonicalParent (v : V) : V :=
  if hv : v ≠ r then otherEnd G (canonicalParentPort G portNum hinj hd v hv) else r

@[simp] theorem canonicalParent_root : canonicalParent G portNum hinj hd r = r := by
  simp [canonicalParent]

theorem canonicalParent_eq_otherEnd (v : V) (hv : v ≠ r) :
    canonicalParent G portNum hinj hd v =
      otherEnd G (canonicalParentPort G portNum hinj hd v hv) := by
  simp [canonicalParent, hv]

theorem canonicalParent_depth_lt (v : V) (hv : v ≠ r) :
    d (canonicalParent G portNum hinj hd v) < d v := by
  rw [canonicalParent_eq_otherEnd G portNum hinj hd v hv]
  exact (canonicalParentPort_spec G portNum hinj hd v hv).1

/-- A child's slot is numbered at its parent. The root has no sibling order
to participate in and is assigned zero. -/
noncomputable def canonicalSiblingSlot (v : V) : ℕ :=
  if hv : v ≠ r then
    portNum _ (reversePort G (canonicalParentPort G portNum hinj hd v hv))
  else 0

theorem canonicalSiblingSlot_eq (v : V) (hv : v ≠ r) :
    canonicalSiblingSlot G portNum hinj hd v =
      portNum _ (reversePort G (canonicalParentPort G portNum hinj hd v hv)) := by
  simp [canonicalSiblingSlot, hv]

include hinj in
private theorem otherEnd_eq_of_number_eq {s t : V} (p : G.Port s) (q : G.Port t)
    (hst : s = t) (hn : portNum s p = portNum t q) : otherEnd G p = otherEnd G q := by
  subst t
  exact congrArg (otherEnd G) (hinj s hn)

/-- Distinct children of one parent occupy distinct positions in its port order. -/
theorem canonicalSiblingSlot_injective {v w : V} (hv : v ≠ r) (hw : w ≠ r)
    (hp : canonicalParent G portNum hinj hd v = canonicalParent G portNum hinj hd w)
    (hs : canonicalSiblingSlot G portNum hinj hd v = canonicalSiblingSlot G portNum hinj hd w) :
    v = w := by
  rw [canonicalParent_eq_otherEnd G portNum hinj hd v hv,
    canonicalParent_eq_otherEnd G portNum hinj hd w hw] at hp
  rw [canonicalSiblingSlot_eq G portNum hinj hd v hv,
    canonicalSiblingSlot_eq G portNum hinj hd w hw] at hs
  simpa only [otherEnd_reversePort] using
    otherEnd_eq_of_number_eq G portNum hinj
      (reversePort G (canonicalParentPort G portNum hinj hd v hv))
      (reversePort G (canonicalParentPort G portNum hinj hd w hw)) hp hs

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarTreeTotals.lean
section

/-! # Certifying totals and preorder labels by parent and child equations

A parent map with strictly decreasing depth at every nonroot gives two
well-founded recursions. Totals are computed from the leaves upward and
preorder labels from the root downward. The root's total counts the
contribution of each vertex exactly once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Children of a vertex exclude the root regardless of its stored parent. -/
def treeChildren (r : V) (parent : V → V) (v : V) : Finset V :=
  univ.filter fun w => w ≠ r ∧ parent w = v

/-- Each reported subtree total is the local contribution plus the child totals. -/
def SubtreeTotals (r : V) (parent : V → V) (weight total : V → ℕ) : Prop :=
  ∀ v, total v = weight v + ∑ w ∈ treeChildren r parent v, total w

/-- All subtree equations have a unique simultaneous solution. Strict descent
toward the root is enough; the stored parent of the root is never consulted. -/
theorem existsUnique_subtreeTotals (r : V) (parent : V → V) (depth weight : V → ℕ)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) :
    ∃! total, SubtreeTotals r parent weight total := by
  let rank (v : V) := (∑ w, depth w) - depth v
  have less {v w : V} (hw : w ∈ treeChildren r parent v) : rank w < rank v := by
    obtain ⟨hne, he⟩ := (mem_filter.mp hw).2
    have hlt := hdepth w hne
    rw [he] at hlt
    have hle : depth w ≤ ∑ x, depth x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w)
    dsimp [rank]
    omega
  let wf := (measure rank).wf
  let total : V → ℕ := wf.fix fun v ih =>
    weight v + ∑ w : treeChildren r parent v, ih w.val (less w.property)
  have ht : SubtreeTotals r parent weight total := by
    intro v
    dsimp only [total]
    rw [WellFounded.fix_eq]
    exact congrArg (weight v + ·) (sum_coe_sort _ _)
  refine ⟨total, ht, fun t ht' => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    rw [ht' v, ht v]
    exact congrArg (weight v + ·) (sum_congr rfl (fun _ h => ih _ (less h)))

/-- Summing the equations charges every nonroot total once at its parent.
Cancellation leaves exactly the root total. -/
theorem root_total_eq_sum {r : V} {parent : V → V} {weight total : V → ℕ}
    (ht : SubtreeTotals r parent weight total) : total r = ∑ v, weight v := by
  have hchildren (v : V) : treeChildren r parent v = (univ.erase r).filter (parent · = v) := by
    ext w
    simp [treeChildren]
  have h := congrArg (fun t : V → ℕ => ∑ v, t v) (funext ht)
  change ∑ v, total v = ∑ v, (weight v + ∑ w ∈ treeChildren r parent v, total w) at h
  simp only [sum_add_distrib, hchildren, sum_fiberwise] at h
  have := sum_erase_add univ total (mem_univ r)
  omega

/-- Unit local contributions count the vertices at the root. -/
theorem root_subtreeSize_eq_card {r : V} {parent : V → V} {size : V → ℕ}
    (hs : SubtreeTotals r parent (fun _ => 1) size) : size r = Fintype.card V := by
  simpa using root_total_eq_sum hs

/-- The root is numbered one. Each child's name skips the parent and all
subtrees at earlier parent-side slots. -/
def PreorderNames (r : V) (parent : V → V) (slot size name : V → ℕ) : Prop :=
  name r = 1 ∧ ∀ w, w ≠ r → name w = name (parent w) + 1 +
    ∑ u ∈ (treeChildren r parent (parent w)).filter (fun u => slot u < slot w), size u

/-- The downward preorder equations have a unique solution for fixed sizes
and parent-side port order. -/
theorem existsUnique_preorderNames (r : V) (parent : V → V) (depth slot size : V → ℕ)
    (hdepth : ∀ v, v ≠ r → depth (parent v) < depth v) :
    ∃! name, PreorderNames r parent slot size name := by
  let offset (w : V) := ∑ u ∈ (treeChildren r parent (parent w)).filter (fun u => slot u < slot w), size u
  let wf := (measure depth).wf
  let name : V → ℕ := wf.fix fun v ih =>
    if h : v = r then 1 else ih (parent v) (hdepth v h) + 1 + offset v
  have eqn (v : V) : name v = if v = r then 1 else name (parent v) + 1 + offset v := by
    dsimp only [name]
    rw [WellFounded.fix_eq]
    split <;> simp_all
  have hn : PreorderNames r parent slot size name :=
    ⟨by simpa using eqn r, fun w hw => by simpa [hw, offset] using eqn w⟩
  refine ⟨name, hn, fun f hf => funext fun v => ?_⟩
  induction v using wf.induction with
  | h v ih =>
    by_cases hv : v = r
    · subst v; exact hf.1.trans hn.1.symm
    rw [hf.2 v hv, hn.2 v hv, ih (parent v) (hdepth v hv)]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPreorderIntervals.lean
section

/-! # Preorder names from the local tree equations

Starting at a vertex's preorder name, the next positions run through the
consecutive intervals belonging to its children, in increasing port order.
At the root these intervals together with the root position fill the entire
range of vertex names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (root : V) (parent : V → V) (slot size name : V → ℕ)
    (hslot : ∀ v, Set.InjOn slot ↑(treeChildren root parent v))
    (hsize : ∀ v, size v = 1 + ∑ w ∈ treeChildren root parent v, size w)
    (hrootSize : size root = Fintype.card V) (hrootName : name root = 1)
    (hname : ∀ w, w ≠ root → name w = name (parent w) + 1 +
      ∑ u ∈ (treeChildren root parent (parent w)).filter (fun u => slot u < slot w), size u)

include hslot hsize hrootSize hrootName hname

/-- The names form the entire interval from one to the number of vertices. -/
theorem preorderName_image_eq :
    Finset.univ.image name = Finset.Ico 1 (1 + Fintype.card V) := by
  classical
  have cover (v : V) : ∀ k < size v, ∃ x, name x = name v + k := by
    induction v using (measure size).wf.induction with
    | h v ih =>
      intro k hk
      cases k with
      | zero => exact ⟨v, by simp⟩
      | succ k =>
        have hs := hsize v
        have hk' : k < ∑ w ∈ treeChildren root parent v, size w := by omega
        obtain ⟨w, hw, hleft, hright⟩ :=
          exists_slot_interval _ slot size (hslot v) hk'
        have hw' : w ≠ root ∧ parent w = v := (Finset.mem_filter.mp hw).2
        have hle := Finset.single_le_sum (f := size) (fun _ _ => Nat.zero_le _) hw
        have hlt : size w < size v := by omega
        let offset := ∑ u ∈ (treeChildren root parent v).filter (fun u => slot u < slot w), size u
        change offset ≤ k at hleft
        change k < offset + size w at hright
        have hn : name w = name v + 1 + offset := by simpa only [hw'.2] using hname w hw'.1
        obtain ⟨x, hx⟩ := ih w hlt (k - offset) (by omega)
        exact ⟨x, by omega⟩
  have sub : Finset.Ico 1 (1 + Fintype.card V) ⊆ Finset.univ.image name := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    obtain ⟨x, hx⟩ := cover root (j - 1) (by omega)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by omega⟩
  apply (Finset.eq_of_subset_of_card_le sub ?_).symm
  simpa using (Finset.card_image_le (s := Finset.univ) (f := name))

/-- The local preorder numbering equations give an injective vertex name. -/
theorem preorderName_injective : Function.Injective name := by
  have himg := preorderName_image_eq root parent slot size name hslot hsize hrootSize hrootName hname
  have injOn := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := name)
    (by rw [himg]; simp)
  exact fun _ _ h => injOn (Finset.mem_univ _) (Finset.mem_univ _) h

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchTreeTables.lean
section

/-! # Pairing the state channels of a triangulated patch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

open scoped BigOperators

/-- A channel index records the two endpoint states of an edge. -/
def statePair (A B : Type*) [Fintype A] [Fintype B] :
    Fin (Fintype.card (A × B)) ≃ A × B := (Fintype.equivFin (A × B)).symm

variable {K : Type*} [CommSemiring K]

/-- The triangle contraction table on the numbered channels of the three edges. -/
def pairingTable {A : Type*} (B : Type*) {C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (E : A → C → K) : TriTable K (Fintype.card (A × C))
      (Fintype.card (A × B)) (Fintype.card (B × C)) :=
  fun u v w ↦ triangleTable E (statePair A C u) (statePair A B v) (statePair B C w)

/-- Contracting the two child channels sums exactly once over the middle state. -/
theorem triEval_pairingTable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (E : A → C → K) (V : A → B → K) (W : B → C → K) (u : Fin (Fintype.card (A × C))) :
    triEval (pairingTable B E) (fun v ↦ V (statePair A B v).1 (statePair A B v).2)
      (fun w ↦ W (statePair B C w).1 (statePair B C w).2) u =
      E (statePair A C u).1 (statePair A C u).2 *
        ∑ z : B, V (statePair A C u).1 z * W z (statePair A C u).2 := by
  rw [← contract_triangleTable E V W]
  unfold triEval pairingTable
  apply Fintype.sum_equiv (statePair A B)
  intro v
  apply Fintype.sum_equiv (statePair B C)
  intro w
  rfl

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI

end
