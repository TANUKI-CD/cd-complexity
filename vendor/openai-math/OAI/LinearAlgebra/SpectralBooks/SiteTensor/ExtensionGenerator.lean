-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal

-- OAI/LinearAlgebra/SpectralBooks/GroupedPower.lean
section

/-! # Tensor powers in a fixed coordinate representation

Grouping the `n` copies of each local leg identifies a coordinate tensor
power with the `n`th power in the tensor semiring of finite-site tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]

/-- Group the `n` coordinates of each site into one local leg. -/
def groupedPower (n : ℕ) (T : (∀ i, A i) → K) (x : ∀ i, Fin n → A i) : K :=
  coordinatePower n T (fun j i ↦ x i j)

/-- The value of the grouped tensor power in the tensor semiring. -/
theorem ofRaw_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    ofRaw (I := I) (K := K) ⟨fun i ↦ Fin n → A i, fun _ ↦ inferInstance, groupedPower n T⟩ =
      ofRaw (⟨A, inferInstance, T⟩ : Raw I K) ^ n := by
  classical
  induction n with
  | zero =>
    rw [pow_zero]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ Equiv.equivPUnit (Fin 0 → A i))
    intro x
    change ∏ j : Fin 0, T (fun i ↦ x i j) = 1
    simp
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofRaw_mul]
    apply Quotient.sound
    apply Raw.reindex_equivalent (fun i ↦ (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A i)).symm)
    intro x
    exact Fin.prod_univ_succ (fun j ↦ T (fun i ↦ x i j))

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpanValue.lean
section

/-! # Spectral evaluation on finite linear spans and tensor powers

A scalar coefficient can be absorbed at one site. Thus a linear combination
has spectral value at most the sum of the spectral values of its generators,
independently of the field coefficients. Powers evaluate multiplicatively.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

open scoped NNReal

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

theorem coeffValue_smul_le (c : K) (T : (∀ i, A i) → K) :
    coeffValue φ (c • T) ≤ coeffValue φ T :=
  φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (scalar_mul_restricts c T))

/-- The number of generators controls the spectral cost of any point in their span. -/
theorem coeffValue_span_le {J : Type*} [Fintype J] (U : J → (∀ i, A i) → K)
    {T : (∀ i, A i) → K} (hT : T ∈ Submodule.span K (Set.range U))
    {B : ℝ≥0} (hB : ∀ j, coeffValue φ (U j) ≤ B) :
    coeffValue φ T ≤ Fintype.card J * B := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hT
  calc
    _ ≤ ∑ j, coeffValue φ (c j • U j) := ordinary_sum_value_le φ _
    _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ ↦ (coeffValue_smul_le φ _ _).trans (hB j)
    _ = _ := by simp

/-- Grouped powers evaluate as powers at every point of the tensor spectrum. -/
theorem coeffValue_groupedPower (n : ℕ) (T : (∀ i, A i) → K) :
    coeffValue φ (groupedPower n T) = coeffValue φ T ^ n := by
  change normalizedSpectrum.toRingHom φ (ofRaw _) = normalizedSpectrum.toRingHom φ (ofRaw _) ^ n
  rw [ofRaw_groupedPower, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectralSublevels.lean
section

/-! # Zariski closed sublevels of finite-site spectral values

For finitely many sites in a fixed format, the degree-`n` powers of points
of a set lie in the span of a polynomial number of powers of its members.
The span includes the powers of all points in its Zariski closure. Taking
`n`th roots eliminates the polynomial factor in the spectral evaluation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
  {A : I → Type v} [∀ i, Fintype (A i)]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- A fixed-format spectral value bound on a set persists on its Zariski
closure. This holds for the points of the actual restriction-class semiring. -/
theorem coeffValue_le_of_mem_closure {S : Set ((∀ i, A i) → K)} {T : (∀ i, A i) → K}
    (hT : T ∈ affineZariskiClosure S) {b : ℝ≥0} (hb : ∀ Y ∈ S, coeffValue φ Y ≤ b) :
    coeffValue φ T ≤ b := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (∀ i, A i))
  intro n _
  obtain ⟨s, hs, hcard, hspan⟩ := exists_finset_coordinatePower_span n S
  have hmem := coordinatePower_mem_span_of_closure hT n
  rw [← hspan] at hmem
  let U (y : s) := groupedPower n y.val
  let regroup : ((Fin n → ∀ i, A i) → K) →ₗ[K] ((∀ i, Fin n → A i) → K) :=
    { toFun := fun f x ↦ f (fun j i ↦ x i j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span K (coordinatePower n '' (s : Set _)) ≤
      (Submodule.span K (Set.range U)).comap regroup := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  have hgroup : groupedPower n T ∈ Submodule.span K (Set.range U) := hle hmem
  calc
    _ = coeffValue φ (groupedPower n T) := (coeffValue_groupedPower φ n T).symm
    _ ≤ (s.card : ℝ≥0) * b ^ n := by
      have hv (y : s) : coeffValue φ (U y) ≤ b ^ n := by
        rw [show U y = groupedPower n y.val from rfl, coeffValue_groupedPower]
        exact pow_le_pow_left' (hb y (hs y.property)) _
      simpa only [Fintype.card_coe] using coeffValue_span_le φ U hgroup hv
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Closedness of the value sublevel itself. -/
theorem affineZariskiClosure_coeffValue_sublevel (b : ℝ≥0) :
    affineZariskiClosure {T : (∀ i, A i) → K | coeffValue φ T ≤ b} =
      {T | coeffValue φ T ≤ b} :=
  Set.Subset.antisymm (fun _ hT ↦ coeffValue_le_of_mem_closure φ hT (fun _ h ↦ h))
    (subset_affineZariskiClosure _)

/-- Closure of scaled base-two log-price sublevels at nonzero tensors,
including the collapsed price of scale zero. -/
theorem logPrice_le_of_mem_closure {S : Set ((∀ i, A i) → K)} {T : (∀ i, A i) → K}
    (hT : T ∈ affineZariskiClosure S) (hne : T ≠ 0) {c b : ℝ} (hc : 0 ≤ c)
    (hb : ∀ Y ∈ S, Y ≠ 0 → c * Real.logb 2 (coeffValue φ Y : ℝ) ≤ b) :
    c * Real.logb 2 (coeffValue φ T : ℝ) ≤ b := by
  have hpos {Y : (∀ i, A i) → K} (hY : Y ≠ 0) : 0 < (coeffValue φ Y : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le (coeffValue_one_le φ hY)
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul] at hb ⊢
    by_contra! h
    have hz : coeffValue φ T ≤ 0 := coeffValue_le_of_mem_closure φ hT (by
      intro Y hY
      by_cases h0 : Y = 0
      · simp [h0]
      · exact False.elim (h.not_ge (hb Y hY h0)))
    exact (not_lt_of_ge hz) (zero_lt_one.trans_le (coeffValue_one_le φ hne))
  · let B : ℝ≥0 := ⟨(2 : ℝ) ^ (b / c), Real.rpow_nonneg (by norm_num) _⟩
    have bound (Y : (∀ i, A i) → K) (hY : Y ≠ 0) :
        c * Real.logb 2 (coeffValue φ Y : ℝ) ≤ b ↔ coeffValue φ Y ≤ B := by
      rw [mul_comm, ← le_div_iff₀ hc, Real.logb_le_iff_le_rpow (by norm_num) (hpos hY)]
      rfl
    apply (bound T hne).mpr (coeffValue_le_of_mem_closure φ hT ?_)
    intro Y hY
    by_cases h0 : Y = 0
    · simp [h0]
    · exact (bound Y h0).mp (hb Y hY h0)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/RestrictionProfiles.lean
section

/-! # Matrix-entry histograms in a power of a restriction

In the `n`th grouped power each local matrix entry appears with an exponent
between `0` and `n`. Grouping by all these exponents simultaneously expresses
the power as a linear combination of restrictions by zero-one matrices.
These matrices and the source tensor are defined over the ground field even
when the original restriction matrices have extension-field entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

noncomputable section

variable {I K E : Type*} [Fintype I] [Field K] [Field E]
    {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- One multiplicity for each matrix entry at each site. -/
abbrev RestrictionProfile (A B : I → Type*) (n : ℕ) := (Σ i, B i × A i) → Fin (n + 1)

private def localHistogram {n : ℕ} {V : Type*} (w : Fin n → V) (v : V) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (w · = v)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (w · = v))⟩

private theorem prod_histogram {V : Type*} [Fintype V] {n : ℕ} (w : Fin n → V) (f : V → E) :
    ∏ v, f v ^ (localHistogram w v : ℕ) = ∏ j, f (w j) := by
  simpa only [localHistogram, Finset.prod_const] using Finset.prod_fiberwise' Finset.univ w f

private def profileMatrix (n : ℕ) (p : RestrictionProfile A B n) (i : I)
    (b : Fin n → B i) (a : Fin n → A i) : K :=
  if (localHistogram fun j ↦ (b j, a j)) = fun v ↦ p ⟨i, v⟩ then 1 else 0

/-- A ground tensor obtained by restricting `S^n` with local histogram indicators. -/
def profileRestriction (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n)
    (b : ∀ i, Fin n → B i) : K :=
  ∑ a, groupedPower n S a * ∏ i, profileMatrix n p i (b i) (a i)

theorem profileRestriction_restricts (n : ℕ) (S : (∀ i, A i) → K) (p : RestrictionProfile A B n) :
    Crossing.IsRestriction (profileRestriction n S p) (groupedPower n S) :=
  ⟨profileMatrix n p, fun _ ↦ rfl⟩

omit [∀ i, Fintype (B i)] in
/-- A power of a restriction multiplies the corresponding local matrix entries
across the copies of each leg. -/
private theorem groupedPower_restrict_eq (n : ℕ) (S : (∀ i, A i) → E)
    (T : (∀ i, B i) → E) (M : ∀ i, B i → A i → E)
    (h : ∀ b, T b = ∑ a, S a * ∏ i, M i (b i) (a i)) (b : ∀ i, Fin n → B i) :
    groupedPower n T b = ∑ a, groupedPower n S a * ∏ i, ∏ j, M i (b i j) (a i j) := by
  unfold groupedPower coordinatePower
  simp_rw [h, Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Fin n) i ↦ A i))
  intro a
  rw [Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ M i (b i j) (a j i))]
  rfl

/-- A family independent of the extension and restriction matrices spans all
`n`th powers of restrictions over the extension. -/
theorem groupedPower_mem_span_profileRestrictions [Algebra K E] (n : ℕ)
    (S : (∀ i, A i) → K) {T : (∀ i, B i) → E}
    (h : Crossing.IsRestriction T (fun a ↦ algebraMap K E (S a))) :
    groupedPower n T ∈ Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
      fun x ↦ algebraMap K E (profileRestriction n S p x))) := by
  classical
  obtain ⟨M, hM⟩ := h
  let w (p : RestrictionProfile A B n) := ∏ i, ∏ v : B i × A i, M i v.1 v.2 ^ (p ⟨i, v⟩ : ℕ)
  apply (Submodule.mem_span_range_iff_exists_fun E).mpr
  refine ⟨w, ?_⟩
  ext b
  rw [groupedPower_restrict_eq n _ T M hM b]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, profileRestriction,
    map_sum, map_mul, map_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let p₀ : RestrictionProfile A B n := fun ⟨i,v⟩ ↦ localHistogram (fun j ↦ (b i j, a i j)) v
  have hind (p : RestrictionProfile A B n) :
      (∏ i, algebraMap K E (profileMatrix n p i (b i) (a i))) = if p = p₀ then 1 else 0 := by
    simp only [profileMatrix, apply_ite, map_one, map_zero, Fintype.prod_boole]
    have heq : (∀ i, (localHistogram fun j ↦ (b i j, a i j)) = fun v ↦ p ⟨i, v⟩) ↔ p = p₀ := by
      constructor
      · intro h
        funext ⟨i,v⟩
        exact (congrFun (h i) v).symm
      · rintro rfl i
        rfl
    simp only [heq]
    split <;> simp_all
  simp only [hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hw : w p₀ = ∏ i, ∏ j, M i (b i j) (a i j) :=
    Finset.prod_congr rfl (fun i _ ↦ prod_histogram (fun j ↦ (b i j, a i j)) (fun v ↦ M i v.1 v.2))
  simp only [hw, groupedPower, coordinatePower, map_prod, mul_comm]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ScalarExtensionSpectrum.lean
section

/-! # Restricting spectral points along scalar extension

Scalar extension applies the field homomorphism to every coefficient and every
local restricting matrix. It therefore induces an order-preserving semiring
homomorphism on tensor classes. A normalized spectral point over an extension
field restricts to a normalized spectral point on the ground tensors, with
simultaneous agreement on all their evaluations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [CommSemiring K] [CommSemiring L]

/-- Apply a scalar homomorphism at every coefficient in the given format. -/
def Raw.mapScalars (h : K →+* L) (X : Raw.{v} I K) : Raw.{v} I L :=
  ⟨X.Leg, X.finiteLeg, fun a => h (X.coeff a)⟩

/-- The original local restrictions supply local restrictions after applying
the homomorphism to each matrix entry. -/
theorem Raw.mapScalars_restricts (h : K →+* L) {X Y : Raw.{v} I K} (hXY : X.Restricts Y) :
    (X.mapScalars h).Restricts (Y.mapScalars h) := by
  obtain ⟨A, hA⟩ := hXY
  refine ⟨fun i x y => h (A i x y), fun x => ?_⟩
  have t := congrArg h (hA x)
  simp only [map_sum, map_mul, map_prod] at t
  exact t

private theorem map_sumCoeff {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (h : K →+* L) (X : (∀ i, A i) → K) (Y : (∀ i, B i) → K) (a : ∀ i, A i ⊕ B i) :
    h (sumCoeff X Y a) = sumCoeff (fun b => h (X b)) (fun b => h (Y b)) a := by
  simp [sumCoeff, pushCoeff, apply_ite h]

variable [Nonempty I]

/-- Scalar extension on the tensor semiring. -/
noncomputable def mapScalars (h : K →+* L) : TensorClass.{v} I K →+* TensorClass.{v} I L where
  toFun := Quotient.map (Raw.mapScalars h) fun _ _ hXY =>
    ⟨Raw.mapScalars_restricts h hXY.1, Raw.mapScalars_restricts h hXY.2⟩
  map_zero' := Quotient.sound <| Raw.reindex_equivalent (fun _ => Equiv.refl _) (fun _ => h.map_zero)
  map_one' := Quotient.sound <| Raw.reindex_equivalent (fun _ => Equiv.refl _) (fun _ => h.map_one)
  map_mul' x y := Quotient.inductionOn₂ x y fun X Y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.refl _) fun a =>
      map_mul h (X.coeff (fun i => (a i).1)) (Y.coeff (fun i => (a i).2))
  map_add' x y := Quotient.inductionOn₂ x y fun X Y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.refl _) fun a => map_sumCoeff h X.coeff Y.coeff a

@[simp] theorem mapScalars_ofRaw (h : K →+* L) (X : Raw.{v} I K) :
    mapScalars h (ofRaw X) = ofRaw (X.mapScalars h) := rfl

/-- Scalar extension preserves the local restriction order. -/
theorem mapScalars_mono (h : K →+* L) :
    Monotone (mapScalars (I := I) h : TensorClass.{v} I K → TensorClass.{v} I L) := by
  intro x y
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Raw.mapScalars_restricts h

/-- A point over the extension evaluates every extended ground tensor at the
value of its pullback point. -/
noncomputable def pullbackSpectrum (h : K →+* L)
    (f : normalizedSpectrum (fun x y : TensorClass.{v} I L => x ≤ y)) :
    normalizedSpectrum (fun x y : TensorClass.{v} I K => x ≤ y) := by
  let g := (normalizedSpectrum.toRingHom f).comp (mapScalars h)
  refine ⟨g, g.map_zero, g.map_one, g.map_add, g.map_mul, ?_⟩
  exact fun x y hxy => f.2.2.2.2.2 _ _ (mapScalars_mono h hxy)

@[simp] theorem pullbackSpectrum_apply (h : K →+* L)
    (f : normalizedSpectrum (fun x y : TensorClass.{v} I L => x ≤ y)) (X : TensorClass.{v} I K) :
    (pullbackSpectrum h f).val X = f.val (mapScalars h X) := rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ComparisonExpansion.lean
section

/-!
# From strict tensor comparison to an ordinary sum

The comparison theorem gives a restriction of `K` direct copies of
`(⊕ j, Y j)^⊗n`. In coordinates each input to those local maps carries a
copy label and a word of direct-sum tags. Keeping a fixed copy and word
gives a local image of the corresponding product of `Y`'s. Summing the
nonzero images gives the ordinary sum needed by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ComparisonExpansion

open scoped BigOperators Classical
open Crossing

noncomputable section

variable {F I : Type*} [CommSemiring F] [Fintype I]

/-- The coefficient function obtained by summing weighted coordinate basis tensors. -/
private def basisSum {A : I → Type*} {S : Type*} [Fintype S]
    (coord : S → ∀ i, A i) (weight : S → F) (x : ∀ i, A i) : F :=
  ∑ s, if x = coord s then weight s else 0

/-- A finite direct sum tags every local coordinate with the same summand index. -/
def directSum {J : Type*} [Fintype J] {A : J → I → Type*} [∀ j i, Fintype (A j i)]
    (Y : (j : J) → (∀ i, A j i) → F) : (∀ i, Σ j, A j i) → F :=
  basisSum (fun p : Σ j, ∀ i, A j i => fun i => ⟨p.1, p.2 i⟩) (fun p => Y p.1 p.2)

/-- Group corresponding coordinates at every site in the tensor product indexed by `w`. -/
def wordProduct {J P : Type*} [Fintype P] {A : J → I → Type*}
    (Y : (j : J) → (∀ i, A j i) → F) (w : P → J)
    (x : (i : I) → (t : P) → A (w t) i) : F :=
  ∏ t, Y (w t) (fun i => x i t)

/-- The corresponding grouped tensor power of a single tensor. -/
def power {A : I → Type*} (Y : (∀ i, A i) → F) (n : ℕ)
    (x : (i : I) → Fin n → A i) : F :=
  ∏ t, Y (fun i => x i t)

private theorem power_basisSum {A : I → Type*} {S : Type*} [Fintype S]
    (coord : S → ∀ i, A i) (weight : S → F) (n : ℕ) :
    power (basisSum coord weight) n =
      basisSum (fun z : Fin n → S => fun i t => coord (z t) i)
        (fun z => ∏ t, weight (z t)) := by
  funext x
  simp only [power, basisSum, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  exact propext (by simp only [funext_iff]; exact forall_comm)

private theorem image_basisSum {A B : I → Type*} [∀ i, Fintype (A i)] {S : Type*}
    [Fintype S] (coord : S → ∀ i, A i) (weight : S → F)
    (M : ∀ i, B i → A i → F) (x : ∀ i, B i) :
    (∑ a, basisSum coord weight a * ∏ i, M i (x i) (a i)) =
      ∑ s, weight s * ∏ i, M i (x i) (coord s i) := by
  simp only [basisSum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private def splitTags {J P : Type*} (A : J → Type*) :
    (P → Σ j, A j) ≃ Σ w : P → J, (t : P) → A (w t) where
  toFun x := ⟨fun t => (x t).1, fun t => (x t).2⟩
  invFun p t := ⟨p.1 t, p.2 t⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Expanding the comparison restriction supplies one local image for every
pair consisting of a copy and a word. Tensor formats may vary among the `Y j`. -/
theorem restriction_directSum_power {J : Type*} [Fintype J] {A : J → I → Type*}
    [∀ j i, Fintype (A j i)] {B : I → Type*} (Y : (j : J) → (∀ i, A j i) → F)
    (X : (∀ i, B i) → F) (K n : ℕ)
    (h : IsRestriction X (directSum (fun _ : Fin K => power (directSum Y) n))) :
    ∃ Z : Fin K × (Fin n → J) → (∀ i, B i) → F,
      X = ∑ p, Z p ∧ ∀ p, IsRestriction (Z p) (wordProduct Y p.2) := by
  obtain ⟨M, hM⟩ := h
  let M' (p : Fin K × (Fin n → J)) (i : I) (x : B i) (a : (t : Fin n) → A (p.2 t) i) :=
    M i x ⟨p.1, fun t => ⟨p.2 t, a t⟩⟩
  let Z (p : Fin K × (Fin n → J)) (x : ∀ i, B i) :=
    ∑ a, wordProduct Y p.2 a * ∏ i, M' p i (x i) (a i)
  refine ⟨Z, ?_, fun p => ⟨M' p, fun _ => rfl⟩⟩
  funext x
  rw [Finset.sum_apply, hM]
  unfold directSum
  rw [image_basisSum, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [power_basisSum]
  change (∑ a : (i : I) → Fin n → Σ j, A j i, _ * ∏ i, (fun i u v => M i u ⟨k, v⟩) i (x i) (a i)) = _
  rw [image_basisSum (A := fun i => Fin n → Σ j, A j i) _ _ (fun i u v => M i u ⟨k, v⟩) x]
  let e := splitTags (P := Fin n) (fun j => ∀ i, A j i)
  trans ∑ p : (w : Fin n → J) × ((t : Fin n) → ∀ i, A (w t) i),
    (∏ t, Y (p.1 t) (p.2 t)) * ∏ i, M' (k, p.1) i (x i) (fun t => p.2 t i)
  · exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Fintype.sum_equiv (Equiv.piComm (fun t i => A (w t) i)) _ _ fun _ => rfl

/-- Reindex the nonzero terms of a nonzero finite sum. The map back to the
original index set retains the source of each surviving term. -/
theorem nonzero_terms_of_sum {P M : Type*} [Fintype P] [AddCommMonoid M]
    {x : M} (hx : x ≠ 0) (z : P → M) (hsum : x = ∑ p, z p) :
    ∃ L : ℕ, 0 < L ∧ L ≤ Fintype.card P ∧ ∃ idx : Fin L → P,
      (∀ l, z (idx l) ≠ 0) ∧ x = ∑ l, z (idx l) := by
  let S := {p : P // z p ≠ 0}
  let e := Fintype.equivFin S
  have hex : ∃ p, z p ≠ 0 := by
    by_contra! hz
    exact hx (hsum.trans (by simp [hz]))
  obtain ⟨p, hp⟩ := hex
  refine ⟨Fintype.card S, Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩, Fintype.card_subtype_le _,
    fun l => (e.symm l).1, fun l => (e.symm l).2, ?_⟩
  calc
    x = ∑ p, z p := hsum
    _ = ∑ p ∈ Finset.univ.filter (fun p => z p ≠ 0), z p := (Finset.sum_filter_ne_zero _).symm
    _ = ∑ p : S, z p.1 := Finset.sum_subtype _ (by simp) _
    _ = _ := Fintype.sum_equiv e _ _ fun p => by simp

/-- Discarding zero images gives between one and `K * J^n` actual nonzero
summands, still with a separate restriction witness for each surviving word. -/
theorem nonzero_ordinary_sum_of_comparison {J K n : ℕ} {A : Fin J → I → Type*}
    [∀ j i, Fintype (A j i)] {B : I → Type*} (Y : (j : Fin J) → (∀ i, A j i) → F)
    (X : (∀ i, B i) → F) (hX : X ≠ 0)
    (h : IsRestriction X (directSum (fun _ : Fin K => power (directSum Y) n))) :
    ∃ L : ℕ, 0 < L ∧ L ≤ K * J ^ n ∧ ∃ U : Fin L → (∀ i, B i) → F,
      X = ∑ l, U l ∧ ∀ l, U l ≠ 0 ∧ ∃ w : Fin n → Fin J, IsRestriction (U l) (wordProduct Y w) := by
  obtain ⟨Z, hsum, himage⟩ := restriction_directSum_power Y X K n h
  obtain ⟨L, hL, hcount, idx, hnz, heq⟩ := nonzero_terms_of_sum hX Z hsum
  exact ⟨L, hL, hcount.trans_eq (by simp), Z ∘ idx, heq, fun l => ⟨hnz l, (idx l).2, himage _⟩⟩

end
end ComparisonExpansion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ClassComparison.lean
section

/-!
# Strict comparison on the nonzero tensor classes

The ground-field comparison theorem is isolated as `StrictSpectralComparison`.
From a restriction to a sum of classes we extract local images in the target's
own format. Distributing powers over the direct sum and retaining its nonzero
images gives the expanded comparison used by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped BigOperators NNReal Classical

universe v u w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K]

/-- Nonzero tensors are closed under tensor product. -/
def nonzeroClasses : Submonoid (TensorClass.{v} I K) where
  carrier := {t | t ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

/-- Addition denotes tensor product, for taking logarithms of multiplicative prices. -/
abbrev NonzeroProduct := Additive (nonzeroClasses.{v} I K)

variable {I K}

/-- Forget the proof that a tensor class is nonzero. -/
abbrev classOfProduct (x : NonzeroProduct.{v} I K) : TensorClass.{v} I K := x.toMul.val

theorem unit_le_nonzeroClass (x : nonzeroClasses.{v} I K) : 1 ≤ x.val :=
  one_le_of_ne_zero x.property

/-- The normalized base-two log price of an actual ground-field spectral point. -/
abbrev logPoint (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
    NonzeroProduct.{v} I K →+ ℝ := spectralLogHom unit_le_nonzeroClass f

/-- Representatives for an ordinary sum all have the target's local coordinates. -/
def ClassOrdinarySum (X : NonzeroProduct.{v} I K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} I K) :
    Prop :=
  ∃ (R : Raw.{v} I K) (z : Fin L → (∀ i, R.Leg i) → K),
    ofRaw R = classOfProduct X ∧ R.coeff = ∑ l, z l ∧
    ∀ l, ofRaw { R with coeff := z l } = classOfProduct (Z l)

/-- Move the summands to the local format of a chosen representative of the target.
Each transported summand is a local restriction of its original class. -/
theorem ClassOrdinarySum.in_format {X : NonzeroProduct.{v} I K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum X L Z) (R : Raw.{v} I K) (hR : ofRaw R = classOfProduct X) :
    ∃ t : Fin L → (∀ i, R.Leg i) → K, R.coeff = ∑ l, t l ∧
      ∀ l, ofRaw { R with coeff := t l } ≤ classOfProduct (Z l) := by
  obtain ⟨U, z, hU, hz, hclass⟩ := hs
  obtain ⟨M, hM⟩ := (ofRaw_le_iff.mp (hR.trans hU.symm).le)
  let t (l : Fin L) (x : ∀ i, R.Leg i) := ∑ a, z l a * ∏ i, M i (x i) (a i)
  refine ⟨t, ?_, fun l => ?_⟩
  · funext x
    rw [hM, hz, Finset.sum_apply]
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [← hclass l]
    exact ⟨M, fun _ => rfl⟩

/-- Transfer a class ordinary sum into a prescribed format and drop precisely
its zero images. This permits the stretch estimate to be applied to its stated
diagonal-times-private-products representative. -/
theorem ClassOrdinarySum.nonzero_in_format {X : NonzeroProduct.{v} I K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum X L Z) (R : Raw.{v} I K) (hR : ofRaw R = classOfProduct X) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧ ∃ t : Fin N → (∀ i, R.Leg i) → K,
      R.coeff = ∑ j, t j ∧
      ∀ j, t j ≠ 0 ∧ ∃ l, ofRaw { R with coeff := t j } ≤ classOfProduct (Z l) := by
  obtain ⟨z, hsum, hle⟩ := hs.in_format R hR
  have hn : R.coeff ≠ 0 := fun h => X.toMul.property (hR.symm.trans ((ofRaw_eq_zero_iff _).mpr h))
  obtain ⟨N, hN, hcount, idx, hnz, heq⟩ := ComparisonExpansion.nonzero_terms_of_sum hn z hsum
  exact ⟨N, hN, hcount.trans_eq (Fintype.card_fin L), z ∘ idx, heq,
    fun j => ⟨hnz j, idx j, hle _⟩⟩

/-- The strict comparison assertion of Proposition 2.1, without any expansion
or finite-family cost information built into it. -/
def StrictSpectralComparison (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K] : Prop :=
  ∀ X Y : TensorClass.{v} I K, X ≠ 0 → Y ≠ 0 →
    (∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop), f.val X < f.val Y) →
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → X ^ n ≤ C • (Y ^ n)

omit [Nonempty I] in
private theorem split_add (R : Raw.{v} I K) (Y V : TensorClass.{v} I K)
    (h : ofRaw R ≤ Y + V) :
    ∃ A B : (∀ i, R.Leg i) → K, R.coeff = A + B ∧
      ofRaw { R with coeff := A } ≤ Y ∧ ofRaw { R with coeff := B } ≤ V := by
  induction Y using Quotient.inductionOn with | h Y =>
  induction V using Quotient.inductionOn with | h V =>
  obtain ⟨M, hM⟩ := h
  let image {B : I → Type v} [∀ i, Fintype (B i)] (T : (∀ i, B i) → K)
      (N : ∀ i, R.Leg i → B i → K) (x : ∀ i, R.Leg i) := ∑ a, T a * ∏ i, N i (x i) (a i)
  let left := fun i x a => M i x (Sum.inl a)
  let right := fun i x a => M i x (Sum.inr a)
  refine ⟨image Y.coeff left, image V.coeff right, ?_, ⟨left, fun _ => rfl⟩, ⟨right, fun _ => rfl⟩⟩
  funext x
  have hh := hM x
  change R.coeff x = ∑ a, sumCoeff Y.coeff V.coeff a * ∏ i, M i (x i) (a i) at hh
  simpa [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul, image, left, right] using hh

/-- A restriction to a finite direct sum gives an ordinary sum in *any given*
representative of the target, with one local image for each source class. -/
theorem images_of_le_sum {J : Type*} [Fintype J] (R : Raw.{v} I K)
    (Y : J → TensorClass.{v} I K) (h : ofRaw R ≤ ∑ j, Y j) :
    ∃ Z : J → (∀ i, R.Leg i) → K, R.coeff = ∑ j, Z j ∧
      ∀ j, ofRaw { R with coeff := Z j } ≤ Y j := by
  have aux (s : Finset J) (x : (∀ i, R.Leg i) → K)
      (hx : ofRaw { R with coeff := x } ≤ ∑ j ∈ s, Y j) :
      ∃ Z : J → (∀ i, R.Leg i) → K, x = ∑ j ∈ s, Z j ∧
        ∀ j ∈ s, ofRaw { R with coeff := Z j } ≤ Y j := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have hx' : ofRaw { R with coeff := x } = 0 :=
        le_antisymm (by simpa using hx) (zero_le_tensor _)
      exact ⟨0, by simpa using (ofRaw_eq_zero_iff _).mp hx', by simp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj] at hx
      obtain ⟨a, b, heq, ha, hb⟩ := split_add {R with coeff := x} _ _ hx
      obtain ⟨Z, hZ, hle⟩ := ih b hb
      refine ⟨Function.update Z j a, ?_, ?_⟩
      · rw [Finset.sum_insert hj, Function.update_self]
        rw [show ∑ l ∈ s, Function.update Z j a l = ∑ l ∈ s, Z l from
          Finset.sum_congr rfl fun l hl => Function.update_of_ne (show l ≠ j from fun h => hj (h ▸ hl)) ..]
        exact heq.trans (congrArg (a + ·) hZ)
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hs
        · simpa using ha
        · simpa [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ hs))] using hle l hs
  obtain ⟨Z, hsum, hle⟩ := aux Finset.univ R.coeff h
  exact ⟨Z, hsum, fun j => hle j (Finset.mem_univ _)⟩

/-- On the concrete tensor semiring, strict comparison for two classes suffices
for the expansion with a bounded number of nonzero ordinary summands. -/
theorem expandedStrictComparison_of_strict (strict : StrictSpectralComparison.{v} I K) :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum := by
  intro J X Y hJ hlog
  let y := fun i => classOfProduct (Y i)
  have summand_le (j : Fin J) : y j ≤ ∑ i, y i := by
    rw [← Finset.sum_erase_add Finset.univ y (Finset.mem_univ j)]
    simpa using add_mono (zero_le_tensor (∑ i ∈ Finset.univ.erase j, y i)) (le_refl (y j))
  have hnonzero : ∑ i, y i ≠ 0 := by
    let j : Fin J := ⟨0, hJ⟩
    intro hz
    exact (Y j).toMul.property (le_antisymm ((summand_le j).trans_eq hz) (zero_le_tensor _))
  have greater (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
      f.val (classOfProduct X) < f.val (∑ i, y i) := by
    obtain ⟨i, hi⟩ := hlog (logPoint f) ⟨f, rfl⟩
    apply lt_of_lt_of_le _ (f.property.2.2.2.2 _ _ (summand_le i))
    by_contra! hh
    apply hi.not_ge
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_spectral_value f (unit_le_nonzeroClass (Y i).toMul))
    · exact_mod_cast hh
  obtain ⟨C, hC, hx⟩ := strict _ _ X.toMul.property hnonzero greater
  refine ⟨C, hC, fun n hn => ?_⟩
  let P := Fin C × (Fin n → Fin J)
  let W (p : P) := ∑ t, Y (p.2 t)
  have prod (w : Fin n → Fin J) : classOfProduct (∑ t, Y (w t)) = ∏ t, y (w t) := by
    simp [classOfProduct, toMul_sum, y]
  have distrib : C • (∑ j, y j)^n = ∑ p : P, classOfProduct (W p) := by
    change _ = ∑ p : Fin C × (Fin n → Fin J), classOfProduct (∑ t, Y (p.2 t))
    rw [Fintype.sum_prod_type]
    simp only [prod, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const]
  obtain ⟨R, hR⟩ := Quotient.exists_rep (classOfProduct (n • X))
  change ofRaw R = classOfProduct (n • X) at hR
  have hr : ofRaw R ≤ ∑ p : P, classOfProduct (W p) := by
    rw [hR, ← distrib]
    simpa [classOfProduct, y] using hx n hn
  obtain ⟨z, hsum, hle⟩ := images_of_le_sum R _ hr
  have hnz : R.coeff ≠ 0 := fun heq => (n • X).toMul.property
    (hR.symm.trans ((ofRaw_eq_zero_iff _).mpr heq))
  obtain ⟨L, hL, hcount, idx, hnz', heq⟩ := ComparisonExpansion.nonzero_terms_of_sum hnz z hsum
  let images (l : Fin L) : NonzeroProduct.{v} I K :=
    Additive.ofMul ⟨ofRaw { R with coeff := z (idx l) },
      fun h => hnz' l ((ofRaw_eq_zero_iff _).mp h)⟩
  exact ⟨L, hL, hcount.trans_eq (by simp [P]), images,
    ⟨R, z ∘ idx, hR, heq, fun _ => rfl⟩, fun l => ⟨(idx l).2, hle _⟩⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ConcreteSpectrum.lean
section

/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The full diagonal indexed by the coefficient positions bounds the tensor class. -/
theorem exists_le_natCast (X : TensorClass.{v} I K) : ∃ n : ℕ, X ≤ n := by
  classical
  induction X using Quotient.inductionOn with
  | _ T =>
    refine ⟨Fintype.card (∀ i, T.Leg i), ?_⟩
    change ofRaw T ≤ (Fintype.card (∀ i, T.Leg i) : TensorClass.{v} I K)
    simpa only [ofRaw_diagonal_eq_natCast, Fintype.card_ulift, Fintype.card_fin] using
        (ofRaw_le_iff.mpr (T.restricts_diagonal I))

/-- The compactness assertion of the spectral comparison proposition with
the genuine tensor semiring and local restriction order. -/
theorem isCompact_spectrum :
    IsCompact (normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·)) :=
  isCompact_normalizedSpectrum _ exists_le_natCast

theorem ofRaw_one_le_of_nonzero (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ ofRaw X :=
  X.one_restricts_of_nonzero h

/-- Every normalized spectral point evaluates a nonzero tensor positively. -/
theorem spectral_value_pos
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X : TensorClass.{v} I K} (h : X ≠ 0) : 0 < φ.val X := by
  have hu := φ.property.2.2.2.2 1 X (one_le_of_ne_zero h)
  rw [φ.property.2.1] at hu
  exact zero_lt_one.trans_le hu

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/ComparisonBound.lean
section

/-! # Bounding one tensor by copies of a nonzero tensor

A finite upper bound for tensor rank and a restriction to the unit from any
nonzero tensor give Strassen's boundedness condition for the restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance [CommSemiring K] : IsOrderedAddMonoid (TensorClass.{v} I K) where
  add_le_add_left _ _ h _ := add_mono h le_rfl

instance [CommSemiring K] : IsOrderedMonoid (TensorClass.{v} I K) where
  mul_le_mul_left _ _ h _ := mul_mono h le_rfl

variable [Field K]

/-- Every tensor is a restriction of finitely many copies of any nonzero tensor. -/
theorem exists_le_nsmul_of_ne_zero (X Y : TensorClass.{v} I K) (hY : Y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ X ≤ n • Y := by
  obtain ⟨r, hr⟩ := exists_le_natCast X
  have h : (r : TensorClass.{v} I K) ≤ r • Y := by
    simpa only [nsmul_one] using nsmul_le_nsmul_right (one_le_of_ne_zero hY) r
  refine ⟨r + 1, Nat.succ_pos _, (hr.trans h).trans ?_⟩
  simpa only [succ_nsmul, add_zero] using add_mono (le_refl (r • Y)) (zero_le_tensor Y)

/-- In multiplicative notation, the upper bound is a natural diagonal times the source. -/
theorem exists_le_natCast_mul_of_ne_zero (X Y : TensorClass.{v} I K) (hY : Y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ X ≤ (n : TensorClass.{v} I K) * Y := by
  simpa only [nsmul_eq_mul] using exists_le_nsmul_of_ne_zero X Y hY

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ContractionPrice.lean
section

/-!
# Old tensor prices after contracting a new party

A covector on the extra party contracts an enlarged tensor to the old sites.
Taking the supremum of the old prices over all covectors gives a monotone
cost on restriction classes, including for covectors on grouped wire copies.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

namespace Raw

/-- Contract the party indexed by `none` against a covector. -/
def contractNew (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : Raw.{v} I K where
  Leg i := T.Leg (some i)
  finiteLeg _ := inferInstance
  coeff a := ∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))

omit [Nonempty I] in
/-- A restriction on the enlarged site set pulls the new covector back by the
transpose of the new site's local map. The old sites keep their local maps. -/
theorem contractNew_restricts {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y)
    (ξ : X.Leg none → K) : ∃ η : Y.Leg none → K, (X.contractNew ξ).Restricts (Y.contractNew η) := by
  classical
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hm⟩ := h
  let η (b : Y.Leg none) := ∑ c, ξ c * M none c b
  refine ⟨η, fun i ↦ M (some i), ?_⟩
  intro (x : ∀ i, X.Leg (some i))
  change (∑ c, ξ c * X.coeff (Equiv.piOptionEquivProd.symm (c,x))) =
    ∑ a, (∑ b, η b * Y.coeff (Equiv.piOptionEquivProd.symm (b,a))) * _
  have he (c : X.Leg none) (x : ∀ i, X.Leg (some i)) :
      X.coeff (Equiv.piOptionEquivProd.symm (c,x)) =
        ∑ b, ∑ a, Y.coeff (Equiv.piOptionEquivProd.symm (b,a)) *
          (M none c b * ∏ i, M (some i) (x i) (a i)) := by
    rw [hm, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := Y.Leg))
    intro y
    rw [Equiv.symm_apply_apply, Fintype.prod_option]
    rfl
  simp_rw [he]
  simp only [η, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp [Equiv.piOptionEquivProd]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- The old log price of the most expensive contraction, as a supremum. -/
def contractionPrice (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ : T.Leg none → K, rawLogPrice φ 1 (T.contractNew ξ)

private theorem contraction_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range fun ξ : T.Leg none → K ↦ rawLogPrice φ 1 (T.contractNew ξ)) := by
  classical
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨rawLogPrice φ 1 (Raw.diagonal I K (ULift.{v} (Fin d))), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact rawLogPrice_mono φ zero_le_one ((T.contractNew ξ).restricts_diagonal I)

theorem le_contractionPrice (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    rawLogPrice φ 1 (T.contractNew ξ) ≤ contractionPrice φ T := le_ciSup (contraction_bdd φ T) ξ

theorem contractionPrice_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    contractionPrice φ X ≤ contractionPrice φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  exact (rawLogPrice_mono φ zero_le_one hη).trans (le_contractionPrice φ Y η)

theorem contractionPrice_nonneg (T : Raw.{v} (Option I) K) : 0 ≤ contractionPrice φ T :=
  (rawLogPrice_nonneg φ zero_le_one _).trans (le_contractionPrice φ T 0)

omit [Fintype I] [Nonempty I] in
@[simp] theorem contractNew_coeff_sum {T : Raw.{v} (Option I) K} {L : ℕ}
    (ξ : T.Leg none → K) (Z : Fin L → (∀ i, T.Leg i) → K)
    (hs : T.coeff = ∑ l, Z l) :
    (T.contractNew ξ).coeff = ∑ l, (({T with coeff := Z l} : Raw _ K).contractNew ξ).coeff := by
  funext (a : ∀ i, T.Leg (some i))
  change (∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))) = _
  simp only [hs, Finset.sum_apply, Finset.mul_sum, Raw.contractNew]
  rw [Finset.sum_comm]
  exact (Finset.sum_apply a Finset.univ (fun l : Fin L ↦ fun y : (∀ i, T.Leg (some i)) ↦ ∑ b, ξ b * Z l (Equiv.piOptionEquivProd.symm (b,y)))).symm

/-- The contraction estimate is independent of the tensor representative. -/
def classContractionPrice (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (contractionPrice φ) fun _ _ h ↦
    le_antisymm (contractionPrice_mono φ h.1) (contractionPrice_mono φ h.2)

theorem classContractionPrice_mono {X Y : TensorClass.{v} (Option I) K} (h : X ≤ Y) :
    classContractionPrice φ X ≤ classContractionPrice φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    exact contractionPrice_mono φ h

/-- One already-chosen summand realizes the largest contraction supremum.
Every covector bounds the price of the contracted sum by that supremum and
the cost of the summand tag, so the same holds after maximizing in the covector. -/
theorem classContractionPrice_ordinary_sum
    (X : NonzeroProduct.{v} (Option I) K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} (Option I) K)
    (h : ClassOrdinarySum X L Z) :
    ∃ l, classContractionPrice φ (classOfProduct X) ≤
      classContractionPrice φ (classOfProduct (Z l)) + Real.logb 2 L := by
  classical
  obtain ⟨T, z, hT, hsum, hz⟩ := h
  have hL : 0 < L := by
    by_contra! hL
    obtain rfl : L = 0 := Nat.eq_zero_of_le_zero hL
    exact X.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff T).mpr (by simpa using hsum)))
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun l ↦ classContractionPrice φ (classOfProduct (Z l)))
  refine ⟨j, ?_⟩
  rw [← hT]
  change contractionPrice φ T ≤ _
  apply ciSup_le
  intro ξ
  have hh := contractNew_coeff_sum ξ z hsum
  by_cases he : (T.contractNew ξ).coeff = 0
  · rw [rawLogPrice_zero φ 1 _ he, ← hz j]
    exact add_nonneg (contractionPrice_nonneg φ _) (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast hL : (1 : ℝ) ≤ L))
  let zz (l : Fin L) := ({T with coeff := z l} : Raw _ K).contractNew ξ
  let C (l : Fin L) : (∀ i, T.Leg (some i)) → K := (zz l).coeff
  change (T.contractNew ξ).coeff = ∑ l, C l at hh
  obtain ⟨l, _, hp⟩ := ordinary_sum_logb_le φ C (hh ▸ he) zero_le_one
  have hprice : rawLogPrice φ 1 (T.contractNew ξ) ≤ rawLogPrice φ 1 (zz l) + Real.logb 2 L := by
    have heq := congrArg (coeffValue φ (A := fun i => T.Leg (some i))) hh
    simp only [← heq, Fintype.card_fin, one_mul] at hp
    simpa [rawLogPrice, coeffValue, ofCoeffs, C, zz, Raw.contractNew] using hp
  refine hprice.trans (add_le_add_left (?_ : rawLogPrice φ 1 (zz l) ≤ _) _)
  exact (le_contractionPrice φ {T with coeff := z l} ξ).trans (by
    change classContractionPrice φ (ofRaw _) ≤ _
    rw [hz]
    exact hj l)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionStar.lean
section

/-! # A pair of wires meeting at one new party

A covector at the new party has one entry for each pair of endpoint labels.
Contracting the two wires reads that entry at the two old endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace SiteTensor.Raw

variable {I : Type*} (K : Type*) [Field K]

/-- The new party holds both labels, and each old endpoint holds its own label. -/
def newStar (a b : I) (A B : Type) [Fintype A] [Fintype B] : Raw.{0} (Option I) K where
  Leg := Option.rec (A × B) (fun i ↦ (i = a → A) × (i = b → B))
  finiteLeg := Option.rec (inferInstanceAs (Fintype (A × B))) (fun i ↦
    Fintype.ofFinite ((i = a → A) × (i = b → B)))
  coeff x := (if (x none).1 = (x (some a)).1 rfl then 1 else 0) *
    (if (x none).2 = (x (some b)).2 rfl then 1 else 0)

/-- Contracting the common end of the two wires gives the matrix of the covector. -/
theorem contractNew_newStar_coeff [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) (x : ∀ i, (i = a → A) × (i = b → B)) :
    ((newStar K a b A B).contractNew ξ).coeff x = ξ ((x a).1 rfl, (x b).2 rfl) := by
  change (∑ s : A × B, ξ s * ((if s.1 = (x a).1 rfl then 1 else 0) *
    (if s.2 = (x b).2 rfl then 1 else 0))) = _
  rw [Fintype.sum_prod_type]
  simp [mul_ite]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/OldSiteEmbedding.lean
section

/-! # Adjoining an unoccupied tensor site

The new leg has a single basis vector, so adjoining it preserves old
restrictions, products and nonvanishing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor

universe v u w
variable {I : Type u} {K : Type w}

namespace Raw

/-- Extend a tensor on the old sites by the one-dimensional new leg. -/
def embedOld (X : Raw.{v} I K) : Raw.{v} (Option I) K where
  Leg := fun j => j.elim PUnit X.Leg
  finiteLeg := fun j => by cases j <;> dsimp <;> infer_instance
  coeff := fun x => X.coeff fun i => x (some i)

/-- The enlarged coordinates are in bijection with the original ones. -/
def embedOldCoords (X : Raw.{v} I K) :
    (∀ j, X.embedOld.Leg j) ≃ (∀ i, X.Leg i) where
  toFun x i := x (some i)
  invFun x j := match j with
    | none => PUnit.unit
    | some i => x i
  left_inv x := by funext j; cases j <;> rfl
  right_inv x := rfl

@[simp] theorem embedOld_coeff_ne_zero_iff [Zero K] (X : Raw.{v} I K) :
    X.embedOld.coeff ≠ 0 ↔ X.coeff ≠ 0 := by
  constructor
  · intro h he
    exact h (funext fun x => congrFun he (X.embedOldCoords x))
  · intro h he
    exact h (funext fun x => congrFun he (X.embedOldCoords.symm x))

variable [Fintype I] [CommSemiring K]

/-- Extend each old local map by the identity on the new scalar leg. -/
theorem embedOld_restricts {X Y : Raw.{v} I K} (h : X.Restricts Y) :
    X.embedOld.Restricts Y.embedOld := by
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hM⟩ := h
  let N : ∀ j, X.embedOld.Leg j → Y.embedOld.Leg j → K
    | none => fun _ _ => 1
    | some i => M i
  refine ⟨N, fun x => ?_⟩
  change X.coeff (fun i => x (some i)) = _
  refine (hM (X.embedOldCoords x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords.symm
  intro y
  rw [Fintype.prod_option]
  simp [embedOld, embedOldCoords, N]
  rfl

/-- A map on the scalar leg acts by a scalar which an old site can absorb. -/
@[simp] theorem embedOld_restricts_iff [Nonempty I] {X Y : Raw.{v} I K} :
    X.embedOld.Restricts Y.embedOld ↔ X.Restricts Y := by
  refine ⟨?_, embedOld_restricts⟩
  rintro ⟨M, hM⟩
  let : DecidableEq (Option I) := Classical.decEq _
  let c := M none PUnit.unit PUnit.unit
  let Z : Raw.{v} I K := {Y with coeff := c • Y.coeff}
  have hZ : Z.Restricts Y := scalar_mul_restricts c Y.coeff
  refine restrict_trans (Y := Z.coeff) ?_ hZ
  refine ⟨fun i => M (some i), fun x => ?_⟩
  refine (hM (X.embedOldCoords.symm x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords
  intro y
  rw [Fintype.prod_option]
  let P := ∏ i, M (some i) (x i) (y (some i))
  change Y.coeff (Y.embedOldCoords y) * (c * P) = (c * Y.coeff (Y.embedOldCoords y)) * P
  ac_rfl

private theorem embedOld_one_equivalent :
    (one I K).embedOld.Equivalent (one (Option I) K : Raw.{v} _ _) := by
  refine reindex_equivalent (fun j => ?_) (fun _ => rfl)
  cases j <;> exact Equiv.refl _

private theorem embedOld_mul_equivalent (X Y : Raw.{v} I K) :
    (X.mul Y).embedOld.Equivalent (X.embedOld.mul Y.embedOld) := by
  let e : ∀ j, (X.mul Y).embedOld.Leg j ≃ (X.embedOld.mul Y.embedOld).Leg j
    | none => (Equiv.punitProd PUnit).symm
    | some i => Equiv.refl _
  exact reindex_equivalent e fun _ => rfl

end Raw

variable [Fintype I] [CommSemiring K]

/-- The old restriction class on the enlarged site set. -/
def embedOldClass : TensorClass.{v} I K → TensorClass.{v} (Option I) K :=
  Quotient.map Raw.embedOld fun _ _ h => ⟨Raw.embedOld_restricts h.1, Raw.embedOld_restricts h.2⟩

@[simp] theorem embedOldClass_ofRaw (X : Raw.{v} I K) :
    embedOldClass (ofRaw X) = ofRaw X.embedOld := rfl

theorem embedOldClass_mono : Monotone (embedOldClass (I := I) (K := K)) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ => Raw.embedOld_restricts

@[simp] theorem embedOldClass_one [Nonempty I] :
    embedOldClass (1 : TensorClass.{v} I K) = 1 :=
  ofRaw_eq_iff.mpr Raw.embedOld_one_equivalent

@[simp] theorem embedOldClass_mul [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass (X * Y) = embedOldClass X * embedOldClass Y :=
  Quotient.inductionOn₂ X Y fun x y => ofRaw_eq_iff.mpr (Raw.embedOld_mul_equivalent x y)

/-- Restriction order on the old classes is preserved and reflected. -/
@[simp] theorem embedOldClass_le_iff [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass X ≤ embedOldClass Y ↔ X ≤ Y :=
  Quotient.inductionOn₂ X Y fun _ _ => Raw.embedOld_restricts_iff

theorem embedOldClass_injective [Nonempty I] : Function.Injective (embedOldClass.{v} (I := I) (K := K)) := by
  intro X Y h
  exact le_antisymm ((embedOldClass_le_iff _ _).1 h.le) ((embedOldClass_le_iff _ _).1 h.ge)

section Field

variable {I : Type u} {K : Type w} [Fintype I] [Nonempty I] [Field K]

omit [Nonempty I] in
theorem embedOldClass_ne_zero_iff (X : TensorClass.{v} I K) :
    embedOldClass X ≠ 0 ↔ X ≠ 0 := by
  induction X using Quotient.inductionOn with | _ X =>
    change ofRaw X.embedOld ≠ 0 ↔ ofRaw X ≠ 0
    simp only [ne_eq, ofRaw_eq_zero_iff]
    exact X.embedOld_coeff_ne_zero_iff

/-- Adjoining the new scalar leg gives an additive homomorphism in log-product notation. -/
def embedOldProduct : NonzeroProduct.{v} I K →+ NonzeroProduct.{v} (Option I) K where
  toFun x := Additive.ofMul ⟨embedOldClass (classOfProduct x),
    (embedOldClass_ne_zero_iff _).2 x.toMul.property⟩
  map_zero' := Subtype.ext embedOldClass_one
  map_add' _ _ := Subtype.ext (embedOldClass_mul _ _)

@[simp] theorem classOfProduct_embedOldProduct (x : NonzeroProduct.{v} I K) :
    classOfProduct (embedOldProduct x) = embedOldClass (classOfProduct x) := rfl

theorem embedOldProduct_injective :
    Function.Injective (embedOldProduct.{v} (I := I) (K := K)) := by
  intro X Y heq
  apply Subtype.ext
  apply embedOldClass_injective
  exact congrArg classOfProduct heq

end Field

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ContractNonzero.lean
section

/-! # Detecting a nonzero tensor by contraction at the new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [Field K]

/-- Contracting against a coordinate covector recovers a nonzero slice of
any nonzero enlarged tensor. -/
theorem exists_contractNew_ne_zero (T : Raw.{v} (Option I) K) (h : T.coeff ≠ 0) :
    ∃ ξ : T.Leg none → K, (T.contractNew ξ).coeff ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! hz
    exact h (funext hz)
  let e := Equiv.piOptionEquivProd (β := T.Leg)
  refine ⟨fun b ↦ if (e a).1 = b then 1 else 0, fun hz ↦ ha ?_⟩
  have hs := congrFun hz (e a).2
  change (∑ b, (if (e a).1 = b then 1 else 0) * T.coeff (e.symm (b, (e a).2))) = 0 at hs
  simpa [ite_mul] using hs

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/OldSiteContraction.lean
section

/-! # The old price of an embedded tensor factor

Contracting the extra leg commutes with tensoring by a tensor supported on
the old sites. Maximizing over the contracting covector adds the old factor's
logarithmic price.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

namespace Raw

omit [Nonempty I] in
/-- Old factors pass unchanged through contraction of the extra leg. -/
theorem contractNew_embedOld_mul (X : Raw.{v} I K) (T : Raw.{v} (Option I) K)
    (ξ : (X.embedOld.mul T).Leg none → K) :
    ofRaw ((X.embedOld.mul T).contractNew ξ) =
      ofRaw (X.mul (T.contractNew (fun b ↦ ξ (PUnit.unit, b)))) := by
  apply ofRaw_eq_iff.mpr
  apply reindex_equivalent (fun i ↦ Equiv.refl (X.Leg i × T.Leg (some i)))
  intro a
  change (∑ c : PUnit × T.Leg none, ξ c *
      (X.coeff (fun i ↦ (a i).1) * T.coeff (fun j ↦
        ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm (c, a) j).2))) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  change (∑ b, ξ (PUnit.unit, b) *
      (X.coeff (fun i ↦ (a i).1) * T.coeff (fun j ↦
        ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm ((PUnit.unit, b), a) j).2))) =
    X.coeff (fun i ↦ (a i).1) * ∑ b, ξ (PUnit.unit, b) *
      T.coeff (Equiv.piOptionEquivProd.symm (b, fun i ↦ (a i).2))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have eq : (fun j ↦
      ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm ((PUnit.unit, b), a) j).2) =
      Equiv.piOptionEquivProd.symm (b, fun i ↦ (a i).2) := by
    funext j
    cases j <;> rfl
  rw [eq]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- At nonzero tensors, the contraction price is additive in an embedded old factor. -/
theorem contractionPrice_embedOld_mul (X : Raw.{v} I K) (T : Raw.{v} (Option I) K)
    (hX : X.coeff ≠ 0) (hT : T.coeff ≠ 0) :
    contractionPrice φ (X.embedOld.mul T) = rawLogPrice φ 1 X + contractionPrice φ T := by
  have hcontract (ξ : (X.embedOld.mul T).Leg none → K) :
      rawLogPrice φ 1 ((X.embedOld.mul T).contractNew ξ) =
        rawLogPrice φ 1 (X.mul (T.contractNew (fun b ↦ ξ (PUnit.unit, b)))) := by
    simp only [rawLogPrice, Raw.contractNew_embedOld_mul]
  have hlower (η : T.Leg none → K) (hn : (T.contractNew η).coeff ≠ 0) :
      rawLogPrice φ 1 X + rawLogPrice φ 1 (T.contractNew η) ≤
        contractionPrice φ (X.embedOld.mul T) := by
    have h := le_contractionPrice φ (X.embedOld.mul T) (fun c ↦ η c.2)
    rw [hcontract, rawLogPrice_mul φ 1 _ _ hX hn] at h
    exact h
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [hcontract]
    let U := T.contractNew (fun b ↦ ξ (PUnit.unit, b))
    change rawLogPrice φ 1 (X.mul U) ≤ _
    by_cases hu : U.coeff = 0
    · have hz : (X.mul U).coeff = 0 := by ext; simp [Raw.mul, hu]
      rw [rawLogPrice_zero φ 1 _ hz]
      exact add_nonneg (rawLogPrice_nonneg φ zero_le_one X) (contractionPrice_nonneg φ T)
    · rw [rawLogPrice_mul φ 1 _ _ hX hu]
      exact add_le_add_right (le_contractionPrice φ T _) _
  · suffices h : contractionPrice φ T ≤
        contractionPrice φ (X.embedOld.mul T) - rawLogPrice φ 1 X by linarith
    apply ciSup_le
    intro η
    by_cases hn : (T.contractNew η).coeff = 0
    · obtain ⟨ζ, hz⟩ := T.exists_contractNew_ne_zero hT
      have hp := hlower ζ hz
      have hzpos := rawLogPrice_nonneg φ zero_le_one (T.contractNew ζ)
      rw [rawLogPrice_zero φ 1 _ hn]
      linarith
    · have hp := hlower η hn
      linarith

/-- Tensoring a nonzero class by an old class adds its spectral log price. -/
theorem classContractionPrice_embedOldProduct_add (x : NonzeroProduct.{v} I K)
    (t : NonzeroProduct.{v} (Option I) K) :
    classContractionPrice φ (classOfProduct (embedOldProduct x + t)) =
      logPoint φ x + classContractionPrice φ (classOfProduct t) := by
  obtain ⟨X, hX⟩ := Quotient.exists_rep (classOfProduct x)
  obtain ⟨T, hT⟩ := Quotient.exists_rep (classOfProduct t)
  change ofRaw X = classOfProduct x at hX
  change ofRaw T = classOfProduct t at hT
  have h := contractionPrice_embedOld_mul φ X T
    (fun h ↦ x.toMul.property (hX.symm.trans ((ofRaw_eq_zero_iff _).2 h)))
    (fun h ↦ t.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff _).2 h)))
  change classContractionPrice φ (embedOldClass (classOfProduct x) * classOfProduct t) =
    Real.logb 2 (φ.val (classOfProduct x) : ℝ) + _
  rw [← hX, ← hT, embedOldClass_ofRaw, ← ofRaw_mul]
  change contractionPrice φ (X.embedOld.mul T) = _ + contractionPrice φ T
  simpa only [rawLogPrice, one_mul] using h

/-- The unit at the enlarged site set has contraction price zero. -/
@[simp] theorem classContractionPrice_one : classContractionPrice φ 1 = 0 := by
  let U := Raw.one.{v} (Option I) K
  change contractionPrice φ U = 0
  apply le_antisymm _ (contractionPrice_nonneg φ _)
  apply ciSup_le
  intro ξ
  let i₀ : I := Classical.choice inferInstance
  have h : (U.contractNew ξ).Restricts (Raw.one I K) := by
    refine ⟨fun i _ _ ↦ if i = i₀ then ξ PUnit.unit else 1, fun _ ↦ ?_⟩
    change (∑ b : PUnit, ξ b * (1 : K)) =
      ∑ _ : I → PUnit, (1 : K) * ∏ i, (if i = i₀ then ξ PUnit.unit else (1 : K))
    simp only [Fintype.sum_unique, mul_one, one_mul, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    exact Fintype.sum_unique (f := fun b : PUnit ↦ ξ b)
  simpa [rawLogPrice, φ.property.2.1] using rawLogPrice_mono φ zero_le_one h

/-- On an old class the contraction price recovers the prescribed spectral evaluation. -/
@[simp] theorem classContractionPrice_embedOldProduct (x : NonzeroProduct.{v} I K) :
    classContractionPrice φ (classOfProduct (embedOldProduct x)) = logPoint φ x := by
  simpa [show classOfProduct (0 : NonzeroProduct.{v} (Option I) K) = 1 from rfl] using
    classContractionPrice_embedOldProduct_add φ x 0

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionGenerator.lean
section

/-! # Factoring the two wires incident to a new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor

variable {I : Type*} (K : Type*) [Field K]

private abbrev wireFiber (a : I) (s : Option I) :=
  {j : Fin 2 // ![none, some a] j = s}

private theorem wireFiber_ext (a : I) (s : Option I) (u v : wireFiber a s) : u = v := by
  apply Subtype.ext
  have h := u.property.trans v.property.symm
  rcases u with ⟨u, _⟩
  rcases v with ⟨v, _⟩
  fin_cases u <;> fin_cases v <;> simp_all

private theorem wireFiber_eq {a i : I} (j : wireFiber a (some i)) : i = a := by
  obtain ⟨j, h⟩ := j
  fin_cases j <;> simp_all

private def newLegEquiv (a : I) (A : Type) (s : Option I) :
    Option.rec A (fun i ↦ i = a → A) s ≃ (wireFiber a s → A) :=
  match s with
  | none =>
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f ⟨0, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }
  | some i =>
    { toFun := fun f j ↦ f (wireFiber_eq j)
      invFun := fun g hi ↦ g ⟨1, by subst i; rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }

private theorem twoDiagonal_coeff (A : Type) [Fintype A] (x : Fin 2 → A) :
    (Raw.diagonal (Fin 2) K A).coeff x = if x 0 = x 1 then 1 else 0 := by
  rw [Raw.diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

/-- Pairing the labels at the common new party and at each old party gives
the product of the independently grouped endpoint wires. -/
theorem ofRaw_newStar [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    ofRaw (Raw.newStar K a b A B) =
      ofRaw ((Raw.diagonal (Fin 2) K A).group ![none, some a]) *
      ofRaw ((Raw.diagonal (Fin 2) K B).group ![none, some b]) := by
  let W (i : I) (D : Type) [Fintype D] := (Raw.diagonal (Fin 2) K D).group ![none, some i]
  let e (s : Option I) : (Raw.newStar K a b A B).Leg s ≃ ((W a A).mul (W b B)).Leg s :=
    match s with
    | none => (newLegEquiv a A none).prodCongr (newLegEquiv b B none)
    | some i => (newLegEquiv a A (some i)).prodCongr (newLegEquiv b B (some i))
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let u (j : Fin 2) : A := (e (![none, some a] j) (x _)).1 ⟨j, rfl⟩
  let v (j : Fin 2) : B := (e (![none, some b] j) (x _)).2 ⟨j, rfl⟩
  change _ = (Raw.diagonal (Fin 2) K A).coeff u * (Raw.diagonal (Fin 2) K B).coeff v
  rw [twoDiagonal_coeff K A u, twoDiagonal_coeff K B v]
  rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
