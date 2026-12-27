-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.AffinePatch
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
import OAI.LinearAlgebra.SpectralBooks.IncrementLimit
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import Mathlib.Data.Fin.VecNotation

-- OAI/LinearAlgebra/SpectralBooks/TensorRestrictionSpecialize.lean
section

/-! # Finite fields of definition of tensor restrictions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I F L : Type*} [Fintype I] [Field F] [Field L] [Algebra F L]

/-- The matrices witnessing a tensor restriction over a field extension can be
chosen over a finite extension inside the algebraic closure of the ground field. -/
theorem exists_finite_restriction_of_mapScalars {X Y : Raw.{v} I F}
    (h : (X.mapScalars (algebraMap F L)).Restricts (Y.mapScalars (algebraMap F L))) :
    ∃ S : IntermediateField F (AlgebraicClosure F), FiniteDimensional F S ∧
      (X.mapScalars (algebraMap F S)).Restricts (Y.mapScalars (algebraMap F S)) := by
  classical
  obtain ⟨M, hM⟩ := h
  let V := Σ i, X.Leg i × Y.Leg i
  let a : V → L := fun ⟨i, x, y⟩ => M i x y
  obtain ⟨b, hb⟩ := exists_specialization (F := F) (AlgebraicClosure F) a
  let S := IntermediateField.adjoin F (Set.range b)
  refine ⟨S, IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral), ?_⟩
  let B (v : V) : S := ⟨b v, IntermediateField.subset_adjoin F _ ⟨v, rfl⟩⟩
  refine ⟨fun i x y => B ⟨i, x, y⟩, fun x => ?_⟩
  let p : MvPolynomial V F := MvPolynomial.C (X.coeff x) -
    ∑ y, MvPolynomial.C (Y.coeff y) * ∏ i, MvPolynomial.X ⟨i, x i, y i⟩
  have hp : MvPolynomial.aeval a p = 0 := by
    simp [p, a, sub_eq_zero]
    exact hM x
  apply Subtype.ext
  have hx := hb p hp
  simp [p, sub_eq_zero] at hx
  simp [B, Raw.mapScalars]
  exact hx

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TensorRestrictionDescent.lean
section

/-! # Spectral comparisons of ground tensors after any scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

universe v
variable {I K L : Type*} [Fintype I] [Nonempty I] [Field K] [Field L] [Algebra K L]

/-- Every ground spectral point is monotone for comparisons of ground tensors
proved over any extension field. The finitely many defining equations specialize
to an algebraic closure and then descend, up to a fixed factor, to the ground
field on all powers. -/
theorem spectral_le_of_baseChange
    (φ : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·))
    {X Y : TensorClass.{v} I K}
    (h : mapScalars (algebraMap K L) X ≤ mapScalars (algebraMap K L) Y) :
    φ.val X ≤ φ.val Y := by
  induction X using Quotient.inductionOn with | _ X
  induction Y using Quotient.inductionOn with | _ Y
  obtain ⟨S, hS, hxy⟩ := Raw.exists_finite_restriction_of_mapScalars (X := X) (Y := Y) h
  exact spectral_le_of_finite_baseChange (L := S) φ hxy

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectrumExtension.lean
section

/-! # Extending spectral evaluations

A point missing from a compact family of semiring homomorphisms can be
separated from that family by finitely many strict comparisons. Their
amplified sum contradicts strict comparison in the target semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal
open Set

section

private theorem exists_finite_opposition {S E : Type*} [Semiring S]
    [TopologicalSpace E] [CompactSpace E] (f : S →+* ℝ≥0) (g : E → S →+* ℝ≥0)
    (hcont : ∀ s, Continuous (fun e ↦ g e s))
    (hne : ∀ e, f ≠ g e) :
    ∃ (J : Finset E) (A B : J → S), (∀ j, f (A j) < f (B j)) ∧
      (∀ e j, 0 < g e (B j)) ∧ ∀ e, ∃ j, g e (B j) < g e (A j) := by
  classical
  choose a b hf hg hpos using fun e ↦ exists_opposing_evaluations f (g e) (hne e)
  let U (e : E) := {q : E | g q (b e) < g q (a e)}
  have hopen (e : E) : IsOpen (U e) := isOpen_lt (hcont _) (hcont _)
  have hcover : (univ : Set E) ⊆ ⋃ e, U e :=
    fun e _ ↦ mem_iUnion.mpr ⟨e, hg e⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨J, fun j ↦ a j.val, fun j ↦ b j.val, fun j ↦ hf j.val,
    fun e j ↦ (hpos j.val (g e)).2, ?_⟩
  intro e
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ (mem_univ e))
  obtain ⟨hj, he⟩ := mem_iUnion.mp hj
  exact ⟨⟨j, hj⟩, he⟩

/-- A normalized source homomorphism which respects every order comparison
of its images extends provided the target spectrum is compact and gives
strict comparison of positive powers. -/
theorem exists_spectrum_extension {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Preorder T] (i : S →+* T) (f : S →+* ℝ≥0)
    (hmono : ∀ x y, i x ≤ i y → f x ≤ f y)
    (hcompact : IsCompact (normalizedSpectrum ((· ≤ ·) : T → T → Prop)))
    (hcompare : ∀ (x y : T), x ≠ 0 → y ≠ 0 →
      (∀ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), g.val x < g.val y) →
      ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n) :
    ∃ g : normalizedSpectrum ((· ≤ ·) : T → T → Prop), ∀ x, g.val (i x) = f x := by
  classical
  let E := normalizedSpectrum ((· ≤ ·) : T → T → Prop)
  let : CompactSpace E := isCompact_iff_compactSpace.mp hcompact
  let g (e : E) := (normalizedSpectrum.toRingHom e).comp i
  by_contra hnone
  have hne (e : E) : f ≠ g e := fun he ↦
    hnone ⟨e, fun x ↦ (DFunLike.congr_fun he x).symm⟩
  have hcont (x : S) : Continuous (fun e ↦ g e x) :=
    (continuous_apply (i x)).comp continuous_subtype_val
  obtain ⟨J, A, B, hf, hpos, hcover⟩ := exists_finite_opposition f g hcont hne
  obtain ⟨X, Y, hXY, hYX⟩ := exists_separating_pair_of_finite A B f (range g) hf
    (by rintro _ ⟨e, rfl⟩; exact hpos e) (by rintro _ ⟨e, rfl⟩; exact hcover e)
  exact hXY.not_ge (le_of_strict_restricted_spectral_comparison i f hmono hcompare Y X
    (fun e ↦ hYX (g e) ⟨e, rfl⟩))

namespace SiteTensor

universe v
variable {I F K : Type*} [Fintype I] [Nonempty I] [Field F] [Field K] [Algebra F K]

/-- Simultaneously extend a ground spectral point across any field extension. -/
theorem exists_spectrum_mapScalars
    (f : normalizedSpectrum (S := TensorClass.{v} I F) (· ≤ ·)) :
    ∃ g : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·),
      ∀ x, g.val (mapScalars (algebraMap F K) x) = f.val x :=
  exists_spectrum_extension (mapScalars (algebraMap F K)) (normalizedSpectrum.toRingHom f)
    (fun _ _ h ↦ spectral_le_of_baseChange f h) isCompact_spectrum (strictSpectralComparison I K)

/-- Scalar extension preserves the exact set of possible joint spectral values
on every family of tensors, including infinite families. -/
theorem range_joint_spectrum_mapScalars {ι : Type*} (x : ι → TensorClass.{v} I F) :
    range (fun g : normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·) ↦
      fun j ↦ g.val (mapScalars (algebraMap F K) (x j))) =
    range (fun f : normalizedSpectrum (S := TensorClass.{v} I F) (· ≤ ·) ↦
      fun j ↦ f.val (x j)) := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨pullbackSpectrum (algebraMap F K) g, rfl⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := exists_spectrum_mapScalars (K := K) f
    exact ⟨g, funext (fun j ↦ hg (x j))⟩

end SiteTensor
end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CopyLabelGroundField.lean
section

/-! # The copying inequality over arbitrary ground fields

Extend a ground spectral point to the algebraic closure with the same values on
all extended tensors. The old coefficients, appended label, and placed diagonals
commute with extension, so the inequality over the infinite closure descends.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

noncomputable section
open scoped Classical

variable {I : Type} {K : Type*} [Field K]

private theorem mapScalars_appendLabel {L : Type*} [Field L] (f : K →+* L)
    (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D] (label : (∀ i, T.Leg i) → D) :
    (T.appendLabel s D label).mapScalars f = (T.mapScalars f).appendLabel s D label := by
  unfold Raw.appendLabel Raw.mapScalars
  congr 1
  funext x
  dsimp only
  rw [apply_ite f, map_zero]

/-- Grouped diagonal tensors commute with scalar extension, including placements
with repeated sites. -/
theorem Raw.mapScalars_group_diagonal {L : Type*} [Field L] (f : K →+* L)
    {H : Type} [Fintype H] (σ : H → I) (D : Type) [Fintype D] :
    ((Raw.diagonal H K D).group σ).mapScalars f = (Raw.diagonal H L D).group σ := by
  unfold Raw.group Raw.diagonal Raw.mapScalars
  congr 1
  funext x
  dsimp only
  simp only [map_sum, apply_ite f, map_one, map_zero]
  apply Finset.sum_congr rfl
  intro d _
  split <;> rfl

variable [Fintype I] [Nonempty I]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

/-- For every field, a label shared by the first two marked slots can be copied
to the third slot at the difference of the corresponding diagonal and wire
prices per label bit. -/
theorem rawLogPrice_copy (c : ℝ) (hc : 0 ≤ c) (T : Raw.{0} I K) (σ : Fin 3 → I)
    {q : ℕ} (hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun x => hA (x (σ 0)))) ≤
      rawLogPrice φ c T + (rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) -
        rawWireDistance φ c (σ 0) (σ 1)) * Real.logb 2 q := by
  by_cases hT : T.coeff = 0
  · have hz := not_congr (Raw.appendLabel_nonzero_iff T (σ 2) (Fin q) (fun x => hA (x (σ 0))))
    rw [rawLogPrice_zero φ c _ (not_ne_iff.mp (hz.mpr (not_ne_iff.mpr hT))),
      rawLogPrice_zero φ c _ hT, zero_add]
    exact mul_nonneg (sub_nonneg.mpr (rawWireDistance_le_group_diagonal φ hc σ 0 1))
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast hq))
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  obtain ⟨ψ, hψ⟩ := exists_spectrum_mapScalars (K := L) φ
  have price (X : Raw.{0} I K) : rawLogPrice ψ c (X.mapScalars f) = rawLogPrice φ c X :=
    congrArg (fun z : NNReal => c * Real.logb 2 (z : ℝ)) (hψ (ofRaw X))
  have hnonzero : (T.mapScalars f).coeff ≠ 0 := by
    intro hz
    apply hT
    funext x
    exact f.injective ((congrFun hz x).trans f.map_zero.symm)
  have hm (x : ∀ i, T.Leg i) (hx : (T.mapScalars f).coeff x ≠ 0) :
      hA (x (σ 0)) = hB (x (σ 1)) :=
    hmatch x (fun h => hx ((congrArg f h).trans f.map_zero))
  have h := rawLogPrice_copy_infinite ψ c hc (T.mapScalars f) σ hq hA hB hm hnonzero
  unfold rawWireDistance at h ⊢
  rw [← price (T.appendLabel _ _ _), ← price T,
    ← price ((Raw.diagonal (Fin 3) K (Fin 2)).group σ),
    ← price ((Raw.diagonal (Fin 2) K (Fin 2)).group ![σ 0, σ 1]),
    Raw.mapScalars_group_diagonal, Raw.mapScalars_group_diagonal, mapScalars_appendLabel]
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlacedLabelCopy.lean
section

/-! # Cost of copying a label at a spectral placement

This is the common-label copying lemma used for planar networks (CD, Lemma
`opposite-copy`). The placement can contain collisions. The price of the
three-site diagonal supplies the copy and the independent returned wire
subtracts its distance from that cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

noncomputable section
variable {I : Type} [Fintype I] {X K : Type*} [MetricSpace X] [Field K]

/-- If a tensor carries the same label at the first two sites on its support,
the price increase of copying it to the third site is bounded by the
diagonal increment times the logarithm of the label size. -/
theorem copyLabel_price_le (P : SpectralPlacementPrices K X) (T : Raw.{0} I K) (x : I → X)
    (σ : Fin 3 → I) {q : ℕ} (hq : 0 < q)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hm : ∀ z, T.coeff z ≠ 0 → hA (z (σ 0)) = hB (z (σ 1))) :
    P.price (T.appendLabel (σ 2) (Fin q) (fun z => hA (z (σ 0)))) x ≤ P.price T x +
      (P.price (Raw.diagonal (Fin 3) K (Fin 2)) (x ∘ σ) -
        dist (x (σ 0)) (x (σ 1))) * Real.logb 2 q := by
  let : Nonempty I := ⟨σ 0⟩
  let w : Fin 2 → I := ![σ 0, σ 1]
  have hw : dist (x (σ 0)) (x (σ 1)) = P.price (Raw.diagonal (Fin 2) K (Fin 2)) (x ∘ w) :=
    (P.wire (x ∘ w)).symm
  rw [hw]
  rcases P.zero_or_common_group_price x with h | ⟨φ, c, hc, h⟩
  · have hz (Z : Raw.{0} I K) : P.price Z x = 0 := h Z id
    simp only [hz, h, sub_self, zero_mul, add_zero, le_refl]
  · have hprice (Z : Raw.{0} I K) : P.price Z x = rawLogPrice φ c Z := by
      have he := congrArg (fun a : TensorClass I K => c * Real.logb 2 (φ.val a : ℝ))
        (ofRaw_eq_iff.mpr Z.group_id_equivalent)
      exact (h Z id).trans he
    rw [hprice, hprice, h, h]
    exact rawLogPrice_copy φ c hc.le T σ hq hA hB hm

end
end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteRankFunctional.lean
section

/-! # Evaluating three-site tensors at a finite-site spectral point

The site-indexed coefficient convention and the curried convention used by
matrix multiplication describe the same three-index arrays. In particular,
their products, diagonals, and three local restricting maps agree after
relabeling coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal
noncomputable section

private def tuple {A : Fin 3 → Type*} (x : A 0) (y : A 1) (z : A 2) : ∀ i, A i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i => i.elim0)))

private def coords (A : Fin 3 → Type*) : (∀ i, A i) ≃ A 0 × A 1 × A 2 :=
  (Fin.consEquiv A).symm.trans ((Equiv.refl _).prodCongr (piFinTwoEquiv _))

variable {F : Type*} [CommSemiring F] {X Y Z U V W : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

/-- Regard a matrix-multiplication coefficient array as a tensor on three sites. -/
def ofThree (T : Tensor F X Y Z) : Raw (Fin 3) F where
  Leg := ![X, Y, Z]
  finiteLeg := tuple (inferInstanceAs (Fintype X)) (inferInstanceAs (Fintype Y)) (inferInstanceAs (Fintype Z))
  coeff := fun x => T (x 0) (x 1) (x 2)

/-- Local restriction agrees in the curried and site-indexed conventions. -/
theorem ofThree_restrict (T : Tensor F X Y Z) (A : U → X → F) (B : V → Y → F) (C : W → Z → F) :
    (ofThree (Tensor.restrict A B C T)).Restricts (ofThree T) := by
  let : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i = j)
  let M : ∀ i, (ofThree (Tensor.restrict A B C T)).Leg i → (ofThree T).Leg i → F := tuple A B C
  refine ⟨M, fun p => ?_⟩
  change (∑ x, ∑ y, ∑ z, A (p 0) x * B (p 1) y * C (p 2) z * T x y z) =
    ∑ q : (i : Fin 3) → (ofThree T).Leg i, T (q 0) (q 1) (q 2) * ∏ i, M i (p i) (q i)
  let e := coords (ofThree T).Leg
  calc
    _ = ∑ q : X × Y × Z, A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2 * T q.1 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv e.symm
      intro q
      simp only [Fin.prod_univ_three]
      change A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2 * T q.1 q.2.1 q.2.2 =
        T q.1 q.2.1 q.2.2 * (A (p 0) q.1 * B (p 1) q.2.1 * C (p 2) q.2.2)
      ac_rfl

/-- The grouped tensor product in both coordinate conventions pairs the same three indices. -/
theorem ofThree_product (T : Tensor F X Y Z) (S : Tensor F U V W) :
    (ofThree (Tensor.product T S)).Equivalent ((ofThree T).mul (ofThree S)) := by
  let e : ∀ i, (ofThree (Tensor.product T S)).Leg i ≃ ((ofThree T).mul (ofThree S)).Leg i :=
    tuple (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Raw.reindex_equivalent e
  intro p
  rfl

private theorem diagonal_eq_sum {α : Type} [Fintype α] [DecidableEq α] (q : Fin 3 → α) :
    (if q 0 = q 1 ∧ q 0 = q 2 then (1 : F) else 0) =
      ∑ a : α, @ite F (q = fun _ => a) (Classical.propDecidable _) 1 0 := by
  have eq (a : α) : q = (fun _ => a) ↔ q 0 = a ∧ q 1 = a ∧ q 2 = a := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp_rw [eq]
  rw [Finset.sum_eq_single (q 0)]
  · simp [eq_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The full diagonal in the rank model is the common-label site diagonal. -/
theorem ofThree_diagonal (α : Type) [Fintype α] [DecidableEq α] :
    (ofThree (Tensor.diagonal (K := F) α)).Equivalent (Raw.diagonal (Fin 3) F α) := by
  let e : ∀ i, (ofThree (Tensor.diagonal (K := F) α)).Leg i ≃ α :=
    tuple (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
  apply Raw.reindex_equivalent e
  intro x
  exact diagonal_eq_sum (F := F) (fun i => e i (x i))

/-- Evaluation at a normalized three-site spectral point gives the multiplicative,
restriction-monotone functional used for the rectangular rank bounds. -/
def rankFunctionalOfSpectrum {K : Type*} [Field K]
    (f : normalizedSpectrum (fun x y : TensorClass.{0} (Fin 3) K => x ≤ y)) : RankFunctional K where
  value T := f.1 (ofRaw (ofThree T))
  diagonal r := by
    rw [ofRaw_eq_iff.mpr (ofThree_diagonal (F := K) (Fin r)), ofRaw_diagonal_fin_eq_natCast]
    exact map_natCast (normalizedSpectrum.toRingHom f) r
  product T S := by
    rw [ofRaw_eq_iff.mpr (ofThree_product T S), ofRaw_mul]
    exact f.2.2.2.2.1 _ _
  restrict_le T A B C := f.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (ofThree_restrict T A B C))

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteWireClasses.lean
section

/-! # Three-site wire classes as partial diagonals -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical

private def occupiedLeg {α : Type} {p : Prop} (h : p) : α ≃ (p → α) where
  toFun a _ := a
  invFun f := f h
  left_inv _ := rfl
  right_inv _ := rfl

private def emptyLeg {α : Type} {p : Prop} (h : ¬ p) : Unit ≃ (p → α) where
  toFun _ hp := (h hp).elim
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := funext fun hp ↦ (h hp).elim

private def threeLegs {A : Fin 3 → Type*} (x : A 0) (y : A 1) (z : A 2) : ∀ i, A i :=
  Fin.cons x (Fin.cons y (Fin.cons z (fun i ↦ i.elim0)))

variable (F : Type*) [Field F]

private theorem coeff_pair {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]
    (i j : I) (x : ∀ k, MaskLeg {i, j} α k) :
    (Raw.maskDiagonal F {i, j} α).coeff x =
      if x i (by simp) = x j (by simp) then 1 else 0 := by
  classical
  rw [Raw.maskDiagonal_coeff_at (K := F) {i, j} (Finset.mem_insert_self _ _) x]
  congr 1
  apply propext
  constructor
  · intro h
    exact (h j (by simp)).symm
  · intro h k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rfl
    · obtain rfl := Finset.mem_singleton.mp hk
      exact h.symm

/-- The first two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire12 (n : ℕ) :
    ofRaw (ofThree (wire12 F n)) = ofRaw (Raw.maskDiagonal F ({0, 1} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {0, 1}
  let e : ∀ i, (ofThree (wire12 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (occupiedLeg (by decide)) (emptyLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (0 : Fin 3) 1 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire12]
  split_ifs <;> first | rfl | contradiction

/-- The last two factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire23 (n : ℕ) :
    ofRaw (ofThree (wire23 F n)) = ofRaw (Raw.maskDiagonal F ({1, 2} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {1, 2}
  let e : ∀ i, (ofThree (wire23 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (emptyLeg (by decide)) (occupiedLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (1 : Fin 3) 2 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire23]
  split_ifs <;> first | rfl | contradiction

/-- The third and first factors of the curried wire carry its common label. -/
theorem ofRaw_ofThree_wire31 (n : ℕ) :
    ofRaw (ofThree (wire31 F n)) = ofRaw (Raw.maskDiagonal F ({2, 0} : Finset (Fin 3)) (Fin n)) := by
  let S : Finset (Fin 3) := {2, 0}
  let e : ∀ i, (ofThree (wire31 F n)).Leg i ≃ MaskLeg S (Fin n) i :=
    threeLegs (occupiedLeg (by decide)) (emptyLeg (by decide)) (occupiedLeg (by decide))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (coeff_pair F (2 : Fin 3) 0 (fun i ↦ e i (x i))).symm
  simp only [ofThree, wire31]
  split_ifs <;> first | rfl | contradiction

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WireEvaluation.lean
section

/-! # The price of each matrix multiplication wire

A normalized spectral evaluation on three sites gives a monotone multiplicative
function of the dimension on each of the three wires. Hence its logarithmic
wire price is its binary wire price times the logarithm of the dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped NNReal
namespace RankFunctional

variable {F : Type*} [Field F] (φ : RankFunctional F)

/-- The normalized values of the three wires in cyclic order. -/
def wireValue (e : Fin 3) (n : ℕ) : ℝ≥0 :=
  ![φ.value (wire12 F n), φ.value (wire23 F n), φ.value (wire31 F n)] e

theorem wireValue_mono (e : Fin 3) : Monotone (φ.wireValue e) := by
  intro m n h
  let f := Fin.castLE h
  have hf : Function.Injective f := Fin.castLE_injective h
  fin_cases e
  · have hp : Tensor.pullback f f id (wire12 F n) = wire12 F m := by
      funext i j k
      simp [Tensor.pullback, wire12, hf.eq_iff]
    change φ.value (wire12 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _
  · have hp : Tensor.pullback id f f (wire23 F n) = wire23 F m := by
      funext i j k
      simp [Tensor.pullback, wire23, hf.eq_iff]
    change φ.value (wire23 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _
  · have hp : Tensor.pullback f id f (wire31 F n) = wire31 F m := by
      funext i j k
      simp [Tensor.pullback, wire31, hf.eq_iff]
    change φ.value (wire31 F m) ≤ _
    rw [← hp]
    exact φ.pullback_le _ _ _ _

theorem wireValue_one (e : Fin 3) : φ.wireValue e 1 = 1 := by
  let f : Unit ≃ Fin 1 := Equiv.ofUnique _ _
  let D := Tensor.diagonal (K := F) (Fin 1)
  fin_cases e
  · have hp : Tensor.pullback (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) f D = wire12 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire12, D, Tensor.diagonal]
      grind
    change φ.value (wire12 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]
  · have hp : Tensor.pullback f (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) D = wire23 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire23, D, Tensor.diagonal]
      grind
    change φ.value (wire23 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]
  · have hp : Tensor.pullback (Equiv.refl (Fin 1)) f (Equiv.refl (Fin 1)) D = wire31 F 1 := by
      funext i j k
      have heq : ∀ u v : Fin 1, u = v := fun _ _ => Subsingleton.elim _ _
      simp [Tensor.pullback, wire31, D, Tensor.diagonal]
      grind
    change φ.value (wire31 F 1) = 1
    rw [← hp, φ.pullback_equiv, φ.diagonal, Nat.cast_one]

theorem wireValue_mul (e : Fin 3) (m n : ℕ) :
    φ.wireValue e (m * n) = φ.wireValue e m * φ.wireValue e n := by
  let f : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let u : Unit × Unit ≃ Unit := Equiv.prodUnique Unit Unit
  fin_cases e
  · have hp : Tensor.pullback f f u (wire12 F (m * n)) =
        Tensor.product (wire12 F m) (wire12 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire12, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire12 F (m * n)) = φ.value (wire12 F m) * φ.value (wire12 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]
  · have hp : Tensor.pullback u f f (wire23 F (m * n)) =
        Tensor.product (wire23 F m) (wire23 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire23, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire23 F (m * n)) = φ.value (wire23 F m) * φ.value (wire23 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]
  · have hp : Tensor.pullback f u f (wire31 F (m * n)) =
        Tensor.product (wire31 F m) (wire31 F n) := by
      funext i j k
      simp [Tensor.pullback, Tensor.product, wire31, Prod.ext_iff, ite_and, mul_ite]
      grind
    change φ.value (wire31 F (m * n)) = φ.value (wire31 F m) * φ.value (wire31 F n)
    rw [← φ.product, ← hp, φ.pullback_equiv]

/-- The value of a wire of arbitrary positive order is determined by its
binary value at the same placement. -/
theorem wireValue_eq_rpow (e : Fin 3) {n : ℕ} (hn : 0 < n) :
    (φ.wireValue e n : ℝ) = (n : ℝ) ^ Real.logb 2 (φ.wireValue e 2) := by
  exact dimension_value_eq_rpow (v := fun q => (φ.wireValue e q : ℝ))
    (fun _ _ hij => by exact_mod_cast φ.wireValue_mono e hij)
    (by simp [φ.wireValue_one]) (fun m q => by simp [φ.wireValue_mul]) hn

/-- Formula for the logarithmic price of a wire on any of the three edges. -/
theorem logb_wireValue (e : Fin 3) {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (φ.wireValue e n) = Real.logb 2 (φ.wireValue e 2) * Real.logb 2 n := by
  rw [φ.wireValue_eq_rpow e hn, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

end RankFunctional

end

end SpectralBooks
end LinearAlgebra
end OAI

end
