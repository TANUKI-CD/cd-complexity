-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.FlatteningBlockRank
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import OAI.Computability.VPVNP.SpectralRealizable
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

-- OAI/Computability/VPVNP/GrassmannCompactness.lean
section

/-!
# Uniformity of the strict Grassmann inequality

The last paragraph of Lemma 5.3 in *VP and VNP differ over every field*
passes from rigidity of an extremal marked configuration to a strict uniform
bound. The relevant topology is the product topology on real arrays. Restricting
to a specified set of marks and taking square roots are continuous, so a cube
in a limiting squared-distance array violates uniform cube exclusion for the
original distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open Set

variable {κ V J : Type*} (X : κ → Type*) [∀ k, PseudoMetricSpace (X k)]

/-- The rescaled marked distances whose closure defines uniform exclusion. -/
def markedDistances (V : Type*) : Set (V → V → ℝ) :=
  {D | ∃ (k : κ) (s : ℝ), 0 < s ∧ ∃ x : V → X k, D = fun i j => s * dist (x i) (x j)}

/-- Rescaled squared distances. The parameter is the square of the distance scale. -/
def markedSquares (V : Type*) : Set (V → V → ℝ) :=
  {D | ∃ (k : κ) (s : ℝ), 0 < s ∧ ∃ x : V → X k, D = fun i j => s * dist (x i) (x j) ^ 2}

theorem smul_mem_markedSquares {D : V → V → ℝ} (hD : D ∈ markedSquares X V)
    {t : ℝ} (ht : 0 < t) : t • D ∈ markedSquares X V := by
  obtain ⟨k, s, hs, x, rfl⟩ := hD
  refine ⟨k, t * s, mul_pos ht hs, x, ?_⟩
  ext i j
  exact (mul_assoc _ _ _).symm

/-- Restricting a limiting squared-distance array to marked vertices yields
an ordinary distance array in the closure for those marks. -/
theorem restrict_sqrt_mem_closure_markedDistances {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) (e : J → V) :
    (fun i j => Real.sqrt (D (e i) (e j))) ∈ closure (markedDistances X J) := by
  let f := fun (A : V → V → ℝ) (i j : J) => Real.sqrt (A (e i) (e j))
  have hf : MapsTo f (markedSquares X V) (markedDistances X J) := by
    rintro _ ⟨k, s, hs, x, rfl⟩
    refine ⟨k, Real.sqrt s, Real.sqrt_pos.mpr hs, x ∘ e, ?_⟩
    ext i j
    simp [f, Real.sqrt_mul hs.le, Real.sqrt_sq dist_nonneg]
  have hc : Continuous f := by dsimp [f]; fun_prop
  exact hf.closure hc hD

/-- Uniform exclusion prevents a prescribed ordinary distance array from
appearing on any set of marks in a limiting squared-distance array. -/
theorem excluded_of_mem_closure_markedSquares {Q : J → J → ℝ}
    (hQ : Q ∉ closure (markedDistances X J)) {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) :
    ¬ ∃ e : J → V, ∀ i j, Real.sqrt (D (e i) (e j)) = Q i j := by
  rintro ⟨e, he⟩
  exact hQ ((funext fun i => funext (he i)) ▸ restrict_sqrt_mem_closure_markedDistances X hD e)

/-- On bounded normalizations of marked squared distances, a strict bound at
every point of the closure yields a common positive improvement. The case of
zero normalizing energy is handled by the non-strict homogeneous bound. -/
theorem uniform_gap_of_normalized_strict
    (adj comp : (V → V → ℝ) → ℝ) (m K : ℝ) (ha : Continuous adj) (hc : Continuous comp)
    (ha_scale : ∀ (s : ℝ) D, adj (s • D) = s * adj D)
    (hc_scale : ∀ (s : ℝ) D, comp (s • D) = s * comp D)
    (ha_nonneg : ∀ D ∈ markedSquares X V, 0 ≤ adj D)
    (hzero : ∀ D ∈ markedSquares X V, adj D = 0 → comp D ≤ 0)
    (hbounded : ∀ D ∈ markedSquares X V, adj D = 1 → ∀ i j, D i j ≤ K)
    (hstrict : ∀ D ∈ closure (markedSquares X V), adj D = 1 → comp D < m) :
    ∃ η > 0, ∀ D ∈ markedSquares X V, comp D ≤ (m - η) * adj D := by
  let S := markedSquares X V ∩ {D | adj D = 1}
  let box : Set (V → V → ℝ) := Icc 0 (fun _ _ => K)
  have hbox : IsCompact box := isCompact_Icc
  have hsub : S ⊆ box := by
    rintro D ⟨hD, hA⟩
    refine ⟨?_, hbounded D hD hA⟩
    obtain ⟨k, s, hs, x, rfl⟩ := hD
    exact fun i j => mul_nonneg hs.le (sq_nonneg _)
  have hcompact : IsCompact (closure S) :=
    hbox.of_isClosed_subset isClosed_closure (closure_minimal hsub hbox.isClosed)
  have hadj : closure S ⊆ {D | adj D = 1} :=
    closure_minimal inter_subset_right (isClosed_eq ha continuous_const)
  have hsrc : closure S ⊆ closure (markedSquares X V) := closure_mono inter_subset_left
  have hlt (D) (hD : D ∈ closure S) : comp D < m := hstrict D (hsrc hD) (hadj hD)
  obtain ⟨c, hcm, hbound⟩ : ∃ c : ℝ, c < m ∧ ∀ D ∈ closure S, comp D ≤ c :=
    hcompact.exists_forall_le' (α := ℝᵒᵈ) hc.continuousOn hlt
  refine ⟨m - c, sub_pos.mpr hcm, ?_⟩
  intro D hD
  rw [sub_sub_cancel]
  rcases (ha_nonneg D hD).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hzero D hD h.symm
  · let t := (adj D)⁻¹
    have ht : 0 < t := inv_pos.mpr h
    have hnorm : adj (t • D) = 1 := by rw [ha_scale]; exact inv_mul_cancel₀ h.ne'
    have hnormS : t • D ∈ S := ⟨smul_mem_markedSquares X hD ht, hnorm⟩
    have hcomp := hbound _ (subset_closure hnormS)
    rw [hc_scale] at hcomp
    calc
      comp D = (t * comp D) * adj D := by dsimp [t]; field_simp
      _ ≤ c * adj D := mul_le_mul_of_nonneg_right hcomp h.le

/-- Every limiting marked array retains the four-point inequality and its
opposite-side equality case, even when the target spaces vary. -/
theorem quadBounds_of_mem_closure_markedSquares
    (hcat : ∀ k, SpectralGeometry.HasCATZeroSegments (X k)) {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) : QuadBounds D := by
  apply quadBounds_of_mem_catZeroArrays
  apply closure_minimal (t := catZeroArrays V) _ (isClosed_catZeroArrays V) hD
  rintro _ ⟨k, s, hs, x, rfl⟩
  exact scaledDistSq_mem_catZeroArrays (hcat k) x hs.le

/-- The compactness implication in Lemma 5.3 for the actual binary Grassmannian.
The inputs from the Grassmann combinatorics are the non-strict bounds on the
pair means and rigidity at equality. Uniform exclusion concerns the ordinary
distance array of the cube, while rigidity yields its squared distances. -/
theorem strict_grassmann_bound_of_rigidity (m : ℕ) (Q : J → J → ℝ)
    (hcat : ∀ k, SpectralGeometry.HasCATZeroSegments (X k))
    (hexclude : (fun i j => Real.sqrt (Q i j)) ∉ closure (markedDistances X J))
    (hB : ∀ D : Plane m → Plane m → ℝ, QuadBounds D →
      ∀ r ≤ m, mean D r ≤ (r : ℝ) * mean D 1)
    (hrigid : ∀ D : Plane m → Plane m → ℝ, QuadBounds D →
      mean D 1 = 1 → mean D m = (m : ℝ) → ∃ e : J → Plane m, ∀ i j, D (e i) (e j) = Q i j) :
    ∃ η > 0, ∀ (k : κ) (x : Plane m → X k),
      mean (fun i j => dist (x i) (x j) ^ 2) m ≤
        ((m : ℝ) - η) * mean (fun i j => dist (x i) (x j) ^ 2) 1 := by
  obtain ⟨K, hK⟩ := exists_coordinate_bound m
  have hquad {D : Plane m → Plane m → ℝ} (hD : D ∈ markedSquares X (Plane m)) :=
    quadBounds_of_mem_closure_markedSquares X hcat (subset_closure hD)
  have hstrict (D : Plane m → Plane m → ℝ) (hD : D ∈ closure (markedSquares X (Plane m)))
      (h1 : mean D 1 = 1) : mean D m < (m : ℝ) := by
    have hq := quadBounds_of_mem_closure_markedSquares X hcat hD
    have hm : mean D m ≤ (m : ℝ) := by simpa [h1] using hB D hq m le_rfl
    refine lt_of_le_of_ne hm (fun he => ?_)
    obtain ⟨e, he'⟩ := hrigid D hq h1 he
    exact excluded_of_mem_closure_markedSquares X hexclude hD
      ⟨e, fun i j => congrArg Real.sqrt (he' i j)⟩
  obtain ⟨η, hη, hgap⟩ := uniform_gap_of_normalized_strict X
    (fun D => mean D 1) (fun D => mean D m) m K (continuous_mean m 1) (continuous_mean m m)
    (fun s D => mean_smul D 1 s) (fun s D => mean_smul D m s)
    (fun _ hD => mean_nonneg (hquad hD).nonneg 1)
    (fun D hD hz => by simpa [hz] using hB D (hquad hD) m le_rfl)
    (fun D hD h1 => hK D (hquad hD).nonneg fun r hr => by simpa [h1] using hB D (hquad hD) r hr)
    hstrict
  refine ⟨η, hη, fun k x => hgap _ ⟨k, 1, one_pos, x, ?_⟩⟩
  simp

end Grassmann

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GeneratorProducts.lean
section

/-!
# Products of old and added generators in the exact extension proof

The monomials in Theorem 2.4 have arbitrarily many embedded old factors
and either one star generator or two split wires. Multiplicativity folds
all the old factors into one embedded product. The common-exponent
monomial retains both required wires with equal multiplicities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {A B ι E : Type*} [CommMonoid A] [CommMonoid B]

/-- Separate the finite product into its old factors and its added factors.
The two groups can have different, individually prescribed exponents. -/
theorem fold_generatorProduct (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (p : ι ⊕ E → ℕ) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ p i =
      φ (∏ j ∈ s.toLeft, old j ^ p (.inl j)) * ∏ j ∈ s.toRight, extra j ^ p (.inr j) := by
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Function.comp_apply, Sum.elim_inr, map_prod, map_pow]

/-- A monomial of finite support contains every extra generator to its
prescribed power. Exponents outside its support contribute units. -/
theorem fold_generatorMonomial [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (d : (ι ⊕ E) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) extra i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) * ∏ j, extra j ^ d (.inr j) := by
  classical
  rw [Finsupp.prod, fold_generatorProduct]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  have h : d (.inr j) = 0 := Finsupp.notMem_support_iff.mp (fun h ↦ hj (Finset.mem_toRight.mpr h))
  simp [h]

/-- If all extra generators are required, each appears exactly `e` times
in the reference monomial. -/
theorem fold_generatorBalanced [Fintype E] (φ : A →* B) (old : ι → A) (extra : E → B)
    (s : Finset (ι ⊕ E)) (e : ℕ) (hs : ∀ j, Sum.inr j ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) extra i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * ∏ j, extra j ^ e := by
  have hall : s.toRight = Finset.univ :=
    Finset.eq_univ_of_forall (fun j ↦ Finset.mem_toRight.mpr (hs j))
  simpa only [hall] using fold_generatorProduct φ old extra s (fun _ ↦ e)

/-- One star generator in an arbitrary monomial. -/
theorem fold_starMonomial (φ : A →* B) (old : ι → A) (S : B) (d : (ι ⊕ Unit) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) (fun _ ↦ S) i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) * S ^ d (.inr ()) := by
  simpa only [Fintype.prod_unique] using fold_generatorMonomial φ old (fun _ ↦ S) d

/-- One required star generator in the reference monomial. -/
theorem fold_starBalanced (φ : A →* B) (old : ι → A) (S : B)
    (s : Finset (ι ⊕ Unit)) (e : ℕ) (hs : Sum.inr () ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) (fun _ ↦ S) i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * S ^ e := by
  simpa only [Fintype.prod_unique] using
    fold_generatorBalanced φ old (fun _ ↦ S) s e (fun _ ↦ hs)

/-- The two split-wire multiplicities in an arbitrary monomial. -/
theorem fold_splitMonomial (φ : A →* B) (old : ι → A) (wire : Bool → B)
    (d : (ι ⊕ Bool) →₀ ℕ) :
    d.prod (fun i n ↦ (Sum.elim (φ ∘ old) wire i) ^ n) =
      φ (∏ j ∈ d.support.toLeft, old j ^ d (.inl j)) *
        (wire false ^ d (.inr false) * wire true ^ d (.inr true)) := by
  rw [fold_generatorMonomial, Fintype.prod_bool, mul_comm (wire true ^ _)]

/-- The two required split wires occur with equal multiplicity in the
reference monomial, so its center can contract to the full identity. -/
theorem fold_splitBalanced (φ : A →* B) (old : ι → A) (wire : Bool → B)
    (s : Finset (ι ⊕ Bool)) (e : ℕ) (hs : ∀ j : Bool, Sum.inr j ∈ s) :
    ∏ i ∈ s, (Sum.elim (φ ∘ old) wire i) ^ e =
      φ (∏ j ∈ s.toLeft, old j ^ e) * (wire false ^ e * wire true ^ e) := by
  rw [fold_generatorBalanced φ old wire s e hs, Fintype.prod_bool, mul_comm (wire true ^ _)]

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralLocalizationRing.lean
section

/-!
# Additive group completion for the spectral localization

We pass from a commutative semiring to a ring by forming formal differences.
Multiplication extends by additivity in each variable, even when addition in
the original semiring is noncancellative.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The additive Grothendieck group of a semiring, equipped below with the induced ring structure. -/
def G (S : Type*) [CommSemiring S] := Algebra.GrothendieckAddGroup S
deriving AddCommGroup

variable {S : Type*} [CommSemiring S]

private abbrev incl : S →+ G S := Algebra.GrothendieckAddGroup.of

private theorem exists_sub_incl (z : G S) : ∃ a b : S, z = incl a - incl b := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).surj z
  exact ⟨a, b, eq_sub_iff_add_eq.mpr h⟩

private def lift {A : Type*} [AddCommGroup A] (f : S →+ A) : G S →+ A :=
  Algebra.GrothendieckAddGroup.lift f

private theorem lift_incl {A : Type*} [AddCommGroup A] (f : S →+ A) (x : S) :
    lift f (incl x) = f x :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) x

private def product : G S →+ G S →+ G S :=
  lift (lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl)).flip

private theorem product_incl (a b : S) : product (incl a) (incl b) = incl (a * b) := by
  unfold product
  rw [lift_incl]
  change lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl) (incl b) a = _
  rw [lift_incl]
  exact congrArg incl (mul_comm b a)

instance : CommRing (G S) where
  __ := (inferInstance : AddCommGroup (G S))
  mul := fun a b => product a b
  one := incl 1
  zero_mul a := DFunLike.congr_fun (map_zero product) a
  mul_zero a := map_zero (product a)
  left_distrib a b c := map_add (product a) b c
  right_distrib a b c := DFunLike.congr_fun (map_add product a b) c
  one_mul x := by
    change product (incl (1 : S)) x = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, product_incl, one_mul]
  mul_one x := by
    change product x (incl (1 : S)) = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_one]
  mul_comm x y := by
    change product x y = product y x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_comm a, mul_comm b]
    abel
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    obtain ⟨e, f, rfl⟩ := exists_sub_incl z
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_assoc]

/-- The canonical semiring homomorphism to the ring of differences. -/
def toG : S →+* G S where
  __ := incl
  map_one' := rfl
  map_mul' a b := (product_incl a b).symm

/-- Two generators agree exactly when adding a common semiring element makes them equal. -/
theorem toG_eq_iff (a b : S) : toG a = toG b ↔ ∃ w : S, a + w = b + w := by
  change AddLocalization.addMonoidOf ⊤ a = AddLocalization.addMonoidOf ⊤ b ↔ _
  rw [AddSubmonoid.LocalizationMap.eq_iff_exists]
  simp [add_comm a, add_comm b]

/-- Every element of the completion is a difference of two generators. -/
theorem exists_sub (z : G S) : ∃ a b : S, z = toG a - toG b := exists_sub_incl z

instance [Countable S] : Countable (G S) := by
  apply Function.Surjective.countable (f := fun p : S × S => toG p.1 - toG p.2)
  intro z
  obtain ⟨a, b, h⟩ := exists_sub z
  exact ⟨(a, b), h.symm⟩

end

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralSeparation.lean
section

/-!
# Separation by a rational-linear state

Appendix A.1 of *VP and VNP differ over every field* works with a rational cone
in the localized tensor algebra. For a vector `z` outside the cone, adjoining
`-z` preserves exclusion of the negative order unit. A positive extension from
the rational order-unit line to the whole space then has value at most zero at `z`.

The scalar coefficients of the linear maps are rational. Their values lie in
`ℝ`, where the supremum needed to choose a value in a new direction exists.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set Submodule

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Extend a positive rational-linear functional in one new direction. -/
theorem rational_extension_step (s : PointedCone ℚ E) (f : E →ₗ.[ℚ] ℝ)
    (nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (dense : ∀ y, ∃ x : f.domain, (x : E) + y ∈ s) (hdom : f.domain ≠ ⊤) :
    ∃ g, f < g ∧ ∀ x : g.domain, (x : E) ∈ s → 0 ≤ g x := by
  obtain ⟨y, _, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hdom)
  let lows : Set ℝ := {u | ∃ a : f.domain, (a : E) + y ∈ s ∧ u = -f a}
  have compat (a b : f.domain) (ha : (a : E) + y ∈ s) (hb : (b : E) - y ∈ s) :
      -f a ≤ f b := by
    have hab : ((a + b : f.domain) : E) ∈ s := by
      have h := s.add_mem ha hb
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero] at h
      exact h
    exact neg_le_iff_add_nonneg.mpr (by simpa only [f.map_add, add_comm] using nonneg _ hab)
  have upper (b : f.domain) (hb : (b : E) - y ∈ s) : f b ∈ upperBounds lows := by
    rintro _ ⟨a, ha, rfl⟩
    exact compat a b ha hb
  obtain ⟨b, hb⟩ := dense (-y)
  have bound : BddAbove lows := ⟨f b, upper b (by simpa only [sub_eq_add_neg] using hb)⟩
  obtain ⟨a, ha⟩ := dense y
  have inhabited : lows.Nonempty := ⟨-f a, a, ha, rfl⟩
  let c := sSup lows
  have lower_value (x : f.domain) (hx : (x : E) + y ∈ s) : 0 ≤ f x + c :=
    neg_le_iff_add_nonneg'.mp (le_csSup bound ⟨x, hx, rfl⟩)
  have upper_value (x : f.domain) (hx : (x : E) - y ∈ s) : 0 ≤ f x - c :=
    sub_nonneg.mpr (csSup_le inhabited (upper x hx))
  refine ⟨f.supSpanSingleton y c hy, lt_of_le_of_ne (f.left_le_sup _ _) ?_, ?_⟩
  · intro heq
    apply hy
    rw [heq, LinearPMap.domain_supSpanSingleton]
    exact mem_sup_right (mem_span_singleton_self _)
  · rintro ⟨z, hz⟩ hcone
    obtain ⟨x, hx, z', hz', rfl⟩ := mem_sup.mp hz
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz'
    change x + r • y ∈ s at hcone
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
    let u : f.domain := ⟨x, hx⟩
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · let t := -r
      have ht : 0 < t := neg_pos.mpr hr
      have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      have hnorm : ((t⁻¹ • u : f.domain) : E) - y ∈ s := by
        apply (s.smul_mem_iff ht).mp
        simpa only [Submodule.coe_smul, smul_sub, smul_smul, ht', one_smul, t, neg_smul,
          sub_neg_eq_add] using hcone
      have hval := smul_nonneg ht.le (upper_value (t⁻¹ • u) hnorm)
      simpa only [smul_sub, f.map_smul, RingHom.id_apply, smul_smul, ht', one_smul, t, neg_smul,
        sub_neg_eq_add] using hval
    · simpa only [zero_smul, add_zero] using
        (nonneg u (by simpa only [zero_smul, add_zero] using hcone))
    · have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      have hnorm : ((r⁻¹ • u : f.domain) : E) + y ∈ s := by
        apply (s.smul_mem_iff hr).mp
        simpa only [Submodule.coe_smul, smul_add, smul_smul, hr', one_smul] using hcone
      have hval := smul_nonneg hr.le (lower_value (r⁻¹ • u) hnorm)
      simpa only [smul_add, f.map_smul, RingHom.id_apply, smul_smul, hr', one_smul] using hval

/-- An increasing chain of positive partial functionals is positive on the union
of its domains. -/
private theorem chain_positive (P : PointedCone ℚ E) (c : Set (E →ₗ.[ℚ] ℝ))
    (hne : c.Nonempty) (hc : DirectedOn (· ≤ ·) c)
    (hpos : ∀ p ∈ c, ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x) :
    ∀ x : (LinearPMap.sSup c hc).domain, (x : E) ∈ P → 0 ≤ LinearPMap.sSup c hc x := by
  rintro ⟨x, hx⟩ hPx
  obtain ⟨p, hpc, hpx⟩ := (LinearPMap.mem_domain_sSup_iff hne hc).mp hx
  rw [LinearPMap.sSup_apply hc hpc ⟨x, hpx⟩]
  exact hpos p hpc ⟨x, hpx⟩ hPx

/-- A real-valued positive functional on a rational subspace extends whenever
the subspace contains a translate of every vector into the cone. -/
theorem rational_riesz_extension (P : PointedCone ℚ E) (p : E →ₗ.[ℚ] ℝ)
    (hp : ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x)
    (hdense : ∀ y : E, ∃ x : p.domain, (x : E) + y ∈ P) :
    ∃ f : E →ₗ[ℚ] ℝ, (∀ x : p.domain, f x = p x) ∧ ∀ x ∈ P, 0 ≤ f x := by
  let positive := {q : E →ₗ.[ℚ] ℝ | ∀ x : q.domain, (x : E) ∈ P → 0 ≤ q x}
  have hub : ∀ c ⊆ positive, IsChain (· ≤ ·) c → ∀ q ∈ c,
      ∃ b ∈ positive, ∀ r ∈ c, r ≤ b := by
    intro c hsub hchain q hqc
    refine ⟨LinearPMap.sSup c hchain.directedOn, ?_, fun _ hr => LinearPMap.le_sSup _ hr⟩
    exact chain_positive P c ⟨q, hqc⟩ hchain.directedOn fun _ hr => hsub hr
  obtain ⟨q, hpq, hq, hmax⟩ := zorn_le_nonempty₀ positive hub p hp
  have htop : q.domain = ⊤ := by
    by_contra hproper
    have hcofinal (y : E) : ∃ x : q.domain, (x : E) + y ∈ P := by
      obtain ⟨x, hx⟩ := hdense y
      exact ⟨⟨x, hpq.1 x.property⟩, hx⟩
    obtain ⟨r, hqr, hr⟩ := rational_extension_step P q hq hcofinal hproper
    exact hqr.not_ge (hmax hr hqr.le)
  let inc : E →ₗ[ℚ] q.domain := LinearMap.id.codRestrict q.domain (fun x => htop ▸ trivial)
  refine ⟨q.toFun.comp inc, ?_, ?_⟩
  · intro x
    exact (hpq.2 (y := inc (x : E)) rfl).symm
  · intro x hx
    exact hq (inc x) hx

/-- The cone obtained by adjoining the ray generated by `-z` to `P`. -/
def augmentCone (P : PointedCone ℚ E) (z : E) : PointedCone ℚ E :=
  P ⊔ PointedCone.hull ℚ {-z}

theorem le_augmentCone (P : PointedCone ℚ E) (z : E) : P ≤ augmentCone P z :=
  le_sup_left

theorem neg_mem_augmentCone (P : PointedCone ℚ E) (z : E) : -z ∈ augmentCone P z :=
  (show PointedCone.hull ℚ {-z} ≤ augmentCone P z from le_sup_right)
    (PointedCone.subset_hull (Set.mem_singleton (-z)))

theorem mem_augmentCone_iff {P : PointedCone ℚ E} {z x : E} :
    x ∈ augmentCone P z ↔ ∃ p ∈ P, ∃ r : ℚ, 0 ≤ r ∧ p - r • z = x := by
  rw [augmentCone, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, y, hy, h⟩
    obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hy
    exact ⟨p, hp, r, hr, by simpa [sub_eq_add_neg] using h⟩
  · rintro ⟨p, hp, r, hr, rfl⟩
    exact ⟨p, hp, r • (-z), PointedCone.mem_hull_singleton.mpr ⟨r, hr, rfl⟩,
      by simp [sub_eq_add_neg]⟩

/-- If `z` lies outside the cone, adjoining `-z` still excludes the negative order unit. -/
theorem neg_notMem_augmentCone {P : PointedCone ℚ E} {e z : E}
    (he : e ∈ P) (hne : -e ∉ P) (hz : z ∉ P) : -e ∉ augmentCone P z := by
  intro h
  obtain ⟨p, hp, r, hr, hrepr⟩ := mem_augmentCone_iff.mp h
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    simp only [zero_smul, sub_zero] at hrepr
    exact hne (hrepr ▸ hp)
  · have hrz : r • z = p + e := by
      rw [sub_eq_iff_eq_add] at hrepr
      rw [hrepr]
      simp [add_comm]
    apply hz
    apply (PointedCone.smul_mem_iff P hpos).mp
    exact hrz ▸ P.add_mem hp he

/-- The functional on the order-unit line sends a rational multiple of the unit
to its coefficient. Cone positivity and the order-unit property make this line
a suitable initial domain for positive extension. -/
theorem exists_orderUnitLine (P : PointedCone ℚ E) (e : E)
    (hne : -e ∉ P) (horder : ∀ y : E, ∃ n : ℕ, n • e + y ∈ P) :
    ∃ f : E →ₗ.[ℚ] ℝ, ∃ he : e ∈ f.domain,
      f ⟨e, he⟩ = 1 ∧
      (∀ x : f.domain, (x : E) ∈ P → 0 ≤ f x) ∧
      ∀ y : E, ∃ x : f.domain, (x : E) + y ∈ P := by
  have h0 : e ≠ 0 := by
    rintro rfl
    exact hne (by simpa only [neg_zero] using P.zero_mem)
  let f : E →ₗ.[ℚ] ℝ := LinearPMap.mkSpanSingleton e 1 h0
  have he : e ∈ f.domain := Submodule.mem_span_singleton_self e
  refine ⟨f, he, LinearPMap.mkSpanSingleton_apply ℚ ℚ h0 1, ?_, ?_⟩
  · rintro ⟨x, hx⟩ hP
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hr : 0 ≤ r := by
      by_contra! hneg
      apply hne
      have hsc : 0 ≤ -r⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hneg.le)
      have hs := P.smul_mem hsc hP
      simpa [smul_smul, neg_mul, inv_mul_cancel₀ hneg.ne] using hs
    change 0 ≤ LinearPMap.mkSpanSingleton' e (1 : ℝ) _ ⟨r • e, hx⟩
    rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, Rat.smul_def, mul_one]
    exact_mod_cast hr
  · intro y
    obtain ⟨n, hn⟩ := horder y
    exact ⟨⟨n • e, f.domain.nsmul_mem he n⟩, hn⟩

/-- A vector outside the rational order-unit cone admits a normalized
nonnegative functional whose value on the vector is at most zero. -/
theorem separate_order_unit (P : PointedCone ℚ E) (e z : E) (he : e ∈ P)
    (hneg : -e ∉ P) (horder : ∀ x : E, ∃ n : ℕ, n • e + x ∈ P) (hz : z ∉ P) :
    ∃ f : E →ₗ[ℚ] ℝ, f e = 1 ∧ (∀ x ∈ P, 0 ≤ f x) ∧ f z ≤ 0 := by
  let Q := augmentCone P z
  have hQneg : -e ∉ Q := neg_notMem_augmentCone he hneg hz
  have hQorder (x : E) : ∃ n : ℕ, n • e + x ∈ Q := by
    obtain ⟨n, hn⟩ := horder x
    exact ⟨n, le_augmentCone P z hn⟩
  obtain ⟨p, hep, hpone, hppos, hpdense⟩ := exists_orderUnitLine Q e hQneg hQorder
  obtain ⟨f, hfp, hfpos⟩ := rational_riesz_extension Q p hppos hpdense
  have hfe : f e = 1 := (hfp ⟨e, hep⟩).trans hpone
  refine ⟨f, hfe, fun x hx => hfpos x (le_augmentCone P z hx), ?_⟩
  simpa only [map_neg, neg_nonneg] using hfpos (-z) (neg_mem_augmentCone P z)

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralStates.lean
section

/-! # Extreme positive states in spectral comparison

In Appendix A.1 the localization has an order unit. Its rational-linear
positive functionals normalized at the unit form a compact subset of the
space of real-valued functions, with the topology of pointwise convergence.
An extreme such functional is multiplicative on the tensor generators.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Real-valued rational-linear functionals normalized to one at the unit and nonnegative on
the specified cone. -/
def states (P : PointedCone ℚ A) : Set (A → ℝ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ (r : ℚ) x, f (r • x) = r • f x) ∧ ∀ x ∈ P, 0 ≤ f x}

/-- The rational-linear map underlying a normalized positive state on the cone. -/
def stateLinearMap {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P) : A →ₗ[ℚ] ℝ where
  toFun := f
  map_add' := hf.2.1
  map_smul' := hf.2.2.1

theorem states_isClosed (P : PointedCone ℚ A) : IsClosed (states P) := by
  unfold states
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_apply 1) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (continuous_apply (x + y)) (by fun_prop)).inter ?_
  refine (isClosed_iInter fun (r : ℚ) => isClosed_iInter fun (x : A) =>
    isClosed_eq (continuous_apply (r • x)) (by fun_prop)).inter ?_
  exact isClosed_iInter fun (x : A) => isClosed_iInter fun (_ : x ∈ P) =>
    isClosed_le continuous_const (continuous_apply x)

theorem states_isCompact (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P) : IsCompact (states P) := by
  choose bound hb using orderUnit
  refine (isCompact_univ_pi fun (x : A) =>
    isCompact_Icc (a := -(bound x : ℝ)) (b := (bound (-x) : ℝ))).of_isClosed_subset
    (states_isClosed P) ?_
  intro f hf x _
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hpos (a : A) : 0 ≤ L (bound a • (1 : A) + a) := hf.2.2.2 _ (hb a)
  have hlo := hpos x
  have hhi := hpos (-x)
  simp only [map_add, map_neg] at hlo hhi
  rw [map_nsmul L, h1, nsmul_eq_mul, mul_one] at hlo hhi
  change -(bound x : ℝ) ≤ L x ∧ L x ≤ bound (-x)
  constructor <;> linarith

/-- A minimizing face contains a state extreme in the original set. -/
theorem exists_extreme_state_le (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    (z : A) {f₀ : A → ℝ} (hf₀ : f₀ ∈ states P) :
    ∃ f ∈ (states P).extremePoints ℝ, f z ≤ f₀ z := by
  let s := states P
  let face := {f ∈ s | ∀ g ∈ s, -g z ≤ -f z}
  have exposed : IsExposed ℝ s face := fun _ => ⟨-ContinuousLinearMap.proj z, rfl⟩
  have comp := states_isCompact P orderUnit
  obtain ⟨g, hg, hmax⟩ := comp.exists_isMaxOn ⟨f₀, hf₀⟩ (continuous_apply z).neg.continuousOn
  obtain ⟨f, h⟩ := (exposed.isCompact comp).extremePoints_nonempty ⟨g, hg, hmax⟩
  exact ⟨f, exposed.isExtreme.extremePoints_subset_extremePoints h,
    neg_le_neg_iff.mp (h.1.2 _ hf₀)⟩

private theorem reweighted_state {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P)
    (u : A) (hu : 0 < f u) (hstable : ∀ x ∈ P, u * x ∈ P) :
    (fun x => f (u * x) / f u) ∈ states P := by
  refine ⟨by simp [hu.ne'], fun x y => ?_, fun r x => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [mul_add, hf.2.1, add_div]
  · dsimp only
    rw [mul_smul_comm, hf.2.2.1]
    simp [Rat.smul_def, mul_div_assoc]
  · exact div_nonneg (hf.2.2.2 _ (hstable x hx)) hu.le

/-- Splitting the unit into two positive multipliers makes both reweighted
states coincide with an extreme state. This is the multiplicativity step of A.1. -/
theorem extreme_state_mul_of_split {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {u v : A} (huv : u + v = 1)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) :
    (∀ x, f (u*x) = f u * f x) ∧ ∀ x, f (v*x) = f v * f x := by
  let g := fun x => f (u*x) / f u
  let h := fun x => f (v*x) / f v
  have hf := he.1
  have hg : g ∈ states P := reweighted_state hf u hu su
  have hh : h ∈ states P := reweighted_state hf v hv sv
  have hseg : f ∈ openSegment ℝ g h := by
    refine ⟨f u, f v, hu, hv, by rw [← hf.2.1, huv, hf.1], ?_⟩
    funext x
    change f u * (f (u*x) / f u) + f v * (f (v*x) / f v) = f x
    rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne', ← hf.2.1, ← add_mul, huv, one_mul]
  have fg := (mem_extremePoints_iff_left.mp he).2 _ hg _ hh hseg
  have fh := (mem_extremePoints_iff_left.mp he).2 _ hh _ hg ((openSegment_symm ℝ g h) ▸ hseg)
  constructor
  · intro x
    have hx : f (u*x) / f u = f x := congrFun fg x
    exact (div_eq_iff hu.ne').mp hx |>.trans (mul_comm _ _)
  · intro x
    have hx : f (v*x) / f v = f x := congrFun fh x
    exact (div_eq_iff hv.ne').mp hx |>.trans (mul_comm _ _)

/-- If `v*s=u`, the split proves multiplicativity on the original element `s`. -/
theorem extreme_state_mul_generator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {s u v : A} (huv : u+v=1) (hs : v*s=u)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u*x ∈ P) (sv : ∀ x ∈ P, v*x ∈ P) (x : A) :
    f (s*x) = f s * f x := by
  obtain ⟨hmulu, hmulv⟩ := extreme_state_mul_of_split he huv hu hv su sv
  apply mul_left_cancel₀ hv.ne'
  rw [← hmulv, ← mul_assoc v s x, hs, hmulu, ← mul_assoc, ← hmulv, hs]

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StarGrowth.lean
section

/-!
# Growth of contractions of a powered star

Section 2.3 of *VP and VNP differ over every field* computes the exponential
rate of the supremum of the values of contractions at a new party. A tensor
with local widths indexed by `h` fits into `u*m` copies of the width profile
exactly `u*m/h` times, using natural-number division.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- The fraction of the power occupied by copies of a fixed witness has the
limit used in the star construction. -/
private theorem packedCopyRatio_tendsto (u h : ℕ) :
    Tendsto (fun m : ℕ ↦ ((u * m / h : ℕ) : ℝ) / m) atTop (𝓝 ((u : ℝ) / h)) := by
  have lim := (tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ (u : ℝ) / h by positivity)).comp tendsto_natCast_atTop_atTop
  apply lim.congr
  intro m
  change (⌊(u : ℝ) / h * m⌋₊ : ℝ) / m = _
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]

/-- Taking roots in the value of a single packed witness. -/
private theorem packedStarRoot_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (u h : ℕ) :
    Tendsto (fun m : ℕ ↦ (a ^ m * b ^ (u*m/h)) ^ (m⁻¹ : ℝ)) atTop
      (𝓝 (a * b ^ ((u : ℝ) / h))) := by
  have lim := ((Real.continuousAt_const_rpow hb.ne').tendsto.comp
    (packedCopyRatio_tendsto u h)).const_mul a
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  change a * b ^ (((u * m / h : ℕ) : ℝ) / m) = _
  rw [Real.mul_rpow (pow_nonneg ha m) (pow_nonneg hb.le _),
    Real.pow_rpow_inv_natCast ha hm.ne', ← Real.rpow_natCast b (u*m/h),
    ← Real.rpow_mul hb.le, div_eq_mul_inv]

/-- In the star case of Theorem 2.4, `I` indexes the pairs of a positive
width parameter and a nonzero old tensor of that width. `g` is the supremum
of their normalized log values, `a` is the old factor's value, and `C m` is
the supremum of the contracted values of the monomial's `m`-th power.
The packing and contraction inequalities imply the claimed root limit, even
for zero star multiplicity. -/
theorem starContractionRoot_tendsto {I : Type*} [Nonempty I] (height : I → ℕ)
    (value : I → ℝ) (u : ℕ) {a g : ℝ} (C : ℕ → ℝ)
    (ha : 0 ≤ a) (hv : ∀ i, 0 < value i)
    (hg : IsLUB (Set.range (fun i ↦ Real.logb 2 (value i) / height i)) g)
    (pack : ∀ i m, 0 < m → a ^ m * value i ^ (u * m / height i) ≤ C m)
    (bound : ∀ m, 0 < m → C m ≤ (a * (2 : ℝ) ^ ((u : ℝ) * g)) ^ m) :
    Tendsto (fun m : ℕ ↦ C m ^ (m⁻¹ : ℝ)) atTop (𝓝 (a * (2 : ℝ) ^ ((u : ℝ) * g))) := by
  obtain ⟨r, _, _, hr, hmem⟩ := hg.exists_seq_monotone_tendsto (Set.range_nonempty _)
  have htarget : Tendsto (fun n : ℕ ↦ a * (2 : ℝ) ^ ((u : ℝ) * r n)) atTop
      (𝓝 (a * (2 : ℝ) ^ ((u : ℝ) * g))) :=
    ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
      (hr.const_mul (u : ℝ))).const_mul a
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := (htarget.eventually (lt_mem_nhds hx)).exists
    obtain ⟨i, hi⟩ := hmem n
    change x < a * (2 : ℝ) ^ ((u : ℝ) * r n) at hn
    rw [← hi, show (u : ℝ) * (Real.logb 2 (value i) / height i) =
      Real.logb 2 (value i) * ((u : ℝ) / height i) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (hv i)] at hn
    filter_upwards [(packedStarRoot_tendsto ha (hv i) u (height i)).eventually (lt_mem_nhds hn),
      eventually_gt_atTop (0 : ℕ)] with m hx hm
    exact hx.trans_le (Real.rpow_le_rpow (mul_nonneg (pow_nonneg ha _) (pow_nonneg (hv i).le _))
      (pack i m hm) (by positivity))
  · intro x hx
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have i := Classical.choice ‹Nonempty I›
    have hc : 0 ≤ C m := (mul_nonneg (pow_nonneg ha _) (pow_nonneg (hv i).le _)).trans
      (pack i m hm)
    have h := Real.rpow_le_rpow hc (bound m hm) (show 0 ≤ (m⁻¹ : ℝ) by positivity)
    rw [Real.pow_rpow_inv_natCast (mul_nonneg ha (by positivity)) hm.ne'] at h
    exact h.trans_lt hx

/-- A positive contraction supremum admits a contraction strictly above half its value. -/
theorem exists_gt_half_of_isLUB {S : Set ℝ} {c : ℝ} (h : IsLUB S c) (hc : 0 < c) :
    ∃ d ∈ S, c / 2 < d ∧ d ≤ c :=
  h.exists_between (by linarith)

/-- Any fixed multiplicative loss disappears after taking the `m`-th root. It is
sufficient for the power estimate to hold on an unbounded set of integers. -/
theorem limit_le_of_half_power_bound {C : ℕ → ℝ} {L B K f : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 < K)
    (hC : ∀ᶠ m in atTop, 0 ≤ C m)
    (hlim : Tendsto (fun m : ℕ ↦ C m ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hbound : ∃ᶠ m in atTop, L ^ m * (C m / 2) ≤ K * B ^ m) : L * f ≤ B := by
  have hrec : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2K : 0 < 2 * K := by positivity
  have hscale : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using tendsto_const_nhds.rpow hrec (Or.inl h2K.ne')
  have hright : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹ * B) atTop (𝓝 B) := by
    simpa only [one_mul] using hscale.mul_const B
  apply le_of_tendsto_of_tendsto_of_frequently (hlim.const_mul L) hright
  apply (hbound.and_eventually (hC.and (eventually_gt_atTop (0 : ℕ)))).mono
  rintro m ⟨hm, hCm, hpos⟩
  have hprod : L ^ m * C m ≤ (2 * K) * B ^ m := by linarith
  have hroot := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hL m) hCm) hprod
    (inv_nonneg.mpr (Nat.cast_nonneg m : 0 ≤ (m : ℝ)))
  simpa only [Real.mul_rpow (pow_nonneg hL m) hCm,
    Real.mul_rpow h2K.le (pow_nonneg hB m), Real.pow_rpow_inv_natCast hL hpos.ne',
    Real.pow_rpow_inv_natCast hB hpos.ne'] using hroot

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MidpointUnion.lean
section

/-!
# Distances in the union of midpoint extensions

The finite stages in Corollary 2.5 preserve distances between parties
that have already appeared. The distance of two points in the union can
therefore be read at their first common stage. A single later stage suffices
to realize the entire distance matrix of a finite tuple.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*}

/-- Read a distance at the first stage containing both arguments. -/
def unionDist (birth : X → ℕ) (d : ℕ → X → X → ℝ) (x y : X) : ℝ :=
  d (max (birth x) (birth y)) x y

/-- Each stage containing both points gives the distance in the union. -/
theorem unionDist_eq_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {n : ℕ} {x y : X} (hx : birth x ≤ n) (hy : birth y ≤ n) :
    unionDist birth d x y = d n x y := by
  have hn := max_le hx hy
  clear hx hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => rfl
  | succ m ih =>
    exact ih.trans (stable _ x y (by omega) (by omega)).symm

/-- The stage distances give a pseudometric on the union. The triangle
inequality can be checked in any stage containing the three points. -/
@[instance_reducible] noncomputable def unionPseudoMetric (birth : X → ℕ) (d : ℕ → X → X → ℝ)
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    (self : ∀ n x, d n x x = 0) (comm : ∀ n x y, d n x y = d n y x)
    (triangle : ∀ n x y z, d n x z ≤ d n x y + d n y z) : PseudoMetricSpace X where
  dist := unionDist birth d
  dist_self x := self _ x
  dist_comm x y := by
    simp only [unionDist, max_comm (birth y) (birth x)]
    exact comm _ _ _
  dist_triangle x y z := by
    let n := max (birth x) (max (birth y) (birth z))
    have hx : birth x ≤ n := le_max_left _ _
    have hy : birth y ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hz : birth z ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    rw [unionDist_eq_stage stable hx hz, unionDist_eq_stage stable hx hy, unionDist_eq_stage stable hy hz]
    exact triangle n x y z

/-- All distances of a finite configuration are read at one common stage,
including for an empty tuple. -/
theorem unionDist_finite_stage {birth : X → ℕ} {d : ℕ → X → X → ℝ}
    (stable : ∀ n x y, birth x ≤ n → birth y ≤ n → d (n + 1) x y = d n x y)
    {ι : Type*} [Fintype ι] (f : ι → X) :
    ∃ n, (∀ i, birth (f i) ≤ n) ∧ ∀ i j, unionDist birth d (f i) (f j) = d n (f i) (f j) := by
  let n := Finset.univ.sup (birth ∘ f)
  have h (i : ι) : birth (f i) ≤ n := Finset.le_sup (f := birth ∘ f) (Finset.mem_univ i)
  exact ⟨n, h, fun i j ↦ unionDist_eq_stage stable (h i) (h j)⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralGeometry.lean
section

/-!
# Spectral wire geometry and compression estimates

In Theorem 4.2 of *VP and VNP differ over every field*, the unit cube's basis
vertices have total distance `√(j * (j - 1))` to their centroid, for a group
of size `j`. Equation (4.5) uses two such groups and charges the wire between
their centroids in proportion to its length `√(1/s + 1/t)`. Lemma 6.2 uses
the squared-distance CAT(0) inequality to reduce the weighted energy of the
six-party wire motif. Appendix A.3 obtains its endpoint-coupling bound by
splitting a two-row cost table and shrinking the range of its column gaps.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

/-- Total length of the star from the centroid to a group of basis vertices. -/
noncomputable def starLength (j : ℝ) : ℝ := Real.sqrt (j * (j - 1))

private theorem starLength_sq {j : ℝ} (hj : 1 ≤ j) :
    starLength j ^ 2 = j * (j - 1) :=
  Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))

private theorem starLength_lt {j : ℝ} (hj : 1 ≤ j) :
    starLength j < j - 1 / 2 := by
  by_contra! h
  have hs := starLength_sq hj
  have := mul_self_le_mul_self (by linarith : 0 ≤ j - 1 / 2) h
  nlinarith

/-- Splitting the star at two centroids saves strictly more than half a unit
on the terminal wires, before paying for the wire between the centroids. -/
theorem starLength_split {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    starLength s + starLength t + 1 / 2 < starLength (s + t) := by
  have h : starLength s + t < starLength (s + t) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith only [starLength_sq hs,
      mul_pos (by linarith : 0 < t) (sub_pos.mpr (starLength_lt hs))]
  linarith [starLength_lt ht]

/-- The strict gap between the star bound (4.4) and the leading term of (4.5).
The balance conditions say that each side contains at least one third of the
terminals. The inequality remains strict at the threshold `s + t = 18 * C²`. -/
theorem balancedCut_strictGap {s t C : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hbal₁ : s ≤ 2 * t) (hbal₂ : t ≤ 2 * s) (hdim : 18 * C ^ 2 ≤ s + t) :
    starLength s + starLength t + C * Real.sqrt (1 / s + 1 / t) < starLength (s + t) := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have hbudget : 4 * (C ^ 2 * (s + t)) ≤ s * t := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbal₁) (sub_nonneg.mpr hbal₂),
      mul_nonneg (sub_nonneg.mpr hdim) (add_pos hs' ht').le]
  have hsqrt : (C * Real.sqrt (1 / s + 1 / t)) ^ 2 * (s * t) = C ^ 2 * (s + t) := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg (by positivity) (by positivity))]
    field_simp
    ring
  have hsq : (C * Real.sqrt (1 / s + 1 / t)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hs' ht')).mp
    rw [hsqrt]
    linarith
  have hlen : C * Real.sqrt (1 / s + 1 / t) ≤ 1 / 2 := by
    by_contra! h
    have := mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h
    nlinarith
  linarith [starLength_split hs ht]

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centroid of the standard basis vertices indexed by a subset. -/
def subsetCentroid (S : Finset ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ if i ∈ S then (S.card : ℝ)⁻¹ else 0)

private lemma subsetCentroid_inner_self (S : Finset ι) :
    inner ℝ (subsetCentroid S) (subsetCentroid S) = (S.card : ℝ)⁻¹ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, subsetCentroid]
  change (∑ i, (if i ∈ S then (S.card : ℝ)⁻¹ else 0) *
    star (if i ∈ S then (S.card : ℝ)⁻¹ else 0)) = (S.card : ℝ)⁻¹
  simp only [star_trivial, apply_ite₂ (· * ·), zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  by_cases hs : S.card = 0
  · simp [hs]
  · have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs
    field_simp

/-- Distance from a standard basis vertex in a subset to that subset's centroid. -/
theorem basis_dist_subsetCentroid_sq {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S)) ^ 2 =
      1 - (S.card : ℝ)⁻¹ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, subsetCentroid_inner_self, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp [subsetCentroid, hi]

/-- Total terminal-to-centroid length of one side of the balanced layout. -/
theorem subsetCentroid_star_length (S : Finset ι) :
    ∑ i ∈ S, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S) =
      √((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨j, hj⟩ := hS
  let r := dist (EuclideanSpace.single j (1 : ℝ)) (subsetCentroid S)
  have hr : 0 ≤ r := dist_nonneg
  have hsq : r ^ 2 = 1 - (S.card : ℝ)⁻¹ := basis_dist_subsetCentroid_sq hj
  have heq (i) (hi : i ∈ S) :
      dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S) = r := by
    apply (sq_eq_sq₀ dist_nonneg hr).mp
    rw [basis_dist_subsetCentroid_sq hi, hsq]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast S.card_pos.mpr ⟨j, hj⟩
  have hc' : (S.card : ℝ) ≠ 0 := by linarith
  symm
  rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (by positivity) (sub_nonneg.mpr hc))
    (mul_nonneg (by positivity) hr), mul_pow, hsq]
  field_simp

/-- Disjoint sides of a cut have orthogonal centroids. -/
theorem disjoint_subsetCentroids_inner {S T : Finset ι} (h : Disjoint S T) :
    inner ℝ (subsetCentroid S) (subsetCentroid T) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  have disj : i ∈ S → i ∉ T := fun hS hT ↦ Finset.disjoint_left.mp h hS hT
  by_cases hs : i ∈ S <;> simp [subsetCentroid, hs, disj, RCLike.inner_apply]

/-- The length of the wire joining the two side centroids in the balanced layout of (4.5). -/
theorem disjoint_subsetCentroids_dist {S T : Finset ι} (h : Disjoint S T) :
    dist (subsetCentroid S) (subsetCentroid T) =
      √((S.card : ℝ)⁻¹ + (T.card : ℝ)⁻¹) := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) dist_nonneg).mpr
  rw [ dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, subsetCentroid_inner_self, subsetCentroid_inner_self,
    disjoint_subsetCentroids_inner h, disjoint_subsetCentroids_inner h.symm]
  ring


/-- Centroid of the standard basis vertices of the full cube. -/
def basisCentroid (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  subsetCentroid (Finset.univ : Finset (Fin n))

theorem basisCentroid_dist_sq {n : ℕ} (i : Fin n) :
    (dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n)) ^ 2 = 1 - (n : ℝ)⁻¹ := by
  simpa [basisCentroid] using basis_dist_subsetCentroid_sq (Finset.mem_univ i)

theorem basisCentroid_star_length (n : ℕ) :
    ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n) =
      √((n : ℝ) * ((n : ℝ) - 1)) := by
  simpa [basisCentroid] using subsetCentroid_star_length (Finset.univ : Finset (Fin n))

private theorem equidistant_centroid_minimizes {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E} {c : E} {r : ℝ}
    (hr : 0 ≤ r) (hzero : ∑ i, (x i - c) = 0)
    (hrad : ∀ i, ‖x i - c‖ = r) (q : E) :
    ∑ i, dist (x i) c ≤ ∑ i, dist (x i) q := by
  simp only [dist_eq_norm, hrad]
  rcases hr.eq_or_lt with rfl | hr
  · simp only [Finset.sum_const_zero]
    exact Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i - q)
  apply le_of_mul_le_mul_left _ hr
  simp only [Finset.mul_sum]
  calc
    ∑ _ : ι, r * r = ∑ i, inner ℝ (x i - c) (x i - c) := by
      simp only [real_inner_self_eq_norm_sq, hrad, sq]
    _ = ∑ i, inner ℝ (x i - c) (x i - q) := by
      have h : ∀ i, x i - q = (x i - c) + (c - q) := fun i ↦ by abel
      simp_rw [h, inner_add_right]
      rw [Finset.sum_add_distrib, ← sum_inner, hzero, inner_zero_left, add_zero]
    _ ≤ ∑ i, r * ‖x i - q‖ := Finset.sum_le_sum fun i _ ↦ by
      simpa only [hrad] using real_inner_le_norm (x i - c) (x i - q)

private theorem basisCentroid_sum_sub (n : ℕ) :
    ∑ i : Fin n, (EuclideanSpace.single i (1 : ℝ) - basisCentroid n) = 0 := by
  ext j
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt j.pos)
  change (WithLp.ofLp (∑ i : Fin n, (EuclideanSpace.single i (1 : ℝ) - basisCentroid n))) j = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply,
    basisCentroid, subsetCentroid, Finset.sum_sub_distrib]
  simp [hn]

/-- Among all centers, the centroid minimizes the total distance to the basis vertices. -/
theorem basisCentroid_minimizes {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) (basisCentroid n) ≤
      ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) q := by
  refine equidistant_centroid_minimizes (r := √(1 - (n : ℝ)⁻¹))
    (Real.sqrt_nonneg _) (basisCentroid_sum_sub n) ?_ q
  intro i
  rw [← basisCentroid_dist_sq i, Real.sqrt_sq (dist_nonneg), dist_eq_norm]


/-- A balanced two-centroid layout has strictly less total weighted wire length
than the single-center layout, for every choice of the single center. The
terminal wires have unit cost and the wire between centroids has weight `C`. -/
theorem balancedLayout_strict {n : ℕ} {C : ℝ} (hC : 1 ≤ C) (hdim : 18 * C ^ 2 ≤ n)
    (S : Finset (Fin n)) (hlo : n ≤ 3 * S.card) (hhi : 3 * S.card ≤ 2 * n)
    (q : EuclideanSpace ℝ (Fin n)) :
    (∑ i ∈ S, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid S)) +
      (∑ i ∈ Sᶜ, dist (EuclideanSpace.single i (1 : ℝ)) (subsetCentroid Sᶜ)) +
      C * dist (subsetCentroid S) (subsetCentroid Sᶜ) <
      ∑ i : Fin n, dist (EuclideanSpace.single i (1 : ℝ)) q := by
  have hnR : (1 : ℝ) ≤ n := by nlinarith only [sq_nonneg (C - 1), hC, hdim]
  have hn : 1 ≤ n := by exact_mod_cast hnR
  have hsum : S.card + Sᶜ.card = n := by simp
  have hs : 1 ≤ S.card := by omega
  have ht : 1 ≤ Sᶜ.card := by omega
  have hbal₁ : S.card ≤ 2 * Sᶜ.card := by omega
  have hbal₂ : Sᶜ.card ≤ 2 * S.card := by omega
  have hsumR : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by exact_mod_cast hsum
  have hgap := balancedCut_strictGap (C := C) (s := (S.card : ℝ)) (t := (Sᶜ.card : ℝ))
    (by exact_mod_cast hs) (by exact_mod_cast ht) (by exact_mod_cast hbal₁)
    (by exact_mod_cast hbal₂) (hsumR ▸ hdim)
  apply lt_of_lt_of_le _ (basisCentroid_minimizes q)
  rw [subsetCentroid_star_length, subsetCentroid_star_length,
    disjoint_subsetCentroids_dist disjoint_compl_right, basisCentroid_star_length]
  simpa only [hsumR, starLength, one_div] using hgap

end

/-- Lemma 6.2. The two demand edges are `ab` and `cd`. Each group of four
supply edges receives masses `8/31, 4/31, 40/93, 16/31`, totaling `4/3`. -/
theorem sixParty_energy {X : Type*} [PseudoMetricSpace X] (h : HasCATZeroSegments X)
    (a b c d m n : X) :
    (1 / 3 : ℝ) * dist a b ^ 2 + dist c d ^ 2 ≤
      (31 / 16 : ℝ) * ((8 / 31 : ℝ) * (dist a c ^ 2 + dist b c ^ 2) +
        (4 / 31 : ℝ) * (dist a m ^ 2 + dist b n ^ 2) +
        (40 / 93 : ℝ) * (dist c m ^ 2 + dist c n ^ 2) +
        (16 / 31 : ℝ) * (dist d m ^ 2 + dist d n ^ 2)) := by
  obtain ⟨u, hu⟩ := h c m (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨v, hv⟩ := h c n (1 / 3) (by norm_num) (by norm_num)
  obtain ⟨o, ho⟩ := h m n (1 / 2) (by norm_num) (by norm_num)
  -- The two one-third points satisfy the common-origin convexity estimate.
  have hcu := hu c
  rw [dist_self] at hcu
  have hnu := hu n
  rw [dist_comm n c, dist_comm n m, dist_comm n u] at hnu
  have huv := hv u
  rw [dist_comm u c] at huv
  have huv_le : dist u v ≤ (1 / 3 : ℝ) * dist m n := by
    apply (sq_le_sq₀ dist_nonneg (by positivity)).1
    linarith only [hcu, hnu, huv]
  have hab : dist a b ≤ dist a u + dist b v + dist m n / 3 := by
    have hpath := dist_triangle4 a u v b
    rw [dist_comm v b] at hpath
    linarith
  have hab_sq := (sq_le_sq₀ dist_nonneg (by positivity)).2 hab
  have hab_energy : (1 / 3 : ℝ) * dist a b ^ 2 ≤
      (3 / 4 : ℝ) * (dist a u ^ 2 + dist b v ^ 2) + dist m n ^ 2 := by
    nlinarith only [hab_sq, sq_nonneg (dist a u - dist b v),
      sq_nonneg (dist a u - 4 * dist m n), sq_nonneg (dist b v - 4 * dist m n),
      sq_nonneg (dist a u), sq_nonneg (dist b v), sq_nonneg (dist m n)]
  have hcd_sq := (sq_le_sq₀ dist_nonneg (by positivity)).2 (dist_triangle_right c d o)
  have hcd_energy : dist c d ^ 2 ≤ 2 * (dist c o ^ 2 + dist d o ^ 2) := by
    nlinarith only [hcd_sq, sq_nonneg (dist c o - dist d o)]
  linarith only [hab_energy, hcd_energy, hu a, hv b, ho c, ho d]

/-- A table on the endpoint choices of two intervals. `false` denotes the first endpoint. -/
abbrev EndpointTable := Bool → Bool → ℝ

/-- The difference between the two rows in column `j`. -/
def columnGap (M : EndpointTable) (j : Bool) : ℝ := M false j - M true j

/-- With two columns the midpoint between the maximum and minimum gap is their average. -/
noncomputable def gapMidpoint (M : EndpointTable) : ℝ := (columnGap M false + columnGap M true) / 2

/-- The `true` branch is the positive split and lowers entries of row zero. The negative
split lowers entries of row one. -/
noncomputable def splitTable (M : EndpointTable) : Bool → EndpointTable
  | true, false, j => min (M false j) (M true j + gapMidpoint M)
  | true, true, j => M true j
  | false, false, j => M false j
  | false, true, j => min (M true j) (M false j - gapMidpoint M)

theorem splitTable_le (M : EndpointTable) (branch i j : Bool) :
    splitTable M branch i j ≤ M i j := by
  cases branch <;> cases i <;> simp [splitTable]

theorem columnGap_split (M : EndpointTable) (branch j : Bool) :
    columnGap (splitTable M branch) j = if branch then min (columnGap M j) (gapMidpoint M)
      else max (columnGap M j) (gapMidpoint M) := by
  cases branch
  · simp only [columnGap, splitTable, Bool.false_eq_true, ↓reduceIte, ← max_sub_sub_left,
      sub_sub_cancel]
  · simp only [columnGap, splitTable, ↓reduceIte, ← min_sub_sub_right, add_sub_cancel_left]

theorem splitTable_gapDifference (M : EndpointTable) (branch : Bool) :
    columnGap (splitTable M branch) false - columnGap (splitTable M branch) true =
      (columnGap M false - columnGap M true) / 2 := by
  have hmid : ∀ a b : ℝ, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
    intro a b hab
    constructor <;> linarith
  rcases le_total (columnGap M false) (columnGap M true) with hab | hba
  · obtain ⟨ha, hb⟩ := hmid _ _ hab
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring
  · have ha : (columnGap M false + columnGap M true) / 2 ≤ columnGap M false := by linarith
    have hb : columnGap M true ≤ (columnGap M false + columnGap M true) / 2 := by linarith
    cases branch <;> simp [columnGap_split, gapMidpoint, ha, hb] <;> ring

/-- Follow the specified sequence of positive and negative splits from the root table. -/
noncomputable def leafTable (M : EndpointTable) : List Bool → EndpointTable
  | [] => M
  | branch :: rest => leafTable (splitTable M branch) rest

theorem leafTable_le (M : EndpointTable) (path : List Bool) (i j : Bool) :
    leafTable M path i j ≤ M i j := by
  induction path generalizing M with
  | nil => rfl
  | cons branch rest ih => exact (ih (splitTable M branch)).trans (splitTable_le M branch i j)

/-- At a leaf the difference of the two column gaps is exactly the initial difference
multiplied by one half per split. -/
theorem leafTable_gapDifference (M : EndpointTable) (path : List Bool) :
    columnGap (leafTable M path) false - columnGap (leafTable M path) true =
      (columnGap M false - columnGap M true) * (1 / 2) ^ path.length := by
  induction path generalizing M with
  | nil => simp [leafTable]
  | cons branch rest ih =>
    rw [leafTable, ih, splitTable_gapDifference, List.length_cons, pow_succ]
    ring

/-- The gap in each column stays in the initial interval at every stage. -/
theorem leafTable_columnGap_mem (M : EndpointTable) (path : List Bool) {t : ℝ}
    (h : ∀ j, |columnGap M j| ≤ t) (j : Bool) : |columnGap (leafTable M path) j| ≤ t := by
  induction path generalizing M with
  | nil => exact h j
  | cons branch rest ih =>
    apply ih
    intro k
    have h₀ := abs_le.mp (h false)
    have h₁ := abs_le.mp (h true)
    have hmid : -t ≤ gapMidpoint M ∧ gapMidpoint M ≤ t := by
      unfold gapMidpoint
      constructor <;> linarith
    have hk := abs_le.mp (h k)
    rw [columnGap_split, abs_le]
    cases branch <;> simp [hk.1, hk.2, hmid.1, hmid.2]

/-- A joint distribution with endpoint marginals `(1-u,u)` and `(1-v,v)`. -/
structure EndpointCoupling (u v : ℝ) where
  /-- Joint mass at each pair of endpoints, with row and column sums prescribed by the two
  interpolation parameters. -/
  mass : EndpointTable
  nonneg : ∀ i j, 0 ≤ mass i j
  row₀ : mass false false + mass false true = 1 - u
  row₁ : mass true false + mass true true = u
  col₀ : mass false false + mass true false = 1 - v
  col₁ : mass false true + mass true true = v

/-- Independent choices of the two endpoints. -/
noncomputable def independentCoupling {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    EndpointCoupling u v where
  mass i j := (if i then u else 1 - u) * (if j then v else 1 - v)
  nonneg i j := by
    cases i <;> cases j <;> simp <;> exact mul_nonneg (by linarith) (by linarith)
  row₀ := by simp; ring
  row₁ := by simp; ring
  col₀ := by simp; ring
  col₁ := by simp; ring

/-- Expected value of the four entries under the coupling. -/
noncomputable def EndpointCoupling.cost {u v : ℝ} (π : EndpointCoupling u v) (M : EndpointTable) : ℝ :=
  π.mass false false * M false false + π.mass false true * M false true +
  π.mass true false * M true false + π.mass true true * M true true

private theorem coupling_mass₀_le_one {u v : ℝ} (π : EndpointCoupling u v) :
    π.mass false false ≤ 1 := by
  linarith only [π.row₀, π.row₁, π.nonneg false true, π.nonneg true false, π.nonneg true true]

/-- Equal marginals force the signed difference of joint masses to be a multiple of the
alternating table. Only the difference of the two column gaps contributes to its cost. -/
theorem coupling_cost_sub {u v : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable) :
    ρ.cost M - π.cost M = (ρ.mass false false - π.mass false false) *
      (columnGap M false - columnGap M true) := by
  let e := ρ.mass false false - π.mass false false
  have h₀₁ : ρ.mass false true = π.mass false true - e := by dsimp [e]; linarith only [ρ.row₀, π.row₀]
  have h₁₀ : ρ.mass true false = π.mass true false - e := by dsimp [e]; linarith only [ρ.col₀, π.col₀]
  have h₁₁ : ρ.mass true true = π.mass true true + e := by linarith only [ρ.row₁, π.row₁, h₁₀]
  simp only [EndpointCoupling.cost, columnGap, h₀₁, h₁₀, h₁₁, e]
  ring

/-- The scalar coupling estimate at depth `path.length` in Appendix A.3. In particular
`ρ` can be the independent coupling, while `π` may be any coupling of the endpoints. -/
theorem coupling_leaf_bound {u v t : ℝ} (ρ π : EndpointCoupling u v)
    (M : EndpointTable) (h : ∀ j, |columnGap M j| ≤ t) (path : List Bool) :
    ρ.cost (leafTable M path) ≤ π.cost M + 2 * t * (1 / 2) ^ path.length := by
  have hmass : |ρ.mass false false - π.mass false false| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [coupling_mass₀_le_one π, coupling_mass₀_le_one ρ,
      π.nonneg false false, ρ.nonneg false false]
  have hgap : |columnGap M false - columnGap M true| ≤ 2 * t := by
    exact (abs_sub _ _).trans (by linarith only [h false, h true])
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ path.length := by positivity
  have hleaf : π.cost (leafTable M path) ≤ π.cost M := by
    have hw (i j : Bool) := mul_le_mul_of_nonneg_left (leafTable_le M path i j) (π.nonneg i j)
    unfold EndpointCoupling.cost
    linarith only [hw false false, hw false true, hw true false, hw true true]
  have habs : |ρ.cost (leafTable M path) - π.cost (leafTable M path)| ≤
      2 * t * (1 / 2) ^ path.length := by
    rw [coupling_cost_sub, leafTable_gapDifference, abs_mul, abs_mul, abs_of_nonneg hpow]
    calc _ ≤ 1 * (2 * t * (1 / 2) ^ path.length) :=
            mul_le_mul hmass (mul_le_mul_of_nonneg_right hgap hpow) (by positivity) (by norm_num)
         _ = _ := one_mul _
  linarith only [hleaf, (le_abs_self _).trans habs]

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MatrixWire.lean
section

/-!
# Matrix restrictions of a wire

A wire carries the summation index of a matrix factorization between its two
endpoints. Taking the rows or the columns as the factorization index bounds
the wire dimension by either local dimension in the split-star construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J I K Z : Type*} [Fintype I] [Fintype K] [Fintype Z]

/-- Place the row and column indices of a matrix at the indicated parties. -/
noncomputable def matrixTensor (a b : J) (M : Matrix I K k) : Tensor k J where
  Basis j := (j = a → I) × (j = b → K)
  finiteBasis _ := by classical exact inferInstance
  coeff x := M ((x a).1 rfl) ((x b).2 rfl)

theorem matrixTensor_one [DecidableEq I] [Zero k] [One k] (a b : J) :
    matrixTensor a b (1 : Matrix I I k) = wire a b I := by
  unfold matrixTensor wire
  congr 1
  funext x
  simp [Matrix.one_apply]

private def wireEndpoints (a b : J) (Z : Type*) :
    (Z × Z) ≃ ((j : J) → (j = a → Z) × (j = b → Z)) where
  toFun p _ := (fun _ ↦ p.1, fun _ ↦ p.2)
  invFun x := ((x a).1 rfl, (x b).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

variable [Fintype J] [CommSemiring k]

/-- An exact factorization with inner index `Z` is obtained by acting with
its two factors at the respective ends of a `Z`-dimensional wire. -/
theorem wire_restricts_matrixTensor_of_factorization (a b : J) (M : Matrix I K k)
    (A : Matrix I Z k) (B : Matrix Z K k) (h : ∀ i j, M i j = ∑ z, A i z * B z j) :
    Restricts (wire (k := k) a b Z) (matrixTensor a b M) := by
  classical
  let L (j : J) (x : (j = a → I) × (j = b → K)) (y : (j = a → Z) × (j = b → Z)) :=
    (if e : j = a then A (x.1 e) (y.1 e) else 1) *
    (if e : j = b then B (y.2 e) (x.2 e) else 1)
  refine ⟨L, ?_⟩
  funext x
  let f (y : ∀ j, (j = a → Z) × (j = b → Z)) :=
    (∏ j, L j (x j) (y j)) * (wire (k := k) a b Z).coeff y
  change (∑ y, f y) = M ((x a).1 rfl) ((x b).2 rfl)
  rw [← (wireEndpoints a b Z).sum_comp f, Fintype.sum_prod_type, h]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [f, L, wireEndpoints, wire, Equiv.coe_fn_mk]
  simp only [Finset.prod_mul_distrib, Fintype.prod_dite_eq']
  simp [mul_ite]

/-- Use the row index as the wire index and put the whole matrix at the column endpoint. -/
theorem wire_restricts_matrixTensor_left (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b I) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M (1 : Matrix I I k) M
  intro i j
  simp [Matrix.one_apply, ite_mul]

/-- Use the column index as the wire index and put the whole matrix at the row endpoint. -/
theorem wire_restricts_matrixTensor_right (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b K) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M M (1 : Matrix K K k)
  intro i j
  simp [Matrix.one_apply, mul_ite]

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/WireGeodesic.lean
section

/-!
# Fractional points in the spectral wire geometry

Corollary 2.5 and Section 4 of *VP and VNP differ over every field* use
the metric characterization of a point at a specified fraction along a
segment. The six-point transport inequality makes such a point unique in a
metric space and controls its dependence on both endpoints.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

variable {X : Type*} [PseudoMetricSpace X]

/-- The two endpoint distances specifying a fractional point. -/
def AtFraction (x y : X) (t : ℝ) (z : X) : Prop :=
  dist x z = t * dist x y ∧ dist z y = (1-t) * dist x y

/-- Every pair admits an interpolating point at each fraction. -/
def HasFractions (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ z, AtFraction x y t z

/-- Equation (2.2), controlling interpolation along two segments. -/
def FractionTransport (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ {a b c d x y : X} {t : ℝ}, 0 ≤ t → t ≤ 1 → AtFraction a b t x → AtFraction c d t y →
    dist x y ≤ (1-t) * dist a c + t * dist b d

/-- Every finite list of points is jointly realized up to one scale in a
spectral wire pseudometric. -/
def RealizableConfigurations (k X : Type*) [Field k] [PseudoMetricSpace X] : Prop :=
  ∀ n (p : Fin n → X), RealizableUpToScale k (fun i j ↦ dist (p i) (p j))

theorem AtFraction.dist_eq_zero_of_transport (h : FractionTransport X)
    {x y z w : X} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : AtFraction x y t z) (hw : AtFraction x y t w) : dist z w = 0 := by
  have bound := h ht ht' hz hw
  simp only [dist_self, mul_zero, add_zero] at bound
  exact le_antisymm bound dist_nonneg

/-- Metric separation gives uniqueness at every fraction. -/
theorem atFraction_unique {Y : Type*} [MetricSpace Y] (h : FractionTransport Y)
    {x y z w : Y} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : AtFraction x y t z) (hw : AtFraction x y t w) : z = w :=
  dist_eq_zero.mp (hz.dist_eq_zero_of_transport h ht ht' hw)

end WireGeometry

end VPVNP
end Computability
end OAI

end
