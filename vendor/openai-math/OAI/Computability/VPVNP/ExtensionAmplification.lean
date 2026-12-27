-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.SpectralPolynomialBound
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import OAI.Computability.VPVNP.PermanentRegroup
import OAI.Computability.VPVNP.SpectralRealizable
import OAI.Computability.VPVNP.FlatteningBlockRank
import Mathlib.Logic.Equiv.Set
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

-- OAI/Computability/VPVNP/SpectralLocalizationCone.lean
section

/-!
# The rational cone used for strict spectral comparison

Appendix A.1 writes a positive element as a sum of differences over nonzero
tensor denominators. Addition can be done over a common tensor denominator,
so a single ordered difference suffices. The witnesses are kept in the
original semiring so they can later be used to recover a restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- The order properties of restriction that enter the localization argument. -/
structure OrderBounds (S : Type*) [CommSemiring S] [Preorder S] : Prop where
  zero_le (a : S) : 0 ≤ a
  one_le {s : S} (hs : s ≠ 0) : 1 ≤ s
  bounded (a : S) : ∃ n : ℕ, a ≤ (n : S)
  add_mono {a b c d : S} : a ≤ b → c ≤ d → a + c ≤ b + d
  mul_mono (t : S) {a b : S} : a ≤ b → t * a ≤ t * b

variable {S A : Type*} [CommSemiring S] [Preorder S] [CommRing A]

/-- An ordered difference with a common nonzero denominator. -/
def FractionPositive (f : S →+* A) (x : A) : Prop :=
  ∃ a b s : S, b ≤ a ∧ s ≠ 0 ∧ x * f s = f a - f b

/-- Addition collects the two denominators and retains the numerator comparison. -/
theorem fractionPositive_add [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (hy : FractionPositive f y) :
    FractionPositive f (x + y) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  obtain ⟨c,d,t,hcd,ht,hy⟩ := hy
  refine ⟨t*a+s*c, t*b+s*d, s*t, H.add_mono (H.mul_mono t hab) (H.mul_mono s hcd),
    mul_ne_zero hs ht, ?_⟩
  simp only [map_mul, map_add]
  linear_combination f t * hx + f s * hy

/-- Multiplication by a tensor fraction preserves the cone. -/
theorem fractionPositive_mul [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (t u : S) (hu : u ≠ 0) (hy : y * f u = f t) :
    FractionPositive f (y * x) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  refine ⟨t*a, t*b, s*u, H.mul_mono t hab, mul_ne_zero hs hu, ?_⟩
  simp only [map_mul]
  calc
    _ = (y * f u) * (x * f s) := by ring
    _ = _ := by rw [hy, hx, mul_sub]

theorem fractionPositive_difference [Nontrivial S] {f : S →+* A} {a b : S} (hab : b ≤ a) :
    FractionPositive f (f a - f b) :=
  ⟨a, b, 1, hab, one_ne_zero, by simp⟩

theorem fractionPositive_one [Nontrivial S] (f : S →+* A) (H : OrderBounds S) :
    FractionPositive f 1 := by
  simpa using fractionPositive_difference (f := f) (H.zero_le 1)

theorem fractionPositive_bound (f : S →+* A) (H : OrderBounds S) (x : A)
    (hx : ∃ a b s : S, s ≠ 0 ∧ x * f s = f a - f b) :
    ∃ n : ℕ, FractionPositive f (n • (1 : A) + x) := by
  obtain ⟨a,b,s,hs,hx⟩ := hx
  obtain ⟨n,hn⟩ := H.bounded b
  have hn' : (n : S) ≤ (n : S)*s := by simpa using H.mul_mono (n : S) (H.one_le hs)
  refine ⟨n, (n : S)*s+a, b, s, ?_, hs, ?_⟩
  · exact (hn.trans hn').trans (by simpa using H.add_mono (le_refl ((n:S)*s)) (H.zero_le a))
  · simp only [nsmul_eq_mul, mul_one, map_add, map_mul, map_natCast, add_mul, hx]
    ring

variable [Nontrivial S] [NoZeroDivisors S] [CharZero S] [Algebra ℚ A]

/-- The order cone in the rational algebra. Positive rational multiples use
the positive denominator of the scalar and its nonnegative integer numerator. -/
def orderCone (f : S →+* A) (H : OrderBounds S) : PointedCone ℚ A where
  carrier := FractionPositive f
  zero_mem' := by
    change FractionPositive f 0
    simpa using fractionPositive_difference (f := f) (le_refl (0 : S))
  add_mem' := fractionPositive_add H
  smul_mem' q x hx := by
    obtain ⟨a,b,s,hab,hs,hx⟩ := hx
    let k := q.val.num.toNat
    have hden : (q.val.den : S) ≠ 0 := Nat.cast_ne_zero.mpr q.val.den_nz
    have hrat := den_mul_algebraMap_eq_num_toNat A q.val q.property
    refine ⟨(k:S)*a, (k:S)*b, (q.val.den:S)*s, H.mul_mono _ hab, mul_ne_zero hden hs, ?_⟩
    change (q.val • x) * _ = _
    simp only [Algebra.smul_def, map_mul, map_natCast]
    calc
      _ = ((q.val.den : A) * algebraMap ℚ A q.val) * (x * f s) := by ring
      _ = _ := by rw [hrat, hx, mul_sub]

@[simp] theorem mem_orderCone (f : S →+* A) (H : OrderBounds S) (x : A) :
    x ∈ orderCone f H ↔ FractionPositive f x := Iff.rfl

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralCompactGap.lean
section

/-!
# Compactness margins for spectral comparison and exact extension

Appendix A.1 turns a pointwise strict comparison into a single integer
margin. In the proof of Theorem 2.4, failure to match every prescribed
generator yields a finite set of generators and a single multiplicative
margin, in one of the two ratio directions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

/-- Monotone semiring homomorphisms, viewed in the ambient space of
real-valued functions on the restriction semiring. -/
def spectrumValues (S : Type*) [CommSemiring S] [Preorder S] : Set (S → ℝ) :=
  {g | ∃ F : S →+* ℝ, Monotone F ∧ ⇑F = g}

theorem spectrumValues_isClosed (S : Type*) [CommSemiring S] [Preorder S] :
    IsClosed (spectrumValues S) := by
  have heq : spectrumValues S = {g : S → ℝ | g 0 = 0 ∧ g 1 = 1 ∧
      (∀ x y, g (x+y) = g x + g y) ∧ (∀ x y, g (x*y) = g x * g y) ∧
      (∀ x y, x ≤ y → g x ≤ g y)} := by
    ext g
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact ⟨F.map_zero, F.map_one, F.map_add, F.map_mul, fun _ _ h => hF h⟩
    · rintro ⟨h₀, h₁, hAdd, hMul, hOrder⟩
      let F : S →+* ℝ :=
        { toFun := g
          map_zero' := h₀
          map_one' := h₁
          map_add' := hAdd
          map_mul' := hMul }
      exact ⟨F, fun _ _ h => hOrder _ _ h, rfl⟩
  rw [heq]
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    (isClosed_eq (continuous_apply 1) continuous_const).inter <|
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (continuous_apply (x+y)) ((continuous_apply x).add (continuous_apply y))).inter <|
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
      (continuous_apply (x*y)) ((continuous_apply x).mul (continuous_apply y))).inter <|
    isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun (_ : x ≤ y) =>
      isClosed_le (continuous_apply x) (continuous_apply y)

/-- Tychonoff compactness for the spectral points of Section 2. Each tensor
coordinate lies between zero and an integer rank bound. -/
theorem spectrumValues_isCompact {S : Type*} [CommSemiring S] [Preorder S]
    (H : OrderBounds S) : IsCompact (spectrumValues S) := by
  choose bound hb using H.bounded
  refine (isCompact_univ_pi fun x : S => isCompact_Icc (a := (0 : ℝ)) (b := bound x)).of_isClosed_subset
    (spectrumValues_isClosed S) ?_
  rintro _ ⟨F, hF, rfl⟩ x _
  exact ⟨by simpa using hF (H.zero_le x), by simpa using hF (hb x)⟩

/-- A uniform integer margin for strict comparison over a compact spectrum,
with the topology of pointwise convergence. -/
theorem compact_strict_comparison_margin {S : Type*} {K : Set (S → ℝ)}
    (hK : IsCompact K) {X Y : S} (h : ∀ F ∈ K, F X < F Y) :
    ∃ b : ℕ, ∀ F ∈ K, ((b : ℝ) + 1) * F X < (b : ℝ) * F Y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, by simp⟩
  let r (F : S → ℝ) := F X / (F Y - F X)
  have hc : ContinuousOn r K := (continuous_apply X).continuousOn.div
    ((continuous_apply Y).sub (continuous_apply X)).continuousOn
    (fun F hF => (sub_pos.mpr (h F hF)).ne')
  obtain ⟨G, _, hG⟩ := hK.exists_isMaxOn hne hc
  obtain ⟨b, hb⟩ := exists_nat_gt (r G)
  refine ⟨b, fun F hF => ?_⟩
  have hlt : r F < b := (hG hF).trans_lt hb
  have hb' := (div_lt_iff₀ (sub_pos.mpr (h F hF))).mp hlt
  linarith

/-- A finite set of generators detects every failure to match the target
values with a uniform relative gap. It can include any specified generators. -/
theorem compact_finite_generator_gap {ι Ω : Type*} [TopologicalSpace Ω] {K : Set Ω}
    (hK : IsCompact K) (value : ι → Ω → ℝ) (target : ι → ℝ)
    (hc : ∀ i, Continuous (value i)) (ht : ∀ i, 0 < target i)
    (hv : ∀ x ∈ K, ∀ i, 0 < value i x)
    (hmismatch : ∀ x ∈ K, ∃ i, value i x ≠ target i)
    (required : Finset ι) :
    ∃ G : Finset ι, required ⊆ G ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∃ i ∈ G, 1 + δ ≤ value i x / target i ∨ 1 + δ ≤ target i / value i x := by
  classical
  let I := ι × {δ : ℝ // 0 < δ}
  let U (p : I) := {x | (1 + p.2.val) * target p.1 < value p.1 x} ∪
    {x | (1 + p.2.val) * value p.1 x < target p.1}
  have hopen (p : I) : IsOpen (U p) :=
    (isOpen_lt continuous_const (hc p.1)).union
      (isOpen_lt (continuous_const.mul (hc p.1)) continuous_const)
  have hcover : K ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨i, hi⟩ := hmismatch x hx
    rcases lt_or_gt_of_ne hi with h | h
    · have hr : 1 < target i / value i x := (one_lt_div (hv x hx i)).mpr h
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hr
      refine mem_iUnion.mpr ⟨(i, ⟨c - 1, sub_pos.mpr hc₁⟩), Or.inr ?_⟩
      change (1 + (c - 1)) * value i x < target i
      simpa using (lt_div_iff₀ (hv x hx i)).mp hc₂
    · have hr : 1 < value i x / target i := (one_lt_div (ht i)).mpr h
      obtain ⟨c, hc₁, hc₂⟩ := exists_between hr
      refine mem_iUnion.mpr ⟨(i, ⟨c - 1, sub_pos.mpr hc₁⟩), Or.inl ?_⟩
      change (1 + (c - 1)) * target i < value i x
      simpa using (lt_div_iff₀ (ht i)).mp hc₂
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : K = ∅ := by simpa using hs
    exact ⟨required, Finset.Subset.refl _, 1, by norm_num, by simp [this]⟩
  let δ := s.inf' hne fun p => p.2.val
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun p _ => p.2.property
  refine ⟨required ∪ s.image Prod.fst, Finset.subset_union_left, δ, hδ, fun x hx => ?_⟩
  obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.mp (hs hx)
  have hδp : δ ≤ p.2.val := Finset.inf'_le _ hp
  refine ⟨p.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), ?_⟩
  rcases hxU with h | h
  · exact Or.inl ((add_le_add_right hδp 1).trans ((lt_div_iff₀ (ht p.1)).mpr h).le)
  · exact Or.inr ((add_le_add_right hδp 1).trans ((lt_div_iff₀ (hv x hx p.1)).mpr h).le)

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralCatalyst.lean
section

/-!
# Removing additive slack in strict spectral comparison

Appendix A.1 obtains a comparison with a common summand after clearing
denominators. Trading multiple copies absorbs that summand and leaves a
single multiplicative catalyst. Its size bounds the number of copies needed
for all tensor powers simultaneously.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

variable {S : Type*} [CommSemiring S] [Preorder S] (H : OrderBounds S)
include H

private theorem copy_trade {u v w : S} (h : u + w ≤ v + w) (q : ℕ) :
    (q : S) * u + w ≤ (q : S) * v + w := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      _ = (q : S) * u + (u + w) := by push_cast; ring
      _ ≤ (q : S) * u + (v + w) := H.add_mono le_rfl h
      _ = v + ((q : S) * u + w) := by ring
      _ ≤ v + ((q : S) * v + w) := H.add_mono le_rfl ih
      _ = _ := by push_cast; ring

private theorem one_le_product {u v : S} (hu : 1 ≤ u) (hv : 1 ≤ v) : 1 ≤ u * v :=
  hu.trans (by simpa using H.mul_mono u hv)

private theorem one_le_succ (n : ℕ) : (1 : S) ≤ (n : S) + 1 := by
  simpa using H.add_mono (H.zero_le (n : S)) (le_rfl (a := (1 : S)))

/-- A common summand in the comparison between `(b+1)cX` and `bcY` can
be traded away by taking `q` copies, with `q c Y` large enough to cover it. -/
theorem remove_additive_slack {x y c w : S} (hc : c ≠ 0) (hy : y ≠ 0) (b : ℕ)
    (h : c * (((b : S) + 1) * x) + w ≤ c * ((b : S) * y) + w) :
    ∃ D : S, 1 ≤ D ∧ D * x ≤ D * y := by
  obtain ⟨r, hr⟩ := H.bounded w
  let q := r + 1
  have hq : (1 : S) ≤ q := by simpa [q] using one_le_succ H r
  have hcy := one_le_product H (H.one_le hc) (H.one_le hy)
  have hw : w ≤ (q : S) * (c * y) := calc
    w ≤ (r : S) := hr
    _ ≤ (q : S) := by simpa [q] using H.add_mono (le_rfl (a := (r : S))) (H.zero_le 1)
    _ ≤ _ := by simpa using H.mul_mono (q : S) hcy
  let D := (q : S) * ((b : S) + 1) * c
  refine ⟨D, one_le_product H (one_le_product H hq (one_le_succ H b)) (H.one_le hc), ?_⟩
  calc
    D * x = (q : S) * (c * (((b : S) + 1) * x)) := by dsimp [D]; ring
    _ ≤ (q : S) * (c * (((b : S) + 1) * x)) + w := by
      simpa using H.add_mono (le_rfl (a := (q : S) * (c * (((b : S) + 1) * x)))) (H.zero_le w)
    _ ≤ (q : S) * (c * ((b : S) * y)) + w := copy_trade H h q
    _ ≤ (q : S) * (c * ((b : S) * y)) + (q : S) * (c * y) := H.add_mono le_rfl hw
    _ = D * y := by dsimp [D]; ring

/-- The same catalyst can be reused once per factor of a tensor power. -/
theorem catalyst_powers {x y D : S} (h : D * x ≤ D * y) (m : ℕ) :
    D * x ^ m ≤ D * y ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      D * x ^ (m + 1) = x ^ m * (D * x) := by rw [pow_succ]; ring
      _ ≤ x ^ m * (D * y) := H.mul_mono _ h
      _ = y * (D * x ^ m) := by ring
      _ ≤ y * (D * y ^ m) := H.mul_mono _ ih
      _ = D * y ^ (m + 1) := by rw [pow_succ]; ring

/-- The catalyst is bounded by a natural number independent of the power. -/
theorem catalyst_uniform_bound {x y D : S} (hD : 1 ≤ D) (h : D * x ≤ D * y) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, x ^ m ≤ (K : S) * y ^ m := by
  obtain ⟨r, hr⟩ := H.bounded D
  refine ⟨r + 1, by omega, ?_⟩
  intro m
  calc
    x ^ m ≤ D * x ^ m := by simpa [mul_comm] using H.mul_mono (x ^ m) hD
    _ ≤ D * y ^ m := catalyst_powers H h m
    _ ≤ (r : S) * y ^ m := by simpa [mul_comm] using H.mul_mono (y ^ m) hr
    _ ≤ _ := by
      have hsucc : (r : S) ≤ (r : S) + 1 := by
        simpa using H.add_mono (le_rfl (a := (r : S))) (H.zero_le 1)
      simpa [mul_comm] using H.mul_mono (y ^ m) hsucc

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TensorRestrictionSemiring.lean
section

/-!
# The restriction semiring on a finite party set

The direct sum and parallel tensor product of arrays make their mutual
restriction classes into a commutative semiring. The natural number `n`
is represented by the all-party diagonal with `n` entries. A nonzero array
restricts to the unit, and the product of its local dimensions gives a
natural number that restricts to the array. These are the order bounds
used in Appendix A.1 of *VP and VNP differ over every field*.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

private theorem add_swap (a b : RestrictionClass k J) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun T U => Quotient.sound (directSum_comm_mutual T U)

omit [Nonempty J] in
private theorem mul_swap (a b : RestrictionClass k J) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun T U => Quotient.sound (tensorProduct_comm_mutual T U)

private theorem mul_distrib (a b c : RestrictionClass k J) :
    a * (b + c) = a*b + a*c :=
  Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (tensorProduct_directSum_mutual T U V)

private theorem diagonal_succ (n : ℕ) :
    (ofTensor (diagonal (Fin (n+1))) : RestrictionClass k J) = ofTensor (diagonal (Fin n)) + 1 := by
  calc
    _ = ofTensor (diagonal (Fin n ⊕ Fin 1)) :=
      (ofTensor_eq_iff _ _).2 (diagonal_reindex_mutual finSumFinEquiv.symm)
    _ = ofTensor (directSum (diagonal (Fin n)) (diagonal (Fin 1))) :=
      (ofTensor_eq_iff _ _).2 (diagonal_sum_mutual _ _)
    _ = _ := congrArg (ofTensor (diagonal (Fin n)) + ·) ((ofTensor_eq_iff _ _).2 diagonal_unit_mutual)

noncomputable instance : CommSemiring (RestrictionClass k J) where
  nsmul := nsmulRec
  natCast n := ofTensor (diagonal (Fin n))
  natCast_zero := rfl
  natCast_succ := diagonal_succ
  add_assoc a b c := Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (directSum_assoc_mutual T U V)
  add_comm := add_swap
  add_zero a := Quotient.inductionOn a fun T => Quotient.sound (directSum_zero_mutual T)
  zero_add a := (add_swap 0 a).trans (Quotient.inductionOn a fun T => Quotient.sound (directSum_zero_mutual T))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (tensorProduct_assoc_mutual T U V)
  mul_comm := mul_swap
  mul_one a := Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_unit_mutual T)
  one_mul a := (mul_swap 1 a).trans (Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_unit_mutual T))
  mul_zero a := Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_zero_mutual T)
  zero_mul a := (mul_swap 0 a).trans (Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_zero_mutual T))
  left_distrib := mul_distrib
  right_distrib a b c := by rw [mul_swap (a+b), mul_distrib, mul_swap c a, mul_swap c b]

@[simp] theorem ofTensor_diagonal_fin (n : ℕ) :
    ofTensor (diagonal (Fin n)) = (n : RestrictionClass k J) := rfl

@[simp] theorem ofTensor_eq_zero_iff (T : Tensor.{u,v,0} k J) :
    ofTensor T = 0 ↔ T.coeff = 0 := by
  change ofTensor T = ofTensor (diagonal (Fin 0)) ↔ _
  rw [ofTensor_eq_iff, zero_restricts_iff, and_iff_right (restricts_zero T)]

instance : Nontrivial (RestrictionClass k J) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have hz := (ofTensor_eq_zero_iff (k := k) (J := J) unit).1 h
  exact one_ne_zero (α := k) (congrFun hz (fun _ => PUnit.unit))

/-- Nonzero coefficient witnesses in the two factors combine into one in their product. -/
instance : NoZeroDivisors (RestrictionClass k J) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    rw [← ofTensor_tensorProduct, ofTensor_eq_zero_iff, ofTensor_eq_zero_iff, ofTensor_eq_zero_iff]
    contrapose!
    rintro ⟨hT, hU⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hU
    exact Function.ne_iff.mpr ⟨fun j => (x j, y j), mul_ne_zero hx hy⟩

/-- Rank bounds and monotonicity under independent restrictions supply all
the order hypotheses of strict spectral comparison. -/
theorem orderBounds : Spectral.OrderBounds (RestrictionClass k J) where
  zero_le a := Quotient.inductionOn a restricts_zero
  one_le {a} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    exact fun h => restricts_unit_of_ne_zero T (fun hT => h ((ofTensor_eq_zero_iff T).2 hT))
  bounded a := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    exact ⟨_, diagonal_restricts_of_card T⟩
  add_mono {a b c d} := by
    obtain ⟨A, rfl⟩ := ofTensor_surjective a
    obtain ⟨B, rfl⟩ := ofTensor_surjective b
    obtain ⟨C, rfl⟩ := ofTensor_surjective c
    obtain ⟨D, rfl⟩ := ofTensor_surjective d
    exact fun h g => directSum_restricts h g
  mul_mono t {a b} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective t
    obtain ⟨A, rfl⟩ := ofTensor_surjective a
    obtain ⟨B, rfl⟩ := ofTensor_surjective b
    exact fun h => (Restricts.refl T).tensorProduct h

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TensorRestrictionSpectrum.lean
section

/-!
# Spectral points on the semiring of tensor restriction classes

A spectral point is constant on each class of mutually restricting tensors.
Its real values define a monotone semiring homomorphism on the quotient.
Conversely, monotonicity bounds the values of such a homomorphism below by
zero, so its evaluations on tensor representatives form a spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Real-valued evaluation of a spectral point on restriction classes. -/
noncomputable def ofSpectralPoint (F : SpectralPoint k J) : RestrictionClass k J →+* ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value T : ℝ))
    (fun _ _ h ↦ congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (F.value_eq_of_mutual h))
  map_zero' := by
    change (F.value (diagonal (Fin 0)) : ℝ) = 0
    simp [F.value_diagonal_fin]
  map_one' := by
    change (F.value unit : ℝ) = 1
    simp [F.value_unit]
  map_add' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (directSum T U) : ℝ) = (F.value T : ℝ) + F.value U
    rw [F.value_directSum, NNReal.coe_add]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (tensorProduct T U) : ℝ) = (F.value T : ℝ) * F.value U
    rw [F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem ofSpectralPoint_ofTensor (F : SpectralPoint k J) (T : Tensor.{u,v,0} k J) :
    ofSpectralPoint F (ofTensor T) = (F.value T : ℝ) := rfl

theorem ofSpectralPoint_monotone (F : SpectralPoint k J) : Monotone (ofSpectralPoint F) := by
  intro a b hab
  obtain ⟨T, rfl⟩ := ofTensor_surjective a
  obtain ⟨U, rfl⟩ := ofTensor_surjective b
  exact F.monotone ((ofTensor_le_iff T U).1 hab)

/-- Evaluate a monotone real-valued semiring homomorphism on tensor representatives. -/
noncomputable def toSpectralPoint (f : RestrictionClass k J →+* ℝ) (hf : Monotone f) :
    SpectralPoint k J where
  value T := ⟨f (ofTensor T), by simpa using hf (orderBounds.zero_le (ofTensor T))⟩
  monotone h := hf ((ofTensor_le_iff _ _).2 h)
  value_unit := NNReal.eq f.map_one
  value_zero T hT := NNReal.eq (show f (ofTensor T) = 0 by rw [(ofTensor_eq_zero_iff T).2 hT, map_zero])
  value_directSum T U := NNReal.eq (f.map_add (ofTensor T) (ofTensor U))
  value_tensorProduct T U := NNReal.eq (f.map_mul (ofTensor T) (ofTensor U))

@[simp] theorem coe_toSpectralPoint_value (f : RestrictionClass k J →+* ℝ) (hf : Monotone f)
    (T : Tensor.{u,v,0} k J) : ((toSpectralPoint f hf).value T : ℝ) = f (ofTensor T) := rfl

/-- The two descriptions of the tensor spectrum agree point by point. -/
noncomputable def spectralPointEquiv :
    SpectralPoint k J ≃ {f : RestrictionClass k J →+* ℝ // Monotone f} where
  toFun F := ⟨ofSpectralPoint F, ofSpectralPoint_monotone F⟩
  invFun f := toSpectralPoint f.val f.property
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    apply RingHom.ext
    intro a
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    rfl

/-- One spectral point distinguishes every pair of distinct natural-number classes. -/
theorem charZeroOfSpectralPoint (F : SpectralPoint k J) : CharZero (RestrictionClass k J) :=
  (ofSpectralPoint F).charZero

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SubpartyNormalization.lean
section

/-!
# Normalizing a spectral point on fewer parties

Lemma 2.3 of *VP and VNP differ over every field* embeds tensors on the used
parties by trivial legs outside them. Raising the old values to the reciprocal
of the embedded diagonal exponent makes their direct sums additive and thus
defines a spectral point on the smaller set.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {I : Type v} {O : Type w} [Field k] [Fintype I] [Nonempty I]
  [Fintype O] (F : SpectralPoint k (I ⊕ O))

/-- The old value on trivial extensions descends to the restriction classes
on the smaller party set. -/
noncomputable def embeddedValue : RestrictionClass k I →*₀ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value (trivialExtension O T) : ℝ))
    (fun _ _ h ↦ congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) <| F.value_eq_of_mutual
      ⟨trivialExtension_restricts h.1, trivialExtension_restricts h.2⟩)
  map_one' := by
    change (F.value (trivialExtension O unit) : ℝ) = 1
    rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.coe_one]
  map_zero' := by
    change (F.value (trivialExtension O (diagonal (Fin 0))) : ℝ) = 0
    rw [F.value_zero, NNReal.coe_zero]
    funext c
    simp [trivialExtension, diagonal]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (trivialExtension O (tensorProduct T U)) : ℝ) =
      (F.value (trivialExtension O T) : ℝ) * (F.value (trivialExtension O U) : ℝ)
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem embeddedValue_ofTensor (T : Tensor.{u, v, 0} k I) :
    F.embeddedValue (ofTensor T) = F.value (trivialExtension O T) := rfl

private theorem embeddedValue_nonneg (x : RestrictionClass k I) : 0 ≤ F.embeddedValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact (F.value _).coe_nonneg

private theorem embeddedValue_summand (x y : RestrictionClass k I) :
    F.embeddedValue x ≤ F.embeddedValue (x + y) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact F.monotone (trivialExtension_restricts (directSum_restricts_left T U))

private theorem embeddedValue_add_le (x y : RestrictionClass k I) :
    F.embeddedValue (x + y) ≤ F.embeddedValue x + F.embeddedValue y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact_mod_cast (F.monotone (trivialExtension_directSum T U)).trans_eq (F.value_directSum _ _)

/-- Base-two logarithm of the value of the embedded two-dimensional diagonal. -/
noncomputable def subpartyExponent : ℝ := Real.log (F.embeddedValue 2) / Real.log 2

/-- The power law for local diagonal tensors on the used parties. -/
theorem embeddedValue_natCast {q : ℕ} (hq : 0 < q) :
    F.embeddedValue q = (q : ℝ) ^ F.subpartyExponent := by
  let g := F.embeddedValue.toMonoidHom.comp (Nat.castRingHom (RestrictionClass k I)).toMonoidHom
  have hg : Monotone g := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    change F.embeddedValue a ≤ F.embeddedValue (↑(a+c))
    simpa only [Nat.cast_add] using F.embeddedValue_summand a c
  exact monotone_dimension_power_law g hg hq

/-- The smaller-party spectral point, with the local diagonal normalized to
dimension. Its evaluations include every tensor supported on the used parties. -/
noncomputable def subpartyNormalization (hpos : 0 < F.subpartyExponent) : SpectralPoint k I where
  value T := F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹
  monotone h :=
    NNReal.rpow_le_rpow (F.monotone (trivialExtension_restricts h)) (inv_nonneg.mpr hpos.le)
  value_unit := by rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.one_rpow]
  value_zero T hT := by
    rw [F.value_zero, NNReal.zero_rpow (inv_pos.mpr hpos).ne']
    funext c
    exact congrFun hT _
  value_tensorProduct T U := by
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.mul_rpow]
  value_directSum T U := by
    apply NNReal.eq
    simp only [NNReal.coe_rpow, NNReal.coe_add]
    apply Spectral.normalized_multiplicative_value_add F.embeddedValue F.embeddedValue_nonneg
      F.embeddedValue_summand F.embeddedValue_add_le hpos _ (ofTensor T) (ofTensor U)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hpos.ne']
    · exact F.embeddedValue_natCast hn

@[simp] theorem subpartyNormalization_value (hpos : 0 < F.subpartyExponent)
    (T : Tensor.{u, v, 0} k I) :
    (F.subpartyNormalization hpos).value T =
      F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹ := rfl

omit [Nonempty I] in
/-- Keeping an old wire and adding trivial legs agrees with the same wire
between the included endpoints. -/
private theorem trivialExtension_wire (a b : I) (D : Type) [Fintype D] :
    Restricts (trivialExtension O (wire (k := k) a b D)) (wire (.inl a) (.inl b) D) ∧
    Restricts (wire (.inl a) (.inl b) D) (trivialExtension O (wire (k := k) a b D)) := by
  let e (j : I ⊕ O) :
      (wire (k := k) (Sum.inl a) (Sum.inl b) D).Basis j ≃
        (trivialExtension O (wire (k := k) a b D)).Basis j :=
    match j with
    | .inl i =>
      { toFun := fun x ↦ ⟨fun h ↦ x.1 (congrArg Sum.inl h), fun h ↦ x.2 (congrArg Sum.inl h)⟩
        invFun := fun x ↦ ⟨fun h ↦ x.1 (Sum.inl.inj h), fun h ↦ x.2 (Sum.inl.inj h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    | .inr o =>
      { toFun := fun _ ↦ .unit
        invFun := fun _ ↦ ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
        left_inv := fun x ↦ Prod.ext (funext fun h ↦ nomatch h) (funext fun h ↦ nomatch h)
        right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro c
  rfl

/-- Each wire on the used parties is a restriction of their local diagonal. -/
theorem wireDistance_le_subpartyExponent (a b : I) :
    F.wireDistance (.inl a) (.inl b) ≤ F.subpartyExponent := by
  have hval : F.wireDimension (.inl a) (.inl b) 2 ≤ F.embeddedValue 2 := by
    change (F.value (wire (.inl a) (.inl b) (Fin 2)) : ℝ) ≤
      F.value (trivialExtension O (diagonal (Fin 2)))
    rw [← F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2))]
    exact F.monotone (trivialExtension_restricts (diagonal_restricts_wire a b (Fin 2)))
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : 1 < (2 : ℝ))).le
  exact Real.log_le_log (zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide))) hval

/-- All wire distances are scaled by the same positive reciprocal diagonal
exponent upon passing to the smaller spectrum. -/
theorem subpartyNormalization_wireDistance (hpos : 0 < F.subpartyExponent) (a b : I) :
    (F.subpartyNormalization hpos).wireDistance a b =
      F.wireDistance (.inl a) (.inl b) / F.subpartyExponent := by
  change Real.log ((F.subpartyNormalization hpos).value (wire a b (Fin 2))) / Real.log 2 =
    (Real.log (F.value (wire (.inl a) (.inl b) (Fin 2))) / Real.log 2) / F.subpartyExponent
  rw [subpartyNormalization_value, F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2)),
    NNReal.coe_rpow, Real.log_rpow]
  · ring
  · exact zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide : 0 < 2))

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/StarEmbedding.lean
section

/-!
# Embedded old tensor classes

Adjoining the trivial center leg preserves parallel products and reflects
local restrictions. The old factors in a monomial of Theorem 2.4 can thus
be multiplied in the old party set, then embedded as one tensor class.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Embedding an old tensor induces a multiplicative map on restriction
classes which also preserves zero. -/
noncomputable def embedOldClass : RestrictionClass k J →*₀ RestrictionClass k (Option J) where
  toFun := Quotient.map embedOld fun _ _ h ↦ ⟨embedOld_restricts h.1, embedOld_restricts h.2⟩
  map_zero' := by
    change ofTensor (embedOld (diagonal (Fin 0))) = 0
    apply (ofTensor_eq_zero_iff _).2
    funext x
    simp [embedOld, diagonal]
  map_one' := by
    change ofTensor (embedOld unit) = ofTensor unit
    apply (ofTensor_eq_iff _ _).2
    let e (j : Option J) : (unit (k := k) (J := Option J)).Basis j ≃ (embedOld (unit.{u,v,0} (k := k) (J := J))).Basis j :=
      match j with
      | none => Equiv.refl _
      | some _ => Equiv.refl _
    exact restricts_of_reindex e (fun _ ↦ rfl)
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    exact (ofTensor_eq_iff _ _).2 (embedOld_product_mutual T U)

@[simp] theorem embedOldClass_ofTensor (T : Tensor.{u,v,0} k J) :
    embedOldClass (ofTensor T) = ofTensor (embedOld T) := rfl

/-- Embedding a trivial center leg preserves and reflects restriction. To
reflect a restriction, contract the demand with the unit covector and pull
it back to the singleton center basis of the supply. -/
@[simp] theorem embedOldClass_le_iff (x y : RestrictionClass k J) :
    embedOldClass x ≤ embedOldClass y ↔ x ≤ y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  change Restricts (embedOld U) (embedOld T) ↔ Restricts U T
  refine ⟨?_, embedOld_restricts⟩
  intro h
  obtain ⟨ξ, hξ⟩ := contractCenter_restricts h (fun _ ↦ 1)
  rw [contractCenter_embedOld_one] at hξ
  exact (restricts_contractCenter_embedOld U ξ).trans hξ

/-- Adjoining a trivial leg is faithful on tensor restriction classes. -/
theorem embedOldClass_injective : Function.Injective (embedOldClass (k := k) (J := J)) := by
  intro x y h
  exact le_antisymm ((embedOldClass_le_iff _ _).1 h.le) ((embedOldClass_le_iff _ _).1 h.ge)

/-- The concrete product indexed by `Fin n` represents the `n`-th power
in the semiring of restriction classes. -/
@[simp] theorem ofTensor_tensorPowerFin (n : ℕ) (T : Tensor.{u,v,0} k J) :
    ofTensor (tensorPowerFin n T) = ofTensor T ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ofTensor (tensorPowerFin 0 T) = ofTensor unit
    apply (ofTensor_eq_iff _ _).2
    apply restricts_of_reindex (fun j ↦ Equiv.ofUnique PUnit (Fin 0 → T.Basis j))
    intro x
    simp [tensorPowerFin, unit]
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofTensor_tensorProduct]
    apply (ofTensor_eq_iff _ _).2
    apply restricts_of_reindex (fun j ↦ Fin.consEquiv (fun _ : Fin (n + 1) ↦ T.Basis j))
    intro x
    change (j : J) → T.Basis j × (Fin n → T.Basis j) at x
    change T.coeff (fun j ↦ (x j).1) * (∏ i, T.coeff (fun j ↦ (x j).2 i)) = _
    change _ = ∏ i, T.coeff (fun j ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ T.Basis j) (x j).1 (x j).2 i)
    rw [Fin.prod_univ_succ]
    simp

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MotifWirePowers.lean
section

/-!
# Width arithmetic for binary wire networks

A wire of width `w` has `2 ^ w` index values. Concatenating two indices at
both endpoints multiplies the corresponding networks under tensor product.
This realizes repetitions of a motif as ordinary powers of its restriction
class, including for loops and repeated edges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} {E : Type} [Field k] [Fintype J] [Fintype E]

/-- The restriction class of a graph with an integer bit width at each edge. -/
noncomputable def binaryNetworkClass (a b : E → J) (w : E → ℕ) : RestrictionClass k J :=
  ofTensor (wireNetwork a b (fun e ↦ Fin (2 ^ w e)))

private def joinBasis (a b : E → J) {I U R : E → Type}
    [∀ e, Fintype (I e)] [∀ e, Fintype (U e)] [∀ e, Fintype (R e)]
    (f : ∀ e, I e × U e ≃ R e) (j : J) :
    (tensorProduct (wireNetwork (k := k) a b I) (wireNetwork a b U)).Basis j ≃
      (wireNetwork (k := k) a b R).Basis j where
  toFun x := ⟨fun e h ↦ f e (x.1.1 e h, x.2.1 e h), fun e h ↦ f e (x.1.2 e h, x.2.2 e h)⟩
  invFun x :=
    (⟨fun e h ↦ ((f e).symm (x.1 e h)).1, fun e h ↦ ((f e).symm (x.2 e h)).1⟩,
     ⟨fun e h ↦ ((f e).symm (x.1 e h)).2, fun e h ↦ ((f e).symm (x.2 e h)).2⟩)
  left_inv x := by
    rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp
    rfl
  right_inv x := by
    rcases x with ⟨_, _⟩
    simp
    rfl

private theorem multiply_indicators {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : R ↔ P ∧ Q) :
    (if P then (1 : k) else 0) * (if Q then 1 else 0) = (if R then 1 else 0) := by
  split_ifs <;> simp_all

/-- Adding widths pointwise amounts to taking the tensor product. -/
theorem binaryNetworkClass_add (a b : E → J) (w u : E → ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ w e + u e) =
      binaryNetworkClass a b w * binaryNetworkClass a b u := by
  classical
  let f (e : E) : Fin (2 ^ w e) × Fin (2 ^ u e) ≃ Fin (2 ^ (w e + u e)) :=
    finProdFinEquiv.trans (finCongr (pow_add 2 (w e) (u e)).symm)
  apply (ofTensor_eq_iff _ _).2
  apply restricts_of_reindex (joinBasis (k := k) a b f)
  intro x
  simp only [tensorProduct, wireNetwork, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have h : ((joinBasis (k := k) a b f (a e)) (x (a e))).1 e rfl =
      ((joinBasis (k := k) a b f (b e)) (x (b e))).2 e rfl ↔
      (x (a e)).1.1 e rfl = (x (b e)).1.2 e rfl ∧ (x (a e)).2.1 e rfl = (x (b e)).2.2 e rfl := by
    change f e (_, _) = f e (_, _) ↔ _
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  exact @multiply_indicators k _ _ _ _ (Classical.propDecidable _) (Classical.propDecidable _)
    (Classical.propDecidable _) h

/-- Width zero gives the tensor unit. -/
theorem binaryNetworkClass_zero (a b : E → J) :
    binaryNetworkClass (k := k) a b (fun _ ↦ 0) = 1 := by
  classical
  change ofTensor (wireNetwork (k := k) a b (fun _ ↦ Fin 1)) = ofTensor unit
  apply (ofTensor_eq_iff _ _).2
  let f (j : J) : PUnit ≃ ((e : E) → j = a e → Fin 1) × ((e : E) → j = b e → Fin 1) :=
    { toFun := fun _ ↦ edgeAssignment a b (I := fun _ ↦ Fin 1) (fun _ ↦ 0) j
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  apply restricts_of_reindex f
  intro x
  symm
  apply Finset.prod_eq_one
  intro e _
  exact ite_eq_left (Subsingleton.elim _ _)

variable [Nonempty J]

/-- Repeating all edge widths `n` times gives the `n`th power of the class. -/
theorem binaryNetworkClass_pow (a b : E → J) (w : E → ℕ) (n : ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ n * w e) = binaryNetworkClass a b w ^ n := by
  induction n with
  | zero => simp [binaryNetworkClass_zero]
  | succ n ih => simp only [Nat.succ_mul, binaryNetworkClass_add, ih, pow_succ]

/-- The widths accumulated by a finite family of motifs give the product
of the corresponding restriction classes. -/
theorem binaryNetworkClass_sum {ι : Type*} (a b : E → J) (S : Finset ι) (ws : ι → E → ℕ) :
    binaryNetworkClass (k := k) a b (fun e ↦ ∑ i ∈ S, ws i e) =
      ∏ i ∈ S, binaryNetworkClass a b (ws i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [binaryNetworkClass_zero]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi, binaryNetworkClass_add, ih]

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MotifOrdinarySum.lean
section

/-!
# From a restriction by a direct sum to an ordinary sum of images

The base identities in Theorem 6.1 use one local linear map per party for
each summand. A restriction from the direct sum supplies these maps by
restricting the original matrices to each summand's coordinate block.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

open RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- A finite direct sum dominating the demand yields an ordinary sum identity
with exactly the same indices, in the demand's given coordinate spaces. -/
theorem ordinary_sum_of_class_le_finset {ι : Type*} (s : Finset ι)
    (X : Tensor.{u,v,0} k J) (Y : ι → Tensor.{u,v,0} k J)
    (h : ofTensor X ≤ ∑ i ∈ s, ofTensor (Y i)) :
    ∃ L : ∀ i j, X.Basis j → (Y i).Basis j → k, X.coeff = ∑ i ∈ s, applyLocal (L i) (Y i).coeff := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    simp only [Finset.sum_empty] at h ⊢
    exact ⟨fun _ _ _ _ => 0, (zero_restricts_iff X).1 h⟩
  | insert a s ha ih =>
    obtain ⟨U, hU⟩ := ofTensor_surjective (∑ i ∈ s, ofTensor (Y i))
    rw [Finset.sum_insert ha, ← hU, ← ofTensor_directSum] at h
    obtain ⟨M, hM⟩ := (ofTensor_le_iff _ _).1 h
    let left := fun j c b => M j c (Sum.inl b)
    let right := fun j c b => M j c (Sum.inr b)
    let R : Tensor.{u,v,0} k J := .mk X.Basis X.finiteBasis (applyLocal right U.coeff)
    have hR : ofTensor R ≤ ∑ i ∈ s, ofTensor (Y i) := hU ▸ ⟨right, rfl⟩
    obtain ⟨N, hN⟩ := ih R hR
    let L := Function.update N a left
    refine ⟨L, ?_⟩
    calc
      X.coeff = applyLocal left (Y a).coeff + R.coeff :=
        hM.symm.trans (applyLocal_directSum (Y a) U M)
      _ = applyLocal (L a) (Y a).coeff + ∑ i ∈ s, applyLocal (L i) (Y i).coeff := by
        rw [hN]
        congr 1
        · simp [L]
        · exact Finset.sum_congr rfl fun i hi => by simp [L, ne_of_mem_of_not_mem hi ha]
      _ = _ := by rw [Finset.sum_insert ha]

/-- The direct-sum restriction in the fixed-motif comparison gives one
ordinary summand for each supply tensor. -/
theorem ordinary_sum_of_class_le {ι : Type*} [Fintype ι]
    (X : Tensor.{u,v,0} k J) (Y : ι → Tensor.{u,v,0} k J)
    (h : ofTensor X ≤ ∑ i, ofTensor (Y i)) :
    ∃ L : ∀ i j, X.Basis j → (Y i).Basis j → k, X.coeff = ∑ i, applyLocal (L i) (Y i).coeff :=
  ordinary_sum_of_class_le_finset Finset.univ X Y h

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ConfigurationClosure.lean
section

/-! # Closure of finite wire configurations under coordinatewise limits

Any assignment of the finite label set to ambient parties factors through a
surjection onto a numbered set of used parties. Their numbering may vary, but
there are only finitely many possible numbers and maps. Separating the used
parties from their complement allows the spectrum to be normalized on them.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open Filter Set
open scoped Topology

private abbrev PartyPattern (ι : Type*) [Fintype ι] :=
  (n : Fin (Fintype.card ι + 1)) × {f : ι → Fin n.val // Function.Surjective f}

private theorem exists_party_pattern {ι J : Type*} [Fintype ι] (f : ι → J) :
    ∃ p : PartyPattern ι, ∃ e : (Fin p.1.val ⊕ ((Set.range f)ᶜ : Set J)) ≃ J,
      ∀ i, e (.inl (p.2.1 i)) = f i := by
  classical
  let used := Set.range f
  let : Fintype used := Fintype.ofFinite used
  let e := Fintype.equivFin used
  let g := e ∘ Set.rangeFactorization f
  have hg : Function.Surjective g := e.surjective.comp Set.rangeFactorization_surjective
  have hcard : Fintype.card used ≤ Fintype.card ι :=
    Fintype.card_le_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  refine ⟨⟨⟨Fintype.card used, by omega⟩, g, hg⟩,
    (Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.Set.sumCompl used), ?_⟩
  intro i
  simp [g, used]

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

private theorem normalize_realization {d : ι → ι → ℝ} (w : WireRealization k d)
    {a b : ι} (hab : d a b ≠ 0) :
    ∃ p : PartyPattern ι, SpectralPoint.Realizes k p.2.1 (fun i ↦ d i.1 i.2) := by
  classical
  obtain ⟨p, e, he⟩ := exists_party_pattern w.label
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  let : Fintype ((range w.label)ᶜ : Set w.Parties) := Fintype.ofFinite _
  let H := w.spectrum.relabel e
  have hwire (i j : ι) : H.wireDistance (.inl (p.2.1 i)) (.inl (p.2.1 j)) =
      w.spectrum.wireDistance (w.label i) (w.label j) := by
    rw [show H = w.spectrum.relabel e from rfl, w.spectrum.wireDistance_relabel, he, he]
  have hpos : 0 < H.subpartyExponent := by
    have hw : 0 < w.spectrum.wireDistance (w.label a) (w.label b) := by
      refine lt_of_le_of_ne (w.spectrum.wireDistance_nonneg _ _) ?_
      intro hz
      exact hab (by rw [w.distances, ← hz, mul_zero])
    rw [← hwire] at hw
    exact hw.trans_le (H.wireDistance_le_subpartyExponent _ _)
  refine ⟨p, H.subpartyNormalization hpos, w.scale * H.subpartyExponent,
    mul_pos w.scale_pos hpos, ?_⟩
  rintro ⟨i, j⟩
  dsimp only
  rw [H.subpartyNormalization_wireDistance hpos, hwire, w.distances]
  field_simp [hpos.ne']

omit [Fintype ι] in
/-- Lemma 2.3. A coordinatewise limit of realizable wire configurations on a
fixed finite label set is realizable at a common positive scale. -/
theorem RealizableUpToScale.limit [Finite ι] {d : ι → ι → ℝ} (seq : ℕ → ι → ι → ℝ)
    (hseq : ∀ m, RealizableUpToScale k (seq m))
    (hlim : ∀ i j, Tendsto (fun m ↦ seq m i j) atTop (𝓝 (d i j))) : RealizableUpToScale k d := by
  classical
  let := Fintype.ofFinite ι
  by_cases hzero : ∀ i j, d i j = 0
  · obtain ⟨w⟩ := hseq 0
    let center : w.Parties := Classical.ofNonempty
    exact ⟨{
      Parties := w.Parties
      spectrum := w.spectrum
      label := fun _ ↦ center
      scale := 1
      scale_pos := zero_lt_one
      distances := fun i j ↦ by rw [hzero, w.spectrum.wireDistance_self, mul_zero] }⟩
  obtain ⟨a, ha⟩ := not_forall.mp hzero
  obtain ⟨b, hab⟩ := not_forall.mp ha
  have : Nonempty ι := ⟨a⟩
  have hd : (fun i : ι × ι ↦ d i.1 i.2) ≠ 0 := fun h ↦ hab (congrFun h (a, b))
  have hpatterns : ∃ᶠ m in atTop, ∃ p : PartyPattern ι,
      SpectralPoint.Realizes k p.2.1 (fun i ↦ seq m i.1 i.2) := by
    apply ((hlim a b).eventually_ne hab).frequently.mono
    intro m hm
    obtain ⟨w⟩ := hseq m
    exact normalize_realization w hm
  obtain ⟨p, G, t, ht, heq⟩ := SpectralPoint.realizes_limit_of_finite_patterns
    (fun p : PartyPattern ι ↦ Fin p.1.val) (fun p ↦ p.2.1) (fun p ↦ p.2.2)
    hd (fun m i ↦ seq m i.1 i.2) hpatterns (fun i ↦ hlim i.1 i.2)
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  have : Nontrivial (Fin p.1.val) := G.nontrivial_parties
  exact ⟨{
    Parties := Fin p.1.val
    spectrum := G
    label := p.2.1
    scale := t
    scale_pos := ht
    distances := fun i j ↦ (heq (i, j)).symm }⟩

end WireTensor

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExtensionAmplification.lean
section

/-!
# Finite amplification for exact spectral extension

In Theorem 2.4 of *VP and VNP differ over every field*, a uniform multiplicative
discrepancy on a finite list of generators is amplified by doubling or removing
one exponent of a balanced product. Positive integer coefficients make the
resulting variants dominate the balanced product at every competing spectral
point, while their total target value is less than half its scaled target.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- Either double or remove one exponent of the balanced product. -/
def amplificationExponent {ι : Type*} [DecidableEq ι] (e : ℕ) (j : ι × Bool) (i : ι) : ℕ :=
  if i = j.1 then (if j.2 then 2 * e else 0) else e

private noncomputable def variantFactor {ι : Type*} (e : ℕ) (j : ι × Bool) (f : ι → ℝ) : ℝ :=
  if j.2 then f j.1 ^ e else (f j.1 ^ e)⁻¹

private theorem variantFactor_pos {ι : Type*} (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : 0 < variantFactor e j f := by
  dsimp [variantFactor]
  split
  · exact pow_pos (hf _) _
  · exact inv_pos.mpr (pow_pos (hf _) _)

private theorem variantProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    (∏ i, f i ^ amplificationExponent e j i) = (∏ i, f i ^ e) * variantFactor e j f := by
  calc
    _ = ∏ i, f i ^ e * (if i = j.1 then variantFactor e j f else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j.1
      · subst i
        cases hj : j.2 <;> simp [amplificationExponent, variantFactor, hj, two_mul, pow_add,
          (hf j.1).ne']
      · simp [amplificationExponent, hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

private theorem variantFactor_gap {ι : Type*} (f v : ι → ℝ)
    (hf : ∀ i, 0 < f i)
    (δ : ℝ) (hδ : 0 < δ) (e : ℕ) (B : ℝ) (he : B < (1 + δ) ^ e)
    (i : ι) (hi : 1 + δ ≤ v i / f i ∨ 1 + δ ≤ f i / v i) :
    ∃ j : ι × Bool, B * variantFactor e j f < variantFactor e j v := by
  rcases hi with hi | hi
  · refine ⟨(i, true), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    exact (lt_div_iff₀ (pow_pos (hf i) e)).mp h
  · refine ⟨(i, false), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    change B * (f i ^ e)⁻¹ < (v i ^ e)⁻¹
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos (hf i) e), inv_mul_eq_div]
    exact h

/-- Integer amplification multiplicities with a common scale for finitely many positive weights. -/
theorem amplificationWeights {J : Type*} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 < a j)
    (t : ℝ) (ht : 0 < t) :
    ∃ L : ℕ, ∃ c : J → ℕ, 0 < L ∧ (∀ j, 0 < c j) ∧
      ∀ j, (L : ℝ) * t < (c j : ℝ) * a j ∧ (c j : ℝ) * a j < (L : ℝ) * (2 * t) := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt ((∑ j, a j) / t)
  have hsum : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => (ha j).le
  have hLpos : 0 < (L : ℝ) := (div_nonneg hsum ht.le).trans_lt hL
  have hscale : ∑ j, a j < (L : ℝ) * t := (div_lt_iff₀ ht).mp hL
  refine ⟨L, fun j => ⌊(L : ℝ) * t / a j⌋₊ + 1, by exact_mod_cast hLpos,
    fun j => Nat.succ_pos _, fun j => ?_⟩
  push_cast
  have hj : a j < (L : ℝ) * t :=
    (Finset.single_le_sum (fun k _ => (ha k).le) (Finset.mem_univ j)).trans_lt hscale
  constructor
  · exact (div_lt_iff₀ (ha j)).mp (Nat.lt_floor_add_one _)
  · have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hLpos.le ht.le) (ha j).le)
    have hprod := (le_div_iff₀ (ha j)).mp hfloor
    linarith

/-- A single balanced monomial and positive integer multiples of its variants
separate the target profile from every profile with a uniform multiplicative gap. -/
theorem finiteProfileAmplification {ι H : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (f : ι → ℝ) (v : H → ι → ℝ) (hf : ∀ i, 0 < f i) (hv : ∀ h i, 0 < v h i)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ h, ∃ i, 1 + δ ≤ v h i / f i ∨ 1 + δ ≤ f i / v h i) :
    ∃ e L : ℕ, ∃ c : ι × Bool → ℕ, 0 < e ∧ 0 < L ∧ (∀ j, 0 < c j) ∧
      (∀ h, ∃ j, (L : ℝ) * (∏ i, v h i ^ e) <
        (c j : ℝ) * (∏ i, v h i ^ amplificationExponent e j i)) ∧
      (∑ j, (c j : ℝ) * (∏ i, f i ^ amplificationExponent e j i)) <
        (L : ℝ) * (∏ i, f i ^ e) / 2 := by
  let B : ℝ := 8 * Fintype.card ι
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hs : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt B (by linarith : 1 < 1 + δ)
  have hep : 0 < e := Nat.pos_of_ne_zero fun h => by
    subst e
    exact (not_lt_of_ge hB) (by simpa using he)
  obtain ⟨L, c, hL, hc, hscale⟩ := amplificationWeights (fun j : ι × Bool => variantFactor e j f)
    (fun j => variantFactor_pos e j f hf) B⁻¹ (inv_pos.mpr hBpos)
  refine ⟨e, L, c, hep, hL, hc, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := hgap h
    obtain ⟨j, hj⟩ := variantFactor_gap f (v h) hf δ hδ e B he i hi
    refine ⟨j, ?_⟩
    have hcj : (0 : ℝ) < c j := by exact_mod_cast hc j
    have hfactor : (L : ℝ) < (c j : ℝ) * variantFactor e j (v h) :=
      calc
        (L : ℝ) = ((L : ℝ) * B⁻¹) * B := by simp [hBpos.ne']
        _ < ((c j : ℝ) * variantFactor e j f) * B := mul_lt_mul_of_pos_right (hscale j).1 hBpos
        _ = (c j : ℝ) * (B * variantFactor e j f) := by ring
        _ < _ := mul_lt_mul_of_pos_left hj hcj
    rw [variantProduct e j (v h) (hv h), mul_left_comm (c j : ℝ)]
    simpa only [mul_comm (L : ℝ)] using
      mul_lt_mul_of_pos_left hfactor (Finset.prod_pos fun i _ => pow_pos (hv h i) e)
  · have hsum : (∑ j, (c j : ℝ) * variantFactor e j f) < (L : ℝ) / 2 := calc
      _ < ∑ _j : ι × Bool, (L : ℝ) * (2 * B⁻¹) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => (hscale j).2
      _ = (L : ℝ) / 2 := by
        simp [Fintype.card_prod, B, nsmul_eq_mul]
        field_simp
        norm_num
    calc
      _ = (∑ j, (c j : ℝ) * variantFactor e j f) * (∏ i, f i ^ e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [variantProduct e j f hf]
        ring
      _ < ((L : ℝ) / 2) * (∏ i, f i ^ e) :=
        mul_lt_mul_of_pos_right hsum (Finset.prod_pos fun i _ => pow_pos (hf i) e)
      _ = _ := by ring

end Spectral

end VPVNP
end Computability
end OAI

end
