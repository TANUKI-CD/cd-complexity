-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Tactic.Ring
import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Convex.RationalSpan
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Prod

-- OAI/LinearAlgebra/SpectralBooks/DiagonalRestriction.lean
section

/-! # Degenerating to the product of independent diagonals

In the coordinate format for the increment lemma, the old label `h` is
copied to the new site and an independent label `a` is shared among the
intersection sites. The construction works over every infinite field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

private theorem specialize_local_scalings {F : Type*} [Field F] [Infinite F]
    {q k m L : ℕ} {S T : IncrementCoordinate q k m → F}
    (u : F → Fin q → Fin q → F) (b : F → Fin k → Fin q → Fin q → F)
    (z : F → Fin q → F)
    (hS : S ∈ affineZariskiClosure (commonLabelRestrictions F q k m L))
    (hcurve : ∀ c, ∃ P : F[X],
      (∀ t : F, t ≠ 0 → P.eval t =
        (u t c.h c.a * (∏ j, b t j (c.hOther j) (c.v j)) * z t c.g) * S c) ∧
      P.eval 0 = T c) :
    T ∈ affineZariskiClosure (commonLabelRestrictions F q k m L) := by
  choose P hP hP₀ using hcurve
  rw [← affineZariskiClosure_idem, ← funext hP₀]
  apply polynomialCurve_zero_mem_affineZariskiClosure
  intro t ht
  simp only [hP _ t ht]
  exact mapsTo_affineZariskiClosure_of_mul _
    (localScaling_preserves_commonLabelRestrictions q k m L (u t) (b t) (z t)) hS

/-- The two common labels of the target are independent. The first, present
at all old sites, also occurs at the new site. The second is common to the
`k + 1` sites of the intersection. -/
def commonLabelTarget (F : Type*) [Field F] {q k m : ℕ} (c : IncrementCoordinate q k m) : F :=
  if c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a then 1 else 0

/-- Starting with the two diagonals of dimensions `q` and
`2 (k + 1) (q - 1) + 1`, the product of the desired independent
`q`-diagonals belongs to the Zariski closure of their local restrictions. -/
theorem commonLabelTarget_mem_closure (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    commonLabelTarget F ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) := by
  classical
  let S (c : IncrementCoordinate q k m) : F :=
    if c.shared ∧ (c.g.val : ℤ) = c.h.val + (∑ j, ((c.v j).val : ℤ)) - (k : ℤ) * c.a.val
    then 1 else 0
  let T (c : IncrementCoordinate q k m) : F :=
    if c.shared ∧ (c.g.val : ℤ) = c.h.val ∧ (∑ j, ((c.v j).val : ℤ)) = (k : ℤ) * c.a.val
    then 1 else 0
  have hS : S ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) :=
    subset_affineZariskiClosure _ (commonLabelEquation_mem_restrictions F q k m)
  have hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1)) := by
    apply specialize_local_scalings
      (fun t h a ↦ t ^ (-(h.val : ℤ) ^ 2 + 2 * h.val * ((k : ℤ) * a.val)))
      (fun t _ h v ↦ t ^ (-(2 * (h.val : ℤ) * v.val)))
      (fun t g ↦ t ^ ((g.val : ℤ) ^ 2)) hS
    intro c
    by_cases hc : c.shared
    · obtain ⟨P, hP, hP₀⟩ := firstDiagonalSpecialization F
        (c.g.val : ℤ) c.h.val c.a.val (fun j ↦ ((c.v j).val : ℤ))
      refine ⟨P, fun t ht ↦ ?_, ?_⟩
      · rw [hP t ht]
        simp only [Fintype.card_fin, hc.1, S, hc, true_and]
        ac_rfl
      · simpa only [Fintype.card_fin, T, hc, true_and] using hP₀
    · exact ⟨0, by simp [S, hc], by simp [T, hc]⟩
  apply specialize_local_scalings
    (fun t _ a ↦ t ^ (-(k : ℤ) * (a.val : ℤ) ^ 2))
    (fun t _ _ v ↦ t ^ ((v.val : ℤ) ^ 2)) (fun _ _ ↦ 1) hT
  intro c
  by_cases hc : c.shared
  · obtain ⟨P, hP, hP₀⟩ := secondDiagonalSpecialization F
      (c.g.val : ℤ) c.h.val c.a.val (fun j ↦ ((c.v j).val : ℤ))
    refine ⟨P, fun t ht ↦ ?_, ?_⟩
    · rw [hP t ht]
      simp only [Fintype.card_fin, T, hc, true_and, one_mul, mul_comm]
    · simpa only [commonLabelTarget, hc, true_and, Nat.cast_inj, Fin.val_inj] using hP₀
  · exact ⟨0, by simp [T, hc], by simp [commonLabelTarget, hc]⟩

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTransportChain.lean
section

/-! # Transport by moving one site at a time

Summing single-index price estimates along local moves gives the full transport
bound. Symmetry of the move costs supplies the bound for the absolute difference.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

section

variable {I J : Type*} [Fintype I]

/-- A price with a one-index transport bound has a global one-sided transport bound. -/
theorem price_transport_le_sum (p : (I → J) → ℝ) (d : J → J → ℝ) (c : I → ℝ)
    (step : ∀ (a b : I → J) (i : I), (∀ j, j ≠ i → a j = b j) →
      p b ≤ p a + d (a i) (b i) * c i)
    (x y : I → J) : p y ≤ p x + ∑ i, d (x i) (y i) * c i := by
  classical
  let move (s : Finset I) (i : I) := if i ∈ s then y i else x i
  have bound (s : Finset I) :
      p (move s) ≤ p x + ∑ i ∈ s, d (x i) (y i) * c i := by
    induction s using Finset.induction_on with
    | empty => simp [move]
    | @insert i s hi ih =>
      have hs := step (move s) (move (insert i s)) i fun j hj => by simp [move, hj]
      simp only [move, hi, ↓reduceIte, Finset.mem_insert_self] at hs
      rw [Finset.sum_insert hi, ← add_assoc, add_right_comm]
      exact hs.trans (add_le_add_left ih _)
  simpa [move] using bound Finset.univ

/-- Symmetric costs bound the absolute change of the price between placements. -/
theorem abs_price_sub_le_transport (p : (I → J) → ℝ) (d : J → J → ℝ) (c : I → ℝ)
    (symm : ∀ a b, d a b = d b a)
    (step : ∀ (a b : I → J) (i : I), (∀ j, j ≠ i → a j = b j) →
      p b ≤ p a + d (a i) (b i) * c i)
    (x y : I → J) : |p x - p y| ≤ ∑ i, d (x i) (y i) * c i := by
  obtain hxy := price_transport_le_sum p d c step x y
  obtain hyx := price_transport_le_sum p d c step y x
  simp_rw [fun i => symm (y i) (x i)] at hyx
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MultinomialExpansion.lean
section

/-! # Counting exponent vectors in a multinomial expansion

The degree-`m` terms in a power of a finite sum are indexed by the functions
in `Finset.piAntidiag univ m`. The number of such profiles grows polynomially
in `m`, and each coefficient is bounded by the total number of words.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Placing every letter at a single index gives a degree profile. -/
theorem degreeProfiles_nonempty [Nonempty ι] (m : ℕ) :
    (piAntidiag (univ : Finset ι) m).Nonempty := by
  let i := Classical.arbitrary ι
  refine ⟨fun j ↦ if j = i then m else 0, ?_⟩
  simp

/-- Each entry of a degree profile lies between zero and its total degree. -/
theorem degreeProfiles_card_le (m : ℕ) :
    (piAntidiag (univ : Finset ι) m).card ≤ (m + 1) ^ Fintype.card ι := by
  let S := piAntidiag (univ : Finset ι) m
  let encode (k : S) (i : ι) : Fin (m + 1) :=
    ⟨k.val i, Nat.lt_succ_of_le (by
      rw [← (mem_piAntidiag.mp k.property).1]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i))⟩
  have h : Function.Injective encode := by
    intro k l hkl
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun hkl i)
  simpa [S] using Fintype.card_le_of_injective encode h

/-- Each multinomial coefficient counts a subset of the length-`m` words. -/
theorem multinomial_le_wordCount {m : ℕ} {k : ι → ℕ}
    (hk : k ∈ piAntidiag univ m) :
    Nat.multinomial univ k ≤ Fintype.card ι ^ m := by
  have htotal : Fintype.card ι ^ m = ∑ q ∈ piAntidiag (univ : Finset ι) m,
      Nat.multinomial univ q := by
    simpa using sum_pow_eq_sum_piAntidiag (univ : Finset ι) (fun _ ↦ (1 : ℕ)) m
  rw [htotal]
  exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hk

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SpectrumPolynomialSeparation.lean
section

/-!
# Combining finitely many spectral inequalities

Clearing denominators gives a common right-hand side in a finite family of
comparisons. Taking powers and summing then turns the family into one strict
comparison, with the opposite inequality at every point of the given set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Topology
open Filter

section

/-- Suppose one point satisfies every strict comparison in a finite family,
while each member of a set of points reverses at least one. If the right-hand
sides are positive there, two semiring elements separate the point from the set. -/
theorem exists_separating_pair_of_finite {S J : Type*} [CommSemiring S] [Fintype J]
    (A B : J → S) (f : S →+* ℝ≥0) (G : Set (S →+* ℝ≥0))
    (hf : ∀ j, f (A j) < f (B j))
    (hpos : ∀ g ∈ G, ∀ j, 0 < g (B j))
    (hG : ∀ g ∈ G, ∃ j, g (B j) < g (A j)) :
    ∃ X Y : S, f X < f Y ∧ ∀ g ∈ G, g Y < g X := by
  classical
  let D := ∏ j, B j
  let C (j : J) := A j * ∏ i ∈ Finset.univ.erase j, B i
  have hD (j : J) : D = B j * ∏ i ∈ Finset.univ.erase j, B i :=
    (Finset.mul_prod_erase _ B (Finset.mem_univ j)).symm
  have hB (j : J) : 0 < f (B j) := zero_le.trans_lt (hf j)
  have hd : 0 < f D := by
    simp only [D, map_prod]
    exact Finset.prod_pos fun j _ ↦ hB j
  have hc (j : J) : f (C j) < f D := by
    rw [hD j]
    simp only [C, map_mul, map_prod]
    exact mul_lt_mul_of_pos_right (hf j) (Finset.prod_pos fun i _ ↦ hB i)
  have hlim : Tendsto (fun n : ℕ ↦ ∑ j, (f (C j) / f D) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one hd).mpr (hc j))
  obtain ⟨n, hsum, hn⟩ := ((hlim.eventually_lt_const zero_lt_one).and
    (eventually_gt_atTop 0)).exists
  refine ⟨∑ j, (C j) ^ n, D ^ n, ?_, ?_⟩
  · simp only [map_sum, map_pow]
    apply (div_lt_one (pow_pos hd n)).mp
    simpa only [div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul] using hsum
  · intro g hg
    obtain ⟨j, hj⟩ := hG g hg
    have hj' : g D < g (C j) := by
      rw [hD j]
      simp only [C, map_mul, map_prod]
      exact mul_lt_mul_of_pos_right hj (Finset.prod_pos fun i _ ↦ hpos g hg i)
    simp only [map_sum, map_pow]
    exact (pow_lt_pow_left₀ hj' zero_le hn.ne').trans_le
      (Finset.single_le_sum_of_canonicallyOrdered (f := fun i ↦ g (C i) ^ n) (Finset.mem_univ j))

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ComparisonCatalyst.lean
section

/-!
# Removing an additive catalyst from strict comparison

A one-unit gain in an ordered semiring can be amplified while reusing its
additive catalyst. Bounding the resulting multiplicative catalyst by a natural
number gives a uniform comparison of all positive powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S] [IsOrderedAddMonoid S] [IsOrderedMonoid S]

omit [IsOrderedMonoid S] in
private theorem reuse_additive_catalyst {a b w : S} (h : a + w ≤ b + w) (n : ℕ) :
    (n : S) * a + w ≤ n * b + w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((n + 1 : ℕ) : S) * a + w = a + (n * a + w) := by push_cast; ring
      _ ≤ a + (n * b + w) := add_le_add_right ih _
      _ = n * b + (a + w) := by ring
      _ ≤ n * b + (b + w) := add_le_add_right h _
      _ = ((n + 1 : ℕ) : S) * b + w := by push_cast; ring

/-- A strict additive gain yields a single natural overhead for every power. -/
theorem powerComparison_of_additiveGain
    (hzero : ∀ z : S, 0 ≤ z) (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S))
    {x y : S} (hy : 1 ≤ y) (gain : ∃ s w : S, 1 + s * x + w ≤ s * y + w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hgain⟩ := gain
  obtain ⟨j, hj⟩ := hbound w
  let J : S := (j : S) + 1
  have hJ : 1 ≤ J := by
    simpa only [J, zero_add] using add_le_add_left (hzero (j : S)) 1
  have hw : w ≤ J * y := calc
    w ≤ (j : S) := hj
    _ ≤ J := by simpa only [J, add_zero] using add_le_add_right (hzero 1) (j : S)
    _ = J * 1 := (mul_one _).symm
    _ ≤ J * y := mul_le_mul_right hy J
  obtain ⟨r, hr⟩ := hbound (J * x)
  let t : S := r * s + J
  have ht : 1 ≤ t := hJ.trans (by
    simpa only [t, zero_add] using add_le_add_left (hzero ((r : S) * s)) J)
  have hxy : t * x ≤ t * y := calc
    t * x = r * s * x + J * x := by dsimp [t]; ring
    _ ≤ r * s * x + r := add_le_add_right hr _
    _ = r * (1 + s * x) + 0 := by ring
    _ ≤ r * (1 + s * x) + w := add_le_add_right (hzero w) _
    _ ≤ r * (s * y) + w := reuse_additive_catalyst hgain r
    _ ≤ r * (s * y) + J * y := add_le_add_right hw _
    _ = t * y := by dsimp [t]; ring
  have hpow (n : ℕ) : t * x ^ n ≤ t * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        t * x ^ (n + 1) = (t * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (t * y ^ n) * x := mul_le_mul_left ih x
        _ = (t * x) * y ^ n := by ring
        _ ≤ (t * y) * y ^ n := mul_le_mul_left hxy _
        _ = t * y ^ (n + 1) := by ring
  obtain ⟨c, hc⟩ := hbound t
  refine ⟨c + 1, Nat.succ_pos _, fun n _ => ?_⟩
  calc
    x ^ n = 1 * x ^ n := (one_mul _).symm
    _ ≤ t * x ^ n := mul_le_mul_left ht _
    _ ≤ t * y ^ n := hpow n
    _ ≤ (c : S) * y ^ n := mul_le_mul_left hc _
    _ ≤ (c + 1) • y ^ n := by
      simpa only [succ_nsmul, nsmul_eq_mul, add_zero] using
        add_le_add_right (hzero (y ^ n)) ((c : S) * y ^ n)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ComparisonPreorder.lean
section

/-!
# Adjoining a reversed tensor comparison

To separate `x` from `y`, impose the comparison `y ≤ x` and allow tensor
multipliers and a common direct summand. A compression of a positive natural
number in this enlarged preorder is a trade giving a scalar gain in the
original restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- Compare after trading a multiple of `x` on the left for a multiple of `y`
on the right, retaining an arbitrary common summand. -/
def TradeLE (x y a b : S) : Prop := ∃ s w : S, a + s * x + w ≤ b + s * y + w

theorem TradeLE.of_le {x y a b : S} (h : a ≤ b) : TradeLE x y a b :=
  ⟨0, 0, by simpa using h⟩

theorem TradeLE.reversed (x y : S) : TradeLE x y y x :=
  ⟨1, 0, by simp [add_comm]⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.trans {x y a b c : S} (h : TradeLE x y a b) (g : TradeLE x y b c) :
    TradeLE x y a c := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (t*x + v) := by ring
    _ ≤ (b + s*y + w) + (t*x + v) := add_le_add_left hs _
    _ = (s*y + w) + (b + t*x + v) := by ring
    _ ≤ (s*y + w) + (c + t*y + v) := add_le_add_right ht _
    _ = _ := by ring

theorem TradeLE.add {x y a b c d : S} (h : TradeLE x y a b) (g : TradeLE x y c d) :
    TradeLE x y (a + c) (b + d) := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (c + t*x + v) := by ring
    _ ≤ (b + s*y + w) + (d + t*y + v) := add_le_add hs ht
    _ = _ := by ring

variable [IsOrderedMonoid S]

omit [IsOrderedAddMonoid S] in
theorem TradeLE.mul_left {x y a b : S} (z : S) (h : TradeLE x y a b) :
    TradeLE x y (z*a) (z*b) := by
  obtain ⟨s, w, hs⟩ := h
  refine ⟨z*s, z*w, ?_⟩
  calc
    _ = z * (a + s*x + w) := by ring
    _ ≤ z * (b + s*y + w) := mul_le_mul_right hs z
    _ = _ := by ring

/-- The enlarged preorder is installed only while extracting a separating state. -/
@[instance_reducible] def tradePreorder (x y : S) : Preorder S where
  le := TradeLE x y
  lt a b := TradeLE x y a b ∧ ¬ TradeLE x y b a
  le_refl a := TradeLE.of_le (le_refl a)
  le_trans _ _ _ := TradeLE.trans

/-- A compression in the enlarged preorder pays for all tensor powers in the
original order. -/
theorem powerComparison_of_tradeCompression (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) {x y : S} (hy : 1 ≤ y)
    {D : S} {m : ℕ} (hm : 0 < m) (h : TradeLE x y (D + m) D) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hs⟩ := h
  have hm' : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using add_le_add_left (hzero (n : S)) (1 : S)
  apply powerComparison_of_additiveGain hzero hbound hy
  refine ⟨s, D + w, ?_⟩
  calc
    _ ≤ (m : S) + s*x + (D+w) := add_le_add_left (add_le_add_left hm' _) _
    _ = D + m + s*x + w := by ring
    _ ≤ D + s*y + w := hs
    _ = _ := by ring

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PermutationStretch.lean
section

/-!
# The independent diagonals in the permutation stretch

Write the sites as a common site `u` and two families `B`, `C`. The other sites
carry one-dimensional spaces. We keep the coordinates at *each* site of each
family. A tagged permutation acts on the power factors at all sites of `C`.
A local map at `u` reads the tag chosen for a pair of words and completes the
permutation of the private `C` tensor. This yields equation `doubling-independent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

variable {K B C : Type*} [CommSemiring K]

/-- An ordinary restriction, with a separate matrix at every site of `B` and `C`. -/
def SiteRestriction [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (target : Tensor K U' (∀ b, X' b) (∀ c, Y' c))
    (source : Tensor K U (∀ b, X b) (∀ c, Y c)) : Prop :=
  ∃ (A : U' → U → K) (L : ∀ b, X' b → X b → K) (R : ∀ c, Y' c → Y c → K),
    target = Tensor.restrict A (fun x' x => ∏ b, L b (x' b) (x b))
      (fun y' y => ∏ c, R c (y' c) (y c)) source

/-- Choosing one input coordinate for each output coordinate, independently at each
site, gives an ordinary tensor restriction over any commutative semiring. -/
theorem siteRestriction_pullback [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (a : U' → U) (l : ∀ b, X' b → X b) (r : ∀ c, Y' c → Y c)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    SiteRestriction (Tensor.pullback a (fun x b => l b (x b)) (fun y c => r c (y c)) T) T := by
  classical
  refine ⟨fun u' u => if u = a u' then 1 else 0,
    fun b x' x => if x = l b x' then 1 else 0,
    fun c y' y => if y = r c y' then 1 else 0, ?_⟩
  rw [Tensor.pullback_eq_restrict]
  simp_rw [Fintype.prod_boole, ← funext_iff]

namespace PermutationStretch

variable {M R W Tag UB UC : Type*} {X : B → Type*} {Y : C → Type*}

/-- A power of a private tensor, keeping its power coordinates at the original sites. -/
def privatePower [Fintype M] (P : UB → (∀ b, X b) → K)
    (u : M → UB) (x : ∀ b, M → X b) : K := ∏ t, P (u t) (fun b => x b t)

/-- Simultaneous permutation at every occupied site fixes a tensor power. -/
theorem privatePower_perm [Fintype M] (P : UB → (∀ b, X b) → K)
    (π : Equiv.Perm M) (u : M → UB) (x : ∀ b, M → X b) :
    privatePower P (u ∘ π) (fun b => x b ∘ π) = privatePower P u x :=
  Equiv.prod_comp π (fun t => P (u t) (fun b => x b t))

/-- A common diagonal on the center and every site of one side of the book. -/
noncomputable def diagonalCoeff (w : W) (x : B → W) : K := by
  classical
  exact if ∀ b, x b = w then 1 else 0

/-- The coefficient of `X^⊗m`, with word coordinates grouped separately from the
coordinates of the two private powers. -/
def sharedPower [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K ((M → R) × (M → UB) × (M → UC))
      (∀ b, (M → R) × (M → X b)) (∀ c, (M → R) × (M → Y c)) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.1 (fun c => (y c).1) *
    privatePower P u.2.1 (fun b => (x b).2) * privatePower Q u.2.2 (fun c => (y c).2)

private theorem diagonalCoeff_power [Fintype M] (w : M → R) (x : B → M → R) :
    (∏ t, diagonalCoeff (K := K) (w t) (fun b => x b t)) = diagonalCoeff w x := by
  classical
  have h : (∀ t b, x b t = w t) ↔ ∀ b, x b = w :=
    ⟨fun h b => funext (fun t => h t b), fun h t b => congrFun (h b) t⟩
  simp only [diagonalCoeff, Fintype.prod_boole, h]

/-- The shared power is exactly the sitewise product of `m` copies of a single
common diagonal times the two original private tensors. -/
theorem sharedPower_eq_prod [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K)
    (w : M → R) (u : M → UB) (v : M → UC)
    (x : ∀ b, (M → R) × (M → X b)) (y : ∀ c, (M → R) × (M → Y c)) :
    sharedPower P Q (w, u, v) x y =
      ∏ t, diagonalCoeff (w t) (fun b => (x b).1 t) * diagonalCoeff (w t) (fun c => (y c).1 t) *
        P (u t) (fun b => (x b).2 t) * Q (v t) (fun c => (y c).2 t) := by
  simp only [sharedPower, privatePower, Finset.prod_mul_distrib, diagonalCoeff_power]

/-- Tag each permutation at the center and permute its power coordinates at each
site of `C`. Evaluating a coefficient with a fixed tag selects exactly its summand. -/
def tagged [Fintype M] (π : Tag → Equiv.Perm M)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (Tag × (M → R) × (M → UB) × (M → UC))
      (∀ b, (M → R) × (M → X b)) (∀ c, (M → R) × (M → Y c)) :=
  fun u x y => sharedPower P Q u.2 x
    (fun c => ((y c).1 ∘ π u.1, (y c).2 ∘ π u.1))

/-- The two private powers times two independent `W`-diagonals, one on each side. -/
def independent [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (W × W × (M → UB) × (M → UC))
      (∀ b, W × (M → X b)) (∀ c, W × (M → Y c)) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.2.1 (fun c => (y c).1) *
    privatePower P u.2.2.1 (fun b => (x b).2) * privatePower Q u.2.2.2 (fun c => (y c).2)

/-- Equation `doubling-independent`. The covering property asks for one permutation
per ordered pair of words. An embedding allows the balanced words `W` to be a
proper subset of the full set `M → R` of diagonal labels. -/
theorem independent_restriction [Fintype B] [Fintype C] [Fintype M] [DecidableEq M] [Fintype R]
    [Fintype Tag] [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (word : W ↪ (M → R)) (π : Tag → Equiv.Perm M)
    (cover : ∀ i j, ∃ k, word j ∘ π k = word i)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    SiteRestriction (independent (M := M) (W := W) P Q) (tagged (R := R) π P Q) := by
  classical
  choose k hk using cover
  let center : W × W × (M → UB) × (M → UC) → Tag × (M → R) × (M → UB) × (M → UC) :=
    fun ⟨i, j, u, v⟩ => (k i j, word i, u, v ∘ π (k i j))
  let left : ∀ b, W × (M → X b) → (M → R) × (M → X b) := fun _ x => (word x.1, x.2)
  let right : ∀ c, W × (M → Y c) → (M → R) × (M → Y c) := fun _ y => (word y.1, y.2)
  have e : independent (M := M) (W := W) P Q = Tensor.pullback center
      (fun x b => left b (x b)) (fun y c => right c (y c)) (tagged π P Q) := by
    funext ⟨i, j, u, v⟩ x y
    have hpair (z : W) : word z ∘ π (k i j) = word i ↔ z = j := by
      rw [← hk i j]
      constructor
      · exact fun h => word.injective (funext (fun t => by simpa using congrFun h ((π (k i j)).symm t)))
      · rintro rfl; rfl
    simp only [independent, Tensor.pullback, center, left, right, tagged, sharedPower,
      diagonalCoeff, Function.Embedding.apply_eq_iff_eq, hpair, privatePower_perm]
    split_ifs <;> rfl
  rw [e]
  exact siteRestriction_pullback center left right _

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchPrice.lean
section

/-! # Log prices on tensor coefficients at the sites of the stretch

An evaluation on restriction classes can be read on any finite set of local
coordinates. We record the monotonicity and finite ordinary-sum laws of this
coordinate evaluation for use in selecting one common summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

/-- The coordinate evaluation of a price on the sites `u`, `B`, `C`. The
ordinary-sum coefficient is the log price of a binary diagonal on these sites.
At the zero tensor the conventional extension of a nonnegative log price is zero. -/
structure SitePriceEval (K : Type*) [CommSemiring K] (B C : Type) [Fintype B] [Fintype C] where
  value : {U : Type} → {X : B → Type} → {Y : C → Type} → [Fintype U] →
    [∀ b, Fintype (X b)] → [∀ c, Fintype (Y c)] → Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ
  mono : ∀ {U U' : Type} {X X' : B → Type} {Y Y' : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]
    {T : Tensor K U (∀ b, X b) (∀ c, Y c)} {T' : Tensor K U' (∀ b, X' b) (∀ c, Y' c)},
    SiteRestriction T' T → value T' ≤ value T

/-- The ordinary-sum estimate on a fixed format; only the index set and the
coordinates vary. At an all-zero sum the extension by zero gives the same estimate. -/
def SitePriceEval.OrdinarySumBound {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]
    (p : SitePriceEval K B C) (D : ℝ) : Prop :=
  ∀ {L U : Type} {X : B → Type} {Y : C → Type}
    [Fintype L] [Nonempty L] [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)), ∃ i,
      p.value (fun u x y => ∑ l, T l u x y) ≤ p.value (T i) + D * Real.logb 2 (Fintype.card L)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PermutationControl.lean
section

/-! # The two upper restrictions for permutation stretch

Tensor coordinates are ordered as the common site, the sites of `B`, and the sites
of `C`. A tag selects a permutation of the tensor factors. For the first restriction
each site of `C` reads its own copy of the tag. For the collapsed placements the maps
act on one grouped site. Distinct tags with the same reordered sequence come from a
single copy of that product tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PermutationControl

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

noncomputable section

variable {K U B C Tag : Type*} [CommSemiring K]

/-- Coefficients of the tagged sum `𝓟(T)`, with the tag in the first slot. -/
def tagged (readC : Tag → C → C) (T : Tensor K U B C) :
    Tensor K (Tag × U) B C :=
  fun x b c => T x.2 b (readC x.1 c)

theorem tagged_sum {J : Type*} [Fintype J] (readC : Tag → C → C)
    (T : J → Tensor K U B C) :
    tagged readC (fun x b c => ∑ j, T j x b c) =
      fun x b c => ∑ j, tagged readC (T j) x b c := rfl

section LocalControl

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [Fintype Tag] [Fintype U] [Fintype B]

/-- Product with a common diagonal label at `u` and at every site of `C`. -/
def diagonalControl (T : Tensor K U B (∀ i, V i)) :
    Tensor K (Tag × U) B (∀ i, Tag × V i) := by
  classical
  exact fun x b c =>
    if ∀ i, (c i).1 = x.1 then T x.2 b (fun i => (c i).2) else 0

/-- Each matrix in the product over `i` acts at one original site of `C`.
Only that site's own diagonal label is read, and the matrix at `u` keeps its tag. -/
private theorem tagged_eq_restrict_diagonal (T : Tensor K U B (∀ i, V i))
    (read : Tag → ∀ i, V i → V i) :
    ∃ (A : (Tag × U) → (Tag × U) → K) (M : B → B → K)
      (P : ∀ i, V i → (Tag × V i) → K),
    tagged (fun t c i => read t i (c i)) T =
      Tensor.restrict A M (fun c d => ∏ i, P i (c i) (d i)) (diagonalControl T) ∧
      ∀ b d, M b d = (by classical exact if d = b then 1 else 0) := by
  classical
  refine ⟨fun x d => if d = x then 1 else 0, fun b d => if d = b then 1 else 0,
    fun i c d => if d.2 = read d.1 i c then 1 else 0, ?_, fun _ _ => rfl⟩
  funext x b c
  symm
  unfold Tensor.restrict
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (fun i => (x.1, read x.1 i (c i)))]
      · simp [diagonalControl, tagged]
      · intro d _ hd
        by_cases h : ∀ i, (d i).1 = x.1
        · have hn : ¬ ∀ i, (d i).2 = read (d i).1 i (c i) := by
            intro he
            exact hd (funext fun i => Prod.ext (h i) ((he i).trans (by rw [h i])))
          simp [Fintype.prod_boole, hn]
        · simp [diagonalControl, h]
      · simp
    · intro d _ hd
      simp [hd]
    · simp
  · intro d _ hd
    simp [hd]
  · simp

/-- The first upper restriction in the permutation stretch: the matrices are local
even before collapsing either side of the book. -/
theorem tagged_siteRestriction_diagonal {H : Type*} [Fintype H] {X : H → Type*}
    [∀ h, Fintype (X h)] (T : Tensor K U (∀ h, X h) (∀ i, V i))
    (read : Tag → ∀ i, V i → V i) :
    SiteRestriction (tagged (fun t c i => read t i (c i)) T) (diagonalControl (Tag := Tag) T) := by
  classical
  obtain ⟨A, M, P, eq, hM⟩ := tagged_eq_restrict_diagonal T read
  refine ⟨A, fun _ b d => if d = b then 1 else 0, P, ?_⟩
  convert eq using 2
  funext b d
  simp only [Fintype.prod_boole, ← funext_iff, hM]
  split_ifs <;> rfl

end LocalControl

/-- The tagged tensor used for the independent-diagonal lower restriction and the
tagged operator used for the upper restrictions agree coefficient by coefficient. -/
theorem tagged_sharedPower {H I J R UB UC : Type*} [Fintype J]
    {X : H → Type*} {Y : I → Type*} (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K) :
    PermutationStretch.tagged (R := R) perm P Q =
    tagged (fun t y i => ((y i).1 ∘ perm t, (y i).2 ∘ perm t))
      (PermutationStretch.sharedPower P Q) := rfl

/-- When `u,C` are grouped, the entire tagged sum is one linear map on that site. -/
def groupedCMap (readC : Tag → C → C) :
    ((U × C) → K) →ₗ[K] (((Tag × U) × C) → K) where
  toFun v := fun x => v (x.1.2, readC x.1.1 x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tagged_groupedC (readC : Tag → C → C) (T : Tensor K U B C) (b : B) :
    (fun x : (Tag × U) × C => tagged readC T x.1 b x.2) =
      groupedCMap readC (fun x => T x.1 b x.2) := rfl

section Product

variable {J L H I : Type*} [Fintype J] {X : H → Type*} {Y : I → Type*}

/-- An elementary product summand, with its power coordinates kept at each site. -/
def wordProduct (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) :
    Tensor K (J → U) (∀ h, J → X h) (∀ i, J → Y i) :=
  fun u b c => ∏ j, T (s j) (u j) (fun h => b h j) (fun i => c i j)

/-- A product word in nonzero summands is nonzero. The nonzero coordinate of each
factor may be chosen independently. -/
theorem wordProduct_ne_zero [Nontrivial K] [NoZeroDivisors K]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (hT : ∀ l, T l ≠ 0) (s : J → L) :
    wordProduct T s ≠ 0 := by
  classical
  have witness (j : J) : ∃ u b c, T (s j) u b c ≠ 0 := by
    by_contra! hn
    exact hT (s j) (funext fun u => funext fun b => funext fun c => hn u b c)
  choose u b c hn using witness
  intro hz
  have hzero := congrFun (congrFun (congrFun hz u) (fun h j => b j h)) (fun i j => c j i)
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)) hzero

omit [Fintype J] in
/-- The tag remembers each permutation block, so a tagged nonzero product remains
nonzero even in positive characteristic. -/
theorem tagged_permutations_ne_zero [Nonempty Tag]
    (perm : Tag → Equiv.Perm J) (T : Tensor K U B (∀ i, J → Y i)) (hT : T ≠ 0) :
    tagged (fun t d i => d i ∘ perm t) T ≠ 0 := by
  classical
  obtain ⟨t⟩ := ‹Nonempty Tag›
  intro hzero
  apply hT
  funext u b c
  have h := congrFun (congrFun (congrFun hzero (t, u)) b) (fun i => c i ∘ (perm t).symm)
  simpa [tagged, Function.comp_assoc] using h

/-- The expansion of a tensor power into its product summands, in the original
coordinate spaces. -/
theorem power_sum_eq_sum_wordProduct [Fintype L] [DecidableEq J]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i))
    (u : J → U) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    (∏ j, ∑ l, T l (u j) (fun h => b h j) (fun i => c i j)) =
      ∑ s : J → L, wordProduct T s u b c := Fintype.prod_sum _

/-- Expanding an ordinary-sum representation of the shared target gives its tagged
power as the sum of the tagged products bounded by the two upper restrictions.
Pairs of power coordinates and powers of pairs are identified by evaluation. -/
theorem tagged_sharedPower_eq_sum_wordProduct [Fintype L] [DecidableEq J]
    {R UB UC : Type*} (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (b : ∀ h, R × X h) (c : ∀ i, R × Y i),
      PermutationStretch.diagonalCoeff w (fun h => (b h).1) *
        PermutationStretch.diagonalCoeff w (fun i => (c i).1) *
        P u (fun h => (b h).2) * Q v (fun i => (c i).2) = ∑ l, T l (w, u, v) b c)
    (a : Tag × (J → R) × (J → UB) × (J → UC))
    (b : ∀ h, (J → R) × (J → X h)) (c : ∀ i, (J → R) × (J → Y i)) :
    PermutationStretch.tagged perm P Q a b c =
      ∑ s : J → L, tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
        (a.1, fun j => (a.2.1 j, a.2.2.1 j, a.2.2.2 j))
        (fun h j => ((b h).1 j, (b h).2 j)) (fun i j => ((c i).1 j, (c i).2 j)) := by
  rcases a with ⟨tag, w, u, v⟩
  simp only [PermutationStretch.tagged, PermutationStretch.sharedPower_eq_prod, tagged,
    wordProduct, Function.comp_apply]
  let f (j : J) (l : L) := T l (w j, u j, v j) (fun h => ((b h).1 j, (b h).2 j))
    (fun i => ((c i).1 (perm tag j), (c i).2 (perm tag j)))
  refine Eq.trans ?_ (Fintype.prod_sum f)
  apply Finset.prod_congr rfl
  intro j _
  exact hsum _ _ _ (fun h => ((b h).1 j, (b h).2 j))
    (fun i => ((c i).1 (perm tag j), (c i).2 (perm tag j)))

/-- Moving a permutation from `C` to the other two blocks reorders the sequence. -/
theorem wordProduct_permuteC (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L)
    (π : Equiv.Perm J) (u : J → U) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    wordProduct T s u b (fun i => c i ∘ π) =
      wordProduct T (s ∘ π.symm) (u ∘ π.symm) (fun h => b h ∘ π.symm) c := by
  simpa [wordProduct, Function.comp_def] using
    Equiv.prod_comp π (fun j => T (s (π.symm j)) (u (π.symm j))
      (fun h => b h (π.symm j)) (fun i => c i j))

/-- Simultaneously reordering the factors of a product acts by coordinate
permutations separately at every site, so cannot increase its price. -/
theorem wordProduct_reorder_restriction [DecidableEq J] [Fintype H] [Fintype I] [Fintype U]
    [∀ h, Fintype (X h)] [∀ i, Fintype (Y i)]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) (π : Equiv.Perm J) :
    SiteRestriction (wordProduct T (s ∘ π.symm)) (wordProduct T s) := by
  classical
  let a (u : J → U) := u ∘ π
  let l (h : H) (b : J → X h) := b ∘ π
  let r (i : I) (c : J → Y i) := c ∘ π
  have heq : wordProduct T (s ∘ π.symm) =
      Tensor.pullback a (fun b h => l h (b h)) (fun c i => r i (c i)) (wordProduct T s) := by
    funext u b c
    symm
    simpa only [Tensor.pullback, a, l, r, wordProduct, Function.comp_apply,
      Equiv.symm_apply_apply] using
      Equiv.prod_comp π (fun j => T (s (π.symm j)) (u j) (fun h => b h j) (fun i => c i j))
  rw [heq]
  exact siteRestriction_pullback a l r _

/-- The single map on the grouped site `u,B` supplying all tags in the fiber of
one reordered sequence. A coefficient at an output tag is read from precisely one
basis coordinate and is zero if the tag belongs to another fiber. -/
def groupedBMap (perm : Tag → Equiv.Perm J) (s q : J → L) :
    (((J → U) × (∀ h, J → X h)) → K) →ₗ[K] (((Tag × (J → U)) × (∀ h, J → X h)) → K) := by
  classical
  exact
    { toFun := fun v x =>
        if s ∘ (perm x.1.1).symm = q then
          v (x.1.2 ∘ (perm x.1.1).symm, fun h => x.2 h ∘ (perm x.1.1).symm)
        else 0
      map_add' := by
        intro f g
        funext x
        split <;> simp_all
      map_smul' := by
        intro a f
        funext x
        split <;> simp_all }

/-- The tagged product is an ordinary sum of grouped-site restrictions, one for each
sequence `q`. The number of possible summands is `|L| ^ |J|`. -/
theorem tagged_wordProduct_eq_groupedB_sum [Fintype L] [DecidableEq J]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) (perm : Tag → Equiv.Perm J)
    (x : Tag × (J → U)) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    tagged (fun t d i => d i ∘ perm t) (wordProduct T s) x b c =
      ∑ q : J → L, groupedBMap perm s q
        (fun v => wordProduct T q v.1 v.2 c) (x, b) := by
  classical
  simp [tagged, groupedBMap, wordProduct_permuteC T s (perm x.1) x.2 b c]

end Product
end
end PermutationControl

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchPriceUpper.lean
section

/-! # Upper price bounds for the same tagged product word

In the first collapsed placement the tag and every controlled permutation are
at a single site. In the second, one grouped linear map supplies an entire
fiber of tags, so the ordinary-sum cost is controlled by the number of words
rather than the number of permutations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

open PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]

/-- Monotonicity under a linear map on the single site obtained by grouping
`u` with all the sites of `C`. The other sites keep their original coordinates. -/
def SitePriceEval.MonoGroupedC (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X : B → Type} {Y Y' : C → Type}
    [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i))
    (A : ((U × (∀ i, Y i)) → K) →ₗ[K] ((V × (∀ i, Y' i)) → K)),
    p.value (fun v x y => A (fun t => T t.1 x t.2) (v, y)) ≤ p.value T

/-- Monotonicity under a linear map on the single site obtained by grouping
`u` with all the sites of `B`. -/
def SitePriceEval.MonoGroupedB (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y : C → Type}
    [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i))
    (A : ((U × (∀ i, X i)) → K) →ₗ[K] ((V × (∀ i, X' i)) → K)),
    p.value (fun v x y => A (fun t => T t.1 t.2 y) (v, x)) ≤ p.value T

/-- Product additivity and the price of the diagonal on `u,C` give this bound
for a product with a finite common label. -/
def SitePriceEval.DiagonalControlBound (p : SitePriceEval K B C) (E : ℝ) : Prop :=
  ∀ {Tag U : Type} {X : B → Type} {Y : C → Type}
    [Fintype Tag] [Nonempty Tag] [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i)),
    p.value (diagonalControl (Tag := Tag) T) ≤ p.value T + E * Real.logb 2 (Fintype.card Tag)

variable {U J L Tag : Type} {X : B → Type} {Y : C → Type}
  [Fintype U] [Fintype J] [DecidableEq J] [Fintype Tag] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- Equation `doubling-control-a`. -/
theorem taggedWord_price_upper_a (a : SitePriceEval K B C) {E : ℝ}
    (hdiag : a.DiagonalControlBound E) [Nonempty Tag]
    (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (s : J → L) (perm : Tag → Equiv.Perm J) :
    a.value (tagged (fun t y i => y i ∘ perm t) (wordProduct T s)) ≤
      a.value (wordProduct T s) + E * Real.logb 2 (Fintype.card Tag) := by
  exact (a.mono (tagged_siteRestriction_diagonal (wordProduct T s)
    (fun t _ y => y ∘ perm t))).trans (hdiag (Tag := Tag) _)

/-- Equation `doubling-control-bc`. The slice inequality is used only at the
tagged tensor. Reordered words with an empty fiber give the zero map, so the
same estimate also holds for those summands over arbitrary characteristic. -/
theorem taggedWord_price_upper_bc (a b c : SitePriceEval K B C) {E : ℝ}
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hcSum : c.OrdinarySumBound E)
    [Fintype L] [Nonempty L] (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (s : J → L)
    (perm : Tag → Equiv.Perm J)
    (hslice : let Z := tagged (fun t y i => y i ∘ perm t) (wordProduct T s)
      a.value Z ≤ b.value Z + c.value Z) :
    a.value (tagged (fun t y i => y i ∘ perm t) (wordProduct T s)) ≤
      b.value (wordProduct T s) + c.value (wordProduct T s) +
        E * (Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L) := by
  classical
  let Z := tagged (fun t y i => y i ∘ perm t) (wordProduct T s)
  change a.value Z ≤ _ at hslice ⊢
  have hB : b.value Z ≤ b.value (wordProduct T s) :=
    hb (wordProduct T s) (groupedCMap (fun t y i => y i ∘ perm t))
  let G (q : J → L) (S : Tensor K (J → U) (∀ i, J → X i) (∀ i, J → Y i)) :
      Tensor K (Tag × (J → U)) (∀ i, J → X i) (∀ i, J → Y i) := fun u x y =>
    groupedBMap perm s q (fun v => S v.1 v.2 y) (u, x)
  let parts (q : J → L) := G q (wordProduct T q)
  have he : Z = fun u x y => ∑ q, parts q u x y :=
    funext fun u => funext fun x => funext fun y =>
      tagged_wordProduct_eq_groupedB_sum T s perm u x y
  obtain ⟨q, hq⟩ := hcSum parts
  rw [← he] at hq
  have hpart : c.value (parts q) ≤ c.value (wordProduct T s) := by
    by_cases hit : ∃ t, s ∘ (perm t).symm = q
    · obtain ⟨t, rfl⟩ := hit
      exact (hc _ (groupedBMap perm s _)).trans (c.mono (wordProduct_reorder_restriction T s _))
    · have hzero : parts q = G q (wordProduct T s) := by
        funext u x y
        have h : s ∘ (perm u.1).symm ≠ q := fun h => hit ⟨u.1, h⟩
        simp [parts, G, groupedBMap, h]
      rw [hzero]
      exact hc _ (groupedBMap perm s _)
  have hcard : Real.logb 2 (Fintype.card (J → L)) =
      (Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L) := by
    simp [Real.logb_pow]
  rw [hcard] at hq
  calc
    a.value Z ≤ b.value Z + c.value Z := hslice
    _ ≤ b.value (wordProduct T s) +
        (c.value (wordProduct T s) + E * ((Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L))) :=
      add_le_add hB (hq.trans (add_le_add_left hpart _))
    _ = _ := by ring

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchSelection.lean
section

/-! # Selecting a common product summand in the permutation stretch

The lower restriction and both upper restrictions are applied to the same tagged
ordinary sum. Choosing a term once, via the ordinary-sum bound for `a`, preserves
both upper estimates when its tag is removed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
open MatrixMultiplication.Foundation

section

open PermutationStretch PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    {R UB UC J W L Tag : Type} [Fintype R] [Fintype UB] [Fintype UC]
    [Fintype J] [DecidableEq J] [Fintype W] [Fintype L] [Nonempty L] [Fintype Tag] [Nonempty Tag]

omit [Nonempty L] [Nonempty Tag] in
/-- The source and target of the tagged-power expansion use sitewise permutations
of coordinates. The maps below make the expansion an ordinary sum in a single
format up to restriction. -/
theorem tagged_expansion_restriction (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (b : ∀ h, R × X h) (c : ∀ i, R × Y i),
      diagonalCoeff w (fun h => (b h).1) * diagonalCoeff w (fun i => (c i).1) *
        P u (fun h => (b h).2) * Q v (fun i => (c i).2) = ∑ l, T l (w, u, v) b c) :
    SiteRestriction (PermutationStretch.tagged (R := R) perm P Q) (fun u b c => ∑ s : J → L,
      PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c) := by
  let center (a : Tag × (J → R) × (J → UB) × (J → UC)) :=
    (a.1, fun j => (a.2.1 j, a.2.2.1 j, a.2.2.2 j))
  let left (h : B) (b : (J → R) × (J → X h)) := fun j => (b.1 j, b.2 j)
  let right (i : C) (c : (J → R) × (J → Y i)) := fun j => (c.1 j, c.2 j)
  let S := fun u b c => ∑ s : J → L,
    PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c
  have h : PermutationStretch.tagged (R := R) perm P Q =
      Tensor.pullback center (fun b h => left h (b h)) (fun c i => right i (c i)) S :=
    funext fun a => funext fun b => funext fun c => tagged_sharedPower_eq_sum_wordProduct perm P Q T hsum a b c
  change SiteRestriction _ S
  rw [h]
  exact siteRestriction_pullback center left right S

/-- For each power length, a word `s` witnesses all three price inequalities in
the proof of Lemma `stretch`. The input `hslice` is the bound from the two
collapsed slice placements. -/
theorem exists_stretch_word (a b c : SitePriceEval K B C) {D E : ℝ}
    (haSum : a.OrdinarySumBound D) (haDiag : a.DiagonalControlBound E)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hcSum : c.OrdinarySumBound E)
    (word : W ↪ (J → R)) (perm : Tag → Equiv.Perm J) (hcover : ∀ i j, ∃ t, word j ∘ perm t = word i)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (x : ∀ h, R × X h) (y : ∀ i, R × Y i),
      diagonalCoeff w (fun h => (x h).1) * diagonalCoeff w (fun i => (y i).1) *
        P u (fun h => (x h).2) * Q v (fun i => (y i).2) = ∑ l, T l (w, u, v) x y)
    (hslice : ∀ s : J → L,
      let Z := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
      a.value Z ≤ b.value Z + c.value Z) :
    ∃ (s : J → L) (z : ℝ),
      a.value (independent (W := W) (M := J) P Q) ≤ z + D * Fintype.card J * Real.logb 2 (Fintype.card L) ∧
      z ≤ a.value (wordProduct T s) + E * Real.logb 2 (Fintype.card Tag) ∧
      z ≤ b.value (wordProduct T s) + c.value (wordProduct T s) +
        E * Fintype.card J * Real.logb 2 (Fintype.card L) := by
  let Z (s : J → L) := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
  have hlower := a.mono (independent_restriction word perm hcover P Q)
  have hexpand := a.mono (tagged_expansion_restriction perm P Q T hsum)
  obtain ⟨s, hs⟩ := haSum Z
  refine ⟨s, a.value (Z s), ?_, taggedWord_price_upper_a a haDiag T s perm,
    taggedWord_price_upper_bc a b c hb hc hcSum T s perm (hslice s)⟩
  exact (hlower.trans hexpand).trans (by simpa [Real.logb_pow, mul_assoc] using hs)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ScalarSpanDescent.lean
section

/-! # Descent of span membership under scalar extension -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- If scalar extension expresses a ground-field function in the span of a finite
family of ground-field functions, an expansion already exists over the ground field. -/
theorem mem_span_of_map_mem_span {F E X J : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype J] (x : X → F) (U : J → X → F)
    (h : (fun i => algebraMap F E (x i)) ∈
      Submodule.span E (Set.range (fun j i => algebraMap F E (U j i)))) :
    x ∈ Submodule.span F (Set.range U) := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap F E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F E).injective)
  have retract (t : F) : l (algebraMap F E t) = t := LinearMap.congr_fun hl t
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp h
  refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨fun j => l (a j), ?_⟩
  funext i
  have hi := congrFun ha i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  have hli := congrArg l hi
  rw [map_sum, retract] at hli
  convert hli using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (a j), ← Algebra.smul_def, l.map_smul]
  exact mul_comm _ _

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Rank.lean
section

/-! # The height and radical tests for rectangular matrix multiplication

The load at a site is the sum of its incident logarithmic wire dimensions.
This file proves the equivalence of the two numerical tests in the rectangular
rank theorem, including the cases of zero loads and saturated flattenings.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped BigOperators Topology
noncomputable section

/-- The three site loads for the cyclically ordered wires. -/
def loads (w12 w23 w31 : ℝ) : Fin 3 → ℝ := ![w31 + w12, w12 + w23, w23 + w31]

/-- Inequality (height-bound), tested at independently chosen positive heights. -/
def HeightTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1)

/-- The flattening and radical inequalities of the rectangular rank theorem. -/
def RadicalTest (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  (∀ i, m i ≤ L) ∧ L ≤ ∑ i, Real.sqrt (L ^ 2 - m i ^ 2)

/-- The diagonal-price upper bound is positive for every triple of heights. -/
theorem heightDenom_pos (a : Fin 3 → ℝ) : 0 < ∑ i, Real.sqrt (1 + a i ^ 2) - 1 := by
  have h i : 1 ≤ Real.sqrt (1 + a i ^ 2) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (a i)])
  rw [Fin.sum_univ_three]
  linarith [h 0, h 1, h 2]

theorem HeightTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : HeightTest m L) (hLU : L ≤ U) :
    HeightTest m U := by
  intro a ha
  exact (h a ha).trans (mul_le_mul_of_nonneg_right hLU (heightDenom_pos a).le)

private theorem le_at_right_endpoint {f g : ℝ → ℝ} {x : ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ y, x < y → f y ≤ g y) : f x ≤ g x := by
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] x) hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with y hy using h y hy

/-- Zero-height sites are obtained by approaching from positive heights. -/
theorem HeightTest.nonnegHeights {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a i * m i ≤ L * (∑ i, Real.sqrt (1 + a i ^ 2) - 1) := by
  let f (t : ℝ) := ∑ i, (a i + t) * m i
  let g (t : ℝ) := L * (∑ i, Real.sqrt (1 + (a i + t) ^ 2) - 1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have bound : f 0 ≤ g 0 := le_at_right_endpoint hf hg
    (fun t ht => h (fun i => a i + t) (fun i => add_pos_of_nonneg_of_pos (ha i) ht))
  simpa [f, g] using bound

theorem HeightTest.nonneg {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) : 0 ≤ L := by
  have hzero := h.nonnegHeights (fun _ => 0) (fun _ => le_rfl)
  norm_num [Fin.sum_univ_three] at hzero
  linarith

/-- Sending one height to infinity gives the corresponding flattening inequality. -/
theorem HeightTest.load_le {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L) (i : Fin 3) :
    m i ≤ L := by
  by_contra! hsmall
  let x := (2 * L + 1) / (m i - L)
  have hx : 0 < x := div_pos (by linarith [h.nonneg]) (sub_pos.mpr hsmall)
  have hax := h.nonnegHeights (fun j => if j = i then x else 0)
    (fun j => by split <;> positivity)
  have hbound : x * m i ≤ L * (Real.sqrt (1 + x ^ 2) + 1) := by
    fin_cases i <;> simp [Fin.sum_univ_three] at hax ⊢ <;> linarith
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hden : x * (m i - L) = 2 * L + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hsmall.ne')
  nlinarith [mul_le_mul_of_nonneg_left hs h.nonneg]

private theorem minimizing_height {p b : ℝ} (hb : 0 ≤ b) (hbp : b < p) :
    let r := Real.sqrt (p ^ 2 - b ^ 2)
    p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r := by
  dsimp only
  let r := Real.sqrt (p ^ 2 - b ^ 2)
  have hdiff : 0 < p ^ 2 - b ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hbp) (show 0 < p + b by linarith)]
  have hr : 0 < r := Real.sqrt_pos.2 hdiff
  have hrsq : r ^ 2 = p ^ 2 - b ^ 2 := Real.sq_sqrt hdiff.le
  have hs : Real.sqrt (1 + (b / r) ^ 2) = p / r := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (hb.trans hbp.le) hr.le)).mpr
    field_simp
    nlinarith
  change p * Real.sqrt (1 + (b / r) ^ 2) - (b / r) * b = r
  rw [hs]
  field_simp
  nlinarith

/-- Minimize each summand after increasing the rank parameter, then let it decrease to
its original value. This also handles sites with load equal to that parameter. -/
theorem HeightTest.radicalTest {m : Fin 3 → ℝ} {L : ℝ} (h : HeightTest m L)
    (hm : ∀ i, 0 ≤ m i) : RadicalTest m L := by
  refine ⟨h.load_le, ?_⟩
  apply le_at_right_endpoint (f := id) (g := fun p => ∑ i, Real.sqrt (p ^ 2 - m i ^ 2))
    continuous_id (by fun_prop)
  intro p hp
  let a i := m i / Real.sqrt (p ^ 2 - m i ^ 2)
  have htest := (h.mono hp.le).nonnegHeights a (fun i => div_nonneg (hm i) (Real.sqrt_nonneg _))
  have hmin : ∀ i, p * Real.sqrt (1 + a i ^ 2) - a i * m i = Real.sqrt (p ^ 2 - m i ^ 2) :=
    fun i => minimizing_height (hm i) (lt_of_le_of_lt (h.load_le i) hp)
  change p ≤ _
  simp only [← hmin, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- The converse variational inequality follows from the two-dimensional Cauchy inequality. -/
theorem RadicalTest.heightTest {m : Fin 3 → ℝ} {L : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) : HeightTest m L := by
  intro a ha
  have hL := (hm 0).trans (h.1 0)
  have hterm (i) : a i * m i + Real.sqrt (L ^ 2 - m i ^ 2) ≤
      L * Real.sqrt (1 + a i ^ 2) := by
    let r := Real.sqrt (L ^ 2 - m i ^ 2)
    have hr : r ^ 2 = L ^ 2 - m i ^ 2 := Real.sq_sqrt (by
      nlinarith [mul_nonneg (sub_nonneg.mpr (h.1 i)) (add_nonneg hL (hm i))])
    have hs : Real.sqrt (1 + a i ^ 2) ^ 2 = 1 + a i ^ 2 := Real.sq_sqrt (by positivity)
    change a i * m i + r ≤ _
    apply le_of_sq_le_sq _ (mul_nonneg hL (Real.sqrt_nonneg _))
    calc
      (a i * m i + r) ^ 2 ≤ (a i * m i + r) ^ 2 + (a i * r - m i) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ = (a i ^ 2 + 1) * (m i ^ 2 + r ^ 2) := by ring
      _ = _ := by rw [hr, mul_pow, hs]; ring
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith [h.2]

theorem heightTest_iff_radicalTest {m : Fin 3 → ℝ} {L : ℝ} (hm : ∀ i, 0 ≤ m i) :
    HeightTest m L ↔ RadicalTest m L := ⟨(·.radicalTest hm), (·.heightTest hm)⟩

/-- Replacing log asymptotic rank by the logarithm of a larger rank measure
preserves both inequalities. -/
theorem RadicalTest.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : RadicalTest m L)
    (hm : ∀ i, 0 ≤ m i) (hLU : L ≤ U) : RadicalTest m U :=
  ((h.heightTest hm).mono hLU).radicalTest hm

/-- For three equal loads of size two the radical inequality gives the
superquadratic exponent constant. -/
theorem square_lower_bound {L : ℝ} (h : RadicalTest (fun _ => 2) L) :
    3 / Real.sqrt 2 ≤ L := by
  have hL : 2 ≤ L := h.1 0
  have hrad := h.2
  simp only [Fin.sum_univ_three] at hrad
  have hsq := Real.sq_sqrt (show 0 ≤ L ^ 2 - 2 ^ 2 by nlinarith [sq_nonneg (L - 2)])
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  rw [mul_pow, h2]
  nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg (L ^ 2 - 2 ^ 2)] :
    -(3 * Real.sqrt (L ^ 2 - 2 ^ 2)) ≤ L) (by linarith : L ≤ 3 * Real.sqrt (L ^ 2 - 2 ^ 2))]

theorem loads_nonneg {w12 w23 w31 : ℝ} (h12 : 0 ≤ w12) (h23 : 0 ≤ w23)
    (h31 : 0 ≤ w31) (i : Fin 3) : 0 ≤ loads w12 w23 w31 i := by
  fin_cases i <;> dsimp [loads] <;> positivity

/-- The sum of the three wire weights always passes the radical test. -/
theorem radicalTest_of_totalWireLoad_le {w12 w23 w31 L : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) (htotal : w12 + w23 + w31 ≤ L) :
    RadicalTest (loads w12 w23 w31) L := by
  let m := loads w12 w23 w31
  have hbound (i : Fin 3) : m i ≤ L := by fin_cases i <;> dsimp [m, loads] <;> linarith
  have hterm (i : Fin 3) : L - m i ≤ Real.sqrt (L ^ 2 - m i ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have hprod : 0 ≤ m i * (L - m i) :=
      mul_nonneg (loads_nonneg h12 h23 h31 i) (sub_nonneg.mpr (hbound i))
    nlinarith
  refine ⟨hbound, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Fin.sum_univ_three] at hsum ⊢
  dsimp [m, loads] at hsum ⊢
  linarith

/-- At square order the log-rank bound is proportional to the base-two
logarithm of the order, including order one. -/
theorem square_log_lower_bound {b L : ℝ} (h : HeightTest (loads b b b) L) :
    3 / Real.sqrt 2 * b ≤ L := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt (1 + (2 * Real.sqrt 2) ^ 2) = 3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr
    nlinarith
  have hh := h (fun _ => 2 * Real.sqrt 2) (fun _ => by positivity)
  simp only [Fin.sum_univ_three, loads, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, hden] at hh
  change 2 * Real.sqrt 2 * (b + b) + 2 * Real.sqrt 2 * (b + b) +
    2 * Real.sqrt 2 * (b + b) ≤ L * (3 + 3 + 3 - 1) at hh
  have heq : 3 / Real.sqrt 2 = 3 * Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  rw [heq]
  linarith

/-- A square tensor with the finite height bound at rank measure r has
rank measure at least the stated power of its order. -/
theorem square_rpow_lower_bound {n r : ℝ} (hn : 0 < n) (hr : 0 < r)
    (h : let b := Real.logb 2 n; HeightTest (loads b b b) (Real.logb 2 r)) :
    n ^ (3 / Real.sqrt 2) ≤ r := by
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos hn _) hr).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn]
  exact square_log_lower_bound h

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/RankSpan.lean
section

/-! # Rank of tensors in a finitely generated span -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

/-- A linear combination of a finite family of tensors of rank at most
`s` has rank at most `s` times the size of the family. -/
theorem rankAtMost_of_mem_span {F X Y Z I : Type*} [CommSemiring F] [Fintype I]
    (W : I → Tensor F X Y Z) {s : ℕ} (hW : ∀ i, (W i).RankAtMost s)
    {T : Tensor F X Y Z} (hT : T ∈ Submodule.span F (Set.range W)) :
    T.RankAtMost (Fintype.card I * s) := by
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hT
  choose a b c h using fun i => (hW i).scale (d i)
  let A (p : I × Fin s) := a p.1 p.2
  let B (p : I × Fin s) := b p.1 p.2
  let C (p : I × Fin s) := c p.1 p.2
  have heq : ∑ i, d i • W i = fun x y z =>
      ∑ p, Tensor.rankOne (A p) (B p) (C p) x y z := by
    funext x y z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => congrFun (congrFun (congrFun (h i) x) y) z)
  rw [heq]
  simpa using Tensor.rankAtMost_sum_rankOne A B C

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/RankProfileHistogram.lean
section

/-! # Histograms of the factor indices of a tensor power -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

/-- Counts the positions bearing each pair of a summand index and a basis index. -/
noncomputable def rankProfileHistogram {n r : ℕ} {X : Type*}
    (s : Fin n → Fin r) (x : Fin n → X) (p : Fin r × X) : Fin (n + 1) := by
  classical
  refine ⟨(Finset.univ.filter fun k => (s k, x k) = p).card, Nat.lt_succ_of_le ?_⟩
  simpa using Finset.card_filter_le Finset.univ (fun k => (s k, x k) = p)

/-- The monomial with exponent vector given by the joint histogram. -/
def rankProfileWeight {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (a : Fin r × X → Fin (n + 1)) : F :=
  ∏ p, L p.1 p.2 ^ (a p : ℕ)

/-- Grouping the factors in a tensor-power term by their pair of indices gives its weight. -/
theorem rankProfileWeight_histogram {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (s : Fin n → Fin r) (x : Fin n → X) :
    rankProfileWeight L (rankProfileHistogram s x) = ∏ k, L (s k) (x k) := by
  classical
  simpa only [rankProfileWeight, rankProfileHistogram, Finset.prod_const] using
    Finset.prod_fiberwise' Finset.univ (fun k => (s k, x k)) (fun p => L p.1 p.2)

end SpectralBooks
end LinearAlgebra
end OAI

end
