-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.RationalHitting.Rectangular

-- OAI/Computability/RationalHitting/PaddedRank.lean
section

namespace OAI

namespace RationalHitting.TestPolynomial
open Polynomial Matrix Module
open LaurentReduction SmallExpansion Rectangular RectangularExpansion
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

lemma polynomialMap_single (M : ℕ) (b : Fin M) :
    polynomialMap M (Pi.single b (1 : K)) = X^b.val := by
  ext j
  by_cases hj : j < M
  · rw [polynomialMap_coeff M _ ⟨j,hj⟩,coeff_X_pow]
    simp [Pi.single_apply,Fin.ext_iff,eq_comm]
  · rw [polynomialMap_coeff_high M _ j (Nat.le_of_not_gt hj)]
    rw [coeff_X_pow]
    have hb : b.val ≠ j := by omega
    simp [Ne.symm hb]

lemma taylor_matrix (M : ℕ) (a : K) (i j : Fin M) :
    LinearMap.toMatrix' (taylorCoordinates M a).toLinearMap i j =
      (((X + C a)^j.val : K[X]).coeff i.val) := by
  change taylorCoordinates M a (Pi.single j 1) i = _
  rw [taylorCoordinates_apply,polynomialMap_single,taylor_X_pow]

lemma taylorCoordinates_symm (M : ℕ) (a : K) :
    (taylorCoordinates M a).symm = taylorCoordinates M (-a) := by
  ext x i
  rfl

lemma reverseCoordinates_symm_apply (M : ℕ) (x : Fin M → K) :
    (reverseCoordinates M).symm x = fun j => x j.rev := rfl

lemma reverseTaylor_symm_matrix (M : ℕ) (a : K) (i j : Fin M) :
    LinearMap.toMatrix' (reverseTaylorCoordinates M a).symm.toLinearMap i j =
      (((X + C (-a))^j.rev.val : K[X]).coeff i.val) := by
  rw [LinearMap.toMatrix'_apply]
  simp only [reverseTaylorCoordinates, LinearEquiv.trans_symm,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, reverseCoordinates_symm_apply]
  rw [taylorCoordinates_symm]
  have he : (fun k : Fin M => (Pi.single j (1 : K) : Fin M → K) k.rev) =
      (Pi.single j.rev (1 : K) : Fin M → K) := by
    funext k
    simp only [Pi.single_apply]
    have hh : k.rev = j ↔ k = j.rev := by
      constructor <;> intro h
      · rw [← Fin.rev_rev k,h]
      · rw [h,Fin.rev_rev]
    congr 1
    exact propext hh
  rw [he,taylorCoordinates_apply,polynomialMap_single,taylor_X_pow]

/-- The reverse-Taylor test matrix over the univariate polynomial ring in t.
Summation over all M Taylor coordinates appends only zero terms. -/
def full (M : ℕ) (a : K) : Matrix (Fin M) (Fin M) K[X] := fun i j =>
  ∑ r : Fin M, C ((((X+C (-a))^r.rev.val : K[X]).coeff i.val) *
    (((X+C a)^j.val : K[X]).coeff r.val)) * X^r.val

def padded (M N : ℕ) (a : K) : Matrix (Fin M) (Fin M) K[X] :=
  fun i j => if j.val < N then full M a i j else 0

/-- The original t indeterminate embeds into the fresh Laurent indeterminate. -/
def embed : K[X] →+* F K := Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single 1 1)

lemma embed_C (a : K) : embed (C a) = HahnSeries.C a := by simp [embed]
lemma embed_X_pow (a : ℕ) : embed ((X : K[X])^a) = HahnSeries.single (a : ℤ) 1 := by
  simp [embed,HahnSeries.single_pow]

lemma full_embed (M : ℕ) (a : K) :
    (embed.mapMatrix (full M a)) = LinearMap.toMatrix' (testMap M a) := by
  apply Matrix.ext
  intro i j
  change embed (full M a i j) = testMap M a (Pi.single j 1) i
  simp only [full,map_sum,map_mul,embed_C,embed_X_pow]
  change _ = liftMap (reverseTaylorCoordinates M a).symm.toLinearMap
    (weightMap Fin.val (liftMap (taylorCoordinates M a).toLinearMap (Pi.single j 1))) i
  rw [liftMap_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [reverseTaylor_symm_matrix]
  have hin : liftMap (taylorCoordinates M a).toLinearMap (Pi.single j (1 : F K)) r =
      HahnSeries.C ((((X+C a)^j.val : K[X]).coeff r.val)) := by
    rw [liftMap_apply]
    simp [Pi.single_apply,taylorCoordinates_apply,polynomialMap_single]
  simp only [weightMap,LinearMap.coe_mk,AddHom.coe_mk,hin]
  ring

lemma full_natDegree_le (M : ℕ) (a : K) (i j : Fin M) :
    (full M a i j).natDegree ≤ M-1 := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  apply (natDegree_C_mul_le _ _).trans
  simpa using Nat.le_sub_one_of_lt r.isLt

lemma padded_natDegree_le (M N : ℕ) (a : K) (i j : Fin M) :
    (padded M N a i j).natDegree ≤ M-1 := by
  by_cases hj : j.val < N
  · simpa [padded,hj] using full_natDegree_le M a i j
  · simp [padded,hj]

end
end RationalHitting.TestPolynomial

namespace RationalHitting.PaddedRank
open Matrix Module
open TestPolynomial LaurentReduction SmallExpansion Rectangular RectangularExpansion
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def raw {w q M : ℕ} (A : Fin w → Matrix (Fin q) (Fin q) (F K))
    (R : Fin w → Matrix (Fin M) (Fin M) (F K)) :
    Matrix (Fin q × Fin M) (Fin q × Fin M) (F K) :=
  fun a b => ∑ i, A i a.1 b.1 * R i a.2 b.2

lemma raw_apply.{v_1} {K : Type v_1} [Field K] [CharZero K] {w q M : ℕ}
  (A : Fin w → Matrix (Fin q) (Fin q) (RationalHitting.LaurentReduction.F K))
  (R : Fin w → Matrix (Fin M) (Fin M) (RationalHitting.LaurentReduction.F K))
  (f : Fin q × Fin M → RationalHitting.LaurentReduction.F K) (α : Fin q) (j : Fin M) :
  (RationalHitting.PaddedRank.raw A R).mulVec f (α, j) =
    ∑ i, ∑ γ, A i α γ * (R i).mulVec (fun b => f (γ, b)) j := by
  simp only [Matrix.mulVec, dotProduct, raw, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin w)))
    (t := (Finset.univ : Finset (Fin q)))]
  apply Finset.sum_congr rfl
  intro γ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

def extend (q M N : ℕ) : (Fin q × Fin N → F K) →ₗ[F K] (Fin q × Fin M → F K) where
  toFun f a := if h : a.2.val < N then f (a.1,⟨a.2.val,h⟩) else 0
  map_add' f g := by ext a; dsimp; split_ifs <;> simp
  map_smul' c f := by ext a; dsimp; split_ifs <;> simp

lemma extend_low.{v_1} {K : Type v_1} [Field K] [CharZero K] (q M N : ℕ)
  (f : Fin q × Fin N → RationalHitting.LaurentReduction.F K) (α : Fin q) (j : Fin M) :
  N ≤ ↑j → (RationalHitting.PaddedRank.extend q M N) f (α, j) = 0 := by
  intro hj
  simp [extend,not_lt.mpr hj]

lemma extend_injective.{v_1} {K : Type v_1} [Field K] [CharZero K]
  (q M N : ℕ) (hNM : N ≤ M) :
  Function.Injective ⇑(RationalHitting.PaddedRank.extend (K := K) q M N) := by
  intro f g h
  funext ⟨α,j⟩
  have hh := congrFun h (α,⟨j.val,j.isLt.trans_le hNM⟩)
  simpa [extend,j.isLt] using hh

lemma padded_mulVec_low.{v_1} {K : Type v_1} [Field K] [CharZero K] (M N : ℕ)
  (a : K) (f : Fin M → RationalHitting.LaurentReduction.F K)
  (hf : ∀ (j : Fin M), N ≤ ↑j → f j = 0) :
  (RationalHitting.TestPolynomial.embed.mapMatrix
          (RationalHitting.TestPolynomial.padded M N a)).mulVec
      f =
    (RationalHitting.SmallExpansion.testMap M a) f := by
  rw [← Matrix.toLin'_toMatrix' (testMap M a), ← full_embed M a, Matrix.toLin'_apply]
  funext i
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < N
  · simp [padded,hj]
  · simp [padded,hj,hf j (Nat.le_of_not_gt hj)]

/-- The padded test matrices satisfy a rectangular rank lower bound,
using an invertible witness and the expansion theorem. -/
theorem rank_ge (w B M N q e : ℕ) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hMN : M = N+2*w^3*B) (hq : q ≤ B) (he : 0 < e)
    (points : Fin w → K) (hp : Function.Injective points)
    (A : Fin w → Matrix (Fin q) (Fin q) (F K))
    (X : Fin w → Matrix (Fin e) (Fin e) (F K))
    (hX : Function.Injective (blockEval A X)) :
    q*N ≤ (raw A (fun i => embed.mapMatrix (padded M N (points i)))).rank := by
  let R := fun i => embed.mapMatrix (padded M N (points i))
  let L := (raw A R).mulVecLin.comp (extend q M N)
  have hi : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    let f : Fin q → Fin M → F K := fun α j => extend q M N v (α,j)
    have hf : ∀ α j, N ≤ j.val → f α j = 0 := extend_low q M N v
    have hker : ∀ α, ∑ i, ∑ γ, A i α γ • testMap M (points i) (f γ) = 0 := by
      intro α
      funext j
      have hh := congrFun hv (α,j)
      change (raw A R).mulVec (extend q M N v) (α,j) = 0 at hh
      rw [raw_apply] at hh
      simpa only [R, f, padded_mulVec_low M N _ _ (hf _),
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hh
    have hzero := rectangular_kernel_zero w B M N q e hw hN hMN hq he points hp A X hX f hf hker
    have hext : extend q M N v = 0 := by
      funext ⟨α,j⟩
      exact congrFun (congrFun hzero α) j
    apply extend_injective q M N (by omega)
    simpa only [map_zero] using hext
  let E := LinearMap.toMatrix' (extend (K := K) q M N)
  have hE : E.mulVecLin = extend q M N := Matrix.toLin'_toMatrix' _
  have hr : (raw A R * E).rank = q*N := by
    rw [Matrix.rank,Matrix.mulVecLin_mul,hE]
    rw [LinearMap.finrank_range_of_inj hi]
    simp
  exact hr ▸ Matrix.rank_mul_le_left (raw A R) E

lemma numeric_gap (w B M N q : ℕ) (hq : 1 ≤ q) (hqB : q ≤ B)
    (hMN : M = N+2*w^3*B) (hM : B*(2*w^3*B) < M) : (q-1)*M < q*N := by
  have hh : q*(2*w^3*B) < M := (Nat.mul_le_mul_right _ hqB).trans_lt hM
  have hq' : q-1+1=q := by omega
  have heq : q*M = (q-1)*M+M := by
    calc
      _ = (q-1+1)*M := by rw [hq']
      _ = _ := by ring
  have heq' : q*N+q*(2*w^3*B) = (q-1)*M+M := by
    calc
      _ = q*M := by rw [hMN]; ring
      _ = _ := heq
  omega

end
end RationalHitting.PaddedRank

namespace RationalHitting.TestPolynomial
open Polynomial Matrix
open LaurentReduction
open scoped BigOperators
noncomputable section
variable {K E : Type*} [Field K] [Field E]

lemma map_taylor_coeff (φ : K →+* E) (a : K) (j r : ℕ) :
    φ (((X+C a)^j : K[X]).coeff r) = (((X+C (φ a))^j : E[X]).coeff r) := by
  rw [← Polynomial.coeff_map]
  simp

lemma full_map (φ : K →+* E) (M : ℕ) (a : K) (i j : Fin M) :
    (full M a i j).map φ = full M (φ a) i j := by
  unfold full
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul]
  rw [map_taylor_coeff φ (-a),map_taylor_coeff φ a,map_neg]

lemma padded_map (φ : K →+* E) (M N : ℕ) (a : K) (i j : Fin M) :
    (padded M N a i j).map φ = padded M N (φ a) i j := by
  by_cases hj : j.val < N <;> simp [padded,hj,full_map]

lemma eval₂_padded (φ : K →+* E) (M N : ℕ) (a : K) (i j : Fin M) :
    (padded M N a i j).eval₂ (HahnSeries.C.comp φ) (HahnSeries.single 1 1) =
      embed (padded M N (φ a) i j) := by
  rw [← padded_map φ M N a i j]
  change (padded M N a i j).eval₂ ((HahnSeries.C : E →+* F E).comp φ) (HahnSeries.single (1 : ℤ) 1) =
    ((padded M N a i j).map φ).eval₂ HahnSeries.C (HahnSeries.single 1 1)
  rw [Polynomial.eval₂_map]

end
end RationalHitting.TestPolynomial

end OAI

end

-- OAI/Computability/RationalHitting/QuantumSeries.lean
section

namespace OAI

namespace RationalHitting.QuantumSeries
open HahnSeries Module
open scoped BigOperators
noncomputable section
variable {Γ K R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field K] [Ring R] [Algebra K R] [Nontrivial R]

/-- Each exponent has the one-dimensional coefficient line of its ordered
quantum monomial. Lexicographic leading terms do not require a domain
matrix coefficient ring. -/
def line (B : Γ → Rˣ) (g : Γ) : Submodule K R := K ∙ (B g : R)

lemma line_mul.{v_1, v_2, v_3} {Γ : Type v_1} {K : Type v_2}
  {R : Type v_3} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K] [Ring R]
  [Algebra K R] [Nontrivial R] (B : Γ → Rˣ)
  (hB : ∀ (g h : Γ), ∃ c : K, (B g : R) * (B h : R) = c • (B (g + h) : R))
  {g h : Γ} {x y : R}
  (hx : x ∈ RationalHitting.QuantumSeries.line (K := K) B g)
  (hy : y ∈ RationalHitting.QuantumSeries.line (K := K) B h) :
  x * y ∈ RationalHitting.QuantumSeries.line (K := K) B (g + h) := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨c, hc⟩ := hB g h
  rw [smul_mul_assoc, mul_smul_comm, hc, smul_smul, smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨a*b*c, rfl⟩

lemma line_isUnit.{v_1, v_2, v_3} {Γ : Type v_1} {K : Type v_2}
  {R : Type v_3} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K] [Ring R]
  [Algebra K R] [Nontrivial R] (B : Γ → Rˣ) {g : Γ} {x : R}
  (hx : x ∈ RationalHitting.QuantumSeries.line (K := K) B g) (hne : x ≠ 0) : IsUnit x := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have ha : a ≠ 0 := by intro h; simp [h] at hne
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr ha).map (algebraMap K R)).mul (B g).isUnit

def coefficientRing (B : Γ → Rˣ) (h0 : B 0 = 1)
    (hB : ∀ g h, ∃ c : K, (B g : R)*(B h : R) = c • (B (g+h) : R)) :
    Subring (HahnSeries Γ R) where
  carrier := {x | ∀ g, x.coeff g ∈ line (K := K) B g}
  zero_mem' := fun g => (line (K := K) B g).zero_mem
  one_mem' := by
    intro g
    by_cases hg : g = 0
    · subst g
      simp only [HahnSeries.coeff_one, line, h0, Units.val_one]
      exact Submodule.subset_span (Set.mem_singleton _)
    · simp [HahnSeries.coeff_one, hg]
  add_mem' := by
    intro x y hx hy g
    exact (line (K := K) B g).add_mem (hx g) (hy g)
  neg_mem' := by
    intro x hx g
    exact (line (K := K) B g).neg_mem (hx g)
  mul_mem' := by
    intro x y hx hy g
    rw [HahnSeries.coeff_mul]
    apply (line (K := K) B g).sum_mem
    intro ij hij
    have heq := (Finset.mem_antidiagonal.mp hij).2.2
    rw [← heq]
    exact line_mul B hB (hx ij.1) (hy ij.2)

lemma coefficientRing_noZeroDivisors (B : Γ → Rˣ) (h0 : B 0 = 1)
    (hB : ∀ g h, ∃ c : K, (B g : R)*(B h : R) = c • (B (g+h) : R)) :
    NoZeroDivisors (coefficientRing B h0 hB) := by
  constructor
  intro x y hxy
  by_contra hn
  have hx : x ≠ 0 := fun hx => hn (Or.inl hx)
  have hy : y ≠ 0 := fun hy => hn (Or.inr hy)
  have hx' : (x : HahnSeries Γ R) ≠ 0 := by exact_mod_cast hx
  have hy' : (y : HahnSeries Γ R) ≠ 0 := by exact_mod_cast hy
  have hxu : IsUnit (x : HahnSeries Γ R).leadingCoeff :=
    line_isUnit B (by rw [HahnSeries.leadingCoeff_eq]; exact x.property _)
      (HahnSeries.leadingCoeff_ne_zero.mpr hx')
  have hyu : IsUnit (y : HahnSeries Γ R).leadingCoeff :=
    line_isUnit B (by rw [HahnSeries.leadingCoeff_eq]; exact y.property _)
      (HahnSeries.leadingCoeff_ne_zero.mpr hy')
  have hh := congrArg (fun z : coefficientRing B h0 hB =>
    (z : HahnSeries Γ R).coeff ((x : HahnSeries Γ R).order + (y : HahnSeries Γ R).order)) hxy
  change ((x : HahnSeries Γ R)*(y : HahnSeries Γ R)).coeff _ = 0 at hh
  rw [HahnSeries.coeff_mul_order_add_order] at hh
  exact (hxu.mul hyu).ne_zero hh

end
end RationalHitting.QuantumSeries


/- Noncommutative version of the geometric Hahn-series argument used for the
   quantum division lift in the main hitting-list construction. -/
namespace RationalHitting.HahnGeometric
open HahnSeries HahnSeries.SummableFamily Finset Function
noncomputable section
variable {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Ring R]

theorem power_finite_co_support {x : R⟦Γ⟧} (hx : 0 < x.orderTop) (g : Γ) :
    Set.Finite {a | ((fun n ↦ x ^ n) a).coeff g ≠ 0} := by
  have hpwo : Set.IsPWO (⋃ n, support (x ^ n)) :=
    isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp <| le_of_lt hx)
  by_cases h0 : x = 0; · exact h0 ▸ Set.Finite.subset (Set.finite_singleton 0) (co_support_zero g)
  by_cases hg : g ∈ ⋃ n : ℕ, { g | (x ^ n).coeff g ≠ 0 }
  swap; · exact Set.finite_empty.subset fun n hn => hg (Set.mem_iUnion.2 ⟨n, hn⟩)
  apply hpwo.isWF.induction hg
  intro y ys hy
  refine ((((antidiagonal x.isPWO_support hpwo y).finite_toSet.biUnion
    fun ij hij => hy ij.snd (Finset.mem_antidiagonal.1 (mem_coe.1 hij)).2.1 ?_).image Nat.succ).union
      (Set.finite_singleton 0)).subset ?_
  · obtain ⟨hi, _, rfl⟩ := Finset.mem_antidiagonal.1 (mem_coe.1 hij)
    exact lt_add_of_pos_left ij.2 <| lt_of_lt_of_le ((zero_lt_orderTop_iff h0).mp hx) <|
      order_le_of_coeff_ne_zero <| Function.mem_support.mp hi
  · rintro (_ | n) hn
    · exact Set.mem_union_right _ (Set.mem_singleton 0)
    · obtain ⟨i, hi, j, hj, rfl⟩ := support_mul_subset hn
      refine Set.mem_union_left _ ⟨n, Set.mem_iUnion.2 ⟨⟨j, i⟩, Set.mem_iUnion.2 ⟨?_, hi⟩⟩, rfl⟩
      simp only [mem_coe, Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, Set.mem_iUnion]
      exact ⟨hj, ⟨n, hi⟩, add_comm j i⟩

/-- A summable family of geometricPowers of a Hahn series `x`. If `x` has non-positive `orderTop`, then
return a junk value given by pretending `x = 0`. -/
@[simps]
def geometricPowers (x : R⟦Γ⟧) : SummableFamily Γ R ℕ where
  toFun n := (if 0 < x.orderTop then x else 0) ^ n
  isPWO_iUnion_support' := by
    by_cases h : 0 < x.orderTop
    · simp only [h, ↓reduceIte]
      exact isPWO_iUnion_support_powers (zero_le_orderTop_iff.mp <| le_of_lt h)
    · simp only [h, ↓reduceIte]
      apply isPWO_iUnion_support_powers
      rw [order_zero]
  finite_co_support' g := by
    by_cases h : 0 < x.orderTop
    · simp only [h, ↓reduceIte]
      exact power_finite_co_support h g
    · simp only [h, ↓reduceIte]
      exact power_finite_co_support (orderTop_zero (R := R) (Γ := Γ) ▸ WithTop.top_pos) g

theorem geometricPowers_of_orderTop_pos {x : R⟦Γ⟧} (hx : 0 < x.orderTop) (n : ℕ) :
    geometricPowers x n = x ^ n := by
  simp [hx]

theorem geometricPowers_of_not_orderTop_pos {x : R⟦Γ⟧} (hx : ¬ 0 < x.orderTop) :
    geometricPowers x = .single 0 1 := by
  ext a
  obtain rfl | ha := eq_or_ne a 0 <;> simp [geometricPowers, *]

@[simp]
theorem geometricPowers_zero : geometricPowers (0 : R⟦Γ⟧) = .single 0 1 := by
  ext n
  rw [geometricPowers_of_orderTop_pos (by simp)]
  obtain rfl | ha := eq_or_ne n 0 <;> simp [*]

variable {x : R⟦Γ⟧} (hx : 0 < x.orderTop)

include hx in
@[simp]
theorem coe_geometricPowers : ⇑(geometricPowers x) = HPow.hPow x := by
  ext1 n
  simp [hx]

include hx in
theorem embDomain_succ_smul_geometricPowers :
    (x • geometricPowers x).embDomain ⟨Nat.succ, Nat.succ_injective⟩ =
      geometricPowers x - SummableFamily.ofFinsupp (Finsupp.single 0 1) := by
  apply SummableFamily.ext
  rintro (_ | n)
  · simp [hx]
  · -- FIXME: smul_eq_mul introduces type confusion between HahnModule and HahnSeries.
    simp [embDomain_apply, of_symm_smul_of_eq_mul, geometricPowers_of_orderTop_pos hx, pow_succ',
      -smul_eq_mul]

include hx in
theorem one_sub_self_mul_hsum_geometricPowers : (1 - x) * (geometricPowers x).hsum = 1 := by
  rw [← hsum_smul, sub_smul 1 x (geometricPowers x), one_smul, hsum_sub, ←
    hsum_embDomain (x • geometricPowers x) ⟨Nat.succ, Nat.succ_injective⟩, embDomain_succ_smul_geometricPowers hx]
  simp

/-- A unit leading coefficient permits the usual normalization, without any
commutativity assumption on the coefficient ring. -/
lemma normalized_pos (x : HahnSeries Γ R) (u : Rˣ)
    (hu : x.leadingCoeff = (u : R)) :
    0 < (1 - single (-x.order) (↑u⁻¹ : R) * x).orderTop := by
  let y := x - single x.order x.leadingCoeff
  have hi : (↑u⁻¹ : R) * x.leadingCoeff = 1 := by rw [hu]; simp
  by_cases hy : y = 0
  · have hx : x = single x.order x.leadingCoeff := sub_eq_zero.mp hy
    have hh : single (-x.order) (↑u⁻¹ : R) * x = 1 := by
      calc
        _ = single (-x.order) (↑u⁻¹ : R) * single x.order x.leadingCoeff :=
          congrArg (fun z => single (-x.order) (↑u⁻¹ : R) * z) hx
        _ = 1 := by rw [single_mul_single, hi, neg_add_cancel, single_zero_one]
    simp [hh]
  · have hy' : 0 < (single (-x.order) (↑u⁻¹ : R) * y).order := by
      rw [order_single_mul_of_isRegular (u⁻¹).isUnit.isRegular hy]
      have : x.order < y.order :=
        order_lt_order_of_eq_add_single (sub_add_cancel x _).symm hy
      simpa using add_lt_add_left this (-x.order)
    have heq : 1 - single (-x.order) (↑u⁻¹ : R) * x =
        -(single (-x.order) (↑u⁻¹ : R) * y) := by
      calc
        _ = 1 - single (-x.order) (↑u⁻¹ : R) * (y + single x.order x.leadingCoeff) :=
          congrArg (fun z => 1 - single (-x.order) (↑u⁻¹ : R) * z) (sub_add_cancel x _).symm
        _ = _ := by rw [mul_add, single_mul_single, hi, neg_add_cancel, single_zero_one]; abel
    rw [heq, orderTop_neg]
    exact zero_lt_orderTop_of_order hy'

lemma normalized_right_inverse (x : HahnSeries Γ R) (u : Rˣ)
    (hu : x.leadingCoeff = (u : R)) :
    x * ((geometricPowers (1-single (-x.order) (↑u⁻¹ : R)*x)).hsum *
      single (-x.order) (↑u⁻¹ : R)) = 1 := by
  let v : HahnSeries Γ R := single (-x.order) (↑u⁻¹ : R)
  let v' : HahnSeries Γ R := single x.order (u : R)
  have hv : v' * v = 1 := by simp [v', v, single_mul_single]
  have hh := one_sub_self_mul_hsum_geometricPowers (normalized_pos x u hu)
  rw [sub_sub_cancel] at hh
  change (v*x)*(geometricPowers (1-v*x)).hsum = 1 at hh
  calc
    _ = (v'*((v*x)*(geometricPowers (1-v*x)).hsum))*v := by simp only [← mul_assoc, hv, one_mul]; rfl
    _ = 1 := by rw [hh, mul_one, hv]

end
end RationalHitting.HahnGeometric


namespace RationalHitting.QuantumSeries
open HahnSeries HahnSeries.SummableFamily
open RationalHitting.HahnGeometric
open scoped BigOperators
noncomputable section
variable {Γ K R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Field K] [Ring R] [Algebra K R] [Nontrivial R]
variable (B : Γ → Rˣ) (h0 : B 0 = 1)
  (hB : ∀ g h, ∃ c : K, (B g : R)*(B h : R) = c • (B (g+h) : R))

lemma line_inv_unit.{v_1, v_2, v_3} {Γ : Type v_1} {K : Type v_2}
  {R : Type v_3} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K] [Ring R]
  [Algebra K R] [Nontrivial R] (B : Γ → Rˣ) (h0 : B 0 = 1)
  (hB : ∀ (g h : Γ), ∃ c : K, (B g : R) * (B h : R) = c • (B (g + h) : R))
  {g : Γ} (u : Rˣ)
  (hu : ↑u ∈ RationalHitting.QuantumSeries.line (K := K) B g) :
  ↑u⁻¹ ∈ RationalHitting.QuantumSeries.line (K := K) B (-g) := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c, hc⟩ := hB g (-g)
  rw [add_neg_cancel, h0, Units.val_one] at hc
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha; exact u.ne_zero ha.symm
  have hc0 : c ≠ 0 := by
    intro h
    simp only [h, zero_smul] at hc
    exact ((B g).isUnit.mul (B (-g)).isUnit).ne_zero hc
  have hy : (u : R) * ((a*c)⁻¹ • (B (-g) : R)) = 1 := by
    rw [← ha, smul_mul_assoc, mul_smul_comm, hc, smul_smul, smul_smul]
    rw [show a*(a*c)⁻¹*c = 1 by field_simp, one_smul]
  have heq : (↑u⁻¹ : R) = (a*c)⁻¹ • (B (-g) : R) := by
    calc
      _ = (↑u⁻¹ : R) * 1 := (mul_one _).symm
      _ = (↑u⁻¹ : R) * ((u : R) * ((a*c)⁻¹ • (B (-g) : R))) := by rw [hy]
      _ = _ := by rw [← mul_assoc]; simp
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

lemma single_mem {g : Γ} {r : R} (hr : r ∈ line (K := K) B g) :
    single g r ∈ coefficientRing B h0 hB := by
  intro a
  by_cases h : g = a
  · subst a; simpa using hr
  · simp [Ne.symm h]

lemma hsum_mem {α : Type*} (x : SummableFamily Γ R α)
    (hx : ∀ i, x i ∈ coefficientRing B h0 hB) :
    x.hsum ∈ coefficientRing B h0 hB := by
  intro g
  rw [coeff_hsum_eq_sum]
  apply Submodule.sum_mem
  intro i hi
  exact hx i g

lemma inverse_candidate_mem (x : HahnSeries Γ R)
    (hx : x ∈ coefficientRing B h0 hB) (u : Rˣ) (hu : x.leadingCoeff = (u : R)) :
    (geometricPowers (1-single (-x.order) (↑u⁻¹ : R)*x)).hsum *
      single (-x.order) (↑u⁻¹ : R) ∈ coefficientRing B h0 hB := by
  have hline : x.leadingCoeff ∈ line (K := K) B x.order := by
    rw [leadingCoeff_eq]; exact hx _
  let v : HahnSeries Γ R := single (-x.order) (↑u⁻¹ : R)
  have hv : v ∈ coefficientRing B h0 hB :=
    single_mem B h0 hB (line_inv_unit B h0 hB u (hu ▸ hline))
  let z : HahnSeries Γ R := 1-v*x
  have hz : z ∈ coefficientRing B h0 hB :=
    (coefficientRing B h0 hB).sub_mem (coefficientRing B h0 hB).one_mem
      ((coefficientRing B h0 hB).mul_mem hv hx)
  have hz0 : 0 < z.orderTop := normalized_pos x u hu
  have hpow : ∀ i, geometricPowers z i ∈ coefficientRing B h0 hB := by
    intro i
    rw [geometricPowers_of_orderTop_pos hz0]
    exact (coefficientRing B h0 hB).pow_mem hz i
  exact (coefficientRing B h0 hB).mul_mem (hsum_mem B h0 hB _ hpow) hv

lemma inverse_exists (x : coefficientRing B h0 hB) (hx : x ≠ 0) :
    ∃ y : coefficientRing B h0 hB, x*y = 1 := by
  have hx' : (x : HahnSeries Γ R) ≠ 0 := by
    intro h; apply hx; exact Subtype.ext h
  have hline : (x : HahnSeries Γ R).leadingCoeff ∈
      line (K := K) B (x : HahnSeries Γ R).order := by
    rw [leadingCoeff_eq]; exact x.property _
  obtain ⟨u, hu⟩ := line_isUnit (K := K) B hline (leadingCoeff_ne_zero.mpr hx')
  let y : HahnSeries Γ R := (geometricPowers
    (1-single (-(x : HahnSeries Γ R).order) (↑u⁻¹ : R)*(x : HahnSeries Γ R))).hsum *
      single (-(x : HahnSeries Γ R).order) (↑u⁻¹ : R)
  have hy : y ∈ coefficientRing B h0 hB :=
    inverse_candidate_mem B h0 hB x x.property u hu.symm
  have heq := normalized_right_inverse (x : HahnSeries Γ R) u hu.symm
  refine ⟨⟨y, hy⟩, ?_⟩
  exact Subtype.ext heq

lemma coefficientRing_isUnit_or_eq_zero (x : coefficientRing B h0 hB) :
    IsUnit x ∨ x = 0 := by
  by_cases hx : x = 0
  · exact Or.inr hx
  left
  let := coefficientRing_noZeroDivisors B h0 hB
  obtain ⟨y, hy⟩ := inverse_exists B h0 hB x hx
  have hh : y*x = 1 := by
    have hz : x*(y*x-1) = 0 := by rw [mul_sub, ← mul_assoc, hy, one_mul, mul_one, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hx)
  exact ⟨⟨x,y,hy,hh⟩,rfl⟩

/-- An actual division ring containing all ordered quantum-monomial series;
no finite-dimensional-domain or external division-algebra theorem is assumed. -/
noncomputable abbrev divisionRing : DivisionRing (coefficientRing B h0 hB) :=
  DivisionRing.ofIsUnitOrEqZero (coefficientRing_isUnit_or_eq_zero B h0 hB)

end
end RationalHitting.QuantumSeries

end OAI

end

-- OAI/Computability/RationalHitting/QuantumMatrices.lean
section

namespace OAI

namespace RationalHitting.HahnMatrix
open HahnSeries Matrix
open scoped BigOperators
noncomputable section
variable {Γ R S : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Ring R] [Ring S]

def mapCoeff (φ : R →+* S) : HahnSeries Γ R →+* HahnSeries Γ S where
  toFun x := x.map φ.toZeroHom
  map_zero' := HahnSeries.map_zero φ.toZeroHom
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add φ.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom

lemma coeff_mul_support_superset (x y : HahnSeries Γ R) (a : Γ)
    (s t : Set Γ) (hs : s.IsPWO) (ht : t.IsPWO)
    (hxs : x.support ⊆ s) (hyt : y.support ⊆ t) :
    (x*y).coeff a = ∑ ij ∈ Finset.antidiagonal hs ht a,
      x.coeff ij.1 * y.coeff ij.2 := by
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_subset
  · intro ij hij
    rw [Finset.mem_antidiagonal] at hij ⊢
    exact ⟨hxs hij.1, hyt hij.2.1, hij.2.2⟩
  · intro ij hij hnot
    rw [Finset.mem_antidiagonal] at hij
    by_cases hx : x.coeff ij.1 = 0
    · simp [hx]
    by_cases hy : y.coeff ij.2 = 0
    · simp [hy]
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr ⟨hx,hy,hij.2.2⟩))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def entry (x : HahnSeries Γ (Matrix ι ι R)) (i j : ι) : HahnSeries Γ R :=
  x.map (⟨fun A => A i j, rfl⟩ : ZeroHom (Matrix ι ι R) R)

@[simp] lemma entry_coeff.{v_1, v_2, v_4} {Γ : Type v_1} {R : Type v_2}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Ring R] {ι : Type v_4} [Fintype ι]
  [DecidableEq ι] (x : HahnSeries Γ (Matrix ι ι R)) (i j : ι) (a : Γ) :
  (RationalHitting.HahnMatrix.entry x i j).coeff a = x.coeff a i j := rfl

lemma entry_support.{v_1, v_2, v_4} {Γ : Type v_1} {R : Type v_2}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Ring R] {ι : Type v_4} [Fintype ι]
  [DecidableEq ι] (x : HahnSeries Γ (Matrix ι ι R)) (i j : ι) :
  (RationalHitting.HahnMatrix.entry x i j).support ⊆ x.support := by
  intro a ha
  change x.coeff a ≠ 0
  intro h
  exact ha (by change x.coeff a i j = 0; rw [h]; rfl)

def split : HahnSeries Γ (Matrix ι ι R) →+* Matrix ι ι (HahnSeries Γ R) where
  toFun x := entry x
  map_zero' := by ext i j a; rfl
  map_one' := by
    ext i j a
    change (1 : HahnSeries Γ (Matrix ι ι R)).coeff a i j =
      (if i = j then (1 : HahnSeries Γ R) else 0).coeff a
    by_cases hi : i = j <;> by_cases ha : a = 0 <;> simp [hi,ha]
  map_add' x y := by ext i j a; rfl
  map_mul' x y := by
    ext i j a
    change (x*y).coeff a i j = (∑ k, entry x i k * entry y k j).coeff a
    rw [HahnSeries.coeff_mul, Matrix.sum_apply, HahnSeries.coeff_sum]
    simp_rw [coeff_mul_support_superset _ _ a x.support y.support
      x.isPWO_support y.isPWO_support (entry_support x i _) (entry_support y _ j)]
    rw [Finset.sum_comm]
    rfl

lemma split_injective : Function.Injective (split (Γ := Γ) (R := R) (ι := ι)) := by
  intro x y h
  ext a i j
  exact congrArg (fun z : Matrix ι ι (HahnSeries Γ R) => (z i j).coeff a) h

variable {K : Type*} [Field K]

/-- Scalar series embedded as scalar matrices at each coefficient. -/
def scalarSeries : HahnSeries Γ K →+* HahnSeries Γ (Matrix ι ι K) :=
  mapCoeff (algebraMap K (Matrix ι ι K))

lemma split_scalarSeries (x : HahnSeries Γ K) :
    split (scalarSeries (ι := ι) x) = algebraMap (HahnSeries Γ K)
      (Matrix ι ι (HahnSeries Γ K)) x := by
  ext i j a
  change (algebraMap K (Matrix ι ι K) (x.coeff a)) i j = _
  by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h, ]

lemma scalarSeries_commute (x : HahnSeries Γ K) (y : HahnSeries Γ (Matrix ι ι K)) :
    scalarSeries x * y = y * scalarSeries x := by
  apply split_injective
  rw [map_mul, map_mul, split_scalarSeries, Algebra.commutes]

/-- The natural scalar-series algebra structure, derived through an injective
matrix realization rather than assuming commutative matrix coefficients. -/
@[instance_reducible]
def seriesAlgebra : Algebra (HahnSeries Γ K) (HahnSeries Γ (Matrix ι ι K)) :=
  (scalarSeries (Γ := Γ) (K := K) (ι := ι)).toAlgebra'
    (fun x y => scalarSeries_commute x y)

end
end RationalHitting.HahnMatrix


namespace RationalHitting.QuantumMatrices
open Matrix
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {d : ℕ} [NeZero d]
variable (χ : AddChar (ZMod d) K)

/-- The Weyl monomial D^a S^b. -/
def weyl (a b : ZMod d) : Matrix (ZMod d) (ZMod d) K :=
  fun i j => if i = j+b then χ (a*i) else 0

@[simp] lemma weyl_zero.{v_1} {K : Type v_1} [Field K] {d : ℕ} [NeZero d]
  (χ : AddChar (ZMod d) K) : RationalHitting.QuantumMatrices.weyl χ 0 0 = 1 := by
  ext i j
  simp [weyl, Matrix.one_apply]

lemma weyl_mul (a b c e : ZMod d) :
    weyl χ a b * weyl χ c e = χ (-c*b) • weyl χ (a+c) (b+e) := by
  classical
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (i-b)]
  · simp only [weyl, sub_add_cancel, ite_true, Matrix.smul_apply, smul_eq_mul]
    have heq : i-b = j+e ↔ i = j+(b+e) := by constructor <;> intro h <;> linear_combination h
    by_cases h : i = j+(b+e)
    · simp only [ite_eq_left (heq.mpr h), ite_eq_left h]
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    · simp [heq, h]
  · intro k hk hne
    have h : i ≠ k+b := by intro heq; apply hne; rw [heq]; ring
    simp [weyl, h]
  · simp

lemma weyl_inverse_right (a b : ZMod d) :
    weyl χ a b * (χ (-a*b) • weyl χ (-a) (-b)) = 1 := by
  rw [Matrix.mul_smul, weyl_mul, add_neg_cancel, add_neg_cancel, weyl_zero, smul_smul,
    ← AddChar.map_add_eq_mul]
  have h : -a*b + -(-a)*b = 0 := by ring
  rw [h, AddChar.map_zero_eq_one, one_smul]

lemma weyl_inverse_left (a b : ZMod d) :
    (χ (-a*b) • weyl χ (-a) (-b)) * weyl χ a b = 1 := by
  rw [Matrix.smul_mul, weyl_mul, neg_add_cancel, neg_add_cancel, weyl_zero, smul_smul,
    ← AddChar.map_add_eq_mul]
  have h : -a*b + -a*(-b) = 0 := by ring
  rw [h, AddChar.map_zero_eq_one, one_smul]

def weylUnit (a b : ZMod d) : (Matrix (ZMod d) (ZMod d) K)ˣ :=
  ⟨weyl χ a b, χ (-a*b) • weyl χ (-a) (-b),
    weyl_inverse_right χ a b, weyl_inverse_left χ a b⟩

@[simp] lemma weylUnit_val (a b : ZMod d) : (weylUnit χ a b : Matrix _ _ K) = weyl χ a b := rfl

@[simp] lemma weylUnit_zero : weylUnit χ 0 0 = 1 := by
  apply Units.ext
  exact weyl_zero χ

end
end RationalHitting.QuantumMatrices

namespace RationalHitting.QuantumMatrices
open Matrix
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
variable (χ : AddChar (ZMod d) K) (hχ : χ.IsPrimitive)

def fourierCoeff (R : Matrix (ZMod d) (ZMod d) K) (a b : ZMod d) : K :=
  (d : K)⁻¹ * ∑ j, χ (-a*j) * R j (j-b)

lemma orthogonality.{v_1} {K : Type v_1} [Field K] [CharZero K] {d : ℕ}
  [NeZero d] (χ : AddChar (ZMod d) K) (hχ : χ.IsPrimitive) (x : ZMod d) :
  ∑ a, χ (a * x) = if x = 0 then ↑d else 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx, ZMod.card]
  · rw [ite_eq_right hx]
    simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (hχ hx)

include hχ in
/-- Fourier inversion on each cyclic matrix diagonal. -/

theorem fourier_reconstruction (R : Matrix (ZMod d) (ZMod d) K) :
    (∑ a, ∑ b, fourierCoeff χ R a b • weyl χ a b) = R := by
  classical
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, weyl]
  simp_rw [mul_ite, mul_zero]
  have heq (a : ZMod d) :
      (∑ b, if i = j+b then fourierCoeff χ R a b * χ (a*i) else 0) =
      fourierCoeff χ R a (i-j) * χ (a*i) := by
    rw [Finset.sum_eq_single (i-j)]
    · simp
    · intro b hb hne
      rw [ite_eq_right]
      intro h
      apply hne
      linear_combination -h
    · simp
  simp_rw [heq, fourierCoeff, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hc (k : ZMod d) :
      (∑ a, χ (-a*k) * R k (k-(i-j)) * χ (a*i)) =
      (if i = k then (d : K) else 0) * R k (k-(i-j)) := by
    calc
      _ = (∑ a, χ (a*(i-k))) * R k (k-(i-j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        rw [mul_right_comm, ← AddChar.map_add_eq_mul]
        congr 2
        ring
      _ = _ := by simp only [orthogonality χ hχ, sub_eq_zero]
  simp_rw [hc]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne d)]

end
end RationalHitting.QuantumMatrices


namespace RationalHitting.QuantumLift
open HahnSeries Matrix
open RationalHitting.QuantumSeries RationalHitting.QuantumMatrices
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
variable (χ : AddChar (ZMod d) K)

abbrev Exponents := ℤ ×ₗ ℤ
abbrev Ambient := HahnSeries Exponents (Matrix (ZMod d) (ZMod d) K)

def monomialUnit (g : Exponents) : (Matrix (ZMod d) (ZMod d) K)ˣ :=
  weylUnit χ (ofLex g).1 (ofLex g).2

lemma monomialUnit_zero.{v_1} {K : Type v_1} [Field K] [CharZero K] {d : ℕ}
  [NeZero d] (χ : AddChar (ZMod d) K) : RationalHitting.QuantumLift.monomialUnit χ 0 = 1 := by
  simp [monomialUnit]

lemma monomialUnit_mul.{v_1} {K : Type v_1} [Field K] [CharZero K] {d : ℕ}
  [NeZero d] (χ : AddChar (ZMod d) K) (g h : RationalHitting.QuantumLift.Exponents) :
  ∃ c : K,
    (RationalHitting.QuantumLift.monomialUnit χ g : Matrix (ZMod d) (ZMod d) K) *
        (RationalHitting.QuantumLift.monomialUnit χ h : Matrix (ZMod d) (ZMod d) K) =
      c • (RationalHitting.QuantumLift.monomialUnit χ (g + h) : Matrix (ZMod d) (ZMod d) K) := by
  refine ⟨χ (-((ofLex h).1 : ZMod d) * ((ofLex g).2 : ZMod d)), ?_⟩
  simp [monomialUnit, weyl_mul]

abbrev DivisionSubring := coefficientRing (monomialUnit χ) (monomialUnit_zero χ) (monomialUnit_mul χ)

noncomputable instance : DivisionRing (DivisionSubring χ) :=
  divisionRing (monomialUnit χ) (monomialUnit_zero χ) (monomialUnit_mul χ)

/-- The Fourier lift as a finite Hahn series. -/
def lift (R : Matrix (ZMod d) (ZMod d) K) : Ambient (K := K) (d := d) :=
  ∑ a : ZMod d, ∑ b : ZMod d,
    single (toLex ((a.val : ℤ), (b.val : ℤ))) (fourierCoeff χ R a b • weyl χ a b)

lemma lift_mem (R : Matrix (ZMod d) (ZMod d) K) : lift χ R ∈ DivisionSubring χ := by
  apply Subring.sum_mem
  intro a ha
  apply Subring.sum_mem
  intro b hb
  apply single_mem (monomialUnit χ) (monomialUnit_zero χ) (monomialUnit_mul χ)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨fourierCoeff χ R a b, ?_⟩
  simp [monomialUnit]

def liftD (R : Matrix (ZMod d) (ZMod d) K) : DivisionSubring χ := ⟨lift χ R, lift_mem χ R⟩

/-- The representation used in the rank-gap argument. Its coefficient field
is a commutative Hahn field; all inversion takes place inside the division
subring, never by adjoining arbitrary matrix-field scalars. -/
def representation : DivisionSubring χ →+* Matrix (ZMod d) (ZMod d) (HahnSeries Exponents K) :=
  (RationalHitting.HahnMatrix.split (Γ := Exponents)).comp (DivisionSubring χ).subtype

end
end RationalHitting.QuantumLift

end OAI

end

-- OAI/Computability/RationalHitting/BlockDivision.lean
section

namespace OAI

namespace RationalHitting.PolynomialHahn
open HahnSeries MvPolynomial
open scoped BigOperators
noncomputable section
abbrev Exponents := ℤ ×ₗ ℤ
variable {K : Type*} [Field K]

def exponent (m : Fin 2 →₀ ℕ) : Exponents := toLex ((m 0 : ℤ), (m 1 : ℤ))

lemma exponent_injective : Function.Injective exponent := by
  intro m n h
  have h' : ((m 0 : ℤ), (m 1 : ℤ)) = ((n 0 : ℤ), (n 1 : ℤ)) := congrArg ofLex h
  ext i
  fin_cases i
  · exact Int.ofNat.inj (by simpa using congrArg Prod.fst h')
  · exact Int.ofNat.inj (by simpa using congrArg Prod.snd h')

def variableSeries (i : Fin 2) : HahnSeries Exponents K :=
  single (if i = 0 then toLex (1,0) else toLex (0,1)) 1

def embed : MvPolynomial (Fin 2) K →+* HahnSeries Exponents K :=
  eval₂Hom (algebraMap K _) variableSeries

lemma embed_monomial (m : Fin 2 →₀ ℕ) (a : K) :
    embed (monomial m a) = single (exponent m) a := by
  rw [embed, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  have he : (m 0 : Exponents) * toLex (1,0) + (m 1 : Exponents) * toLex (0,1) =
      exponent m := by
    change toLex ((m 0 : ℤ)*1+(m 1 : ℤ)*0, (m 0 : ℤ)*0+(m 1 : ℤ)*1) = _
    simp [exponent]
  simp [variableSeries, Fin.prod_univ_two, HahnSeries.single_pow,
    HahnSeries.single_mul_single, HahnSeries.algebraMap_apply, HahnSeries.C_apply, he]

lemma embed_coeff (p : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
    (embed p).coeff (exponent m) = p.coeff m := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, HahnSeries.coeff_sum]
  simp_rw [embed_monomial, HahnSeries.coeff_single]
  simp only [exponent_injective.eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (not_not.mp (mt mem_support_iff.mpr h)).symm

lemma embed_injective : Function.Injective (embed (K := K)) := by
  intro p q hpq
  ext m
  have h := congrArg (fun x : HahnSeries Exponents K => x.coeff (exponent m)) hpq
  simpa only [embed_coeff] using h

end
end RationalHitting.PolynomialHahn


namespace RationalHitting.BlockDivision
open Module Matrix
open scoped BigOperators
noncomputable section
variable {D E : Type*} [DivisionRing D] [Field E]
variable {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]

def blockEmbedding (φ : D →+* Matrix (κ) (κ) E) :
    Matrix (m) (m) D →+* Matrix (m × κ) (m × κ) E where
  toFun A i j := φ (A i.1 j.1) i.2 j.2
  map_zero' := by ext i j; simp
  map_one' := by
    ext ⟨i,α⟩ ⟨j,β⟩
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hab : α = β <;> simp [hij, hab]
  map_add' A B := by
    ext i j
    change φ (A i.1 j.1 + B i.1 j.1) i.2 j.2 = _ + _
    simp
  map_mul' A B := by
    ext ⟨i,α⟩ ⟨j,β⟩
    change φ (∑ k, A i k * B k j) α β =
      ∑ k : m × κ, φ (A i k.1) α k.2 * φ (B k.1 j) k.2 β
    simp only [map_sum, map_mul, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]

lemma unit_of_vecMul_injective (A : Matrix (m) (m) D)
    (hA : Function.Injective A.vecMulLinear) : IsUnit A := by
  let e := LinearEquiv.ofBijective A.vecMulLinear
    ⟨hA, (LinearMap.injective_iff_surjective).mp hA⟩
  let B := e.symm.toLinearMap.toMatrixRight'
  have hAB : A * B = 1 := by
    apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one]
    change (LinearMap.toMatrixRight'.symm (LinearMap.toMatrixRight' e.symm.toLinearMap)).comp
      e.toLinearMap = LinearMap.id
    rw [LinearEquiv.symm_apply_apply]
    exact e.symm_comp
  have hBA : B * A = 1 := by
    apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one]
    change e.toLinearMap.comp
      (LinearMap.toMatrixRight'.symm (LinearMap.toMatrixRight' e.symm.toLinearMap)) = LinearMap.id
    rw [LinearEquiv.symm_apply_apply]
    exact e.comp_symm

  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- A nonzero row of a division-ring kernel expands into d independent ordinary
kernel rows after a faithful d-dimensional representation. -/
def kernelRows (φ : D →+* Matrix (κ) (κ) E) (v : m → D) :
    (κ → E) →ₗ[E] (m × κ → E) where
  toFun x j := (x ᵥ* φ (v j.1)) j.2
  map_add' x y := by ext j; simp [Matrix.add_vecMul]
  map_smul' c x := by ext j; simp [Matrix.smul_vecMul]

lemma kernelRows_injective.{v_1, v_2, v_3, v_4}
    {D : Type v_1} {E : Type v_2} [DivisionRing D] [Field E]
    {m : Type v_3} {κ : Type v_4} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] (φ : D →+* Matrix (κ) (κ) E)
    (v : m → D) (hv : v ≠ 0) : Function.Injective (kernelRows φ v) := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hh
    exact hv (funext hh)
  have hunit : IsUnit (φ (v j)) := (isUnit_iff_ne_zero.mpr hj).map φ
  intro x y h
  apply Matrix.vecMul_injective_of_isUnit hunit
  funext α
  exact congrFun h (j,α)

lemma kernelRows_mem (φ : D →+* Matrix (κ) (κ) E)
    (A : Matrix (m) (m) D) (v : m → D)
    (hv : v ᵥ* A = 0) (x : κ → E) :
    kernelRows φ v x ∈ (blockEmbedding φ A).vecMulLinear.ker := by
  change (kernelRows φ v x) ᵥ* (blockEmbedding φ A) = 0
  funext ⟨j,β⟩
  have hh := congrArg (fun z : D => (x ᵥ* φ z) β) (congrFun hv j)
  change (∑ i : m × κ,
    (∑ γ, x γ * φ (v i.1) γ i.2) * φ (A i.1 j) i.2 β) = 0
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, mul_assoc]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have heq : (∑ γ, ∑ i, ∑ α, x γ * (φ (v i) γ α * φ (A i j) α β)) =
      (x ᵥ* φ ((v ᵥ* A) j)) β := by
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.sum_apply,
      Matrix.mul_apply, Finset.mul_sum]
  rw [heq, hv]
  simp


/-- The rank gap obtained by block elimination over a division ring. -/

theorem rank_gap (φ : D →+* Matrix (κ) (κ) E)
    (A : Matrix (m) (m) D) :
    IsUnit (blockEmbedding φ A) ∨ (blockEmbedding φ A).rank + Fintype.card κ ≤ Fintype.card m * Fintype.card κ := by
  classical
  by_cases hu : IsUnit (blockEmbedding φ A)
  · exact Or.inl hu
  right
  have hn : ¬ Function.Injective A.vecMulLinear := by
    intro h
    exact hu ((unit_of_vecMul_injective A h).map (blockEmbedding φ))
  have hk : A.vecMulLinear.ker ≠ ⊥ := by
    intro h
    exact hn (LinearMap.ker_eq_bot.mp h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let g : (κ → E) →ₗ[E] (blockEmbedding φ A).vecMulLinear.ker :=
    (kernelRows φ v).codRestrict _ (kernelRows_mem φ A v hv)
  have hg : Function.Injective g := by
    intro x y h
    exact kernelRows_injective φ v hv0 (congrArg Subtype.val h)
  have hdim := LinearMap.finrank_le_finrank_of_injective hg
  have hrank := (blockEmbedding φ A).vecMulLinear.finrank_range_add_finrank_ker
  have heq : finrank E (blockEmbedding φ A).vecMulLinear.range =
      (blockEmbedding φ A).rank := by
    rw [← Matrix.mulVecLin_transpose, ← Matrix.rank, Matrix.rank_transpose]
  rw [heq] at hrank
  simp only [Module.finrank_pi, Fintype.card_prod] at hdim hrank
  omega

theorem isUnit_of_rank_gt (φ : D →+* Matrix (κ) (κ) E)
    (A : Matrix (m) (m) D) (hq : 1 ≤ Fintype.card m)
    (h : (Fintype.card m-1)*Fintype.card κ < (blockEmbedding φ A).rank) : IsUnit (blockEmbedding φ A) := by
  rcases rank_gap φ A with hunit | hgap
  · exact hunit
  have heq : (Fintype.card m-1)*Fintype.card κ+Fintype.card κ = Fintype.card m * Fintype.card κ := by
    calc
      _ = (Fintype.card m-1+1)*Fintype.card κ := by ring
      _ = Fintype.card m * Fintype.card κ := by rw [Nat.sub_add_cancel hq]
  omega

end
end RationalHitting.BlockDivision


namespace RationalHitting.RankSpecialization
open Matrix
noncomputable section
variable {K P E ι : Type*} [Field K] [CommRing P] [Field E]
  [Algebra K P] [Fintype ι] [DecidableEq ι]

/-- Specialization cannot raise the generic rank. This version requires no
unstated minor criterion: a rank normal form supplies a nonzero minor after
constant row and column changes. -/
theorem rank_le (ev : P →ₐ[K] K) (inclusion : P →+* E)
    (hinj : Function.Injective inclusion) (A : Matrix ι ι P) :
    (ev.toRingHom.mapMatrix A).rank ≤ (inclusion.mapMatrix A).rank := by
  classical
  let S := ev.toRingHom.mapMatrix A
  obtain ⟨V,U,e,hV,hU,hform⟩ := Matrix.exists_rank_normal_form S
  let c := algebraMap K P
  let T := c.mapMatrix V * A * c.mapMatrix U
  let j : Fin S.rank → ι := fun i => e.symm (Sum.inl i)
  have hT : ev.toRingHom.mapMatrix T = V*S*U := by
    dsimp [T]
    rw [map_mul, map_mul]
    congr 2
    · ext i j; exact ev.commutes (V i j)
    · ext i j; exact ev.commutes (U i j)
  have hminor : ev.toRingHom.mapMatrix (T.submatrix j j) = 1 := by
    change (ev.toRingHom.mapMatrix T).submatrix j j = 1
    rw [hT, hform]
    ext i k
    simp [j, Matrix.submatrix, Matrix.one_apply]
  have hdet : (T.submatrix j j).det ≠ 0 := by
    intro hz
    have h := ev.toRingHom.map_det (T.submatrix j j)
    rw [hz, map_zero, hminor, det_one] at h
    exact zero_ne_one h
  have hdetE : (inclusion.mapMatrix (T.submatrix j j)).det ≠ 0 := by
    rw [← inclusion.map_det]
    exact fun h => hdet (hinj (h.trans (map_zero inclusion).symm))
  have hrk := Matrix.rank_of_det_ne_zero hdetE
  have hsub : (inclusion.mapMatrix (T.submatrix j j)).rank ≤
      (inclusion.mapMatrix T).rank :=
    Matrix.rank_submatrix_le (inclusion.mapMatrix T) j j
  have hmul : (inclusion.mapMatrix T).rank ≤ (inclusion.mapMatrix A).rank := by
    dsimp [T]
    rw [map_mul, map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  simp only [Fintype.card_fin] at hrk
  exact hrk ▸ hsub.trans hmul

end
end RationalHitting.RankSpecialization

end OAI

end
