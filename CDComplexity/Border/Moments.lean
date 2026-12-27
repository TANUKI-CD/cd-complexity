import CDComplexity.Border.Fractions

/-!
# The first three moments and a skew motion of the rational functions

The quadratic term of the motion and the correction ψ are combined
into one row. The inner product of this row with each basis vector
specifies it uniquely. This gives the cancellations of Lemma 8.3 and
the pair term of Proposition 8.4 in one calculation.
-/

set_option autoImplicit false
noncomputable section
open scoped Ring
namespace CDComplexity.Border.Fractions
variable {I A : Type*} [CommRing A] [Fintype I] [DecidableEq I] (F : Fractions I A)

theorem μ_sum (f : Option I → A) :
    F.μ f = ∑ x, F.μ (Pi.single x 1) * f x := by
  have h : f = ∑ x, f x • Pi.single x (1 : A) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [h, map_sum]
  simp [mul_comm]

theorem orthogonal {i j : I} (h : i ≠ j) : F.μ (F.φ i * F.φ j) = 0 := by
  rw [F.φ_mul i j h]
  simp

theorem triple_zero {i j k : I} (h : i ≠ j) (h' : j ≠ k) (h'' : k ≠ i) :
    F.μ (F.φ i * F.φ j * F.φ k) = 0 := by
  rw [F.φ_mul i j h]
  simp [add_mul, F.orthogonal h', F.orthogonal (Ne.symm h'')]

def ν (i : I) : A := F.μ (F.φ i * F.φ i)

theorem pair_eval (i : I) (b : Option I → A) :
    F.μ (F.eval b * F.φ i) = b (some i) * F.ν i := by
  rw [eval_apply, add_mul, smul_mul_assoc, one_mul, Finset.sum_mul, map_add, map_smul, μ_φ,
    smul_zero, zero_add, map_sum, Fintype.sum_eq_single i]
  · rw [smul_mul_assoc, map_smul]; rfl
  · intro j hj
    rw [smul_mul_assoc, map_smul, F.orthogonal hj, smul_zero]

/-- A coordinate indicator paired with φᵢ has unit moment, and by
orthogonality this moment is a multiple of νᵢ. -/
theorem ν_unit (i : I) : IsUnit (F.ν i) := by
  obtain ⟨b,hb,_⟩ := F.isolate none
  have h := F.pair_eval i b
  have he : Pi.single none (1 : A) * F.φ i =
      F.φ i none • (Pi.single none 1 : Option I → A) := by
    funext x
    by_cases hx : x = none <;> simp [hx]
  rw [hb, he, map_smul, smul_eq_mul] at h
  exact isUnit_of_mul_isUnit_right (h ▸ (F.φ_unit i none).mul (F.μ_single_unit none) :
    IsUnit (b (some i) * F.ν i))

/-- Synthesize the unique zero-mean function with the prescribed inner products. -/
def dual (a : I → A) : Option I → A := ∑ i, (a i * (F.ν i)⁻¹ʳ) • F.φ i

@[simp] theorem μ_dual (a : I → A) : F.μ (F.dual a) = 0 := by simp [dual, map_sum]

theorem pair_dual (a : I → A) (i : I) : F.μ (F.dual a * F.φ i) = a i := by
  rw [dual, Finset.sum_mul, map_sum, Fintype.sum_eq_single i]
  · rw [smul_mul_assoc, map_smul, smul_eq_mul]
    exact Ring.inverse_mul_cancel_right _ _ (F.ν_unit i)
  · intro j hj
    rw [smul_mul_assoc, map_smul, F.orthogonal hj, smul_zero]

theorem pair_dual' (a : I → A) (i : I) : F.μ (F.φ i * F.dual a) = a i := by
  rw [mul_comm, pair_dual]

theorem triple_dual (a : I → A) {j k : I} (h : j ≠ k) :
    F.μ (F.dual a * F.φ j * F.φ k) =
      a j * F.α k * (F.a j - F.a k)⁻¹ʳ + a k * F.α j * (F.a k - F.a j)⁻¹ʳ := by
  rw [mul_assoc, F.φ_mul _ _ h, mul_add, mul_smul_comm, mul_smul_comm, map_add, map_smul,
    map_smul, pair_dual, pair_dual, smul_eq_mul, smul_eq_mul]
  ring

variable (W D : I → I → A) (half : A)

def correction (i : I) := F.dual (fun j => D i j - half * F.μ (F.dual (W i) * F.dual (W j)))

/-- The expression Uᵢ(δ) + δ²ψᵢ used inside Fₘ. -/
def motion (i : I) (δ : A) :=
  F.φ i + δ • F.dual (W i) + δ^2 • F.correction W D half i

@[simp] theorem μ_motion (i : I) (δ : A) : F.μ (F.motion W D half i δ) = 0 := by
  simp [motion, correction]

theorem linear_cancel (hw : ∀ i j, W i j = -W j i) (i j : I) :
    F.μ (F.dual (W i) * F.φ j) + F.μ (F.φ i * F.dual (W j)) = 0 := by
  rw [pair_dual, pair_dual', hw i j, neg_add_cancel]

theorem quadratic_cancel (hh : half*2 = 1) (i j : I) :
    F.μ (F.correction W D half i * F.φ j) + F.μ (F.φ i * F.correction W D half j) +
      F.μ (F.dual (W i) * F.dual (W j)) = D i j + D j i := by
  rw [correction, correction, pair_dual, pair_dual', mul_comm (F.dual (W j))]
  linear_combination -F.μ (F.dual (W i) * F.dual (W j)) * hh

def diff (i j k : I) : A :=
  W i j * F.α k * ((F.a j - F.a k)⁻¹ʳ - (F.a i - F.a k)⁻¹ʳ)

/-- The cyclic reciprocal-difference formula of Lemma 8.3. -/
theorem triple_linear (hw : ∀ i j, W i j = -W j i) {i j k : I}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    F.μ (F.dual (W i) * F.φ j * F.φ k) +
    F.μ (F.φ i * F.dual (W j) * F.φ k) +
    F.μ (F.φ i * F.φ j * F.dual (W k)) =
      F.diff W i j k + F.diff W j k i + F.diff W k i j := by
  rw [mul_comm (F.φ i) (F.dual (W j)), mul_comm _ (F.dual (W k)), ← mul_assoc,
    triple_dual _ _ hjk, triple_dual _ _ (Ne.symm hki), triple_dual _ _ hij]
  unfold diff
  rw [hw i k, hw k j, hw j i]
  ring

end CDComplexity.Border.Fractions
