import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Orthogonal rational functions over a ring

Section 8 uses functions αᵢ/(v-aᵢ). All differences needed as
denominators will be units in the Laurent ring. We prove interpolation
directly under this condition. This avoids passing through a field and
then checking denominators to return to an arbitrary base ring.
-/

set_option autoImplicit false
noncomputable section
open scoped Ring
namespace CDComplexity.Border

variable {A B I : Type*} [CommRing A] [CommRing B]

theorem map_inv_unit (φ : A →+* B) {x : A} (hx : IsUnit x) :
    φ x⁻¹ʳ = (φ x)⁻¹ʳ := by
  apply (hx.map φ).mul_left_cancel
  rw [← map_mul, Ring.mul_inverse_cancel _ hx, map_one, Ring.mul_inverse_cancel _ (hx.map φ)]

theorem inv_diff {x y : A} (hx : IsUnit x) (hy : IsUnit y) :
    x⁻¹ʳ - y⁻¹ʳ = (y-x) * x⁻¹ʳ * y⁻¹ʳ := by
  rw [sub_mul, Ring.mul_inverse_cancel _ hx, sub_mul, one_mul,
    mul_right_comm, Ring.mul_inverse_cancel _ hy, one_mul]

theorem inv_neg_unit {x : A} (hx : IsUnit x) : (-x)⁻¹ʳ = -x⁻¹ʳ := by
  apply hx.neg.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ hx.neg, neg_mul_neg, Ring.mul_inverse_cancel _ hx]

/-- The nodes are arbitrary, with one more node than pole. -/
structure Fractions (I A : Type*) [CommRing A] where
  a : I → A
  α : I → A
  v : Option I → A
  ha : ∀ i j, i ≠ j → IsUnit (a i - a j)
  hα : ∀ i, IsUnit (α i)
  hv : ∀ x y, x ≠ y → IsUnit (v x - v y)
  hva : ∀ x i, IsUnit (v x - a i)

namespace Fractions
variable (F : Fractions I A)

def φ (i : I) (x : Option I) : A := F.α i * (F.v x - F.a i)⁻¹ʳ

theorem φ_unit (i : I) (x : Option I) : IsUnit (F.φ i x) :=
  (F.hα i).mul (F.hva x i).ringInverse

theorem φ_diff (i : I) (x y : Option I) (h : x ≠ y) : IsUnit (F.φ i x - F.φ i y) := by
  rw [φ, φ, ← mul_sub, inv_diff (F.hva x i) (F.hva y i), sub_sub_sub_cancel_right]
  exact (F.hα i).mul (((F.hv y x (Ne.symm h)).mul (F.hva x i).ringInverse).mul
    (F.hva y i).ringInverse)

/-- Partial fractions at two distinct poles. -/
theorem φ_mul (i j : I) (h : i ≠ j) :
    F.φ i * F.φ j = (F.α j * (F.a i - F.a j)⁻¹ʳ) • F.φ i +
      (F.α i * (F.a j - F.a i)⁻¹ʳ) • F.φ j := by
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, φ]
  rw [← neg_sub (F.a i) (F.a j), inv_neg_unit (F.ha i j h)]
  have e := inv_diff (F.hva x i) (F.hva x j)
  rw [sub_sub_sub_cancel_left] at e
  calc
    _ = F.α i * F.α j * ((F.a i - F.a j)⁻¹ʳ * ((F.a i - F.a j) *
        (F.v x - F.a i)⁻¹ʳ * (F.v x - F.a j)⁻¹ʳ)) := by
      rw [← mul_assoc (F.a i - F.a j)⁻¹ʳ, ← mul_assoc (F.a i - F.a j)⁻¹ʳ,
        Ring.inverse_mul_cancel _ (F.ha i j h)]
      ring
    _ = _ := by rw [← e]; ring

variable [DecidableEq I]

/-- Products containing each pole at most once have a partial fraction
expansion, and their constant part is the product of the constant parts. -/
theorem expand_prod (c : I → A) (s : Finset I) :
    ∃ b : I → A, (∏ i ∈ s, (F.φ i + c i • (1 : Option I → A))) =
      (∏ i ∈ s, c i) • (1 : Option I → A) + ∑ i ∈ s, b i • F.φ i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := ih
    let w j := b j * (F.α j * (F.a i - F.a j)⁻¹ʳ)
    let u j := b j * (F.α i * (F.a j - F.a i)⁻¹ʳ) + c i * b j
    refine ⟨Function.update u i ((∏ j ∈ s, c j) + ∑ j ∈ s, w j), ?_⟩
    rw [Finset.prod_insert hi, hb, Finset.prod_insert hi, Finset.sum_insert hi,
      Function.update_self]
    have hsum : (∑ j ∈ s, Function.update u i ((∏ j ∈ s, c j) + ∑ j ∈ s, w j) j • F.φ j) =
        ∑ j ∈ s, u j • F.φ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    rw [hsum, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
      smul_smul, Finset.mul_sum]
    have hform (j : I) (hj : j ∈ s) :
        (F.φ i + c i • (1 : Option I → A)) * (b j • F.φ j) =
          w j • F.φ i + u j • F.φ j := by
      have hij : i ≠ j := by rintro rfl; contradiction
      rw [add_mul, mul_smul_comm, F.φ_mul i j hij, smul_add, smul_smul, smul_smul,
        smul_mul_assoc, one_mul, smul_smul, add_assoc, ← add_smul]
    rw [Finset.sum_congr rfl hform, Finset.sum_add_distrib, add_smul, Finset.sum_smul]
    abel

variable [Fintype I]

def eval : Module.End A (Option I → A) where
  toFun b := b none • (1 : Option I → A) + ∑ i, b (some i) • F.φ i
  map_add' := by
    intros
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' := by intros; simp [smul_add, smul_smul, Finset.smul_sum]

omit [DecidableEq I] in
theorem eval_apply (b : Option I → A) :
    F.eval b = b none • (1 : Option I → A) + ∑ i, b (some i) • F.φ i := rfl

/-- Every coordinate indicator lies in the span. We assign the other
nodes bijectively to the poles and make one factor vanish at each one. -/
theorem isolate (x : Option I) :
    ∃ b : Option I → A, F.eval b = Pi.single x 1 ∧ IsUnit (b none) := by
  let e : Equiv.Perm (Option I) := Equiv.swap none x
  let y (i : I) := e (some i)
  have hxy (i : I) : x ≠ y i := by
    have h : e none = x := Equiv.swap_apply_left _ _
    exact h ▸ (show e none ≠ e (some i) from e.injective.ne (by simp))
  let c (i : I) := -F.φ i (y i)
  let d := ∏ i, (F.φ i x - F.φ i (y i))
  have hd : IsUnit d := IsUnit.prod_iff.mpr fun i _ => F.φ_diff i _ _ (hxy i)
  obtain ⟨b,hb⟩ := F.expand_prod c Finset.univ
  let b' : Option I → A := fun s => s.elim (∏ i, c i) b
  have he : F.eval b' = ∏ i, (F.φ i + c i • (1 : Option I → A)) := hb.symm
  refine ⟨d⁻¹ʳ • b', ?_, ?_⟩
  · rw [map_smul, he]
    funext z
    by_cases hz : z = x
    · subst z
      simp only [Pi.single_eq_same, Pi.smul_apply, Finset.prod_apply, Pi.add_apply,
        Pi.one_apply, smul_eq_mul, mul_one, c, ← sub_eq_add_neg]
      exact Ring.inverse_mul_cancel d hd
    · obtain ⟨_|i,hi⟩ := e.surjective z
      · exact (hz (hi.symm.trans (Equiv.swap_apply_left _ _))).elim
      rw [Pi.single_eq_of_ne hz, Pi.smul_apply, Finset.prod_apply]
      have h : (∏ j, (F.φ j + c j • (1 : Option I → A)) z) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        change F.φ i z + -F.φ i (e (some i)) * 1 = 0
        rw [hi, mul_one, add_neg_cancel]
      rw [h, smul_zero]
  · exact hd.ringInverse.mul (IsUnit.prod_iff.mpr fun i _ => (F.φ_unit i (y i)).neg)

theorem eval_surjective : Function.Surjective F.eval := by
  intro f
  choose b hb _ using F.isolate
  refine ⟨∑ x, f x • b x, ?_⟩
  rw [map_sum]
  funext x
  simp [Finset.sum_apply, hb, Pi.single_apply, mul_ite]

/-- The rational functions, together with the constant function, are a
basis. A surjective endomorphism of a finite free module is injective. -/
def basis : (Option I → A) ≃ₗ[A] (Option I → A) :=
  LinearEquiv.ofBijective F.eval
    ⟨Module.End.injective_of_surjective A (Option I → A) F.eval_surjective, F.eval_surjective⟩

def μ : (Option I → A) →ₗ[A] A :=
  (LinearMap.proj none).comp F.basis.symm.toLinearMap

@[simp] theorem μ_eval (b : Option I → A) : F.μ (F.eval b) = b none := by
  change F.basis.symm (F.basis b) none = _
  rw [LinearEquiv.symm_apply_apply]

@[simp] theorem μ_one : F.μ 1 = 1 := by
  have h : F.eval (Pi.single none 1) = 1 := by simp [eval_apply]
  rw [← h, μ_eval, Pi.single_eq_same]

@[simp] theorem μ_φ (i : I) : F.μ (F.φ i) = 0 := by
  have h : F.eval (Pi.single (some i) 1) = F.φ i := by
    simp [eval_apply, Pi.single_apply, ite_smul]
  rw [← h, μ_eval, Pi.single_eq_of_ne (by simp)]

theorem μ_single_unit (x : Option I) : IsUnit (F.μ (Pi.single x 1)) := by
  obtain ⟨b,hb,hu⟩ := F.isolate x
  rwa [← hb, μ_eval]

theorem μ_unique (l : (Option I → A) →ₗ[A] A) (h1 : l 1 = 1)
    (hφ : ∀ i, l (F.φ i) = 0) : l = F.μ := by
  apply LinearMap.ext
  intro f
  obtain ⟨b,rfl⟩ := F.eval_surjective f
  rw [μ_eval, eval_apply]
  simp [h1, hφ, map_sum]

end Fractions
end CDComplexity.Border
