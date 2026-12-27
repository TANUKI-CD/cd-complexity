import CDComplexity.Cube.Selection

/-!
# Interpolation without a field-size condition

For each point y of the enlarged set, evaluate a monomial at the
integer powers prescribed by y. After clearing negative exponents, the
evaluation of a shifted monomial factors into two scalars. A second
diagonal scaling turns the evaluation matrix into the distance kernel.
Only one product per point of the enlarged set is needed.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix
open scoped Matrix
variable {R : Type*} [CommRing R]
  {I J K L B : Type} [Fintype B] {u : ℕ} {a t : R}

/-- A simultaneous decomposition of the matrices, after scaling by a. -/
def Factored (M : I → Matrix J K R) (a : R) (B : Type) [Fintype B] : Prop :=
  ∃ (p : I → B → R) (q : J → B → R) (r : K → B → R),
    ∀ i j k, a * M i j k = ∑ b, p i b * q j b * r k b

namespace Factored
variable {M : I → Matrix J K R}

theorem transpose (h : Factored M a B) : Factored (fun i => (M i)ᵀ) a B := by
  obtain ⟨p,q,r,h⟩ := h
  refine ⟨p,r,q,fun i k j => ?_⟩
  change a * M i j k = _
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem left [Fintype J] (h : Factored M a B) (D : Matrix L J R) :
    Factored (fun i => D * M i) a B := by
  obtain ⟨p,q,r,h⟩ := h
  refine ⟨p,fun l b => ∑ j, D l j * q j b,r,fun i l k => ?_⟩
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm a, h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem right [Fintype K] (h : Factored M a B) (D : Matrix K L R) :
    Factored (fun i => M i * D) a B := by
  simpa using (h.transpose.left Dᵀ).transpose

end Factored

namespace Cloud
variable [Fintype I] (G : Cloud I u)

def direction (t : R) (i : I) (b : G.B) :=
  t^(2*(u:ℤ) - 2*inner b.val (G.v i)).toNat

def position (t : R) (x : G.A) (b : G.B) :=
  t^(2*(u:ℤ) + energy b.val - 2*inner b.val x.val).toNat

theorem evaluate (t : R) (i : I) (x : G.A) (b : G.B) :
    G.direction t i b * G.position t x b =
      t^(4*(u:ℤ)-energy (G.shift i x).val).toNat * distanceKernel G.B t b (G.shift i x) := by
  rw [direction,position,distanceKernel,Matrix.of_apply,← pow_add,← pow_add]
  congr 1
  have hb := G.boundB _ b.property
  have hx := G.boundA _ x.property
  have hv := G.boundV i
  have hs := G.boundB _ (G.shift i x).property
  have h₁ := energy_nonneg (b.val-G.v i)
  have h₂ := energy_nonneg (b.val-x.val)
  have h₃ := energy_nonneg (b.val-(G.shift i x).val)
  rw [energy_sub] at h₁ h₂ h₃ ⊢
  rw [G.shift_val,inner_add] at h₃ ⊢
  rw [G.shift_val] at hs
  omega

theorem factored_M (ht : IsNilpotent t) : Factored (G.M R) (t^(4*u)) G.B := by
  let H := distanceKernel G.B t
  refine ⟨G.direction t,G.position t,fun s b => H⁻¹ s b * t^(energy s.val).toNat, ?_⟩
  intro i x s
  have he : (∑ b, H⁻¹ s b * H b (G.shift i x)) =
      if s = G.shift i x then 1 else 0 := by
    rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ (distance_unit _ ht), Matrix.one_apply]
  calc
    _ = (if s = G.shift i x then 1 else 0) *
        (t^(4*(u:ℤ)-energy (G.shift i x).val).toNat * t^(energy s.val).toNat) := by
      simp only [M,Matrix.of_apply]
      split
      · next h =>
        subst s
        rw [one_mul,mul_one,← pow_add]
        congr 1
        have := energy_nonneg (G.shift i x).val
        have := G.boundB _ (G.shift i x).property
        omega
      · simp
    _ = _ := by
      rw [← he, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [G.evaluate]
      dsimp [H]
      ring

theorem factored_P [DecidableEq I] (ht : IsNilpotent t) :
    Factored (G.selection ht).P (t^(4*u)) G.B := (G.factored_M ht).left _

theorem factored_T [DecidableEq I] (ht : IsNilpotent t) :
    Factored (G.selection ht).T (t^(4*u)) G.B := (G.factored_M ht).transpose.right _

end Cloud
end CDComplexity.Cube
