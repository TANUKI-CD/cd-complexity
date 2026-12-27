import CDComplexity.Walsh.Mix

/-!
# Partial Fourier transforms

For a cut S of the active axes, a row has support on one coset
of the S-coordinate subspace. The two complementary partial
transforms compose to the full transform.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset Classical
open scoped Kronecker

abbrev Plane (D Z : Type) (f : ℕ) := Space D f × Z

variable {R D Z : Type} [CommRing R] [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
  {f : ℕ} {h : R} {S : Finset D}

def slice (h : R) (S : Finset D) (Z : Type) [DecidableEq Z] (f : ℕ) :=
  part S (fun _ : D => cross h f) ⊗ₖ (1 : Matrix Z Z R)

def whole (h : R) (D Z : Type) [Fintype D] [DecidableEq Z] (f : ℕ) :=
  full h D f ⊗ₖ (1 : Matrix Z Z R)

omit [Fintype Z] in
theorem slice_symm (h : R) (S : Finset D) :
    (slice h S Z f)ᵀ = slice h S Z f := by
  ext ⟨x,u⟩ ⟨y,v⟩
  have hx (i : D) :
      (if i ∈ S then cross h f else 1) (y i) (x i) =
        (if i ∈ S then cross h f else 1) (x i) (y i) := by
    split <;> simp [cross_entry,form_comm,Matrix.one_apply,eq_comm]
  simp only [transpose_apply,slice,kronecker_apply,part,grid_apply,hx]
  simp [Matrix.one_apply,eq_comm]

theorem slice_mul (h : R) (S : Finset D) :
    slice h (Sᶜ) Z f * slice h S Z f = whole h D Z f := by
  rw [slice,slice,←mul_kronecker_mul,Matrix.one_mul,part,part,grid_mul,whole,full]
  congr 2
  funext i;by_cases hi : i ∈ S <;> simp [hi]

def Supported [AddCommGroup Z] (S : Finset D) (x : Plane D Z f) :=
  x.2 = 0 ∧ ∀ i ∉ S, x.1 i = 0

def value (S : Finset D) (x y : Plane D Z f) := ∑ i ∈ S, form (x.1 i) (y.1 i)

omit [Fintype Z] in
theorem slice_entry [AddCommGroup Z] (x y : Plane D Z f) :
    slice h S Z f x y = if Supported S (x-y) then (h^f)^S.card * χ R (value S x y) else 0 := by
  obtain ⟨x,u⟩ := x
  obtain ⟨y,v⟩ := y
  rw [slice,kronecker_apply,part_entry,Matrix.one_apply]
  by_cases he : u=v <;>
    simp [Supported,sub_eq_zero,he,value,cross_entry,prod_mul_distrib,χ_sum]

theorem fast_slice (h2 : IsUnit (2:R)) (h : R) (S : Finset D) (Z : ℕ → Type)
    [∀ f, Fintype (Z f)] [∀ f, DecidableEq (Z f)] :
    Fast (volume (fun f => Plane D (Z f) f)) (fun f => slice h S (Z f) f) (Fintype.card D*2) :=
  ((Fast.part S (fun f _ => cross h f) (fun _ => fast_cross h2 h)).rightVol Z).mono
    (Nat.mul_le_mul_right _ (card_le_univ _))

theorem fast_whole (h2 : IsUnit (2:R)) (h : R) (D : Type) [Fintype D] [DecidableEq D]
    (Z : ℕ → Type) [∀ f, Fintype (Z f)] [∀ f, DecidableEq (Z f)] :
    Fast (volume (fun f => Plane D (Z f) f)) (fun f => whole h D (Z f) f) (Fintype.card D*2) :=
  (Fast.grid (I := D) (fun f _ => cross h f) (fun _ => fast_cross h2 h)).rightVol Z

end CDComplexity.Walsh
