import CDComplexity.Walsh.Binary

/-!
# A normalized Fourier transform on pairs

The dot product pairs the two opposite coordinates. With this
choice, the transform is conjugate to the swap of the coordinates
by a Walsh transform on the first coordinate alone.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

abbrev Pair (f : ℕ) := G f × G f

variable {R : Type} [CommRing R] {f : ℕ} {h : R}

def form (x y : Pair f) := ∑ i, (x.1 i * y.2 i + x.2 i * y.1 i)

theorem form_comm (x y : Pair f) : form x y = form y x := by
  apply sum_congr rfl;intro i _;ring

theorem form_add (x y z : Pair f) : form x (y+z) = form x y + form x z := by
  unfold form
  rw [←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
  ring

def first (R : Type) [CommRing R] (f : ℕ) :=
  binary R f ⊗ₖ (1 : Matrix (G f) (G f) R)

def cross (h : R) (f : ℕ) : Matrix (Pair f) (Pair f) R :=
  of fun x y => h^f * χ R (form x y)

theorem cross_entry (x y : Pair f) : cross h f x y = h^f * χ R (form x y) := rfl

@[simp] theorem cross_symm (h : R) (f : ℕ) : (cross h f)ᵀ = cross h f := by
  ext x y;rw [transpose_apply,cross_entry,cross_entry,form_comm]

theorem cross_kron (x y : Pair f) :
    cross h f x y = h^f * (binary R f x.1 y.2 * binary R f x.2 y.1) := by
  rw [binary_entry,binary_entry,cross_entry,form,sum_add_distrib,χ_add]

theorem first_square (R : Type) [CommRing R] (f : ℕ) :
    first R f * first R f = ((2:R)^f) • (1 : Matrix (Pair f) (Pair f) R) := by
  rw [first,←mul_kronecker_mul,binary_square,Matrix.one_mul,smul_kronecker,one_kronecker_one]

theorem first_inv (hh : h*2=1) (f : ℕ) :
    (h^f • first R f) * first R f = 1 := by
  rw [Matrix.smul_mul,first_square,smul_smul,←mul_pow,hh,one_pow,one_smul]

theorem first_cross (h : R) (f : ℕ) :
    (h^f • first R f) * pull R Prod.swap * first R f = cross h f := by
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc]
  ext ⟨x,y⟩ ⟨u,v⟩
  rw [cross_kron,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [first,pull_mul,Matrix.one_apply,mul_ite,ite_mul]

theorem fast_first (h2 : IsUnit (2:R)) : Fast (volume Pair) (first R) 1 :=
  (fast_binary h2).rightVol G

theorem fast_cross (h2 : IsUnit (2:R)) (h : R) :
    Fast (volume Pair) (cross h) 2 := by
  have h₁ := fast_first h2
  have h₂ : Fast (volume Pair) (fun f => pull R (Prod.swap : Pair f → Pair f)) 0 :=
    .of_free fun _ => Run.pull _
  exact ((((h₁.scale (fun f => h^f) (.base _)).mul h₂).mul h₁)).congr fun f => first_cross h f

end CDComplexity.Walsh
