import CDComplexity.Cube.Shift

/-!
# Descent with an arbitrary shared multiplication algorithm

Coefficient extraction needs a common multiplier for all copies.
We separate this requirement from the length of the coefficient shift.
This permits a second, much smaller, application of the matrix identity
to perform the multiplications in the truncated ring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker

variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
  {I X Y W B K : Type} [DecidableEq I] [Fintype K] [Fintype B] {a d : ℕ}

/-- A coordinate identity for the map that multiplies each of a list of
elements of E by the same element. No linearity hypotheses are needed,
as the identity will only be used on a fixed family of coefficients. -/
def BatchProduct (R E : Type*) [CommRing R] [CommRing E] [Algebra R E]
    (I K : Type) [DecidableEq I] [Fintype K] : Prop :=
  ∃ (p : E → K → R) (q : I → K → E) (r : E → I → K → R),
    ∀ x y i j, (if i=j then x*y else 0) = ∑ l, (p x l * r y j l) • q i l

theorem BatchProduct.clifford (b : Module.Basis (Fin d) R E) :
    BatchProduct R E (Index d) (Fin (4*d*2^d)) := by
  obtain ⟨p,r,q,h⟩ := Clifford.shared_multiplier b
  refine ⟨fun x l => p l x,fun i l => q l i,fun y j l => r l (Pi.single j y),?_⟩
  intro x y i j
  have he := congrFun (h x (Pi.single j y)) i
  simpa [Finset.sum_apply,Pi.single_apply,mul_ite] using he

def timesMatrix (b : Module.Basis (Fin d) R E) (i : Fin d) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun j k => b.repr (b i * b k) j

theorem BatchProduct.of_factored (b : Module.Basis (Fin d) R E)
    (h : Factored (fun i => timesMatrix b i ⊗ₖ (1 : Matrix I I R)) 1 K) :
    BatchProduct R E I K := by
  obtain ⟨p,q,r,h⟩ := h
  simp only [one_mul] at h
  let out (i : I) (l : K) := ∑ j, q (j,i) l • b j
  have hs (u v : Fin d) (i j : I) :
      (1 : Matrix I I R) i j • (b u * b v) =
        ∑ l, (p u l * r (v,j) l) • out i l := by
    apply b.ext_elem
    intro w
    have hh := h u (w,i) (v,j)
    simp only [kronecker_apply,timesMatrix,Matrix.of_apply] at hh
    rw [map_smul,map_sum,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,mul_comm,hh]
    apply Finset.sum_congr rfl
    intro l _
    have ho : b.repr (out i l) w = q (w,i) l := by
      simp [out,map_sum,Finset.sum_apply',Finsupp.single_apply]
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,ho,mul_right_comm]
  refine ⟨fun x l => ∑ u, b.repr x u * p u l,out,
    fun y j l => ∑ v, b.repr y v * r (v,j) l,?_⟩
  intro x y i j
  calc
    _ = (1 : Matrix I I R) i j • (x*y) := by
      by_cases he : i=j <;> simp [he,Matrix.one_apply]
    _ = ∑ u, ∑ v, (b.repr x u * b.repr y v) •
        ((1 : Matrix I I R) i j • (b u * b v)) := by
      conv_lhs =>
        arg 2
        rw [←b.sum_repr x,←b.sum_repr y]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_smul,smul_comm ((1 : Matrix I I R) i j),smul_comm ((1 : Matrix I I R) i j),smul_comm]
    _ = _ := by
      simp only [Finset.sum_mul]
      simp only [hs,Finset.smul_sum,Finset.mul_sum,Finset.sum_smul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul]
      congr 1
      ring

section
variable [Nontrivial R]

theorem shifted_entry (c : R) (i j : Fin (a+1)) :
    (powers R a).coord (Fin.natAdd a i)
      (parameter R a ^ a * algebraMap R (Truncated R a) c * parameter R a ^ j.val) =
      if i=j then c else 0 := by
  rw [mul_comm _ (algebraMap _ _ c),mul_assoc,←Algebra.smul_def,map_smul,shifted]
  split <;> simp

theorem Factored.descend {M : W → Matrix X Y R}
    (h : Factored (fun w => (M w).map (algebraMap R (Truncated R a))) (parameter R a ^ a) B)
    (hm : BatchProduct R (Truncated R a) I K) :
    Factored (fun w => M w ⊗ₖ (1 : Matrix (I × Fin (a+1)) (I × Fin (a+1)) R)) 1 (B × K) := by
  obtain ⟨p,q,r,h⟩ := h
  obtain ⟨P,Q,T,he⟩ := hm
  let t := parameter R a
  refine ⟨fun w z => P (p w z.1) z.2,
    fun y z => (powers R a).coord (Fin.natAdd a y.2.2) (q y.1 z.1 * Q y.2.1 z.2),
    fun x z => T (r x.1 z.1 * t^x.2.2.val) x.2.1 z.2,?_⟩
  rintro w ⟨y,i,k⟩ ⟨x,j,l⟩
  simp only [one_mul,kronecker_apply,Fintype.sum_prod_type]
  have hs : M w y x * (1 : Matrix (I × Fin (a+1)) (I × Fin (a+1)) R) (i,k) (j,l) =
      (powers R a).coord (Fin.natAdd a k)
        (if i=j then t ^ a * (M w).map (algebraMap R (Truncated R a)) y x * t^l.val else 0) := by
    by_cases hi : i=j
    · subst i
      simp only [Matrix.map_apply,t,ite_true,shifted_entry]
      by_cases hk : k=l <;> simp [Matrix.one_apply,hk]
    · simp [hi]
  rw [hs,h,Finset.sum_mul,Finset.ite_sum_zero,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (if i=j then p w b*q y b*r x b*t^l.val else 0) =
      q y b * (if i=j then p w b * (r x b * t^l.val) else 0) by split <;> ring,
    he,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_smul_comm,map_smul,smul_eq_mul]
  exact mul_right_comm _ _ _

end
end CDComplexity.Cube
