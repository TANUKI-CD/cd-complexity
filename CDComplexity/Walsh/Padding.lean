import CDComplexity.Walsh.Template

/-! # Padding to the width of the fixed Walsh circuit -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix MachineProofs.LoopAlgebras
open scoped Kronecker

variable {R X Y : Type} [CommRing R] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {p r n f s c k t : ℕ}

theorem Run.pad {M : Matrix X X R}
    (h : Run ((1 : Matrix (Fin p) (Fin p) R) ⊗ₖ M) c)
    (hy : Fintype.card Y ≤ t*p) :
    Run ((1 : Matrix Y Y R) ⊗ₖ M) (t*c) := by
  classical
  obtain ⟨e⟩ : Nonempty (Y ↪ Fin t × Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hy)
  let g (x : Y × X) := ((e x.1).1,(e x.1).2,x.2)
  have hg : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    simp only [g,Prod.mk.injEq] at he
    exact Prod.ext (e.injective (Prod.ext he.1 he.2.1)) he.2.2
  have ha := (h.left (Fin t)).trim g g hg
  rw [Fintype.card_fin] at ha
  convert ha using 1
  ext ⟨i,x⟩ ⟨j,y⟩
  have hi : i=j ↔ (e i).1=(e j).1 ∧ (e i).2=(e j).2 := by rw [←Prod.ext_iff,e.injective.eq_iff]
  simp only [submatrix_apply,g,kronecker_apply,Matrix.one_apply,hi]
  by_cases hv : (e i).1=(e j).1 <;> simp [hv,ite_mul,mul_ite]

def divide (r n : ℕ) : Index (r+n) ≃ Index r × Index n :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem H_split (R : Type) [CommRing R] (r n : ℕ) :
    H R (r+n) = (H R r ⊗ₖ H R n).submatrix (divide r n) (divide r n) := by
  ext x y
  rw [H,of_apply,hadamardEntry,Fin.prod_univ_add]
  rfl

theorem fill (hp : 0 < p) (hr : p ≤ 2^r) :
    ∃ t, 2^r ≤ t*p ∧ t*p ≤ 2*2^r := by
  refine ⟨2^r/p+1,?_,?_⟩
  · rw [add_mul,one_mul];exact (Nat.lt_div_mul_add hp).le
  · rw [add_mul,one_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hr

theorem pad_step (h : Run ((1 : Matrix (Fin p) (Fin p) Halves) ⊗ₖ H Halves n) c)
    (ht : 2^r ≤ t*p) : walshCost (r+n) ≤ 2^n*(r*2^r)+t*c := by
  apply walshCost_of_run
  rw [H_split]
  apply Run.reindex
  have hl := ((H_run unit_halves r).mono (walshCost_le r)).right (Index n)
  have hr := h.pad (Y := Index r) (t := t) (by simpa [Index] using ht)
  simpa only [←mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    show Fintype.card (Index n) = 2^n by simp [Index]] using hl.mul hr

theorem pad_inputs (hs : 2 ≤ s) (hn : s+p ≤ n) :
    ∃ r f : ℕ, n = r+s*f ∧ f < n ∧ s ≤ r ∧ p ≤ 2^r ∧ r ≤ 2*s+p := by
  let r := s+p+(n-(s+p))%s
  let f := (n-(s+p))/s
  have he : n = r+s*f := by
    unfold r f
    rw [add_assoc,Nat.mod_add_div];omega
  have hr : r ≤ 2*s+p := by
    have hm := Nat.mod_lt (n-(s+p)) (by omega : 0 < s)
    unfold r;omega
  have hf : f ≤ s*f := Nat.le_mul_of_pos_left _ (by omega)
  have h₁ : s+p ≤ r := Nat.le_add_right _ _
  refine ⟨r,f,he,by omega,by omega,?_,hr⟩
  exact le_trans (by omega : p ≤ r) (Nat.lt_two_pow_self.le)

end CDComplexity.Walsh
