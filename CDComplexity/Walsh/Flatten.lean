import CDComplexity.Walsh.Sharing

/-! # Return from pairs of binary axes to ordinary binary words -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras Matrix Finset
open scoped Kronecker

variable {R I V W X Y : Type} [CommRing R] [Fintype I] [DecidableEq I] [Fintype V]
  [DecidableEq V] [Fintype W] [DecidableEq W] {f n c : ℕ} {h : R}

def flattenIndex (I : Type) [Fintype I] (f : ℕ) :
    I × (Fin f ⊕ Fin f) ≃ Fin (2 * Fintype.card I * f) :=
  Fintype.equivOfCardEq (by simp;ring)

def flatten (I : Type) [Fintype I] (f : ℕ) : Space I f ≃ Index (2 * Fintype.card I * f) :=
  let p := ((encode f).prodCongr (encode f)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm
  ((Equiv.arrowCongr (Equiv.refl I) p).trans (Equiv.curry _ _ _).symm).trans
    (Equiv.arrowCongr (flattenIndex I f) (Equiv.refl _))

omit [DecidableEq I] in
theorem flatten_bit (x : Space I f) (i : I) (t : Fin f) :
    flatten I f x (flattenIndex I f (i,.inl t)) = encode f (x i).1 t ∧
    flatten I f x (flattenIndex I f (i,.inr t)) = encode f (x i).2 t := by
  simp [flatten]
  exact ⟨rfl,rfl⟩

def exchange (I : Type) (f : ℕ) : Equiv.Perm (Space I f) :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.prodComm _ _)

omit [DecidableEq I] in
theorem flatten_entry (hh : h*2=1) (x y : Space I f) :
    H R (2*Fintype.card I*f) (flatten I f x) (flatten I f y) =
      ((2:R)^f)^Fintype.card I * full h I f x (exchange I f y) := by
  rw [H,of_apply,hadamardEntry,←(flattenIndex I f).prod_comp,Fintype.prod_prod_type,
    full,grid_apply,show ((2:R)^f)^Fintype.card I = ∏ _ : I, (2:R)^f by simp,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum_type,cross_kron,←mul_assoc,←mul_pow,mul_comm (2:R),hh,one_pow,one_mul]
  simp only [(flatten_bit _ _ _).1,(flatten_bit _ _ _).2]
  rfl

omit [DecidableEq I] in
theorem space_card (I : Type) [Fintype I] [DecidableEq I] (f : ℕ) :
    Fintype.card (Space I f) = 2^(2*Fintype.card I*f) := by
  rw [Fintype.card_congr (flatten I f)]
  simp [Index]

theorem Run.trim [Fintype X] [DecidableEq X] [Fintype Y] {M : Matrix X X R}
    (h : Run M c) (e g : Y → X) (hg : Function.Injective g) :
    Run (M.submatrix e g) c := by
  have he : M.submatrix e g = Walsh.pull R e * M * (Walsh.pull R g)ᵀ := by
    ext i j;rw [mul_pull,pull_mul];rfl
  rw [he]
  simpa only [zero_add,add_zero] using ((Run.pull e).mul h).mul (Run.push g hg)

/-- A batch of w independent a·f-bit transforms. The cost is normalized
by the size of one transform, so the number of calls per row is c/w. -/
def Batch (R : Type) [CommRing R] (a w c : ℕ) : Prop :=
  Fast (fun f => 2^(a*f)) (fun f => (1 : Matrix (Fin w) (Fin w) R) ⊗ₖ H R (a*f)) c

theorem flatten_batch (hh : h*2=1)
    (hf : Fast (volume (Space I)) (fun f => (1 : Matrix V V R) ⊗ₖ
      ((1 : Matrix W W R) ⊗ₖ full h I f)) c) :
    Batch R (2*Fintype.card I) (Fintype.card V * Fintype.card W) c := by
  classical
  have hs := hf.scale (fun f => ((2:R)^f)^Fintype.card I) (((Sized.base _).prod W).prod V)
  obtain ⟨k,hk⟩ := hs
  refine ⟨k,fun f => ?_⟩
  let e : Fin (Fintype.card V * Fintype.card W) ≃ V × W :=
    Fintype.equivOfCardEq (by simp)
  let α := (e.prodCongr (flatten I f).symm).trans (Equiv.prodAssoc _ _ _)
  let β := (e.prodCongr ((flatten I f).symm.trans (exchange I f))).trans (Equiv.prodAssoc _ _ _)
  have ht := (hk f).trim α β β.injective
  rw [volume,space_card] at ht
  convert ht using 1
  ext ⟨v,x⟩ ⟨w,y⟩
  have he (a b : Fin (Fintype.card V * Fintype.card W)) :
      a=b ↔ (e a).1=(e b).1 ∧ (e a).2=(e b).2 := by rw [←Prod.ext_iff,e.injective.eq_iff]
  have hx := flatten_entry hh ((flatten I f).symm x) ((flatten I f).symm y)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hx
  simp only [hx,submatrix_apply,α,β,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,Matrix.one_apply,he v w]
  by_cases hv : (e v).1=(e w).1 <;> simp [hv,ite_mul,mul_ite]

end CDComplexity.Walsh
