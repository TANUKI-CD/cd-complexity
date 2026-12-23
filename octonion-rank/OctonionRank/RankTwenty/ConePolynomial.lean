module

public import OctonionRank.RankTwenty.ConeForms

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace Cone
open MvPolynomial
open AddMonoidAlgebra (single)
variable (B : Cone F Γ X σ)

def evalGraded : MvPolynomial σ F →ₐ[F] AddMonoidAlgebra (X → F) Γ :=
  aeval (fun i => single (B.deg i) (B.coord i))

@[simp] theorem eval_var (i : σ) :
    B.evalGraded (MvPolynomial.X i) = single (B.deg i) (B.coord i) := aeval_X _ _

def point (x : X) (i : σ) : F := B.coord i x

def Presents (g : Γ) (f : X → F) (p : MvPolynomial σ F) : Prop :=
  B.evalGraded p = single g f ∧ ∀ x, aeval (B.point x) p = f x

variable {B} {p q : MvPolynomial σ F}

theorem Presents.prod (hp : B.Presents g f p) (hq : B.Presents h f' q) :
    B.Presents (g+h) (f*f') (p*q) := by
  constructor
  · rw [map_mul,hp.1,hq.1,AddMonoidAlgebra.single_mul_single]
  intro x
  rw [map_mul,hp.2,hq.2]
  rfl

theorem variable_presents (B : Cone F Γ X σ) (i : σ) :
    B.Presents (B.deg i) (B.coord i) (MvPolynomial.X i) :=
  ⟨B.eval_var _,fun _ => aeval_X _ _⟩

theorem one_presents (B : Cone F Γ X σ) : B.Presents 0 1 1 :=
  ⟨map_one _,fun _ => map_one _⟩

theorem represents (hf : f ∈ B.forms g) : ∃ p, B.Presents g f p := by
  refine generated_induction (P := fun g f => ∃ p, B.Presents g f p) hf ?_ ?_ ?_ ?_ ?_
  · intro a f ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp ha)
    exact ⟨1,one_presents _⟩
  · intro a
    exact ⟨0,by rw [map_zero,AddMonoidAlgebra.single_zero],fun _ => map_zero _⟩
  · rintro a f f' ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q,?_,fun x => ?_⟩
    · rw [map_add,hp.1,hq.1,AddMonoidAlgebra.single_add]
    rw [map_add,hp.2,hq.2]
    rfl
  · rintro a r f ⟨p,hp⟩
    refine ⟨r • p,?_,fun x => ?_⟩
    · rw [map_smul,hp.1,AddMonoidAlgebra.smul_single]
    rw [map_smul,hp.2]
    rfl
  rintro i a f ⟨p,hp⟩
  rw [Cone.op,smul_eq_mul,mul_comm]
  exact ⟨_,hp.prod (B.variable_presents i)⟩

theorem local_ideal_aux (hm : Stable (B.action E) M) (g : Γ) (u : X → E)
    (p q : MvPolynomial σ F)
    (hp : ∀ h, (B.evalGraded p).coeff h • u ∈ M (g+h)) :
    ∀ h, (B.evalGraded (q*p)).coeff h • u ∈ M (g+h) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    intro h
    rw [MvPolynomial.C_mul',map_smul]
    change (r • (B.evalGraded p).coeff h) • u ∈ M _
    rw [smul_assoc]
    exact Submodule.smul_mem _ _ (hp h)
  | add a b ha hb =>
    intro h
    rw [add_mul,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,add_smul]
    exact Submodule.add_mem _ (ha _) (hb _)
  | mul_X a i ih =>
    intro h
    rw [mul_comm a,mul_assoc,map_mul,eval_var,AddMonoidAlgebra.coeff_single_mul_apply,mul_smul]
    have he := hm i _ _ (ih (-B.deg i+h))
    rw [show g + (-B.deg i+h)+ (B.action E).weight i = g+h by rw [B.weight]; abel] at he
    exact he

def localIdeal (hm : Stable (B.action E) M) (g : Γ) (u : X → E) :
    Ideal (MvPolynomial σ F) where
  carrier := {p | ∀ h, (B.evalGraded p).coeff h • u ∈ M (g+h)}
  zero_mem' := by intro h; simp
  add_mem' := by
    intro p q hp hq h
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,add_smul]
    exact Submodule.add_mem _ (hp _) (hq _)
  smul_mem' := fun q p hp => local_ideal_aux hm g u p q hp

end Cone

end
end OctonionRank.RankTwenty.Hilbert
