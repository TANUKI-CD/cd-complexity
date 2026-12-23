module

public import OctonionRank.RankTwenty.OrbitCycle

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


variable {Y : Type*} {p : MvPolynomial σ F}
namespace Cone

def along (B : Cone F Γ X σ) (e : Y → X) : Cone F Γ Y σ := ⟨B.deg,fun j => B.coord j ∘ e⟩

omit [Field F] [AddCommGroup Γ] in
theorem along_point (B : Cone F Γ X σ) (e : Y → X) (y : Y) :
    (B.along e).point y = B.point (e y) := rfl

variable (e : Y → X)

theorem along_coeff (B : Cone F Γ X σ) (p : MvPolynomial σ F) (g : Γ) (y : Y) :
    ((B.along e).evalGraded p).coeff g y = (B.evalGraded p).coeff g (e y) := by
  classical
  induction p using MvPolynomial.induction_on generalizing g with
  | C r =>
    rw [← mul_one (MvPolynomial.C r),MvPolynomial.C_mul',map_smul,map_smul,map_one,map_one]
    change ((r • AddMonoidAlgebra.single (0:Γ) (1:Y → F)).coeff g y) =
      (r • AddMonoidAlgebra.single (0:Γ) (1:X → F)).coeff g (e y)
    simp only [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply,Pi.smul_apply]
    split <;> rfl
  | add a b ha hb =>
    simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Pi.add_apply,ha,hb]
  | mul_X a i ih =>
    rw [map_mul,map_mul,eval_var,eval_var,AddMonoidAlgebra.coeff_mul_single_apply,
      AddMonoidAlgebra.coeff_mul_single_apply,Pi.mul_apply,Pi.mul_apply,ih]
    rfl

theorem eval_zero_along (h : B.evalGraded p = 0) : (B.along e).evalGraded p = 0 := by
  ext g y
  rw [along_coeff,h]
  rfl

theorem Presents.along (h : B.Presents g f p) : (B.along e).Presents g (f ∘ e) p := by
  classical
  refine ⟨?_,fun y => h.2 (e y)⟩
  ext a y
  rw [along_coeff,h.1,AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply,Finsupp.single_apply]
  split <;> rfl

theorem form_along (hf : f ∈ B.forms g) : f ∘ e ∈ (B.along e).forms g := by
  refine generated_induction (P := fun g f => f ∘ e ∈ (B.along e).forms g) hf ?_
    (fun _ => Submodule.zero_mem _) (fun _ _ _ h k => Submodule.add_mem _ h k)
    (fun _ r _ h => Submodule.smul_mem _ r h) ?_
  · intro a u hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hu)
    exact (B.along e).one
  intro j a f h
  exact (B.along e).forms_fg.stable j _ _ h

theorem along_form {φ : Y → F} (hf : φ ∈ (B.along e).forms g) :
    ∃ f ∈ B.forms g, f ∘ e = φ := by
  refine generated_induction (P := fun g φ => ∃ f ∈ B.forms g, f ∘ e = φ) hf ?_
    (fun _ => ⟨0,Submodule.zero_mem _,rfl⟩) ?_ ?_ ?_
  · intro a u hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hu)
    exact ⟨_,B.one,rfl⟩
  · rintro a _ _ ⟨f,hf,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨_,Submodule.add_mem _ hf hk,rfl⟩
  · rintro a r _ ⟨f,hf,rfl⟩
    exact ⟨_,Submodule.smul_mem _ r hf,rfl⟩
  rintro j a _ ⟨f,hf,rfl⟩
  exact ⟨_,B.forms_fg.stable j _ _ hf,rfl⟩

def sectionAtSet (B : Cone F Γ X σ) (S : Set X) : Cone F Γ S σ := B.along Subtype.val

def Closed (B : Cone F Γ X σ) (S : Set X) :=
  ∀ x ∉ S, ∃ g f, f ∈ B.forms g ∧ f x ≠ 0 ∧ ∀ y ∈ S, f y = 0

end Cone

end
end OctonionRank.RankTwenty.Hilbert
