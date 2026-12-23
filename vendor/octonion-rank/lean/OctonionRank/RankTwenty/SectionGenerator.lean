module

public import OctonionRank.RankTwenty.SectionRadical

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V} 

variable {J K : System B F} {S : Set X}

def multiple (u : X → E) : X → F →ₗ[F] E := fun x => LinearMap.id.smulRight (u x)

@[simp] theorem act_multiple (u : X → E) (f : X → F) : act (multiple u) f = f • u := rfl

def enlarge (Q : System B E) (g : Γ) (u : X → E) :=
  ((regular B).shift g).range (multiple u) ⊔ Q

def colon (Q : System B E) (g : Γ) (u : X → E) : System B F :=
  regular B ⊓ (Q.shift (-g)).pre (multiple u)

theorem le_enlarge (Q : System B E) (g : Γ) (u : X → E) : Q ≤ Q.enlarge g u := le_sup_right

theorem in_enlarge (Q : System B E) (g : Γ) (u : X → E) (x : X) :
    u ∈ Q.enlarge g u x g := by
  have h : (1 : X → F) ∈ (regular B).shift g x g := by
    rw [shift_apply,sub_self]
    exact reg_form B.one
  exact Submodule.mem_sup_left (mem_range.mpr ⟨1,h,by simp⟩)

theorem enlarge_le (hl : Q ≤ P) (hu : ∀ x, u ∈ P x g) :
    Q.enlarge g u ≤ P := by
  refine sup_le (range_le.mpr ?_) hl
  intro x h f hf
  rw [act_multiple]
  have hh := P.scale (show Reg B x (h-g) f from hf) (hu x)
  rwa [add_sub_cancel] at hh

theorem colon_le (Q : System B E) (g : Γ) (u : X → E) :
    Q.colon g u ≤ regular B := inf_le_left

theorem mem_colon : f ∈ Q.colon g u x h ↔ Reg B x h f ∧ f • u ∈ Q x (h+g) := by
  change _ ∧ (act (multiple u) f ∈ (Q.shift (-g)) x h) ↔ _
  rw [shift_apply,sub_neg_eq_add,act_multiple]
  rfl

theorem colon_shift (Q : System B E) (g : Γ) (u : X → E) :
    (Q.colon g u).shift g = (regular B).shift g ⊓ Q.pre (multiple u) := by
  ext x h f
  rw [shift_apply,mem_colon,sub_add_cancel]
  rfl

theorem le_colon (h : J ≤ regular B) (hf : f ∈ B.forms g) : J ≤ J.colon g f := by
  intro x a t ht
  apply mem_colon.mpr
  refine ⟨h x _ ht,?_⟩
  rw [smul_eq_mul,mul_comm]
  exact J.scale (reg_form hf) ht

theorem Supported.enlarge (hs : P.Supported Q S) (hl : Q ≤ P) (hu : ∀ x, u ∈ P x g) :
    P.Supported (Q.enlarge g u) S := by
  intro x hx
  exact le_antisymm ((hs x hx).le.trans (le_enlarge Q g u x)) (enlarge_le hl hu x)

theorem Supported.colon (hs : P.Supported Q S) (hu : ∀ x, u ∈ P x g) :
    (regular B).Supported (Q.colon g u) S := by
  intro x hx
  refine le_antisymm ?_ (colon_le Q g u x)
  intro h f hf
  apply mem_colon.mpr
  rw [← hs x hx,add_comm]
  exact ⟨hf,P.scale hf (hu x)⟩

theorem Coherent.enlarge (hq : Q.Coherent) (g : Γ) (u : X → E) :
    (Q.enlarge g u).Coherent := (((regular_coherent B).shift _).range _).sup hq

theorem Coherent.colon [Finite σ] (hq : Q.Coherent) (g : Γ) (u : X → E) :
    (Q.colon g u).Coherent := (regular_coherent B).pre (hq.shift _) _

end System

end
end OctonionRank.RankTwenty.Hilbert
