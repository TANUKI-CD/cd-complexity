module

public import OctonionRank.RankTwenty.SectionProductFrame

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Numerical
variable {X ρ κ τ : Type*} {B : Cone F Γ X σ}
    {x : X} {g h k : Γ} {P : System B (ρ → F)} {Q : System B E}
    {r : X → ρ → F} {u : X → E} {w : X → ρ → E}

def pureVec (r : ρ → F) (u : E) : ρ → E := fun i => r i • u
def pureSec (r : X → ρ → F) (u : X → E) : X → ρ → E := fun y => pureVec (r y) (u y)

theorem pureSec_scale (f : X → F) (r : X → ρ → F) (u : X → E) :
    pureSec (f • r) u = f • pureSec r u := by
  funext y i
  exact mul_smul (f y) (r y i) (u y)

theorem pureSec_scale' (f : X → F) (r : X → ρ → F) (u : X → E) :
    pureSec r (f • u) = f • pureSec r u := by
  funext y i
  exact smul_comm (r y i) (f y) (u y)

namespace System

def pureSet (P : System B (ρ → F)) (Q : System B E) (x : X) (g : Γ) :=
  {w | ∃ a b, a+b = g ∧ ∃ r ∈ P x a, ∃ u ∈ Q x b, pureSec r u = w}

def tensor (P : System B (ρ → F)) (Q : System B E) : System B (ρ → E) where
  atGrade x g := Submodule.span F (pureSet P Q x g) ⊔ zero B _ x g
  scale := by
    intro x g h f u hf hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    rw [smul_add]
    refine Submodule.mem_sup.mpr ⟨_,?_,_,(zero B _).scale hf hw,rfl⟩
    refine Submodule.span_induction (p := fun v _ =>
      f • v ∈ Submodule.span F (pureSet P Q x (g+h))) ?_
      (by rw [smul_zero]; exact Submodule.zero_mem _) ?_ ?_ hv
    · rintro _ ⟨a,b,rfl,r,hr,u,hu,rfl⟩
      rw [← pureSec_scale']
      exact Submodule.subset_span ⟨_,_,(add_assoc a b h).symm,_,hr,_,Q.scale hf hu,rfl⟩
    · intro u v _ _ hu hv
      rw [smul_add]; exact Submodule.add_mem _ hu hv
    intro c u _ hu
    rw [smul_comm]; exact Submodule.smul_mem _ _ hu
  germ := by
    intro x g a b ha he
    have hh : b-a ∈ zero B _ x g :=
      (zero B _).germ_zero ((he.symm.sub EventuallyEq.rfl).trans (by rw [sub_self]))
    simpa using Submodule.add_mem _ (Submodule.mem_sup_right hh) ha

theorem pure_mem (hr : r ∈ P x g) (hu : u ∈ Q x h) :
    pureSec r u ∈ P.tensor Q x (g+h) :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨_,_,rfl,_,hr,_,hu,rfl⟩)

theorem tensor_induction {D : (X → ρ → E) → Prop} (hw : w ∈ P.tensor Q x g)
    (pure : ∀ a b, a+b = g → ∀ r ∈ P x a, ∀ u ∈ Q x b, D (pureSec r u))
    (zero : D 0) (add : ∀ u v, D u → D v → D (u+v))
    (scale : ∀ (c : F) u, D u → D (c • u))
    (germ : ∀ u v, D u → u =ᶠ[B.near x] v → D v) : D w := by
  obtain ⟨v,hv,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
  refine germ v _ ?_ ?_
  · refine Submodule.span_induction (p := fun v _ => D v) ?_ zero
      (fun u v _ _ => add u v) (fun c u _ => scale c u) hv
    rintro _ ⟨a,b,h,r,hr,u,hu,rfl⟩
    exact pure a b h _ hr _ hu
  have hh : t =ᶠ[B.near x] 0 := ht
  simpa using (EventuallyEq.refl (B.near x) v).add hh.symm

theorem tensor_le {R : System B (ρ → E)}
    (h : ∀ x g h r, r ∈ P x g → ∀ u, u ∈ Q x h → pureSec r u ∈ R x (g+h)) :
    P.tensor Q ≤ R := by
  intro x g w hw
  refine tensor_induction (D := fun w => w ∈ R x g) hw ?_ (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c)
    (fun _ _ => R.germ)
  rintro a b rfl
  exact h _ _ _

end System

end
end OctonionRank.RankTwenty.Hilbert
