module

public import OctonionRank.RankTwenty.GradedMap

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

open Filter
variable {φ : X → E →ₗ[F] V} {w : X → V}

def act (φ : X → E →ₗ[F] V) : (X → E) →ₗ[F] (X → V) where
  toFun u x := φ x (u x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem act_apply (φ : X → E →ₗ[F] V) (u : X → E) (x : X) :
    act φ u x = φ x (u x) := rfl

@[simp] theorem act_scale (φ : X → E →ₗ[F] V) (f : X → F) (u : X → E) :
    act φ (f • u) = f • act φ u := by ext; simp

theorem act_local (φ : X → E →ₗ[F] V) (he : u =ᶠ[B.near x] v) :
    act φ u =ᶠ[B.near x] act φ v := he.mono fun _ e => by simp [e]

omit [AddCommGroup Γ] in
theorem intertwine (B : Cone F Γ X σ) (φ : X → E →ₗ[F] V) :
    Intertwine (B.action E) (B.action V) (act φ) :=
  ⟨fun _ => rfl,fun _ u => act_scale φ _ u⟩

def Maps (P : System B E) (T : System B V) (φ : X → E →ₗ[F] V) : Prop :=
  ∀ x g u, u ∈ P x g → act φ u ∈ T x g

def pre (T : System B V) (φ : X → E →ₗ[F] V) : System B E where
  atGrade x g := (T x g).comap (act φ)
  scale := by
    intro x g h f u hf hu
    rw [Submodule.mem_comap,act_scale]
    exact T.scale hf hu
  germ := fun hu he => T.germ hu (act_local φ he)

def range (P : System B E) (φ : X → E →ₗ[F] V) : System B V where
  atGrade x g := (P x g).map (act φ) ⊔ zero B V x g
  scale := by
    intro x g h f w hf hw
    obtain ⟨_,⟨u,hu,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    rw [smul_add,← act_scale]
    exact Submodule.mem_sup.mpr ⟨_,⟨_,P.scale hf hu,rfl⟩,_,(zero B V).scale hf hb,rfl⟩
  germ := by
    intro x g a b ha he
    have hh : b-a ∈ zero B V x g :=
      (zero B V).germ_zero ((he.symm.sub EventuallyEq.rfl).trans (by rw [sub_self]))
    simpa using Submodule.add_mem _ (Submodule.mem_sup_right hh) ha

theorem mem_range : w ∈ P.range φ x g ↔ ∃ u, u ∈ P x g ∧ act φ u =ᶠ[B.near x] w := by
  constructor
  · intro hw
    obtain ⟨_,⟨u,hu,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    have hz : b =ᶠ[B.near x] 0 := hb
    exact ⟨_,hu,by simpa using (EventuallyEq.refl (B.near x) (act φ u)).add hz.symm⟩
  rintro ⟨u,hu,he⟩
  exact (P.range φ).germ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hu)) he

theorem range_maps (P : System B E) (φ : X → E →ₗ[F] V) : Maps P (P.range φ) φ :=
  fun _ _ _ hu => mem_range.mpr ⟨_,hu,EventuallyEq.rfl⟩

theorem range_le : P.range φ ≤ T ↔ Maps P T φ := by
  refine ⟨fun h x g u hu => h x g (P.range_maps φ x g u hu),fun h x g w hw => ?_⟩
  obtain ⟨u,hu,he⟩ := mem_range.mp hw
  exact T.germ (h x g u hu) he

theorem models.range (hp : P.models M) (hm : Stable (B.action E) M)
    (φ : X → E →ₗ[F] V) : (P.range φ).models (push (act φ) M) := by
  intro x g w
  constructor
  · intro hw
    obtain ⟨u,hu,he⟩ := mem_range.mp hw
    obtain ⟨k,p,hp',hx,hu⟩ := (hp _ _ _).mp hu
    exact LocalAt.congr ⟨_,_,hp',hx,_,hu,act_scale _ _ _⟩ (hm.push (intertwine B φ)) he
  rintro ⟨k,p,hp',hx,u,hu,he⟩
  exact (P.range φ).unscale (reg_form hp') hx (he ▸ P.range_maps φ x _ _ (hp.mem hu x))

theorem Coherent.range (hp : P.Coherent) (φ : X → E →ₗ[F] V) : (P.range φ).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  exact ⟨_,hm.push (intertwine B φ),he.range hm.stable φ⟩

end System

end
end OctonionRank.RankTwenty.Hilbert
