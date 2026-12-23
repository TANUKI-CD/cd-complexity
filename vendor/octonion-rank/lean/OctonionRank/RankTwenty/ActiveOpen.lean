module

public import OctonionRank.RankTwenty.AffineSlice

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter
variable {X Y ι : Type*} {B : Cone F (Degrees ι) X σ}
  {C : Cone F (Degrees ι) Y σ} {φ : Y → X} {x : X} {y : Y}
  {g h : Degrees ι} {P Q : System B E}
  {M : Pieces F (Degrees ι) (X → E)}
  {u v : X → E} {s : Y → E}

structure OpenPart (B : Cone F (Degrees ι) X σ) (C : Cone F (Degrees ι) Y σ)
    (φ : Y → X) : Prop where
  induced : C = B.along φ
  inj : Function.Injective φ
  near : ∀ y, ∀ᶠ x in B.near (φ y), x ∈ Set.range φ

def onPart (F : Type*) [Field F] {E : Type*} [AddCommGroup E] [Module F E]
    (φ : Y → X) : (X → E) →ₗ[F] (Y → E) where
  toFun u := u ∘ φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace OpenPart
variable (o : OpenPart B C φ)

include o

theorem intertwines : Intertwine (B.action E) (C.action E) (onPart F φ) := by
  rw [o.induced]
  exact ⟨fun _ => rfl,fun _ _ => rfl⟩

omit [AddCommGroup E] [Module F E] in
theorem germ_iff {p : X → Prop} :
    (∀ᶠ x in B.near (φ y), p x) ↔ ∀ᶠ t in C.near y, p (φ t) := by
  rw [o.induced]
  refine ⟨fun h => (B.tendsto_along φ y).eventually h,?_⟩
  rintro ⟨g,f,hf,hy,h⟩
  obtain ⟨f,hf',rfl⟩ := B.along_form φ hf
  filter_upwards [Cone.near_nonzero hf' (show f (φ y) ≠ 0 from hy),o.near y] with x hx he
  obtain ⟨t,rfl⟩ := he
  exact h t hx

omit [Module F E] in
theorem lift (s : Y → E) : ∃ u : X → E, u ∘ φ = s :=
  ⟨Function.extend φ s 0,funext fun _ => Function.Injective.extend_apply o.inj _ _ _⟩

theorem reg_iff {f : X → F} : Reg B (φ y) g f ↔ Reg C y g (f ∘ φ) := by
  refine ⟨fun h => by rw [o.induced]; exact h.along,?_⟩
  intro h
  rw [o.induced] at h
  obtain ⟨k,p,hp,hy,h⟩ := h
  obtain ⟨p,hp',rfl⟩ := B.along_form φ hp
  obtain ⟨q,hq,hh⟩ := B.along_form φ h
  have he : q =ᶠ[B.near (φ y)] p • f :=
    o.germ_iff.mpr (Eventually.of_forall fun t => congrFun hh t)
  exact (System.regular B).unscale (reg_form hp') hy ((reg_form hq).congr he)

end OpenPart

def System.active (P : System B E) (o : OpenPart B C φ) : System C E where
  atGrade y g := (P (φ y) g).map (onPart F φ)
  scale := by
    rintro y g h f s hf ⟨u,hu,rfl⟩
    obtain ⟨f,rfl⟩ := o.lift f
    exact ⟨_,P.scale (o.reg_iff.mpr hf) hu,rfl⟩
  germ := by
    rintro y g s t ⟨u,hu,rfl⟩ he
    obtain ⟨v,rfl⟩ := o.lift t
    exact ⟨_,P.germ hu (o.germ_iff.mpr he),rfl⟩

variable {o : OpenPart B C φ}

theorem System.mem_active :
    (u ∘ φ) ∈ P.active o y g ↔ u ∈ P (φ y) g := by
  refine ⟨?_,fun hu => ⟨_,hu,rfl⟩⟩
  rintro ⟨v,hv,he⟩
  exact P.germ hv (o.germ_iff.mpr (Eventually.of_forall (congrFun he)))

theorem System.models.active (hp : P.models M) (hm : Stable (B.action E) M)
    (o : OpenPart B C φ) : (P.active o).models (push (onPart F φ) M) := by
  intro y g s
  obtain ⟨u,rfl⟩ := o.lift s
  rw [System.mem_active,hp]
  constructor
  · rintro ⟨h,f,hf,hy,hu⟩
    rw [o.induced]
    exact ⟨_,_,B.form_along φ hf,hy,_,hu,rfl⟩
  rintro ⟨h,f,hf,hy,v,hv,he⟩
  rw [o.induced] at hf
  obtain ⟨p,hp,rfl⟩ := B.along_form φ hf
  exact LocalAt.clear hm hp hy (LocalAt.congr (local_of_mem hv) hm
    (o.germ_iff.mpr (Eventually.of_forall (congrFun he))))

theorem System.Coherent.active (hp : P.Coherent) (o : OpenPart B C φ) :
    (P.active o).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  exact ⟨_,hm.push o.intertwines,he.active hm.stable o⟩

end
end OctonionRank.RankTwenty.Hilbert
