module

public import OctonionRank.RankTwenty.SwitchRegular

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y : Type*} {e : Y → X} {y : Y} {P Q : System B E} {S : Set X}

theorem Reg.lift_along {r : Y → F} (hr : Reg (B.along e) y g r) :
    ∃ f, Reg B (e y) g f ∧ f ∘ e =ᶠ[(B.along e).near y] r := by
  obtain ⟨d,p,hp,hn,h⟩ := hr
  obtain ⟨a,ha,rfl⟩ := Cone.along_form e hp
  obtain ⟨b,hb,hbe⟩ := Cone.along_form e h
  have hf := (reg_form (x := e y) hb).div (reg_form ha) hn
  rw [add_sub_cancel_right] at hf
  refine ⟨_,hf,?_⟩
  filter_upwards [Cone.near_nonzero (Cone.form_along e ha) hn] with z hz
  change b (e z) / a (e z) = r z
  have he : b (e z) = a (e z) * r z := congrFun hbe z
  change a (e z) ≠ 0 at hz
  rw [he,mul_div_cancel_left₀ _ hz]

namespace System

def induce (P : System B E) (e : Y → X) : System (B.along e) E where
  atGrade y g := {
    carrier := {w | ∃ u ∈ P (e y) g, u ∘ e =ᶠ[(B.along e).near y] w}
    zero_mem' := ⟨0,Submodule.zero_mem _,EventuallyEq.rfl⟩
    add_mem' := by
      rintro _ _ ⟨u,hu,he⟩ ⟨v,hv,hf⟩
      exact ⟨_,Submodule.add_mem _ hu hv,he.add hf⟩
    smul_mem' := by
      rintro a _ ⟨u,hu,he⟩
      exact ⟨_,Submodule.smul_mem _ a hu,he.mono fun z hz => congrArg (a • ·) hz⟩ }
  scale := by
    rintro y g h r _ hr ⟨u,hu,he⟩
    obtain ⟨f,hf,hh⟩ := hr.lift_along
    exact ⟨_,P.scale hf hu,hh.smul he⟩
  germ := by
    rintro _ _ _ _ ⟨u,hu,he⟩ hh
    exact ⟨_,hu,he.trans hh⟩

theorem mem_induce {w : Y → E} :
    w ∈ P.induce e y g ↔ ∃ u ∈ P (e y) g, u ∘ e =ᶠ[(B.along e).near y] w := Iff.rfl

theorem induce_mem (hu : u ∈ P (e y) g) : u ∘ e ∈ P.induce e y g :=
  ⟨u,hu,EventuallyEq.rfl⟩

def composeMap (F E : Type*) [Field F] [AddCommGroup E] [Module F E]
    (e : Y → X) : (X → E) →ₗ[F] (Y → E) where
  toFun u := u ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [AddCommGroup Γ] in
theorem induced (B : Cone F Γ X σ) (e : Y → X) :
    Intertwine (B.action E) ((B.along e).action E) (composeMap F E e) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem models.induce (hp : P.models M) (hm : Stable (B.action E) M) (e : Y → X) :
    (P.induce e).models (push (composeMap F E e) M) := by
  intro y g w
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨h,f,hf,hn,hu⟩ := (hp _ _ _).mp hu
    exact LocalAt.congr ⟨h,f ∘ e,Cone.form_along e hf,hn,_,hu,rfl⟩
      (hm.push (induced _ _)) he
  apply (P.induce e).lift
  rintro d _ ⟨u,hu,rfl⟩
  exact induce_mem (hp.mem hu _)

theorem Coherent.induce (hp : P.Coherent) (e : Y → X) : (P.induce e).Coherent := by
  obtain ⟨M,hm,he⟩ := hp
  exact ⟨_,hm.push (induced _ _),he.induce hm.stable e⟩

end System

end
end OctonionRank.RankTwenty.Hilbert
