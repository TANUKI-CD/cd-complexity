module

public import OctonionRank.RankTwenty.Regular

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

/-- Local homogeneous sections, as functions in a fixed ambient space. A
section may be extended arbitrarily away from a neighbourhood of the point. -/
structure System (B : Cone F Γ X σ) (E : Type*) [AddCommGroup E] [Module F E] where
  atGrade : X → Pieces F Γ (X → E)
  scale : ∀ {x g h f u}, Reg B x h f → u ∈ atGrade x g → f • u ∈ atGrade x (g+h)
  germ : ∀ {x g u v}, u ∈ atGrade x g → u =ᶠ[B.near x] v → v ∈ atGrade x g

namespace System

instance : CoeFun (System B E) (fun _ => X → Pieces F Γ (X → E)) := ⟨atGrade⟩

@[ext] theorem ext {P Q : System B E} (he : ∀ x g u, u ∈ P x g ↔ u ∈ Q x g) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext fun x => funext fun g => Submodule.ext (he x g)

instance : PartialOrder (System B E) :=
  PartialOrder.lift atGrade fun _ _ h => ext fun x g u => by rw [h]

theorem le_iff {P Q : System B E} : P ≤ Q ↔ ∀ x g u, u ∈ P x g → u ∈ Q x g :=
  ⟨fun h x g _ hu => h x g hu,fun h x g _ hu => h x g _ hu⟩

def models (P : System B E) (M : Pieces F Γ (X → E)) : Prop :=
  ∀ x g u, u ∈ P x g ↔ LocalAt B M x g u

def Coherent (P : System B E) : Prop := ∃ M, FinGen (B.action E) M ∧ P.models M

def regular (B : Cone F Γ X σ) : System B F where
  atGrade x g := {
    carrier := { f | Reg B x g f }
    zero_mem' := reg_zero
    add_mem' := Reg.add
    smul_mem' := fun r _ h => Reg.scale h r }
  scale := fun hf hu => hf.smul hu B.forms_fg.stable
  germ := Reg.congr

theorem regular_coherent (B : Cone F Γ X σ) : (regular B).Coherent :=
  ⟨_,B.forms_fg,fun _ _ _ => Iff.rfl⟩

def zero (B : Cone F Γ X σ) (E : Type*) [AddCommGroup E] [Module F E] : System B E where
  atGrade x _ := {
    carrier := { u | ∀ᶠ y in B.near x, u y = 0 }
    zero_mem' := by
      change ∀ᶠ _ in B.near x, (0 : E) = 0
      simp
    add_mem' := by
      intro a b ha hb
      change ∀ᶠ y in B.near x, a y = 0 at ha
      change ∀ᶠ y in B.near x, b y = 0 at hb
      exact (ha.and hb).mono fun y hy => by simp [hy.1,hy.2]
    smul_mem' := fun r a ha => by
      change ∀ᶠ y in B.near x, a y = 0 at ha
      exact ha.mono fun y hy => by simp [hy] }
  scale := by
    intro x g h f u _ hu
    change ∀ᶠ y in B.near x, u y = 0 at hu
    exact hu.mono fun y hy => by simp [hy]
  germ := fun hu he => he.symm.trans hu

theorem zero_coherent (B : Cone F Γ X σ) : (zero B E).Coherent := by
  refine ⟨_,bottom_fg _,fun x g u => ⟨fun h =>
    LocalAt.congr (local_of_mem (Submodule.zero_mem _)) (bottom_fg _).stable (EventuallyEq.symm (show u =ᶠ[B.near x] 0 from h)),?_⟩⟩
  rintro ⟨k,f,hf,hx,hu⟩
  have hz : f • u = 0 := by simpa using hu
  change u =ᶠ[B.near x] 0
  filter_upwards [Cone.near_nonzero hf hx] with y hy
  exact (smul_eq_zero.mp (congrFun hz y)).resolve_left hy

variable {P Q : System B E}

theorem models.mem (hm : P.models M) (hu : u ∈ M g) (x : X) : u ∈ P x g :=
  (hm _ _ _).mpr (local_of_mem hu)

theorem germ_zero (P : System B E) (he : u =ᶠ[B.near x] 0) : u ∈ P x g :=
  P.germ (Submodule.zero_mem _) he.symm

theorem unscale (P : System B E) (hf : Reg B x h f) (hx : f x ≠ 0)
    (hu : f • u ∈ P x (g+h)) : u ∈ P x g := by
  have ht := P.scale (hf.inv hx) hu
  rw [add_neg_cancel_right] at ht
  refine P.germ ht ?_
  filter_upwards [hf.nonzero hx] with y hy
  simp [← mul_smul,hy]

theorem stable (P : System B E) (x : X) : Stable (B.action E) (P x) :=
  fun i _ _ hu => P.scale (reg_coord B x i) hu

theorem lift (P : System B E) (hl : ∀ a, M a ≤ P x a)
    (hu : LocalAt B M x g u) : u ∈ P x g := by
  obtain ⟨h,f,hf,hx,hu⟩ := hu
  exact P.unscale (reg_form hf) hx (hl _ hu)

end System

end
end OctonionRank.RankTwenty.Hilbert
