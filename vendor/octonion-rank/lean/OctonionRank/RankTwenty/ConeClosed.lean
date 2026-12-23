module

public import OctonionRank.RankTwenty.ConeRestriction

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


variable {S : Set X} {J : System B F}

namespace Cone

theorem Closed.complete (hs : B.Closed S) (hb : B.Complete) : (B.sectionAtSet S).Complete := by
  refine ⟨hb.standard,fun x i => hb.visible x.1 i,?_⟩
  intro a hv ha
  obtain ⟨x,hx⟩ := hb.closed a hv fun p hp => ha p (eval_zero_along _ hp)
  have h : x ∈ S := by
    by_contra hn
    obtain ⟨g,f,hf,hx',he⟩ := hs x hn
    obtain ⟨p,hp⟩ := represents hf
    apply hx'
    rw [← hp.2,hx]
    apply ha p
    have hz : f ∘ (Subtype.val : S → X) = 0 := funext fun y => he y.1 y.2
    rw [sectionAtSet,(hp.along _).1,hz,AddMonoidAlgebra.single_zero]
  exact ⟨⟨x,h⟩,hx⟩

def restrict (S : Set X) : (X → F) →ₗ[F] (S → F) where
  toFun f := f ∘ Subtype.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

omit [DecidableEq ι] in
theorem restrict_forms (B : Cone F (Degrees ι) X σ) (S : Set X) :
    push (restrict S) B.forms = (B.sectionAtSet S).forms := by
  funext g
  apply Submodule.ext
  intro φ
  exact ⟨fun ⟨_,h,e⟩ => e ▸ form_along _ h,fun h => along_form _ h⟩

omit [DecidableEq ι] in
theorem restrict_kernel (he : ∀ g f, f ∈ B.forms g → ((∀ x, f ∈ J x g) ↔ ∀ y ∈ S, f y = 0)) :
    null (restrict S) B.forms = J.detected Set.univ B.forms := by
  funext g
  apply Submodule.ext
  intro f
  rw [System.mem_detected]
  constructor
  · intro h
    have ha : f ∘ (Subtype.val : S → X) = 0 := h.2
    exact ⟨h.1,fun x _ => (he g f h.1).mpr (fun y hy => congrFun ha ⟨y,hy⟩) x⟩
  rintro ⟨h,hh⟩
  have hz := (he _ _ h).mp fun x => hh x trivial
  exact ⟨h,show f ∘ (Subtype.val : S → X) = 0 from funext fun y => hz y y.2⟩

def polyIndex (B : Cone F (Degrees ι) X σ) : Index (Degrees ι) := euler B.forms

theorem quotient_index [Finite ι] [Finite σ] [IsAlgClosed F]
    (hb : B.Complete) (hj : J.Coherent) (hl : J ≤ System.regular B)
    (hs : B.Closed S)
    (he : ∀ g f, f ∈ B.forms g → ((∀ x, f ∈ J x g) ↔ ∀ y ∈ S, f y = 0)) :
    (System.regular B).delta J = (B.sectionAtSet S).polyIndex := by
  have hh := System.detect_extension (System.regular_coherent B) hj hb hl
    (S := Set.univ) (fun x hn => (hn trivial).elim) B.forms_fg (fun _ _ => rfl)
  have eq : index B.forms (J.detected Set.univ B.forms) = size (B.sectionAtSet S).forms := by
    rw [← restrict_kernel he,← restrict_forms]
    funext g
    rw [index,← B.forms_fg.rank (Standard.positive hb.standard) (restrict S),add_sub_cancel_right]
  rw [eq] at hh
  exact hh.unique ((B.sectionAtSet S).forms_fg.euler (hs.complete hb))

end Cone

end
end OctonionRank.RankTwenty.Hilbert
