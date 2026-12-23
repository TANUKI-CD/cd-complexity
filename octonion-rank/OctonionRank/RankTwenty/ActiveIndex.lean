module

public import OctonionRank.RankTwenty.ActiveOpen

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

variable [DecidableEq ι]

def Cone.Shows (B : Cone F (Degrees ι) X σ) (x : X) : Prop :=
  ∀ i, ∃ j, B.deg j = axis i ∧ B.coord j x ≠ 0

theorem Cone.shows_word (hs : ∀ j, ∃ i, B.deg j = axis i)
    {w : List σ} (hh : ∀ i, 0 < B.degree w i) (hx : B.coordProd w x ≠ 0) : B.Shows x := by
  intro i
  by_contra h
  have hz : B.degree w i = 0 := by
    clear hh
    induction w with
    | nil => rfl
    | cons j w ih =>
      change (B.coord j x * B.coordProd w x) ≠ 0 at hx
      obtain ⟨k,hk⟩ := hs j
      have hki : i ≠ k := by
        rintro rfl
        exact h ⟨j,hk,left_ne_zero_of_mul hx⟩
      rw [degree_cons,Pi.add_apply,ih (right_ne_zero_of_mul hx),hk]
      simp [axis,hki]
  exact (hh i).ne hz.symm

namespace OpenPart
variable (o : OpenPart B C φ)

def Covers (B : Cone F (Degrees ι) X σ) (φ : Y → X) :=
  ∀ x, B.Shows x → x ∈ Set.range φ

include o

theorem null_eventually [Finite σ] (hm : FinGen (B.action E) M)
    (hs : ∀ j, ∃ i, B.deg j = axis i) (hc : Covers B φ) :
    ∀ᶠ g in atTop, null (onPart F φ) M g = ⊥ := by
  obtain ⟨S,hS,hi,hl⟩ := (hm.null o.intertwines).finite
  let _ : Finite S := hS
  let cutoff : S → Degrees ι := fun p i => p.1.1 i + 1
  obtain ⟨b,hb⟩ := (Set.finite_range cutoff).bddAbove
  refine eventually_atTop.mpr ⟨b,fun g hg => eq_bot_iff.mpr ((hl g).trans ?_)⟩
  rw [pieces_span,Submodule.span_le]
  rintro _ ⟨p,hp,w,rfl,rfl⟩
  change (B.action E).word w p.2 = 0
  rw [Cone.op_word]
  have hh : ∀ i, 0 < B.degree w i := by
    intro i
    have he : p.1 i + 1 ≤ b i := hb (Set.mem_range_self (⟨p,hp⟩ : S)) i
    have he' : b i ≤ p.1 i + B.degree w i := hg i
    omega
  funext x
  by_cases hx : B.coordProd w x = 0
  · simp [hx]
  obtain ⟨y,rfl⟩ := hc x (Cone.shows_word hs hh hx)
  have he : p.2 (φ y) = 0 := congrFun (show onPart F φ p.2 = 0 from (hi _ hp).2) y
  simp [he]

theorem extension [Finite σ] [Finite ι] [IsAlgClosed F] (hp : P.models M)
    (hm : FinGen (B.action E) M) (hd : C.Complete) (hc : Covers B φ) :
    Extension (series (size M)) (P.active o).chi := by
  have hs : Standard (B.action E) := by
    rw [o.induced] at hd
    exact hd.standard
  have he := (hp.active hm.stable o).extension hd (hm.push o.intertwines)
  refine ⟨?_,he.poly⟩
  unfold TailZero
  filter_upwards [he.agree,o.null_eventually hm hs hc] with g hg hz
  have hr := hm.rank hs.positive (onPart F φ) g
  rw [show size (null (onPart F φ) M) g = 0 by unfold size; rw [hz]; simp,add_zero] at hr
  change value (P.active o).chi g - value (series (size M)) g = 0
  rw [hg,series_value,series_value,hr,sub_self]

end OpenPart

end
end OctonionRank.RankTwenty.Hilbert
