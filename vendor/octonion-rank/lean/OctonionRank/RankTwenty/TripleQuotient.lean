module

public import OctonionRank.RankTwenty.TripleMixed

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A : X → Three → Vec 8 F} {L M : X → Map8 F} {e : Degrees ι}
open CyclicTest

namespace Joint
variable (h : Joint B W A p q r L M x z y u v w d e)
include h

variable [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F] (hb : B.Complete)
include hb

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem quotient (h₂ : (2:F) ≠ 0) :
    (fibers B (outerSpace ∘ W)).chi =
      twist (t (y+e-d) + t (y-(d+e)) + t (y+d-e)) B.polyIndex +
      (fibers B (fun t => mixedSpace (W t) (A t) (r t))).chi := by
  let I := fun _ : X => (LinearMap.id : Map8 F)
  let a := fun t => crosses (I t) (L t)
  let b := fun t => crosses (L t) (M t)
  let c := fun t => crosses (M t) (I t)
  let P := outerSpace ∘ W
  let Q := nulls P a
  let R := nulls Q b
  let K := nulls R c
  have hU := h.geometry.lines.family hb
  have hi : RegularMap B W 0 I := regularMap_const B _ _
  have ha : RegularMap B P d a := by
    simpa only [zero_add] using regular_cross hU hi h.leftMap
  have hb' : RegularMap B Q (d+e) b :=
    (regular_cross hU h.leftMap h.rightMap).restrict (nulls_subset _ _)
  have hc : RegularMap B R e c := by
    have hr : RegularMap B P e c := by
      simpa only [add_zero] using regular_cross hU h.rightMap hi
    exact hr.restrict (fun _ => inf_le_left.trans inf_le_left)
  have hp : Family B P 9 := h.geometry.lines.outer.family hb
  obtain ⟨hq,ha'⟩ := hp.rank_line hb ha
    (hasLine (fun t => (h.point t).fa.last.1) h.right_reg)
    (fun t => (h.point t).image h₂ _ le_rfl (inf_le_left.trans inf_le_left))
  obtain ⟨hr,hb''⟩ := hq.rank_line hb hb'
    (hasLine (fun t => (h.point t).ne) h.third)
    (fun t => (h.point t).rot.image h₂ _ inf_le_left
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
  obtain ⟨hk,hc'⟩ := hr.rank_line hb hc
    (hasLine (fun t => (h.point t).fa.first.1) h.left_reg)
    (fun t => (h.point t).rot.rot.image h₂ _ (inf_le_left.trans inf_le_left) le_rfl)
  have he : (fun t => mixedSpace (W t) (A t) (r t)) = K := by
    funext t
    apply Submodule.eq_of_le_of_finrank_le
    · have ht := h.point t
      have hd := h.basis t
      exact le_inf (le_inf (le_inf (mixed_le hd ht.vertex) (ht.mixed hd)) (ht.rot.mixed hd))
        (ht.rot.rot.mixed hd)
    rw [h.mixed_dim]
    exact (hk.dim t).le
  rw [he,ha',hb'',hc',twist_left_add,twist_left_add]
  simp only [add_assoc]
  rfl

end Joint

end Triality

end
end OctonionRank.RankTwenty.Hilbert
