module

public import OctonionRank.RankTwenty.TripleQuotient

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
open Initial

namespace Joint
variable (h : Joint B W A p q r L M x z y u v w d e)
include h

variable [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F] (hb : B.Complete)
include hb

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem shifts : bundle B.polyIndex d = 1 ∧ bundle B.polyIndex e = 1 ∧
    bundle B.polyIndex y = bundle B.polyIndex x ∧ bundle B.polyIndex z = bundle B.polyIndex x := by
  have ha := h.first_eq hb
  have hb' := h.second_eq hb
  have hc := h.third_eq hb
  rw [bundle_add] at ha hb'
  rw [nextX,bundle_sub,bundle_add,bundle_add,bundle_add,bundle_add] at hc
  apply joint_shift (Cone.index_poly hb).nil (bundle_mem _ _) (bundle_mem _ _) _ ha hb'
  · rwa [pow_succ,pow_two,← mul_assoc,← mul_assoc]
  rw [h.shift,nextX,bundle_add,bundle_add,bundle_add,pow_succ,pow_two]
  simp only [mul_assoc]

theorem test (h₂ : (2:F) ≠ 0) :
    jointTest (bundle B.polyIndex x : Output B.polyIndex) (bundle B.polyIndex u)
      (bundle B.polyIndex v) (bundle B.polyIndex w) = 0 := by
  have hh := h.quotient hb h₂
  rw [h.geometry.lines.outer.chi hb,outer_sum,three_sum,h.mixed_lines.chi hb,mixed_sum,
    ← twist_left_add,← project_twist] at hh
  obtain ⟨hd,he,hy,_⟩ := h.shifts hb
  simp only [map_pow,map_add,map_mul,project_t,bundle_sub,bundle_add,hd,he,hy,
    mul_one,div_one] at hh
  unfold jointTest
  linear_combination hh

theorem roots (h₂ : (2:F) ≠ 0) :
    JointRoots (loss (bundle B.polyIndex x)) (loss (bundle B.polyIndex u))
      (loss (bundle B.polyIndex v)) (loss (bundle B.polyIndex w)) := by
  have ha := h.toVolume.pair h.leftMap (fun t => (h.point t).ib)
    (fun t => (h.point t).toTriangle.right h₂ (h.flag t)) hb
  rw [← h.shift] at ha
  have hh := ((pair_iff h.weight).mp ha).pairIndex
  obtain ⟨hd,_,hy,hz⟩ := h.shifts hb
  unfold PairIndex at hh
  rw [hd,hy,hz] at hh
  exact joint_roots (Cone.index_poly hb).nil (bundle_mem _ _) hh (h.test hb h₂)

end Joint

end Triality

end
end OctonionRank.RankTwenty.Hilbert
