module

public import OctonionRank.RankTwenty.SwitchSupport

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

variable {h₂ : (2:F) ≠ 0} {hl : Law a b c}
    {P Q R S : System (BaseBoard F) E}

set_option maxHeartbeats 70000 in
theorem FixedComparison.compared [IsAlgClosed F] (h : FixedComparison h₂ hl R S P Q)
    (hm : Floor a b c 10) (hr : Presented R S (targetSupport a b c))
    (hp : Presented P Q (sourceSupport a b c)) (cr : R.Confined (rear a b c))
    (cp : P.Confined (front F)) : Compared R S P Q := by
  intro d
  obtain ⟨i⟩ := h d
  have hb : (nodes F).Complete := entire_complete (E := Maps F) (flag_closed h₂) (mapBasis F)
  have hf := (present_first hp (d-19)).widen (source_range hl hm)
  have hg := (present_second hr d).widen (target_range hl hm)
  rw [← System.delta_shift hf.top hf.bot hb]
  exact region_delta hb hb (target_complete h₂ hl) (source_complete h₂)
    (target_region hl) (source_region F) (forward_chart h₂ hl) (backward_chart h₂ hl)
    hg (hf.shift (rawShift d)) (confined_second cr d)
      ((confined_first cp (d-19)).shift (rawShift d)) i

def LocalComparison (h₂ : (2:F) ≠ 0) (hl : Law a b c) :=
  let R := diagram19 a b c
  let P := diagram19 c a b
  let S := rear a b c
  let D := front F
  let k := period (x+z)
  FixedComparison h₂ hl (R.cycles S) (R.boundaries S k) (P.cycles D) (P.boundaries D k) ∧
  FixedComparison h₂ hl (R.flip.cycles S) (R.flip.boundaries S 0) (P.flip.cycles D) (P.flip.boundaries D 0)

theorem LocalComparison.global [IsAlgClosed F] (h : LocalComparison h₂ hl) (hm : Floor a b c 10) :
    ComparisonGoal a b c := by
  have hb := flag_closed h₂
  have ht := oriented F
  have hr := ht.present hb (right_sub frame a b c) (ht.right_closed hb h₂ hl) (right_zero _ _ _ _)
  have hp := ht.present hb (left_sub W frame) (ht.left_closed hb h₂) (ht.left_zero hl.rot.rot)
  exact ⟨h.1.compared hm hr.1 hp.1 (confined_cycles _ _) (confined_cycles _ _),
    h.2.compared hm hr.2 hp.2 (confined_cycles _ _) (confined_cycles _ _)⟩

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
