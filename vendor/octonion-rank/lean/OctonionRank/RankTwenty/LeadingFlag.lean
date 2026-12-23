module

public import OctonionRank.RankTwenty.LeadingTower

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone
namespace Tower


open Leading

def stages := grow (grow (grow [(axis (),6)] 3) 2) 1

theorem top_flag [IsAlgClosed F] (h₂ : (2:F) ≠ 0) :
    Leading.Top (flags F).polyIndex stages 2 := by
  have hq := Quad.irreducible F
  have hp : (pairs F).Irred := hq.over (basis₈ F) (prev_space F) (by decide)
  have hl : (lines F).Irred := hp.over (basis₈ F) (section_space F) (by decide)
  have ht : Leading.Top (pairs F).polyIndex (grow [(axis (),6)] 3) 2 :=
    top_over (quadric_complete h₂) hq (prev_space F) (basis₈ F) (top_quadric h₂)
  have hu : Leading.Top (lines F).polyIndex (grow (grow [(axis (),6)] 3) 2) 2 :=
    top_over (pair_closed h₂) hp (section_space F) (basis₈ F) ht
  exact top_over (line_closed h₂) hl (plane_space h₂) (basis₂ F) hu

theorem stages_eq : stages = [(z,6),(x,3),(u,2),(fiberDeg I₃,1)] := rfl

theorem flag_size [IsAlgClosed F] (h₂ : (2:F) ≠ 0) :
    Fixed (twist (pointTest x z u v) (flags F).polyIndex) 2 := by
  have ht := top_flag h₂
  rw [stages_eq] at ht
  have hh := ht.shape
  simp only [Shape] at hh
  have hz : twist (gap z ^ 6 * gap x ^ 3 * gap u ^ 3) (flags F).polyIndex = 0 := by
    rw [mul_comm _ (gap u ^ 3),twist_mul,mul_comm,twist_mul]
    exact hh.2.2.1
  have hf := ht.fixed
  simp only [Leading.product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,pow_one,← plane_degree,gap_add] at hf
  have he : gap z^6 * (gap x^3 * (gap u^2 * (gap u + t u * gap v))) =
      t u * pointTest x z u v + gap z^6 * gap x^3 * gap u^3 := by
    unfold pointTest Initial.topBase
    ring
  rw [he] at hf
  intro g
  have h := hf (g+u)
  rw [show twist (t u * pointTest x z u v + gap z^6 * gap x^3 * gap u^3) (flags F).polyIndex =
      twist (t u) (twist (pointTest x z u v) (flags F).polyIndex) +
      twist (gap z^6 * gap x^3 * gap u^3) (flags F).polyIndex by
    rw [← twist_mul]; ext; simp [add_mul],hz,add_zero,value_shift,add_sub_cancel_right] at h
  exact h

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
