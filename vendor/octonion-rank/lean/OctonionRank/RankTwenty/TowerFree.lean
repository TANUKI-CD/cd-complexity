module

public import OctonionRank.RankTwenty.VolumeFree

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

theorem generates : Generates x z u v := by
  let J := Ideal.span ({gap x,gap z,gap u,gap v} : Set (Twists D))
  have hx : gap x ∈ J := Ideal.subset_span (by simp)
  have hz : gap z ∈ J := Ideal.subset_span (by simp)
  have hu : gap u ∈ J := Ideal.subset_span (by simp)
  have hv : gap v ∈ J := Ideal.subset_span (by simp)
  change difIdeal (Degrees I₄) ≤ J
  rw [dif_axis]
  apply Ideal.span_le.mpr
  rintro _ ⟨(((i|i)|i)|i),rfl⟩ <;> cases i <;> dsimp only [SetLike.mem_coe]
  · rw [← base_axis,← base_axis,← base_axis]; exact hz
  · rw [← base_axis,← base_axis,← fiber_axis]; exact hx
  · rw [← base_axis,← fiber_axis]; exact hu
  rw [← fiber_axis,← plane_degree,gap_add]
  exact J.add_mem hu (J.mul_mem_left _ hv)

def freeValue (F : Type*) [Field F] := freeTerm (flags F) W frame (x+z)

theorem free_verified [IsAlgClosed F] (h₂ : (2:F) ≠ 0) :
    FreeIndex (freeValue F) (x,0) (z,0) (u,0) (v,0) (w,0) (0,1) := by
  have h := (oriented F).free_index (flag_closed h₂) h₂ generates (flag_size h₂)
  exact h

theorem free_number [IsAlgClosed F] (h₂ : (2:F) ≠ 0) :
    twist (rows (u,0) (v,0) (w,0) (0,1) * relative (u,0) (v,0) (w,0))
      (freeValue F) (marker (x,0) (z,0) (u,0) (v,0) (w,0)) = -1761 :=
  (free_verified h₂).number

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
