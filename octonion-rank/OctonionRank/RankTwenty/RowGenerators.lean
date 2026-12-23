module

public import OctonionRank.RankTwenty.BoardPresented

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

open Board Hilbert.System Initial
variable {a b c : Factors F}

open TwoStep
variable {R H : X → Submodule F (Maps F)} {S : Set (Site X (Maps F))}


theorem place_eq (g : Degrees ι) (b c : ℤ) :
    place g b c = groundDeg ι g + b • place 0 1 0 + c • place 0 0 1 := by
  funext i
  rcases i with ((i|i)|i) <;> simp [ground_deg,place,enlarge_apply]

def leftDeg (d : Degrees ι) : Grid ι := place 0 1 0 - groundDeg ι d
def rightDeg (d : Degrees ι) : Grid ι := place 0 0 1 - groundDeg ι d

theorem six_generators (hg : Generates x z u v) (d : Degrees ι) :
    SixGenerate (groundDeg ι x) (groundDeg ι z) (groundDeg ι u) (groundDeg ι v)
      (leftDeg d) (rightDeg d) := by
  let J := Ideal.span ({gap (groundDeg ι x),gap (groundDeg ι z),gap (groundDeg ι u),
    gap (groundDeg ι v),gap (leftDeg d),gap (rightDeg d)} : Set (Twists (Grid ι)))
  have h₁ : difIdeal (Degrees ι) ≤ Ideal.comap (send (groundDeg ι)) J := by
    refine hg.trans (Ideal.span_le.mpr ?_)
    rintro _ (rfl|rfl|rfl|rfl) <;> rw [SetLike.mem_coe,Ideal.mem_comap,send_gap] <;>
      apply Ideal.subset_span <;> simp
  have key (g : Degrees ι) : gap (groundDeg ι g) ∈ J := by
    have hh : send (groundDeg ι) (gap g) ∈ J := h₁ (gap_mem g)
    rwa [send_gap] at hh
  have he (a : Grid ι) (ha : gap (a - groundDeg ι d) ∈ J) : gap a ∈ J := by
    have hh : gap (a - groundDeg ι d + groundDeg ι d) ∈ J := by
      rw [gap_add]
      exact J.add_mem ha (J.mul_mem_left _ (key d))
    rwa [sub_add_cancel] at hh
  have hl := he (place 0 1 0) (Ideal.subset_span (show gap (leftDeg d) ∈ _ by simp))
  have hr := he (place 0 0 1) (Ideal.subset_span (show gap (rightDeg d) ∈ _ by simp))
  apply dif_le
  refine grid_cases (φ := fun y => gap y ∈ J) ?_
  intro g b c
  rw [place_eq,gap_add,gap_add]
  exact J.add_mem (J.add_mem (key g) (J.mul_mem_left _ (gap_smul hl b)))
    (J.mul_mem_left _ (gap_smul hr c))

end Triality

end
end OctonionRank.RankTwenty.Hilbert
