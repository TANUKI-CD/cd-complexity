module

public import OctonionRank.RankTwenty.SpinCharacter

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

variable {y : Γ}

def kernelTest (x z u v w : Γ) := fourSum (line x) (line z) (line u) (line v) (line w)

def PairIndex (T : Index Γ) (x z u v w d y : Γ) :=
  MatchSpin (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) (bundle T d) (bundle T y)

theorem project_kernel (T : Index Γ) (x z u v w : Γ) :
    project T (kernelTest x z u v w) =
      fourSum (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) := by
  simp only [kernelTest,fourSum,map_add,project_line,map_div,bundle]

theorem marker_eq (x z u v w : Γ) :
    marker x z u v w = kernelTest x z u v w + testLine (gap x) (gap z) := by
  simp only [marker,symTest,kernelTest,fourSum,loss_line,line_val,testLine,gap,sub_sub_cancel]
  ring

namespace PairIndex
variable (s : PairIndex T x z u v w d y)
include s

theorem characters : Characters (gap x) (gap z) (gap d) T (twist (kernelTest x z u v w) T) := by
  have p : MatchSpin (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) (bundle T d)
      (bundle T y) := s
  constructor
  · intro r
    rw [twist_apply,← mul_assoc]
    apply project_eq.mp _ r
    simp only [denom,numer,map_mul,map_sub,map_add,map_one,map_ofNat,map_pow,
      project_gap,project_kernel]
    exact p.match_eq
  · intro r
    rw [twist_apply,← mul_assoc]
    apply project_eq.mp _ r
    simp only [dualDenom,dualNumer,map_mul,map_sub,map_add,map_one,map_ofNat,map_pow,
      project_gap,project_kernel]
    exact p.dual_eq
  intro r
  rw [twist_apply,← mul_assoc,← map_add,← add_mul]
  apply annih_zero
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change project T _ = _
  rw [map_mul]
  apply mul_eq_zero_of_left
  simp only [projective,projPart,map_mul,map_sub,map_add,map_one,map_ofNat,map_pow,
    project_gap,project_kernel]
  exact p.spin.proj p.det

theorem opposite_value (r : Twists Γ) :
    T (marker z y (u+d) (v+d) (w+d) * ((t z * t y)*r)) =
      opposite (gap y) (gap z) T (twist (kernelTest x z u v w) T) r := by
  have p : MatchSpin (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) (bundle T d)
      (bundle T y) := s
  rw [opposite,twist_apply,← map_sub,← mul_assoc,← mul_assoc (kernelTest _ _ _ _ _),← sub_mul]
  apply project_eq.mp _ r
  simp only [marker,map_mul,map_sub,map_one,project_gap,project_t,project_symTest,project_kernel,
    bundle_add,oppositeLine,testLine,map_neg,map_ofNat,map_pow,map_add]
  simpa only [oppositeLine,testLine,loss,sub_sub_cancel] using p.opposite_eq

end PairIndex

end
end OctonionRank.RankTwenty.Hilbert
