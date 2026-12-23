module

public import OctonionRank.RankTwenty.FlagSixth
public import OctonionRank.RankTwenty.FlagDen11

@[expose] public section

namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {X Z U V W A D r : R}

theorem core_difference (X Z r D : R) :
    (nj19 X Z).core D - (dj11 X Z r).core D = sixth X Z r := by
  simp only [nj19,dj11,Jet.core,sixth]
  ring

theorem row_reduction (hx : X ∈ J) (hz : Z ∈ J) (hr : r ∈ J^3)
    (he : divisor X Z r D = 0) :
    rowPoly X Z D ^ 19 - D^32 * sixth X Z r ∈ J^7 := by
  have ha := (nstep19 hx hz D).2
  have hd := (dstep11 hx hz hr D).2
  have eq : quotientFive X Z r D * cubicA X Z r D * cubicB X Z r D *
      cubicC X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D *
      cubicD X Z r D * cubicD X Z r D * cubicD X Z r D * cubicD X Z r D *
      cubicD X Z r D = 0 := by
    unfold divisor at he
    linear_combination quotientFive X Z r D * he
  rw [eq] at hd
  rw [← core_difference X Z r D]
  convert (J^7).sub_mem ha hd using 1
  ring

theorem base_imem (X Z U V : R) :
    X ∈ baseI X Z U V ∧ Z ∈ baseI X Z U V ∧ U ∈ baseI X Z U V ∧ V ∈ baseI X Z U V := by
  have he : Ideal.span ({X,Z} : Set R) ≤ baseI X Z U V :=
    le_trans le_sup_right le_sup_right
  exact ⟨he (Ideal.subset_span (by simp)),he (Ideal.subset_span (by simp)),
    Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))),
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))⟩

theorem Roots.members [Algebra ℚ R] (p : Roots X Z A U V W) :
    W ∈ baseI X Z U V ∧ U*V*W ∈ (baseI X Z U V)^3 ∧
    A-X*Z^2 ∈ (baseI X Z U V)^3 ∧ rel U V W ∈ (baseI X Z U V)^3 := by
  let J := baseI X Z U V
  obtain ⟨hx,hz,hu,hv⟩ := base_imem X Z U V
  have hw : W ∈ J := by
    rw [show W = X+Z-(U+V) from by linear_combination p.one]
    exact J.sub_mem (J.add_mem hx hz) (J.add_mem hu hv)
  have hr : U*V*W ∈ J^3 := by
    rw [mul_assoc,pow_succ' J 2,pow_two J]
    exact Ideal.mul_mem_mul hu (Ideal.mul_mem_mul hv hw)
  refine ⟨hw,hr,(J^3).sub_mem ?_ (orderStep hx (mono_pow hz _)),?_⟩
  · apply cancel_ideal 2 (by decide)
    norm_num
    rw [show 2*A = 2*Z^3-(Z-X)*(X^2+Z^2)-U*V*W from by linear_combination p.three]
    exact (J^3).sub_mem ((J^3).sub_mem ((J^3).mul_mem_left 2 (mono_pow hz 3))
      (orderStep (J.sub_mem hz hx) ((J^2).add_mem (mono_pow hx 2) (mono_pow hz 2)))) hr
  rw [rel,mul_comm]
  exact orderStep (J.sub_mem hv hw) (mono_pow (J.sub_mem hu hv) 2)

/-- Twice the value of the relative test times the symmetric cubic,
before integration over the flag, with the 33 variable factors removed. -/
theorem Roots.residue [Algebra ℚ R] (p : Roots X Z A U V W) (he : divisor X Z (U*V*W) D = 0) :
    2 * rowPoly X Z D ^ 19 * (A-X*Z^2) * rel U V W = -1761 * topBase X Z U V * D^32 := by
  obtain ⟨hx,hz,_,_⟩ := base_imem X Z U V
  obtain ⟨_,hr,ht,hb⟩ := p.members
  have hh := power_mul (row_reduction hx hz hr he) (power_mul ht hb)
  rw [show 7+(3+3) = 13 from rfl,p.nil,Submodule.mem_bot] at hh
  linear_combination 2*hh + D^32*p.sixth_value

end
end OctonionRank.RankTwenty.Initial
