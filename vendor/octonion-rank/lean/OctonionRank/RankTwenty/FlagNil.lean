module

public import OctonionRank.RankTwenty.FlagPowers

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable [Algebra ℚ R] {X Z U V W A : R}

def baseI (X Z U V : R) : Ideal R :=
  Ideal.span {V} ⊔ (Ideal.span {U} ⊔ Ideal.span {X,Z})

namespace Roots
variable (p : Roots X Z A U V W)
include p

omit [Algebra ℚ R] in
theorem u_cubic : U^3 = (X+Z)*U^2 - (X^2+Z^2)*U + (2*Z^3-2*A-(Z-X)*(X^2+Z^2)) := by
  linear_combination U^2*p.one - U*p.two + p.three

omit [Algebra ℚ R] in
theorem v_square : V^2 = (X+Z-U)*V -(X^2+Z^2-U*(X+Z-U)) := by
  linear_combination (U+V)*p.one - p.two

theorem u_nil : (Ideal.span {U} ⊔ Ideal.span {X,Z})^12 = ⊥ := by
  let I := Ideal.span ({X,Z} : Set R)
  let J := Ideal.span {U} ⊔ I
  have hi : I ≤ J := le_sup_right
  have hx : X ∈ I := Ideal.subset_span (by simp)
  have hz : Z ∈ I := Ideal.subset_span (by simp)
  have hu : U ∈ J := Ideal.mem_sup_left (Ideal.subset_span (by simp) : U ∈ Ideal.span {U})
  apply cubic_nil _ hi p.toNine.nil p.toNine.middle p.toNine.square
  apply (span_power_step (show J ≤ Ideal.span {U} ⊔ I from le_rfl) hu 2).trans
  refine sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ?_) le_sup_right
  have hq := (J^2).add_mem (mono_pow (hi hx) 2) (mono_pow (hi hz) 2)
  have hs : (X^2+Z^2)*U ∈ I*J^2 := by
    rw [add_mul,pow_two X,pow_two Z,mul_assoc X,mul_assoc Z,pow_two J]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hx (Ideal.mul_mem_mul (hi hx) hu))
      (Ideal.mul_mem_mul hz (Ideal.mul_mem_mul (hi hz) hu))
  have h₃ : Z^3 ∈ I * J^2 := by
    rw [show Z^3=Z*Z^2 by ring]
    exact Ideal.mul_mem_mul hz (mono_pow (hi hz) 2)
  have ht := (I*J^2).sub_mem
    ((I*J^2).add_mem ((I*J^2).sub_mem (Ideal.mul_mem_mul (I.add_mem hx hz)
      (mono_pow hu 2)) hs) (Ideal.mul_mem_left _ 2 h₃))
    (Ideal.mul_mem_mul (I.sub_mem hz hx) hq)
  rw [show 2+1 = 3 from rfl,p.u_cubic,show
    (X+Z)*U^2 - (X^2+Z^2)*U + (2*Z^3-2*A-(Z-X)*(X^2+Z^2)) =
      -(2*A) + (((X+Z)*U^2 - (X^2+Z^2)*U + 2*Z^3)-(Z-X)*(X^2+Z^2)) by ring]
  exact Submodule.mem_sup.mpr ⟨_,Submodule.neg_mem _ (Ideal.mul_mem_left _ 2
    (Ideal.subset_span (Set.mem_singleton _))),_,ht,rfl⟩

theorem nil : (baseI X Z U V)^13 = ⊥ := by
  let I := Ideal.span {U} ⊔ Ideal.span {X,Z}
  let J := baseI X Z U V
  have h : Ideal.span ({X,Z} : Set R) ≤ I := le_sup_right
  have hx : X ∈ I := h (Ideal.subset_span (by simp))
  have hz : Z ∈ I := h (Ideal.subset_span (by simp))
  have hu : U ∈ I := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have hv : V ∈ J := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have hi : I ≤ J := le_sup_right
  apply monic_nil (show J ≤ Ideal.span {V} ⊔ I from le_rfl) hv (m := 1) _ p.u_nil
  rw [pow_one,show 1+1 = 2 from rfl,p.v_square,pow_two X,pow_two Z]
  have ht := I.sub_mem (I.add_mem hx hz) hu
  exact Ideal.sub_mem _ (Ideal.mul_mem_mul ht hv)
    (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_mul hx (hi hx))
      (Ideal.mul_mem_mul hz (hi hz))) (Ideal.mul_mem_mul hu (hi ht)))

end Roots

end
end OctonionRank.RankTwenty.Initial
