module

public import OctonionRank.RankTwenty.Orbit

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

variable {y : Γ}
namespace CyclicTest

theorem gap_linear (x z : Γ) :
    gap (x+z) - (gap x + gap z) ∈ difIdeal Γ ^ 2 := by
  rw [show gap (x+z) - (gap x + gap z) = -(gap x * gap z) by
    rw [gap_add,gap,gap]; ring,pow_two]
  exact neg_mem (Ideal.mul_mem_mul (gap_mem _) (gap_mem _))

theorem gap_plus (h : gap x - a ∈ difIdeal Γ ^ 2) (z : Γ) :
    gap (x+z) - (a+gap z) ∈ difIdeal Γ ^ 2 := by
  convert (difIdeal Γ ^ 2).add_mem (gap_linear x z) h using 1
  abel

theorem gap_minus (h : gap x - a ∈ difIdeal Γ ^ 2) (z : Γ) :
    gap (x-z) - (a-gap z) ∈ difIdeal Γ ^ 2 := by
  have hh := gap_linear (x-z) z
  rw [sub_add_cancel] at hh
  convert (difIdeal Γ ^ 2).sub_mem h hh using 1
  abel

theorem gap_nextX (x d : Γ) :
    gap (nextX x d) - (gap x+3*gap d) ∈ difIdeal Γ ^ 2 := by
  rw [nextX,show gap x+3*gap d = gap x+gap d+gap d+gap d by ring]
  exact gap_plus (gap_plus (gap_linear x d) d) d

theorem gap_nextD (x z d : Γ) :
    gap (nextD x z d) - (-gap x-gap z-2*gap d) ∈ difIdeal Γ ^ 2 := by
  have h := gap_minus (a := 0) (x := 0) (by simp) x
  rw [zero_sub,zero_sub] at h
  rw [nextD,show -gap x-gap z-2*gap d = -gap x-gap z-gap d-gap d by ring]
  exact gap_minus (gap_minus (gap_minus h z) d) d

theorem turns :
    Turn (difIdeal L) (gap e) (gap f) (gap j) (send orbit).toRingHom := by
  refine ⟨send_surjective orbit_onto,?_,gap_mem _,gap_mem _,gap_mem _,?_,?_,?_⟩
  · exact send_ideal_eq orbit_onto
  · change send orbit (gap e) - _ ∈ _
    simp only [send_gap,orbit,include_e,sub_self,Submodule.zero_mem]
  · change send orbit (gap f) - _ ∈ _
    rw [send_gap,orbit,include_f]
    exact gap_nextX _ _
  change send orbit (gap j) - _ ∈ _
  rw [send_gap,orbit,include_j]
  exact gap_nextD _ _ _

theorem send_comp (x z d : Γ) (r : Twists L) :
    send (include3 x z d) (send orbit r) = send (include3 z (nextX x d) (nextD x z d)) r := by
  induction r using twists_induction with
  | line g => simp only [send_t,include_comp]
  | add _ _ ih ih' => rw [map_add,map_add,map_add,ih,ih']
  | scalar c _ ih => rw [map_smul,map_smul,map_smul,ih]

end CyclicTest

end
end OctonionRank.RankTwenty.Hilbert
