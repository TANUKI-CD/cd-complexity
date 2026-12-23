module

public import OctonionRank.RankTwenty.TripleLoss

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {X U V W : R}

def jointIdeal (X U V : R) : Ideal R :=
  Ideal.span {V} ⊔ (Ideal.span {U} ⊔ Ideal.span {X})

theorem joint_members (X U V : R) :
    X ∈ jointIdeal X U V ∧ U ∈ jointIdeal X U V ∧ V ∈ jointIdeal X U V :=
  ⟨Ideal.mem_sup_right (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))),
    Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))),
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))⟩

theorem JointRoots.nil (h : JointRoots X U V W) : jointIdeal X U V ^ 5 = ⊥ := by
  let A := Ideal.span {X}
  let B := Ideal.span {U} ⊔ A
  let C := jointIdeal X U V
  have hx : X ∈ A := Ideal.subset_span (Set.mem_singleton _)
  have hu : U ∈ B := Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have ha : A^2 = ⊥ := by rw [show A = Ideal.span {X} from rfl,
    pow_two,Ideal.span_singleton_mul_span_singleton,← pow_two,h.sq,Ideal.span_singleton_eq_bot.mpr rfl]
  have hb : B^4 = ⊥ := by
    apply monic_nil (m := 2) le_rfl hu _ ha
    have he : U^(2+1) = (2*X)*U^2 := by
      linear_combination U^2*h.one - U*h.two + h.three
    rw [he]
    exact Ideal.mul_mem_mul (A.mul_mem_left _ hx) (mono_pow hu 2)
  obtain ⟨_,_,hv⟩ := joint_members X U V
  have ht : 2*X-U ∈ B :=
    B.sub_mem (B.mul_mem_left _ (Ideal.mem_sup_right hx)) hu
  have hw : W ∈ C := by
    rw [show W = 2*X-U-V by linear_combination h.one]
    exact C.sub_mem (Ideal.mem_sup_right ht) hv
  apply monic_nil (m := 1) le_rfl hv _ hb
  rw [pow_one,show V^(1+1) = (2*X)*V+U*W by linear_combination V*h.one - h.two]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul (B.mul_mem_left _ (Ideal.mem_sup_right hx)) hv) (Ideal.mul_mem_mul hu hw)

end
end OctonionRank.RankTwenty.Initial
