module

public import OctonionRank.RankTwenty.SpinValue

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {x z u v w t e : Rˣ} {X Z U V W D : Grade I}

theorem loss_mem_mul (h : loss u ∈ J) (g : loss v ∈ J) : loss (u*v) ∈ J := by
  rw [show loss (u*v) = loss u + (u:R) * loss v by simp only [loss,Units.val_mul]; ring]
  exact J.add_mem h (J.mul_mem_left _ g)

theorem loss_mem_inv (h : loss u ∈ J) : loss u⁻¹ ∈ J := by
  rw [show loss u⁻¹ = -(u⁻¹:Rˣ).val * loss u by
    unfold loss
    rw [neg_mul,mul_sub,mul_one,u.inv_mul,neg_sub]]
  exact J.mul_mem_left _ h

theorem loss_mem_div (h : loss u ∈ J) (g : loss v ∈ J) : loss (u/v) ∈ J := by
  rw [div_eq_mul_inv]
  exact loss_mem_mul h (loss_mem_inv g)

theorem last_mem (hd : u*v*w = x*z)
    (hx : loss x ∈ J) (hz : loss z ∈ J) (hu : loss u ∈ J) (hv : loss v ∈ J) :
    loss w ∈ J := by
  have h := loss_mem_div (loss_mem_mul hx hz) (loss_mem_mul hu hv)
  rwa [← hd,mul_div_cancel_left] at h

theorem lines_of_mem (hd : u*v*w = x*z) (hs : Spin z u v w (z/x))
    (hx : loss x ∈ I) (hz : loss z ∈ I) (hu : loss u ∈ I) (hv : loss v ∈ I) :
    Lines I x z u v w (lin hx) (lin hz) (lin hu) (lin hv) (lin (last_mem hd hx hz hu hv)) :=
  ⟨hd,hs,lead_lin _,lead_lin _,lead_lin _,lead_lin _,lead_lin _⟩

theorem base_eq (a b c d : R) : baseI a b c d = Ideal.span {d,c,a,b} := by
  rw [baseI,← Ideal.span_union,← Ideal.span_union,Set.singleton_union,Set.singleton_union]

theorem Lines.base_nil [Algebra ℚ R] (f : Lines I x z u v w X Z U V W)
    (hn : ∃ k, I^k = ⊥) : (baseI (loss x) (loss z) (loss u) (loss v))^13 = ⊥ := by
  let J := baseI (loss x) (loss z) (loss u) (loss v)
  obtain ⟨hx,hz,hu,hv⟩ := base_imem (loss x) (loss z) (loss u) (loss v)
  have h := lines_of_mem f.det f.spin hx hz hu hv
  have hji : J ≤ I := by
    rw [show J = _ from base_eq ..]
    apply Ideal.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · simpa using f.v.mem
    · simpa using f.u.mem
    · simpa using f.x.mem
    simpa using f.z.mem
  obtain ⟨k,hk⟩ := hn
  have hj : J^k = ⊥ := eq_bot_iff.mpr (le_trans (pow_le_pow_left' hji k) hk.le)
  obtain ⟨A,p⟩ := h.orthogonal.exists_roots
  apply from_graded ⟨k,hj⟩ _ p.nil
  obtain ⟨h₁,h₂,h₃,h₄⟩ := base_imem (lin hx) (lin hz) (lin hu) (lin hv)
  intro a ha
  rw [show J = _ from base_eq ..] at ha
  apply liesIn_span _ ha
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl|rfl
  · exact ⟨_,h₄,h.v⟩
  · exact ⟨_,h₃,h.u⟩
  · exact ⟨_,h₁,h.x⟩
  exact ⟨_,h₂,h.z⟩

end
end OctonionRank.RankTwenty.Initial
