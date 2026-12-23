module

public import OctonionRank.RankTwenty.WedgeLift

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

variable {ρ R : Type*} [Fintype ρ] [LinearOrder ρ] [CommRing R]

theorem pair_sum (f : ρ → R) :
    ∑ p : PairLT ρ, f p.1.1 * f p.1.2 = ∑ i, ∑ j, if i < j then f i * f j else 0 := by
  let s := Finset.univ.filter (fun p : ρ × ρ => p.1 < p.2)
  have he : ∀ p : ρ × ρ, p ∈ s ↔ p.1 < p.2 := by simp [s]
  rw [← Finset.sum_subtype s he (fun p => f p.1 * f p.2),Finset.sum_filter,Fintype.sum_prod_type]

theorem ordered_square (f : ρ → R) :
    (∑ i, f i)^2 = 2*(∑ p : PairLT ρ, f p.1.1 * f p.1.2) + ∑ i, (f i)^2 := by
  have h (i j : ρ) : f i * f j = ((if i < j then f i * f j else 0) +
      (if j < i then f j * f i else 0)) + if i = j then f j ^ 2 else 0 := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.ne,h.not_gt]
    · simp [pow_two]
    simp [h,h.ne',h.not_gt,mul_comm]
  rw [pow_two,Finset.sum_mul_sum,pair_sum,two_mul]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; rw [h i j]
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq]
  rw [Finset.sum_comm (f := fun i j => if j < i then f j * f i else 0)]

theorem ordered_card (ρ : Type*) [Fintype ρ] [LinearOrder ρ] :
    (Fintype.card ρ)^2 = 2*Fintype.card (PairLT ρ) + Fintype.card ρ := by
  have h := ordered_square (fun _ : ρ => (1:ℤ))
  simp at h
  exact_mod_cast h

end
end OctonionRank.RankTwenty.Hilbert
