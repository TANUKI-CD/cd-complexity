module

public import OctonionRank.RankTwenty.KappaBridge

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Triality
open Initial
variable {x z u v w d : Γ} {l k : List Γ}

theorem sum_strict (f : Three → Three → Γ) :
    (∑ i : PairLT Three, f i.1.1 i.1.2) = f 0 1 + f 0 2 + f 1 2 := by
  let s := Finset.univ.filter (fun p : Three × Three => p.1 < p.2)
  have he : ∀ p : Three × Three, p ∈ s ↔ p.1 < p.2 := by simp [s]
  rw [← Finset.sum_subtype s he (fun p => f p.1 p.2),Finset.sum_filter,Fintype.sum_prod_type]
  simp [Fin.sum_univ_three]

theorem prod_inclusive {R : Type*} [CommMonoid R] (f : Three → Three → R) :
    (∏ i : PairLE Three, f i.1.1 i.1.2) =
      (f 0 0 * f 0 1 * f 0 2) * (f 1 1 * f 1 2) * f 2 2 := by
  let s := Finset.univ.filter (fun p : Three × Three => p.1 ≤ p.2)
  have he : ∀ p : Three × Three, p ∈ s ↔ p.1 ≤ p.2 := by simp [s]
  rw [← Finset.prod_subtype s he (fun p => f p.1 p.2),Finset.prod_filter,Fintype.prod_prod_type]
  simp [Fin.prod_univ_three]

theorem NormalList.sum (h : NormalList x z u v w l) (hd : u+v+w=x+z) :
    l.sum = -(9 • x + 6 • z) := by
  obtain ⟨l,k,hl,hk,rfl⟩ := h
  rw [List.sum_append,hl.sum,hk.sum]
  unfold skewD
  rw [sum_strict (fun i j => triple u v w i + triple u v w j + (-(x+z)-z))]
  simp [normalD,second,pairedDegrees,Fintype.sum_prod_type,Fintype.sum_sum_type,
    one,triple,Fin.sum_univ_three]
  rw [show w = x+z-u-v by rw [← hd]; abel]
  abel

end Triality

end
end OctonionRank.RankTwenty.Hilbert
