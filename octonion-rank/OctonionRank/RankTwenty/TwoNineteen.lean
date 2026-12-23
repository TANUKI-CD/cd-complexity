module

public import OctonionRank.RankTwenty.TwoList

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace TwoStep
universe u
variable {K : Type u} [Field K] {X : Type*} {B : Cone K Γ X σ} {k : Γ}
  {S : Set X} {x : X} {i j : Labels} {l : List Labels}
open Triality

variable {C : Labels → TwoStep B (Vec 3 K)}


theorem order_exists : ∃ w : Labels × List Labels, w.1 :: w.2 = Finset.univ.toList := by
  have hn : (Finset.univ : Finset Labels).toList ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp [Labels] at hh
  cases he : (Finset.univ : Finset Labels).toList with
  | nil => contradiction
  | cons i l => exact ⟨(i,l),rfl⟩

def ordering := Classical.choose order_exists

theorem ordered : ordering.1 :: ordering.2 = Finset.univ.toList :=
  Classical.choose_spec order_exists

theorem count : ordering.2.length+1 = 19 := by
  have h := congrArg List.length ordered
  simpa [Labels] using h

abbrev roof (K : Type u) [Field K] := (tier K ordering.2.length).E

def nineteen (C : Labels → TwoStep B (Vec 3 K)) (k : Γ) : TwoStep B (roof K) :=
  combine C k ordering.1 ordering.2

theorem nineteen_nice (h : ∀ i, (C i).Nice) (k : Γ) : (nineteen C k).Nice :=
  combine_nice h _ _ _

theorem nineteen_homog (h : ∀ i, (C i).Homog S x 0 k) : (nineteen C k).Homog S x 0 k :=
  combine_homog h _ _

theorem nineteen_square {f : Labels → X → K} (h : ∀ i, (C i).Square S (f i))
    (k : Γ) : (nineteen C k).Square S (∑ i, f i) := by
  have ht := combine_square h k ordering.1 ordering.2
  rw [ordered,Finset.sum_map_toList] at ht
  exact ht

theorem nineteen_contracts (h : (C j).Contracts S x 0 k) :
    (nineteen C k).Contracts S x 0 k := by
  exact combine_contracts h (by rw [ordered]; simp)

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
