module

public import OctonionRank.RankTwenty.RowMinors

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


structure Carrier (K : Type u) [Field K] where
  E : Type u
  [group : AddCommGroup E]
  [module : Module K E]

attribute [instance] Carrier.group Carrier.module

def tier (K : Type u) [Field K] : ℕ → Carrier K
  | 0 => ⟨Vec 3 K⟩
  | n+1 => ⟨(Three → (tier K n).E) × (Three → (tier K n).E)⟩

variable {C : Labels → TwoStep B (Vec 3 K)}

def combine (C : Labels → TwoStep B (Vec 3 K)) (k : Γ) :
    (i : Labels) → (l : List Labels) → TwoStep B (tier K l.length).E
  | i, [] => C i
  | i, j::l => (C i).tensor (combine C k j l) k

theorem combine_nil (C : Labels → TwoStep B (Vec 3 K)) (k : Γ) (i : Labels) :
    combine C k i [] = C i := rfl

theorem combine_cons (C : Labels → TwoStep B (Vec 3 K)) (k : Γ) (i j : Labels) (l : List Labels) :
    combine C k i (j::l) = (C i).tensor (combine C k j l) k := rfl

theorem combine_nice (h : ∀ i, (C i).Nice) (k : Γ) (i : Labels) (l : List Labels) :
    (combine C k i l).Nice := by
  induction l generalizing i with
  | nil => exact h i
  | cons j l ih => exact (h i).tensor (ih j) k

theorem combine_homog (h : ∀ i, (C i).Homog S x 0 k) (i : Labels) (l : List Labels) :
    (combine C k i l).Homog S x 0 k := by
  induction l generalizing i with
  | nil => exact h i
  | cons j l ih => exact (h i).tensor (ih j)

theorem combine_square {f : Labels → X → K} (h : ∀ i, (C i).Square S (f i))
    (k : Γ) (i : Labels) (l : List Labels) :
    (combine C k i l).Square S (((i::l).map f).sum) := by
  induction l generalizing i with
  | nil => rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]; exact h i
  | cons j l ih => rw [List.map_cons,List.sum_cons]; exact (h i).tensor (ih j) k

theorem combine_contracts (h : (C j).Contracts S x 0 k) (hj : j ∈ i::l) :
    (combine C k i l).Contracts S x 0 k := by
  induction l generalizing i with
  | nil =>
    rw [List.mem_singleton] at hj
    subst i; exact h
  | cons r l ih =>
    rcases List.mem_cons.mp hj with he|he
    · subst i; exact h.left (combine C k r l)
    exact (ih he).right (C i)

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
