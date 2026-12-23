module

public import OctonionRank.RankTwenty.TensorAcross

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X Y τ Δ ρ : Type*} [AddCommGroup Δ]
  {B : Cone F Γ X σ} {D : Cone F Δ Y τ} {φ : Y → X} {K : Γ →+ Δ}
  {P Q : System B E} {R U : System D E}
  {a b : Γ} {d s r : Δ} {g : Γ} {y : Y}
  {L M : Y → Module.End F E}

open Triality
namespace TwoStep

def powersOf (A : ParityMap F (Vec 3 F)) : (n : ℕ) → ParityMap F (tier F n).E
  | 0 => A
  | n+1 => A.tensor (powersOf A n)

def onRoof (A : ParityMap F (Vec 3 F)) : ParityMap F (roof F) :=
  powersOf A ordering.2.length

theorem cancel_powers {A C : ParityMap F (Vec 3 F)} (h : A.Cancels C) (n : ℕ) :
    (powersOf A n).Cancels (powersOf C n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact h.tensor ih

theorem cancel_roof {A C : ParityMap F (Vec 3 F)} (h : A.Cancels C) :
    (onRoof A).Cancels (onRoof C) := cancel_powers h _

variable {A : Y → ParityMap F (Vec 3 F)} {C : Labels → TwoStep B (Vec 3 F)}
    {T : Labels → TwoStep D (Vec 3 F)}

theorem move_combine (ht : ContinuousOnCone B D φ) (he : K a = d)
    (hm : ∀ i, Moves φ K s A (C i) (T i)) (i : Labels) (l : List Labels) :
    Moves φ K ((l.length+1) • s) (fun y => powersOf (A y) l.length)
      (combine C a i l) (combine T d i l) := by
  induction l generalizing i with
  | nil =>
    exact (hm i).retag (one_smul ℕ s).symm
  | cons j l ih =>
    have hh : s + (l.length+1) • s = ((j::l).length+1) • s := by
      rw [List.length_cons,show l.length + 1 + 1 = 1 + (l.length + 1) by omega,add_smul (1:ℕ) (l.length+1),one_smul]
    exact ((hm i).tensor (ih j) ht he).retag hh

theorem move_nineteen (ht : ContinuousOnCone B D φ) (he : K a = d)
    (hm : ∀ i, Moves φ K s A (C i) (T i)) :
    Moves φ K (19 • s) (fun y => onRoof (A y)) (nineteen C a) (nineteen T d) :=
  (move_combine ht he hm ordering.1 ordering.2).retag (congrArg (· • s) count)

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
