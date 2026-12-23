module

public import OctonionRank.RankTwenty.TwoContract

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Numerical Hilbert.System
variable {X : Type*} {B : Cone F Γ X σ}
  {x : X} {g h a b d k : Γ} {S U : Set X} {f : X → F}
  {u v : X → E}

namespace TwoStep
variable {C D : TwoStep B E}

open Tensor
variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
  {R : TwoStep B (ρ → F)} {t : X → F}


theorem Contracts.left (hr : R.Contracts S x 0 k) (C : TwoStep B E) :
    (R.tensor C k).Contracts S x 0 k := by
  obtain ⟨d,f,i,j,hi,hf,hx⟩ := hr
  let L := fun y => onLeft E (i y) (j y)
  refine ⟨d,f,L,L,⟨?_,?_,fun y hy => left_homotopy (hi.even y hy) (hi.odd y hy) _ _,
    fun y hy => left_homotopy (hi.even y hy) (hi.odd y hy) _ _⟩,hf,hx⟩
  · simp only [TwoStep.tensor,prod_trim,trim_shift]
    exact (Sends.zero _ _ _ _).block
      ((hi.down.left C.Q).shift_source (a := k) (r := d-k) (by abel))
      (hi.up.left C.P) (Sends.zero _ _ _ _)
  simp only [TwoStep.tensor,prod_trim,trim_shift]
  exact (Sends.zero _ _ _ _).block (hi.down.left C.P)
      ((hi.up.left C.Q).shift_target (b := k) (r := d-0) (by abel)) (Sends.zero _ _ _ _)

theorem Contracts.right (hc : C.Contracts S x 0 k) (R : TwoStep B (ρ → F)) :
    (R.tensor C k).Contracts S x 0 k := by
  obtain ⟨d,f,i,j,hi,hf,hx⟩ := hc
  refine ⟨d,f,(fun y => onRight ρ (i y) (j y)),(fun y => onRight ρ (j y) (i y)),
    ⟨?_,?_,fun y hy => right_homotopy (hi.even y hy) (hi.odd y hy) _ _,
      fun y hy => right_homotopy (hi.odd y hy) (hi.even y hy) _ _⟩,hf,hx⟩
  · simp only [TwoStep.tensor,prod_trim,trim_shift]
    exact (hi.up.right R.P).block (Sends.zero _ _ _ _) (Sends.zero _ _ _ _)
      ((hi.down.right R.Q).neg.shift_source (a := k) (r := d-k) (by abel))
  simp only [TwoStep.tensor,prod_trim,trim_shift]
  exact (hi.down.right R.P).block (Sends.zero _ _ _ _) (Sends.zero _ _ _ _)
    ((hi.up.right R.Q).neg.shift_target (b := k) (r := d-0) (by abel))

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
