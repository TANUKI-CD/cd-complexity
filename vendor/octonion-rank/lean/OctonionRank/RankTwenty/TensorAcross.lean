module

public import OctonionRank.RankTwenty.StepAcross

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

namespace Tensor
variable [Fintype ρ] [DecidableEq ρ]
  {p q l m : Module.End F (ρ → F)} {b c u v : Module.End F E}

theorem lift_cancel (hp : ∀ x, p (q x) = x) (hb : ∀ x, b (c x) = x) (z : ρ → E) :
    lift p b (lift q c z) = z := by
  have he : (lift p b).comp (lift q c) = LinearMap.id := by
    apply linear_ext
    intro r x
    rw [comp_apply,lift_pure,lift_pure,hp,hb,id_apply]
  exact DFunLike.congr_fun he z

theorem slide_right (he : ∀ x, b (u x) = v (c x)) (l : Module.End F (ρ → F)) (z : ρ → E) :
    right ρ b (lift l u z) = lift l v (right ρ c z) := by
  have ht : (right ρ b).comp (lift l u) = (lift l v).comp (right ρ c) := by
    apply linear_ext
    intro r x
    rw [comp_apply,comp_apply,lift_pure,right_pure,right_pure,lift_pure,he]
  exact DFunLike.congr_fun ht z

theorem slide_left (he : ∀ x, p (l x) = m (q x)) (b : Module.End F E) (z : ρ → E) :
    left E p (lift l b z) = lift m b (left E q z) := by
  have ht : (left E p).comp (lift l b) = (lift m b).comp (left E q) := by
    apply linear_ext
    intro r x
    rw [comp_apply,comp_apply,lift_pure,left_pure,left_pure,lift_pure,he]
  exact DFunLike.congr_fun ht z

end Tensor

variable [Fintype ρ] [DecidableEq ρ]
  {A A' : ParityMap F (ρ → F)} {C C' : ParityMap F E}

theorem ParityMap.Cancels.tensor (ha : A.Cancels A') (hc : C.Cancels C') :
    (A.tensor C).Cancels (A'.tensor C') :=
  ⟨fun z => Prod.ext (Tensor.lift_cancel ha.1 hc.1 z.1) (Tensor.lift_cancel ha.2 hc.2 z.2),
   fun z => Prod.ext (Tensor.lift_cancel ha.1 hc.2 z.1) (Tensor.lift_cancel ha.2 hc.1 z.2)⟩

namespace TwoStep
open Tensor
variable {p q p' q' : Module.End F (ρ → F)} {b c b' c' : Module.End F E}

theorem slide_diff (hp : ∀ x, p' (A.even x) = A.odd (p x))
    (hq : ∀ x, q' (A.odd x) = A.even (q x))
    (hb : ∀ x, b' (C.even x) = C.odd (b x)) (hc : ∀ x, c' (C.odd x) = C.even (c x))
    (z : (ρ → E) × (ρ → E)) :
    diff p' q' b' c' ((A.tensor C).even z) = (A.tensor C).odd (diff p q b c z) := by
  simp only [ParityMap.tensor,diff,block_apply,LinearMap.prodMap_apply,
    LinearMap.neg_apply,map_add,map_neg,slide_left hp,slide_left hq,slide_right hb,slide_right hc]

theorem Moves.tensor {P : TwoStep B (ρ → F)} {R : TwoStep D (ρ → F)}
    {Q : TwoStep B E} {T : TwoStep D E}
    {A : Y → ParityMap F (ρ → F)} {C : Y → ParityMap F E}
    (ha : Moves φ K r A P R) (hc : Moves φ K s C Q T)
    (ht : ContinuousOnCone B D φ) (he : K a = d) :
    Moves φ K (r+s) (fun y => (A y).tensor (C y)) (P.tensor Q a) (R.tensor T d) := by
  refine ⟨(ha.even.tensor hc.even ht).prod ((ha.odd.tensor hc.odd ht).shift_same he),
    (ha.even.tensor hc.odd ht).prod (ha.odd.tensor hc.even ht),?_,?_⟩
  · exact fun y => slide_diff (A := A y) (C := C y) (ha.up y) (ha.down y) (hc.up y) (hc.down y)
  exact fun y => slide_diff (A := A y) (C := (C y).flip)
    (ha.up y) (ha.down y) (hc.down y) (hc.up y)

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
