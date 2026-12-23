module

public import OctonionRank.RankTwenty.ExchangeData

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

variable {D H : Set X} {m : X → F} {r : Γ} {P : System B E}


namespace Exchange
variable (e : C.Exchange S D H x a b d f m)
include e


theorem lift (hu : u ∈ C.cycles D x g) :
    ∃ v w, C.Linked S x g d f v w ∧ act (mask (F := F) D E) v =ᶠ[B.near x] u := by
  obtain ⟨hu,he⟩ := mem_cycles.mp hu
  obtain ⟨v,hv,hl⟩ := mask_lift e.fst.sub hu
  have hp := (act_local C.p hl).trans he
  rw [mask_eq,masked_zero] at hp
  obtain ⟨w,hw,he⟩ := e.fst.quotient e.nice.qf (e.homogeneous.up hv) hp
  rw [show g+a-(a+d)=g-d by abel] at hw
  exact ⟨_,_,⟨hv,hw,he.symm⟩,hl⟩

theorem lift_flip (hu : u ∈ C.flip.cycles H x (g-d)) :
    ∃ v w, C.Linked S x g d f v w ∧ act (mask (F := F) H E) w =ᶠ[B.near x] u := by
  obtain ⟨w,v,hl,he⟩ := e.flip.lift hu
  have hh := e.flip.swap hl
  rw [sub_neg_eq_add,sub_add_cancel,neg_neg,flip_flip] at hh
  exact ⟨_,_,hh,he⟩

theorem boundary_lift (hu : u ∈ C.P.trim S x g)
    (hb : act (mask (F := F) D E) u ∈ C.boundaries D b x g) :
    ∃ w ∈ C.Q.trim S x (g-b), ∃ z ∈ C.P.trim S x (g-(a+d)),
      f • z =ᶠ[B.near x] u - act C.q w := by
  obtain ⟨v,hv,he⟩ := mem_boundaries.mp hb
  obtain ⟨w,hw,hl⟩ := mask_lift e.fst.sub hv
  have h := (act_local C.q hl).trans he
  rw [mask_eq] at h
  have hq := e.homogeneous.down hw
  rw [sub_add_cancel] at hq
  refine ⟨_,hw,e.fst.quotient e.nice.pf (Submodule.sub_mem _ hu hq) (masked_zero.mp ?_)⟩
  rw [map_sub]
  exact h.mono fun _ hy => sub_eq_zero.mpr hy.symm

theorem boundary (l : C.Linked S x g d f u v)
    (hb : act (mask (F := F) D E) u ∈ C.boundaries D b x g) :
    act (mask (F := F) H E) v ∈ C.flip.boundaries H a x (g-d) := by
  obtain ⟨w,hw,z,hz,he⟩ := e.boundary_lift l.first hb
  have hp := e.homogeneous.up hz
  have hm := trim_scale e.snd.reg hw
  rw [show g-(a+d)+a=g-d by abel] at hp
  rw [show g-b+(b-d)=g-d by abel] at hm
  have hl : f • (v - (act C.p z + m • w)) =ᶠ[B.near x] 0 := by
    rw [smul_sub,smul_add,← act_scale,← mul_smul]
    have ht := act_local C.p he
    rw [map_sub] at ht
    have hh := e.square.flip.eval hw
    filter_upwards [ht,hh,l.relation] with y hy hy' h'
    simp only [Pi.sub_apply,Pi.add_apply] at *
    change act C.p (act C.q w) y = _ at hy'
    rw [hy,hy',h',sub_add_cancel,sub_self,Pi.zero_apply]
  have hc := e.fst.injective e.nice.qf (Submodule.sub_mem _ l.second (Submodule.add_mem _ hp hm)) hl
  have hv : v =ᶠ[B.near x] act C.p z + m • w := hc.mono fun _ hy => sub_eq_zero.mp hy
  refine mem_boundaries.mpr ⟨act (mask (F := F) H E) z,?_,?_⟩
  · rw [show g-d-a=g-(a+d) by abel]
    exact mask_mem e.snd.sub hz
  change act C.p (act (mask (F := F) H E) z) =ᶠ[B.near x] _
  rw [mask_eq]
  filter_upwards [hv] with y hy
  change mask (F := F) H E y (act C.p z y) = mask (F := F) H E y (v y)
  by_cases hi : y ∈ H
  · rw [mask_in hi,mask_in hi,hy,Pi.add_apply]
    change _ = act C.p z y + m y • w y
    rw [e.snd.vanish y hi,zero_smul,add_zero]
  rw [mask_out hi,mask_out hi]

end Exchange

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
