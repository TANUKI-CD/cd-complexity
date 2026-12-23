module

public import OctonionRank.RankTwenty.TowerHomology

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



theorem mask_lift (hd : D ⊆ S) (hu : u ∈ P.trim D x g) :
    ∃ v ∈ P.trim S x g, act (mask (F := F) D E) v =ᶠ[B.near x] u := by
  rw [← trim_trim P hd] at hu
  exact System.mem_range.mp hu

theorem mask_mem (hd : D ⊆ S) (hu : u ∈ P.trim S x g) :
    act (mask (F := F) D E) u ∈ P.trim D x g := by
  rw [← trim_trim P hd]
  exact trim_mem hu

theorem mask_eq (u : X → E) (p : X → Module.End F E) (D : Set X) :
    act p (act (mask (F := F) D E) u) = act (mask (F := F) D E) (act p u) := by
  funext y
  by_cases hy : y ∈ D <;> simp [hy]

structure Exchange (C : TwoStep B E) (S D H : Set X) (x : X) (a b d : Γ)
    (f m : X → F) : Prop where
  nice : C.Nice
  homogeneous : C.Homog S x a b
  square : C.Square S (f*m)
  fst : Coordinate B x S D (a+d) f
  snd : Coordinate B x S H (b-d) m

theorem Exchange.flip (h : C.Exchange S D H x a b d f m) :
    C.flip.Exchange S H D x b a (-d) m f := by
  refine ⟨h.nice.flip,h.homogeneous.flip,?_,?_,?_⟩
  · rw [mul_comm]; exact h.square.flip
  · rw [← sub_eq_add_neg]; exact h.snd
  rw [sub_neg_eq_add]; exact h.fst

structure Linked (C : TwoStep B E) (S : Set X) (x : X) (g d : Γ) (f : X → F)
    (u v : X → E) : Prop where
  first : u ∈ C.P.trim S x g
  second : v ∈ C.Q.trim S x (g-d)
  relation : act C.p u =ᶠ[B.near x] f • v

namespace Exchange
variable (e : C.Exchange S D H x a b d f m)
include e

theorem swap (l : C.Linked S x g d f u v) :
    C.flip.Linked S x (g-d) (-d) m v u := by
  refine ⟨l.second,by rw [sub_neg_eq_add,sub_add_cancel]; exact l.first,?_⟩
  have hq := e.homogeneous.down l.second
  have hm := trim_scale e.snd.reg l.first
  rw [show g-d+b=g+(b-d) by abel] at hq
  have ht : f • (act C.q v - m • u) =ᶠ[B.near x] 0 := by
    rw [smul_sub,← act_scale,← mul_smul]
    have hr := (act_local C.q l.relation.symm).trans (e.square.eval l.first)
    exact hr.mono fun y hy => sub_eq_zero.mpr hy
  have he := e.fst.injective e.nice.pf (Submodule.sub_mem _ hq hm) ht
  exact he.mono fun y hy => sub_eq_zero.mp hy

theorem cycle (l : C.Linked S x g d f u v) :
    act (mask (F := F) D E) u ∈ C.cycles D x g := by
  refine mem_cycles.mpr ⟨mask_mem e.fst.sub l.first,?_⟩
  rw [mask_eq,masked_zero]
  filter_upwards [l.relation] with y hy hi
  rw [hy]
  change f y • v y = 0
  rw [e.fst.vanish y hi,zero_smul]

end Exchange

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
