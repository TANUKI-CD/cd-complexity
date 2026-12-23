module

public import OctonionRank.RankTwenty.ExchangeIndex

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}

open Hilbert.System
variable {C : TwoStep ((B.wide a).wide a) V} {S : Set (Site X E)}
   {d : Degrees ι} {r s : Grid ι}


open TwoStep
variable {D H : Set (Site X E)} {f m : Site X E → F} {k : Grid ι}

def edgePair (d : Degrees ι) (C : TwoStep ((B.wide a).wide a) V) (S : Set (Site X E)) :=
  (homology d C S (period d),homology d C.flip S 0)

def oneSwap (g : Γ) (A : Edge Γ × Edge Γ) :=
  (Edge.shift A.2 g 1 0,Edge.shift A.1 g 0 (-1))

theorem exchange_data (n : C.Nice) (hc : ∀ y, C.Homog S y 0 (period d))
    (hs : C.Square S (f*m))
    (hf : ∀ x, Coordinate ((B.wide a).wide a) ((x,0),0) S D (place g 1 0) f)
    (hm : ∀ x, Coordinate ((B.wide a).wide a) ((x,0),0) S H (place (-g-d) 0 1) m) :
    ∀ x, C.Exchange S D H ((x,0),0) 0 (period d) (place g 1 0) f m := by
  intro x
  refine ⟨n,hc _,hs,by rw [zero_add]; exact hf x,?_⟩
  rw [period,place_sub,show -d-g= -g-d by abel,sub_self,sub_zero]
  exact hm x

theorem exchange_closed (hc : ∀ y, C.Homog S y 0 (period d))
    (hs : C.Square S (f*m))
    (hf : ∀ y ∈ D, f y = 0) (hm : ∀ y ∈ H, m y = 0) (hD : D ⊆ S) (hH : H ⊆ S) :
    C.Closed D 0 (period d) ∧ C.Closed H 0 (period d) := by
  exact ⟨⟨fun y => (hc y).restrict hD,hs.restrict hD fun y hy => by simp [hf y hy]⟩,
    ⟨fun y => (hc y).restrict hH,hs.restrict hH fun y hy => by simp [hm y hy]⟩⟩


variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]


theorem exchange_pair (n : C.Nice) (hb : B.Complete) (hd : C.Closed D 0 (period d))
    (hh : C.Closed H 0 (period d))
    (e : ∀ x, C.Exchange S D H ((x,0),0) 0 (period d) (place g 1 0) f m) :
    edgePair d C D = oneSwap (g+d) (edgePair d C H) := by
  have ee (x : X) : C.flip.Exchange S D H ((x,0),0) (period d) 0
      (place (g+d) 0 (-1)) f m := by
    have he := e x
    refine ⟨he.nice.flip,he.homogeneous.flip,he.square.flip,?_,?_⟩
    · have h := he.fst
      rw [zero_add] at h
      rw [period,place_add,show -d+(g+d)=g by abel,add_zero,add_neg_cancel]
      exact h
    have h := he.snd
    rw [period,place_sub,sub_self,sub_zero] at h
    rw [show (0 : Grid ι) = place 0 0 0 from (groundDeg ι).map_zero.symm,place_sub,
      show 0-(g+d)= -d-g by abel,sub_self,zero_sub,neg_neg]
    exact h
  have h₁ := exchange_shift n hb hd hh e d
  have h₂ := exchange_shift n.flip hb hd.flip hh.flip ee d
  rw [one_smul] at h₁
  rw [zero_smul,add_zero,TwoStep.flip_flip] at h₂
  exact Prod.ext h₁ h₂

end Board

end
end OctonionRank.RankTwenty.Hilbert
