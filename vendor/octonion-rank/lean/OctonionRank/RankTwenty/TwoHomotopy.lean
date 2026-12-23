module

public import OctonionRank.RankTwenty.TwoStep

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


structure Homotopy (C : TwoStep B E) (S : Set X) (x : X) (a b d : Γ)
    (f : X → F) (i j : X → E →ₗ[F] E) : Prop where
  up : Sends (C.P.trim S) (C.Q.trim S) x (d-b) i
  down : Sends (C.Q.trim S) (C.P.trim S) x (d-a) j
  even : ∀ y ∈ S, ∀ v, C.q y (i y v) + j y (C.p y v) = f y • v
  odd : ∀ y ∈ S, ∀ v, C.p y (j y v) + i y (C.q y v) = f y • v

def Contracts (C : TwoStep B E) (S : Set X) (x : X) (a b : Γ) :=
  ∃ d f i j, C.Homotopy S x a b d f i j ∧ (regular B).OnSet S x d f ∧ f x ≠ 0

variable {i j : X → E →ₗ[F] E}

theorem Homotopy.flip (h : C.Homotopy S x a b d f i j) :
    C.flip.Homotopy S x b a d f j i := ⟨h.down,h.up,h.odd,h.even⟩

theorem Contracts.flip (h : C.Contracts S x a b) : C.flip.Contracts S x b a := by
  obtain ⟨d,f,i,j,hi,hf,hx⟩ := h
  exact ⟨d,f,j,i,hi.flip,hf,hx⟩

theorem Homotopy.boundary (h : C.Homotopy S x a b d f i j)
    (hu : u ∈ C.cycles S x g) : f • u ∈ C.boundaries S b x (g+d) := by
  obtain ⟨hv,he⟩ := mem_cycles.mp hu
  refine mem_boundaries.mpr ⟨_,by rw [add_sub_assoc]; exact h.up hv,?_⟩
  filter_upwards [(mem_trim.mp hv).2,he] with y hy hz
  change C.p y (u y) = 0 at hz
  change C.q y (i y (u y)) = f y • u y
  by_cases hm : y ∈ S
  · have ht := h.even y hm (u y)
    rwa [hz,map_zero,add_zero] at ht
  rw [hy hm,map_zero,map_zero,smul_zero]

theorem Contracts.boundary (h : C.Contracts S x a b) (hx : x ∈ S)
    (hu : u ∈ C.cycles S x g) : u ∈ C.boundaries S b x g := by
  obtain ⟨d,f,i,j,hi,⟨p,hp,he⟩,hn⟩ := h
  have hn' : p x ≠ 0 := by rw [Cone.at_point he hx]; exact hn
  apply (C.boundaries S b).unscale hp hn'
  apply (C.boundaries S b).germ (hi.boundary hu)
  filter_upwards [he,(mem_trim.mp (mem_cycles.mp hu).1).2] with y hy hh
  change f y • u y = p y • u y
  by_cases hm : y ∈ S
  · rw [hy hm]
  rw [hh hm,smul_zero,smul_zero]

theorem Closed.supported (h : C.Closed S a b) (hs : B.Closed S)
    (hc : ∀ y ∈ S, y ∉ U → C.Contracts S y a b) :
    (C.cycles S).Supported (C.boundaries S b) U := by
  intro y hy
  funext g
  refine le_antisymm ?_ (h.le y g)
  intro u hu
  by_cases hm : y ∈ S
  · exact (hc y hm hy).boundary hm hu
  apply (C.boundaries S b).germ_zero
  obtain ⟨_,_,hf,hn,he⟩ := hs y hm
  exact ((mem_trim.mp (mem_cycles.mp hu).1).2.and (Cone.near_nonzero hf hn)).mono
    fun z hz => hz.1 fun hi => hz.2 (he z hi)

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
