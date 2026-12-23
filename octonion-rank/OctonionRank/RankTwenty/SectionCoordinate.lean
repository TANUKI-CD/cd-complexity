module

public import OctonionRank.RankTwenty.SectionFrame

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter Numerical
variable {S D : Set X} {P Q : System B E} {T : System B V} {r : Γ}
  {φ : X → E →ₗ[F] V}

open Hilbert.System

structure Coordinate (B : Cone F Γ X σ) (x : X) (S D : Set X) (r : Γ) (f : X → F) : Prop where
  sub : D ⊆ S
  vanish : ∀ y ∈ D, f y = 0
  reg : (regular B).OnSet S x r f
  cancel : ∀ ⦃g u⦄, Reg B x g u → SameOn B x S (f*u) 0 → SameOn B x S u 0
  divide : ∀ ⦃g u⦄, Reg B x g u → SameOn B x D u 0 →
    ∃ v, Reg B x (g-r) v ∧ SameOn B x S (f*v) u

namespace Coordinate
variable (k : Coordinate B x S D r f)
include k

theorem scalar_injective (hu : f' ∈ (regular B).trim S x g) (he : f * f' =ᶠ[B.near x] 0) :
    f' =ᶠ[B.near x] 0 := by
  obtain ⟨⟨p,hp,h⟩,ho⟩ := mem_trim.mp hu
  have hz := k.cancel hp ((h.and he).mono fun y hy hi => by
    rw [Pi.mul_apply,hy.1 hi]; exact hy.2)
  filter_upwards [hz,h,ho] with y hy hy' h'
  by_cases hi : y ∈ S
  · exact (hy' hi).symm.trans (hy hi)
  exact h' hi

theorem scalar_quotient (hu : f' ∈ (regular B).trim S x g) (he : SameOn B x D f' 0) :
    ∃ p ∈ (regular B).trim S x (g-r), f * p =ᶠ[B.near x] f' := by
  obtain ⟨⟨p,hp,h⟩,ho⟩ := mem_trim.mp hu
  obtain ⟨q,hq,hz⟩ := k.divide hp ((h.and he).mono fun y hy hi =>
    (hy.1 (k.sub hi)).trans (hy.2 hi))
  refine ⟨_,trim_mem (P := regular B) (S := S) hq,?_⟩
  filter_upwards [hz,h,ho] with y hy hy' h'
  rw [Pi.mul_apply,act_apply]
  by_cases hi : y ∈ S
  · rw [mask_in hi]
    exact (hy hi).trans (hy' hi)
  rw [mask_out hi,mul_zero,h' hi]

theorem injective (hp : P.LocallyFree) (hu : u ∈ P.trim S x g)
    (he : f • u =ᶠ[B.near x] 0) : u =ᶠ[B.near x] 0 := by
  obtain ⟨ρ,_,⟨e⟩⟩ := hp x
  have hz : ∀ᶠ y in B.near x, ∀ i, e.read i y (u y) = 0 := by
    refine eventually_all.mpr fun i => k.scalar_injective (e.read_mem i hu) ?_
    change f • act (e.read i) u =ᶠ[B.near x] 0
    rw [← act_scale]
    simpa using act_local (e.read i) he
  filter_upwards [hz,e.total] with y hy ht
  simpa [hy] using (ht (u y)).symm

theorem quotient (hp : P.LocallyFree) (hu : u ∈ P.trim S x g) (he : SameOn B x D u 0) :
    ∃ v ∈ P.trim S x (g-r), f • v =ᶠ[B.near x] u := by
  obtain ⟨ρ,_,⟨e⟩⟩ := hp x
  have hz (i : ρ) := k.scalar_quotient (e.read_mem i hu)
    (he.mono fun y hy hi => by rw [act_apply,hy hi,Pi.zero_apply,map_zero]; rfl)
  choose w hw ht using hz
  refine ⟨_,e.write_sum (w := w) (g := g-r) (S := S) (fun i => ?_),?_⟩
  · rw [sub_right_comm]; exact hw _
  filter_upwards [eventually_all.mpr ht,e.total] with y hy hh
  change f y • (∑ i, w i y • e.col i y) = u y
  rw [Finset.smul_sum,← hh (u y)]
  exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm.trans
    (congrArg (· • e.col i y) (hy i))

end Coordinate

end
end OctonionRank.RankTwenty.Hilbert
