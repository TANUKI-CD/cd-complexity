module

public import OctonionRank.RankTwenty.ExchangeVolume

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
variable {H : Type*} [AddCommGroup H] [Module F H]
   {A : System B H} {ψ : X → E →ₗ[F] V} {β : X → V →ₗ[F] H}
   {a b d : Γ}


structure Presented (P Q : System B E) (S : Set X) : Prop where
  top : P.Coherent
  bot : Q.Coherent
  le : Q ≤ P
  supp : P.Supported Q S

namespace Presented

theorem widen (h : Presented P Q S) (he : S ⊆ D) : Presented P Q D :=
  ⟨h.top,h.bot,h.le,h.supp.mono he⟩

theorem shift (h : Presented P Q S) (d : Γ) : Presented (P.shift d) (Q.shift d) S :=
  ⟨h.top.shift _,h.bot.shift _,fun _ _ => h.le _ _,h.supp.shift _⟩

theorem active {Y : Type*} {B : Cone F (Degrees ι) X σ} {C : Cone F (Degrees ι) Y σ}
    {P Q : System B E} {φ : Y → X} (h : Presented P Q S)
    (o : OpenPart B C φ) :
    Presented (P.active o) (Q.active o) (φ ⁻¹' S) := by
  refine ⟨h.top.active _,h.bot.active _,fun y g => Submodule.map_mono (h.le (φ y) g),?_⟩
  intro y hy
  funext g
  change (P (φ y) g).map _ = (Q (φ y) g).map _
  rw [h.supp _ hy]

theorem fixed {α : Type*} [Finite α] {C : Cone F (Degrees ι) X σ} {p : Basis α F E}
    {P Q : System (C.wide p) V} {S : Set (X × E)}
    (h : Presented P Q S) (n : ℤ) :
    Presented (P.fixed n) (Q.fixed n) {y | (y,0) ∈ S} := by
  refine ⟨h.top.fixed _,h.bot.fixed _,?_,?_⟩
  · intro y g v hv
    exact mem_fixed.mpr (h.le _ _ (mem_fixed.mp hv))
  intro y hy
  funext g
  apply Submodule.ext
  intro u
  rw [mem_fixed,mem_fixed,h.supp (y,0) hy]

theorem cycles [Finite σ] {C : TwoStep B E} (n : C.Nice) (hc : C.Closed S a b)
    (hs : (C.cycles S).Supported (C.boundaries S b) D) :
    Presented (C.cycles S) (C.boundaries S b) D :=
  ⟨n.cycles S,n.boundaries S b,hc.le,hs⟩

end Presented

end
end OctonionRank.RankTwenty.Hilbert
