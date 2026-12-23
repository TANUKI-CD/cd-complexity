module

public import OctonionRank.RankTwenty.SectionAcross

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

structure ParityMap (F E : Type*) [Field F] [AddCommGroup E] [Module F E] where
  even : Module.End F E
  odd : Module.End F E

namespace ParityMap
def flip (A : ParityMap F E) := mk A.odd A.even

def Cancels (A B : ParityMap F E) :=
  (∀ u, A.even (B.even u) = u) ∧ (∀ u, A.odd (B.odd u) = u)

def tensor [Fintype ρ] [DecidableEq ρ] (A : ParityMap F (ρ → F)) (C : ParityMap F E) :
    ParityMap F ((ρ → E) × (ρ → E)) where
  even := (Tensor.lift A.even C.even).prodMap (Tensor.lift A.odd C.odd)
  odd := (Tensor.lift A.even C.odd).prodMap (Tensor.lift A.odd C.even)

end ParityMap

namespace TwoStep
variable {A : Y → ParityMap F E} {C : TwoStep B E} {T : TwoStep D E}

structure Moves (φ : Y → X) (K : Γ →+ Δ) (s : Δ) (A : Y → ParityMap F E)
    (C : TwoStep B E) (T : TwoStep D E) : Prop where
  even : Pulls φ K s (fun y => (A y).even) C.P T.P
  odd : Pulls φ K s (fun y => (A y).odd) C.Q T.Q
  up : ∀ y v, T.p y ((A y).even v) = (A y).odd (C.p (φ y) v)
  down : ∀ y v, T.q y ((A y).odd v) = (A y).even (C.q (φ y) v)

namespace Moves
variable (h : Moves φ K s A C T)
include h

theorem flip : Moves φ K s (fun y => (A y).flip) C.flip T.flip :=
  ⟨h.odd,h.even,h.down,h.up⟩

theorem retag (he : s = d) : Moves φ K d A C T := he ▸ h

theorem kernel (hc : ContinuousOnCone B D φ) :
    Pulls φ K s (fun y => (A y).even) (C.P.kernel C.p) (T.P.kernel T.p) := by
  intro y g u hu
  obtain ⟨ha,hb⟩ := mem_kernel.mp hu
  refine mem_kernel.mpr ⟨h.even ha,?_⟩
  filter_upwards [(hc y).eventually hb] with t ht
  change C.p (φ t) (u (φ t)) = 0 at ht
  change T.p t ((A t).even (u (φ t))) = 0
  rw [h.up,ht,map_zero]

theorem range (hc : ContinuousOnCone B D φ) :
    Pulls φ K s (fun y => (A y).even) (C.Q.range C.q) (T.Q.range T.q) := by
  intro y g u hu
  obtain ⟨v,hv,he⟩ := System.mem_range.mp hu
  refine System.mem_range.mpr ⟨_,h.odd hv,?_⟩
  filter_upwards [(hc y).eventually he] with t ht
  exact (h.down t (v (φ t))).trans (congrArg (A t).even ht)

end Moves

variable {I J : Type*} {f : I → X} {j : J → Y} {Z : Set X} {H : Set Y}
  {ψ : J → I} {M : J → ParityMap F E}

theorem induced_homology (hf : Region B Z f) (hj : Region D H j)
    (hc : ContinuousOnCone (B.along f) (D.along j) ψ)
    (hm : Moves ψ K s M (C.induce f) (T.induce j)) (he : K a = d) :
    Pulls ψ K s (fun y => (M y).even) ((C.cycles Z).induce f) ((T.cycles H).induce j) ∧
    Pulls ψ K s (fun y => (M y).even) ((C.boundaries Z a).induce f)
      ((T.boundaries H d).induce j) := by
  rw [induce_cycles _ hf,induce_cycles _ hj,induce_boundaries _ hf,induce_boundaries _ hj]
  exact ⟨hm.kernel hc,(hm.range hc).shift_same he⟩

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
