module

public import OctonionRank.RankTwenty.ExchangeLift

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



def links (C : TwoStep B E) (S : Set X) (d : Γ) (f : X → F) : System B (E × E) :=
  ((C.P.trim S).prod ((C.Q.trim S).shift d)).kernel
    (fun y => (C.p y).coprod (-(scalarOp E f y)))

theorem mem_links {w : X → E × E} : w ∈ C.links S d f x g ↔
    C.Linked S x g d f (fun t => (w t).1) (fun t => (w t).2) := by
  rw [links,mem_kernel,mem_prod,shift_apply]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,h₂,h₃.mono fun y hy => sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hy)⟩
  intro h
  exact ⟨⟨h.first,h.second⟩,h.relation.mono fun y hy => by
    change C.p y (w y).1 + -(f y • (w y).2) = 0
    rw [← sub_eq_add_neg]
    exact sub_eq_zero.mpr hy⟩

def firstMask (E : Type*) [AddCommGroup E] [Module F E] (D : Set X) (x : X) : E × E →ₗ[F] E :=
  (mask D E x).comp (LinearMap.fst F E E)

def secondMask (E : Type*) [AddCommGroup E] [Module F E] (H : Set X) (x : X) : E × E →ₗ[F] E :=
  (mask H E x).comp (LinearMap.snd F E E)

def trivialLinks (C : TwoStep B E) (S D : Set X) (d b : Γ) (f : X → F) :=
  C.links S d f ⊓ (C.boundaries D b).pre (firstMask E D)

theorem Nice.links [Finite σ] (h : C.Nice) (S : Set X) (d : Γ) (f : X → F) :
    (C.links S d f).Coherent :=
  ((h.pc.trim S).prod ((h.qc.trim S).shift d)).kernel _

theorem Nice.trivialLinks [Finite σ] (h : C.Nice) (S D : Set X) (d b : Γ) (f : X → F) :
    (C.trivialLinks S D d b f).Coherent := (h.links S d f).pre (h.boundaries D b) _

namespace Exchange
variable (e : C.Exchange S D H x a b d f m)
include e

theorem compare_first :
    Comparison (C.links S d f) (C.trivialLinks S D d b f)
      (C.cycles D) (C.boundaries D b) (firstMask E D) x := by
  refine ⟨fun _ _ h => e.cycle (mem_links.mp h),
    fun _ _ h => ⟨fun he => ⟨h,he⟩,fun he => he.2⟩,?_⟩
  intro g u hu
  obtain ⟨s,t,l,h⟩ := e.lift hu
  exact ⟨fun y => (s y,t y),mem_links.mpr l,
    (C.boundaries D b).germ_zero (h.mono fun _ hy => sub_eq_zero.mpr hy.symm)⟩

theorem compare_second :
    Comparison (C.links S d f) (C.trivialLinks S D d b f)
      ((C.flip.cycles H).shift d) ((C.flip.boundaries H a).shift d) (secondMask E H) x := by
  refine ⟨fun _ _ h => e.flip.cycle (e.swap (mem_links.mp h)),?_,?_⟩
  · intro g w h
    have l := mem_links.mp h
    refine ⟨fun he => ⟨h,?_⟩,fun he => e.boundary l he.2⟩
    have hc := e.flip.boundary (e.swap l) he
    rw [sub_neg_eq_add,sub_add_cancel,flip_flip] at hc
    exact hc
  intro g u hu
  obtain ⟨s,t,l,h⟩ := e.lift_flip (g := g) hu
  exact ⟨fun y => (s y,t y),mem_links.mpr l,
    ((C.flip.boundaries H a).shift d).germ_zero (h.mono fun _ hy => sub_eq_zero.mpr hy.symm)⟩

end Exchange

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
