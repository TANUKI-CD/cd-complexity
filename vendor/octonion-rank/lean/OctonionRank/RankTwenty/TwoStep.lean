module

public import OctonionRank.RankTwenty.TensorSends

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


/-- A two-periodic diagram, before restricting the support or specifying degrees. -/
structure TwoStep (B : Cone F Γ X σ) (E : Type*) [AddCommGroup E] [Module F E] where
  P : System B E
  Q : System B E
  p : X → E →ₗ[F] E
  q : X → E →ₗ[F] E

namespace TwoStep
variable {C : TwoStep B E}

def flip (C : TwoStep B E) : TwoStep B E := ⟨C.Q,C.P,C.q,C.p⟩

@[simp] theorem flip_flip (C : TwoStep B E) : C.flip.flip = C := rfl

def cycles (C : TwoStep B E) (S : Set X) := (C.P.trim S).kernel C.p
def boundaries (C : TwoStep B E) (S : Set X) (b : Γ) := ((C.Q.trim S).range C.q).shift b

theorem mem_cycles :
    u ∈ C.cycles S x g ↔ u ∈ C.P.trim S x g ∧ act C.p u =ᶠ[B.near x] 0 := Iff.rfl

theorem mem_boundaries :
    u ∈ C.boundaries S b x g ↔ ∃ v ∈ C.Q.trim S x (g-b), act C.q v =ᶠ[B.near x] u :=
  by rw [boundaries,shift_apply,System.mem_range]

structure Nice (C : TwoStep B E) : Prop where
  pc : C.P.Coherent
  qc : C.Q.Coherent
  pf : C.P.LocallyFree
  qf : C.Q.LocallyFree

theorem Nice.flip (n : C.Nice) : C.flip.Nice := ⟨n.qc,n.pc,n.qf,n.pf⟩

theorem Nice.cycles [Finite σ] (n : C.Nice) (S : Set X) :
    (C.cycles S).Coherent := (n.pc.trim _).kernel _

theorem Nice.boundaries (n : C.Nice) (S : Set X) (b : Γ) :
    (C.boundaries S b).Coherent := ((n.qc.trim _).range _).shift _

structure Homog (C : TwoStep B E) (S : Set X) (x : X) (a b : Γ) : Prop where
  up : Sends (C.P.trim S) (C.Q.trim S) x a C.p
  down : Sends (C.Q.trim S) (C.P.trim S) x b C.q

theorem Homog.flip (h : C.Homog S x a b) : C.flip.Homog S x b a := ⟨h.down,h.up⟩

theorem Homog.restrict (h : C.Homog S x a b) (hs : U ⊆ S) : C.Homog U x a b :=
  ⟨h.up.restrict hs,h.down.restrict hs⟩

structure Square (C : TwoStep B E) (S : Set X) (f : X → F) : Prop where
  qp : ∀ y ∈ S, ∀ v, C.q y (C.p y v) = f y • v
  pq : ∀ y ∈ S, ∀ v, C.p y (C.q y v) = f y • v

theorem Square.flip (e : C.Square S f) : C.flip.Square S f := ⟨e.pq,e.qp⟩

theorem Square.restrict (e : C.Square S f) (hs : U ⊆ S) {t : X → F}
    (he : ∀ y ∈ U, f y = t y) : C.Square U t :=
  ⟨fun y hy v => by rw [e.qp y (hs hy),he y hy],fun y hy v => by rw [e.pq y (hs hy),he y hy]⟩

theorem Square.eval (e : C.Square S f) (hu : u ∈ C.P.trim S x g) :
    act C.q (act C.p u) =ᶠ[B.near x] f • u := by
  filter_upwards [(mem_trim.mp hu).2] with y hy
  change C.q y (C.p y (u y)) = f y • u y
  by_cases hi : y ∈ S
  · exact e.qp _ hi _
  rw [hy hi,map_zero,map_zero,smul_zero]

def Closed (C : TwoStep B E) (S : Set X) (a b : Γ) :=
  (∀ x, C.Homog S x a b) ∧ C.Square S 0

theorem Closed.flip (h : C.Closed S a b) : C.flip.Closed S b a :=
  ⟨fun x => (h.1 x).flip,h.2.flip⟩

theorem Closed.le (h : C.Closed S a b) : C.boundaries S b ≤ C.cycles S := by
  intro x g u hu
  obtain ⟨v,hv,he⟩ := mem_boundaries.mp hu
  have hw := (h.1 x).down hv
  rw [sub_add_cancel] at hw
  refine mem_cycles.mpr ⟨(C.P.trim S).germ hw he,(act_local _ he.symm).trans ?_⟩
  have hh := h.2.flip.eval hv
  rw [zero_smul] at hh
  exact hh

end TwoStep

end
end OctonionRank.RankTwenty.Hilbert
