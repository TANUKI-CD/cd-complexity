module

public import OctonionRank.RankTwenty.TriangularDual

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}

open Hilbert.System
variable {τ : Type*} {r : ρ → ℤ} {d : ρ → Γ} {a b : X → ρ → E} {s : Set ρ} {j : ρ}

/-- The columns of a are an adapted basis at each point. They need
only have regular local lifts modulo the preceding columns. -/
structure Filtered (B : Cone F Γ X σ) (r : ρ → ℤ) (d : ρ → Γ) (a : X → ρ → E) : Prop where
  independent : ∀ x, LinearIndependent F (a x)
  adapt : ∀ x, ∃ b, RegularColumns B x d b ∧ ∀ᶠ y in B.near x, Triangular F r (a y) (b y)

def totalSpace (F : Type*) [Field F] [Module F E] (a : X → ρ → E) :=
  fun y => Submodule.span F (Set.range (a y))

def subflag (F : Type*) [Field F] [Module F E] (a : X → ρ → E) (s : Set ρ) :=
  fun y => part F (a y) s

theorem exists_filtered (hi : ∀ x, LinearIndependent F (a x))
    (hl : ∀ x j, ∃ u, RegV B x (d j) u ∧
      ∀ᶠ y in B.near x, u y - a y j ∈ part F (a y) (before r j)) [Finite ρ] :
    Filtered B r d a := by
  refine ⟨hi,fun x => ?_⟩
  choose f hf he using hl x
  exact ⟨fun y j => f j y,hf,eventually_all.mpr he⟩

namespace Filtered
variable (p : Filtered B r d a)
include p

theorem along (φ : Y → X) : Filtered (B.along φ) r d (a ∘ φ) := by
  refine ⟨fun y => p.independent _,fun y => ?_⟩
  obtain ⟨b,hb,he⟩ := p.adapt (φ y)
  exact ⟨b ∘ φ,fun i => (hb i).along,(B.tendsto_along φ y).eventually he⟩

theorem dim [Fintype ρ] (x : X) : finrank F (totalSpace F a x) = Fintype.card ρ :=
  finrank_span_eq_card (p.independent x)

variable [Fintype ρ] [DecidableEq ρ] {l : X → E →ₗ[F] (ρ → F)}

theorem coordinates : ∃ l : X → E →ₗ[F] (ρ → F), ∀ x, DualTo (l x) (a x) :=
  Classical.axiomOfChoice fun x => exists_dualTo (p.independent x)

theorem coefficient (hl : ∀ x, DualTo (l x) (a x)) (_hs : Down r s)
    (hm : ∀ k ∈ s, r k ≤ r j) (hu : u ∈ fibers B (subflag F a s) x g) :
    Reg B x (g-d j) (fun y => l y (u y) j) := by
  obtain ⟨b,hb,he⟩ := p.adapt x
  obtain ⟨m,hm',ht⟩ := hb.dual ((Cone.at_point he).independent (p.independent x))
  apply (hm' hu.1 j).congr
  filter_upwards [he,ht,hu.2] with y hy ht' hu'
  exact ht'.comparison (hl y) hy.symm hm hu'

theorem quotient (hl : ∀ x, DualTo (l x) (a x)) (hs : Down r s)
    (hm : ∀ k ∈ s, r k ≤ r j) (hj : j ∈ s) :
    (fibers B (subflag F a s)).range (fun y => (LinearMap.proj j).comp (l y)) =
      (regular B).shift (d j) := by
  ext x g f
  rw [System.mem_range,shift_apply]
  constructor
  · rintro ⟨u,hu,he⟩
    exact (p.coefficient hl hs hm hu).congr he
  intro hf
  obtain ⟨b,hb,he⟩ := p.adapt x
  have hv := RegV.smul (show Reg B x (g-d j) f from hf) (hb j)
  rw [sub_add_cancel] at hv
  refine ⟨_,⟨hv,he.mono (fun y hy => Submodule.smul_mem _ (f y) (hy.mem hs hj))⟩,?_⟩
  filter_upwards [he] with y hy
  have hz := (hl y).outside (hy j) (i := j) (lt_irrefl (r j))
  rw [map_sub,Pi.sub_apply,(hl y).single,ite_eq_left rfl,sub_eq_zero] at hz
  change l y (f y • b y j) j = _
  rw [map_smul,Pi.smul_apply,hz,smul_eq_mul,mul_one]

end Filtered

end
end OctonionRank.RankTwenty.Hilbert
