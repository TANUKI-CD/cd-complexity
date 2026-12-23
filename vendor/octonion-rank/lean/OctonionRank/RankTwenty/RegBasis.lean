module

public import OctonionRank.RankTwenty.RegDual

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}

open Matrix
variable [Fintype ρ] [DecidableEq ρ] {d : ρ → Γ}
  {a : ρ → E} {e : X → ρ → E} {l : E →ₗ[F] (ρ → F)}

def RegularColumns (B : Cone F Γ X σ) (x : X) (d : ρ → Γ) (e : X → ρ → E) :=
  ∀ j, RegV B x (d j) (fun y => e y j)

def RegularDual (B : Cone F Γ X σ) (x : X) (d : ρ → Γ) (L : X → E →ₗ[F] (ρ → F)) :=
  ∀ {g u}, RegV B x g u → ∀ i, Reg B x (g-d i) (fun y => L y (u y) i)

namespace RegularColumns
variable (h : RegularColumns B x d e)
include h

theorem dual (hi : LinearIndependent F (e x)) :
    ∃ L : X → E →ₗ[F] (ρ → F), RegularDual B x d L ∧ ∀ᶠ y in B.near x, DualTo (L y) (e y) := by
  obtain ⟨l,hl⟩ := exists_dualTo hi
  let A := fun y => minorMatrix l (e y)
  have hc : ∀ i j, Reg B x (d j) (fun y => A y i j) :=
    fun i j => h j ((LinearMap.proj i).comp l)
  have hn : (A x).det ≠ 0 := by rw [show A x = _ from hl.minor,det_one]; exact one_ne_zero
  choose R hr using fun y => solve_linear (A y)
  refine ⟨fun y => (R y).comp l,?_,?_⟩
  · intro g u hu i
    simp only [LinearMap.comp_apply,hr]
    exact Reg.solve hc (hu.linear l) hn i
  filter_upwards [(Reg.det hc).nonzero hn] with y hy
  intro j
  rw [LinearMap.comp_apply,hr]
  exact solve_single l _ hy j

theorem independent (hi : LinearIndependent F (e x)) :
    ∀ᶠ y in B.near x, LinearIndependent F (e y) := by
  obtain ⟨_,_,he⟩ := h.dual hi
  exact he.mono fun _ h => h.independent

omit [DecidableEq ρ] in
theorem lincomb {b : X → ρ → F} (hb : ∀ j, Reg B x (g-d j) (fun y => b y j)) :
    RegV B x g (fun y => ∑ j, b y j • e y j) := by
  apply RegV.sum_fn
  intro i _
  have hh := RegV.smul (hb i) (h i)
  rw [sub_add_cancel] at hh
  exact hh

theorem coord {b : X → ρ → F} (hi : LinearIndependent F (e x)) (hu : RegV B x g u)
    (he : ∀ᶠ y in B.near x, u y = ∑ j, b y j • e y j) (i : ρ) :
    Reg B x (g-d i) (fun y => b y i) := by
  obtain ⟨L,hl,hf⟩ := h.dual hi
  refine (hl hu i).congr ?_
  filter_upwards [he,hf] with y hy hy'
  simp only [hy,hy'.sum]

theorem decompose (hi : LinearIndependent F (e x)) (hu : RegV B x g u)
    (he : ∀ᶠ y in B.near x, u y ∈ Submodule.span F (Set.range (e y))) :
    ∃ b : X → ρ → F, (∀ i, Reg B x (g-d i) (fun y => b y i)) ∧
      ∀ᶠ y in B.near x, ∑ j, b y j • e y j = u y := by
  obtain ⟨L,hl,hf⟩ := h.dual hi
  exact ⟨fun y => L y (u y),hl hu,(he.and hf).mono fun y hy => hy.2.reconstruct hy.1⟩

end RegularColumns

end
end OctonionRank.RankTwenty.Hilbert
