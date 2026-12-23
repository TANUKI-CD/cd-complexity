module

public import OctonionRank.RankTwenty.RegTensor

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

variable [Fintype ρ] [DecidableEq ρ] {A : X → Matrix ρ ρ F} {b : X → ρ → F} {d : ρ → Γ}
open Matrix

theorem Reg.det (ha : ∀ i j, Reg B x (d j) (fun y => A y i j)) :
    Reg B x (∑ j, d j) (fun y => (A y).det) := by
  simp only [Matrix.det_apply']
  apply Reg.sum_fn
  intro p _
  have hh := Reg.prod_fn (p := fun y i => A y (p i) i) (s := Finset.univ) (d := d)
    (fun i _ => ha (p i) i)
  exact hh.scale _

theorem Reg.cramer (ha : ∀ i j, Reg B x (d j) (fun y => A y i j))
    (hb : RegV B x g b) (i : ρ) :
    Reg B x ((∑ j, d j) + (g-d i)) (fun y => (A y).cramer (b y) i) := by
  let e := fun j => d j + if j = i then g - d i else 0
  have he : ∑ j, e j = (∑ j, d j) + (g-d i) := by
    simp [e,Finset.sum_add_distrib]
  simp only [Matrix.cramer_apply,← he]
  apply Reg.det (A := fun y => (A y).updateCol i (b y))
  intro j k
  by_cases h : k = i
  · subst k
    simpa [e,Matrix.updateCol_apply] using RegV.pi.mp hb j
  simpa [e,h,Matrix.updateCol_apply] using ha j k

def solve (A : Matrix ρ ρ F) (b : ρ → F) := A.det⁻¹ • A.cramer b

theorem solve_mul (A : Matrix ρ ρ F) (b : ρ → F) (h : A.det ≠ 0) :
    A *ᵥ solve A b = b := by
  rw [solve,mulVec_smul,mulVec_cramer,inv_smul_smul₀ h]

theorem mul_solve (A : Matrix ρ ρ F) (b : ρ → F) (h : A.det ≠ 0) :
    solve A (A *ᵥ b) = b := by
  apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr h)))
  exact solve_mul A _ h

theorem Reg.solve (ha : ∀ i j, Reg B x (d j) (fun y => A y i j))
    (hb : RegV B x g b) (hn : (A x).det ≠ 0) (i : ρ) :
    Reg B x (g-d i) (fun y => Hilbert.solve (A y) (b y) i) := by
  have e := ((Reg.det ha).inv hn).mul (Reg.cramer ha hb i)
  rw [neg_add_cancel_left] at e
  exact e

end
end OctonionRank.RankTwenty.Hilbert
