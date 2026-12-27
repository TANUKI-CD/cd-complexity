import CDComplexity.Walsh.Rectangles
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Submodule

/-!
# Dual changes of coordinates over the binary field

A unit vector u can be used as the same distinguished column of two
mutually dual changes of basis. The remaining columns come from the
kernel of the functional given by u.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh

abbrev Vec (D : Type) := D → Bit
abbrev Change (D : Type) := Vec D ≃ₗ[Bit] Vec D

variable {D : Type} [Fintype D] [DecidableEq D]

def dual (A : Change D) : Change D :=
  (dotProductEquiv Bit D).trans (A.symm.dualMap.trans (dotProductEquiv Bit D).symm)

theorem dual_dot (A : Change D) (x y : Vec D) :
    dual A x ⬝ᵥ y = x ⬝ᵥ A.symm y := by
  rw [←dotProductEquiv_apply_apply,dual,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.dualMap_apply,dotProductEquiv_apply_apply]

theorem dual_preserves (A : Change D) (x y : Vec D) :
    dual A x ⬝ᵥ A y = x ⬝ᵥ y := by rw [dual_dot,LinearEquiv.symm_apply_apply]

theorem dual_flip (A : Change D) (x y : Vec D) :
    A x ⬝ᵥ dual A y = x ⬝ᵥ y := by rw [dotProduct_comm,dual_preserves,dotProduct_comm]

theorem dual_inverse (A : Change D) (x y : Vec D) :
    A x ⬝ᵥ y = x ⬝ᵥ (dual A).symm y := by
  simpa only [LinearEquiv.apply_symm_apply] using dual_flip A x ((dual A).symm y)

abbrev normal (u : Vec D) := LinearMap.ker (dotProductEquiv Bit D u)

def resolve {u : Vec D} (hu : u ⬝ᵥ u = 1) : Vec D ≃ₗ[Bit] Bit × normal u where
  toFun x := (u ⬝ᵥ x,⟨x - (u ⬝ᵥ x) • u,by
    rw [normal,LinearMap.mem_ker,dotProductEquiv_apply_apply,dotProduct_sub,dotProduct_smul,hu]
    simp⟩)
  invFun p := p.2.val + p.1 • u
  left_inv x := sub_add_cancel ..
  right_inv p := by
    have hp : u ⬝ᵥ p.2.val = 0 := p.2.property
    apply Prod.ext
    · simp [dotProduct_add,dotProduct_smul,hp,hu]
    · apply Subtype.ext
      simp [dotProduct_add,dotProduct_smul,hp,hu]
  map_add' x y := by
    apply Prod.ext
    · exact dotProduct_add ..
    · apply Subtype.ext
      simp only [dotProduct_add,Prod.snd_add,Submodule.coe_add,add_smul];abel
  map_smul' t x := by
    apply Prod.ext
    · exact dotProduct_smul ..
    · apply Subtype.ext
      change t • x - (u ⬝ᵥ (t • x)) • u = t • (x - (u ⬝ᵥ x) • u)
      simp only [dotProduct_smul,smul_sub,smul_smul,smul_eq_mul]

theorem resolve_self {u : Vec D} (hu : u ⬝ᵥ u = 1) : resolve hu u = (1,0) := by
  apply Prod.ext
  · exact hu
  · apply Subtype.ext; simp [resolve,hu]

theorem align (o : D) (u : Vec D) (hu : u ⬝ᵥ u = 1) :
    ∃ A : Change D, ∀ x, (A.symm x) o = u ⬝ᵥ x ∧ ((dual A).symm x) o = u ⬝ᵥ x := by
  let e : Vec D := Pi.single o 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hf := (resolve hu).finrank_eq.symm.trans (resolve he).finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod] at hf
  let g := LinearEquiv.ofFinrankEq (R := Bit) (normal e) (normal u) (Nat.add_left_cancel hf.symm)
  let A : Change D := (resolve he).trans
    (((LinearEquiv.refl Bit Bit).prodCongr g).trans (resolve hu).symm)
  have ha : A e = u := by
    apply (resolve hu).injective
    simp [A,resolve_self]
  refine ⟨A,fun x => ⟨?_,?_⟩⟩
  · have h : e ⬝ᵥ A.symm x = u ⬝ᵥ x := by
      change (resolve he (A.symm x)).1 = _
      simp only [A,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]
      rfl
    simpa [e] using h
  · have h := dual_inverse A e x
    rw [ha] at h
    simpa [e] using h.symm

end CDComplexity.Walsh
