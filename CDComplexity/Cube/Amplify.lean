import CDComplexity.Cube.Assemble

/-!
# Applying matrices with a small set of active weights

The size of the second configuration depends on the number of scalar
weights that actually occur at a vertex. It does not depend on the
number of matrix entries. We first prove the shared-weights identity for
an arbitrary list of fixed matrices, and then permit a larger index set
on which the extra matrices vanish.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix
open scoped Matrix Kronecker

variable {R : Type*} [CommRing R] {a b t : R} {u : ℕ}
  {I W J K B X Y : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype K]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem Selection.list (H : Selection I J K a) (C : I → Matrix X Y R) (i : I) :
    ((1 : Matrix X X R) ⊗ₖ H.P i) * (∑ j, C j ⊗ₖ H.Q j) +
      (∑ j, C j ⊗ₖ H.D j) * ((1 : Matrix Y Y R) ⊗ₖ H.T i) =
        a • (C i ⊗ₖ (1 : Matrix J J R)) := by
  rw [Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_add_distrib]
  simp only [←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,← kronecker_add,H.select]
  rw [Fintype.sum_eq_single i]
  · simp [kronecker_smul]
  · intro j hj
    simp [Ne.symm hj]

theorem Selection.shared [Fintype B] (H : Selection I J K a) (C : I → Matrix X Y R)
    (hp : Factored H.P b B) (ht : Factored H.T b B) :
    Factored (fun i => C i ⊗ₖ (1 : Matrix J J R)) (b*a) ((X × B) ⊕ (Y × B)) := by
  have h₁ := (hp.repeatLeft X).right (∑ j, C j ⊗ₖ H.Q j)
  have h₂ := (ht.repeatLeft Y).left (∑ j, C j ⊗ₖ H.D j)
  refine (h₁.add h₂).congr (fun i => ?_)
  rw [H.list,mul_smul]

omit [DecidableEq I] in
theorem Cloud.shared_list (G : Cloud I u) (ht : IsNilpotent t) (C : I → Matrix X Y R) :
    Factored (fun i => C i ⊗ₖ (1 : Matrix G.A G.A R)) (t^(6*u))
      ((X × G.B) ⊕ (Y × G.B)) := by
  classical
  rw [show 6*u = 4*u+2*u by omega,pow_add]
  exact (G.selection ht).shared C (G.factored_P ht) (G.factored_T ht)

omit [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem Factored.support [Fintype B] {C : W → Matrix X Y R} (f : I → W)
    (h : Factored (fun i => C (f i)) a B) (hs : ∀ w, (∀ i, w ≠ f i) → C w = 0) :
    Factored C a B := by
  classical
  obtain ⟨p,q,r,h⟩ := h
  refine ⟨fun w z => if e : ∃ i, w = f i then p e.choose z else 0,q,r,fun w x y => ?_⟩
  by_cases e : ∃ i, w = f i
  · simp only [dite_eq_left e,←h]
    rw [←e.choose_spec]
  · simp [e,hs w (not_exists.mp e)]

omit [DecidableEq I] in
theorem Cloud.shared_support (G : Cloud I u) (ht : IsNilpotent t) (C : W → Matrix X Y R)
    (f : I → W) (hs : ∀ w, (∀ i, w ≠ f i) → C w = 0) :
    Factored (fun w => C w ⊗ₖ (1 : Matrix G.A G.A R)) (t^(6*u))
      ((X × G.B) ⊕ (Y × G.B)) := by
  apply Factored.support f (G.shared_list ht (fun i => C (f i)))
  intro w h
  rw [hs w h,zero_kronecker]

end CDComplexity.Cube
