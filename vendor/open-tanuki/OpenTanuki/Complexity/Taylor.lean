import OpenTanuki.Complexity.StraightLine
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! The homogeneous parts of straight-line program values. The quadratic part of each value
lies in the span of products of linear forms, with one such product for each multiplication. -/

namespace OpenTanuki.StraightLine

open Finset MvPolynomial

variable {F σ : Type*} [CommRing F]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The homogeneous component of a product is the convolution of its homogeneous components. -/
theorem homogeneousComponent_mul (p q : MvPolynomial σ F) (d : ℕ) :
    homogeneousComponent d (p * q) =
      ∑ ij ∈ antidiagonal d, homogeneousComponent ij.1 p * homogeneousComponent ij.2 q := by
  classical
  let A := homogeneousSubmodule σ F
  have h := DirectSum.coe_mul_apply_eq_sum_antidiagonal (A := A)
    (DirectSum.decompose A p) (DirectSum.decompose A q) d
  rw [← DirectSum.decompose_mul] at h
  change (decomposition.decompose' (p * q) d : MvPolynomial σ F) =
    ∑ ij ∈ antidiagonal d, (decomposition.decompose' p ij.1 : MvPolynomial σ F) *
      (decomposition.decompose' q ij.2 : MvPolynomial σ F) at h
  simpa only [decomposition.decompose'_apply] using h

/-- The quadratic component of a product is a linear combination of the old quadratic
components and the product of the linear components. -/
theorem homogeneousComponent_two_mul (p q : MvPolynomial σ F) :
    homogeneousComponent 2 (p * q) =
      p.coeff 0 • homogeneousComponent 2 q + q.coeff 0 • homogeneousComponent 2 p +
        homogeneousComponent 1 p * homogeneousComponent 1 q := by
  rw [homogeneousComponent_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => homogeneousComponent i p * homogeneousComponent j q) 2]
  norm_num [Finset.sum_range_succ, homogeneousComponent_zero, Algebra.smul_def, algebraMap_eq]
  ring

/-- The linear component of a polynomial lies in the span of the variables. -/
theorem homogeneousComponent_one_mem_span_X (p : MvPolynomial σ F) :
    homogeneousComponent 1 p ∈ Submodule.span F (Set.range X) := by
  rw [← homogeneousSubmodule_one_eq_span_X]
  exact homogeneousComponent_mem _ _

namespace Program

variable {n m : ℕ}

private theorem step_quadratic_mem (P : Program F n m) (ins : Instr F m)
    {V : Submodule F (MvPolynomial (Fin n) F)}
    (hold : ∀ i, homogeneousComponent 2 (P.run X i) ∈ V)
    (hnew : homogeneousComponent 2 (ins.eval (P.run X)) ∈ V) :
    ∀ i, homogeneousComponent 2 ((P.step ins).run X i) ∈ V := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [run, Fin.snoc_last] using hnew
  · simpa only [run, Fin.snoc_castSucc] using hold j

/-- One product of linear forms per multiplication suffices to span the quadratic components
of all the program's values. -/
theorem exists_quadraticProducts (P : Program F n m) :
    ∃ a b : Fin (P.cost Costs.multiplicative) → MvPolynomial (Fin n) F,
      (∀ t, (a t).IsHomogeneous 1) ∧ (∀ t, (b t).IsHomogeneous 1) ∧
      ∀ i, homogeneousComponent 2 (P.run X i) ∈
        Submodule.span F (Set.range (fun t => a t * b t)) := by
  induction P with
  | input =>
    refine ⟨Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun i => ?_⟩
    simp [run, homogeneousComponent_of_mem (isHomogeneous_X F i)]
  | @step m P ins ih =>
    obtain ⟨a, b, ha, hb, hv⟩ := ih
    let V := Submodule.span F (Set.range (fun t => a t * b t))
    cases ins with
    | const c =>
      refine ⟨a, b, ha, hb, step_quadratic_mem P (.const c) hv ?_⟩
      change homogeneousComponent 2 (C c : MvPolynomial (Fin n) F) ∈ V
      have hc : (C c : MvPolynomial (Fin n) F).IsHomogeneous 0 := isHomogeneous_C (Fin n) c
      rw [homogeneousComponent_of_mem hc, ite_eq_right (by decide : 2 ≠ 0)]
      exact V.zero_mem
    | add i j =>
      refine ⟨a, b, ha, hb, step_quadratic_mem P (.add i j) hv ?_⟩
      change homogeneousComponent 2 (P.run X i + P.run X j) ∈ V
      rw [map_add]
      exact V.add_mem (hv i) (hv j)
    | sub i j =>
      refine ⟨a, b, ha, hb, step_quadratic_mem P (.sub i j) hv ?_⟩
      change homogeneousComponent 2 (P.run X i - P.run X j) ∈ V
      rw [map_sub]
      exact V.sub_mem (hv i) (hv j)
    | smul c i =>
      refine ⟨a, b, ha, hb, step_quadratic_mem P (.smul c i) hv ?_⟩
      change homogeneousComponent 2 (c • P.run X i) ∈ V
      rw [LinearMap.map_smul]
      exact V.smul_mem c (hv i)
    | mul i j =>
      let p : MvPolynomial (Fin n) F := P.run X i
      let q : MvPolynomial (Fin n) F := P.run X j
      let a' : Fin (P.cost Costs.multiplicative + 1) → MvPolynomial (Fin n) F :=
        Fin.snoc a (homogeneousComponent 1 p)
      let b' : Fin (P.cost Costs.multiplicative + 1) → MvPolynomial (Fin n) F :=
        Fin.snoc b (homogeneousComponent 1 q)
      let V' := Submodule.span F (Set.range (fun t => a' t * b' t))
      have hle : V ≤ V' := Submodule.span_mono (fun _ ⟨t, ht⟩ =>
        ⟨Fin.castSucc t, by simpa only [a', b', Fin.snoc_castSucc] using ht⟩)
      have hprod : homogeneousComponent 1 p * homogeneousComponent 1 q ∈ V' :=
        Submodule.subset_span ⟨Fin.last _, by simp only [a', b', Fin.snoc_last]⟩
      refine ⟨a', b', ?_, ?_, step_quadratic_mem P (.mul i j) (fun t => hle (hv t)) ?_⟩
      · intro t
        refine Fin.lastCases ?_ (fun u => ?_) t
        · simpa only [a', Fin.snoc_last] using homogeneousComponent_isHomogeneous (n := 1) (φ := p)
        · simpa only [a', Fin.snoc_castSucc] using ha u
      · intro t
        refine Fin.lastCases ?_ (fun u => ?_) t
        · simpa only [b', Fin.snoc_last] using homogeneousComponent_isHomogeneous (n := 1) (φ := q)
        · simpa only [b', Fin.snoc_castSucc] using hb u
      · change homogeneousComponent 2 (p * q) ∈ V'
        rw [homogeneousComponent_two_mul]
        exact V'.add_mem (V'.add_mem (V'.smul_mem _ (hle (hv j))) (V'.smul_mem _ (hle (hv i)))) hprod

end Program

end OpenTanuki.StraightLine
