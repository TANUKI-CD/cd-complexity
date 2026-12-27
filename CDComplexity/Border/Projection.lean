import CDComplexity.Border.Formal

/-!
# Projection of a Laurent decomposition over a quadratic algebra

The three-product formula applies to entire Laurent series. Therefore
three summands suffice per term when descending the mirror bound.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Border MachineProofs.LoopAlgebras

namespace Border
variable {R : Type*} [CommRing R]

def assemble (a b : LaurentSeries R) : LaurentSeries (Quad R) :=
  changeRing (algebraMap R (Quad R)) a +
    seriesC loopCoefficientRoot * changeRing (algebraMap R (Quad R)) b

theorem assemble_coeff (a b : LaurentSeries R) (i : ℤ) :
    (assemble a b).coeff i =
      algebraMap R (Quad R) (a.coeff i) + loopCoefficientRoot * algebraMap R (Quad R) (b.coeff i) := by
  rw [assemble, HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rfl

theorem assemble_parts (x : LaurentSeries (Quad R)) :
    assemble (realSeries x) (imSeries x) = x := by
  ext i <;> rw [assemble_coeff] <;> simp [loopCoefficientRoot, QuadraticAlgebra.omega] <;> rfl

theorem real_assemble (a b : LaurentSeries R) : realSeries (assemble a b) = a := by
  ext i
  change ((assemble a b).coeff i).re = _
  rw [assemble_coeff]
  simp [loopCoefficientRoot, QuadraticAlgebra.omega]

theorem assemble_mul (a b c d : LaurentSeries R) :
    assemble a b * assemble c d = assemble (a*c - b*d) (a*d+b*c) := by
  have hroot : (seriesC loopCoefficientRoot : LaurentSeries (Quad R))^2 = -1 := by
    rw [← map_pow, root_sq, map_neg, map_one]
  simp only [assemble, map_add, map_sub, map_mul]
  linear_combination
    changeRing (algebraMap R (Quad R)) b * changeRing (algebraMap R (Quad R)) d * hroot

def project : LaurentSeries (Quad R) →+ LaurentSeries R where
  toFun := realSeries
  map_add' _ _ := HahnSeries.map_add loopCoefficientReal.toAddMonoidHom
  map_zero' := HahnSeries.map_zero loopCoefficientReal.toAddMonoidHom.toZeroHom

theorem project_mul_three (x y z : LaurentSeries (Quad R)) :
    project (x*y*z) =
      realSeries x * realSeries y * (realSeries z + imSeries z) +
      imSeries x * imSeries y * (imSeries z - realSeries z) -
      (realSeries x + imSeries x) * (realSeries y + imSeries y) * imSeries z := by
  change realSeries (x*y*z) = _
  conv_lhs => rw [← assemble_parts x, ← assemble_parts y, ← assemble_parts z,
    assemble_mul, assemble_mul, real_assemble]
  ring

end Border

variable {R I J K : Type*} [CommRing R] {r : ℕ}

theorem FormalLE.descend {T : I → J → K → R}
    (h : FormalLE (fun i j k => algebraMap R (Quad R) (T i j k)) r) :
    FormalLE T (3*r) := by
  obtain ⟨a,b,c,h⟩ := h
  rw [← show Fintype.card (Fin r × Fin 3) = 3*r by simp [mul_comm]]
  let A (l : Fin r) (i : I) := ![realSeries (a l i), imSeries (a l i),
    realSeries (a l i) + imSeries (a l i)]
  let B (l : Fin r) (j : J) := ![realSeries (b l j), imSeries (b l j),
    realSeries (b l j) + imSeries (b l j)]
  let C (l : Fin r) (k : K) := ![realSeries (c l k) + imSeries (c l k),
    imSeries (c l k) - realSeries (c l k), -imSeries (c l k)]
  refine FormalLE.of_sum (fun l i => A l.1 i l.2) (fun l j => B l.1 j l.2)
    (fun l k => C l.1 k l.2) ?_
  intro i j k
  have he : Lead 0 (project (∑ l, a l i * b l j * c l k)) (T i j k) := (h i j k).real
  rw [map_sum] at he
  rw [Fintype.sum_prod_type]
  convert he using 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [project_mul_three]
  simp [A, B, C, Fin.sum_univ_succ]
  ring

end CDComplexity
