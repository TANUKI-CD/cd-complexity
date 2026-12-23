module

public import OctonionRank.RankTwenty.RouteConclusion

@[expose] public section

/-!
# Lower bound for the split octonion multiplication tensor

We rule out a list of nineteen simple tensors over the algebraic closure,
including lists with repeated or zero terms. Extension of scalars then
gives the stated inequality over the original field.
-/

namespace OctonionRank
open RankTwenty

variable {F : Type*} [Field F]

/-- The cyclic trilinear form of split octonion multiplication admits
no nineteen-term law over an algebraically closed field of characteristic
different from two. -/
theorem RankTwenty.no_nineteen [IsAlgClosed F] (h₂ : (2 : F) ≠ 0)
    (a b c : Factors F) : ¬ Law a b c :=
  fun hl => Hilbert.Triality.Tower.dense_exclusion h₂ hl (hl.dense h₂)

/-- The split octonion multiplication tensor has rank at least twenty
over every field in which two is nonzero. -/
theorem zorn_rank_ge_twenty (h₂ : (2 : F) ≠ 0) :
    20 ≤ tensorRank (zornTensor : Tensor 8 8 8 F) :=
  rank_twenty_of_exclusion h₂ fun h => no_nineteen h

/-- The same bound with the characteristic hypothesis stated directly. -/
theorem zorn_rank_ge_twenty_of_char_ne_two (h : ringChar F ≠ 2) :
    20 ≤ tensorRank (zornTensor : Tensor 8 8 8 F) :=
  zorn_rank_ge_twenty (Ring.two_ne_zero h)

/-- An explicit list of rank-one terms for the Zorn tensor has length at least twenty. -/
theorem zorn_decomposition_length (h : ringChar F ≠ 2) {r : ℕ}
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) : 20 ≤ r :=
  (zorn_rank_ge_twenty_of_char_ne_two h).trans (tensorRank_le d)

/-- The lower bound in terms of the multiplication formula alone. All
three arrays can be arbitrary, including repetitions and zero rows. -/
theorem zorn_multiplication_length (h : ringChar F ≠ 2) {r : ℕ}
    (a b c : Fin r → Vec 8 F)
    (law : ∀ x y, zorn x y = fun o => ∑ t, dot (a t) x * dot (b t) y * c t o) :
    20 ≤ r :=
  zorn_decomposition_length h (Decomposition.ofEval a b c fun x y =>
    (eval_zornTensor x y).trans (law x y))

/-- No list of exactly nineteen terms represents the product. -/
theorem zorn_no_nineteen (h : ringChar F ≠ 2) :
    ¬ HasDecomposition (zornTensor : Tensor 8 8 8 F) 19 := by
  rintro ⟨d⟩
  exact (by decide : ¬ 20 ≤ 19) (zorn_decomposition_length h d)

variable {ι : Type*} [Fintype ι]

/-- The lower bound with arbitrary linear forms and an arbitrary finite
index type. -/
theorem zorn_linear_algorithm_length (h : ringChar F ≠ 2)
    (a b : ι → Module.Dual F (Vec 8 F)) (c : ι → Vec 8 F)
    (alg : ∀ x y, zorn x y = ∑ i, (a i x * b i y) • c i) :
    20 ≤ Fintype.card ι := by
  let e := Fintype.equivFin ι
  let coeff (v : ι → Module.Dual F (Vec 8 F)) (i : Fin (Fintype.card ι))
      (j : Fin 8) := v (e.symm i) (Pi.single j 1)
  refine zorn_multiplication_length h (coeff a) (coeff b) (fun i => c (e.symm i)) ?_
  intro x y
  rw [alg]
  funext o
  rw [Finset.sum_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  rw [linear_apply_eq_dot (a i) x, linear_apply_eq_dot (b i) y]

/-- The same lower bound on any space with a multiplication carried by a
linear isomorphism to the split octonion product, in arbitrary coordinates. -/
theorem split_octonion_algorithm_length {A : Type*} [AddCommGroup A] [Module F A] [Mul A]
    (h : ringChar F ≠ 2) (e : A ≃ₗ[F] Vec 8 F)
    (mult : ∀ x y : A, e (x*y) = zorn (e x) (e y))
    (a b : ι → Module.Dual F A) (c : ι → A)
    (alg : ∀ x y, x*y = ∑ i, (a i x * b i y) • c i) :
    20 ≤ Fintype.card ι := by
  refine zorn_linear_algorithm_length h (fun i => (a i).comp e.symm.toLinearMap)
    (fun i => (b i).comp e.symm.toLinearMap) (fun i => e (c i)) ?_
  intro x y
  have hh := mult (e.symm x) (e.symm y)
  rw [alg, map_sum, e.apply_symm_apply, e.apply_symm_apply] at hh
  simpa only [map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe] using hh.symm

end OctonionRank
