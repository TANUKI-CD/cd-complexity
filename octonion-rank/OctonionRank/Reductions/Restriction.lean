module

public import OctonionRank.Core
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace OctonionRank

open scoped BigOperators

variable {R : Type*} [CommRing R] {m n k p r : ℕ} {T : Tensor m n k R}

/-- The columns of W are the vectors parameterizing the restricted first input. -/
def restrictTensor (T : Tensor m n k R) (W : Fin m → Fin p → R) : Tensor p n k R :=
  fun i j o => ∑ u, T u j o * W u i

theorem eval_restrictTensor (T : Tensor m n k R) (W : Matrix (Fin m) (Fin p) R)
    (x : Vec p R) (y : Vec n R) :
    eval (restrictTensor T W) x y = eval T (W.mulVec x) y := by
  funext o
  simp only [eval, restrictTensor, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

def Decomposition.restrict (d : Decomposition T r) (W : Fin m → Fin p → R) :
    Decomposition (restrictTensor T W) r where
  a t i := ∑ u, d.a t u * W u i
  b := d.b
  c := d.c
  coefficients i j o := by
    simp only [restrictTensor, d.coefficients, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    ring

theorem tensorRank_restrict_le (T : Tensor m n k R) (W : Fin m → Fin p → R) :
    tensorRank (restrictTensor T W) ≤ tensorRank T := by
  obtain ⟨d⟩ := rank_hasDecomposition T
  exact tensorRank_le (d.restrict W)

theorem restrictTensor_mul {q : ℕ} (T : Tensor m n k R)
    (W : Matrix (Fin m) (Fin p) R) (A : Matrix (Fin p) (Fin q) R) :
    restrictTensor (restrictTensor T W) A = restrictTensor T (W * A) := by
  funext i j o
  rw [← eval_basis (restrictTensor (restrictTensor T W) A),
    eval_restrictTensor, eval_restrictTensor, Matrix.mulVec_mulVec,
    ← eval_restrictTensor, eval_basis]

theorem tensorRank_restrict_le_of_range_le {q : ℕ} (T : Tensor m n k R)
    (W : Matrix (Fin m) (Fin p) R) (V : Matrix (Fin m) (Fin q) R)
    (h : LinearMap.range V.mulVecLin ≤ LinearMap.range W.mulVecLin) :
    tensorRank (restrictTensor T V) ≤ tensorRank (restrictTensor T W) := by
  classical
  have hCol (j : Fin q) : ∃ x : Vec p R, W.mulVec x = V.col j := by
    apply h
    refine ⟨Pi.single j 1, ?_⟩
    exact Matrix.mulVec_single_one V j
  choose x hx using hCol
  let A : Matrix (Fin p) (Fin q) R := fun i j => x j i
  have hProd : W * A = V := by
    ext i j
    exact congrFun (hx j) i
  have hT : restrictTensor (restrictTensor T W) A = restrictTensor T V :=
    (restrictTensor_mul T W A).trans (congrArg (restrictTensor T) hProd)
  rw [← hT]
  exact tensorRank_restrict_le _ _

/-- Delete zero first factors, counting positions rather than their span dimension. -/
noncomputable def Decomposition.retain (d : Decomposition T r) (S : Finset (Fin r))
    (hzero : ∀ t, t ∉ S → ∀ i, d.a t i = 0) : Decomposition T S.card where
  a s := d.a (S.equivFin.symm s)
  b s := d.b (S.equivFin.symm s)
  c s := d.c (S.equivFin.symm s)
  coefficients i j o := by
    rw [← Equiv.sum_comp S.equivFin]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_coe_sort S (fun t : Fin r => d.a t i * d.b t j * d.c t o)]
    rw [d.coefficients]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro t _ ht
    simp [hzero t ht i]

noncomputable def killedTerms (d : Decomposition T r) (W : Fin m → Fin p → R) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun t => ∀ i, (d.restrict W).a t i = 0)

/-- Inventory unit 2: restriction kills every annihilated position, with multiplicity. -/
theorem restriction_kills_terms (d : Decomposition T r) (W : Fin m → Fin p → R) :
    tensorRank (restrictTensor T W) ≤ r - (killedTerms d W).card := by
  classical
  let S := Finset.univ \ killedTerms d W
  have hz : ∀ t, t ∉ S → ∀ i, (d.restrict W).a t i = 0 := by
    intro t ht
    have hk : t ∈ killedTerms d W := by simpa [S] using ht
    simpa [killedTerms] using hk
  have h := tensorRank_le ((d.restrict W).retain S hz)
  simpa [S, Finset.card_sdiff, Finset.subset_univ] using h

/-- The coordinate vector of a first factor defines its ordinary linear functional. -/
def dotLinear (a : Vec m R) : Module.Dual R (Vec m R) where
  toFun := dot a
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' s x := by
    simp [dot, mul_left_comm, ← Finset.mul_sum]

noncomputable def firstFactorTerms (d : Decomposition T r)
    (C : Submodule R (Module.Dual R (Vec m R))) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun t => dotLinear (d.a t) ∈ C)

/-- Every linear functional is represented by its coefficients on the coordinate basis. -/
theorem linear_apply_eq_dot (f : Module.Dual R (Vec m R)) (x : Vec m R) :
    f x = dot (fun i => f (Pi.single i 1)) x := by
  have hx : (∑ i, x i • (Pi.single i 1 : Vec m R)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  rw [← hx, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [hx]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Composition with a linear second-input map and a linear output map
cannot increase ordinary tensor rank. -/
theorem tensorRank_le_of_second_output_change {p q : ℕ}
    (T : Tensor m n k R) (U : Tensor m p q R)
    (β : Vec n R →ₗ[R] Vec p R) (γ : Vec q R →ₗ[R] Vec k R)
    (h : ∀ x y, eval T x y = γ (eval U x (β y))) : tensorRank T ≤ tensorRank U := by
  obtain ⟨d⟩ := rank_hasDecomposition U
  let b (i : Fin (tensorRank U)) := (dotLinear (d.b i)).comp β
  refine tensorRank_le (Decomposition.ofEval d.a
    (fun i j => b i (Pi.single j 1)) (fun i => γ (d.c i)) ?_)
  intro x y
  rw [h x y, d.eval_eq]
  have hsum : (fun o => ∑ i, dot (d.a i) x * dot (d.b i) (β y) * d.c i o) =
      ∑ i, (dot (d.a i) x * dot (d.b i) (β y)) • d.c i := by
    funext o
    simp [Finset.sum_apply]
  rw [hsum, map_sum]
  simp only [map_smul]
  funext o
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  have hb := linear_apply_eq_dot (b i) y
  change dot (d.b i) (β y) = dot (fun j => b i (Pi.single j 1)) y at hb
  rw [hb]

section Field

variable {F : Type*} [Field F]

/-- Double annihilators identify precisely which first factors restriction kills. -/
theorem vanishes_on_columns_iff_mem (a : Vec m F)
    (C : Submodule F (Module.Dual F (Vec m F))) (W : Matrix (Fin m) (Fin p) F)
    (hW : LinearMap.range W.mulVecLin = C.dualCoannihilator) :
    (∀ i, dot a (fun u => W u i) = 0) ↔ dotLinear a ∈ C := by
  have hdouble : C.dualCoannihilator.dualAnnihilator = C :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rw [← hdouble, Submodule.mem_dualAnnihilator]
  constructor
  · intro hz x hx
    rw [← hW] at hx
    obtain ⟨v, rfl⟩ := hx
    change dotLinear a (W.mulVec v) = 0
    rw [Matrix.mulVec_eq_sum]
    simp only [op_smul_eq_smul, map_sum, map_smul]
    change (∑ i, v i * dot a (fun u => W u i)) = 0
    simp only [hz, mul_zero, Finset.sum_const_zero]
  · intro hz i
    apply hz
    rw [← hW]
    refine ⟨Pi.single i 1, ?_⟩
    funext u
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

/-- Inventory unit 2 in the paper's constraint-subspace notation. -/
theorem restriction_subspace_bound {T : Tensor m n k F} (d : Decomposition T r)
    (C : Submodule F (Module.Dual F (Vec m F))) (W : Matrix (Fin m) (Fin p) F)
    (hW : LinearMap.range W.mulVecLin = C.dualCoannihilator) :
    tensorRank (restrictTensor T W) ≤
      r - (firstFactorTerms d C).card := by
  classical
  have hk : killedTerms d W = firstFactorTerms d C := by
    ext t
    simp only [killedTerms, firstFactorTerms, Finset.mem_filter, Finset.mem_univ, true_and]
    exact vanishes_on_columns_iff_mem (d.a t) C W hW
  simpa only [hk] using restriction_kills_terms d W

end Field

end OctonionRank
