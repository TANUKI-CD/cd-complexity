import OpenTanuki.Complexity.Construction
import OpenTanuki.Complexity.Taylor
import OpenTanuki.Bilinear

/-! The formal polynomials of a bilinear map have one block of variables for each input.
A decomposition of length `r` computes these polynomials with `r` multiplications. The
mixed components of the products in the quadratic span give at most two pure tensors per
multiplication. Consequently the multiplicative complexity `C` and tensor rank `R` satisfy
`C ≤ R ≤ 2 * C`. -/

namespace OpenTanuki

open Finset MvPolynomial

variable {R : Type*} [CommRing R] {m n k r : ℕ}

namespace Tensor

/-- The formal outputs of the bilinear map on two disjoint blocks of variables. -/
noncomputable def bilinearPolynomial (T : Tensor m n k R) : Fin k → MvPolynomial (Fin (m + n)) R :=
  Tensor.eval (fun i j o => C (T i j o) : Tensor m n k (MvPolynomial (Fin (m + n)) R))
    (fun i => X (Fin.castAdd n i)) (fun j => X (Fin.natAdd m j))

theorem bilinearPolynomial_eq_sum (T : Tensor m n k R) (o : Fin k) :
    T.bilinearPolynomial o = ∑ i, ∑ j,
      (T i j o • X (Fin.castAdd n i)) * X (Fin.natAdd m j) := by
  simp only [bilinearPolynomial, Tensor.eval, Algebra.smul_def, algebraMap_eq]

/-- Evaluating the formal outputs gives the tensor evaluation on the two input vectors. -/
theorem aeval_bilinearPolynomial {A : Type*} [CommRing A] [Algebra R A]
    (T : Tensor m n k R) (x : Vec m A) (y : Vec n A) (o : Fin k) :
    aeval (Fin.append x y) (T.bilinearPolynomial o) =
      Tensor.eval (fun i j o => algebraMap R A (T i j o)) x y o := by
  simp [bilinearPolynomial_eq_sum, Tensor.eval, Algebra.smul_def, algebraMap_eq]

/-- Each formal output of a bilinear map is homogeneous of degree two. -/
theorem bilinearPolynomial_isHomogeneous (T : Tensor m n k R) (o : Fin k) :
    (T.bilinearPolynomial o).IsHomogeneous 2 := by
  rw [bilinearPolynomial_eq_sum]
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  rw [Algebra.smul_def, algebraMap_eq]
  exact (isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X R _)

end Tensor

private noncomputable def pairExp {σ : Type*} (i j : σ) : σ →₀ ℕ :=
  Finsupp.single i 1 + Finsupp.single j 1

private theorem pairExp_eq_iff {σ : Type*} [DecidableEq σ] {i j u v : σ} (hij : i ≠ j) :
    pairExp u v = pairExp i j ↔ (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  constructor
  · intro h
    by_cases hu : u = i
    · subst u
      exact Or.inl ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel h)⟩
    · have hv : v = i := by
        by_contra hv
        have hi := congrArg (fun e : σ →₀ ℕ => e i) h
        simp [pairExp, Ne.symm hu, Ne.symm hv, hij] at hi
      subst v
      have he : pairExp i u = pairExp i j := (add_comm _ _).trans h
      exact Or.inr ⟨Finsupp.single_left_injective one_ne_zero (add_left_cancel he), rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

private theorem coeff_pairExp_product {σ : Type*} [DecidableEq σ]
    (a b : R) (u v i j : σ) (hij : i ≠ j) :
    ((a • X u) * (b • X v) : MvPolynomial σ R).coeff (pairExp i j) =
      (if u = i ∧ v = j then a * b else 0) + (if u = j ∧ v = i then a * b else 0) := by
  simp only [Algebra.smul_def, algebraMap_eq, C_mul_X_eq_monomial, monomial_mul_monomial,
    coeff_monomial]
  change (if pairExp u v = pairExp i j then a * b else 0) = _
  simp only [pairExp_eq_iff hij]
  by_cases h₁ : u = i ∧ v = j
  · rcases h₁ with ⟨rfl, rfl⟩
    simp [hij]
  · simp [h₁]

private theorem coeff_pairExp_linearProducts {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a b : σ → R) (i j : σ) (hij : i ≠ j) :
    ((∑ u, a u • X u) * ∑ v, b v • X v : MvPolynomial σ R).coeff (pairExp i j) =
      a i * b j + a j * b i := by
  simp only [Finset.sum_mul, Finset.mul_sum, coeff_sum, coeff_pairExp_product _ _ _ _ i j hij,
    Finset.sum_add_distrib, ite_and]
  simp

private theorem castAdd_ne_natAdd (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem natAdd_eq_iff {u v : Fin n} : Fin.natAdd m u = Fin.natAdd m v ↔ u = v :=
  ⟨fun h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)), congrArg (Fin.natAdd m)⟩

private theorem coeff_bilinearPolynomial (T : Tensor m n k R) (o : Fin k) (i : Fin m) (j : Fin n) :
    (T.bilinearPolynomial o).coeff (pairExp (Fin.castAdd n i) (Fin.natAdd m j)) = T i j o := by
  rw [Tensor.bilinearPolynomial_eq_sum]
  have h (u : Fin m) (v : Fin n) :
      ((T u v o • X (Fin.castAdd n u)) * X (Fin.natAdd m v)).coeff
        (pairExp (Fin.castAdd n i) (Fin.natAdd m j)) =
        if u = i ∧ v = j then T u v o else 0 := by
    have he := coeff_pairExp_product (T u v o) 1 (Fin.castAdd n u) (Fin.natAdd m v)
      (Fin.castAdd n i) (Fin.natAdd m j) (castAdd_ne_natAdd i j)
    simpa only [one_smul, mul_one, (Fin.castAdd_injective m n).eq_iff, natAdd_eq_iff,
      castAdd_ne_natAdd, false_and, ite_false, add_zero] using he
  simp_rw [coeff_sum, h, ite_and]
  simp

namespace StraightLine

/-- Each pure term of a decomposition gives one multiplication in a program for the bilinear map. -/
theorem computableWithin_of_decomposition {T : Tensor m n k R} (d : Decomposition T r) :
    ComputableWithin Costs.multiplicative T.bilinearPolynomial r := by
  let P : Program R (m + n) (m + n) := .input
  let a (t : Fin r) : MvPolynomial (Fin (m + n)) R := ∑ i, d.a t i • X (Fin.castAdd n i)
  let b (t : Fin r) : MvPolynomial (Fin (m + n)) R := ∑ j, d.b t j • X (Fin.natAdd m j)
  have ha (t : Fin r) : a t ∈ P.valueSpan := P.valueSpan.sum_mem fun i _ =>
    P.valueSpan.smul_mem _ (Submodule.subset_span ⟨Fin.castAdd n i, rfl⟩)
  have hb (t : Fin r) : b t ∈ P.valueSpan := P.valueSpan.sum_mem fun j _ =>
    P.valueSpan.smul_mem _ (Submodule.subset_span ⟨Fin.natAdd m j, rfl⟩)
  obtain ⟨l, Q, hc, -, hprod⟩ := Program.exists_products univ P a b (fun t _ => ha t) (fun t _ => hb t)
  have houtput (o : Fin k) : T.bilinearPolynomial o ∈ Q.valueSpan := by
    have he : T.bilinearPolynomial o = ∑ t, d.c t o • (a t * b t) := by
      unfold Tensor.bilinearPolynomial
      rw [(d.map C).eval_eq]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [dot, Decomposition.map, a, b, Algebra.smul_def, algebraMap_eq]
      exact mul_comm _ _
    rw [he]
    exact Q.valueSpan.sum_mem fun t ht => Q.valueSpan.smul_mem _ (hprod t ht)
  obtain ⟨l', S, outs, hS, hcomp⟩ := Q.exists_append_outputs T.bilinearPolynomial houtput
  refine ⟨l', Q.append S, outs, hcomp, ?_⟩
  rw [Program.cost_append, hS, Nat.add_zero]
  simpa only [P, Program.cost, Finset.card_univ, Fintype.card_fin, Nat.zero_add] using hc

/-- The multiplicative complexity of a bilinear map is at most its tensor rank. -/
theorem multiplicativeComplexity_bilinearPolynomial_le (T : Tensor m n k R) :
    multiplicativeComplexity T.bilinearPolynomial ≤ tensorRank T := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  have h := computableWithin_of_decomposition d
  exact (complexity_le_iff ⟨tensorRank T, h⟩).mpr h

/-- A program computing a bilinear map gives a tensor decomposition of length at most twice
its multiplicative cost. -/
theorem tensorRank_le_twice_cost_of_computes {T : Tensor m n k R} {l : ℕ}
    {P : Program R (m + n) l} {outs : Fin k → Fin l} (hP : P.Computes outs T.bilinearPolynomial) :
    tensorRank T ≤ 2 * P.cost Costs.multiplicative := by
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  let c := P.cost Costs.multiplicative
  have hlinear (p : MvPolynomial (Fin (m + n)) R) (hp : p.IsHomogeneous 1) :
      ∃ f : Fin (m + n) → R, ∑ i, f i • X i = p := by
    apply (Submodule.mem_span_range_iff_exists_fun R).mp
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  choose a' ha' using fun t => hlinear (a t) (ha t)
  choose b' hb' using fun t => hlinear (b t) (hb t)
  have houtput (o : Fin k) : T.bilinearPolynomial o ∈ Submodule.span R (Set.range (fun t => a t * b t)) := by
    have h := hspan (outs o)
    rwa [hP o, homogeneousComponent_eq_self (T.bilinearPolynomial_isHomogeneous o)] at h
  choose d hd using fun o => (Submodule.mem_span_range_iff_exists_fun R).mp (houtput o)
  rw [two_mul]
  apply tensorRank_le
  refine ⟨Fin.append (fun t i => a' t (Fin.castAdd n i)) (fun t i => b' t (Fin.castAdd n i)),
    Fin.append (fun t j => b' t (Fin.natAdd m j)) (fun t j => a' t (Fin.natAdd m j)),
    Fin.append (fun t o => d o t) (fun t o => d o t), fun i j o => ?_⟩
  let exp := pairExp (Fin.castAdd n i) (Fin.natAdd m j)
  have hp (t : Fin c) : (a t * b t).coeff exp =
      a' t (Fin.castAdd n i) * b' t (Fin.natAdd m j) +
        a' t (Fin.natAdd m j) * b' t (Fin.castAdd n i) := by
    rw [← ha' t, ← hb' t]
    exact coeff_pairExp_linearProducts _ _ _ _ (castAdd_ne_natAdd i j)
  have he := congrArg (fun p : MvPolynomial (Fin (m + n)) R => p.coeff exp) (hd o)
  simp only [coeff_sum, coeff_smul, hp, smul_eq_mul] at he
  rw [show (T.bilinearPolynomial o).coeff exp = T i j o from coeff_bilinearPolynomial T o i j] at he
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib]
  refine he.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
  ring

/-- Tensor rank is at most twice the multiplicative complexity of the formal bilinear map. -/
theorem tensorRank_le_twice_multiplicativeComplexity (T : Tensor m n k R) :
    tensorRank T ≤ 2 * multiplicativeComplexity T.bilinearPolynomial := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  have h := computableWithin_of_decomposition d
  obtain ⟨l, P, outs, hP, hcost⟩ :=
    (complexity_le_iff ⟨tensorRank T, h⟩).mp (by rfl :
      complexity Costs.multiplicative T.bilinearPolynomial ≤ multiplicativeComplexity T.bilinearPolynomial)
  exact (tensorRank_le_twice_cost_of_computes hP).trans (Nat.mul_le_mul_left 2 hcost)

/-- In any bases of its input and output modules, the multiplicative complexity of a bilinear
map lies between half its bilinear rank and its bilinear rank. -/
theorem multiplicativeComplexity_bilinearRank_bounds [StrongRankCondition R]
    {M N P : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]
    (bM : Module.Basis (Fin m) R M) (bN : Module.Basis (Fin n) R N) (bP : Module.Basis (Fin k) R P)
    (f : M →ₗ[R] N →ₗ[R] P) :
    let T := bilinearTensor bM bN bP f
    let C := multiplicativeComplexity T.bilinearPolynomial
    C ≤ bilinearRank f ∧ bilinearRank f ≤ 2 * C := by
  dsimp only
  rw [bilinearRank_eq bM bN bP]
  exact ⟨multiplicativeComplexity_bilinearPolynomial_le _, tensorRank_le_twice_multiplicativeComplexity _⟩

end StraightLine

end OpenTanuki
