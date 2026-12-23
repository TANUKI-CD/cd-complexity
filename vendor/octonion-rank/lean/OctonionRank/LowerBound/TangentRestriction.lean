module

public import OctonionRank.Autotopy
public import OctonionRank.LowerBound.NilpotentPencil
public import OctonionRank.Reductions.Restriction
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

namespace OctonionRank

open Module

variable {F : Type*} [Field F]

theorem zorn_normalized_tangent_square_zero {u p : Vec 8 F}
    (hNorm : zornNorm p = 0) (hPolar : zornPolar u p = 0) (c : F) :
    let N := c • (zornLeft (zornConjugate u)).comp (zornLeft p)
    ∀ x, N (N x) = 0 := by
  intro N x
  have hp := zorn_polarized_composition u p x
  have hz := congrArg (zorn p) hp
  change zorn p (zorn (zornConjugate u) (zorn p x) + zorn (zornConjugate p) (zorn u x)) =
    zorn p (zornPolar u p • x) at hz
  simp only [zorn_add_right, zorn_left_conjugate, hNorm, hPolar, zero_smul,
    zorn_zero_right, add_zero] at hz
  change c • zorn (zornConjugate u) (zorn p (c • zorn (zornConjugate u) (zorn p x))) = 0
  simp only [zorn_smul_right, hz, zorn_zero_right, smul_zero]

def zornTangentColumns (u p : Vec 8 F) : Matrix (Fin 8) (Fin 2) F :=
  fun i j => ![u i, p i] j

theorem zorn_tangent_pair_restriction_lower {u p : Vec 8 F}
    (hu : zornNorm u ≠ 0) (hp : p ≠ 0) (hNorm : zornNorm p = 0) (hPolar : zornPolar u p = 0) :
    12 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) (zornTangentColumns u p)) := by
  let T := restrictTensor (zornTensor : Tensor 8 8 8 F) (zornTangentColumns u p)
  obtain ⟨d⟩ := rank_hasDecomposition T
  let e := (zornLeftEquiv u hu).symm
  let N := e.toLinearMap.comp (zornLeft p)
  have hRank : finrank F N.range = 4 := by
    change finrank F (LinearMap.range (e.toLinearMap.comp (zornLeft p))) = 4
    rw [LinearMap.range_comp]
    exact ((Submodule.equivMapOfInjective e.toLinearMap e.injective
      (LinearMap.range (zornLeft p))).finrank_eq).symm.trans (zornLeft_four_at_null hp hNorm)
  have hIncl : N.range ≤ N.ker := by
    rintro _ ⟨x, rfl⟩
    exact zorn_normalized_tangent_square_zero hNorm hPolar _ x
  have hDim : finrank F (Vec 8 F) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hKer : N.ker = N.range := by
    have h := N.finrank_range_add_finrank_ker
    exact (Submodule.eq_of_le_of_finrank_le hIncl (by omega)).symm
  have ha (j : Fin 2) (y : Vec 8 F) :
      e (zorn ((zornTangentColumns u p).col j) y) =
        ∑ i, (d.a i j * dot (d.b i) y) • e (d.c i) := by
    have he := d.eval_eq (Pi.single j 1) y
    change eval (restrictTensor zornTensor (zornTangentColumns u p)) (Pi.single j 1) y = _ at he
    rw [eval_restrictTensor, Matrix.mulVec_single_one, eval_zornTensor] at he
    rw [he]
    have hdot (a : Vec 2 F) : dot a (Pi.single j 1) = a j := by
      classical
      simp [dot, Pi.single_apply, mul_ite]
    simp only [hdot]
    have hf : (fun o => ∑ i, d.a i j * dot (d.b i) y * d.c i o) =
        ∑ i, (d.a i j * dot (d.b i) y) • d.c i := by
      funext o
      simp [Finset.sum_apply]
    rw [hf, map_sum]
    simp only [map_smul]
  have hI (x : Vec 8 F) : x = ∑ i, (d.a i 0 * dot (d.b i) x) • e (d.c i) := by
    have h := ha 0 x
    change e ((zornLeftEquiv u hu) x) = _ at h
    rwa [LinearEquiv.symm_apply_apply] at h
  have hN (x : Vec 8 F) : N x = ∑ i, (d.a i 1 * dot (d.b i) x) • e (d.c i) := ha 1 x
  change 12 ≤ tensorRank T
  exact nilpotentPencil_length N 4 hDim hRank hKer (fun i => d.a i 0) (fun i => d.a i 1)
    (fun i => dotLinear (d.b i)) (fun i => e (d.c i)) hI hN

theorem zorn_exists_null_of_finrank_ge_two [IsAlgClosed F]
    (W : Submodule F (Vec 8 F)) (hW : 2 ≤ finrank F W) :
    ∃ x ∈ W, x ≠ 0 ∧ zornNorm x = 0 := by
  have hNe : W ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hW
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNe
  by_cases hNorm : zornNorm x = 0
  · exact ⟨x, hx, hx0, hNorm⟩
  · have hnIncl : ¬ W ≤ Submodule.span F {x} := by
      intro h
      have hh := Submodule.finrank_mono h
      rw [finrank_span_singleton hx0] at hh
      omega
    obtain ⟨y, hy, hySpan⟩ := IsConcreteLE.not_le_iff_exists.mp hnIncl
    let p : Polynomial F := Polynomial.C (zornNorm y) +
      Polynomial.C (zornPolar y x) * Polynomial.X +
      Polynomial.C (zornNorm x) * Polynomial.X ^ 2
    have hcoeff : p.coeff 2 = zornNorm x := by
      simp [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hp : p.degree ≠ 0 := by
      intro hd
      have hz : p.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by rw [hd]; decide)
      exact hNorm (hcoeff.symm.trans hz)
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hp
    refine ⟨y + t • x, W.add_mem hy (W.smul_mem t hx), ?_, ?_⟩
    · intro hz
      apply hySpan
      have hyx : y = (-t) • x := by simpa [neg_smul] using eq_neg_of_add_eq_zero_left hz
      rw [hyx]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    · have ht' : zornNorm y + zornPolar y x * t + zornNorm x * t ^ 2 = 0 := by
        simpa [Polynomial.IsRoot, p] using ht
      rw [zornNorm_add, zornNorm_smul, zornPolar_smul_right]
      simpa only [add_right_comm (zornNorm y), mul_comm (zornNorm x), mul_comm (zornPolar y x)] using ht'

/-- Every restriction of dimension at least three containing an anisotropic
input has an embedded tangent pencil. -/
theorem zorn_nonnull_three_restriction_lower [IsAlgClosed F] {n : ℕ}
    (W : Matrix (Fin 8) (Fin n) F) (hDim : 3 ≤ finrank F (LinearMap.range W.mulVecLin))
    (u : Vec 8 F) (hu : u ∈ LinearMap.range W.mulVecLin) (huq : zornNorm u ≠ 0) :
    12 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) W) := by
  let U := LinearMap.range W.mulVecLin
  let K := (zornPolarForm u).ker
  have hK := (zornPolarForm u).finrank_range_add_finrank_ker
  have hRange := Submodule.finrank_le (LinearMap.range (zornPolarForm u))
  rw [Module.finrank_self] at hRange
  have hAmbient : finrank F (Vec 8 F) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hAmbient] at hK
  have hInf := Submodule.finrank_sup_add_finrank_inf_eq U K
  have hSup := Submodule.finrank_le (U ⊔ K)
  rw [hAmbient] at hSup
  change 3 ≤ finrank F U at hDim
  have hKDim : 2 ≤ finrank F (U ⊓ K : Submodule F (Vec 8 F)) := by
    change finrank F (LinearMap.range (zornPolarForm u)) + finrank F K = 8 at hK
    have hk : 7 ≤ finrank F K := by omega
    have hsum := (Nat.add_le_add hDim hk).trans_eq hInf.symm
    exact Nat.le_of_add_le_add_left <| hsum.trans (Nat.add_le_add_right hSup _)
  obtain ⟨p, hp, hp0, hpq⟩ := zorn_exists_null_of_finrank_ge_two (U ⊓ K) hKDim
  have hD : LinearMap.range (zornTangentColumns u p).mulVecLin ≤ U := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hu
    · exact hp.1
  exact (zorn_tangent_pair_restriction_lower huq hp0 hpq hp.2).trans
    (tensorRank_restrict_le_of_range_le zornTensor W (zornTangentColumns u p) hD)

end OctonionRank
