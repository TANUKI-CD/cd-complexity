module

public import OctonionRank.Autotopy
public import OctonionRank.LowerBound.Pencils

@[expose] public section

namespace OctonionRank

open scoped BigOperators

variable {F : Type*} [Field F] {r : ℕ}

def polarDualCoordinatesLinear : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := polarDualCoordinates
  map_add' x y := by funext i; fin_cases i <;> simp [polarDualCoordinates, add_comm]
  map_smul' s x := by funext i; fin_cases i <;> simp [polarDualCoordinates]

theorem polarDualCoordinates_involutive (x : Vec 8 F) :
    polarDualCoordinates (polarDualCoordinates x) = x := by
  funext i
  fin_cases i <;> simp [polarDualCoordinates]

theorem zornPolar_eq_dot_polarDual (a x : Vec 8 F) :
    zornPolar a x = dot (polarDualCoordinates a) x := by
  rw [dot_polarDualCoordinates, polarDualCoordinates_involutive]

theorem zornPolar_conjugate (x y : Vec 8 F) :
    zornPolar (zornConjugate x) (zornConjugate y) = zornPolar x y := by
  simp [zornPolar, zornConjugate]
  ring

theorem zornPolar_move_conjugate (x y : Vec 8 F) :
    zornPolar (zornConjugate x) y = zornPolar x (zornConjugate y) := by
  have h := zornPolar_conjugate x (zornConjugate y)
  rw [zornConjugate_involutive] at h
  exact h

/-- The normal-vector convention uses the octonion polar form in all three modes. -/
structure ZornTrilinearDecomposition (F : Type*) [Field F] (r : ℕ) where
  a : Fin r → Vec 8 F
  b : Fin r → Vec 8 F
  c : Fin r → Vec 8 F
  law : ∀ x y z, zornPolar (zorn x y) z =
    ∑ i, zornPolar (a i) x * zornPolar (b i) y * zornPolar (c i) z

theorem zornPolar_sum (a b : Fin r → F) (c : Fin r → Vec 8 F) (z : Vec 8 F) :
    zornPolar (∑ i, (a i * b i) • c i) z =
      ∑ i, a i * b i * zornPolar (c i) z := by
  rw [zornPolar_symm]
  change zornPolarForm z (∑ i, (a i * b i) • c i) = _
  rw [map_sum]
  simp [map_smul, zornPolar_symm z]

def Decomposition.toZornTrilinear
    (d : Decomposition (zornTensor : Tensor 8 8 8 F) r) : ZornTrilinearDecomposition F r where
  a i := polarDualCoordinates (d.a i)
  b i := polarDualCoordinates (d.b i)
  c := d.c
  law x y z := by
    rw [← eval_zornTensor, d.eval_eq]
    have h : (fun o => ∑ i, dot (d.a i) x * dot (d.b i) y * d.c i o) =
        ∑ i, (dot (d.a i) x * dot (d.b i) y) • d.c i := by
      funext o
      simp [Finset.sum_apply]
    rw [h, zornPolar_sum]
    simp only [dot_polarDualCoordinates]

def ZornTrilinearDecomposition.toCoordinate (d : ZornTrilinearDecomposition F r) :
    Decomposition (zornTensor : Tensor 8 8 8 F) r :=
  Decomposition.ofEval (fun i => polarDualCoordinates (d.a i))
    (fun i => polarDualCoordinates (d.b i)) d.c (by
      intro x y
      rw [eval_zornTensor]
      let v : Vec 8 F := ∑ i, (zornPolar (d.a i) x * zornPolar (d.b i) y) • d.c i
      have h : zorn x y = v := by
        apply sub_eq_zero.mp
        apply zornPolarForm_nondegenerate.1
        intro z
        change zornPolar (zorn x y - v) z = 0
        rw [zornPolar_sub_left, d.law]
        dsimp only [v]
        rw [zornPolar_sum, sub_self]
      rw [h]
      funext o
      simp [v, Finset.sum_apply, ← zornPolar_eq_dot_polarDual])

def ZornTrilinearDecomposition.swapFirstSecond (d : ZornTrilinearDecomposition F r) :
    ZornTrilinearDecomposition F r where
  a i := zornConjugate (d.b i)
  b i := zornConjugate (d.a i)
  c i := zornConjugate (d.c i)
  law x y z := by
    rw [← zornPolar_conjugate (zorn x y) z, zorn_conjugate_product, d.law]
    simp only [zornPolar_move_conjugate]
    apply Finset.sum_congr rfl
    intro i _
    ring

def ZornTrilinearDecomposition.swapSecondThird (d : ZornTrilinearDecomposition F r) :
    ZornTrilinearDecomposition F r where
  a i := zornConjugate (d.a i)
  b := d.c
  c := d.b
  law x y z := by
    rw [zorn_polar_adjoint, zornPolar_symm y, d.law]
    simp only [zornPolar_move_conjugate]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Conjugating the first-input column map transposes the opposing legs up
to the polar coordinate changes and preserves the rank bound. -/
theorem zorn_restriction_rank_le_of_conjugate {n : ℕ}
    (W V : Matrix (Fin 8) (Fin n) F)
    (h : ∀ x, V.mulVec x = zornConjugate (W.mulVec x)) :
    tensorRank (restrictTensor zornTensor W) ≤ tensorRank (restrictTensor zornTensor V) := by
  obtain ⟨d⟩ := rank_hasDecomposition (restrictTensor zornTensor V)
  refine tensorRank_le (Decomposition.ofEval d.a
    (fun i => polarDualCoordinates (d.c i)) (fun i => polarDualCoordinates (d.b i)) ?_)
  intro x y
  rw [eval_restrictTensor, eval_zornTensor]
  let w : Vec 8 F := ∑ i, (dot (d.a i) x * zornPolar (d.c i) y) • polarDualCoordinates (d.b i)
  have hw : zorn (W.mulVec x) y = w := by
    apply sub_eq_zero.mp
    apply zornPolarForm_nondegenerate.1
    intro z
    change zornPolar (zorn (W.mulVec x) y - w) z = 0
    rw [zornPolar_sub_left, zorn_polar_adjoint, zornPolar_symm y, ← h x,
      ← eval_zornTensor, ← eval_restrictTensor, d.eval_eq]
    have he : (fun o => ∑ i, dot (d.a i) x * dot (d.b i) z * d.c i o) =
        ∑ i, (dot (d.a i) x * dot (d.b i) z) • d.c i := by
      funext o
      simp [Finset.sum_apply]
    rw [he, zornPolar_sum]
    dsimp only [w]
    rw [zornPolar_sum]
    simp only [← dot_polarDualCoordinates]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hw]
  funext o
  simp [w, Finset.sum_apply, ← zornPolar_eq_dot_polarDual]

end OctonionRank
