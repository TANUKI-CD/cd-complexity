module

public import OctonionRank.LowerBound.NormalizedQuaternion
public import OctonionRank.Reductions.Restriction
public import OctonionRank.Autotopy
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace OctonionRank

open scoped BigOperators

variable {F : Type*} [Field F]

/-- Matrices in the first four coordinates are row-major. The two matrices of
the second argument are row-major and column-major respectively. -/
def quaternionPair (a : Vec 4 F) (v : Vec 8 F) : Vec 8 F :=
  ![a 0 * v 0 + a 1 * v 2, a 0 * v 1 + a 1 * v 3,
    a 2 * v 0 + a 3 * v 2, a 2 * v 1 + a 3 * v 3,
    a 0 * v 4 + a 2 * v 6, a 0 * v 5 + a 2 * v 7,
    a 1 * v 4 + a 3 * v 6, a 1 * v 5 + a 3 * v 7]

def quaternionFirstChange (s t : F) (a : Vec 4 F) : Vec 4 F :=
  ![a 0, a 1 + t * a 0, a 2 + s * a 0, a 3 + s * a 1 + t * a 2 + s * t * a 0]

def quaternionSecondChange (s t : F) (v : Vec 8 F) : Vec 8 F :=
  ![v 0 - t * v 2, v 1 - t * v 3, v 2, v 3,
    v 4 - s * v 6, v 5 - s * v 7, v 6, v 7]

def quaternionOutputChange (s t : F) (v : Vec 8 F) : Vec 8 F :=
  ![v 0, v 1, v 2 + s * v 0, v 3 + s * v 1,
    v 4, v 5, v 6 + t * v 4, v 7 + t * v 5]

theorem quaternionPair_change (s t : F) (a : Vec 4 F) (v : Vec 8 F) :
    quaternionOutputChange (-s) (-t)
        (quaternionPair (quaternionFirstChange s t a) (quaternionSecondChange s t v)) =
      quaternionPair a v := by
  funext j
  fin_cases j <;> simp [quaternionOutputChange, quaternionPair, quaternionFirstChange,
    quaternionSecondChange] <;> ring

def quaternionOutputLinear (s t : F) : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := quaternionOutputChange s t
  map_add' v w := by
    funext j
    fin_cases j <;> simp [quaternionOutputChange] <;> ring
  map_smul' k v := by
    funext j
    fin_cases j <;> simp [quaternionOutputChange] <;> ring

def quaternionSecondLinear (s t : F) : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := quaternionSecondChange s t
  map_add' v w := by
    funext j
    fin_cases j <;> simp [quaternionSecondChange] <;> ring
  map_smul' k v := by
    funext j
    fin_cases j <;> simp [quaternionSecondChange] <;> ring

theorem affine_family_avoid_zeros [Infinite F] {ι : Type*} [Fintype ι] (a b : ι → F)
    (h : ∀ i, a i ≠ 0 ∨ b i ≠ 0) : ∃ t : F, ∀ i, a i + b i * t ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => -a i / b i)
  refine ⟨t, fun i hz => ?_⟩
  by_cases hb : b i = 0
  · have ha : a i = 0 := by simpa [hb] using hz
    exact (h i).elim (fun hne => hne ha) (fun hne => hne hb)
  · have he : t = -a i / b i := (eq_div_iff hb).2 (by linear_combination hz)
    exact ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩)

theorem quaternion_rank_one_avoid_zeros [Infinite F] {r : ℕ}
    (a : Fin r → Vec 4 F) (ha : ∀ i, a i ≠ 0) :
    ∃ s t : F, ∀ i, dot (a i) ![1, t, s, s * t] ≠ 0 := by
  classical
  let chooseConstant (i : Fin r) := a i 0 ≠ 0 ∨ a i 2 ≠ 0
  let c (i : Fin r) := if chooseConstant i then a i 0 else a i 1
  let d (i : Fin r) := if chooseConstant i then a i 2 else a i 3
  have hcd (i : Fin r) : c i ≠ 0 ∨ d i ≠ 0 := by
    by_cases hi : chooseConstant i
    · rw [show c i = a i 0 by simp [c, hi], show d i = a i 2 by simp [d, hi]]
      exact hi
    · simp only [c, d, hi, ite_false]
      by_contra hn
      have hh : a i 1 = 0 ∧ a i 3 = 0 := by push Not at hn; exact hn
      have hj : a i 0 = 0 ∧ a i 2 = 0 := by
        dsimp [chooseConstant] at hi
        push Not at hi
        exact hi
      apply ha i
      funext j
      fin_cases j
      · exact hj.1
      · exact hh.1
      · exact hj.2
      · exact hh.2
  obtain ⟨s, hs⟩ := affine_family_avoid_zeros c d hcd
  have hpair (i : Fin r) :
      a i 0 + a i 2 * s ≠ 0 ∨ a i 1 + a i 3 * s ≠ 0 := by
    by_cases hi : chooseConstant i
    · exact Or.inl (by simpa [c, d, hi] using hs i)
    · exact Or.inr (by simpa [c, d, hi] using hs i)
  obtain ⟨t, ht⟩ := affine_family_avoid_zeros (fun i => a i 0 + a i 2 * s)
    (fun i => a i 1 + a i 3 * s) hpair
  refine ⟨s, t, fun i hz => ht i ?_⟩
  simp [dot, Fin.sum_univ_succ] at hz
  linear_combination hz

theorem quaternionPair_length [Infinite F] {r : ℕ} (a : Fin r → Vec 4 F)
    (b c : Fin r → Vec 8 F) (ha : ∀ i, a i ≠ 0)
    (h : ∀ x y, quaternionPair x y = fun o => ∑ i, dot (a i) x * dot (b i) y * c i o) :
    14 ≤ r := by
  obtain ⟨s, t, hst⟩ := quaternion_rank_one_avoid_zeros a ha
  let e11 : Vec 4 F := ![1, 0, 0, 0]
  let e12 : Vec 4 F := ![0, 1, 0, 0]
  let e21 : Vec 4 F := ![0, 0, 1, 0]
  let eId : Vec 4 F := ![1, 0, 0, 1]
  let w (i : Fin r) := dot (a i) (quaternionFirstChange s t e11)
  have hw (i : Fin r) : w i ≠ 0 := by
    simpa [w, quaternionFirstChange, e11] using hst i
  let B : Vec 8 F →ₗ[F] Vec r F :=
    LinearMap.pi fun i => (dotLinear (b i)).comp (quaternionSecondLinear s t)
  let C : Vec r F →ₗ[F] Vec 8 F := {
    toFun := fun u => ∑ i, (w i * u i) • quaternionOutputChange (-s) (-t) (c i)
    map_add' := by
      intro u v
      simp [mul_add, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro k u
      change (∑ i, (w i * (k * u i)) • quaternionOutputChange (-s) (-t) (c i)) =
        k • ∑ i, (w i * u i) • quaternionOutputChange (-s) (-t) (c i)
      rw [Finset.smul_sum]
      simp only [smul_smul, mul_left_comm]
  }
  let D (x : Vec 4 F) : Vec r F →ₗ[F] Vec r F :=
    LinearMap.pi fun i =>
      (dot (a i) (quaternionFirstChange s t x) / w i) • LinearMap.proj i
  have hFactor (x : Vec 4 F) (y : Vec 8 F) : C (D x (B y)) = quaternionPair x y := by
    have he := congrArg (quaternionOutputLinear (-s) (-t))
      (h (quaternionFirstChange s t x) (quaternionSecondChange s t y))
    have he' : (fun o => ∑ i, dot (a i) (quaternionFirstChange s t x) *
        dot (b i) (quaternionSecondChange s t y) * c i o) =
        ∑ i, (dot (a i) (quaternionFirstChange s t x) *
          dot (b i) (quaternionSecondChange s t y)) • c i := by
      funext o
      simp [Finset.sum_apply]
    rw [he', map_sum] at he
    rw [← quaternionPair_change s t x y]
    change C (D x (B y)) =
      quaternionOutputLinear (-s) (-t)
        (quaternionPair (quaternionFirstChange s t x) (quaternionSecondChange s t y))
    rw [he]
    simp only [map_smul]
    change (∑ i, (w i * ((dot (a i) (quaternionFirstChange s t x) / w i) *
      dot (b i) (quaternionSecondChange s t y))) • quaternionOutputChange (-s) (-t) (c i)) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, mul_div_cancel₀ _ (hw i)]
    rfl
  have hUnit (y : Vec 8 F) : C (D eId (B y)) = y := by
    rw [hFactor]
    funext i
    fin_cases i <;> simp [quaternionPair, eId]
  have hB : Function.Injective B := by
    intro u v huv
    rw [← hUnit u, ← hUnit v, huv]
  have hC : Function.Surjective C := fun y => ⟨D eId (B y), hUnit y⟩
  have hComm : Function.Commute (D e12) (D e21) := by
    intro v
    funext i
    dsimp [D]
    rw [mul_left_comm]
  have h11 (v : Vec 8 F) : C (B v) = quaternionE11 v := by
    have hD : D e11 (B v) = B v := by
      funext i
      change (w i / w i) * B v i = B v i
      rw [div_self (hw i), one_mul]
    rw [← hD, hFactor]
    funext i
    fin_cases i <;> simp [quaternionPair, e11, quaternionE11]
  have h12 (v : Vec 8 F) : C (D e12 (B v)) = quaternionE12 v := by
    rw [hFactor]
    funext i
    fin_cases i <;> simp [quaternionPair, e12, quaternionE12]
  have h21 (v : Vec 8 F) : C (D e21 (B v)) = quaternionE21 v := by
    rw [hFactor]
    funext i
    fin_cases i <;> simp [quaternionPair, e21, quaternionE21]
  exact normalizedQuaternion_length B C (D e12) (D e21) hB hC hComm h11 h12 h21

def quaternionRestrictionMatrix : Matrix (Fin 8) (Fin 4) F :=
  fun i j => if i = (![0, 1, 4, 7] : Fin 4 → Fin 8) j then 1 else 0

theorem quaternionRestrictionMatrix_mulVec (x : Vec 4 F) :
    (quaternionRestrictionMatrix : Matrix (Fin 8) (Fin 4) F).mulVec x =
      ![x 0, x 1, 0, 0, x 2, 0, 0, x 3] := by
  funext i
  fin_cases i <;> simp [quaternionRestrictionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def quaternionToZornSecond : Vec 8 F →ₗ[F] Vec 8 F where
  toFun v := ![v 0, v 1, v 4, v 5, v 2, -v 7, v 6, v 3]
  map_add' v w := by
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' k v := by
    funext i
    fin_cases i <;> simp

def quaternionFromZornOutput : Vec 8 F →ₗ[F] Vec 8 F where
  toFun v := ![v 0, v 1, v 4, v 7, v 2, v 3, v 6, -v 5]
  map_add' v w := by
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' k v := by
    funext i
    fin_cases i <;> simp

theorem quaternionRestriction_frame (x : Vec 4 F) (y : Vec 8 F) :
    quaternionFromZornOutput
      (zorn ((quaternionRestrictionMatrix : Matrix (Fin 8) (Fin 4) F).mulVec x)
        (quaternionToZornSecond y)) = quaternionPair x y := by
  rw [quaternionRestrictionMatrix_mulVec]
  funext i
  fin_cases i <;> simp [quaternionFromZornOutput, zorn, quaternionPair, quaternionToZornSecond] <;> ring

/-- A restriction exhibiting the paired-multiplication frame has rank at least fourteen. -/
theorem zorn_quaternion_restriction_lower_of_frame [Infinite F]
    (W : Matrix (Fin 8) (Fin 4) F) (input output : Vec 8 F →ₗ[F] Vec 8 F)
    (hFrame : ∀ x y, output (zorn (W.mulVec x) (input y)) = quaternionPair x y) :
    14 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) W) := by
  classical
  let T := restrictTensor (zornTensor : Tensor 8 8 8 F) W
  obtain ⟨d⟩ := rank_hasDecomposition T
  let S := Finset.univ.filter fun i => d.a i ≠ 0
  have hZero (i : Fin (tensorRank T)) (hi : i ∉ S) (j : Fin 4) : d.a i j = 0 := by
    have hz : d.a i = 0 := by simpa [S] using hi
    exact congrFun hz j
  let e := d.retain S hZero
  let q (i : Fin S.card) := (dotLinear (e.b i)).comp input
  let b (i : Fin S.card) (j : Fin 8) := q i (Pi.single j 1)
  let c (i : Fin S.card) := output (e.c i)
  have hA (i : Fin S.card) : e.a i ≠ 0 := by
    change d.a (S.equivFin.symm i).1 ≠ 0
    exact (Finset.mem_filter.mp (S.equivFin.symm i).2).2
  have he (x : Vec 4 F) (y : Vec 8 F) :
      quaternionPair x y = fun o => ∑ i, dot (e.a i) x * dot (b i) y * c i o := by
    rw [← hFrame x y]
    rw [← eval_zornTensor, ← eval_restrictTensor, e.eval_eq]
    have hc :
        (fun o => ∑ i, dot (e.a i) x * dot (e.b i) (input y) * e.c i o) =
          ∑ i, (dot (e.a i) x * dot (e.b i) (input y)) • e.c i := by
      funext o
      simp [Finset.sum_apply]
    rw [hc, map_sum]
    simp only [map_smul]
    funext o
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hb := linear_apply_eq_dot (q i) y
    change dot (e.b i) (input y) = dot (b i) y at hb
    rw [hb]
  change 14 ≤ tensorRank T
  exact (quaternionPair_length e.a b c hA he).trans (Finset.card_filter_le _ _ |>.trans_eq (by simp))

theorem zorn_standard_quaternion_restriction_lower [Infinite F] :
    14 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F)
      (quaternionRestrictionMatrix : Matrix (Fin 8) (Fin 4) F)) :=
  zorn_quaternion_restriction_lower_of_frame quaternionRestrictionMatrix
    quaternionToZornSecond quaternionFromZornOutput quaternionRestriction_frame

theorem zorn_restriction_rank_le_of_autotopy {n : ℕ}
    (W V : Matrix (Fin 8) (Fin n) F) (g : ZornAutotopy F)
    (h : ∀ x, V.mulVec x = g.first (W.mulVec x)) :
    tensorRank (restrictTensor zornTensor W) ≤ tensorRank (restrictTensor zornTensor V) := by
  apply tensorRank_le_of_second_output_change _ _ g.second.toLinearMap g.output.symm.toLinearMap
  intro x y
  rw [eval_restrictTensor, eval_restrictTensor, eval_zornTensor, eval_zornTensor, h]
  change zorn (W.mulVec x) y = g.output.symm (zorn (g.first (W.mulVec x)) (g.second y))
  rw [g.law]
  exact (g.output.symm_apply_apply _).symm

theorem zorn_quaternion_restriction_lower_of_autotopy [Infinite F]
    (W : Matrix (Fin 8) (Fin 4) F) (g : ZornAutotopy F)
    (hW : ∀ x, W.mulVec x = g.first
      ((quaternionRestrictionMatrix : Matrix (Fin 8) (Fin 4) F).mulVec x)) :
    14 ≤ tensorRank (restrictTensor (zornTensor : Tensor 8 8 8 F) W) := by
  exact zorn_standard_quaternion_restriction_lower.trans
    (zorn_restriction_rank_le_of_autotopy quaternionRestrictionMatrix W g hW)

end OctonionRank
