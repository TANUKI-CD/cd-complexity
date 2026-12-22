module

public import specs.«2609.11588».ParameterizedOctonion
public import proofs.«2609.11588».TowerScaling
public import proofs.«2609.11588».OctonionRank
public import proofs.«2609.11588».Fields

/-! Proofs of the source transported-octonion statements in
`specs/2609.11588/ParameterizedOctonion.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

theorem real_standardizing_scalings : Statements.RealStandardizingScalings := by
  intro μ hμ
  let τ : ℕ → ℂ := fun k => realCoefficientRoot (-μ k)
  have hs (k : ℕ) : τ k * τ k = -(μ k : ℂ) := by
    have h := real_coefficient_root_square (-μ k)
    change τ k * τ k = ((-μ k : ℝ) : ℂ) at h
    simpa only [Complex.ofReal_neg] using h
  have hn (k : ℕ) (hk : 1 ≤ k) : τ k ≠ 0 := by
    intro hz
    have h := hs k
    rw [hz, zero_mul] at h
    exact hμ k hk (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h.symm))
  refine ⟨τ, fun k => (τ k)⁻¹, ?_⟩
  intro k hk
  exact ⟨hn k hk, hs k, mul_inv_cancel₀ (hn k hk)⟩

theorem parameterized_complex_octonion_rank : Statements.ParameterizedComplexOctonionRank := by
  intro μ hμ
  obtain ⟨τ, τinv, hτ⟩ := real_standardizing_scalings μ hμ
  have hinv : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → τ k * τinv k = 1 :=
    fun k hk _ => (hτ k hk).2.2
  have hparam : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → (-1 : ℂ) * (τ k * τ k) = (μ k : ℂ) := by
    intro k hk _
    rw [(hτ k hk).2.1]
    ring
  obtain ⟨e, he, _, _, _⟩ := rescale_tower_equivalence τ τinv
    (fun k => (μ k : ℂ)) (fun _ => (-1 : ℂ)) 3 hinv hparam
  let E : (Fin 7 → ℂ) →ₗ[ℂ] Coordinates ℂ 3 :=
    { toFun := octonionInsert
      map_add' := fun x y => (octonion_insert_linear 0 x y).1
      map_smul' := fun r x => (octonion_insert_linear r x 0).2 }
  let Q : Coordinates ℂ 3 →ₗ[ℂ] (Fin 7 → ℂ) :=
    { toFun := octonionRead
      map_add' := by intro x y; funext k; fin_cases k <;> rfl
      map_smul' := by intro r x; funext k; fin_cases k <;> rfl }
  let P : (Fin 7 → ℂ) →ₗ[ℂ] (Fin 7 → ℂ) := Q.comp (e.toLinearMap.comp E)
  have hP (x : Fin 7 → ℂ) : octonionInsert (P x) = e (octonionInsert x) := by
    have him : IsImaginary (e (octonionInsert x)) := by
      rw [he]
      exact rescale_tower_imaginary τ 3 _ (octonion_insert_imaginary x)
    exact octonion_read_insert _ ((imaginary_iff (1 / 2 : ℂ) (by norm_num) 3 _).mp him)
  have h := Arithmetic.Proofs.bilinear_rank_linear_composition (R := ℝ)
    (fun x y : Fin 7 → ℂ => alternating (fun _ => (-1 : ℂ)) (1 / 2) 3
      (octonionInsert x) (octonionInsert y)) 72 complex_octonion_bilinear_rank
    (P.restrictScalars ℝ) (P.restrictScalars ℝ) (e.symm.toLinearMap.restrictScalars ℝ)
  have hf : (fun x y : Fin 7 → ℂ => alternating (fun k => (μ k : ℂ)) (1 / 2) 3
      (octonionInsert x) (octonionInsert y)) = fun x y =>
      (e.symm.toLinearMap.restrictScalars ℝ)
        (alternating (fun _ => (-1 : ℂ)) (1 / 2) 3 (octonionInsert (P x)) (octonionInsert (P y))) := by
    funext x y
    apply e.injective
    change e (alternating (fun k => (μ k : ℂ)) (1 / 2) 3 (octonionInsert x) (octonionInsert y)) =
      e (e.symm (alternating (fun _ => (-1 : ℂ)) (1 / 2) 3 (octonionInsert (P x)) (octonionInsert (P y))))
    rw [e.apply_symm_apply, hP, hP]
    simp only [he]
    exact rescale_tower_alternating τ (fun k => (μ k : ℂ)) (fun _ => (-1 : ℂ)) (1 / 2) 3 hparam _ _
  rw [hf]
  exact h

end MachineProofs.CayleyDickson.Proofs
