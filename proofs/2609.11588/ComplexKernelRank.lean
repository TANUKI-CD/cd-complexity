module

public import specs.«2609.11588».ComplexKernelRank
public import proofs.«2609.11588».StandardBenchmarkRank
public import proofs.«2609.11588».ParameterizedOctonion
public import proofs.Arithmetic.ComplexPorts

/-! Proofs of the real complex-kernel rank bounds specified in
`specs/2609.11588/ComplexKernelRank.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u

theorem packed_alternating_bilinear_map {R : Type u} [CommRing R] :
    Statements.PackedAlternatingBilinearMap (R := R) := by
  intro μ half n
  have h := alternating_bilinear μ half n
  let B := LinearMap.mk₂ R (alternating μ half n) h.1
    (fun r x y => h.2.2.1 r x y) h.2.1 (fun r x y => h.2.2.2 r x y)
  exact ⟨(B.compl₁₂ (insertNonunit n) (insertNonunit n)).compr₂ (restrictNonunit n), fun _ _ => rfl⟩

theorem standard_complex_kernel_bilinear_rank : Statements.StandardComplexKernelBilinearRank := by
  intro choices n
  obtain ⟨f, hf⟩ := packed_alternating_bilinear_map (fun _ => (-1 : ℂ)) (1 / 2) n
  let p := standardComplexKernelProgram choices n
  have he (data : NonunitIndex n × Bool → ℝ) : complexCoordinateJoin data = standardComplexArray data :=
    funext (fun i => complex_coordinate_join_value data i)
  have hd (input : Bool × (NonunitIndex n × Bool) → ℝ) : complexCoordinateJoin (p.run input) =
      f (complexCoordinateJoin (fun j => input (false, j))) (complexCoordinateJoin (fun j => input (true, j))) := by
    have h := congrArg (restrictNonunit n) (standard_complex_kernel_program_alternating choices n input)
    rw [restrict_insert_nonunit] at h
    simp only [he, hf]
    exact h
  have hc : p.Computes (fun input => complexCoordinateParts
      (f (complexCoordinateJoin (fun j => input (false, j))) (complexCoordinateJoin (fun j => input (true, j))))) := by
    intro input
    change p.run input = complexCoordinateParts
      (f (complexCoordinateJoin (fun j => input (false, j))) (complexCoordinateJoin (fun j => input (true, j))))
    rw [← complex_coordinate_inverse.2 (p.run input), hd]
  have hr := complex_program_bilinear_rank p f (standard_complex_kernel_separated choices n) hc
  have h := bilinear_rank_linear_composition (fun x y => f x y) p.variableProducts hr
    (LinearMap.id : (NonunitIndex n → ℂ) →ₗ[ℝ] (NonunitIndex n → ℂ))
    (LinearMap.id : (NonunitIndex n → ℂ) →ₗ[ℝ] (NonunitIndex n → ℂ))
    ((insertNonunit (R := ℂ) n).restrictScalars ℝ)
  change HasBilinearRankAtMost (R := ℝ) (fun x y => insertNonunit n (f x y)) p.variableProducts at h
  have hfull : (fun x y => insertNonunit n (f x y)) = fun x y =>
      alternating (fun _ => (-1 : ℂ)) (1 / 2) n (insertNonunit n x) (insertNonunit n y) := by
    funext x y
    rw [hf]
    exact imaginary_insert_restrict (1 / 2) (by norm_num) n _
      (alternating_is_imaginary _ _ n _ _ (insert_nonunit_is_imaginary n _) (insert_nonunit_is_imaginary n _))
  rw [hfull] at h
  exact h

theorem standard_complex_kernel_closed_ranks : Statements.StandardComplexKernelClosedRanks := by
  obtain ⟨choices⟩ := standard_complex_kernel_choices_exist
  constructor
  · have h := standard_complex_kernel_bilinear_rank choices 2
    rw [(standard_complex_kernel_small_counts choices).1] at h
    exact h
  · intro n hn
    have h := standard_complex_kernel_bilinear_rank choices n
    have hc := congrArg Int.toNat (standard_complex_kernel_closed_counts choices n hn).1
    simp only [Int.toNat_natCast] at hc
    rw [hc] at h
    exact h

theorem complex_alternating_rank_transport : Statements.ComplexAlternatingRankTransport := by
  intro τ τinv μ ν n r hinv hparam hr
  obtain ⟨e, he, _, _, _⟩ := rescale_tower_equivalence τ τinv μ ν n hinv hparam
  let P : (NonunitIndex n → ℂ) →ₗ[ℂ] (NonunitIndex n → ℂ) :=
    (restrictNonunit n).comp (e.toLinearMap.comp (insertNonunit n))
  have hP (x : NonunitIndex n → ℂ) : insertNonunit n (P x) = e (insertNonunit n x) := by
    apply imaginary_insert_restrict (1 / 2) (by norm_num) n
    change IsImaginary (e (insertNonunit n x))
    rw [he]
    exact rescale_tower_imaginary τ n _ (insert_nonunit_is_imaginary n x)
  have h := bilinear_rank_linear_composition (R := ℝ)
    (fun x y : NonunitIndex n → ℂ => alternating ν (1 / 2) n (insertNonunit n x) (insertNonunit n y)) r hr
    (P.restrictScalars ℝ) (P.restrictScalars ℝ) (e.symm.toLinearMap.restrictScalars ℝ)
  have hf : (fun x y : NonunitIndex n → ℂ => alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y)) =
      fun x y => (e.symm.toLinearMap.restrictScalars ℝ)
        (alternating ν (1 / 2) n (insertNonunit n (P x)) (insertNonunit n (P y))) := by
    funext x y
    apply e.injective
    change e (alternating μ (1 / 2) n (insertNonunit n x) (insertNonunit n y)) =
      e (e.symm (alternating ν (1 / 2) n (insertNonunit n (P x)) (insertNonunit n (P y))))
    rw [e.apply_symm_apply, hP, hP]
    simp only [he]
    exact rescale_tower_alternating τ μ ν (1 / 2) n hparam _ _
  rw [hf]
  exact h

theorem parameterized_complex_kernel_ranks : Statements.ParameterizedComplexKernelRanks := by
  intro μ hμ
  obtain ⟨τ, τinv, hτ⟩ := real_standardizing_scalings μ hμ
  have hinv (n : ℕ) : ∀ k : ℕ, 1 ≤ k → k ≤ n → τ k * τinv k = 1 :=
    fun k hk _ => (hτ k hk).2.2
  have hparam (n : ℕ) : ∀ k : ℕ, 1 ≤ k → k ≤ n → (-1 : ℂ) * (τ k * τ k) = (μ k : ℂ) := by
    intro k hk _
    rw [(hτ k hk).2.1]
    ring
  constructor
  · exact complex_alternating_rank_transport τ τinv (fun k => (μ k : ℂ)) (fun _ => (-1 : ℂ)) 2 18
      (hinv 2) (hparam 2) standard_complex_kernel_closed_ranks.1
  · intro n hn
    exact complex_alternating_rank_transport τ τinv (fun k => (μ k : ℂ)) (fun _ => (-1 : ℂ)) n _
      (hinv n) (hparam n) (standard_complex_kernel_closed_ranks.2 n hn)

end MachineProofs.CayleyDickson.Proofs
