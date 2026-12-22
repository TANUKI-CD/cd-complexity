module

public import specs.«2609.11588».Coefficients
public import proofs.«2609.11588».Algorithm

/-! Proofs of the scalar-extension and recovery statements in
`specs/2609.11588/Coefficients.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

theorem choose_kernel_parameters [Algebra R S] (μ : ℕ → R) (ρ : ℕ → S) :
    Statements.ChooseKernelParameters μ ρ := by
  intro htwo hμ hρ
  obtain ⟨half, hh⟩ := htwo.exists_right_inv
  have hhalf : half * 2 = 1 := by simpa only [mul_comm] using hh
  have hi : ∀ k : ℕ, ∃ s : S, 3 ≤ k → ρ k * s = 1 := by
    intro k
    by_cases hk : 3 ≤ k
    · have hu : IsUnit (ρ k * ρ k) := by
        rw [hρ k hk]
        exact (hμ k (by omega)).map (algebraMap R S)
      obtain ⟨s, hs⟩ := (isUnit_of_mul_isUnit_left hu).exists_right_inv
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose ρinv hρinv using hi
  refine ⟨half, ρinv, hhalf, ?_, ?_⟩
  · have ht : algebraMap R S (2 : R) = (2 : S) := by
      rw [show (2 : R) = 1 + 1 by ring, map_add, map_one]
      ring
    simpa only [map_mul, map_one, ht] using congrArg (algebraMap R S) hhalf
  · intro k hk
    exact ⟨hρ k hk, hρinv k hk⟩

theorem map_pair (f : R →+* S) : Statements.MapPair f := by
  intro n a b
  funext i
  cases hi : i 0 <;> simp [mapCoefficients, pair, hi]

@[simp] theorem map_left (f : R →+* S) : Statements.MapLeft f := by
  intro n x; rfl

@[simp] theorem map_right (f : R →+* S) : Statements.MapRight f := by
  intro n x; rfl

@[simp] theorem map_zero (f : R →+* S) : Statements.MapZero f := by
  intro n
  funext i
  exact f.map_zero

theorem map_add (f : R →+* S) : Statements.MapAdd f := by
  intro n x y
  funext i
  exact f.map_add (x i) (y i)

theorem map_neg (f : R →+* S) : Statements.MapNeg f := by
  intro n x
  funext i
  exact f.map_neg (x i)

theorem map_smul (f : R →+* S) : Statements.MapSMul f := by
  intro n r x
  funext i
  exact f.map_mul r (x i)

theorem map_scalar (f : R →+* S) : Statements.MapScalar f := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro r; simp [scalar, map_pair, ih]

theorem map_conjugate (f : R →+* S) : Statements.MapConjugate f := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro x; simp [conjugate, map_pair, map_neg, ih]

theorem map_imaginary_part (f : R →+* S) : Statements.MapImaginaryPart f := by
  intro n x
  funext i
  change f (imaginaryPart x i) = _
  rw [imaginary_coordinate_formula, imaginary_coordinate_formula]
  by_cases hi : i = (fun _ => false) <;> simp [hi, mapCoefficients]

theorem map_multiply (f : R →+* S) (μ : ℕ → R) : Statements.MapMultiply f μ := by
  intro n
  induction n with
  | zero =>
    intro x y
    funext i
    exact f.map_mul (x i) (y i)
  | succ n ih =>
    intro x y
    simp [multiply, map_pair, map_add, map_smul, map_conjugate, ih]

theorem map_pairing (f : R →+* S) (μ : ℕ → R) : Statements.MapPairing f μ := by
  intro n
  induction n with
  | zero => intro x y; exact f.map_mul _ _
  | succ n ih => intro x y; simp [pairing, ih]

theorem map_alternating (f : R →+* S) (μ : ℕ → R) (half : R) :
    Statements.MapAlternating f μ half := by
  intro n x y
  simp only [alternating, sub_eq_add_neg, map_smul, map_add, map_neg, map_multiply]

theorem map_diagonal (f : R →+* S) (μ : ℕ → R) (half : R) : Statements.MapDiagonal f μ half := by
  intro n u v s t
  simp only [diagonal, map_add, map_smul, map_alternating]

theorem map_mixed (f : R →+* S) (μ : ℕ → R) (half : R) : Statements.MapMixed f μ half := by
  intro n u v s t
  simp only [mixed, map_add, map_alternating]

theorem one_call_root [Algebra R S] (μ : ℕ → R) (half : R) : Statements.OneCallRoot (S := S) μ half := by
  intro hh n ρ π₀ π₁ hρ hp₀ hp₁ u v s t γ δ hu hv hs ht
  dsimp only
  have hz := (two_call_expansion (fun k => algebraMap R S (μ k)) (algebraMap R S half) n ρ
    (mapCoefficients (algebraMap R S) n u) (mapCoefficients (algebraMap R S) n v)
    (mapCoefficients (algebraMap R S) n s) (mapCoefficients (algebraMap R S) n t) hρ).1
  rw [← map_diagonal (algebraMap R S) μ half n u v s t,
    ← map_mixed (algebraMap R S) μ half n u v s t] at hz
  have h₀ : projectCoefficients π₀ n
      ((twoCalls (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ n
        (mapCoefficients (algebraMap R S) n u) (mapCoefficients (algebraMap R S) n v)
        (mapCoefficients (algebraMap R S) n s) (mapCoefficients (algebraMap R S) n t)).1) =
      diagonal μ half n u v s t := by
    funext i
    change π₀ _ = _
    rw [congrFun hz i]
    exact hp₀ _ _
  have h₁ : projectCoefficients π₁ n
      ((twoCalls (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ n
        (mapCoefficients (algebraMap R S) n u) (mapCoefficients (algebraMap R S) n v)
        (mapCoefficients (algebraMap R S) n s) (mapCoefficients (algebraMap R S) n t)).1) =
      mixed μ half n u v s t := by
    funext i
    change π₁ _ = _
    rw [congrFun hz i]
    exact hp₁ _ _
  dsimp only [twoCalls] at h₀ h₁
  rw [h₀, h₁]
  exact doubled_alternating μ half hh n u v s t γ δ hu hv hs ht

theorem retracts_scalars [Algebra R S] (π : S →ₗ[R] R) : Statements.RetractsScalars π := by
  intro hπ r
  calc
    π (algebraMap R S r) = π (r • (1 : S)) := by rw [Algebra.smul_def, mul_one]
    _ = r • π 1 := π.map_smul r 1
    _ = r := by rw [hπ, smul_eq_mul, mul_one]

theorem project_map [Algebra R S] (π : S →ₗ[R] R) : Statements.ProjectMap π := by
  intro hπ n x
  funext i
  exact retracts_scalars π hπ (x i)

theorem coefficient_multiply_correct [Algebra R S] (μ : ℕ → R) (half : R)
    (ρ ρinv : ℕ → S) (π : S →ₗ[R] R) : Statements.CoefficientMultiplyCorrect μ half ρ ρinv π := by
  intro hπ hp n x y
  rw [coefficientMultiply, recursive_multiply_correct _ _ ρ ρinv hp,
    ← map_multiply (algebraMap R S) μ n x y, project_map π hπ]

end MachineProofs.CayleyDickson.Proofs
