module

public import specs.«2609.11588».Algorithm
public import specs.Arithmetic.Programs
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Main quasilinear Cayley–Dickson multiplication specification

Source: `sources/2609.11588/main.tex`, Theorem `thm:intro-main`.
This statement includes the fixed finite coefficient algebra and its
linear retraction, correctness of actual base-ring arithmetic programs,
separation of their variable products, total arithmetic cost, and
auxiliary coefficient storage. Its proof requires more than the kernel
correctness result in `Algorithm.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson.Statements

universe u v
variable {R : Type u} [CommRing R]

/-- Theorem `thm:intro-main` in full. `S` is fixed before `n`, and is
finite as an `R`-module. The constants `C_time` and `C_space` may depend
on the fixed rings, representations, and parameter sequence, but not
on `n` or the inputs. The cost `n*2^n` is `N log₂ N`, and the number of
workspace registers plus shared fixed coefficients is the auxiliary storage.

The two inputs are encoded by `(false,i)` and `(true,i)`; their index
type has `2·2^n` elements. Output indices are the same `n`-bit words
used in the paper's standard coordinate basis. -/
abbrev QuasilinearMultiplication (S : Type v) [CommRing S] [Algebra R S]
    [Module.Finite R S] : Prop :=
  ∀ μ : ℕ → R, IsUnit (2 : R) →
    (∀ k : ℕ, 1 ≤ k → IsUnit (μ k)) →
    (∃ (ρ : ℕ → S) (π : S →ₗ[R] R),
      (∀ k : ℕ, 3 ≤ k → ρ k * ρ k = algebraMap R S (μ k)) ∧ π 1 = 1) →
    ∃ C_time C_space : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ p : Arithmetic.Program R (Bool × (Fin n → Bool)) (Fin n → Bool),
        p.Computes (fun input => multiply μ n
          (fun i => input (false, i)) (fun i => input (true, i))) ∧
        p.SeparatedProducts ∧
        p.cost ≤ C_time * n * 2 ^ n ∧ p.auxiliaryStorage ≤ C_space * 2 ^ n

end MachineProofs.CayleyDickson.Statements
