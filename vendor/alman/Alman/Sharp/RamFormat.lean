-- Adapted for Lean 4.35 from Josh Alman, Big O Speedrun submission dft/jalman-sharp.
-- Apache-2.0. See vendor/alman/README.md for provenance and changes.
import Mathlib.Data.Rat.Defs

/-! # Joint bound on the numerator and denominator of a rational coefficient -/
namespace Sharp.Ram

def bounded (B : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ B ∧ q.den ≤ B

end Sharp.Ram
