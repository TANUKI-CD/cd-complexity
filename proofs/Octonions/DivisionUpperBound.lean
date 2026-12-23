module

public import proofs.«2609.11588».TensorRank
public import specs.CayleyDicksonOperations.OctonionSchedule
import proofs.Octonions.RankBridge
import proofs.«2609.11588».Coefficients
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
A twenty-four-term rational decomposition of standard octonion multiplication.
The coefficient tables are from Bo Chen's Physics Commons submission #992,
`bochencs/opb-p7-tensor-rank-l4` at `ac3d722cd420d3e909f460ceb7ae23178cfe00d7`.
They are expressed in the recursive Cayley–Dickson order with integer output numerators.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Octonions.Proofs

open Arithmetic CayleyDickson
open CayleyDicksonOperations (octIndex octWord)

universe u

/-- Integer coefficients of the left linear forms, in standard Cayley–Dickson order. -/
def divisionOctonionLeftCoefficients : Fin 24 → Fin 8 → ℤ := ![
  ![0, 0, -1, 1, -1, -1, 2, -2],
  ![-1, 0, 0, 0, 0, 2, 0, 1],
  ![1, 0, 0, 1, 0, 1, 0, -1],
  ![-2, 5, 1, 0, 5, -2, -1, 0],
  ![-5, 20, -2, -7, -24, 11, -10, 15],
  ![2, 2, -1, 1, 1, 1, 0, 0],
  ![1, 0, 0, 2, 0, 0, 0, 1],
  ![0, -1, 0, 0, 2, 0, 1, 0],
  ![-1, 0, -2, 5, 0, -1, 2, -5],
  ![0, -1, 2, 0, 0, 0, -1, 0],
  ![2, -2, -1, -1, -1, 1, 0, 0],
  ![0, 1, 0, 0, 2, 0, -1, 0],
  ![-10, 15, 11, -24, 7, 2, 5, -20],
  ![2, -2, 1, 1, 1, -1, 0, 0],
  ![-2, -3, 1, 0, -1, 4, 1, 2],
  ![0, 1, -1, 0, 1, 0, 1, 0],
  ![0, 0, 1, -1, 1, 1, 2, -2],
  ![2, 2, 1, -1, -1, -1, 0, 0],
  ![0, 0, 1, 1, -1, 1, 2, 2],
  ![0, 1, 2, 0, 0, 0, 1, 0],
  ![-1, 0, 0, 2, 0, 0, 0, -1],
  ![1, 2, 4, -1, 0, -1, 2, 3],
  ![0, 0, -1, -1, 1, -1, 2, 2],
  ![1, 0, 0, 0, 0, 2, 0, -1]]

/-- Integer coefficients of the right linear forms, in standard Cayley–Dickson order. -/
def divisionOctonionRightCoefficients : Fin 24 → Fin 8 → ℤ := ![
  ![1, -1, 0, 0, -2, 2, 1, 1],
  ![0, 0, -1, 0, 0, -1, 0, -2],
  ![1, 0, 2, -1, 3, 2, -1, -4],
  ![2, 3, 3, 2, -4, 1, 4, 1],
  ![-5, 0, 20, 11, -15, 2, -25, -10],
  ![-1, 1, -2, 2, 0, 0, 1, 1],
  ![0, 2, -1, 0, 0, 1, 0, 0],
  ![0, 0, 0, -1, 1, 0, 2, 0],
  ![-1, -4, -4, -1, -3, 2, 3, 2],
  ![2, 0, 0, -1, -1, 0, 0, 0],
  ![1, 1, 2, 2, 0, 0, 1, -1],
  ![0, 0, 0, 1, -1, 0, 2, 0],
  ![-10, -25, 15, 2, 20, -11, 0, 5],
  ![-1, -1, 2, 2, 0, 0, -1, 1],
  ![0, 1, 1, 0, 0, 1, 0, 1],
  ![4, 1, 3, -2, -2, -1, 0, 1],
  ![-1, 1, 0, 0, -2, 2, -1, -1],
  ![1, -1, -2, 2, 0, 0, -1, -1],
  ![1, 1, 0, 0, 2, 2, -1, 1],
  ![2, 0, 0, 1, 1, 0, 0, 0],
  ![0, 2, 1, 0, 0, -1, 0, 0],
  ![1, 0, 0, 1, 1, 0, -1, 0],
  ![-1, -1, 0, 0, 2, 2, 1, -1],
  ![0, 0, 1, 0, 0, 1, 0, -2]]

/-- Output coefficients in standard Cayley–Dickson order, multiplied by 1200. -/
def divisionOctonionOutputNumerators : Fin 24 → Fin 8 → ℤ := ![
  ![0, -150, 150, 50, 0, -250, 0, -150],
  ![300, 0, -300, -200, 300, -200, 0, 300],
  ![0, 0, 0, 150, 300, 300, 0, 0],
  ![0, 0, 0, 15, 0, -120, 0, 0],
  ![0, 0, 0, 3, 0, 0, 0, 0],
  ![-150, 0, -150, 100, 150, 100, 150, 0],
  ![0, 300, 300, -400, 0, -100, -300, 0],
  ![-300, 0, 300, -400, 0, -100, 0, 300],
  ![0, 0, 0, -15, 0, 120, 0, 0],
  ![0, -300, 300, 200, 300, 200, -300, 0],
  ![150, 0, 150, 50, 0, -250, 150, 0],
  ![300, 0, 300, -100, 0, 500, 0, -300],
  ![0, 0, 0, 3, 0, 0, 0, 0],
  ![-150, 0, 150, 200, 0, 50, -150, 0],
  ![0, 0, 0, -150, 300, -300, 0, 0],
  ![0, 0, 0, 150, 300, 300, 0, 0],
  ![0, 150, 150, 200, 0, 50, 0, 150],
  ![150, 0, -150, 100, -150, 100, -150, 0],
  ![0, -150, -150, 100, -150, 100, 0, 150],
  ![0, 300, 300, 200, -300, 200, 300, 0],
  ![0, -300, 300, -100, 0, 500, 300, 0],
  ![0, 0, 0, -150, 300, -300, 0, 0],
  ![0, 150, -150, 100, 150, 100, 0, -150],
  ![-300, 0, -300, -200, -300, -200, 0, -300]]

private theorem octWord_octIndex : ∀ w : Fin 3 → Bool, octWord (octIndex w) = w := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem division_octonion_integer_identity (i : Fin 8) : ∀ j k : Fin 8,
    (1200 : ℤ) * multiply (fun _ => (-1 : ℤ)) 3
        (Pi.single (octWord i) 1) (Pi.single (octWord j) 1) (octWord k) =
      ∑ t : Fin 24, divisionOctonionLeftCoefficients t i *
        divisionOctonionRightCoefficients t j * divisionOctonionOutputNumerators t k := by
  fin_cases i <;> decide +kernel

/-- The rational certificate agrees with the all-negative Cayley–Dickson structure constants
over any field in which its common denominator is nonzero. -/
theorem standard_octonion_twenty_four_coefficients {F : Type u} [Field F]
    (hscale : (1200 : F) ≠ 0) (i j k : Fin 3 → Bool) :
    multiply (fun _ => (-1 : F)) 3 (Pi.single i 1) (Pi.single j 1) k =
      ∑ t : Fin 24, (divisionOctonionLeftCoefficients t (octIndex i) : F) *
        (divisionOctonionRightCoefficients t (octIndex j) : F) *
        ((divisionOctonionOutputNumerators t (octIndex k) : F) / 1200) := by
  let φ := Int.castRingHom F
  have hsingle (w : Fin 3 → Bool) :
      mapCoefficients φ 3 (Pi.single w (1 : ℤ)) = Pi.single w (1 : F) := by
    funext q
    by_cases hq : q = w <;> simp [mapCoefficients, φ, hq]
  have hmul :
      (↑(multiply (fun _ => (-1 : ℤ)) 3 (Pi.single i 1) (Pi.single j 1) k) : F) =
        multiply (fun _ => (-1 : F)) 3 (Pi.single i 1) (Pi.single j 1) k := by
    change mapCoefficients φ 3 (multiply (fun _ => (-1 : ℤ)) 3
      (Pi.single i 1) (Pi.single j 1)) k = _
    rw [CayleyDickson.Proofs.map_multiply, hsingle, hsingle]
    simp only [map_neg, map_one]
  have h := congrArg (Int.castRingHom F)
    (division_octonion_integer_identity (octIndex i) (octIndex j) (octIndex k))
  simp only [octWord_octIndex, map_mul, map_sum, map_ofNat, Int.coe_castRingHom, hmul] at h
  have hdiv := congrArg (fun z : F => z / 1200) h
  rw [mul_comm (1200 : F), mul_div_cancel_right₀ _ hscale, Finset.sum_div] at hdiv
  simpa only [mul_div_assoc] using hdiv

/-- The twenty-four products compute the all-negative Cayley–Dickson octonion product. -/
theorem standard_octonion_has_bilinear_rank_at_most_twenty_four {F : Type u} [Field F]
    (hscale : (1200 : F) ≠ 0) :
    HasBilinearRankAtMost (R := F) (multiply (fun _ => (-1 : F)) 3) 24 := by
  obtain ⟨f, hf⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : F)) 3
  have h := has_bilinear_rank_at_most_of_coefficients f
    (fun t i => (divisionOctonionLeftCoefficients t (octIndex i) : F))
    (fun t j => (divisionOctonionRightCoefficients t (octIndex j) : F))
    (fun t k => (divisionOctonionOutputNumerators t (octIndex k) : F) / 1200)
    (fun i j k => by rw [hf]; exact standard_octonion_twenty_four_coefficients hscale i j k)
  simpa only [hf] using h

/-- The real division octonions admit the same twenty-four-term multiplication formula. -/
theorem real_division_octonion_has_bilinear_rank_at_most_twenty_four :
    HasBilinearRankAtMost (R := ℝ) (multiply (fun _ => (-1 : ℝ)) 3) 24 :=
  standard_octonion_has_bilinear_rank_at_most_twenty_four (by norm_num)

/-- The ordinary tensor rank of real division octonion multiplication is at most twenty-four. -/
theorem real_division_octonion_rank_le_twenty_four :
    bilinearTensorRank (multiplicationTensor (fun _ => (-1 : ℝ)) 3) ≤ 24 :=
  (CayleyDickson.Proofs.multiplication_tensor_rank_iff _ 3 24).mpr
    real_division_octonion_has_bilinear_rank_at_most_twenty_four

end MachineProofs.Octonions.Proofs
