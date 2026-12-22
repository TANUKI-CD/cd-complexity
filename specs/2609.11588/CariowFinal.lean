module

public import specs.«2609.11588».CariowCorrectionProgram
public import specs.Arithmetic.FineTabulation
public import specs.Arithmetic.FineFrames

/-!
# Actual Cariow correction doubling, subtraction and output signs

Source: `sources/literature/FastCD2026/paper.pdf`, p. 17.
The first input array is the already computed XOR convolution;
the second is the already computed sparse correction sums.
Only a nonempty correction row is doubled and subtracted.
The final sign is negative at the scalar output and positive
elsewhere. All three stages are literal tabulated programs,
composed with their full initialized frames and fixed pools.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

/-- Keep every convolution coordinate and double precisely
the active correction sums. Empty rows are merely copied. -/
def cariowDoubleRow (n : ℕ) : Index n ⊕ Index n → InputOperation (Index n ⊕ Index n) (Fin 1) :=
  Sum.elim (fun k => .copy (.inl k)) (fun k =>
    if (cariowCorrectionSet n k).Nonempty then .scale 0 (.inr k) else .copy (.inr k))

/-- The sole stored scalar in the doubling stage is two. -/
noncomputable def cariowDoubleProgram (n : ℕ) : Program R (Index n ⊕ Index n) (Index n ⊕ Index n) :=
  tabulateProgram 1 (fun _ => 2) (cariowDoubleRow n)

/-- Subtract the doubled correction exactly at active rows;
an empty correction output passes its convolution coordinate. -/
def cariowSubtractRow (n : ℕ) (k : Index n) : InputOperation (Index n ⊕ Index n) (Fin 0) :=
  if (cariowCorrectionSet n k).Nonempty then .subtract (.inl k) (.inr k) else .copy (.inl k)

/-- No scalar pool is needed for the subtraction stage. -/
noncomputable def cariowSubtractProgram (n : ℕ) : Program R (Index n ⊕ Index n) (Index n) :=
  tabulateProgram 0 Fin.elim0 (cariowSubtractRow n)

/-- Apply the free negative sign only at the scalar coordinate. -/
def cariowSignRow (n : ℕ) (k : Index n) : InputOperation (Index n) (Fin 1) :=
  if k = indexZero n then .scale 0 k else .copy k

/-- The output sign stage has the one stored coefficient `-1`. -/
noncomputable def cariowSignProgram (n : ℕ) : Program R (Index n) (Index n) :=
  tabulateProgram 1 (fun _ => -1) (cariowSignRow n)

/-- Execute doubling, subtraction and free output signs in
order, including the complete initialized intermediate frames. -/
noncomputable def cariowFinalProgram (n : ℕ) : Program R (Index n ⊕ Index n) (Index n) :=
  composeProgram (cariowDoubleProgram n)
    (composeProgram (cariowSubtractProgram n) (cariowSignProgram n))

namespace Statements

/-- Literal semantics of the three final programs, before
composition; these also describe their behavior on arbitrary
values supplied at inactive correction ports. -/
abbrev CariowFinalStagesCorrect : Prop := ∀ n : ℕ,
  (cariowDoubleProgram (R := R) n).Computes (fun input =>
    Sum.elim (fun k => input (.inl k)) (fun k =>
      if (cariowCorrectionSet n k).Nonempty then 2 * input (.inr k) else input (.inr k))) ∧
  (cariowSubtractProgram (R := R) n).Computes (fun input k =>
    if (cariowCorrectionSet n k).Nonempty then input (.inl k) - input (.inr k) else input (.inl k)) ∧
  (cariowSignProgram (R := R) n).Computes (fun input k => cariowOutputSign n k * input k)

/-- The complete final program computes the prescribed
signed correction, ignoring inactive correction ports. -/
abbrev CariowFinalProgramCorrect : Prop := ∀ n : ℕ,
  (cariowFinalProgram (R := R) n).Computes (fun input k =>
    cariowOutputSign n k * (if (cariowCorrectionSet n k).Nonempty then
      input (.inl k) - 2 * input (.inr k) else input (.inl k)))

/-- Over the reals, each actual active doubling is charged
once; no products or additions occur in this stage. -/
abbrev CariowDoubleCounts : Prop := ∀ n : ℕ,
  (cariowDoubleProgram (R := ℝ) n).variableProducts = 0 ∧
  (cariowDoubleProgram (R := ℝ) n).additions = 0 ∧
  (cariowDoubleProgram (R := ℝ) n).fineFixedScalarProducts = cariowActiveCount n ∧
  (cariowDoubleProgram (R := ℝ) n).auxiliaryStorage = 1

/-- The actual subtract stage uses one addition/subtraction
per active row and no variable or fixed products. -/
abbrev CariowSubtractCounts : Prop := ∀ n : ℕ,
  (cariowSubtractProgram (R := ℝ) n).variableProducts = 0 ∧
  (cariowSubtractProgram (R := ℝ) n).additions = cariowActiveCount n ∧
  (cariowSubtractProgram (R := ℝ) n).fineFixedScalarProducts = 0 ∧
  (cariowSubtractProgram (R := ℝ) n).auxiliaryStorage = 0

/-- Actual output signs have zero fine arithmetic charge,
with their one shared negative-unit coefficient stored. -/
abbrev CariowSignCounts : Prop := ∀ n : ℕ,
  (cariowSignProgram (R := ℝ) n).variableProducts = 0 ∧
  (cariowSignProgram (R := ℝ) n).additions = 0 ∧
  (cariowSignProgram (R := ℝ) n).fineFixedScalarProducts = 0 ∧
  (cariowSignProgram (R := ℝ) n).auxiliaryStorage = 1

/-- All actual final-stage arithmetic and full storage:
one charged doubling and one subtraction per active row. -/
abbrev CariowFinalProgramCounts : Prop := ∀ n : ℕ,
  (cariowFinalProgram (R := ℝ) n).variableProducts = 0 ∧
  (cariowFinalProgram (R := ℝ) n).additions = cariowActiveCount n ∧
  (cariowFinalProgram (R := ℝ) n).fineFixedScalarProducts = cariowActiveCount n ∧
  (cariowFinalProgram (R := ℝ) n).fineCost = 2 * cariowActiveCount n ∧
  (cariowFinalProgram (R := ℝ) n).auxiliaryStorage = 5 * 2 ^ n + 6

end Statements
end MachineProofs.CayleyDickson
