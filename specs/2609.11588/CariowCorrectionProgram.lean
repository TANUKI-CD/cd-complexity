module

public import specs.«2609.11588».CariowCorrections
public import specs.Arithmetic.CopySums

/-!
# Actual sparse correction products and sums

Source: `sources/literature/FastCD2026/paper.pdf`, pp. 16–17,
the products indexed by `I_k` and their nonempty `r-1` sums.
This program computes each correction product once from the two
original operands and sums precisely the products for each output.
No zero term is added when a correction set is empty. Doubling
and subtraction from convolution belong to the subsequent stage.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

open Arithmetic LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

/-- Exactly the listed correction-term addresses for one
output, with the dependent membership proof stored in its index. -/
noncomputable def cariowCorrectionKeys (n : ℕ) (k : Index n) : List (CariowCorrectionTerm n) :=
  (Finset.univ : Finset {i : Index n // i ∈ cariowCorrectionSet n k}).toList.map (fun i => ⟨k, i⟩)

/-- Number of nonempty output correction sets. The source
charges one final doubling and subtraction at each such output. -/
def cariowActiveCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Index n => (cariowCorrectionSet n k).Nonempty)).card

/-- Complete actual sparse correction evaluation. The called
sum program initializes each nonempty row by a free copy. -/
noncomputable def cariowCorrectionProgram (n : ℕ) : Program R (Bool × Index n) (Index n) :=
  productProgram (copySumProgram (cariowCorrectionKeys n))
    (fun t => t.2.val) (fun t => xorIndex t.2.val t.1)

namespace Statements

/-- The emitted row contains every member of its correction
set once, so its literal length is exactly the source's `r`. -/
abbrev CariowCorrectionKeysLength : Prop := ∀ (n : ℕ) (k : Index n),
  (cariowCorrectionKeys n k).length = (cariowCorrectionSet n k).card

/-- Actual full instruction execution yields the prescribed
correction sum at each original tower output address. -/
abbrev CariowCorrectionProgramCorrect : Prop := ∀ n : ℕ,
  (cariowCorrectionProgram (R := R) n).Computes (fun input k =>
    ∑ i ∈ cariowCorrectionSet n k, input (false, i) * input (true, xorIndex i k))

/-- The exceptional dimension-two case has one active output;
every output is active in dimensions at least four. -/
abbrev CariowActiveCounts : Prop := cariowActiveCount 1 = 1 ∧
  ∀ n : ℕ, 2 ≤ n → cariowActiveCount n = 2 ^ n

/-- Across all rows, the correction sums use one fewer
addition than products per active output, including empty rows. -/
abbrev CariowSumAdditionCount : Prop := ∀ n : ℕ,
  (∑ k : Index n, ((cariowCorrectionSet n k).card - 1)) + cariowActiveCount n =
    Fintype.card (CariowCorrectionTerm n)

/-- The actual correction evaluator uses `D` variable products,
`D-active` additions, no charged fixed products, and the displayed
full storage. Addition equalities avoid truncated differences. -/
abbrev CariowCorrectionProgramCounts : Prop := ∀ n : ℕ,
  (cariowCorrectionProgram (R := R) n).variableProducts = Fintype.card (CariowCorrectionTerm n) ∧
  (cariowCorrectionProgram (R := R) n).additions + cariowActiveCount n = Fintype.card (CariowCorrectionTerm n) ∧
  (cariowCorrectionProgram (R := R) n).fineFixedScalarProducts = 0 ∧
  (cariowCorrectionProgram (R := R) n).fineCost + cariowActiveCount n = 2 * Fintype.card (CariowCorrectionTerm n) ∧
  (cariowCorrectionProgram (R := R) n).auxiliaryStorage = Fintype.card (CariowCorrectionTerm n) + 2 * 2 ^ n + 2

/-- Every actual correction multiplication reads separate
coordinates of the original first and second operands. -/
abbrev CariowCorrectionProgramSeparated : Prop := ∀ n : ℕ,
  (cariowCorrectionProgram (R := R) n).SeparatedProducts

end Statements
end MachineProofs.CayleyDickson
