module

public import specs.«2609.11588».SharpRecombination
public import specs.«2609.11588».PackedCoordinates
public import specs.«2609.11588».PackedFusion

/-!
# Connecting the sharp linear programs to the recursive tower

Source: `sources/2609.11588/main.tex`, equations `eq:zpm` and
`eq:two-call-formula`. The level is `n+1`; each child vector has
`2^n-1` stored nonunit coordinates. Insertion restores its known
zero unit coordinate. These statements connect the actual linear
programs to the previously proved full-coordinate algorithm.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The represented recursive input uses ordinary componentwise
coordinate equality in the arithmetic interpreter. -/
instance (model : CoefficientModel R S) (n : ℕ) : DecidableEq (SharpRecombinationInput model (NonunitIndex n)) :=
  letI : DecidableEq (SharpBIndex (NonunitIndex n) ⊕ (Bool × NonunitIndex n)) := instDecidableEqSum
  instDecidableEqProd

namespace Statements

/-- Sharp split recombination, inserted into the full source
coordinates, is exactly the two-call sum/difference combination.
This identity needs no inverse or square-root hypotheses. -/
abbrev PackedRecombinationBridge : Prop := ∀ (n : ℕ) (half c : R)
  (b : SharpBIndex (NonunitIndex n) → R) (z : Bool × NonunitIndex n → R),
    unpackSharp n (sharpRecombinationValue half c (Sum.elim b z)) = unpackSharp n b +
      pair (half • (insertNonunit n (fun i => z (false, i)) + insertNonunit n (fun i => z (true, i))))
        (-c • (insertNonunit n (fun i => z (false, i)) - insertNonunit n (fun i => z (true, i))))

/-- The actual shared operand-preparation program produces
the full source child operands `u±ρs,v±ρt` after decoding and
inserting their omitted zero unit coordinate. -/
abbrev PackedOperandPreparationBridge : Prop := ∀ (model : CoefficientModel R S) (ρ : S) (n : ℕ)
  (input : Bool × (SharpBIndex (NonunitIndex n) × Fin model.dimension) → R) (sign side : Bool),
    insertNonunit n (fun i => decodeArray model ((sharpOperandProgram model ρ).run input) (sign, (side, i))) =
      left (unpackSharp n (decodeArray model (fun j => input (side, j)))) +
        (if sign then -ρ else ρ) • imaginaryPart (right (unpackSharp n (decodeArray model (fun j => input (side, j)))))

/-- The actual sharp recombination program, decoded and inserted,
equals the full-coordinate source recombination of its supplied
nonrecursive result and two child results. -/
abbrev PackedRecombinationProgramBridge : Prop := ∀ (model : CoefficientModel R S) (half : R) (c : S) (n : ℕ)
  (input : SharpRecombinationInput model (NonunitIndex n) → R),
    unpackSharp n (decodeArray model ((sharpRecombinationProgram model half c).run input)) =
      unpackSharp n (decodeArray model (fun j => input (.inl j.1, j.2))) +
        pair ((algebraMap R S half) •
          (insertNonunit n (decodeArray model (fun j => input (.inr (false, j.1), j.2))) +
            insertNonunit n (decodeArray model (fun j => input (.inr (true, j.1), j.2)))))
          (-c • (insertNonunit n (decodeArray model (fun j => input (.inr (false, j.1), j.2))) -
            insertNonunit n (decodeArray model (fun j => input (.inr (true, j.1), j.2)))))

end Statements
end MachineProofs.CayleyDickson
