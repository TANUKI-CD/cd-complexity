-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalCommonBranch
import OAI.Computability.BorderVNP.ResidueGeometricBranch
import OAI.Computability.BorderVNP.SignedVerifier
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.TeamContractionNative
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.CellPacketDispatch
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.PackedDirectoryEval
import OAI.Computability.BorderVNP.RoutingISANativeTags
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Computability.BorderVNP.RoutingISACallModel

-- OAI/Computability/BorderVNP/ResidueGeometricReader.lean
section

/-!
# The branch pin and entry reader for the signed universal table

The selected Frobenius power, common vector, distinguished index and both
shared readers precede the choice of the diagonal layout. The row circuit
bound is obtained directly from the chart advice that produced the place.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResiduePins ResidueEntryVerifier Module IsLocalRing MvPolynomial
open scoped BigOperators Classical

universe u

variable {Pin Wire Proc E : Type*} [Fintype Wire] [Fintype Proc]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The literal equations used for the arithmetic branch of the signed paired family. -/
noncomputable abbrev signedAdviceEquations (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s)) :=
  advice.equations (numberedTable E (2*(k+1)) k s)
    (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
    (pairedDegreeExponent (k+1)) ((k+2)^(2*(k+1)))

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader_fixed (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro g h S H I size
  obtain ⟨r,hr,hbound,hfix,Ω,star,hstar,hcol⟩ :=
    geometric_branch_excludes_unit_evaluator (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  have hg (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := advice.equations_circuitSize ..
  refine ⟨r,hr,hbound,hfix,Ω,star,hstar,?_,?_,?_⟩
  · exact exists_scalar_reader p B (p^r) H size (pow_pos (Fact.out : p.Prime).pos r) g hg
  · intro J _ m gadgets
    exact exists_reader_over_base p B (p^r) H size m (pow_pos (Fact.out : p.Prime).pos r) g hg gadgets

  · intro layout encode Path _ μ a hex
    obtain ⟨j,hj⟩ := hcol layout encode Path μ a hex
    refine ⟨j, ?_⟩
    by_cases he : j = star
    · simpa only [ite_eq_left he] using hj
    · simpa only [ite_eq_right he] using hj

/-- On the concrete branch of Proposition 9.2, one common matrix reader serves every
layout and input. For its distinguished index the claimed unit-plus-column identity
fails on at least one input of each expansion of the true signed row. -/
theorem geometric_signed_reader (k s : ℕ)
    [Fintype (DegreeMonomial (Fin (2*(k+1))) (k+1))]
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (advice : CurveAdvice E (parameterCount (2*(k+1)) k s))
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (signedAdviceEquations k s e advice i)))
    [Finite (ResidueField branch.place)]
    {D : ℕ} (B : Basis (Fin D) (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let g := signedAdviceEquations k s e advice
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index (Fin D) (Fin h) H
    let size := adviceGateBudget (2*(k+1)) k s
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ScalarEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g ∧
      (∀ (J : Type*) [Fintype J] (m : ℕ) (gadgets : J → E),
        GadgetEntryReader B (p^r) (pow_pos (Fact.out : p.Prime).pos r) H size g m gadgets) ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  obtain ⟨r,hr,hb,_,Ω,star,hstar,reader,gadget,hex⟩ :=
    geometric_signed_reader_fixed (Pin := Pin) (Wire := Wire) p k s e advice branch B L hL
  exact ⟨r,hr,hb,Ω,star,hstar,reader,gadget,hex⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalStagedChart.lean
section

/-! # The same residue pin and native reader at a selected signed branch

The word program, Frobenius power and distinguished index precede the later
layout and its private term expansion. The scalar entries of the weighted
reader are exactly the chosen common shortening and cube entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResiduePins ResidueBox ResidueEntryInput
open DiagonalResidueRAM ResidueRates
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}

/-- The scalar read at a fixed shortening or cube table position in the chart field. -/
noncomputable def AdvisedBranch.gadgets (chart : AdvisedBranch R) : G.Entry ⊕ ι → chart.E :=
  algebraMap R.E₀ chart.E ∘ R.entry

variable {Pin Wire : Type} [Fintype Wire]

/-- For this distinguished index, the paper's unit-plus-column rule fails on
some live input of every exact path expansion of the substituted network. -/
def ColumnFailure {E : Type} [Field E] {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    (B : Module.Basis (Fin d) (ZMod p) E) (H Q : ℕ) (hQ : 0 < Q)
    (teams r k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) → MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H) : Prop :=
  let h := pairedTableParameters (k+1) s
  ∀ (layout : Fin teams × Fin r → Fin (k+1) → InputSlot Pin Wire)
    (encode : Index (Fin d) (Fin h) H → Pin → Bool) (Path : Index (Fin d) (Fin h) H → Type)
    [∀ i, Fintype (Path i)] (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
    (∀ i, numberedSubstituted E k s ord layout (encode i) =
      ∑ j, monomial (μ i j) (a i j)) →
    ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
      (if j = star then 1 else 0) + ∑ i, ∑ l, entryWeight p B H Q hQ g (μ i l) i j (a i l)

/-- A small border circuit supplies the branch separately via `common_reader_inputs`.
Every such branch with the proved numerical ceilings supplies a charged physical
reader at the very pin and power that rule out the live column identity. -/
theorem staged_chart_data (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (Pin Wire : Type) [Fintype Wire] {q k s : ℕ}
      {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
      (chart : AdvisedBranch R) (teams r multBits tally word T : ℕ),
      ReaderInputs chart teams r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI := Fintype.ofFinite chart.E
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      let h := pairedTableParameters (k+1) s
      let L := batchDegree teams h r k
      let H := radius L chart.degreeSum
      let d := Module.finrank (ZMod R.p) chart.E
      let B := Module.finBasis (ZMod R.p) chart.E
      let g := signedEquations chart.E k s ord chart.advice
      let size := adviceGateBudget (2*(k+1)) k s
      ∃ (e : ℕ) (_ : 0 < e),
        let Q := R.p^e
        let hQ := pow_pos R.prime.pos e
        let width := (Q-1)*chart.degreeSum
        (∀ a : chart.E, a^Q = a) ∧
        ∃ (Ω : Index (Fin d) (Fin h) H → ZMod R.p) (star : Index (Fin d) (Fin h) H), Ω star ≠ 0 ∧
          ColumnFailure (Pin := Pin) (Wire := Wire) B H Q hQ teams r k s ord g star ∧
          ∃ (hd : d ≤ 2^(T+6)) (hH : 2*H < 2^(T+6)) (N d' gates : ℕ),
            let x : ReaderSizes := ⟨h,size,Fintype.card (G.Entry ⊕ ι),multBits,T+6,tally,d,d',word,
              R.p,Q,H,width,N⟩
            x.stagedCharge gates ≤ A*(T+1)^C ∧ ∃ circuit,
              StagedEntries (Guess (Fin h) d' (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
                B Q H hQ hd hH g chart.gadgets multBits tally (k := gates) circuit := by
  obtain ⟨A,C,reader⟩ := uniform_staged_reader.{0,0}
  refine ⟨A,C,?_⟩
  intro Pin Wire _ q k s ord R chart teams r multBits tally word T cap ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let := Fintype.ofFinite chart.E
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  intro h L H d B g size
  let := Fintype.ofFinite (DegreeMonomial (Fin (2*(k+1))) (k+1))
  have hn : 0 < h := parameterCount_pos (by omega) k s
  obtain ⟨e,he,hpower,hfix,Ω,star,hstar,_,_,fail⟩ :=
    geometric_signed_reader_fixed.{0,0,0,0,0,0} (Pin := Pin) (Wire := Wire) R.p k s ord chart.advice chart.branch B L
      (processors_fit_degree teams h r k hn)
  have hp := pow_pos R.prime.pos e
  have fieldCap : Fintype.card chart.E ≤ 2^T := by
    simpa only [Nat.card_eq_fintype_card] using (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.fieldBits
  have hL : L ≤ 2^T := (Nat.le_succ L).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.monomials)
  have hS : chart.degreeSum ≤ 2^T := (Nat.le_succ _).trans
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp cap.degrees)
  have gates (i : Fin h) : VPVNP.circuitSize (g i) ≤ size := chart.advice.equations_circuitSize ..
  obtain ⟨hd,hH,N,_,d',_,num,cost,circuit,entry⟩ := reader R.p B g chart.gadgets
    (R.p^e) L size multBits tally word T hp cap.parameters hL hS fieldCap cap.gates cap.labels
    cap.multiplicities ht hw hpower gates
  exact ⟨e,he,hfix,Ω,star,hstar,fail,hd,hH,N,d',num,cost,circuit,entry⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRealizedColumn.lean
section

/-! # The concrete row expansion and live-column target for the fixed processor

Both equalities refer to the same programmed literals and physical wiring.
Every term records each selected parameter bit and the multiplicity of every
original scalar table position, even if that position contains zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResiduePins ResidueBox MvPolynomial
open scoped Classical BigOperators

variable {E Gadget Edge : Type} [Field E] [Fintype Gadget] [Fintype Edge]
variable {p d k s H Q pin : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]

/-- Output required of the physical processor construction. The same placed
and programmed wiring computes the live universal-machine counts and the
numbered table polynomial. -/
structure RealizedBranchColumn (B : Module.Basis (Fin d) (ZMod p) E) (hQ : 0 < Q)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E)
    (values : Gadget → E) (hd : d ≤ 2^pin) (hH : 2*H < 2^pin)
    (star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H)
    (teamsPred r t link inner : ℕ) (Edge : Type) [Fintype Edge] where
  /-- Literal bits and every real wire index of the programmed processor input. -/
  wiring : TeamContraction.Wiring teamsPred r t ((pairedTableParameters (k+1) s+2)*pin)
    link inner (k+1) Edge
  /-- Choices left free after fixing the substituted pin. -/
  Path : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H → Type
  [pathFinite : ∀ i, Fintype (Path i)]
  /-- Powers and table occurrences seen on each physical assignment. -/
  assigned : ∀ i, Path i → Tally (Fin (teamsPred+1)) (Fin (pairedTableParameters (k+1) s))
    Gadget (Nat.clog 2 (r*(2*k+1)+1))
  /-- Equation (11.2) on the substituted pin. -/
  expansion : ∀ i, numberedSubstituted E k s ord wiring.slot
    ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode i) =
      ∑ j, monomial (assigned i j).exponents ((assigned i j).coefficient values)
  /-- Equation (11.3) on the live pin, evaluated by the same literal program. -/
  column : ∀ j, (signedContraction wiring.slot
      ((boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode j) : ZMod p) =
      (if j = star then 1 else 0) + ∑ i, ∑ a, entryWeight p B H Q hQ g
        (assigned i a).exponents i j ((assigned i a).coefficient values)

attribute [instance] RealizedBranchColumn.pathFinite

/-- A realized column would contradict the actual arithmetic branch at its
distinguished pin. The fixed processor must supply both displayed equalities
for this very wiring in order to invoke the contradiction. -/
theorem RealizedBranchColumn.contradiction
    {B : Module.Basis (Fin d) (ZMod p) E} {hQ : 0 < Q}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {g : Fin (pairedTableParameters (k+1) s) →
      MvPolynomial (Option (Fin (pairedTableParameters (k+1) s))) E}
    {values : Gadget → E} {hd : d ≤ 2^pin} {hH : 2*H < 2^pin}
    {star : Index (Fin d) (Fin (pairedTableParameters (k+1) s)) H}
    {teamsPred r t link inner : ℕ}
    (col : RealizedBranchColumn B hQ ord g values hd hH star teamsPred r t link inner Edge)
    (fail : ColumnFailure (Pin := Fin ((pairedTableParameters (k+1) s+2)*pin))
      (Wire := Layout.Wire teamsPred r link Edge) B H Q hQ (teamsPred+1) r k s ord g star) : False := by
  obtain ⟨j,hj⟩ := fail col.wiring.slot (boxPinCodec (pairedTableParameters (k+1) s) hd hH).encode
    col.Path (fun i a => (col.assigned i a).exponents)
    (fun i a => (col.assigned i a).coefficient values) col.expansion
  exact hj (col.column j)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChosenReader.lean
section

/-! # Concrete input to the live program at a boundary point

The public program receives a distinguished index and the staged Boolean
circuit for a matrix entry. The residue eigenvector is used in the proof and
occupies no part of the processor input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open DiagonalResidueRAM ResidueRates VPVNP
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- The box radius used simultaneously for the live and substituted pin. -/
noncomputable abbrev AdvisedBranch.pinRadius (chart : AdvisedBranch R) (teams r : ℕ) : ℕ :=
  radius (batchDegree teams (pairedTableParameters (k+1) s) r k) chart.degreeSum

/-- A field and pin reader, with all its concrete counting and memory resources.
The basis is shared with the matrix action. The pin only names the distinguished
coordinate, and the finite verifier accepts the matrix-entry witnesses. -/
structure ChosenReader (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    (teams r multBits tally word pin : ℕ) where
  /-- Exponent in the extraction power of the prime characteristic. -/
  power : ℕ
  positive : 0 < power
  fixes : ∀ a : chart.E, a^(R.p^power) = a
  /-- The one index that the unit branch is programmed to recognize. -/
  star : Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin (pairedTableParameters (k+1) s))
    (chart.pinRadius teams r)
  rankFits : Module.finrank (ZMod R.p) chart.E ≤ 2^pin
  boxFits : 2*(chart.pinRadius teams r) < 2^pin
  /-- Cardinality of the finite interpolation field. -/
  gridCard : ℕ
  /-- Number of prime-field limbs in an interpolation-grid element. -/
  gridRank : ℕ
  /-- Length of the actual gate program supplied in the literals. -/
  gates : ℕ
  /-- Shared Boolean program reading the two pins, subtotals and finite-field guesses. -/
  circuit : BooleanTranscript.Circuit (Fin (Fintype.card
    (Board.Physical (pairedTableParameters (k+1) s) pin tally (G.Entry ⊕ ι) ⊕
      Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)))) gates
  counts : StagedEntries
    (Guess (Fin (pairedTableParameters (k+1) s)) gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p))
    (Module.finBasis (ZMod R.p) chart.E) (R.p^power) (chart.pinRadius teams r)
    (pow_pos R.prime.pos power) rankFits boxFits
    (signedEquations chart.E k s ord chart.advice) chart.gadgets multBits tally circuit

variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally word pin : ℕ}

/-- The bit, register and execution cost of the actual selected reader. -/
noncomputable def ChosenReader.charge (reader : ChosenReader chart teams r multBits tally word pin) : ℕ :=
  let Q := R.p^reader.power
  let sizes : ReaderSizes :=
    ⟨pairedTableParameters (k+1) s, adviceGateBudget (2*(k+1)) k s, Fintype.card (G.Entry ⊕ ι),
      multBits, pin, tally, Module.finrank (ZMod R.p) chart.E, reader.gridRank, word, R.p, Q,
      chart.pinRadius teams r,(Q-1)*chart.degreeSum,reader.gridCard⟩
  sizes.stagedCharge reader.gates

/-- The exact typed certificate that the native packing and evaluation program
must supply on the chosen chart and reader. -/
abbrev ChosenReader.Realization {teamsPred : ℕ}
    (reader : ChosenReader chart (teamsPred+1) r multBits tally word pin)
    (t link inner : ℕ) (Edge : Type) [Fintype Edge] :=
  RealizedBranchColumn (Module.finBasis (ZMod R.p) chart.E) (pow_pos R.prime.pos reader.power)
    ord (signedEquations chart.E k s ord chart.advice) chart.gadgets reader.rankFits reader.boxFits
    reader.star teamsPred r t link inner Edge

/-- The chart construction chooses a charged reader such that a correct realization
on a specified physical wire system would give the diagonal contradiction. -/
theorem exists_chosen_reader (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
      {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)
      (teamsPred r multBits tally word T link : ℕ) (Edge : Type) [Fintype Edge],
      ReaderInputs chart (teamsPred+1) r multBits T → tally ≤ T → word ≤ T →
      letI : Fact R.p.Prime := ⟨R.prime⟩
      letI : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
      ∃ reader : ChosenReader chart (teamsPred+1) r multBits tally word (T+6),
        reader.charge ≤ A*(T+1)^C ∧ ∀ t inner, IsEmpty (reader.Realization t link inner Edge) := by
  obtain ⟨A,C,stage⟩ := staged_chart_data G aux
  refine ⟨A,C,?_⟩
  intro q k s ord R chart pred r mb tally word T link Edge _ inputs ht hw
  let : Fact R.p.Prime := ⟨R.prime⟩
  let : Algebra (ZMod R.p) chart.E := ZMod.algebra _ _
  let h := pairedTableParameters (k+1) s
  obtain ⟨e,he,fixes,_,star,_,fail,hd,hH,N,d',gates,cost,circuit,counts⟩ :=
    stage (Fin ((h+2)*(T+6))) (Layout.Wire pred r link Edge) chart (pred+1) r mb tally word T inputs ht hw
  let reader : ChosenReader chart (pred+1) r mb tally word (T+6) :=
    ⟨e,he,fixes,star,hd,hH,N,d',gates,circuit,counts⟩
  exact ⟨reader,cost,fun _ _ => ⟨fun col => col.contradiction fail⟩⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAssignedPowerBounds.lean
section

/-! # Box and binary word bounds for the actual assigned parameter powers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResidueIndex
open scoped BigOperators Classical

variable {Gadget : Type*} {teams h k r : ℕ}

/-- The real weighted use bits give the degree bound of the residue chart
for every assigned term, including unrestricted and repeated occurrences. -/
theorem Tally.assigned_degree (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) :
    t.exponents.degree ≤ batchDegree teams h r k := by
  simpa only [Tally.exponents,batchDegree,Fintype.card_fin] using exponent_degree_le t.powers

/-- The true parameter shift lies in the chart box on all coordinates. -/
theorem Tally.assigned_shift (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) (deg : ℕ) :
    Fits (radius (batchDegree teams h r k) deg) (parameterShift t.exponents) := by
  intro i
  have hl := t.assigned_degree
  cases i with
  | none =>
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ 0 ∧ 0 ≤ _
    omega
  | some i =>
    have hμ := (Finsupp.le_degree i t.exponents).trans hl
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ (t.exponents i : ℤ) ∧
      (t.exponents i : ℤ) ≤ radius (batchDegree teams h r k) deg
    unfold radius
    omega

/-- At the source schedule, the full degree, even when all grammar slots
are selected, is bounded by a fixed polynomial in the batch input length. -/
theorem assigned_degree_polynomial (teams r k s : ℕ) (hr : 1 ≤ r)
    (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1) :
    batchDegree teams (pairedTableParameters (k+1) s) r k ≤ 288*(r*(k+1)+1)^7 := by
  let M := r*(k+1)+1
  have hM : 0 < M := Nat.succ_pos _
  have hn : k+1 ≤ M := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have hsum : 2*(k+1)+s+1 ≤ 4*M := by change s ≤ M at hs; omega
  have h2 : M^2 ≤ M^5 := Nat.pow_le_pow_right hM (by decide)
  have hh : pairedTableParameters (k+1) s ≤ 72*M^5 := by
    calc
      _ ≤ (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 :=
        pairedTableParameters_le _ _
      _ ≤ (4*M)*(2*M) + M^2*(4*M)^3 :=
        Nat.add_le_add (Nat.mul_le_mul hsum (Nat.mul_le_mul_left 2 hn))
          (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left hsum _))
      _ = 8*M^2+64*M^5 := by ring
      _ ≤ _ := by omega
  have hinput : r*(2*k+1)+1 ≤ 2*M := by
    dsimp [M]
    nlinarith
  have hw : 2^Nat.clog 2 (r*(2*k+1)+1)-1 ≤ 4*M := by
    have hp : 2^Nat.clog 2 (r*(2*k+1)+1) < 2*(r*(2*k+1)+1) :=
      TeamSorting.padding_lt_twice (Nat.succ_pos _)
    omega
  calc
    _ ≤ (M*(72*M^5))*(4*M) := Nat.mul_le_mul (Nat.mul_le_mul ht hh) hw
    _ = _ := by ring

/-- Each numbered parameter word in the live residue call therefore fits
the same physical word capacity used by the genuine RAM and tally header. -/
theorem Tally.assigned_power_lt {s tally : ℕ}
    (t : Tally (Fin teams) (Fin (pairedTableParameters (k+1) s)) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
    (hr : 1 ≤ r) (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1)
    (room : 288*(r*(k+1)+1)^7 < 2^tally) (i : Fin (pairedTableParameters (k+1) s)) :
    t.exponents i < 2^tally :=
  (Finsupp.le_degree i t.exponents).trans_lt
    (t.assigned_degree.trans_lt ((assigned_degree_polynomial teams r k s hr ht hs).trans_lt room))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSpecializedChart.lean
section

/-! # The same finite-field scalar advice in a fixed geometric replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} (chart : AdvisedBranch R)

omit [Fintype ι] in
/-- The finite chart's shortening entries satisfy every integral relation in
the reference field. They occupy the first block of the shared scalar advice. -/
theorem AdvisedBranch.preserves_paid (f : MvPolynomial G.Entry ℤ)
    (h : eval₂Hom (Int.castRingHom K) G.entry f = 0) :
    eval₂Hom (Int.castRingHom chart.E) (chart.gadgets ∘ Sum.inl) f = 0 := by
  have hf := chart.preserves_tables (rename (Sum.inl : G.Entry → G.Entry ⊕ ι) f)
  simpa [AdvisedBranch.gadgets, eval₂Hom_rename, Function.comp_def, h] using hf

/-- The paid identity interpreted by the reader in this chart. Its public
histogram count, layouts and widths are those of the fixed reference identity. -/
noncomputable def AdvisedBranch.shortening : PaidIdentity chart.E D m :=
  G.specialize (chart.gadgets ∘ Sum.inl) chart.preserves_paid

omit [Fintype ι] in
/-- The reader fetches the shortening scalar at its exact joint table position. -/
theorem AdvisedBranch.shortening_entry (a : G.Entry) :
    chart.shortening.entry a = chart.gadgets (.inl a) := rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketFinishPack.lean
section

/-! # Packing the completed sparse envelope on the physical RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The unframed external suffix follows the self-delimiting command packet. -/
def envelope (p ext : List Bool) := codeWord p ++ ext

/-- Splitting the scratch interval at the cursor reached by the chunk loop. -/
theorem envelope_eq (p ext : List Bool) : envelope p ext = pairWord p ++ ([true]++ext) := by
  simp only [envelope,codeWord_pair,List.append_assoc]

/-- Scratch cells occupied by the marker and external assignments after the chunk loop. -/
def suffixMemory (m : Memory w) (cursor : ℕ) (ext : List Bool) : Memory w :=
  putWords m cursor (([true]++ext).map fun b => DiagonalResidueRAM.word w b.toNat)

/-- Join an already initialized bit interval to the chronological suffix stores. -/
theorem source_append_stores {m m' : Memory w} (src : ℕ) (xs ys : List Bool)
    (left : CompactWrite.Source m src xs)
    (right : readings m' = putDigits (readings m) (src+xs.length) ys) :
    CompactWrite.Source m' src (xs++ys) := by
  intro i hi
  change readings m' (src+i) = _
  rw [right]
  by_cases h : i < xs.length
  · rw [putDigits_outside _ _ _ _ (Or.inl (by omega)),List.getElem_append_left h]
    exact left i h
  · have hi' : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    rw [show src+i = src+xs.length+(i-xs.length) by omega, List.getElem_append_right (by omega)]
    exact putDigits_read _ _ _ ⟨i-xs.length,hi'⟩

/-- Fill the four compact-writer input registers from the enclosing packet controls. -/
def packSetup : Code := .block [.copy 2 8, .copy 3 6, .binary .sub 4 20 6, .copy 5 7]

private theorem packSetup_run (s : Bank w) (m : Memory w) (src dst n : ℕ)
    (width : readings s 8 = w) (source : readings s 6 = src) (destination : readings s 7 = dst)
    (cursor : readings s 20 = src+n) :
    BoundedRun pub macros packSetup s m 4 (fun z =>
      z.reg 2 = w ∧ z.reg 3 = src ∧ z.reg 4 = n ∧ z.reg 5 = dst ∧ z.mem = readings m) := by
  have safe : packSetup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [packSetup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat, Code.safeReadOnly, addressOpFits, NatState.ofWords, source, cursor]
  apply (packSetup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [packSetup, Code.block, Code.fixedEval, Code.evalNat,
    addressOp, NatState.ofWords, width,source,destination,cursor]

/-- The native packed-word writer retains the width, payload size and final burst base. -/
theorem pack_run (s : Bank w) (m : Memory w) (src dst : ℕ) (bs : List Bool) (hw : 0 < w)
    (width : readings s 8 = w) (source : readings s 6 = src) (destination : readings s 7 = dst)
    (cursor : readings s 20 = src+bs.length) (digits : CompactWrite.Source m src bs)
    (apart : CompactWrite.Disjoint src bs.length dst (CompactFrame.pack w bs).length)
    (srcFit : src+bs.length ≤ 2^w) (dstFit : dst+(CompactFrame.pack w bs).length ≤ 2^w) :
    BoundedRun pub macros (.seq packSetup CompactWrite.writer) s m
      (4+(CompactWrite.setup.slots+(CompactWrite.step.slots+1)*bs.length+2)) (fun z =>
        z.reg 2 = w ∧ z.reg 4 = bs.length ∧ z.reg 5 = dst ∧
        z.mem = readings (putWords m dst (CompactFrame.pack w bs))) := by
  apply (packSetup_run (pub := pub) (macros := macros) s m src dst bs.length width source destination cursor).seq
  rintro t mt ⟨h2,h3,h4,h5,hm⟩
  have memory : mt = m := funext fun i => Fin.ext (congrFun hm i)
  subst mt
  obtain ⟨es,v,r,cost⟩ := CompactWrite.writer_runs (pub := pub) (macros := macros) t m bs hw
    h2 h3 h4 h5 digits apart srcFit dstFit
  exact ⟨es,v,_,r,cost,(congrArg Fin.val (r.keepsReg (k := 2) (by decide))).trans h2,
    (congrArg Fin.val (r.keepsReg (k := 4) (by decide))).trans h4,
    (congrArg Fin.val (r.keepsReg (k := 5) (by decide))).trans h5,rfl⟩

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketFinish.lean
section

/-! # Exact packed argument and length for a native private-cell call

The chunk loop has written the tagged packet bits up to its cursor. This final
code appends the field terminator and external input, packs the complete payload,
and returns its actual word address and count in registers 5 and 15.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Final native instructions for a packed private call. -/
def finish : Code := .seq writeSuffix (.seq (.seq packSetup CompactWrite.writer) countBurst)

/-- Registers above the two source and destination workspaces survive the complete
finishing pass, so the enclosing cell traversal may keep its counters there. -/
theorem finish_keeps_upper : ∀ i : Reg, 21 ≤ i.val → finish.keeps i = true := by decide

/-- Tick allowance for suffix stores, packing, and returning the word count. -/
def finishCost (p ext : List Bool) : ℕ :=
  7*ext.length+5 + ((4+(CompactWrite.setup.slots+(CompactWrite.step.slots+1)*(envelope p ext).length+2))+9)

/-- The complete finishing pass is linear in the true packet and external-bit lengths. -/
theorem finishCost_le (p ext : List Bool) : finishCost p ext ≤ 100*(p.length+ext.length+1) := by
  have s : CompactWrite.setup.slots = 7 := by decide
  have t : CompactWrite.step.slots ≤ 45 := by decide
  unfold finishCost
  simp only [s,envelope,List.length_append,codeWord_length]
  nlinarith only [Nat.mul_le_mul_left (2*p.length+1+ext.length) t]

/-- Memory and returned burst registers after completing the scratch payload. -/
theorem finish_run (s : Bank w) (m : Memory w) (p ext : List Bool) (extBase scratch burst : ℕ)
    (hw : 0 < w) (c : Constants (readings s))
    (h4 : readings s 4 = extBase) (h5 : readings s 5 = ext.length) (h6 : readings s 6 = scratch)
    (h7 : readings s 7 = burst) (h8 : readings s 8 = w)
    (h20 : readings s 20 = scratch+(pairWord p).length)
    (prefixBits : CompactWrite.Source m scratch (pairWord p))
    (extBits : CompactWrite.Source m extBase ext)
    (suffixApart : CompactWrite.Disjoint extBase ext.length (scratch+(pairWord p).length) ([true]++ext).length)
    (burstApart : CompactWrite.Disjoint scratch (envelope p ext).length burst (CompactFrame.pack w (envelope p ext)).length)
    (srcFit : extBase+ext.length < 2^w) (scratchFit : scratch+(envelope p ext).length < 2^w)
    (burstFit : burst+(CompactFrame.pack w (envelope p ext)).length ≤ 2^w)
    (countFit : (CompactFrame.pack w (envelope p ext)).length < 2^w) :
    BoundedRun pub macros finish s m (finishCost p ext) (fun z =>
      z.reg 5 = burst ∧ z.reg 15 = (CompactFrame.pack w (envelope p ext)).length ∧
      z.mem = readings (putWords (suffixMemory m (scratch+(pairWord p).length) ext)
        burst (CompactFrame.pack w (envelope p ext)))) := by
  let cursor := scratch+(pairWord p).length
  have length : cursor+([true]++ext).length = scratch+(envelope p ext).length := by
    simp only [cursor,envelope_eq,List.length_append,Nat.add_assoc]
  have suffix := writeSuffix_run (pub := pub) (macros := macros) s m ext extBase cursor c h4 h5 h20 extBits
    suffixApart srcFit (length ▸ scratchFit)
  apply suffix.seq
  rintro t mt ⟨regs,cur,hm⟩
  have filled : mt = suffixMemory m cursor ext := by
    apply funext
    intro i
    apply Fin.ext
    exact congrFun (hm.trans (putDigits_eq_putWords m cursor ([true]++ext) hw)) i
  have src : CompactWrite.Source mt scratch (envelope p ext) := by
    rw [envelope_eq]
    exact source_append_stores scratch (pairWord p) ([true]++ext) prefixBits hm
  have packed := pack_run (pub := pub) (macros := macros) t mt scratch burst (envelope p ext) hw
    ((regs 8 (by decide)).trans h8) ((regs 6 (by decide)).trans h6) ((regs 7 (by decide)).trans h7)
    (cur.trans length) src burstApart scratchFit.le burstFit
  apply packed.seq
  rintro u mu ⟨width,len,base,mem⟩
  apply (countBurst_run (pub := pub) (macros := macros) u mu (envelope p ext) hw width len countFit).mono le_rfl
  rintro z ⟨n,b,memory⟩
  exact ⟨b.trans base,n,memory.trans (filled ▸ mem)⟩

/-- A private call through the returned registers reads exactly the canonical packed payload. -/
theorem finish_burst {s : Bank w} {mt m : Memory w} (p ext : List Bool) (scratch burst : ℕ)
    (base : readings s 5 = burst) (count : readings s 15 = (CompactFrame.pack w (envelope p ext)).length)
    (mem : readings mt = readings (putWords (suffixMemory m (scratch+(pairWord p).length) ext)
      burst (CompactFrame.pack w (envelope p ext)))) :
    TeamRAM.previous mt (.burst (s 5).val (s 15).val) = CompactFrame.pack w (envelope p ext) := by
  have h : mt = _ := funext fun i => Fin.ext (congrFun mem i)
  change TeamRAM.previous mt (.burst (readings s 5) (readings s 15)) = _
  rw [base,count,h,CompactWrite.previous_putWords]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketInitializer.lean
section

/-! # A native sparse private-cell packet initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

/-- Physical intervals of a single scheduled call together with the source interpretation. -/
structure Task where
  /-- First word of the three-word source descriptor array. -/
  descriptorBase : ℕ
  /-- First word of the external assignment bit array. -/
  externalBase : ℕ
  /-- First word of the Boolean scratch interval. -/
  scratchBase : ℕ
  /-- First packed word of the private call argument. -/
  burstBase : ℕ
  /-- Sparse input ranges in private generator order. -/
  chunks : List Chunk
  /-- External input assignment in physical stack order. -/
  external : List Bool

/-- Encoded sparse directory before the private input envelope is added. -/
def Task.packet (t : Task) : List Bool := t.chunks.flatMap Chunk.bits

/-- Complete argument of the sparse private cell, including its input assignment. -/
def Task.payload (t : Task) : List Bool := envelope t.packet t.external

/-- The exact physical packed argument returned by the writer. -/
def Task.burst (t : Task) (w : ℕ) : List (Word w) := CompactFrame.pack w t.payload

/-- Exact chronological memory effect, with scratch digits and actual burst words. -/
def Task.image {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords (putWords m t.scratchBase (t.payload.map fun b => DiagonalResidueRAM.word w b.toNat))
    t.burstBase (t.burst w)

/-- Initial values of the packet initializer's nine live controls. -/
structure Task.Registers (t : Task) {w : ℕ} (s : Bank w) : Prop where
  constants : Constants (readings s)
  cursor : readings s 2 = t.descriptorBase
  stop : readings s 3 = t.descriptorBase+3*t.chunks.length
  externalBase : readings s 4 = t.externalBase
  externalLength : readings s 5 = t.external.length
  scratch : readings s 6 = t.scratchBase
  burst : readings s 7 = t.burstBase
  width : readings s 8 = w
  write : readings s 20 = t.scratchBase

/-- Source data in the scheduled team's memory before packet construction. -/
structure Task.Stored (t : Task) {w : ℕ} (m : Memory w) : Prop where
  descriptors : WordsAt (readings m) t.descriptorBase (CellPacket.descriptors t.chunks)
  chunks : ∀ c ∈ t.chunks, c.Stored (readings m)
  external : CompactWrite.Source m t.externalBase t.external

/-- Non-overlap and representability of physical machine addresses. -/
structure Task.Room (t : Task) (w : ℕ) : Prop where
  positive : 0 < w
  chunkEnd : ∀ c ∈ t.chunks, c.endSource ≤ t.scratchBase
  tableEnd : t.descriptorBase+3*t.chunks.length ≤ t.scratchBase
  externalApart : CompactWrite.Disjoint t.externalBase t.external.length t.scratchBase t.payload.length
  burstApart : CompactWrite.Disjoint t.scratchBase t.payload.length t.burstBase (t.burst w).length
  sourceFit : t.externalBase+t.external.length < 2^w
  scratchFit : t.scratchBase+t.payload.length < 2^w
  burstFit : t.burstBase+(t.burst w).length ≤ 2^w
  countFit : (t.burst w).length < 2^w

/-- Public code for a complete private-cell argument, independent of all directory data. -/
def initializer : Code := .seq chunksLoop finish

/-- Bound in source-word encoding, private one-copy descriptions, and transmitted bits. -/
def Task.cost (t : Task) (w : ℕ) : ℕ := chunksCost w t.chunks + finishCost t.packet t.external

/-- Execute the complete initializer against actual word-addressed sources. The returned
base and count are exactly the register arguments of the native private call. -/
theorem initializer_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (t : Task) (s : Bank w) (m : Memory w) (regs : t.Registers s) (src : t.Stored m) (room : t.Room w) :
    BoundedRun pub macros initializer s m (t.cost w) (fun z =>
      z.reg 5 = t.burstBase ∧ z.reg 15 = (t.burst w).length ∧ z.mem = readings (t.image m)) := by
  let pre := pairWord t.packet
  let post := [true] ++ t.external
  have eq : t.payload = pre++post := envelope_eq t.packet t.external
  have plen : t.payload.length = pre.length+post.length := by rw [eq,List.length_append]
  have fit := room.scratchFit
  rw [plen] at fit
  apply (chunks_run (pub := pub) (macros := macros) t.chunks s m t.descriptorBase t.scratchBase
    regs.constants regs.cursor regs.stop regs.write src.descriptors src.chunks room.chunkEnd room.tableEnd
    (by change t.scratchBase+pre.length<2^w; omega)).seq
  rintro s' m' ⟨per,_,cur,mem⟩
  change readings s' 20 = t.scratchBase + pre.length at cur
  change readings m' = putDigits (readings m) t.scratchBase pre at mem
  have prefixSource : CompactWrite.Source m' t.scratchBase pre := by
    intro i hi
    change readings m' (t.scratchBase+i) = _
    rw [mem]
    exact putDigits_read _ _ _ ⟨i,hi⟩
  have sep : t.externalBase + t.external.length ≤ t.scratchBase ∨
      t.scratchBase+t.payload.length ≤ t.externalBase := room.externalApart
  have ext : CompactWrite.Source m' t.externalBase t.external := by
    intro i hi
    change readings m' (t.externalBase+i) = _
    rw [mem,putDigits_outside _ _ _ _ (by omega)]
    exact src.external i hi
  have suffix : CompactWrite.Disjoint t.externalBase t.external.length (t.scratchBase+pre.length) post.length := by
    unfold CompactWrite.Disjoint; omega
  have stage : m' = putWords m t.scratchBase (pre.map fun b => DiagonalResidueRAM.word w b.toNat) :=
    funext fun i => Fin.ext (congrFun (mem.trans (putDigits_eq_putWords m t.scratchBase pre room.positive)) i)
  have run := finish_run (pub := pub) (macros := macros) s' m' t.packet t.external t.externalBase t.scratchBase
    t.burstBase room.positive (per.constants regs.constants) ((per 4 (by decide)).trans regs.externalBase)
    ((per 5 (by decide)).trans regs.externalLength) ((per 6 (by decide)).trans regs.scratch)
    ((per 7 (by decide)).trans regs.burst) ((per 8 (by decide)).trans regs.width) cur prefixSource ext
    suffix room.burstApart room.sourceFit room.scratchFit room.burstFit room.countFit
  apply run.mono le_rfl
  rintro z ⟨base,count,memory⟩
  refine ⟨base,count,?_⟩
  have join : suffixMemory m' (t.scratchBase+pre.length) t.external =
      putWords m t.scratchBase (t.payload.map fun b => DiagonalResidueRAM.word w b.toNat) := by
    rw [eq,List.map_append,putWords_append,List.length_map,←stage]
    rfl
  change z.mem = readings (putWords (suffixMemory m' (t.scratchBase+pre.length) t.external) t.burstBase (t.burst w)) at memory
  rw [join] at memory
  exact memory

/-- The burst read at the actual returned registers obtains exactly the sparse private input. -/
theorem initializer_burst {w : ℕ} {s : Bank w} {m m' : Memory w} (t : Task)
    (base : readings s 5 = t.burstBase) (count : readings s 15 = (t.burst w).length)
    (mem : readings m' = readings (t.image m)) :
    TeamRAM.previous m' (.burst (s 5).val (s 15).val) = t.burst w := by
  have eq : m' = t.image m := funext fun i => Fin.ext (congrFun mem i)
  change TeamRAM.previous m' (.burst (readings s 5) (readings s 15)) = _
  rw [base,count,eq,Task.image,CompactWrite.previous_putWords]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedBatchModel.lean
section

/-!
# A public task directory for preparing privately typed cell arguments

Each row names the chunk range, the live boundary range, the temporary bit region,
the compact output and the owner word of the final three-word call row. The caller
stores the *returned* pointer and word count into the two argument columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA
open RationalHitting.StackLanguage

/-- Addresses and decoded contents of one task of the current team. -/
structure Task where
  /-- The actual public/private chunk initializer and its live memory interpretation. -/
  cell : CellPacket.Task
  /-- Address of the owner column in the outer call directory. -/
  callRow : ℕ

/-- Publish the returned start and word count to the directory read by the dispatch loop. -/
def Task.publish {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  Function.update (Function.update m (t.callRow+1) (DiagonalResidueRAM.word w t.cell.burstBase))
    (t.callRow+2) (DiagonalResidueRAM.word w (t.cell.burst w).length)

/-- Cumulative stores after the first tasks of this team. -/
def written {w : ℕ} (original : Memory w) (tasks : ℕ → Task) : ℕ → Memory w
  | 0 => original
  | j+1 => (tasks j).publish ((tasks j).cell.image (written original tasks j))

/-- Exact contents of the seven words consumed by a row of the task scan. -/
def Task.Stored {w : ℕ} (t : Task) (m : Memory w) (base i : ℕ) : Prop :=
  let a := base+7*i
  (m a).val=t.cell.descriptorBase ∧ (m (a+1)).val=(t.cell.descriptorBase+3*t.cell.chunks.length) ∧ (m (a+2)).val=t.cell.externalBase ∧
    (m (a+3)).val=t.cell.external.length ∧ (m (a+4)).val=t.cell.scratchBase ∧ (m (a+5)).val=t.cell.burstBase ∧
    (m (a+6)).val=t.callRow

/-- Set the independent outer cursor and constants for scanning seven-word tasks. -/
def setup : Code := .block [.constant 43 0, .constant 44 7, .constant 47 1]

/-- Fetch the seven actual parameters, then install the one-cell initializer's constants. -/
def fetch : Code := .block [
  .binary .mul 45 43 44, .binary .add 45 41 45, .load 2 45,
  .binary .add 45 45 47, .load 3 45,
  .binary .add 45 45 47, .load 4 45,
  .binary .add 45 45 47, .load 5 45,
  .binary .add 45 45 47, .load 6 45,
  .binary .add 45 45 47, .load 7 45,
  .binary .add 45 45 47, .load 46 45,
  .constant 0 0, .constant 1 1, .constant 18 2, .copy 8 40, .copy 20 6]

/-- Store the actual initializer outputs and advance the task cursor. -/
def publish : Code := .block [.binary .add 45 46 47, .store 45 5, .binary .add 45 45 47,
  .store 45 15, .binary .add 43 43 47]

/-- One physical task; the initializer is a fixed subprogram independent of the row. -/
def body : Code := .seq fetch (.seq CellPacket.initializer publish)

/-- The complete fixed scan of the current team's preparation tasks. -/
def scan : Code := .seq setup (.whileLt 43 42 body)

/-- High registers that survive each cell initializer and remain live between tasks. -/
def Ready {w : ℕ} (base count i : ℕ) (s : Bank w) : Prop :=
  (s 40).val=w ∧ (s 41).val=base ∧ (s 42).val=count ∧ (s 43).val=i ∧
    (s 44).val=7 ∧ (s 47).val=1

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedBatchRow.lean
section

/-! # Fetch, initialize and publish one typed cell in the native team RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem keepReady {base count i : ℕ} {s m es t mt c}
    (r : Runs pub macros c s m es t mt) (ready : Ready base count i s)
    (keep : c.keeps 40=true ∧ c.keeps 41=true ∧ c.keeps 42=true ∧ c.keeps 43=true ∧ c.keeps 44=true ∧ c.keeps 47=true) :
    Ready base count i t := by
  obtain ⟨h40,h41,h42,h43,h44,h47⟩ := keep
  simpa only [Ready,r.keepsReg h40,r.keepsReg h41,r.keepsReg h42,r.keepsReg h43,r.keepsReg h44,
    r.keepsReg h47] using ready

/-- Load the seven real initializer parameters from this local task row. -/
theorem fetch_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (row : a.Stored m base i) (hi : i < count)
    (space : base+7*count ≤ 2^w) :
    ∃ es t, Runs pub macros fetch s m es t m ∧ traceCost es ≤ fetch.slots ∧
      Ready base count i t ∧ a.cell.Registers t ∧ (t 46).val = a.callRow := by
  have ⟨width,b0,_,ix,stride,one⟩ := ready
  have two : 2 < 2^w := by have h := (s 44).isLt; rw [stride] at h; omega
  have positive : w ≠ 0 := by rintro rfl; simp at two
  change readings s 40 = w at width
  change readings s 41 = base at b0
  change readings s 43 = i at ix
  change readings s 44 = 7 at stride
  change readings s 47 = 1 at one
  have safe : fetch.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetch,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      b0,ix,stride,one]
    omega
  obtain ⟨es,t,r,c,hr⟩ := fetch.runReadOnly pub macros m s safe
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := row
  refine ⟨es,t,r,c,keepReady r ready (by decide),?_⟩
  have fields : readings t 0=0 ∧ readings t 1=1 ∧ readings t 18=2 ∧
      readings t 2=a.cell.descriptorBase ∧ readings t 3=a.cell.descriptorBase+3*a.cell.chunks.length ∧
      readings t 4=a.cell.externalBase ∧ readings t 5=a.cell.external.length ∧
      readings t 6=a.cell.scratchBase ∧ readings t 7=a.cell.burstBase ∧ readings t 8=w ∧
      readings t 20=a.cell.scratchBase ∧ readings t 46=a.callRow := by
    rw [hr]
    simp (config := {decide := true}) [fetch,Code.block,Code.evalNat,addressOp,
      b0,ix,stride,one,width,Nat.add_assoc,Nat.mul_comm] at a0 a1 a2 a3 a4 a5 a6 ⊢
    exact ⟨a0,a1,a2,a3,a4,a5,a4,a6⟩
  obtain ⟨h0,h1,h18,h2,h3,h4,h5,h6,h7,h8,h20,h46⟩ := fields
  exact ⟨⟨⟨h0,h1,h18⟩,h2,h3,h4,h5,h6,h7,h8,h20⟩,h46⟩

private theorem publish_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (hi : i < count) (fit : a.callRow+2 < 2^w)
    (row : (s 46).val=a.callRow) (dst : (s 5).val=a.cell.burstBase)
    (num : (s 15).val=(a.cell.burst w).length) :
    ∃ es t, Runs pub macros publish s m es t (a.publish m) ∧ traceCost es ≤ publish.slots ∧
      Ready base count (i+1) t := by
  obtain ⟨width,bas,ct,ix,stride,one⟩ := ready
  let u := Function.update s (45 : Reg) (BinaryOp.add.eval (s 46) (s 47))
  let z := Function.update u (45 : Reg) (BinaryOp.add.eval (u 45) (u 47))
  let last := Function.update z (43 : Reg) (BinaryOp.add.eval (z 43) (z 47))
  have a1 : (u 45).val = a.callRow+1 := by
    simp only [u,Function.update_self,BinaryOp.eval,Fin.val_add,row,one,Nat.mod_eq_of_lt (by omega : a.callRow+1 < 2^w)]
  have a2 : (z 45).val = a.callRow+2 := by
    have oneU : (u 47).val = 1 := (congrArg Fin.val (Function.update_of_ne (by decide : (47:Reg) ≠ 45) ..)).trans one
    simp only [z,Function.update_self,BinaryOp.eval,Fin.val_add,a1,oneU,Nat.mod_eq_of_lt fit]
  have v1 : u 5 = DiagonalResidueRAM.word w a.cell.burstBase := by
    rw [← dst]
    apply Fin.ext
    simp (config := {decide := true}) [u,DiagonalResidueRAM.word]
  have v2 : z 15 = DiagonalResidueRAM.word w (a.cell.burst w).length := by
    rw [← num]
    apply Fin.ext
    simp (config := {decide := true}) [u,z,DiagonalResidueRAM.word]
  have add₁ : Runs pub macros (.binary .add 45 46 47) s m [tick w] u m := .localStep m rfl rfl
  have store₁ := Runs.store pub macros 45 5 u m
  rw [a1,v1] at store₁
  let m₁ := Function.update m (a.callRow+1) (DiagonalResidueRAM.word w a.cell.burstBase)
  have add₂ : Runs pub macros (.binary .add 45 45 47) u m₁ [tick w] z m₁ := .localStep m₁ rfl rfl
  have store₂ := Runs.store pub macros 45 15 z m₁
  rw [a2,v2] at store₂
  have advance : Runs pub macros (.binary .add 43 43 47) z (a.publish m) [tick w] last (a.publish m) :=
    .localStep _ rfl rfl
  refine ⟨_,last,add₁.seq (store₁.seq (add₂.seq (store₂.seq advance))),le_rfl,?_⟩
  have room := ct ▸ (s 42).isLt
  simp (config := {decide := true}) [Ready,last,z,u,BinaryOp.eval,Fin.val_add,width,bas,ct,ix,stride,one,
    Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]

/-- Execute a real directory read, a genuine fixed private-packet initializer and the
stores publishing its actual output registers. No argument pointer or count is guessed. -/
theorem body_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (stored : a.Stored m base i) (hi : i < count)
    (space : base+7*count ≤ 2^w) (fit : a.callRow+2 < 2^w) (data : a.cell.Stored m)
    (room : a.cell.Room w) :
    ∃ es t, Runs pub macros body s m es t (a.publish (a.cell.image m)) ∧
      traceCost es ≤ fetch.slots+a.cell.cost w+publish.slots ∧ Ready base count (i+1) t := by
  obtain ⟨gs,x,rx,cx,hx,entry,row⟩ := fetch_run (pub := pub) (macros := macros) a s m ready stored hi space
  obtain ⟨hs,y,mt,ry,cy,dst,num,mem⟩ := CellPacket.initializer_run pub macros a.cell x m entry data room
  have he : mt = a.cell.image m := funext fun k => Fin.ext (congrFun mem k)
  subst mt
  obtain ⟨fs,z,rz,cz,hz⟩ := publish_run (pub := pub) (macros := macros) a y (a.cell.image m)
    (keepReady ry hx (by decide)) hi fit
    ((congrArg Fin.val (ry.keepsReg (by decide : CellPacket.initializer.keeps 46=true))).trans row) dst num
  refine ⟨_,z,rx.seq (ry.seq rz),?_,hz⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedBatchScan.lean
section

/-! # Running every prepared typed cell of the current team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {base count : ℕ}

private theorem start (s : Bank w) (m : Memory w) (seven : 7 < 2^w)
    (width : (s 40).val=w) (table : (s 41).val=base) (length : (s 42).val=count) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready base count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    have hw : w ≠ 0 := by rintro rfl; simp at seven
    simp [setup,Code.block,Code.safeReadOnly]
    omega
  obtain ⟨es,t,r,h,hr⟩ := setup.runReadOnly pub macros m s safe
  refine ⟨es,t,r,h,?_⟩
  change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧
    readings t 44 = _ ∧ readings t 47 = _
  rw [hr]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readings,width,table,length]

/-- Sum of fetch, private input assembly, public pointer publication and loop guard ticks. -/
def rowCharge (cost : ℕ → ℕ) (i : ℕ) := fetch.slots + cost i + publish.slots + 1

private theorem loop_run (m : Memory w) (tasks : ℕ → Task)
    (space : base+7*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) base i ∧ (tasks i).callRow+2 < 2^w ∧
      (tasks i).cell.Stored (written m tasks i) ∧ (tasks i).cell.Room w)
    (i : ℕ) (le : i ≤ count) (s : Bank w) (ready : Ready base count i s) :
    ∃ es t, Runs pub macros (.whileLt 43 42 body) s (written m tasks i) es t (written m tasks count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧ Ready base count count t := by
  by_cases last : i = count
  · subst i
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,.whileDone guard,by change 1 ≤ _; omega,ready⟩
  · have lt : i < count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by rwa [ready.2.2.1,ready.2.2.2.1]
    obtain ⟨row,fit,data,room⟩ := rows i lt
    obtain ⟨es,u,r,h,hu⟩ := body_run (pub := pub) (macros := macros) (tasks i) s (written m tasks i) ready row lt space fit data room
    obtain ⟨fs,z,next,hn,hz⟩ := loop_run m tasks space rows (i+1) lt u hu
    refine ⟨_,z,.whileStep guard r next,?_,hz⟩
    change 1+traceCost (es++fs) ≤ _
    rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
      sum_eq_sum_Ico_succ_bot lt]
    dsimp only [rowCharge] at hn ⊢
    omega
termination_by count-i

/-- The exact row-by-row native execution writes the true compact argument pointer
and length into each indicated call directory row at its own chronological step. -/
theorem scan_run (s : Bank w) (m : Memory w) (tasks : ℕ → Task)
    (seven : 7 < 2^w) (width : (s 40).val=w) (table : (s 41).val=base) (length : (s 42).val=count)
    (space : base+7*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) base i ∧ (tasks i).callRow+2 < 2^w ∧
      (tasks i).cell.Stored (written m tasks i) ∧ (tasks i).cell.Room w) :
    ∃ es t, Runs pub macros scan s m es t (written m tasks count) ∧
      traceCost es ≤ setup.slots + (∑ j ∈ range count, rowCharge (fun k => (tasks k).cell.cost w) j) + 1 ∧ Ready base count count t := by
  obtain ⟨es,u,r,h,hu⟩ := start (pub := pub) (macros := macros) s m seven width table length
  obtain ⟨fs,z,next,hn,hz⟩ := loop_run (pub := pub) (macros := macros) m tasks space rows 0 (Nat.zero_le _) u hu
  refine ⟨_,z,r.seq next,?_,hz⟩
  rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at hn
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedBatchMemory.lean
section

/-! # Chronological live memory in the typed packet task scan

Each task reads the declared public ranges and the delivered opaque box words before
writing its scratch string, compact burst and two call-row columns. Protection of
later reads and earlier results suffices even when read-only inputs overlap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- The four writes of a task leave this particular shared address untouched. -/
def Task.Outside (t : Task) (w a : ℕ) : Prop :=
  (a < t.cell.scratchBase ∨ t.cell.scratchBase+t.cell.payload.length ≤ a) ∧
  (a < t.cell.burstBase ∨ t.cell.burstBase+(t.cell.burst w).length ≤ a) ∧
  a ≠ t.callRow+1 ∧ a ≠ t.callRow+2

/-- Addresses needed before the two writes of the cell argument and the publication stores. -/
def Task.SourceAt (t : Task) (table i a : ℕ) : Prop :=
  (table+7*i ≤ a ∧ a < table+7*i+7) ∨
  (t.cell.descriptorBase ≤ a ∧ a < t.cell.descriptorBase+3*t.cell.chunks.length) ∨
  (t.cell.externalBase ≤ a ∧ a < t.cell.externalBase+t.cell.external.length) ∨
  ∃ c ∈ t.cell.chunks, c.base ≤ a ∧ a < c.endSource

/-- Memory separation needed by the actual chronology of a team batch. -/
structure Allocated (w table count : ℕ) (tasks : ℕ → Task) : Prop where
  /-- Any future source remains available until the reading task starts. -/
  reads : ∀ i j, i < j → j < count → ∀ a, (tasks j).SourceAt table j a → (tasks i).Outside w a
  /-- Publishing the two columns cannot overwrite this task's own output words. -/
  self : ∀ i < count, ∀ k < ((tasks i).cell.burst w).length,
    (tasks i).cell.burstBase+k ≠ (tasks i).callRow+1 ∧ (tasks i).cell.burstBase+k ≠ (tasks i).callRow+2
  /-- Later tasks preserve the actual packed output and the two published argument fields. -/
  output : ∀ i j, i < j → j < count → ∀ a,
    ((tasks i).cell.burstBase ≤ a ∧ a < (tasks i).cell.burstBase+((tasks i).cell.burst w).length) ∨
      a = (tasks i).callRow+1 ∨ a = (tasks i).callRow+2 → (tasks j).Outside w a

private theorem write_other {w : ℕ} (t : Task) (m : Memory w) (a : ℕ) (h : t.Outside w a) :
    t.publish (t.cell.image m) a = m a := by
  obtain ⟨scratch,burst,first,last⟩ := h
  rw [Task.publish,Function.update_of_ne last,Function.update_of_ne first,CellPacket.Task.image,
    putWords_outside _ _ _ _ burst,putWords_outside _ _ _ _ (by simpa only [List.length_map] using scratch)]

/-- A word is preserved through any number of intervening tasks that do not write its address. -/
theorem preserve {w : ℕ} (m : Memory w) (tasks : ℕ → Task) {i j : ℕ} (ij : i ≤ j) (a : ℕ)
    (h : ∀ k, i ≤ k → k < j → (tasks k).Outside w a) :
    written m tasks j a = written m tasks i a := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases last : i = j+1
    · rw [last]
    · rw [written,write_other _ _ _ (h _ (by omega) (by omega))]
      exact ih (by omega) (fun k hk hj => h k hk (by omega))

/-- Originally supplied public task rows, chunk descriptors, private box data and
external assignment bits are still present on entry to each task of an allocated scan. -/
theorem Allocated.live {w table count : ℕ} {tasks : ℕ → Task} (layout : Allocated w table count tasks)
    (m : Memory w) (init : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (i : ℕ) (hi : i < count) :
    (tasks i).Stored (written m tasks i) table i ∧ (tasks i).cell.Stored (written m tasks i) := by
  obtain ⟨row,src⟩ := init i hi
  have keep (a : ℕ) (h : (tasks i).SourceAt table i a) : written m tasks i a = m a :=
    preserve m tasks (i := 0) (Nat.zero_le _) a (fun k _ hk => layout.reads k i hk hi a h)
  have field (k : ℕ) (hk : k < 7) : written m tasks i (table+7*i+k) = m (table+7*i+k) :=
    keep _ (.inl ⟨by omega,by omega⟩)
  constructor
  · unfold Task.Stored
    simp only [show written m tasks i (table+7*i)=m (table+7*i) from field 0 (by decide),
      field 1 (by decide),field 2 (by decide),field 3 (by decide),field 4 (by decide),
      field 5 (by decide),field 6 (by decide)]
    exact row
  · constructor
    · intro j
      have hj := j.isLt.trans_eq (CellPacket.descriptors_length _)
      change (written m tasks i ((tasks i).cell.descriptorBase+j.val)).val = _
      rw [keep _ (.inr (.inl ⟨by omega,by omega⟩))]
      exact src.descriptors j
    · intro c hc
      have k (a : ℕ) (lo : c.base ≤ a) (high : a < c.endSource) :
          readings (written m tasks i) a = readings m a :=
        congrArg Fin.val (keep a (.inr (.inr (.inr ⟨c,hc,lo,high⟩))))
      have input := src.chunks c hc
      cases c with
      | words base xs =>
        intro j
        rw [k (base+j.val) (Nat.le_add_right ..) (by simp [CellPacket.Chunk.endSource])]
        exact input j
      | box base h bs =>
        obtain ⟨size,head,body⟩ := input
        refine ⟨size,fun j => ?_,fun j => ?_⟩
        · rw [k (base+j.val) (Nat.le_add_right ..) (by dsimp [CellPacket.Chunk.endSource]; have := j.isLt; omega)]
          exact head j
        · rw [k (base+h+j.val) (by dsimp [CellPacket.Chunk.base]; omega)
            (by dsimp [CellPacket.Chunk.endSource]; have := j.isLt; omega)]
          exact body j
    · intro j hj
      rw [keep _ (.inr (.inr (.inl ⟨by omega,by omega⟩)))]
      exact src.external j hj

/-- At the end of the whole scan the true published registers and all words they name
still equal the output of the corresponding physical task. -/
theorem Allocated.output_words {w table count : ℕ} {tasks : ℕ → Task}
    (layout : Allocated w table count tasks) (m : Memory w) (i : ℕ) (hi : i < count)
    (room : (tasks i).cell.Room w) :
    let t := tasks i
    let mt := written m tasks count
    (mt (t.callRow+1)).val = t.cell.burstBase ∧ (mt (t.callRow+2)).val = (t.cell.burst w).length ∧
      TeamRAM.previous mt (.burst (mt (t.callRow+1)).val (mt (t.callRow+2)).val) = t.cell.burst w := by
  let t := tasks i
  let xs := t.cell.burst w
  let mt := written m tasks count
  have saved (a : ℕ) (ha : (t.cell.burstBase ≤ a ∧ a < t.cell.burstBase+xs.length) ∨
        a = t.callRow+1 ∨ a = t.callRow+2) : mt a = t.publish (t.cell.image (written m tasks i)) a :=
    preserve m tasks (i := i+1) hi a (fun j hj hk => layout.output i j (by omega) hk a ha)
  have baseFit : t.cell.burstBase < 2^w := by
    have size := room.burstFit
    have h : 0 < xs.length := by
      change 0 < (CompactFrame.pack w t.cell.payload).length
      rw [CompactFrame.length_pack,Nat.div_pos_iff]
      have := room.positive; omega
    change t.cell.burstBase + xs.length ≤ 2^w at size
    omega
  have ptr : (mt (t.callRow+1)).val=t.cell.burstBase := by
    rw [saved _ (.inr (.inl rfl)),Task.publish,Function.update_of_ne (by omega),Function.update_self]
    exact DiagonalResidueRAM.word_val _ _ baseFit
  have cnt : (mt (t.callRow+2)).val=xs.length := by
    rw [saved _ (.inr (.inr rfl)),Task.publish,Function.update_self]
    exact DiagonalResidueRAM.word_val _ _ room.countFit
  refine ⟨ptr,cnt,?_⟩
  change TeamRAM.previous mt (.burst (mt (t.callRow+1)).val (mt (t.callRow+2)).val) = xs
  rw [ptr,cnt]
  change List.ofFn (fun k : Fin xs.length => mt (t.cell.burstBase+k.val)) = xs
  have val (k : Fin xs.length) : mt (t.cell.burstBase+k.val) = xs[k] := by
    rw [saved _ (.inl ⟨by omega,by have := k.isLt; omega⟩)]
    have h := layout.self i hi k k.isLt
    rw [Task.publish,Function.update_of_ne h.2,Function.update_of_ne h.1,CellPacket.Task.image]
    exact putWords_read ..
  simp_rw [val]
  exact List.ofFn_getElem ..

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATypedBatchEntry.lean
section

/-! # Loading the typed argument directory from the live evaluator frame

Slot 30 gives the word width. Slots 89 and 90 hold this team's task array and
its current row count. A zero count falls through without calling a cell writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM

/-- Fetch the three physical frame operands before any task-array access. -/
def loadDirectory : Code := .block [
  readFrame 40 62 63 30, readFrame 41 62 63 89, readFrame 42 62 63 90]

/-- The native argument-preparation stage on the common evaluator ABI. -/
def entry : Code := .seq loadDirectory scan

/-- The ABI loader visits the actual shared frame and leaves every other word intact. -/
theorem loadDirectory_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+90 < 2^w) :
    ∃ es t, Runs pub macros loadDirectory s m es t m ∧ traceCost es ≤ loadDirectory.slots ∧
      (t 40).val=(m ((pub 0).val+30)).val ∧ (t 41).val=(m ((pub 0).val+89)).val ∧
      (t 42).val=(m ((pub 0).val+90)).val := by
  have safe : loadDirectory.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [loadDirectory,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOp,addressOpFits,readings]
    omega
  obtain ⟨es,t,run,cost,h⟩ := loadDirectory.runReadOnly pub macros m s safe
  refine ⟨es,t,run,cost,?_⟩
  change readings t 40=_ ∧ readings t 41=_ ∧ readings t 42=_
  rw [h]
  simp (config := {decide := true}) [loadDirectory,Code.block,readFrame,Code.evalNat,addressOp,readings]

/-- On a populated, allocated task table, the real ABI entry writes every packed
argument and publishes its start and length to the associated owner row. -/
theorem entry_run {w table count : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (tasks : ℕ → Task) (frame : (pub 0).val+90 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (base : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (space : table+7*count ≤ 2^w)
    (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w) :
    ∃ es t, Runs pub macros entry s m es t (written m tasks count) ∧
      traceCost es ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      Ready table count count t := by
  obtain ⟨gs,u,r,h,hw,hb,hl⟩ := loadDirectory_run pub macros s m frame
  have rows := layout.live m source
  obtain ⟨fs,z,next,hn,hz⟩ := scan_run (pub := pub) (macros := macros) u m tasks (by omega)
    (hw.trans width) (hb.trans base) (hl.trans len) space (fun i hi =>
      ⟨(rows i hi).1,(room i hi).1,(rows i hi).2,(room i hi).2⟩)
  refine ⟨_,z,r.seq next,?_,hz⟩
  rw [show traceCost (gs++fs) = traceCost gs+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNative.lean
section

/-! # Native serialization of a cell's sorted live exterior intervals

Registers 21 and 22 delimit the consecutive three-word descriptors. Register
23 holds the logical supplied width, registers 24 and 25 delimit the report
tail by base and length, and register 20 addresses the next output bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode

/-- The quotient loop writes a prefix-free gap count in little-endian order. -/
def gap : Code := .seq (.whileLt 0 16 (digit false)) CellPacketCopy.appendOne

/-- The live data is a prefix-free word even when it is empty. -/
def value : Code := .seq (CellPacketCopy.copy true) CellPacketCopy.appendOne

/-- Read one actual descriptor, determine the gap since the previous interval,
advance the descriptor address, and remember the new exclusive logical end. -/
def loadSpan : Code := .block [.load 27 21,.binary .add 21 21 1,.load 14 21,
  .binary .add 21 21 1,.load 28 21,.binary .add 21 21 1,.binary .add 15 14 28,
  .binary .sub 16 27 26,.binary .add 26 27 28]

/-- Emit one continuation marker, one gap and one actual live interval. -/
def span : Code := .seq loadSpan (.seq (emit false 1) (.seq gap value))

/-- Address the raw report tail and compute the final gap count. -/
def loadTail : Code := .block [.copy 14 24,.binary .add 15 24 25,.binary .sub 16 23 26]

/-- Terminate the interval list and transport the report bits in their original order. -/
def finish : Code := .seq loadTail (.seq (emit false 0) (.seq gap (CellPacketCopy.copy false)))

/-- Initialize the constants and empty logical prefix. -/
def initRegs : Code := .block [.constant 0 0,.constant 1 1,.constant 18 2,.constant 26 0]

/-- The complete exterior pass for one owned cell. -/
def write : Code := .seq initRegs (.seq (.whileLt 21 22 span) finish)

/-- The writer returns to its caller and performs ordinary unsigned steps only. -/
theorem ordinary : write.deterministic=true ∧ write.withoutAccept=true := by decide

/-- The outer scan can retain all of its state in the upper registers. -/
theorem keeps_high : ∀ j : Reg, 40 ≤ j.val → write.keeps j=true := by decide

/-- Exact effect of appending an uncompressed list of encoded output bits. -/
structure Output (input : NatState) (bits : List Bool) (z : NatState) : Prop where
  /-- Exclusive write position. -/
  cursor : z.reg 20 = input.reg 20 + bits.length
  /-- All of shared memory, including preservation outside the output interval. -/
  memory : z.mem = putDigits input.mem (input.reg 20) bits

theorem Output.append {u v z : NatState} {bs cs : List Bool} (hu : Output u bs v)
    (hv : Output v cs z) : Output u (bs++cs) z :=
  ⟨by rw [hv.cursor,hu.cursor,List.length_append,Nat.add_assoc],
   by rw [hv.memory,hu.memory,hu.cursor,putDigits_append]⟩

/-- The output interval remains disjoint from a later source interval when it
is split into a prefix and a suffix. -/
theorem split_apart {a n b k l : ℕ} (h : CompactWrite.Disjoint a n b (k+l)) :
    CompactWrite.Disjoint a n b k ∧ CompactWrite.Disjoint a n (b+k) l := by
  rcases h with h | h
  · exact ⟨Or.inl h,Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

/-- Source words in a disjoint interval survive every emitted prefix. -/
theorem Output.unchanged {u z : NatState} {bs : List Bool} (effect : Output u bs z)
    {a n i : ℕ} (apart : CompactWrite.Disjoint a n (u.reg 20) bs.length) (hi : i<n) :
    z.mem (a+i)=u.mem (a+i) := by
  rw [effect.memory,putDigits_outside _ _ _ _ (by rcases apart with h | h <;> omega)]

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI

end
