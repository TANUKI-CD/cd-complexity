-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameCircuit
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedPackedBudget
import OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IntegralIndependentSetFamily
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
import OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedVerifierAssembly.lean
section

/-! # The full clock, final sign and parse check in the Boolean verifier -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine ExactQuantumFactoring

noncomputable section

abbrev frameWidth (n r : ℕ) := Fintype.card (FrameWire n r)

variable {n h : ℕ}

private def startCircuit (n h r : ℕ) : BooleanNetwork (n+h) (frameWidth n r) :=
  (BooleanNetwork.select (Fin.castAdd h : Fin n → Fin (n+h))).comp (initialFrameCircuit n r)

private theorem start_eval (r : ℕ) (x : Basis n) (g : Basis h) :
    (startCircuit n h r).eval (Fin.append x g) = (Frame.initial x).encodeBits := by
  rw [startCircuit, BooleanNetwork.eval_comp, BooleanNetwork.eval_select]
  have e : Fin.append x g ∘ Fin.castAdd h = x := by funext i; simp
  rw [e, initialFrameCircuit_eval]

private def readoutCircuit (accept : BooleanNetwork (n+h) 1) :
    BooleanNetwork ((n+h)+frameWidth n 0) 2 :=
  let left := BooleanNetwork.select (Fin.castAdd (frameWidth n 0) : Fin (n+h) → _)
  let sign (o : Output) := BooleanNetwork.bit
    (Fin.natAdd (n+h) (Fintype.equivFin (FrameWire n 0) (.inl (.inl o))))
  BooleanNetwork.vector ![(left.comp accept).band (sign .pos), (left.comp accept).band (sign .neg)]

private theorem readout_score (accept : BooleanNetwork (n+h) 1) (imm : Basis (n+h))
    (bits : Basis (frameWidth n 0)) :
    let out := (readoutCircuit accept).eval (Fin.append imm bits)
    ((if out 0 then (1 : ℤ) else 0) - (if out 1 then 1 else 0)) =
      if accept.eval imm 0 then
        (if bits (Fintype.equivFin (FrameWire n 0) (.inl (.inl .pos))) then 1 else 0) -
        (if bits (Fintype.equivFin (FrameWire n 0) (.inl (.inl .neg))) then 1 else 0)
      else 0 := by
  have e : Fin.append imm bits ∘ Fin.castAdd (frameWidth n 0) = imm := by funext i; simp
  cases ha : accept.eval imm 0 <;> simp [readoutCircuit, BooleanNetwork.eval_comp, e, ha]

private theorem frame_score (f : Frame n 0) :
    ((if f.encodeBits (Fintype.equivFin (FrameWire n 0) (.inl (.inl .pos))) then (1 : ℤ) else 0) -
      (if f.encodeBits (Fintype.equivFin (FrameWire n 0) (.inl (.inl .neg))) then 1 else 0)) =
      f.output.value := by
  cases he : f.control with
  | inl o => cases o <;> simp [Frame.encode, Frame.output, he, Output.value]
  | inr q => simp [Frame.encode, Frame.output, he, Output.value]

variable (step : (r : ℕ) → BooleanNetwork ((n+h+1)+frameWidth n (r+1)) (frameWidth n r))

private theorem unroll_encoded (imm : Basis (n+h)) (t : Table n)
    (hs : ∀ r b (f : Frame n (r+1)), f.bounded →
      SignedFrame.tickEval (frameWidth n) step r imm b f.encodeBits = (f.tick t b).encodeBits)
    (r : ℕ) (b : Basis r) (f : Frame n r) (hf : f.bounded) :
    SignedFrame.run (frameWidth n) (SignedFrame.tickEval _ step) imm r b f.encodeBits =
      (Frame.run t r b f).encodeBits := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [SignedFrame.run, hs _ _ f hf, Frame.run, ih _ _ (Frame.bounded_tick ..)]

/-- Compile the full clock and reject all inputs with an invalid parse certificate. -/
def fullVerifier (accept : BooleanNetwork (n+h) 1) : BooleanNetwork (n+(h+n^100)) 2 :=
  SignedFrame.withCertificate (frameWidth n) step (n^100)
    (startCircuit n h (n^100)) (readoutCircuit accept)

/-- Over the valid parse certificate the signed count is the original path sum.
All other certificates contribute zero through the final two output gates. -/
theorem fullVerifier_coefficient (accept : BooleanNetwork (n+h) 1)
    (table : Basis h → Table n)
    (sound : ∀ x g, accept.eval (Fin.append x g) 0 = true →
      ProgramCode.decode (List.ofFn x) = some (table g).program)
    (unique : ∀ (x : Basis n) (p : Program), ProgramCode.decode (List.ofFn x) = some p →
      ∃! g : Basis h, accept.eval (Fin.append x g) 0 = true)
    (tick : ∀ x g, accept.eval (Fin.append x g) 0 = true →
      ∀ r b (f : Frame n (r+1)), f.bounded →
      SignedFrame.tickEval (frameWidth n) step r (Fin.append x g) b f.encodeBits =
        (f.tick (table g) b).encodeBits) (x : Basis n) :
    BooleanChoice.pathCoefficient (fullVerifier step accept) x = signedWitness x := by
  classical
  rw [fullVerifier, SignedFrame.pathCoefficient_withCertificate]
  simp_rw [readout_score]
  cases hd : ProgramCode.decode (List.ofFn x) with
  | none =>
    have bad (g : Basis h) : accept.eval (Fin.append x g) 0 = false := by
      cases he : accept.eval (Fin.append x g) 0
      · rfl
      · exact by cases hd.symm.trans (sound x g he)
    simp [bad, signedWitness, hd]
  | some p =>
    obtain ⟨g, hg, hall⟩ := unique x p hd
    rw [Finset.sum_eq_single g]
    · simp only [hg, ↓reduceIte, start_eval, unroll_encoded step _ (table g) (tick x g hg)
        _ _ _ (Frame.bounded_initial x), frame_score, sum_run_eq_signedWitness _ _ (sound x g hg)]
    · intro g' _ hne
      have bad : accept.eval (Fin.append x g') 0 = false := by
        cases he : accept.eval (Fin.append x g') 0
        · rfl
        · exact (hne (hall g' he)).elim
      simp [bad]
    · simp

/-- Each compiled tick is used once. Parsing is tested at both signed output wires. -/
theorem fullVerifier_count (accept : BooleanNetwork (n+h) 1) :
    (fullVerifier step accept).net.count ≤ frameWidth n (n^100) +
      (∑ r : Fin (n^100), (step r.val).net.count) + 2*(accept.net.count+1) := by
  rw [fullVerifier, SignedFrame.withCertificate_count]
  have hstart : (startCircuit n h (n^100)).net.count ≤ frameWidth n (n^100) := by
    simpa [startCircuit, BooleanNetwork.count_comp] using initialFrameCircuit_count n (n^100)
  have hend : (readoutCircuit accept).net.count = 2*(accept.net.count+1) := by
    simp [readoutCircuit, BooleanNetwork.count_comp, Fin.sum_univ_two, two_mul]
  rw [hend]
  omega

end
end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedVerifierFamily.lean
section

/-! # Assembling polynomial-size families of clocked signed verifiers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram
open ExactQuantumFactoring Filter

/-- Polynomial bounds for parsing and a single local tick suffice for the
full verifier. The tick estimate is used only inside the actual clock. -/
theorem polynomialSignedVerifier_of_fullVerifier
    (accept : (n : ℕ) → BooleanNetwork (n+Hot.decodeGuessWidth n) 1)
    (step : (n r : ℕ) → BooleanNetwork ((n+Hot.decodeGuessWidth n+1)+frameWidth n (r+1)) (frameWidth n r))
    {P a C b : ℕ}
    (haccept : ∀ᶠ n : ℕ in atTop, (accept n).net.count ≤ P*(n+2)^a)
    (hstep : ∀ᶠ n : ℕ in atTop, ∀ r < n^100, (step n r).net.count ≤ C*(n+r+2)^b)
    (hcoeff : ∀ᶠ n : ℕ in atTop, ∀ x, BooleanChoice.pathCoefficient (fullVerifier (step n) (accept n)) x =
      signedWitness x) : BooleanChoice.PolynomialSignedVerifier := by
  refine ⟨3000+C*4^b+2*P*3^a, 100*(4+a+b), by omega, by positivity, ?_⟩
  filter_upwards [haccept, hstep, hcoeff, eventually_ge_atTop 1] with n hparse ht hc hn
  exact ⟨Hot.decodeGuessWidth n + n^100, fullVerifier (step n) (accept n),
    verifierBudget_le hn (fun r => (step n r.val).net.count) (Hot.decodeGuessWidth_le_cubic n)
      hparse (fun r => ht r r.isLt) (fullVerifier_count (step n) (accept n)), hc⟩

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TreeIndependentSetHardness.lean
section

/-! # The signed universal verifier and independent-set hardness in the Tree case

The circuit checks a unique program encoding and unrolls the original clock.
Its signed counts are the coefficients of the specified integral family.
Consequently the graph lower bound follows directly from the companion's
border-stretch implication for a two-dimensional shortening.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter
open SignedProgram

/-- The signed verifier is a concrete family of bounded-fan-in Boolean circuits. -/
theorem polynomialSignedVerifier : BooleanChoice.PolynomialSignedVerifier := by
  apply polynomialSignedVerifier_of_fullVerifier Hot.parseNet packedStep
    (P := 1000000) (a := 6) (C := 100000) (b := 6)
  · exact Eventually.of_forall Hot.parseNet_count
  · exact Eventually.of_forall fun n r _ => packedStep_count n r
  · apply Eventually.of_forall
    intro n x
    apply fullVerifier_coefficient (packedStep n) (Hot.parseNet n) Hot.tableOfBits
    · exact fun _ _ h => Hot.parseNet_decode h
    · intro y p hp
      obtain ⟨g,⟨hg,_⟩,_⟩ := (Hot.unique_parse y p).mp hp
      exact ⟨g,hg,fun _ h => Hot.parse_guesses_equal h hg⟩
    · exact fun y g hg _ b f hf => packedStep_eval y g b f (Hot.parseNet_wellCoded hg) hf

/-- The concrete universal verifier transfers the degree-component border-size
stretch to homogeneous bipartite independent-set polynomials of maximum degree three. -/
theorem hardSubcubicGrids_of_witness_stretch {F : Type*} [Field F] {ε : ℝ}
    (hε : 0 < ε) (hard : SignedWitnessHardness F ε) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ :=
  BooleanChoice.hardSubcubicGrids_of_signedVerifier polynomialSignedVerifier hε hard

/-- A Tree wire metric gives the two-dimensional profiled shortening. Applying
the signed-witness border-stretch theorem yields the hard graph family. -/
theorem hardSubcubicGrids_of_shortening_stretch {F : Type*} [Field F]
    (tree : ¬ HasNonTreeWireMetric F)
    (stretch : Crossing.HasProfileShortening F 2 → ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness F ε) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ := by
  obtain ⟨ε,hε,hard⟩ := stretch (hasProfileShortening_of_tree tree)
  exact hardSubcubicGrids_of_witness_stretch hε hard

/-- The same graphs work in every field, with stretch exponents transferred
through one absolute polynomial growth exponent. -/
theorem exists_integral_gridFamily :
    ∃ (b : ℕ) (G : (N : ℕ) → SubcubicGrid N), 0 < b ∧
      ∀ (F : Type*) [Field F] {ε δ : ℝ}, 0 < ε → 0 < δ → δ < ε / b → SignedWitnessHardness F ε →
        ∀ᶠ N : ℕ in atTop, DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ))
          (IndependentSetGrid.polynomial (R := F) (G N).edge) :=
  IndependentSetGraph.exists_gridFamily_of_signedVerifier polynomialSignedVerifier

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BorderStretchConsequences.lean
section

/-! # The matrix theorems from the companion border-stretch lemma

In the tree case, the two-dimensional crossing can be shortened. Border
stretch makes one family of subcubic bipartite independent-set grids hard,
while planar compression gives small exact programs for those same grids.
The contradiction yields a finite non-tree witness in the reference field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

/-- Dimension two of border stretch suffices to exclude the tree phase. -/
theorem hasNonTreeWireMetric_of_borderStretch (K : Type) [Field K] [Infinite K]
    (stretch : Crossing.HasProfileShortening K 2 → ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) :
    HasNonTreeWireMetric K := by
  by_contra tree
  obtain ⟨δ,hδ,hard⟩ := hardSubcubicGrids_of_shortening_stretch tree stretch
  exact tree (hasNonTreeWireMetric_of_hardSubcubicGrids hδ hard)

/-- The plane and all three finite rank bounds in every field of the characteristic
follow from the two-dimensional border stretch in a single infinite reference field. -/
theorem matrix_theorems_of_borderStretch (K : Type) [Field K] [Infinite K]
    (stretch : Crossing.HasProfileShortening K 2 → ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε)
    (F : Type*) [Field F] (hchar : ringChar K = ringChar F) :
    HasNonTreeWireMetric F ∧ RectangularRankBound F ∧ 3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧
      3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have h := hasNonTreeWireMetric_of_borderStretch K stretch
  exact ⟨(hasNonTreeWireMetric_iff_of_ringChar_eq hchar).mp h,
    rank_and_exponent_of_nonTreeWireMetric h F hchar⟩

/-- A small algebraically closed reference field exists for every characteristic. -/
theorem exists_algebraicallyClosed_reference {p : ℕ} (hp : p.Prime ∨ p = 0) :
    ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K p := by
  rcases hp with hp | rfl
  · let : Fact p.Prime := ⟨hp⟩
    exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance, inferInstance⟩
  · exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CompanionGeometry.lean
section

/-! # Geometric alternatives at the graph interface of the companion stretch theorem -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter HyperbolicObstruction

/-- A two-dimensional profile shortening forces a hard subcubic grid in the tree case.
Tree compression then supplies a non-tree spectral metric. -/
theorem hasNonTreeWireMetric_of_profile_grid_stretch (K : Type) [Field K] [Infinite K]
    (stretch : Crossing.HasProfileShortening K 2 → ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids K δ) :
    HasNonTreeWireMetric K := by
  by_contra tree
  obtain ⟨δ, pos, hard⟩ := stretch (hasProfileShortening_of_tree tree)
  exact tree (hasNonTreeWireMetric_of_hardSubcubicGrids pos hard)

/-- The unbounded-dimensional flat case supplies the finite Gaussian tests. A missing
flat supplies the positive-width paid crossing of the companion manuscript. -/
theorem gaussianMatrixTest_or_profile_shortening (K : Type) [Field K] :
    GaussianMatrixTest K ∨ ∃ D : ℕ, 2 ≤ D ∧ Crossing.HasProfileShortening K D := by
  classical
  have curvature : ∀ (X : Type) [MetricSpace X] [CompleteSpace X], SpectralPlacementPrices K X →
      IsGeodesic X → CATZero X := fun _ _ _ Q hg => Q.catZero hg
  by_cases flat : ∀ D : ℕ, 2 ≤ D → Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D)))
  · left
    apply gaussianMatrixTest_of_unbounded_student
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 2] with D hD
    exact studentMatrixTest_of_spectral_flat K curvature hD (flat D hD)
  · right
    obtain ⟨D, failed⟩ := not_forall.mp flat
    have hD : 2 ≤ D := Classical.byContradiction fun small => failed fun good => (small good).elim
    have missing : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D))) :=
      fun present => failed fun _ => present
    obtain ⟨m, hm, shortening⟩ := shortenedCrossing_of_no_flat K hD
      (hasSpectralAxisExtensions_of_curvature K curvature D) missing
    exact ⟨D, hD, shortening.hasProfileShortening hD hm⟩

end SpectralBooks
end LinearAlgebra
end OAI

end
