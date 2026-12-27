-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.SpectralFlatRigidity
import OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnWord
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.CompleteMapLabelsPatchTransport
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import OAI.LinearAlgebra.SpectralBooks.NonTreePlane
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangleTable

-- OAI/LinearAlgebra/SpectralBooks/SpectralAxisComparison.lean
section

/-!
# The missing-flat witness for a normalized spectral point

The finite point is a semiring homomorphism monotone for actual tensor restriction.
The CAT(0) extension retains every old tensor price. Its distance on a binary
wire is consequently the logarithm of the original homomorphism's value, and
the price of the entire crossing is the sum of its diameter distances.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section
namespace Crossing

open SiteTensor HyperbolicObstruction

variable {F X : Type*} [Field F] [MetricSpace X]

private theorem diagonal_coeff_ne_zero {I : Type} [Fintype I] [Nonempty I] :
    (Raw.diagonal I F (Fin 2)).coeff ≠ 0 := by
  intro h
  let i : I := Classical.choice inferInstance
  have hh := congrFun h (fun _ => (0 : Fin 2))
  change (Raw.diagonal I F (Fin 2)).coeff (fun _ => (0 : Fin 2)) = (0 : F) at hh
  rw [Raw.diagonal_coeff_at i] at hh
  simp at hh

/-- The wire distance in a price-preserving extension agrees with the
original normalized point's log price on the two sites. -/
theorem dist_eq_wire_price {I : Type} [Fintype I] [Nonempty I]
    (φ : normalizedSpectrum (fun a b : TensorClass.{0} I F => a ≤ b))
    (P : SpectralPlacementPrices F X) (y : I → X)
    (hold : ∀ T : Raw.{0} I F, T.coeff ≠ 0 → P.price T y = Real.logb 2 (φ.val (ofRaw T) : ℝ))
    (e : Wire I) :
    dist (y e.left) (y e.right) = Real.logb 2
      (φ.val (ofRaw (({e with width := 1} : Wire I).raw F)) : ℝ) := by
  let σ : Fin 2 → I := ![e.left, e.right]
  let B := Raw.diagonal (Fin 2) F (Fin 2)
  calc
    dist (y e.left) (y e.right) = P.price B (y ∘ σ) := by
      simpa only [σ, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, B] using (P.wire (y ∘ σ)).symm
    _ = P.price (B.group σ) y := P.group B σ y
    _ = Real.logb 2 (φ.val (ofRaw (B.group σ)) : ℝ) :=
      hold _ ((B.group_ne_zero_iff _).2 diagonal_coeff_ne_zero)
    _ = _ := by rw [Wire.ofRaw_binary_eq_group_diagonal]

/-- The strict spectral inequality used in the missing-flat branch,
specialized to the actual tensor semiring on the marked Euclidean sites.
The realization hypothesis is precisely the extension of this finite
point into a CAT(0) space while retaining its old prices. -/
theorem exists_strict_wire_of_missing_flat {D : ℕ} (hD : 0 < D)
    (φ : normalizedSpectrum (fun a b : TensorClass.{0} (AxisSite D) F => a ≤ b))
    (P : SpectralPlacementPrices F X) (hcat : CATZero X) (y : AxisSite D → X)
    (hold : ∀ T : Raw.{0} (AxisSite D) F, T.coeff ≠ 0 →
      P.price T y = Real.logb 2 (φ.val (ofRaw T) : ℝ))
    (hmissing : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin D)))) :
    ∃ e : AxisPair D, Real.logb 2 (φ.val (ofRaw (crossingRaw F D 1)) : ℝ) <
      (2 * D / axisLength e) * Real.logb 2 (φ.val (ofRaw ((axisWire e 1).raw F)) : ℝ) := by
  have hdiag : 0 < P.price (Raw.diagonal _ F (Fin 2)) y := by
    rw [hold _ diagonal_coeff_ne_zero, ofRaw_diagonal_fin_eq_natCast]
    change 0 < Real.logb 2 ((normalizedSpectrum.toRingHom φ) (2 : TensorClass.{0} (AxisSite D) F) : ℝ)
    norm_num [map_ofNat, Real.logb_self_eq_one]
  obtain ⟨e, he⟩ := exists_pair_of_no_spectral_flat P hcat hD y hdiag hmissing
  refine ⟨e, ?_⟩
  rw [logb_crossingRaw_one_eq_sum]
  have hsum : diameterSum y =
      ∑ i, Real.logb 2 (φ.val (ofRaw ((diameterWire i 1).raw F)) : ℝ) :=
    Finset.sum_congr rfl fun i _ => dist_eq_wire_price φ P y hold (diameterWire i 1)
  rw [hsum] at he
  exact he.trans_eq (congrArg ((2 * (D : ℝ) / axisLength e) * ·)
    (dist_eq_wire_price φ P y hold (axisWire e 1)))

end Crossing
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarCertSize/PlanarCertificateSize.lean
section

/-! # Size of the base fields in the map certificate

The base data at each vertex consist of its type, eight integers, and three
integers for each of its four port positions. The port positions beyond its
degree have fixed zero fields. Counting all possible padded records gives an
upper bound on the number of base labels even before the local tests run.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarCertSize

open PlanarPatch

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Degree counts ports, so each loop contributes twice. -/
theorem card_ports_le (G : PortGraph V E) {N : ℕ} (hv : Fintype.card V ≤ N)
    (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4) : Fintype.card (E × Bool) ≤ 4*N := by
  calc
    Fintype.card (E × Bool) = Fintype.card ((v : V) × G.Port v) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv fun p : E × Bool => G.vertex p.1 p.2)).symm
    _ = ∑ v, Fintype.card (G.Port v) := Fintype.card_sigma
    _ ≤ ∑ _ : V, 4 := Finset.sum_le_sum fun v _ => hdeg v
    _ ≤ 4*N := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 4 hv

theorem card_edges_le (G : PortGraph V E) {N : ℕ} (hv : Fintype.card V ≤ N)
    (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4) : Fintype.card E ≤ 2*N := by
  have h := card_ports_le G hv hdeg
  simp only [Fintype.card_prod, Fintype.card_bool] at h
  omega

omit [Fintype E] [DecidableEq V] in
/-- An accepted root-distance field is strictly less than the number of vertices. -/
theorem distance_lt_card {G : SimpleGraph V} {r : V} {d : V → ℕ}
    (hG : G.Connected) (hd : DistanceChecks G r d) (v : V) : d v < Fintype.card V := by
  obtain ⟨p,hp⟩ := hG.exists_isPath v r
  rw [hd.eq_dist]
  exact (G.dist_le p).trans_lt hp.length_lt

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The patch name is a vertex name or the fixed zero for unused fields. -/
theorem leastName_le (key : V ↪ ℕ) {N : ℕ} (hk : ∀ v, key v ≤ N) (P : Finset V) :
    leastName key P ≤ N := by
  by_cases hp : P.Nonempty
  · obtain ⟨v,hv⟩ := hp.exists_mem
    simpa [leastName, hp] using
      (Finset.min'_le (P.map key) (key v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩)).trans (hk v)
  · simp [leastName, hp]

omit [Fintype V] [Fintype E] in
/-- Both integers in an accepted partition report are at most the vertex cap. -/
theorem patchRecord_le (key : V ↪ ℕ) (C : Finset V → Finset (Finset V))
    {N : ℕ} {R : Finset V} {rec : V → ℕ × ℕ} (hk : ∀ v, key v ≤ N)
    (hc : RecordsValid key C R N rec) {v : V} (hv : v ∈ R) :
    (rec v).1 ≤ N ∧ (rec v).2 ≤ N := by
  have hpos := (hc.1 v hv).1
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hcheck := hc.2 v hv t (by omega)
  obtain ⟨P, hP, hin⟩ := hcheck.1.mp ht
  exact ⟨(hc.1 v hv).2, (hcheck.2 P hP hin).trans_le (leastName_le key hk P)⟩

/-- Each face's forward-distance field is bounded by the number of darts.
This includes faces traversing repeated vertices. -/
theorem faceDistance_le (G : PortGraph V E) [LinearOrder (E × Bool)]
    {N : ℕ} (hv : Fintype.card V ≤ N) (hdeg : ∀ v, Fintype.card (G.Port v) ≤ 4)
    (φ : Equiv.Perm (E × Bool)) {record : E × Bool → (E × Bool) × ℕ}
    (hc : PlanarFace.Valid φ record) (p : E × Bool) : (record p).2 ≤ 4*N := by
  rw [hc.eq_canonical]
  exact (PlanarFace.forwardDistance_lt_card φ p).le.trans (card_ports_le G hv hdeg)

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The port's recorded minimum is itself a real dart. Its coordinates in
a valid naming therefore satisfy the same cap as every vertex and port name. -/
theorem leastPort_coordinates_le (G : PortGraph V E) (key : V ↪ ℕ) {N : ℕ}
    (hk : ∀ v, key v ≤ N) (number : (v : V) → G.Port v → Fin 4) (p : E × Bool) :
    key (G.vertex p.1 p.2) ≤ N ∧ (number _ ⟨p,rfl⟩).val + 1 ≤ 4 :=
  ⟨hk _, (number _ _).isLt⟩

/-- Scalar fields at a vertex, including the parent port with zero at the root. -/
inductive VertexField
  | distance | parentPort | subtreeSize | preorderName | subtreeEdges | subtreeFaces
  | removalRound | patchName
  deriving DecidableEq

instance : Fintype VertexField :=
  Fintype.ofList [.distance, .parentPort, .subtreeSize, .preorderName,
    .subtreeEdges, .subtreeFaces, .removalRound, .patchName] (by intro f; cases f <;> simp)

/-- Fields attached to each of the four port positions. -/
inductive PortField
  | minimumVertex | minimumPort | forwardDistance
  deriving DecidableEq

instance : Fintype PortField :=
  Fintype.ofList [.minimumVertex, .minimumPort, .forwardDistance] (by intro f; cases f <;> simp)

/-- Root flag, port directions in order (with an unused code), and the
bounded numerical fields. -/
abbrev BaseAlphabet (N : ℕ) :=
  Bool × (Fin 4 → Option Bool) × (VertexField ⊕ (Fin 4 × PortField) → Fin (4*N+1))

theorem baseAlphabet_card (N : ℕ) : Fintype.card (BaseAlphabet N) = 162 * (4*N+1)^20 := by
  have hV : Fintype.card VertexField = 8 := by decide
  have hP : Fintype.card PortField = 3 := by decide
  simp [BaseAlphabet, Fintype.card_sum, hV, hP, ← Nat.mul_assoc]

/-- The polynomial alphabet bound for one base label. It can be composed with
the constant number of entries in the bounded port-walk view. -/
theorem baseAlphabet_card_le {N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (BaseAlphabet N) ≤ (2*N)^68 := by
  have h2 : 2 ≤ 2*N := by omega
  have hconst : 162 ≤ (2*N)^8 := (by decide : 162 ≤ 2^8).trans (Nat.pow_le_pow_left h2 8)
  have h4 : 4 ≤ (2*N)^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left h2 2)
  have hfield : 4*N+1 ≤ (2*N)^3 := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (2*N) h4]
  rw [baseAlphabet_card]
  calc
    162 * (4*N+1)^20 ≤ (2*N)^8 * ((2*N)^3)^20 := Nat.mul_le_mul hconst (Nat.pow_le_pow_left hfield 20)
    _ = (2*N)^68 := by rw [← pow_mul, ← pow_add]

/-- A fixed-width binary encoding of the base label needs at most
`68 * ⌈log₂(2N)⌉` bits. -/
theorem baseAlphabet_bits {N : ℕ} (hN : 1 ≤ N) :
    Nat.clog 2 (Fintype.card (BaseAlphabet N)) ≤ 68 * Nat.clog 2 (2*N) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  calc
    Fintype.card (BaseAlphabet N) ≤ (2*N)^68 := baseAlphabet_card_le hN
    _ ≤ (2 ^ Nat.clog 2 (2*N))^68 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := by rw [← pow_mul, Nat.mul_comm 68]

/-- The certificate including every walked-to base label and arrival port
out to radius `2K+2` admits a fixed-width binary encoding. -/
theorem exists_full_view_encoding {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    Nonempty (PortGraph.PortView (BaseAlphabet N) (2*K+2) ↪
      (Fin ((80 * 5^(2*K+2)) * Nat.clog 2 (2*N)) → Bool)) :=
  PortGraph.PortView.exists_bitEncoding (2*K+2) hN (baseAlphabet_card_le hN)

end PlanarCertSize

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/VNP/BorderStretchReduction.lean
section

/-! # Reduction of the border stretch bound to effective pins and the programmed contraction

The two remaining constructions have distinct quantifiers. Descent and residue extraction supply
one bounded entry computation from membership in a parse-map image closure. Shortening has to
simulate every such computation with any specified distinguished index. The program in this
second assertion receives the index and entry routine, without access to the residue vector.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace VNP

open MvPolynomial Filter Matrix

noncomputable section

abbrev Query (n : ℕ) := Fin n → Bool
abbrev Parameter (n s : ℕ) := ParseParameter n (Fin (3*s+3)) (Fin n × Bool)

/-- The full degree-`n` coefficient vector belongs to the closure of the homogeneous parse
map. The descent construction uses all these coefficients in its finite slice equations. -/
def InParseBoundary (k : Type*) [Field k] (n s : ℕ) : Prop :=
  degreeCoefficientVector n (signedWitnessPolynomial (AlgebraicClosure k) n) ∈
    zeroLocus (AlgebraicClosure k) (vanishingIdeal (AlgebraicClosure k)
      (parseImage (AlgebraicClosure k) (Fin n × Bool) n s))

/-- Source and target for the polynomial substitution before any geometric wiring changes. -/
def queryPolynomial (E : Type*) [Field E] {n : ℕ} (s : ℕ) (x : Query n) :
    MvPolynomial (Parameter n s) E := map (Int.castRingHom E) (signedQueryCoordinate s x)

variable {k E : Type*} [Field k] [Field E] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    {σ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single signed counting machine and advice string compute every requested prime-field
entry. The address encoding and the bit and step budgets are fixed before a table is supplied.
The `0,1` machines of the residue-pins lemma are instances of these signed computations. -/
def EntryRoutine (address : (σ →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ)
    (W : (σ →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)) : Prop :=
  ∃ (program : SignedMachine.Program) (advice : List Bool), ProgramCode.WellFormed program ∧
    (ProgramCode.encode program).length + advice.length ≤ bits ∧
    ∀ μ : σ →₀ ℕ, μ.degree ≤ L → ∀ a i j,
      W μ a i j = (SignedMachine.pathSum program
        (ProgramCode.encode program ++ advice ++ address μ a i j) steps : ZMod p)

variable (E) (n s : ℕ) (ι)

/-- The arithmetic assertion furnished by the effective residue-pins construction for the
integral parse coordinates. The distinguished nonzero index is chosen only after the vector. -/
def HasEffectiveQueryPins
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) : Prop :=
  ∃ (W : (Parameter n s →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)) (Ω : ι → ZMod p),
    Ω ≠ 0 ∧ EntryRoutine address L bits steps W ∧
    ∀ G : MvPolynomial (Query n) (ZMod p), (aeval (queryPolynomial E s) G).totalDegree ≤ L →
      pinMatrix W (aeval (queryPolynomial E s) G) *ᵥ Ω =
        eval (fun x => (signedWitness x : ZMod p)) G • Ω

/-- The weighted program assertion for all entry routines within the fixed budgets.
`assign i` labels precisely the retained terms in the expanded contraction for row `i`. -/
def CanProgramWeightedContraction
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) : Prop :=
  ∀ (W : (Parameter n s →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)),
    EntryRoutine address L bits steps W → ∀ H : ι,
    ∃ (G : ι → MvPolynomial (Query n) (ZMod p)) (count : ι → ℕ)
      (μ : (i : ι) → Fin (count i) → Parameter n s →₀ ℕ) (a : (i : ι) → Fin (count i) → E),
      (∀ i, (aeval (queryPolynomial E s) (G i)).totalDegree ≤ L) ∧
      (∀ i, aeval (queryPolynomial E s) (G i) = ∑ e, monomial (μ i e) (a i e)) ∧
      ∀ j, eval (fun x => (signedWitness x : ZMod p)) (G j) = (if j = H then 1 else 0) +
        ∑ i, ∑ e, W (μ i e) (a i e) i j

/-- One effective residue readout rules out the corresponding universal programmed contraction. -/
theorem effectivePins_exclude_programmedContraction
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ)
    (hpins : HasEffectiveQueryPins (p := p) E ι n s address L bits steps) :
    ¬ CanProgramWeightedContraction (p := p) E ι n s address L bits steps := by
  classical
  intro hprogram
  obtain ⟨W, Ω, hn, hentry, heigen⟩ := hpins
  obtain ⟨H, hH⟩ : ∃ i, Ω i ≠ 0 := by simpa [funext_iff] using hn
  obtain ⟨G, count, μ, a, hdeg, hexp, hpr⟩ := hprogram W hentry H
  exact boundary_program_impossible W Ω H hH (queryPolynomial E s) _ G L hdeg heigen _ μ a hexp hpr

/-- When descent yields effective pins from the image closure and shortening supplies the
program, the size bound fails for the actual signed witness at this length. -/
theorem signedWitness_size_gt_of_programmed_pins
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) (hn : 0 < n)
    (hdescent : InParseBoundary k n s → HasEffectiveQueryPins (p := p) E ι n s address L bits steps)
    (hprogram : CanProgramWeightedContraction (p := p) E ι n s address L bits steps) :
    s < degreeBorderSize n (signedWitnessPolynomial k n) := by
  by_contra! hs
  exact effectivePins_exclude_programmedContraction E ι n s address L bits steps
    (hdescent (signedWitness_mem_parseClosure k hn hs)) hprogram

/-- Excluding the parse boundary at the manuscript's integer budget gives the real
stretched-exponential degree-component lower bound at every sufficiently large length. -/
theorem signedWitnessHardness_of_excluded_parseBoundaries (k : Type*) [Field k] (ε : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ¬ InParseBoundary k n ⌊(2 : ℝ) ^ ((n : ℝ) ^ ε)⌋₊) :
    SignedWitnessHardness k ε := by
  filter_upwards [h, eventually_gt_atTop 0] with n h hn
  change _ ≤ (degreeBorderSize n (signedWitnessPolynomial k n) : ℝ)
  apply le_of_lt
  apply (Nat.floor_lt (by positivity)).mp
  apply lt_of_not_ge
  intro hs
  exact h (signedWitness_mem_parseClosure k hn hs)

/-- A fixed finite encoding of the reduction prime, extension-field coefficients, pin indices,
and machine resource limits. The encoding is shared by descent and the programmed simulation. -/
structure PinLayout (n s : ℕ) where
  prime : ℕ
  prime_fact : Fact prime.Prime
  extensionDegree : ℕ
  degree_pos : 0 < extensionDegree
  indices : ℕ
  degreeLimit : ℕ
  adviceBits : ℕ
  steps : ℕ
  address : (Parameter n s →₀ ℕ) → @GaloisField prime prime_fact extensionDegree →
    Fin indices → Fin indices → List Bool

namespace PinLayout

variable {n s : ℕ}

def hasPins (P : PinLayout n s) : Prop :=
  letI := P.prime_fact
  HasEffectiveQueryPins (p := P.prime) (GaloisField P.prime P.extensionDegree)
    (Fin P.indices) n s P.address P.degreeLimit P.adviceBits P.steps

def canProgram (P : PinLayout n s) : Prop :=
  letI := P.prime_fact
  CanProgramWeightedContraction (p := P.prime) (GaloisField P.prime P.extensionDegree)
    (Fin P.indices) n s P.address P.degreeLimit P.adviceBits P.steps

theorem incompatible (P : PinLayout n s) (hpins : P.hasPins) : ¬ P.canProgram := by
  let := P.prime_fact
  exact effectivePins_exclude_programmedContraction _ _ n s _ _ _ _ hpins

/-- Positive characteristic retains the original prime. In characteristic zero a different
reduction prime is allowed at each input length. -/
def carriesReducedBoundary (P : PinLayout n s) (k : Type*) [Field k] : Prop :=
  letI := P.prime_fact
  (ringChar k = 0 ∨ P.prime = ringChar k) ∧ InParseBoundary (ZMod P.prime) n s

end PinLayout

/-- The integer size cutoff in the border-stretch contradiction. -/
noncomputable def stretchBudget (ε : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) ^ ε)⌋₊

/-- Row simulation from the shortening, for every acceptable pin layout and every entry
routine fitting that layout. `allowed` specifies the resource bounds and the reductions of the
fixed gadget data that the simulation can use. -/
def WeightedProgramSimulation (ε : ℝ)
    (allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P ∈ allowed n, P.canProgram

/-- Sections 9 and 10 must supply a common admissible prime, a reduced parse boundary, and an
effective table at each sufficiently large length satisfying the small-border hypothesis. -/
def EffectivePrimeDescent (k : Type*) [Field k] (ε : ℝ)
    (allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))) : Prop :=
  ∀ᶠ n : ℕ in atTop, InParseBoundary k n (stretchBudget ε n) →
    ∃ P ∈ allowed n, P.carriesReducedBoundary k ∧ P.hasPins

/-- The analytic and algebraic constructions exclude every sufficiently large length whose
signed witness has border size at most the integer cutoff. -/
theorem signedWitnessHardness_of_prime_descent_and_simulation (k : Type*) [Field k] {ε : ℝ}
    {allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))}
    (simulation : WeightedProgramSimulation ε allowed) (descent : EffectivePrimeDescent k ε allowed) :
    SignedWitnessHardness k ε := by
  apply signedWitnessHardness_of_excluded_parseBoundaries
  filter_upwards [simulation, descent] with n hsim hdesc
  intro hsmall
  obtain ⟨P, hP, _, hpin⟩ := hdesc hsmall
  exact P.incompatible hpin (hsim P hP)

/-- The profiled shortening and its fixed format are chosen before the exponent and admissible
resource bounds. The prime and advice may vary at each length. The two remaining source inputs
are weighted program simulation and effective prime descent on those same bounds. -/
theorem borderStretch_of_simulation_and_descent (k : Type*) [Field k] (D : ℕ) (hD : 2 ≤ D)
    (shortening : Crossing.HasProfileShortening k D)
    (constructions : 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ ∃ allowed : ∀ n, Set (PinLayout n (stretchBudget ε n)),
        WeightedProgramSimulation ε allowed ∧ EffectivePrimeDescent k ε allowed) :
    ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness k ε := by
  obtain ⟨ε, hε, _, hs, hd⟩ := constructions hD shortening
  exact ⟨ε, hε, signedWitnessHardness_of_prime_descent_and_simulation k hs hd⟩

end
end VNP

end SpectralBooks
end LinearAlgebra
end OAI

end
