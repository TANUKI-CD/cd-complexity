# Review guide: Quasilinear Cayley–Dickson multiplication

The guide follows arXiv version v5 (23 November 2026). All nineteen named results have proofs: the main theorem, Algorithm 3.5 with its three branches of AltR_n, the arithmetic, rank and storage bounds for every n≥1, the field bounds (4.7) and (4.8), and Appendix A with the octonion leaf, the exact counts of a concrete real program and the leaf-improved bound over every field with the stated quadratic extension. The actual scalar-extension tensor spaces and the multiplication tensor's numerical rank are identified with the program coordinates and linear-form decompositions. Software, benchmark and historical claims have the separate limits recorded below.

Paper: [preserved source](../../sources/2609.11588/main.tex).

## Reading this guide

Start with the statements in the entry points below. The numbered entries follow specification dependencies; the separate proof dependencies may cross this order. Read each specification's definitions, hypotheses, quantifier order, and source comments before its proof. Each proof declaration has an exact `Statements.*` specification; the proof file introduces no new definitions.

The compiled-type audit requires each proof to quantify exactly its specification's parameters and universes. Extra proof hypotheses and specializations are rejected. Intended field, dimension and finiteness assumptions are retained explicitly in aliases when their bodies would otherwise omit them.

Each entry documents the specification and proof separately, including every direct project import and every direct importer. Reverse links include both specification and proof users and the root import files. Mathlib imports remain visible in the linked Lean headers. ‘Supports’ follows transitive imports at file level; a public import can expose more declarations than a particular proof uses.

A statement with a conditional premise proves that implication. The presence of a proof does not remove its premises. Counts below describe exact specification aliases with proof declarations; `scripts/check` independently builds and kernel-checks all those declarations and audits their axioms.

The public declaration namespace remains `MachineProofs.CayleyDickson`; filesystem directories identify the source paper. Dots in arXiv directory names are quoted in imports, for example `specs.«2610.26737».Main`. For a single-file build, pass its path to `scripts/lake build`.

## Entry points

- [Main](#file-20)
- [ClassicalMembers](#file-4)
- [Algorithm](#file-13)
- [BranchMultiplication](#file-88)
- [PackedMultiplication](#file-81)
- [PackedOneMultiplication](#file-84)
- [SharpRank](#file-90)
- [SharpFields](#file-89)
- [QuadraticRanks](#file-100)
- [TensorRank](#file-94)
- [StandardBenchmark](#file-91)
- [CariowSource](#file-33)
- [BrownHopkins](#file-50)
- [Cited mathematical results](#cited-mathematical-results)
- [Shared arithmetic infrastructure](../Arithmetic/REVIEW.md)

## Exact statement map

This explicit correspondence covers every named theorem, lemma, corollary, and proposition in the preserved source, followed by selected additional claims. Each alias links to its exact specification; completed witnesses also link to their proofs. Explicitly incomplete results are marked unproved or partial. Ordinary hypotheses remain in the statements; the last column identifies additional theorem inputs. The correspondence is recorded in [the source statement map](../../sources/2609.11588/lean-coverage.json). Its check detects a changed source, omitted review entries, missing required proof witnesses, unresolved source references, or stale links. Semantic accuracy still requires reviewing the linked statements against the source.

### Named results

| Source claim | Exact specifications and proofs | Additional inputs |
| --- | --- | --- |
| [thm:intro-main: Uniform multiplication, separated products, arithmetic time and auxiliary storage](../../sources/2609.11588/main.tex#L184) The coefficient algebra is fixed before the level; the constants are independent of the level and variable inputs. | [QuasilinearMultiplication](Main.lean#L36) ([proof](../../proofs/2609.11588/Main.lean#L17)); [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52) ([proof](../../proofs/2609.11588/TensorRank.lean#L28)) | none |
| [lem:involution: Product-reversing involution, both quadratic identities and imaginary squares](../../sources/2609.11588/main.tex#L297) | [ConjugateMultiply](Basic.lean#L314) ([proof](../../proofs/2609.11588/Basic.lean#L322)); [QuadraticIdentity](Basic.lean#L321) ([proof](../../proofs/2609.11588/Basic.lean#L335)); [ImaginarySquare](Imaginary.lean#L109) ([proof](../../proofs/2609.11588/Imaginary.lean#L112)) | none |
| [lem:pure-product: Imaginary product, imaginary closure, bilinearity and alternation](../../sources/2609.11588/main.tex#L337) | [ImaginaryProduct](Imaginary.lean#L120) ([proof](../../proofs/2609.11588/Imaginary.lean#L127)); [AlternatingIsImaginary](Imaginary.lean#L126) ([proof](../../proofs/2609.11588/Imaginary.lean#L141)); [AlternatingBilinear](Imaginary.lean#L132) ([proof](../../proofs/2609.11588/Imaginary.lean#L149)); [AlternatingAlternating](Imaginary.lean#L143) ([proof](../../proofs/2609.11588/Imaginary.lean#L165)) | none |
| [prop:scalar--imaginary: Reconstruction from the scalar and imaginary parts](../../sources/2609.11588/main.tex#L397) | [ScalarImaginaryProduct](Imaginary.lean#L165) ([proof](../../proofs/2609.11588/Imaginary.lean#L187)) | none |
| [prop:doubled-alt: Both coordinates of the doubled alternating product](../../sources/2609.11588/main.tex#L434) | [DoubledAlternating](Recursion.lean#L86) ([proof](../../proofs/2609.11588/Recursion.lean#L67)) | none |
| [thm:two-call: Two-call identity, its expansion, and linear work outside the recursive calls](../../sources/2609.11588/main.tex#L544) The identity is valid at every doubled level; the algorithm invokes it at levels at least three. The node counts refer to the actual arithmetic program. | [TwoCallFormula](Recursion.lean#L108) ([proof](../../proofs/2609.11588/Recursion.lean#L113)); [TwoCallExpansion](Recursion.lean#L98) ([proof](../../proofs/2609.11588/Recursion.lean#L106)); [PackedKernelNodeCounts](PackedKernel.lean#L192) ([proof](../../proofs/2609.11588/PackedKernel.lean#L99)); [PackedKernelNodeStorageBound](PackedKernel.lean#L211) ([proof](../../proofs/2609.11588/PackedKernel.lean#L276)) | none |
| [cor:one-call: Recovery of the root product from one coefficient-algebra call](../../sources/2609.11588/main.tex#L628) The two recovery identities are hypotheses only at the top level. | [OneCallRoot](Coefficients.lean#L148) ([proof](../../proofs/2609.11588/Coefficients.lean#L120)) | none |
| [prop:correctness: Kernel, coefficient recovery and full multiplication correctness](../../sources/2609.11588/main.tex#L756) The last two original witnesses check the fully expanded two-call and top-level one-call programs. The Branch witnesses cover Algorithm 3.5 with its three branches of AltR_n at every level k≥3: the one-call root when π₀,π₁ satisfy Corollary 3.4, the branch ρ_k∈R with two recursive calls to AltR_(k−1), and two calls to AltC_(k−1) over S. They hold for every admissible choice of branches, and SourceRootPolicyAdmissible shows that the source's selection rule is admissible. | [RecursiveAlternatingCorrect](Algorithm.lean#L111) ([proof](../../proofs/2609.11588/Algorithm.lean#L46)); [CoefficientMultiplyCorrect](Coefficients.lean#L179) ([proof](../../proofs/2609.11588/Coefficients.lean#L162)); [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90) ([proof](../../proofs/2609.11588/PackedMultiplication.lean#L73)); [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49) ([proof](../../proofs/2609.11588/PackedOneMultiplication.lean#L20)); [BranchRootAlternatingCorrect](BranchRoot.lean#L243) ([proof](../../proofs/2609.11588/BranchRoot.lean#L32)); [BranchRootMultiplyCorrect](BranchRoot.lean#L252) ([proof](../../proofs/2609.11588/BranchRoot.lean#L123)); [BranchRootProgramCorrect](BranchRoot.lean#L311) ([proof](../../proofs/2609.11588/BranchRoot.lean#L277)); [BranchMultiplicationProgramCorrect](BranchMultiplication.lean#L56) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L20)); [BranchPreparedMultiplicationCorrect](BranchMultiplication.lean#L98) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L145)); [SourceRootPolicyAdmissible](BranchRoot.lean#L232) ([proof](../../proofs/2609.11588/BranchRoot.lean#L19)) | none |
| [thm:arithmetic: All three arithmetic columns, one-call counts and direct small levels](../../sources/2609.11588/main.tex#L804) The source-level witnesses construct the compiler data and include executed pairing-weight preparation. Equation (4.1) is proved for every n≥1, with the level-one counts (4,3,2) and the level-zero product separately. The signed n−3 in the product formula is represented over the integers. BranchArithmeticSourceEvaluation proves (4.1) for every n≥1 for the actual branching program, for every choice of branches, with M as an upper bound; BranchBaseNodeCounts is the paragraph on the R-valued calls. | [SharpArithmeticSourceEvaluation](SharpArithmetic.lean#L118) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L88)); [SharpOneArithmeticSourceEvaluation](SharpArithmetic.lean#L140) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L120)); [SharpPreparedSmallCounts](SharpArithmetic.lean#L105) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L78)); [BranchArithmeticSourceEvaluation](BranchMultiplication.lean#L135) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L194)); [BranchArithmeticCounts](BranchMultiplication.lean#L87) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L96)); [BranchBaseNodeCounts](BranchRoot.lean#L287) ([proof](../../proofs/2609.11588/BranchRoot.lean#L210)); [BranchRootProgramVariableProducts](BranchRoot.lean#L330) ([proof](../../proofs/2609.11588/BranchRoot.lean#L360)); [BranchRootProgramLinearBounds](BranchRoot.lean#L337) ([proof](../../proofs/2609.11588/BranchRoot.lean#L417)) | none |
| [cor:quasilinear: Uniform O(n·2^n) total arithmetic cost](../../sources/2609.11588/main.tex#L1000) The linked theorem also proves separated products and linear auxiliary storage. | [QuasilinearMultiplication](Main.lean#L36) ([proof](../../proofs/2609.11588/Main.lean#L17)) | none |
| [thm:rank: Sharp two-call and one-call bilinear bounds and the quasilinear consequence](../../sources/2609.11588/main.tex#L1026) Both bounds hold for every n≥1; at n=1 and n=2 they equal 4 and 16. The sharp bounds use the original coefficient hypotheses; correctness and resource certificates are constructed internally. The TensorRank companions give the same numerical bounds for the actual three-factor multiplication tensor. | [SharpBilinearSourceBound](SharpRank.lean#L29) ([proof](../../proofs/2609.11588/SharpRank.lean#L19)); [SharpOneBilinearSourceBound](SharpRank.lean#L38) ([proof](../../proofs/2609.11588/SharpRank.lean#L40)); [QuasilinearBilinearComplexity](Bilinear.lean#L51) ([proof](../../proofs/2609.11588/Bilinear.lean#L48)); [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63) ([proof](../../proofs/2609.11588/TensorRank.lean#L34)); [SharpOneMultiplicationTensorSourceBound](TensorRank.lean#L74) ([proof](../../proofs/2609.11588/TensorRank.lean#L40)); [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52) ([proof](../../proofs/2609.11588/TensorRank.lean#L28)); [BranchMultiplicationBilinearRank](BranchMultiplication.lean#L118) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L177)) | none |
| [cor:field-real: Fields, quadratic extensions, the real tower and finite fields](../../sources/2609.11588/main.tex#L1133) FieldExtensionResources proves the time bound together with linear storage. For a quadratic extension K=F(√ν), QuadraticExtensionArithmeticBounds gives the bounds of Theorem 4.1 with d=2 and β_S=3, and QuadraticExtensionSharpRanks gives (4.5) with β_S=3 and (4.7) for every n≥1 and all nonzero parameters; its proof uses the one-call root at levels with μ_k a nonsquare in F (that is, ρ_k∉F) and the branch ρ_k∈R otherwise, through QuadraticKernelProductRanks (M_k≤(9k−18)2^k+18) and QuadraticRootRanks (4.9). SquareParameterRanks is (4.8) when every μ_k with k≥3 is a square, with the recurrence solution C_n=(3n−6)2^n+6. The real and finite-field statements drop every sign or nonsquare condition on the top parameter; (4.8) over ℝ needs μ_k>0 for k≥3, and for μ_k=−1 over F_q it holds exactly when q≡1 (mod 4). The closing octonion improvement is Theorem A.5 (LeafImprovedBilinearBound, with its real and finite-field instances). | [FieldExtensionResources](Fields.lean#L54) ([proof](../../proofs/2609.11588/Fields.lean#L21)); [RealTowerResources](Fields.lean#L67) ([proof](../../proofs/2609.11588/Fields.lean#L43)); [FiniteFieldTowerResources](Fields.lean#L86) ([proof](../../proofs/2609.11588/Fields.lean#L76)); [SharpBilinearSourceBound](SharpRank.lean#L29) ([proof](../../proofs/2609.11588/SharpRank.lean#L19)); [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63) ([proof](../../proofs/2609.11588/TensorRank.lean#L34)); [QuadraticExtensionProductRank](ExtensionRankSteps.lean#L124) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L127)); [QuadraticCoefficientModelExists](SharpFields.lean#L36) ([proof](../../proofs/2609.11588/SharpFields.lean#L22)); [QuadraticExtensionArithmeticBounds](SharpFields.lean#L63) ([proof](../../proofs/2609.11588/SharpFields.lean#L103)); [QuadraticExtensionSharpRanks](SharpFields.lean#L47) ([proof](../../proofs/2609.11588/SharpFields.lean#L42)); [QuadraticKernelProductRanks](QuadraticRanks.lean#L45) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L19)); [QuadraticRootRanks](QuadraticRanks.lean#L58) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L46)); [NonsquareRootProjections](Fields.lean#L100) ([proof](../../proofs/2609.11588/Fields.lean#L97)); [SquareParameterRootRanks](QuadraticRanks.lean#L71) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L125)); [SquareParameterRecurrence](QuadraticRanks.lean#L80) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L161)); [SquareParameterRanks](QuadraticRanks.lean#L88) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L168)); [SquareParameterTensorRanks](QuadraticTensorRanks.lean#L27) ([proof](../../proofs/2609.11588/QuadraticTensorRanks.lean#L18)); [RealTowerSharpRanks](SharpFields.lean#L84) ([proof](../../proofs/2609.11588/SharpFields.lean#L117)); [RealPositiveParameterRanks](QuadraticRanks.lean#L95) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L187)); [StandardRealSharpRank](SharpFields.lean#L93) ([proof](../../proofs/2609.11588/SharpFields.lean#L126)); [RealMultiplicationTensorRanks](TensorRank.lean#L88) ([proof](../../proofs/2609.11588/TensorRank.lean#L46)); [StandardRealMultiplicationTensorRank](TensorRank.lean#L97) ([proof](../../proofs/2609.11588/TensorRank.lean#L55)); [FiniteFieldTowerSharpRanks](SharpFields.lean#L100) ([proof](../../proofs/2609.11588/SharpFields.lean#L130)); [StandardFiniteFieldSharpRank](SharpFields.lean#L109) ([proof](../../proofs/2609.11588/SharpFields.lean#L144)); [StandardFiniteFieldSquareRank](QuadraticRanks.lean#L103) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L193)); [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104) ([proof](../../proofs/2609.11588/TensorRank.lean#L59)); [StandardFiniteFieldMultiplicationTensorRank](TensorRank.lean#L113) ([proof](../../proofs/2609.11588/TensorRank.lean#L69)); [FiniteQuadraticSquares](Fields.lean#L79) ([proof](../../proofs/2609.11588/Fields.lean#L60)); [FiniteFieldNegOneSquare](Fields.lean#L119) ([proof](../../proofs/2609.11588/Fields.lean#L118)); [LeafImprovedBilinearBound](QuadraticRanks.lean#L179) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L396)); [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L450)); [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67) ([proof](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean#L78)) | none |
| [prop:workspace: Linear auxiliary coefficient storage, including shared data and preparation](../../sources/2609.11588/main.tex#L1278) The program model includes saved child results, reused child frames and fixed coefficient pools. Machine-word recursion control is separate from the paper’s coefficient-storage count. The branching program has one storage constant for all n and all choices of branches. | [SharpPreparedMultiplicationStorage](SharpArithmetic.lean#L92) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L62)); [SharpPreparedOneMultiplicationStorage](SharpArithmetic.lean#L98) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L70)); [PairingWeightTotalLength](ArithmeticBounds.lean#L214) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L234)); [BranchPreparedMultiplicationStorage](BranchMultiplication.lean#L111) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L151)); [BranchRootProgramStorage](BranchRoot.lean#L347) ([proof](../../proofs/2609.11588/BranchRoot.lean#L451)) | none |
| [thm:octonion-leaf: The octonion leaf identity and its 243-operation real evaluation](../../sources/2609.11588/main.tex#L2119) OctonionLeafTheorem is the field statement with char≠2 and ι²=−1; OctonionLeafCorrect proves the same identity over every commutative ring with ι²=−1 and a half. The count statements execute an actual real program on complex coordinates with M=72, A=156 and 15 halvings (fine total 243), with the stage counts (0,36,0), (72,88,0) and (0,32,15). | [OctonionLeafTheorem](QuadraticRanks.lean#L118) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L201)); [OctonionLeafCorrect](Octonion.lean#L162) ([proof](../../proofs/2609.11588/Octonion.lean#L125)); [OctonionLeafLinear](Octonion.lean#L135) ([proof](../../proofs/2609.11588/Octonion.lean#L84)); [OctonionLeafTransposeIdentity](Octonion.lean#L144) ([proof](../../proofs/2609.11588/Octonion.lean#L91)); [Octonion243Evaluation](OctonionLeafProgram.lean#L81) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L107)); [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L69)); [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L80)); [OctonionInputProgramCounts](OctonionInput.lean#L240) ([proof](../../proofs/2609.11588/OctonionInput.lean#L214)); [OctonionCrossProgramCounts](OctonionCross.lean#L231) ([proof](../../proofs/2609.11588/OctonionCross.lean#L239)); [OctonionReconstructionProgramCounts](OctonionReconstruction.lean#L285) ([proof](../../proofs/2609.11588/OctonionReconstruction.lean#L126)); [OctonionLeafProgramSeparated](OctonionSeparation.lean#L49) ([proof](../../proofs/2609.11588/OctonionSeparation.lean#L74)) | none |
| [thm:real-counts: Exact operation counts of the real quasilinear schedule](../../sources/2609.11588/main.tex#L2220) standardMultiplicationProgram is a concrete Arithmetic.Program over ℝ: the kernel uses the three-product fusion (eq:real-fusion), the octonion leaf at level three, the level-two formula and the two-call formula above, and the root uses the one-call root with real and imaginary parts. Its counters variableProducts, additions, fineFixedScalarProducts and fineCost are proved equal to M, A, E and T in (A.2) for n≥4, written with 2^(n−3) and 2^(n−4) for N/8 and N/16, and to (4,2,0), (16,12,0), (58,62,0) for n=1,2,3. The kernel closed forms (A.3) are StandardComplexKernelClosedCounts. | [StandardMultiplicationCorrect](StandardMultiplication.lean#L46) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L19)); [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L34)); [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L82)); [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L90)); [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26) ([proof](../../proofs/2609.11588/StandardComplexCounts.lean#L17)); [StandardComplexKernelFineTotal](StandardComplexCounts.lean#L37) ([proof](../../proofs/2609.11588/StandardComplexCounts.lean#L52)); [StandardMultiplicationKernelOverhead](StandardBenchmark.lean#L31) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L17)); [StandardMultiplicationSeparated](StandardBenchmarkRank.lean#L41) ([proof](../../proofs/2609.11588/StandardBenchmarkRank.lean#L37)) | none |
| [prop:direct-cc-counts: Direct and Cariow–Cariowa operation counts](../../sources/2609.11588/main.tex#L2315) Both counts are proved for actual programs at every dimension, which contains the stated range 4≤N≤1024 and the exceptional (3,7,3) at N=2. | [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L48)); [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L59)); [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L90)); [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L21)); [CariowMultiplicationProgramCounts](CariowBenchmark.lean#L46) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L45)); [CariowBenchmarkCounts](CariowBenchmark.lean#L63) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L96)); [CariowBenchmarkSmallCounts](CariowBenchmark.lean#L73) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L109)) | none |
| [cor:comparisons: Comparison of the three schedules](../../sources/2609.11588/main.tex#L2397) BenchmarkThresholds proves every comparison for all n≥1, which contains 2≤N≤1024: fewer variable products than direct exactly from N=8 and than Cariow–Cariowa exactly from N=32, equal fine totals with direct at N=2,4,8 and smaller ones from N=16, and a fine total below both T_CC and M_CC+A_CC. | [BenchmarkThresholds](BenchmarkComparisons.lean#L136) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L191)); [BenchmarkLargeComparisons](BenchmarkComparisons.lean#L116) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L142)); [BenchmarkCariowProductComparison](BenchmarkComparisons.lean#L126) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L175)); [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L19)); [BenchmarkDimensionSixteenCounts](BenchmarkComparisons.lean#L154) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L209)) | none |
| [thm:leaf-rank: Leaf-improved bilinear bound over fields with a quadratic extension](../../sources/2609.11588/main.tex#L2422) The general statement has exactly the source hypotheses: char F≠2, nonzero μ_k, and a quadratic K=F(√ν) containing ι, roots τ_1,τ_2,τ_3 of −μ_1,−μ_2,−μ_3 and roots ρ_k of μ_k for k≥3. The proof transports the 24-product leaf over K by D_3, recurses over K, counts each product in K as three in F, and combines the one-call root or the branch ρ_k∈R at every level, giving C_3≤36 and C_n≤U_n. The real case is ParameterizedMultiplicationRanks; the finite-field hypotheses and bound are separate witnesses. | [LeafImprovedBilinearBound](QuadraticRanks.lean#L179) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L396)); [LeafImprovedTensorRank](QuadraticTensorRanks.lean#L33) ([proof](../../proofs/2609.11588/QuadraticTensorRanks.lean#L23)); [QuadraticLeafKernelRanks](QuadraticRanks.lean#L147) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L261)); [QuadraticLeafRootRanks](QuadraticRanks.lean#L161) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L303)); [OctonionLeafCoefficientRank](ExtensionRankSteps.lean#L166) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L232)); [KernelLevelThreeRanks](ExtensionRankSteps.lean#L153) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L195)); [GeneralAlternatingRankTransport](ExtensionRankSteps.lean#L110) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L99)); [QuadraticExtensionProductRank](ExtensionRankSteps.lean#L124) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L127)); [RealLeafHypotheses](QuadraticRanks.lean#L192) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L419)); [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67) ([proof](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean#L78)); [RealLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L51) ([proof](../../proofs/2609.11588/QuadraticTensorRanks.lean#L34)); [FiniteFieldLeafHypotheses](QuadraticRanks.lean#L202) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L429)); [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L450)); [FiniteFieldLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L45) ([proof](../../proofs/2609.11588/QuadraticTensorRanks.lean#L29)) | none |
| [lem:transport: Transport of the base case by diagonal scalings](../../sources/2609.11588/main.tex#L2453) BaseCaseTransport is the source statement for 1≤k≤3 with τ_k nonzero: an algebra isomorphism with unit, product and involution, diagonal with diagonal inverse, and an equivalence on imaginary subspaces. The RescaleTower statements hold at every level. | [BaseCaseTransport](QuadraticRanks.lean#L132) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L214)); [RescaleTowerEquivalence](TowerScaling.lean#L105) ([proof](../../proofs/2609.11588/TowerScaling.lean#L121)); [RescaleTowerAlternating](TowerScaling.lean#L89) ([proof](../../proofs/2609.11588/TowerScaling.lean#L100)); [RescaleTowerImaginary](TowerScaling.lean#L69) ([proof](../../proofs/2609.11588/TowerScaling.lean#L62)); [RescaleTowerInverse](TowerScaling.lean#L98) ([proof](../../proofs/2609.11588/TowerScaling.lean#L107)) | none |

### Additional source claims

| Source claim | Exact specifications and proofs | Additional inputs |
| --- | --- | --- |
| [eq:pairing: Symmetric bilinear pairing and polarization of the quadratic form](../../sources/2609.11588/main.tex#L267) Polarization is stated after multiplication by two; the source assumes two is invertible. | [PairingSymmetric](Basic.lean#L287) ([proof](../../proofs/2609.11588/Basic.lean#L287)); [PairingAdditive](Basic.lean#L292) ([proof](../../proofs/2609.11588/Basic.lean#L297)); [PairingHomogeneous](Basic.lean#L300) ([proof](../../proofs/2609.11588/Basic.lean#L307)); [QuadraticAdd](Basic.lean#L308) ([proof](../../proofs/2609.11588/Basic.lean#L316)) | none |
| [eq:weights: Both coordinate formulas and the recursion for the diagonal weights](../../sources/2609.11588/main.tex#L272) | [PairingWeightHalves](PairingSchedule.lean#L47) ([proof](../../proofs/2609.11588/PairingSchedule.lean#L20)); [PairingWeightFormula](PairingSchedule.lean#L53) ([proof](../../proofs/2609.11588/PairingSchedule.lean#L24)); [QuadraticWeightFormula](PairingSchedule.lean#L58) ([proof](../../proofs/2609.11588/PairingSchedule.lean#L47)) | none |
| [Scalar multiplication agrees on both sides](../../sources/2609.11588/main.tex#L283) | [ScalarMultiplication](Basic.lean#L278) ([proof](../../proofs/2609.11588/Basic.lean#L276)) | none |
| [Trace, scalar/imaginary splitting and the characterization of imaginary elements](../../sources/2609.11588/main.tex#L286) | [TraceIdentity](Imaginary.lean#L73) ([proof](../../proofs/2609.11588/Imaginary.lean#L42)); [ScalarImaginarySplit](Imaginary.lean#L100) ([proof](../../proofs/2609.11588/Imaginary.lean#L100)); [ImaginaryIff](Imaginary.lean#L82) ([proof](../../proofs/2609.11588/Imaginary.lean#L63)); [ImaginaryPartIsImaginary](Imaginary.lean#L104) ([proof](../../proofs/2609.11588/Imaginary.lean#L104)) | none |
| [Free coordinate modules, imaginary basis and their dimensions](../../sources/2609.11588/main.tex#L295) Numerical finrank statements explicitly require a nontrivial ring; the free-basis statements also cover the trivial ring. | [CoordinateModuleFree](CoordinateModules.lean#L82) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L39)); [CoordinateModuleFinrank](CoordinateModules.lean#L128) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L126)); [ImaginaryCoordinateBasis](CoordinateModules.lean#L117) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L109)); [ImaginaryCoordinateModuleFree](CoordinateModules.lean#L123) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L121)); [ImaginaryCoordinateModuleFinrank](CoordinateModules.lean#L133) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L130)); [ScalarImaginaryModuleEquiv](CoordinateModules.lean#L108) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L69)) | none |
| [eq:imaginary-splitting: Imaginary doubled elements and their scalar/imaginary coordinate splitting](../../sources/2609.11588/main.tex#L430) | [ImaginaryPair](Recursion.lean#L49) ([proof](../../proofs/2609.11588/Recursion.lean#L16)); [ImaginaryLeft](Recursion.lean#L54) ([proof](../../proofs/2609.11588/Recursion.lean#L25)); [ScalarImaginaryModuleEquiv](CoordinateModules.lean#L108) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L69)) | none |
| [eq:cross-expanded: Intermediate doubled-product expansion before scalar/imaginary splitting](../../sources/2609.11588/main.tex#L460) | [AlternatingPairExpanded](Recursion.lean#L76) ([proof](../../proofs/2609.11588/Recursion.lean#L55)) | none |
| [eq:coefficient-hypothesis: The square-root hypothesis supplies all required inverse data](../../sources/2609.11588/main.tex#L503) The square-root identity is an ordinary source hypothesis in the alias, rather than an additional theorem being assumed. | [ChooseKernelParameters](Coefficients.lean#L53) ([proof](../../proofs/2609.11588/Coefficients.lean#L17)) | none |
| [Actual tensor scalar extension and its coordinate multiplication, involution, pairing and alternation](../../sources/2609.11588/main.tex#L515) The source’s literal Aₙ⊗_R S and Vₙ⊗_R S are identified with the actual program coordinate modules. The proved pure-tensor map, standard-basis inverse, natural S action, unique operation extensions and scalar recovery supply this correspondence for every commutative R-algebra S; finite generation of S is needed for the counted algorithm, not for these structural identifications. | [MapMultiply](Coefficients.lean#L105) ([proof](../../proofs/2609.11588/Coefficients.lean#L90)); [MapPairing](Coefficients.lean#L112) ([proof](../../proofs/2609.11588/Coefficients.lean#L101)); [MapAlternating](Coefficients.lean#L118) ([proof](../../proofs/2609.11588/Coefficients.lean#L107)); [ScalarExtensionPureTensors](ScalarExtension.lean#L59) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L19)); [ScalarExtensionInverseBasis](ScalarExtension.lean#L66) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L25)); [ScalarExtensionInclusion](ScalarExtension.lean#L72) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L34)); [ScalarExtensionRightScalars](ScalarExtension.lean#L79) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L38)); [ScalarExtensionRecovery](ScalarExtension.lean#L87) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L48)); [ScalarExtensionBilinear](ScalarExtension.lean#L96) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L56)); [ScalarExtensionMultiplication](ScalarExtension.lean#L115) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L95)); [ScalarExtensionConjugation](ScalarExtension.lean#L130) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L104)); [ScalarExtensionAlternating](ScalarExtension.lean#L140) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L126)); [ScalarExtensionPairing](ScalarExtension.lean#L155) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L135)); [ImaginaryScalarExtensionEquivalence](ScalarExtension.lean#L172) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L178)); [ScalarExtensionImaginaryRange](ScalarExtension.lean#L183) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L221)) | none |
| [Linear retraction and coefficientwise recovery of included base-ring elements](../../sources/2609.11588/main.tex#L523) | [RetractsScalars](Coefficients.lean#L166) ([proof](../../proofs/2609.11588/Coefficients.lean#L150)); [ProjectMap](Coefficients.lean#L171) ([proof](../../proofs/2609.11588/Coefficients.lean#L157)) | none |
| [Fixed finite coefficient representations containing the unit](../../sources/2609.11588/main.tex#L527) A coordinate section is chosen for fixed data; no linear independence of the generators is assumed. | [CoefficientModelExists](FiniteModel.lean#L96) ([proof](../../proofs/2609.11588/FiniteModel.lean#L18)); [UnitCoefficientModelExists](UnitCoordinates.lean#L70) ([proof](../../proofs/2609.11588/UnitCoordinates.lean#L21)) | none |
| [eq:coefficient-decomposition: A separated coefficient formula with 1≤β_S≤d² and correct reconstruction](../../sources/2609.11588/main.tex#L674) | [CoefficientFormulaExists](CoefficientFormula.lean#L49) ([proof](../../proofs/2609.11588/CoefficientFormula.lean#L20)); [DecodeCoefficientFormulaProduct](CoefficientFormula.lean#L54) ([proof](../../proofs/2609.11588/CoefficientFormula.lean#L34)); [CoefficientFormulaBilinearRank](CoefficientFormula.lean#L61) ([proof](../../proofs/2609.11588/CoefficientFormula.lean#L38)) | none |
| [eq:general-fusion: Fusion of coefficient products in the nonrecursive bilinear map](../../sources/2609.11588/main.tex#L682) | [CoefficientFormulaListFusion](CoefficientFormula.lean#L69) ([proof](../../proofs/2609.11588/CoefficientFormula.lean#L43)); [NonrecursiveGeneralFusion](CoefficientFormula.lean#L79) ([proof](../../proofs/2609.11588/CoefficientFormula.lean#L53)) | none |
| [Vanishing level-one alternating product and the level-two base formula](../../sources/2609.11588/main.tex#L620) | [AlternatingOne](Recursion.lean#L68) ([proof](../../proofs/2609.11588/Recursion.lean#L42)); [BaseTwoCorrect](Algorithm.lean#L95) ([proof](../../proofs/2609.11588/Algorithm.lean#L17)) | none |
| [alg:multiplication: Actual recursive, two-call and one-call multiplication programs](../../sources/2609.11588/main.tex#L704) The packed programs realize the two-call and top-level one-call roots; the Branch programs realize AltR_n with all three branches at every level. | [PackedKernelProgramAlternating](PackedKernel.lean#L258) ([proof](../../proofs/2609.11588/PackedKernel.lean#L345)); [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90) ([proof](../../proofs/2609.11588/PackedMultiplication.lean#L73)); [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49) ([proof](../../proofs/2609.11588/PackedOneMultiplication.lean#L20)); [BranchRootAlternatingCorrect](BranchRoot.lean#L243) ([proof](../../proofs/2609.11588/BranchRoot.lean#L32)); [BranchRootMultiplyCorrect](BranchRoot.lean#L252) ([proof](../../proofs/2609.11588/BranchRoot.lean#L123)); [BranchRootProgramCorrect](BranchRoot.lean#L311) ([proof](../../proofs/2609.11588/BranchRoot.lean#L277)); [BranchMultiplicationProgramCorrect](BranchMultiplication.lean#L56) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L20)); [BranchPreparedMultiplicationCorrect](BranchMultiplication.lean#L98) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L145)); [SourceRootPolicyAdmissible](BranchRoot.lean#L232) ([proof](../../proofs/2609.11588/BranchRoot.lean#L19)) | none |
| [eq:call-bound: Per-call arithmetic table and its bounds](../../sources/2609.11588/main.tex#L902) | [CallAdditionTableTotal](ArithmeticBounds.lean#L100) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L17)); [CallFixedTableTotal](ArithmeticBounds.lean#L105) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L29)); [CallConstantAbsorption](ArithmeticBounds.lean#L110) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L34)); [CallTableBound](ArithmeticBounds.lean#L115) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L44)); [PackedFusionCallBound](ArithmeticBounds.lean#L140) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L79)) | none |
| [eq:root-bound: Two-call root arithmetic table and its bounds](../../sources/2609.11588/main.tex#L927) | [RootTableTotal](ArithmeticBounds.lean#L121) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L51)); [RootConstantsDominated](ArithmeticBounds.lean#L127) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L65)); [RootTableBound](ArithmeticBounds.lean#L133) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L71)) | none |
| [Binary-tree call multiplicities and both product sums](../../sources/2609.11588/main.tex#L935) | [KernelLevelCallsFormula](ArithmeticBounds.lean#L149) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L104)); [RootLevelCallsFormula](ArithmeticBounds.lean#L155) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L122)); [TwoRootProductSumFormula](ArithmeticBounds.lean#L177) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L154)); [OneRootProductSumFormula](ArithmeticBounds.lean#L182) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L177)) | none |
| [Actual full-product reconstruction overhead and prepared-weight accounting](../../sources/2609.11588/main.tex#L954) | [PackedMultiplicationProgramCounts](PackedMultiplication.lean#L104) ([proof](../../proofs/2609.11588/PackedMultiplication.lean#L127)); [PackedOneMultiplicationProgramCounts](PackedOneMultiplication.lean#L64) ([proof](../../proofs/2609.11588/PackedOneMultiplication.lean#L74)); [WeightPreparedCounts](PreparedWeights.lean#L176) ([proof](../../proofs/2609.11588/PreparedWeights.lean#L173)) | none |
| [Executed weight preparation, exact counts and shared lower-level tables](../../sources/2609.11588/main.tex#L961) | [WeightScheduleCounts](WeightsSchedule.lean#L211) ([proof](../../proofs/2609.11588/WeightsSchedule.lean#L195)); [WeightsProgramCorrect](WeightsSchedule.lean#L230) ([proof](../../proofs/2609.11588/WeightsSchedule.lean#L268)); [WeightAllLevelsCorrect](WeightsSchedule.lean#L223) ([proof](../../proofs/2609.11588/WeightsSchedule.lean#L286)) | none |
| [eq:field-one-call-bound: The specialized quadratic-extension one-call rank polynomial](../../sources/2609.11588/main.tex#L1146) Equation (4.7) for every n≥1 and all nonzero parameters. | [QuadraticExtensionSharpRanks](SharpFields.lean#L47) ([proof](../../proofs/2609.11588/SharpFields.lean#L42)); [QuadraticRootRanks](QuadraticRanks.lean#L58) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L46)); [RealTowerSharpRanks](SharpFields.lean#L84) ([proof](../../proofs/2609.11588/SharpFields.lean#L117)); [FiniteFieldTowerSharpRanks](SharpFields.lean#L100) ([proof](../../proofs/2609.11588/SharpFields.lean#L130)) | none |
| [The counted standard-real schedule and its octonion base case](../../sources/2609.11588/main.tex#L2200) The linked witnesses include the actual 243-operation leaf and the fully executed multiplication program of Appendix A.3. | [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L69)); [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L80)); [StandardMultiplicationCorrect](StandardMultiplication.lean#L46) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L19)); [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L34)); [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L82)); [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L90)) | none |
| [tab:operation-counts: Every printed arithmetic-table entry for all three schedules](../../sources/2609.11588/main.tex#L2360) The literal Lean table checks all 90 arithmetic entries and the ten dimension labels, using counters of the actual programs. It makes no claim about measured running times. | [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L19)); [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L48)); [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L21)); [StandardMultiplicationCorrect](StandardMultiplication.lean#L46) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L19)) | none |
| [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347) Direct E is zero; CC E is three at N=2 and 2N at higher dimensions; QL E vanishes through N=8 and then has the displayed signed polynomial. Fine costs exclude the source’s free zero/sign scalars. | [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L59)); [CariowBenchmarkCounts](CariowBenchmark.lean#L63) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L96)); [CariowBenchmarkSmallCounts](CariowBenchmark.lean#L73) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L109)); [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L34)); [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L90)) | none |
| [Equality with the general one-call count at small levels and strict octonion-base improvement thereafter](../../sources/2609.11588/main.tex#L2350) The exact saving at every N≥16 is 9N/8; the claim concerns variable multiplications. | [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L55)); [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L60)) | none |
| [The two approximate operation-count ratios at dimension 1024](../../sources/2609.11588/main.tex#L1590) Exact rational intervals verify the stated one-decimal approximations 18.0 for direct/QL and 1.9 for direct/CC. The surrounding empirical timing ratios are outside these Lean statements. | [BenchmarkOperationRatiosAt1024](BenchmarkComparisons.lean#L81) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L75)) | none |
| [eq:CD-product: The exact doubled product, involution and scalar norm recursion](../../sources/2609.11588/main.tex#L246) Direct four-input pair formulas expose the cited McCrimmon equations(6.2)–(6.4). The selected PDF comparison below records the older source’s preceding inline product discrepancy; the main paper and Lean use its numbered equation(6.2). | [CayleyDicksonPairProduct](Basic.lean#L135) ([proof](../../proofs/2609.11588/Basic.lean#L71)); [CayleyDicksonPairConjugate](Basic.lean#L143) ([proof](../../proofs/2609.11588/Basic.lean#L75)); [CayleyDicksonPairNorm](Basic.lean#L150) ([proof](../../proofs/2609.11588/Basic.lean#L79)) | none |
| [Bilinear complexity is the rank of the actual multiplication tensor](../../sources/2609.11588/main.tex#L1023) The tensor is the literal standard-basis structure-constant element of Aₙ*⊗(Aₙ*⊗Aₙ). Its rank is the minimum number of decomposable three-factor summands; finiteness and attainment of the minimum are proved. Contraction identifies each tensor summand with the corresponding product of separate input linear forms. | [MultiplicationTensorRankIff](TensorRank.lean#L46) ([proof](../../proofs/2609.11588/TensorRank.lean#L22)) | none |
| [The introductory direct-recursion multiplication count](../../sources/2609.11588/main.tex#L101) The four-term doubling formula is proved for arbitrary parameters. For the standard tower in the introductory comparison, the actual direct evaluator has M=N² and satisfies M(n+1)=4M(n), starting at M(0)=1. These are counts of the prescribed evaluator, not a lower bound on every multiplication algorithm. | [CayleyDicksonPairProduct](Basic.lean#L135) ([proof](../../proofs/2609.11588/Basic.lean#L71)); [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L90)); [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L48)); [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L59)) | none |
| [The uniform Cariow–Cariowa multiplication budget in the introduction](../../sources/2609.11588/main.tex#L134) The complete real program has the original M=N(N−1)/2+2 budget. Its actual signed matrix/Hadamard procedure is now compared with the preserved2015 primary PDF below. Normalization movement is proved, the original convention omits fixed powers-of-two scalings, and two N=256 table errors are recorded. The main paper and Lean use the correct formula values. | [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L21)); [CariowMultiplicationProgramCounts](CariowBenchmark.lean#L46) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L45)); [CariowProductBudgetClosed](CariowBenchmark.lean#L57) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L85)); [CariowBenchmarkCounts](CariowBenchmark.lean#L63) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L96)); [CariowSourceMatrixFactorization](CariowSource.lean#L107) ([proof](../../proofs/2609.11588/CariowSource.lean#L118)); [CariowProgramSourceProduct](CariowSource.lean#L120) ([proof](../../proofs/2609.11588/CariowSource.lean#L130)); [CariowPublishedArithmeticCounts](CariowSource.lean#L127) ([proof](../../proofs/2609.11588/CariowSource.lean#L136)); [CariowPublishedDimension256](CariowSource.lean#L137) ([proof](../../proofs/2609.11588/CariowSource.lean#L146)) | none |
| [Every real and odd-characteristic finite-field tower satisfies the hypotheses](../../sources/2609.11588/main.tex#L84) For the reals, the roots are explicit in ℂ; for an odd-characteristic finite field, every element becomes a square in a degree-two extension. The resource proofs choose that extension once before all levels and keep the nonzero-parameter condition. The tensor-rank witnesses apply to the actual three-factor multiplication tensor. | [RealCoefficientRootSquare](Fields.lean#L62) ([proof](../../proofs/2609.11588/Fields.lean#L29)); [FiniteQuadraticSquares](Fields.lean#L79) ([proof](../../proofs/2609.11588/Fields.lean#L60)); [RealTowerResources](Fields.lean#L67) ([proof](../../proofs/2609.11588/Fields.lean#L43)); [FiniteFieldTowerResources](Fields.lean#L86) ([proof](../../proofs/2609.11588/Fields.lean#L76)); [RealMultiplicationTensorRanks](TensorRank.lean#L88) ([proof](../../proofs/2609.11588/TensorRank.lean#L46)); [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104) ([proof](../../proofs/2609.11588/TensorRank.lean#L59)) | none |
| [The introductory leaf-improved rank bound](../../sources/2609.11588/main.tex#L210) The bound (36n−69)2^(n−3)+10 for n≥4 holds over ℝ and every odd-characteristic finite field for all nonzero parameters; for the standard real schedule the variable-product count equals it, a saving of 9N/8 over (4.7). | [LeafImprovedBilinearBound](QuadraticRanks.lean#L179) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L396)); [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67) ([proof](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean#L78)); [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L450)); [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L60)) | none |
| [The scalar, complex, quaternion and octonion members in their literal presentations](../../sources/2609.11588/main.tex#L99) A₀ is identified with R by evaluation at the unique index. A₁(ℝ) is identified with literal complex numbers; A₂(R) with Mathlib’s quaternion algebra in the source order 1,i,j,ij; A₃(R) with the explicitly defined usual doubling of that quaternion algebra. Each proved linear equivalence has the specified inverse and preserves the actual unit, multiplication and conjugation. The octonion unit is (1,0); its product is (ac−d*b, da+bc*), rather than pointwise pair multiplication. The scalar, quaternion and quaternion-double statements hold over every commutative ring. | [ClassicalScalarEquivalence](ClassicalMembers.lean#L81) ([proof](../../proofs/2609.11588/ClassicalMembers.lean#L18)); [ClassicalComplexEquivalence](ClassicalMembers.lean#L91) ([proof](../../proofs/2609.11588/ClassicalMembers.lean#L35)); [ClassicalQuaternionEquivalence](ClassicalMembers.lean#L101) ([proof](../../proofs/2609.11588/ClassicalMembers.lean#L62)); [ClassicalOctonionEquivalence](ClassicalMembers.lean#L113) ([proof](../../proofs/2609.11588/ClassicalMembers.lean#L86)) | none |
| [The standard complex tower and the normalized all+1 coordinate tower](../../sources/2609.11588/main.tex#L156) A direct proof rescales the second half by i at every doubling; the explicit inverse uses −i. The resulting ℂ-linear equivalence preserves the unit, scalar coordinate, coefficient-linear involution, actual bilinear products, weighted bilinear pairing and alternating product. Its target uses the specified Cayley–Dickson product with all parameters+1. This proves the paper’s coordinate-normalization claim; identifying that target with the older Brown–Hopkins matrix presentation remains a separate unverified comparison. | [ComplexSplitTowerEquivalence](TowerScaling.lean#L119) ([proof](../../proofs/2609.11588/TowerScaling.lean#L136)); [RescaleTowerEquivalence](TowerScaling.lean#L105) ([proof](../../proofs/2609.11588/TowerScaling.lean#L121)); [RescaleTowerScalar](TowerScaling.lean#L59) ([proof](../../proofs/2609.11588/TowerScaling.lean#L44)); [RescaleTowerRealPart](TowerScaling.lean#L64) ([proof](../../proofs/2609.11588/TowerScaling.lean#L54)); [RescaleTowerPairing](TowerScaling.lean#L82) ([proof](../../proofs/2609.11588/TowerScaling.lean#L86)); [RescaleTowerAlternating](TowerScaling.lean#L89) ([proof](../../proofs/2609.11588/TowerScaling.lean#L100)) | none |
| [rem:brown--hopkins: The local trace-zero, commutator and trace-pairing normalizations](../../sources/2609.11588/main.tex#L482) Local trace and commutator factors and an explicit normalized matrix-coordinate comparison now have proofs. The primary 1992 author abstract is mapped separately below. Its input S product is normalized explicitly; the unscaled iteration and precise 1995 theorem texts are not certified. | [ImaginaryTraceZero](Imaginary.lean#L88) ([proof](../../proofs/2609.11588/Imaginary.lean#L82)); [AlternatingCommutatorNormalization](Imaginary.lean#L150) ([proof](../../proofs/2609.11588/Imaginary.lean#L173)); [ImaginaryTracePairing](Imaginary.lean#L158) ([proof](../../proofs/2609.11588/Imaginary.lean#L178)); [TraceIdentity](Imaginary.lean#L73) ([proof](../../proofs/2609.11588/Imaginary.lean#L42)); [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L15)); [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L21)); [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L42)); [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L67)); [BrownHopkinsTraceZero](BrownHopkins.lean#L111) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L72)); [ProductRealPartImaginary](BrownHopkins.lean#L116) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L77)); [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L91)); [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L127)); [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L134)); [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L195)) | none |
| [A two-call step with ρ_n∈R keeps base-ring operands](../../sources/2609.11588/main.tex#L649) For X∈V_n over R and ρ_n the image of r∈R, u±ρ_n s is the image of the imaginary vector u±rs over R. | [BaseRingTransformedOperands](ExtensionRankSteps.lean#L175) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L257)); [GeneralTwoCallRankStep](ExtensionRankSteps.lean#L77) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L33)) | none |
| [eq:field-square-bound: The square-parameter bound (4.8)](../../sources/2609.11588/main.tex#L1152) | [SquareParameterRanks](QuadraticRanks.lean#L88) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L168)); [SquareParameterRootRanks](QuadraticRanks.lean#L71) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L125)); [SquareParameterRecurrence](QuadraticRanks.lean#L80) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L161)); [RealPositiveParameterRanks](QuadraticRanks.lean#L95) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L187)); [StandardFiniteFieldSquareRank](QuadraticRanks.lean#L103) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L193)) | none |
| [eq:real-input-products: The base-ring call count (4.9) and the kernel count M_k](../../sources/2609.11588/main.tex#L1196) The counts are proved as bilinear-rank bounds: one-call steps when μ_n is a nonsquare in F and two base-ring steps when it is a square. | [QuadraticRootRanks](QuadraticRanks.lean#L58) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L46)); [QuadraticKernelProductRanks](QuadraticRanks.lean#L45) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L19)); [KernelLevelTwoRanks](ExtensionRankSteps.lean#L142) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L166)); [LevelTwoAlternatingRank](ExtensionRankSteps.lean#L132) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L153)); [GeneralOneCallRankStep](ExtensionRankSteps.lean#L92) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L64)); [GeneralTwoCallRankStep](ExtensionRankSteps.lean#L77) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L33)); [RankExtensionChildDecode](ExtensionRankSteps.lean#L60) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L20)); [RankExtensionOutputDecode](ExtensionRankSteps.lean#L67) ([proof](../../proofs/2609.11588/ExtensionRankSteps.lean#L28)) | none |
| [eq:kernel-counts: Closed forms of the complex kernel counts](../../sources/2609.11588/main.tex#L2274) | [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26) ([proof](../../proofs/2609.11588/StandardComplexCounts.lean#L17)); [StandardComplexKernelFineTotal](StandardComplexCounts.lean#L37) ([proof](../../proofs/2609.11588/StandardComplexCounts.lean#L52)) | none |
| [rem:leaf-rank: Arithmetic of the leaf improvement](../../sources/2609.11588/main.tex#L2436) The last sentence, that the schedule never enters the kernel over K when every μ_k with k≥3 is a square, describes the choice of branches; the proofs of (4.8) use only base-ring steps. | [LeafRankRemark](QuadraticRanks.lean#L221) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L457)); [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L60)); [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L55)); [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L34)) | none |
| [The finite-field coefficient algebra satisfies the hypotheses of Section 3](../../sources/2609.11588/main.tex#L1687) | [FiniteFieldCoefficientAlgebra](ImplementationClaims.lean#L45) ([proof](../../proofs/2609.11588/ImplementationClaims.lean#L82)) | none |
| [Real multiplication counts over ℂ at N=1024](../../sources/2609.11588/main.tex#L1640) | [ComplexScheduleProductCounts](ImplementationClaims.lean#L60) ([proof](../../proofs/2609.11588/ImplementationClaims.lean#L20)); [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26) ([proof](../../proofs/2609.11588/StandardComplexCounts.lean#L17)) | none |
| [Zero divisors of the standard tower](../../sources/2609.11588/main.tex#L1940) | [StandardZeroDivisorPair](ImplementationClaims.lean#L69) ([proof](../../proofs/2609.11588/ImplementationClaims.lean#L23)) | none |

### Context and coverage boundary

The following source passages provide context or nonmathematical prose. Their reference checks are separate from Lean proofs, and none is an additional theorem input.

| Source passage | Role and Lean status | Reference check |
| --- | --- | --- |
| [Applications and the history of other multiplication methods](../../sources/2609.11588/main.tex#L107) | Application motivation, literature context and priority discussion; no Lean proof claimed | The neural-network and imaging examples, GPU reports, priority, MathOverflow attribution and unused fixed-dimensional algorithms are not theorem inputs or Lean program conclusions. Direct and uniform Cariow–Cariowa counts have proved witnesses. The original2015 procedure now has a selected-passage comparison below, with normalization and printed discrepancies explicit; this does not validate every statement about other publications. |
| [The Brown–Hopkins structural precedent](../../sources/2609.11588/main.tex#L149) | Unverified identification with the earlier matrix presentation; no Lean proof claimed | The complex parameter change and a normalized matrix presentation from Hopkins’s 1992 Oberwolfach abstract have explicit proofs. The matrix input product is one quarter of the commutator, stated as a normalization. Identifying the unscaled historical iteration and checking the cited 1995 Lemmas3.17,4.4 and Theorem4.6 still require their primary text. The original journal metadata remain preserved; no historical theorem is an algorithm assumption. [Brown–Hopkins (1992)](https://doi.org/10.1090/S0002-9947-1992-1068925-4), cited matrix construction; bibliographic metadata checked, primary full text unavailable; [Brown–Hopkins (1995)](https://doi.org/10.1080/00927879508825226), cited Lemma3.17,Lemma4.4,Theorem4.6; bibliographic metadata checked, theorem texts not inspected; [Hopkins, Oberwolfach author abstract (1992)](https://oda.mfo.de/bitstream/handle/mfo/532/full-text.pdf?sequence=), Printed/PDF pages 7–8, displayed matrix product and final iteration convention. |
| [The remark comparing the older commutator and pairing conventions](../../sources/2609.11588/main.tex#L482) | Unverified identification of the older trace and pairing conventions; no Lean proof claimed | The local factors and the ordinary matrix trace convention now have explicit primary-formula witnesses: trace is 2 Re, and −(1/2) trace(xy) is the standard pairing on imaginary inputs. This uses the normalized matrix coordinates and does not identify the older unscaled iteration or certify its 1995 theorem texts. [Brown–Hopkins (1995)](https://doi.org/10.1080/00927879508825226), cited Lemma3.17,Lemma4.4,Theorem4.6; bibliographic metadata checked, theorem texts not inspected; [Hopkins, Oberwolfach author abstract (1992)](https://oda.mfo.de/bitstream/handle/mfo/532/full-text.pdf?sequence=), Printed/PDF pages 7–8, displayed matrix product and final iteration convention. |
| [The native implementation and benchmark reports](../../sources/2609.11588/main.tex#L1397) | Software and empirical assertions; no Lean proof claimed | The exact-ring program model checks correctness, separate-input bilinear products, arithmetic counts and auxiliary coefficients. It does not establish behavior of the C11/Python code over ℝ, ℂ or F_q, measured floating-point error, compiler flags, timing means, confidence intervals, comparisons with FLINT, automatic algorithm selection, software licensing or availability. The exact facts stated in this section, the operation-count ratios at N=1024, the real multiplication counts over ℂ, the finite-field coefficient algebra and the zero divisors, are separate statements with proofs. |
| [The accompanying verification script and instrumented counters](../../sources/2609.11588/main.tex#L2057) | External computational checks cited for Theorems A.1 and A.2 and Proposition A.3; no Lean proof claimed | The archive's verify_octonion_leaf.py is preserved with the source and was not run. The Lean statements prove the identity of Theorem A.1 symbolically and the counts of Theorems A.1 and A.2 and Proposition A.3 for actual programs, so neither the script nor the counters of the software repository are theorem inputs. |

**Remaining source coverage:**

- All nineteen named results of the preserved manuscript have exact proved witnesses. The contextual entries below state separate limits; a passing Lean audit is not a claim that every source sentence or cited result is proved.
- C11/Python implementation behavior, measured benchmark times, floating-point error measurements, software availability, priority claims and disclosure prose are not established by the Lean arithmetic-program theorems.
- The cited McCrimmon1985 scalar-ring construction has a selected-passage comparison and exact witnesses below. This does not assert a full named-theorem inventory or formalization of unused structural results in that source.
- The introductory low-dimensional members, complex parameter change and local trace factors have proved witnesses. The primary 1992 author abstract supplies an explicit normalized matrix-product and trace-form comparison. The exact 1995 lemmas and unscaled historical iteration remain unverified; neither is an algorithm hypothesis.

### Source review record

These entries record comparisons of the source argument with the exact specifications. Each entry states its scope and links the proof witnesses; it does not certify unlisted sections.

**[The abstract, introductory mathematical framework and main theorem](../../sources/2609.11588/main.tex#L76).** The recursive construction, dimension and direct-evaluation comparison, fixed coefficient algebra, uniform algorithm, bilinear and tensor-rank consequences, the real and finite-field cases, and the leaf-improved bound. Historical identifications, unused literature comparisons and implementation claims have separate entries below.

- The coordinate product uses μ(k) for the source μₖ at k≥1; μ(0) is unused. The full module has an explicit standard basis over every commutative ring. Numerical finrank=2ⁿ additionally states Nontrivial R, while the free-basis assertion also covers the zero ring.
- The main alias fixes R, S and its finite R-module structure before the level. It retains invertibility of two, unit doubling parameters at positive levels, square roots only from level3, and an R-linear π with π(1)=1. The time and space constants precede every n and the variable operands.
- The conclusion concerns actual base-ring arithmetic instructions. SeparatedProducts certifies that each variable multiplication pairs fixed linear forms in the two separate original operands. The companion tensor statement identifies the resulting linear-form bound with the numerical rank of the literal multiplication tensor.
- The real proof uses one fixed ℂ/ℝ and explicit roots for parameters of either sign. The finite-field proof chooses one degree-two extension before all parameter roots and levels. The bound (9n−15)2^(n−1)+10 holds for every n≥1 and every choice of nonzero parameters, and the leaf-improved bound (36n−69)2^(n−3)+10 for every n≥4.
- The standard direct program realizes M=N² and its four-child recurrence. The formalized uniform Cariow–Cariowa program realizes M=N(N−1)/2+2. These are prescribed algorithm counts, and the paper’s quasilinear theorem makes no matching lower-bound or overall optimality claim.
- The familiar initial members have literal linear equivalences preserving the unit, product and conjugation. The complex parameter change from all−1 to all+1 also has an explicit proved equivalence, with inverse, scalar-coordinate, pairing and alternating-product identities. The separate identification of this normalized target with the Brown–Hopkins matrix presentation remains unverified; it is not a theorem input.

Review witnesses: [BenchmarkLargeComparisons](BenchmarkComparisons.lean#L116) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L142)); [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L60)); [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L55)); [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L21)); [CariowProductBudgetClosed](CariowBenchmark.lean#L57) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L85)); [CariowProgramSourceProduct](CariowSource.lean#L120) ([proof](../../proofs/2609.11588/CariowSource.lean#L130)); [CariowPublishedArithmeticCounts](CariowSource.lean#L127) ([proof](../../proofs/2609.11588/CariowSource.lean#L136)); [CariowSourceMatrixFactorization](CariowSource.lean#L107) ([proof](../../proofs/2609.11588/CariowSource.lean#L118)); [CayleyDicksonPairProduct](Basic.lean#L135) ([proof](../../proofs/2609.11588/Basic.lean#L71)); [ClassicalComplexEquivalence](ClassicalMembers.lean#L91) ([proof](../../proofs/2609.11588/ClassicalMembers.lean#L35)); [ClassicalOctonionEquivalence](ClassicalMembers.lean#L113) ([proof](../../proofs/2609.11588/ClassicalMembers.lean#L86)); [ClassicalQuaternionEquivalence](ClassicalMembers.lean#L101) ([proof](../../proofs/2609.11588/ClassicalMembers.lean#L62)); [ClassicalScalarEquivalence](ClassicalMembers.lean#L81) ([proof](../../proofs/2609.11588/ClassicalMembers.lean#L18)); [ComplexSplitTowerEquivalence](TowerScaling.lean#L119) ([proof](../../proofs/2609.11588/TowerScaling.lean#L136)); [CoordinateModuleFinrank](CoordinateModules.lean#L128) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L126)); [CoordinateModuleFree](CoordinateModules.lean#L82) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L39)); [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L90)); [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L59)); [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L450)); [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104) ([proof](../../proofs/2609.11588/TensorRank.lean#L59)); [FiniteFieldTowerResources](Fields.lean#L86) ([proof](../../proofs/2609.11588/Fields.lean#L76)); [FiniteFieldTowerSharpRanks](SharpFields.lean#L100) ([proof](../../proofs/2609.11588/SharpFields.lean#L130)); [FiniteQuadraticSquares](Fields.lean#L79) ([proof](../../proofs/2609.11588/Fields.lean#L60)); [LeafImprovedBilinearBound](QuadraticRanks.lean#L179) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L396)); [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67) ([proof](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean#L78)); [QuadraticExtensionSharpRanks](SharpFields.lean#L47) ([proof](../../proofs/2609.11588/SharpFields.lean#L42)); [QuasilinearMultiplication](Main.lean#L36) ([proof](../../proofs/2609.11588/Main.lean#L17)); [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52) ([proof](../../proofs/2609.11588/TensorRank.lean#L28)); [RealCoefficientRootSquare](Fields.lean#L62) ([proof](../../proofs/2609.11588/Fields.lean#L29)); [RealMultiplicationTensorRanks](TensorRank.lean#L88) ([proof](../../proofs/2609.11588/TensorRank.lean#L46)); [RealTowerResources](Fields.lean#L67) ([proof](../../proofs/2609.11588/Fields.lean#L43)); [RealTowerSharpRanks](SharpFields.lean#L84) ([proof](../../proofs/2609.11588/SharpFields.lean#L117)); [RescaleTowerAlternating](TowerScaling.lean#L89) ([proof](../../proofs/2609.11588/TowerScaling.lean#L100)); [RescaleTowerEquivalence](TowerScaling.lean#L105) ([proof](../../proofs/2609.11588/TowerScaling.lean#L121)); [RescaleTowerPairing](TowerScaling.lean#L82) ([proof](../../proofs/2609.11588/TowerScaling.lean#L86)); [RescaleTowerRealPart](TowerScaling.lean#L64) ([proof](../../proofs/2609.11588/TowerScaling.lean#L54)); [RescaleTowerScalar](TowerScaling.lean#L59) ([proof](../../proofs/2609.11588/TowerScaling.lean#L44)); [StandardRealMultiplicationTensorRank](TensorRank.lean#L97) ([proof](../../proofs/2609.11588/TensorRank.lean#L55)).

**[Scalar and imaginary identities](../../sources/2609.11588/main.tex#L237).** Coordinate definitions, involution, pairing, imaginary products and scalar/imaginary reconstruction in Section 2.

- The recursive product, conjugation and pairing in Basic use the source’s parameter sign and concatenated basis. CoordinateModules supplies the free bases and dimensions.
- PairingWeightFormula and QuadraticWeightFormula express both source sums, with the same recursive weight signs. The polarization identity is expressed without division.
- The involution, imaginary-square identity, pure-product decomposition and alternating-map properties have separate exact aliases, so each assertion in the two lemmas can be reviewed independently.
- The displayed doubling and norm recursions now have direct pair-formula witnesses. The cited McCrimmon1985 Section6 is compared separately in the same guide, with its preserved page, exact hypotheses and printed operand-order discrepancy recorded.

Review witnesses: [ConjugateMultiply](Basic.lean#L314) ([proof](../../proofs/2609.11588/Basic.lean#L322)); [QuadraticIdentity](Basic.lean#L321) ([proof](../../proofs/2609.11588/Basic.lean#L335)); [ImaginarySquare](Imaginary.lean#L109) ([proof](../../proofs/2609.11588/Imaginary.lean#L112)); [PairingWeightFormula](PairingSchedule.lean#L53) ([proof](../../proofs/2609.11588/PairingSchedule.lean#L24)); [QuadraticWeightFormula](PairingSchedule.lean#L58) ([proof](../../proofs/2609.11588/PairingSchedule.lean#L47)); [ImaginaryProduct](Imaginary.lean#L120) ([proof](../../proofs/2609.11588/Imaginary.lean#L127)); [AlternatingIsImaginary](Imaginary.lean#L126) ([proof](../../proofs/2609.11588/Imaginary.lean#L141)); [AlternatingBilinear](Imaginary.lean#L132) ([proof](../../proofs/2609.11588/Imaginary.lean#L149)); [AlternatingAlternating](Imaginary.lean#L143) ([proof](../../proofs/2609.11588/Imaginary.lean#L165)); [ScalarImaginaryProduct](Imaginary.lean#L165) ([proof](../../proofs/2609.11588/Imaginary.lean#L187)); [CayleyDicksonPairProduct](Basic.lean#L135) ([proof](../../proofs/2609.11588/Basic.lean#L71)); [CayleyDicksonPairConjugate](Basic.lean#L143) ([proof](../../proofs/2609.11588/Basic.lean#L75)); [CayleyDicksonPairNorm](Basic.lean#L150) ([proof](../../proofs/2609.11588/Basic.lean#L79)).

**[The recursive formulas and coefficient hypotheses](../../sources/2609.11588/main.tex#L424).** The doubled-product expansion, two-call and one-call identities, scalar extension, coefficient formula and recursive correctness in Section 3.

- Recursion uses Lean level n+1 for the source’s doubled level. AlternatingPairExpanded records the intermediate expansion with unrestricted second halves, before DoubledAlternating splits them into scalar and imaginary parts.
- TwoCallFormula displays the half and inverse-root identities explicitly. ChooseKernelParameters constructs those inverses from the source’s unit and square-root assumptions.
- OneCallRoot requires exactly the two stated recovery maps. The higher-level one-call program checks the recovery identities only at its current root.
- The coefficient representation need not be unique. CoefficientFormula uses fixed linear input forms and fixed output weights, and the fusion statements reconstruct every represented product.
- The optimized actual programs and the direct scalar-extension evaluator have distinct correctness aliases; the latter alone is not used to claim the sharp operation counts.
- ScalarExtension.lean realizes the actual source tensor products, using the canonical finite-coordinate equivalence. Its pure-tensor formula is a⊗s↦s·algebraMap(a), and its inverse is the literal sum of standard basis vectors tensored with their S coordinates. The paper-order map also intertwines the natural right S action; the coefficient-first version is packaged as an S-linear equivalence.
- ScalarExtensionMultiplication, ScalarExtensionConjugation, ScalarExtensionPairing and ScalarExtensionAlternating prove unique extensions with the source’s pure-tensor formulas and equality with the operations already executed in S-valued coordinates. The bilinear extensions are explicitly S-bilinear for the natural tensor action. Conjugation fixes every S coefficient. ScalarExtensionRecovery proves that applying π to a⊗s recovers π(s)a.
- ImaginaryScalarExtensionEquivalence supplies the actual Vₙ⊗_R S coordinate equivalence and its commuting inclusion diagram. ScalarExtensionImaginaryRange identifies its image with the full conjugate(x)=−x subspace under the paper’s inverse-of-two hypothesis, including n=0. The proof uses the split zero-coordinate submodule and requires no flatness assumption on S.

Review witnesses: [AlternatingPairExpanded](Recursion.lean#L76) ([proof](../../proofs/2609.11588/Recursion.lean#L55)); [DoubledAlternating](Recursion.lean#L86) ([proof](../../proofs/2609.11588/Recursion.lean#L67)); [TwoCallFormula](Recursion.lean#L108) ([proof](../../proofs/2609.11588/Recursion.lean#L113)); [OneCallRoot](Coefficients.lean#L148) ([proof](../../proofs/2609.11588/Coefficients.lean#L120)); [ChooseKernelParameters](Coefficients.lean#L53) ([proof](../../proofs/2609.11588/Coefficients.lean#L17)); [NonrecursiveGeneralFusion](CoefficientFormula.lean#L79) ([proof](../../proofs/2609.11588/CoefficientFormula.lean#L53)); [RecursiveAlternatingCorrect](Algorithm.lean#L111) ([proof](../../proofs/2609.11588/Algorithm.lean#L46)); [CoefficientMultiplyCorrect](Coefficients.lean#L179) ([proof](../../proofs/2609.11588/Coefficients.lean#L162)); [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90) ([proof](../../proofs/2609.11588/PackedMultiplication.lean#L73)); [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49) ([proof](../../proofs/2609.11588/PackedOneMultiplication.lean#L20)); [ScalarExtensionPureTensors](ScalarExtension.lean#L59) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L19)); [ScalarExtensionInverseBasis](ScalarExtension.lean#L66) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L25)); [ScalarExtensionInclusion](ScalarExtension.lean#L72) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L34)); [ScalarExtensionRightScalars](ScalarExtension.lean#L79) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L38)); [ScalarExtensionRecovery](ScalarExtension.lean#L87) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L48)); [ScalarExtensionBilinear](ScalarExtension.lean#L96) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L56)); [ScalarExtensionMultiplication](ScalarExtension.lean#L115) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L95)); [ScalarExtensionConjugation](ScalarExtension.lean#L130) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L104)); [ScalarExtensionAlternating](ScalarExtension.lean#L140) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L126)); [ScalarExtensionPairing](ScalarExtension.lean#L155) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L135)); [ImaginaryScalarExtensionEquivalence](ScalarExtension.lean#L172) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L178)); [ScalarExtensionImaginaryRange](ScalarExtension.lean#L183) ([proof](../../proofs/2609.11588/ScalarExtension.lean#L221)).

**[Arithmetic, bilinear rank and coefficient storage](../../sources/2609.11588/main.tex#L779).** The general arithmetic-count theorem, its quasilinear and bilinear corollaries, the field specializations, and the linear coefficient-storage proposition in Section 4.

- The sharp source-level evaluation statements construct actual program data from the original coefficient hypotheses. Their counters include weight preparation and installation, and preserve the signed product polynomials using integer expressions.
- The general and one-call rank bounds use the original algebraic input data; compiled program correctness and separation are proved rather than assumed certificates.
- The real and finite-field corollary is divided into time/storage, existence of a common extension, the quadratic coefficient formula, and the specialized rank bounds.
- For a quadratic extension, (4.7) needs no condition on the top parameter: the rank proofs use the one-call root at levels where μ_k is a nonsquare in F and two base-ring calls where it is a square. The square case (4.8) uses base-ring calls at every level.
- Depth-first program frames, saved outputs, shared coefficient pools and preparation arrays are included in the linear storage witnesses. The source’s separate recursion-control machine words are outside the coefficient count.
- The source’s tensor-rank interpretation is now explicit. Arithmetic/BilinearTensors.lean uses the actual U*⊗(V*⊗W), proves every tensor has a finite decomposition into pure three-factor summands, and proves the least length is attained. Numerical rank≤r is equivalent to such a decomposition; an empty-set default is not used.
- The canonical contraction equivalence is proved for arbitrary input modules supplied with finite bases, over any commutative ring and with independent universes for modules and basis index types. A pure tensor contracts to (L(x)M(y))w. Thus the general finite-free identification, and not only a coordinate specialization, is available.
- TensorRank.lean defines T_Aₙ from the actual standard-basis multiplication structure constants and proves that its numerical rank bounds coincide exactly with the existing linear-form bounds. The generic quasilinear, chosen-formula two-call/one-call, real and finite-field bounds all have companion statements about this tensor. Top-parameter conditions, direct small cases and q≡3 mod4 are retained.
- All transferred formulas remain upper bounds. The new rank definition does not add an overall optimality claim or a matching lower bound absent from the source.

Review witnesses: [BranchArithmeticCounts](BranchMultiplication.lean#L87) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L96)); [BranchArithmeticSourceEvaluation](BranchMultiplication.lean#L135) ([proof](../../proofs/2609.11588/BranchMultiplication.lean#L194)); [BranchBaseNodeCounts](BranchRoot.lean#L287) ([proof](../../proofs/2609.11588/BranchRoot.lean#L210)); [BranchRootProgramLinearBounds](BranchRoot.lean#L337) ([proof](../../proofs/2609.11588/BranchRoot.lean#L417)); [BranchRootProgramVariableProducts](BranchRoot.lean#L330) ([proof](../../proofs/2609.11588/BranchRoot.lean#L360)); [FieldExtensionResources](Fields.lean#L54) ([proof](../../proofs/2609.11588/Fields.lean#L21)); [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104) ([proof](../../proofs/2609.11588/TensorRank.lean#L59)); [FiniteFieldTowerResources](Fields.lean#L86) ([proof](../../proofs/2609.11588/Fields.lean#L76)); [FiniteFieldTowerSharpRanks](SharpFields.lean#L100) ([proof](../../proofs/2609.11588/SharpFields.lean#L130)); [MultiplicationTensorRankIff](TensorRank.lean#L46) ([proof](../../proofs/2609.11588/TensorRank.lean#L22)); [PairingWeightTotalLength](ArithmeticBounds.lean#L214) ([proof](../../proofs/2609.11588/ArithmeticBounds.lean#L234)); [QuadraticKernelProductRanks](QuadraticRanks.lean#L45) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L19)); [QuadraticRootRanks](QuadraticRanks.lean#L58) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L46)); [QuasilinearMultiplication](Main.lean#L36) ([proof](../../proofs/2609.11588/Main.lean#L17)); [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52) ([proof](../../proofs/2609.11588/TensorRank.lean#L28)); [RealMultiplicationTensorRanks](TensorRank.lean#L88) ([proof](../../proofs/2609.11588/TensorRank.lean#L46)); [RealTowerResources](Fields.lean#L67) ([proof](../../proofs/2609.11588/Fields.lean#L43)); [RealTowerSharpRanks](SharpFields.lean#L84) ([proof](../../proofs/2609.11588/SharpFields.lean#L117)); [SharpArithmeticSourceEvaluation](SharpArithmetic.lean#L118) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L88)); [SharpBilinearSourceBound](SharpRank.lean#L29) ([proof](../../proofs/2609.11588/SharpRank.lean#L19)); [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63) ([proof](../../proofs/2609.11588/TensorRank.lean#L34)); [SharpOneArithmeticSourceEvaluation](SharpArithmetic.lean#L140) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L120)); [SharpOneBilinearSourceBound](SharpRank.lean#L38) ([proof](../../proofs/2609.11588/SharpRank.lean#L40)); [SharpOneMultiplicationTensorSourceBound](TensorRank.lean#L74) ([proof](../../proofs/2609.11588/TensorRank.lean#L40)); [SharpPreparedMultiplicationStorage](SharpArithmetic.lean#L92) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L62)); [SharpPreparedOneMultiplicationStorage](SharpArithmetic.lean#L98) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L70)); [SharpPreparedSmallCounts](SharpArithmetic.lean#L105) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L78)); [SquareParameterRanks](QuadraticRanks.lean#L88) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L168)); [StandardFiniteFieldMultiplicationTensorRank](TensorRank.lean#L113) ([proof](../../proofs/2609.11588/TensorRank.lean#L69)); [StandardRealMultiplicationTensorRank](TensorRank.lean#L97) ([proof](../../proofs/2609.11588/TensorRank.lean#L55)).

**[Appendix A: the octonion base case, exact counts, comparisons and the leaf-improved bound](../../sources/2609.11588/main.tex#L2042).** The counting conventions, the octonion leaf identity and its real evaluation, the real quasilinear schedule and its exact counts, the direct and Cariow–Cariowa counts, the table and comparisons, and the leaf-improved bilinear bound with its transport lemma.

- The fine convention charges additions and variable products, and charges a fixed scalar only outside 0, 1 and −1; multiplication by ι is a coordinate exchange with a sign change. It is distinct from the unit-cost model of Section 4, and the linked aliases use Program.fineCost and Program.fineFixedScalarProducts.
- Theorem A.1 is proved symbolically over every field of characteristic other than 2 containing ι, through the commutative-ring statement OctonionLeafCorrect; the verification script named in the source is not used.
- Theorem A.2 is proved for one concrete program in the Arithmetic.Program model whose four counters equal the closed forms (A.2) for n≥4 and the small triples for n≤3.
- PaperRealOperationCountTable checks all ninety table entries from the counters of the actual direct, Cariow–Cariowa and quasilinear programs, each with its own correctness theorem.
- Theorem A.5 is proved for an arbitrary field of characteristic other than 2 with the stated quadratic extension, and separately over ℝ and every odd-characteristic finite field.

Review witnesses: [OctonionLeafTheorem](QuadraticRanks.lean#L118) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L201)); [Octonion243Evaluation](OctonionLeafProgram.lean#L81) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L107)); [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L34)); [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L90)); [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L82)); [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84) ([proof](../../proofs/2609.11588/DirectBenchmark.lean#L59)); [CariowBenchmarkCounts](CariowBenchmark.lean#L63) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L96)); [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L19)); [BenchmarkThresholds](BenchmarkComparisons.lean#L136) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L191)); [LeafImprovedBilinearBound](QuadraticRanks.lean#L179) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L396)); [BaseCaseTransport](QuadraticRanks.lean#L132) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L214)); [LeafRankRemark](QuadraticRanks.lean#L221) ([proof](../../proofs/2609.11588/QuadraticRanks.lean#L457)).

**[The operation-count ratios in the performance discussion](../../sources/2609.11588/main.tex#L1590).** The two approximate ratios of arithmetic-operation counts in the discussion of the real benchmarks; the interspersed measured-time comparisons are outside the Lean claim.

- The complete table has exact totals 2096128 for direct, 1079300 for Cariow–Cariowa and 116328 for the quasilinear schedule at N=1024. BenchmarkOperationRatiosAt1024 bounds direct/QL strictly between 17.95 and 18.05 and direct/CC strictly between 1.85 and 1.95, verifying the stated one-decimal approximations 18.0 and 1.9.
- This arithmetic statement does not prove that the C implementations attain these operation schedules or establish the reported timing ratios.

Review witnesses: [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L19)); [BenchmarkOperationRatiosAt1024](BenchmarkComparisons.lean#L81) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L75)).

**[The mathematical conclusions and limits in the outlook](../../sources/2609.11588/main.tex#L1965).** The opening mathematical conclusions of Section6 and their explicit limits. The subsequent questions and prospective numerical or software improvements are research directions.

- The repeated O(N log N) arithmetic and bilinear upper bounds and O(N) auxiliary-coefficient bound are the conclusions of the same exact main and tensor-rank witnesses; they introduce no stronger hypotheses or conclusions.
- The source expressly leaves overall optimality and a matching lower bound open. The formalized comparison and addition lower bounds elsewhere in this project do not assert optimality of the entire multiplication algorithm.
- Forward-error analysis, cache behavior, accelerators and end-to-end application gains are future work in the source. Neither the exact-ring arithmetic programs nor their instruction counts claim those numerical or empirical conclusions.

Review witnesses: [QuasilinearMultiplication](Main.lean#L36) ([proof](../../proofs/2609.11588/Main.lean#L17)); [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52) ([proof](../../proofs/2609.11588/TensorRank.lean#L28)); [QuasilinearBilinearComplexity](Bilinear.lean#L51) ([proof](../../proofs/2609.11588/Bilinear.lean#L48)); [SharpPreparedMultiplicationStorage](SharpArithmetic.lean#L92) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L62)); [SharpPreparedOneMultiplicationStorage](SharpArithmetic.lean#L98) ([proof](../../proofs/2609.11588/SharpArithmetic.lean#L70)).

**[The coordinate content of the trace and commutator comparison](../../sources/2609.11588/main.tex#L482).** The explicit scalar-involution trace, imaginary subspace, commutator factor and bilinear trace pairing used in the mathematical comparison, together with the directly proved complex parameter normalization mentioned in the introduction. It does not certify the older matrix presentation or the cited theorem texts.

- TraceIdentity identifies x+conjugate(x) with the scalar2Re(x). Under the explicit inverse-of-two hypothesis, ImaginaryTraceZero identifies the kernel of that trace with the source Vₙ.
- AlternatingCommutatorNormalization proves xy−yx=2(x×ₙy), on all coordinates. For imaginary inputs, ImaginaryTracePairing proves2Re(xy)=−2⟨x,y⟩. These fix the local factors and sign over the source commutative base ring without an associativity premise.
- ComplexSplitTowerEquivalence rescales each second half by i, with inverse −i, to carry the all−1 complex tower to the all+1 tower. It preserves the source coefficient-linear involution, scalar coordinate and weighted bilinear pairing. This is a bilinear comparison and does not complex-conjugate coefficients.
- The general parameter-changing map and its actual inverse were already proved in TowerScaling for the cited technical note. The normalization statement instantiates that map; the scalar-coordinate and weighted-pairing identities are now explicit as well.
- The Brown–Hopkins1995 publisher returned HTTP403, and the retrieved OpenAlex record lists no open copy. Bibliographic and retrieval metadata are preserved under sources/literature/BrownHopkins1992 and BrownHopkins1995. Those records are not primary full text. Identifying its matrix product and trace conventions with this coordinate model remains unverified; no literature theorem is assumed by these proofs.

Review witnesses: [TraceIdentity](Imaginary.lean#L73) ([proof](../../proofs/2609.11588/Imaginary.lean#L42)); [ImaginaryTraceZero](Imaginary.lean#L88) ([proof](../../proofs/2609.11588/Imaginary.lean#L82)); [AlternatingCommutatorNormalization](Imaginary.lean#L150) ([proof](../../proofs/2609.11588/Imaginary.lean#L173)); [ImaginaryTracePairing](Imaginary.lean#L158) ([proof](../../proofs/2609.11588/Imaginary.lean#L178)); [RescaleTowerRealPart](TowerScaling.lean#L64) ([proof](../../proofs/2609.11588/TowerScaling.lean#L54)); [RescaleTowerPairing](TowerScaling.lean#L82) ([proof](../../proofs/2609.11588/TowerScaling.lean#L86)); [ComplexSplitTowerEquivalence](TowerScaling.lean#L119) ([proof](../../proofs/2609.11588/TowerScaling.lean#L136)); [RescaleTowerEquivalence](TowerScaling.lean#L105) ([proof](../../proofs/2609.11588/TowerScaling.lean#L121)).

**[The cited uniform comparison method in its original publication](../../sources/2609.11588/main.tex#L134).** The cited2015 standard Cayley–Dickson matrix procedure and M,A budgets, compared with the actual formalized baseline. Other historical algorithms and runtime claims are separate.

- The original publisher/archive PDF is preserved with its hash and four-page count. Printed pp.37–38 were inspected as images; selected passages are checked and rendered below.
- Actual matrices B,U,C,E,H identify the right product, unsigned XOR product, sparse correction, scalar-row sign and butterfly transform. The proved decomposition is EB=U−2C and the diagonalization is U=H diag(N⁻¹Hy) H.
- The full executed baseline computes E(H(Hx⊙(N⁻¹Hy))−2Cx). The proof justifies moving normalization to the result, as the actual schedule does.
- The original M,A formulas agree with the formal counters; the current paper also counts E=2N fixed products for n≥2. At N=256 the original entries38529 and71171 disagree with its formulas. Lean and the current paper have38530 additions and71172 for M+A.
- The printed block notation contains an undefined modified Hadamard block. The precise formal factorization is linked instead of asserting that expression verbatim. Generic hypercomplex-algebra coverage, fixed-operand variants and software performance are not claimed.

Review witnesses: [CariowRightMatrixProduct](CariowSource.lean#L63) ([proof](../../proofs/2609.11588/CariowSource.lean#L19)); [CariowSparseMatrixProduct](CariowSource.lean#L71) ([proof](../../proofs/2609.11588/CariowSource.lean#L37)); [CariowHadamardMatrixProduct](CariowSource.lean#L76) ([proof](../../proofs/2609.11588/CariowSource.lean#L42)); [CariowSourceMatrixFactorization](CariowSource.lean#L107) ([proof](../../proofs/2609.11588/CariowSource.lean#L118)); [CariowProgramSourceProduct](CariowSource.lean#L120) ([proof](../../proofs/2609.11588/CariowSource.lean#L130)); [CariowPublishedArithmeticCounts](CariowSource.lean#L127) ([proof](../../proofs/2609.11588/CariowSource.lean#L136)); [CariowPublishedDimension256](CariowSource.lean#L137) ([proof](../../proofs/2609.11588/CariowSource.lean#L146)).

**[Explicit matrix presentation and trace comparison](../../sources/2609.11588/main.tex#L482).** The coordinate and trace normalization part of rem:brown--hopkins, compared with Hopkins’s primary 1992 Oberwolfach abstract. The exact 1995 isomorphism claims and unscaled iteration retain their separate limits.

- The literal matrix rule and ordinary diagonal trace are specified in BrownHopkins.lean and have a selected-passage primary-source map below. The normalized S product is half the alternating product, or one quarter of the commutator.
- The explicit complex-linear change of coordinates has its specified inverse and preserves the unit and full multiplication. It uses the actual imaginary coordinate module and standard complex Cayley–Dickson product.
- The matrix trace equals 2 Re, its kernel is the imaginary subspace, and the abstract’s −(1/2) trace(xy) form equals the standard bilinear pairing on that subspace.
- This author abstract supplies formulas rather than the unavailable 1995 theorem texts. No historical classification theorem or unscaled-iteration identification is assumed by the algorithms.

Review witnesses: [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L15)); [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L21)); [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L42)); [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L67)); [BrownHopkinsTraceZero](BrownHopkins.lean#L111) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L72)); [ProductRealPartImaginary](BrownHopkins.lean#L116) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L77)); [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L91)); [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L127)); [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L134)); [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L195)).


## Cited mathematical results

The following named results and explicitly selected passages in cited literature have exact proved witnesses. The check reads each preserved PDF, verifies its recorded source hash, page locations and every linked specification and proof. Named-result maps check the complete named-result inventory; selected-passage maps check their declared passage boundaries and do not claim a complete paper inventory. The source-comparison notes state the mathematical scope that a human should review.

### [Real arithmetic schedules and operation counts for fastCD](../../sources/literature/FastCD2026/paper.pdf)

Explicit correspondence: [literature statement map](../../sources/literature/FastCD2026/lean-coverage.json). All listed witnesses have proofs; ordinary source hypotheses remain in their statements.

| Cited result | Exact specifications and proofs | Scope |
| --- | --- | --- |
| [Corollary 2.1: One-call real-input root](../../sources/literature/FastCD2026/paper.pdf#page=3) | [NegativeRealOneCallFormula](RealRankSteps.lean#L37) ([proof](../../proofs/2609.11588/RealRankSteps.lean#L17)); [OneCallRoot](Coefficients.lean#L148) ([proof](../../proofs/2609.11588/Coefficients.lean#L120)) | The explicit real identity uses a=√(-μ_n), ρ=a·I, coefficientwise Re and a⁻¹·Im at a negative top parameter. |
| [Proposition 3.1: Octonion leaf](../../sources/literature/FastCD2026/paper.pdf#page=4) | [OctonionLeafFormula](Octonion.lean#L156) ([proof](../../proofs/2609.11588/Octonion.lean#L105)); [OctonionLeafCorrect](Octonion.lean#L162) ([proof](../../proofs/2609.11588/Octonion.lean#L125)); [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L69)); [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L80)); [Octonion243Evaluation](OctonionLeafProgram.lean#L81) ([proof](../../proofs/2609.11588/OctonionLeafProgram.lean#L107)) | The four-cross-product identity and an actual complete evaluation with (M,A,E)=(72,156,15), total 243. |
| [Proposition 4.1: Addition count for the nonrecursive map](../../sources/literature/FastCD2026/paper.pdf#page=8) | [FastCDProposition41](NonrecursiveAdditionLowerBound.lean#L81) ([proof](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean#L52)); [SharpBFusedAdditionLowerBound](NonrecursiveAdditionLowerBound.lean#L55) ([proof](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean#L38)); [SharpBFusedOutputAdditionMinimum](NonrecursiveAdditionLowerBound.lean#L48) ([proof](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean#L32)); [SharpBPrescribedAdditionOptimal](NonrecursiveAdditionLowerBound.lean#L72) ([proof](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean#L45)); [SharpBFusedIndependentMatrix](NonrecursiveAdditionLowerBound.lean#L38) ([proof](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean#L23)) | The prescribed-factor evaluation at m=2^(k−1)−1 has minimum 22m+2 input/output additions and an attaining 18m-product program. |
| [Proposition 4.2: Exact arithmetic counts](../../sources/literature/FastCD2026/paper.pdf#page=10) | [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L82)); [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44) ([proof](../../proofs/2609.11588/StandardBenchmark.lean#L34)); [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L90)); [StandardMultiplicationCorrect](StandardMultiplication.lean#L46) ([proof](../../proofs/2609.11588/StandardMultiplication.lean#L19)); [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26) ([proof](../../proofs/2609.11588/StandardComplexCounts.lean#L17)) | All four closed counts in (4.1), the complete actual standard-real multiplication program, and all three small levels. |
| [Corollary 4.3: Real bilinear bound](../../sources/literature/FastCD2026/paper.pdf#page=13) | [ParameterizedRealAlternatingRanks](ParameterizedAlternatingRank.lean#L86) ([proof](../../proofs/2609.11588/ParameterizedAlternatingRank.lean#L118)); [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67) ([proof](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean#L78)); [ParameterizedComplexBudgetRank](ParameterizedAlternatingRank.lean#L69) ([proof](../../proofs/2609.11588/ParameterizedAlternatingRank.lean#L72)); [ComplexRankBudgetClosed](ParameterizedAlternatingRank.lean#L49) ([proof](../../proofs/2609.11588/ParameterizedAlternatingRank.lean#L17)); [RealRankBudgetClosed](ParameterizedAlternatingRank.lean#L53) ([proof](../../proofs/2609.11588/ParameterizedAlternatingRank.lean#L25)); [FullRankBudgetClosed](ParameterizedBenchmarkRank.lean#L53) ([proof](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean#L56)) | The two bilinear bounds and their small cases hold for every fixed sequence of nonzero real parameters, with arbitrary parameter signs. |

Source comparison:

**[Corollary 2.1](../../sources/literature/FastCD2026/paper.pdf#page=3).**

- NegativeRealOneCallFormula retains the source’s literal square-root normalization and recovered second component in equation (2.3). Its lower index n corresponds to the source’s top level n+1≥3; u,v,s,t are imaginary real vectors and γ,δ are real scalars.
- The proof derives the two explicit projection identities from a>0 and specializes the already proved general OneCallRoot theorem. No projection existence or correctness hypothesis is left for the user to supply.
- Only the top parameter must be negative for this identity. The result applies under the note’s global nonzero-parameter assumptions and the proof also works without nonzero conditions on lower parameters.

**[Proposition 3.1](../../sources/literature/FastCD2026/paper.pdf#page=4).**

- Octonion uses exactly the source coordinate order (x₁,x₂,x₃,h,y₁,y₂,y₃), the four maps of (3.1), the coefficient −I on the first transposed cross product and the coefficient 1/2 on the other three. Its transposes are ordinary bilinear transposes without coefficient conjugation.
- OctonionLeafCorrect identifies the formula with the actual standard-tower alternating product after inserting its zero unit coordinate. The ring-level identity specializes to the source’s complex coefficient algebra.
- The executable schedule includes both operands’ preprocessing, the real evaluations of the complex cross products, and the sparse output reconstruction. OctonionLeafProgramCounts and Octonion243Evaluation verify all three source counters and the total 243, with the same actual program output checked by OctonionLeafProgramAlternating.

**[Proposition 4.1](../../sources/literature/FastCD2026/paper.pdf#page=8).**

- The lower-bound hypotheses match the source’s evaluation by three real B calls: the input programs must produce the prescribed factor sums, and the 18m elementary product values are independent inputs to the linear output program.
- The trace model permits arbitrary copying, reuse and free fixed real scaling. The proved output minimum 18m and the two input contributions 2q give 22m+2, where q=2m+1.
- FastCDProposition41 specializes to every source tower level k≥2 and supplies a pivot in the actual nonempty vector index type. SharpBPrescribedAdditionOptimal joins the lower bound to the attaining program’s actual 18m products and 22m+2 additions.
- SharpBFusedIndependentMatrix identifies the literal fusion matrix with the source’s reconstruction. The transposition and arbitrary-trace lower-bound proofs are linked through the shared arithmetic dependencies below.

**[Proposition 4.2](../../sources/literature/FastCD2026/paper.pdf#page=10).**

- The statement uses the fine real arithmetic convention: variable multiplications and additions cost one, and fixed scalars outside 0,1,−1 cost one. Preparation of both variable operands is included.
- The actual complex kernel starts with the verified (72,156,15) octonion leaf. The closed-count theorem follows the literal recursive program and the source’s signed integer formulas for M_k,P_k,H_k.
- StandardMultiplicationClosedCounts gives precisely M=(36n−69)2^(n−3)+10, A=(76n−196)2^(n−3)+26, E=(16n−53)2^(n−4)+4 and T=(240n−583)2^(n−4)+40 for n≥4.
- StandardBenchmarkEvaluation supplies an actual finite-register program computing the original standard product with those counts. StandardMultiplicationSmallCounts gives the source’s (M,A,E) triples (4,2,0), (16,12,0), (58,62,0) at n=1,2,3.

**[Corollary 4.3](../../sources/literature/FastCD2026/paper.pdf#page=13).**

- The source isomorphisms D_k are diagonal fixed coordinate changes with τ_k²=−μ_k. The parameterized octonion and tower-scaling modules prove multiplication and involution compatibility and construct actual separate-product lists for the transported leaf.
- The real alternating budget is (36n−93)2^(n−3)+12 for n≥4, with small budgets 0,6,36. Negative top parameters use one complex child; positive top parameters use two real children. Both steps fit the same budget.
- Adding the scalar/imaginary reconstruction’s 3N−2 separate products gives the full bound (36n−69)2^(n−3)+10, with small full-product bounds 4,16,58. ParameterizedMultiplicationRanks states all of these conclusions under exactly the nonzero real parameter condition.
- These conclusions concern bilinear evaluation budgets, in which fixed linear coordinate changes add no input-dependent products. The exact total fine-operation counts of Proposition 4.2 remain statements about the standard tower.

Remaining literature coverage:

- All five named mathematical results have exact proved witnesses and the source comparisons above. A complete passage-by-passage map of the note’s remaining unnumbered calculations and its cited transposition theorem remains separate work; related modules are documented in the file inventory.
- The source snapshot, software implementations and benchmark-data provenance mentioned in the note are separate from the Lean arithmetic-program and bilinear theorems.

### [The scalar-ring Cayley–Dickson construction in McCrimmon (1985)](../../sources/literature/McCrimmon1985/paper.pdf)

Explicit correspondence: [literature statement map](../../sources/literature/McCrimmon1985/lean-coverage.json). All listed witnesses have proofs; ordinary source hypotheses remain in their statements.

| Cited result | Exact specifications and proofs | Scope |
| --- | --- | --- |
| [Section 6, equations (6.1)–(6.4): Multiplication, involution, norm and trace over a ring of scalars](../../sources/literature/McCrimmon1985/paper.pdf#page=20) | [CayleyDicksonPairProduct](Basic.lean#L135) ([proof](../../proofs/2609.11588/Basic.lean#L71)); [CayleyDicksonPairConjugate](Basic.lean#L143) ([proof](../../proofs/2609.11588/Basic.lean#L75)); [CayleyDicksonPairNorm](Basic.lean#L150) ([proof](../../proofs/2609.11588/Basic.lean#L79)); [ConjugateAdd](Basic.lean#L186) ([proof](../../proofs/2609.11588/Basic.lean#L116)); [ConjugateSMul](Basic.lean#L198) ([proof](../../proofs/2609.11588/Basic.lean#L136)); [ConjugateConjugate](Basic.lean#L202) ([proof](../../proofs/2609.11588/Basic.lean#L146)); [ConjugateMultiply](Basic.lean#L314) ([proof](../../proofs/2609.11588/Basic.lean#L322)); [QuadraticIdentity](Basic.lean#L321) ([proof](../../proofs/2609.11588/Basic.lean#L335)); [ScalarMultiplication](Basic.lean#L278) ([proof](../../proofs/2609.11588/Basic.lean#L276)); [ScalarLeftNucleus](ScalarNucleus.lean#L27) ([proof](../../proofs/2609.11588/ScalarNucleus.lean#L18)); [ScalarMiddleNucleus](ScalarNucleus.lean#L31) ([proof](../../proofs/2609.11588/ScalarNucleus.lean#L22)); [ScalarRightNucleus](ScalarNucleus.lean#L35) ([proof](../../proofs/2609.11588/ScalarNucleus.lean#L26)); [TraceIdentity](Imaginary.lean#L73) ([proof](../../proofs/2609.11588/Imaginary.lean#L42)); [RealPartPair](Imaginary.lean#L56) ([proof](../../proofs/2609.11588/Imaginary.lean#L23)); [CoordinateModuleBasisApply](CoordinateModules.lean#L66) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L19)); [CoordinateModuleBasisCard](CoordinateModules.lean#L70) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L24)); [CoordinateModuleFree](CoordinateModules.lean#L82) ([proof](../../proofs/2609.11588/CoordinateModules.lean#L39)) | The cited construction is realized by the actual recursively doubled free modules starting with the commutative coefficient ring. The product, involution, scalar norm and trace formulas have exact proved witnesses. This is a selected-passage comparison, not a complete inventory of the 1985 paper’s named theorems. |

Source comparison:

**[Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20).**

- The main paper cites Section6 for its scalar-ring construction, with A₀=R, Aₙ=Aₙ₋₁⊕Aₙ₋₁, units μₖ, and two invertible. The Lean coordinate modules are those actual doubled free modules. CoordinateModuleBasisApply, CoordinateModuleBasisCard and CoordinateModuleFree identify the standard basis and its size 2ⁿ over an arbitrary commutative ring.
- The primary page image was inspected at printed p.103/PDF p.20. The preceding inline formula prints ac+μb*d, whereas numbered equation(6.2) prints ac+μd*b. These are different operand orders. The main paper’s eq:CD-product and CayleyDicksonPairProduct use the numbered equation(6.2); this map does not assert equivalence with the preceding inline expression.
- CayleyDicksonPairProduct has four arbitrary lower-level inputs and both doubled output coordinates, with the source’s literal conjugation and operand order. CayleyDicksonPairConjugate is equation(6.3). ConjugateAdd, ConjugateSMul, ConjugateConjugate and ConjugateMultiply prove that this operation is a coefficient-linear involution reversing actual products.
- CayleyDicksonPairNorm states N(a+bℓ)=N(a)−μN(b) for the actual quadratic form. QuadraticIdentity proves x conjugate(x)=conjugate(x) x=scalar(N(x)), so this is the source’s scalar norm rather than an unrelated recursive counter.
- The source trace is T(x)=x+conjugate(x). TraceIdentity identifies it with scalar(2Re(x)), and RealPartPair gives Re(a,b)=Re(a), hence T(a+bℓ)=T(a) in equation(6.4). These identities do not require division by two.
- ScalarMultiplication proves that scalar elements act by the coefficient scalar action and commute with all elements. The three ScalarNucleus aliases separately prove associating in every position; no associativity of the whole doubled algebra is assumed.
- McCrimmon introduces cancellable μ and discusses nondegeneracy, general starting algebras, Cayley bimodules and classification results. The main paper specializes to unit parameters, which satisfy its cancellability requirement. The displayed algebra identities verified here hold even without that restriction. This map claims the cited construction for the main paper’s iterated scalar-ring towers, not all of the surrounding generic-algebra equivalences or theorems.

Remaining literature coverage:

- Only the cited Section6 construction, equations(6.1)–(6.4), is mapped here, in its iterated scalar-ring specialization used by the main paper. This selected-passage map does not inventory or claim proofs of all named results in the 1985 paper.
- The source’s preceding inline product discrepancy is recorded explicitly above. Generic starting-algebra converses, nondegeneracy equivalences, bimodule classifications and later Section6 structural theorems are outside these proof claims and are not assumed by the multiplication algorithm.

### [The original Cariow–Cariowa comparison procedure](../../sources/literature/CariowCariowa2015/paper.pdf)

Explicit correspondence: [literature statement map](../../sources/literature/CariowCariowa2015/lean-coverage.json). All listed witnesses have proofs; ordinary source hypotheses remain in their statements.

| Cited result | Exact specifications and proofs | Scope |
| --- | --- | --- |
| [Equations (5)–(8) and Figures 3–4: Explicit signed matrix decomposition and Hadamard procedure](../../sources/literature/CariowCariowa2015/paper.pdf#page=2) | [CariowRightMatrixProduct](CariowSource.lean#L63) ([proof](../../proofs/2609.11588/CariowSource.lean#L19)); [CariowToeplitzMatrixProduct](CariowSource.lean#L67) ([proof](../../proofs/2609.11588/CariowSource.lean#L28)); [CariowSparseMatrixProduct](CariowSource.lean#L71) ([proof](../../proofs/2609.11588/CariowSource.lean#L37)); [CariowHadamardMatrixProduct](CariowSource.lean#L76) ([proof](../../proofs/2609.11588/CariowSource.lean#L42)); [CariowSignMatrixInvolution](CariowSource.lean#L80) ([proof](../../proofs/2609.11588/CariowSource.lean#L61)); [CariowSignedMatrixDecomposition](CariowSource.lean#L84) ([proof](../../proofs/2609.11588/CariowSource.lean#L71)); [CariowRightMatrixFactorization](CariowSource.lean#L89) ([proof](../../proofs/2609.11588/CariowSource.lean#L89)); [CariowSourceNormalization](CariowSource.lean#L95) ([proof](../../proofs/2609.11588/CariowSource.lean#L94)); [CariowToeplitzHadamardFactorization](CariowSource.lean#L100) ([proof](../../proofs/2609.11588/CariowSource.lean#L104)); [CariowSourceMatrixFactorization](CariowSource.lean#L107) ([proof](../../proofs/2609.11588/CariowSource.lean#L118)); [CariowSourceProductCorrect](CariowSource.lean#L114) ([proof](../../proofs/2609.11588/CariowSource.lean#L123)); [CariowProgramSourceProduct](CariowSource.lean#L120) ([proof](../../proofs/2609.11588/CariowSource.lean#L130)) | The typed factorization separates C from2C and verifies the explicit operations of the figures, including normalization movement. The printed block product is not asserted verbatim. |
| [The printed multiplication and addition formulas: The variable-operand budget and fixed-scaling convention](../../sources/literature/CariowCariowa2015/paper.pdf#page=3) | [CariowPublishedArithmeticCounts](CariowSource.lean#L127) ([proof](../../proofs/2609.11588/CariowSource.lean#L136)); [CariowCorrectionTotalClosed](CariowCorrections.lean#L83) ([proof](../../proofs/2609.11588/CariowCorrections.lean#L159)); [CariowProductBudgetClosed](CariowBenchmark.lean#L57) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L85)); [CariowBenchmarkCounts](CariowBenchmark.lean#L63) ([proof](../../proofs/2609.11588/CariowBenchmark.lean#L96)); [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34) ([proof](../../proofs/2609.11588/BenchmarkComparisons.lean#L19)) | The proved M,A formulas match the original convention. The current paper additionally charges E=2N fixed scalings. |
| [Tables 1–3 at dimension 256: The two off-by-one printed entries](../../sources/literature/CariowCariowa2015/paper.pdf#page=3) | [CariowPublishedDimension256](CariowSource.lean#L137) ([proof](../../proofs/2609.11588/CariowSource.lean#L146)) | The formula and actual program give A=38530 and M+A=71172; the printed entries are38529 and71171. |

Source comparison:

**[Equations (5)–(8) and Figures 3–4](../../sources/literature/CariowCariowa2015/paper.pdf#page=2).**

- For the standard Cayley–Dickson basis, Lean proves EB=U−2C and U=H diag(N⁻¹Hy) H using actual matrices and matrix–vector products.
- The printed(7) uses an undefined modified Hadamard block. Its sparse notation also leaves the factor2 implicit in places. The formal statement fixes these operations explicitly.
- The executed program normalizes the result; the source normalizes Hy first. CariowSourceNormalization proves this movement valid.

**[The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3).**

- The original omits powers-of-two scalings; Lean counts normalization and active correction instructions separately.
- At N=4, M drops from16 to8, exactly50%; strict greater-than-half wording needs this exception.

**[Tables 1–3 at dimension 256](../../sources/literature/CariowCariowa2015/paper.pdf#page=3).**

- Both page-image entries were inspected. The theorem proves corrected values and inequalities, rather than certifying the erroneous entries.

Remaining literature coverage:

- Only the cited standard Cayley–Dickson procedure and budget are mapped. No universal claim for arbitrary hypercomplex algebras is inferred.
- Ambiguous block notation, two numerical errors and the strict-half exception are explicit limits. Tables4–6, fixed-operand variants and hardware/runtime claims are not certified.

### [Matrix product and trace form in Hopkins’s 1992 Oberwolfach abstract](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf)

Explicit correspondence: [literature statement map](../../sources/literature/Hopkins1992Oberwolfach/lean-coverage.json). All listed witnesses have proofs; ordinary source hypotheses remain in their statements.

| Cited result | Exact specifications and proofs | Scope |
| --- | --- | --- |
| [Hopkins abstract, displayed matrix product: Normalized complex matrix coordinates, multiplication and unit](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf#page=8) | [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L21)); [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L42)); [ProductRealPartImaginary](BrownHopkins.lean#L116) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L77)); [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L134)); [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L195)) | The explicit product, including its coefficients −2,+2, is compared with standard complex Cayley–Dickson doubling. The input S product is normalized as (1/2) of the alternating product, hence (1/4) of the commutator. |
| [Hopkins abstract, final iteration convention: Matrix trace, imaginary vectors and the bilinear trace form](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf#page=8) | [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L15)); [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L67)); [BrownHopkinsTraceZero](BrownHopkins.lean#L111) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L72)); [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L91)); [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127) ([proof](../../proofs/2609.11588/BrownHopkins.lean#L127)) | The ordinary matrix trace and the displayed −(1/2) trace(xy) form are evaluated on the explicit coordinate model. |

Source comparison:

**[Hopkins abstract, displayed matrix product](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf#page=8).**

- The p.8 image was inspected. The set display appears to repeat a on its diagonal; the product and the listed free scalar parameters distinguish a,b. The formalization follows the displayed product with those two independent scalars.
- The coordinate map sends (r+u,s+v) to ((r+i s,r−i s),(−u+i v,u+i v)). Its stated inverse, complex linearity, unit and full product preservation are proved at every level, including level zero.
- The input-vector normalization is part of the formalized construction. No assertion identifies this normalized input with the abstract’s unscaled iterative commutator, and no classification or derivation-algebra result from the surrounding paragraph is a theorem input.

**[Hopkins abstract, final iteration convention](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf#page=8).**

- The trace is the sum of the diagonal entries. Under the proved coordinate map it is exactly 2 Re(x); its zero space is precisely the paper’s imaginary subspace.
- The trace of the actual matrix product equals 2 Re of the actual Cayley–Dickson product. On imaginary inputs, −(1/2) of that trace is exactly the standard bilinear pairing, without complex conjugation of coefficients.
- The selected passage states the commutator convention. The factor four relating it to the normalized S product is proved explicitly; the unscaled historical iteration and the cited 1995 isomorphisms remain separate review obligations.

Remaining literature coverage:

- Only the two selected formula passages in Hopkins’s contribution are mapped. Other contributions, classification statements and derivation-algebra results in the 24-page proceedings are outside this map.
- The 1992 and 1995 journal articles remain unavailable. This primary author abstract supports the explicit matrix and trace comparison; it does not verify the cited 1995 Lemmas3.17,4.4 or Theorem4.6, nor identify an unscaled iteration with the normalized input.


## Source-result map

The labels below are the paper's exact LaTeX labels. Linked entries cite the source result or specify its conditional main-theorem entry point; their statement lists show which part is formalized. This map records the correspondence and leaves source coverage review distinct from proof checking.

| Source result or formula | Review entries |
| --- | --- |
| [thm:intro-main](../../sources/2609.11588/main.tex#L184) | [Main](#file-20), [ProductProgram](#file-37), [RootProgram](#file-58), [BranchMultiplication](#file-88) |
| [eq:CD-product](../../sources/2609.11588/main.tex#L246) | [Basic](#file-1) |
| [eq:pairing](../../sources/2609.11588/main.tex#L267) | [Basic](#file-1) |
| [eq:weights](../../sources/2609.11588/main.tex#L272) | [PairingSchedule](#file-6) |
| [lem:involution](../../sources/2609.11588/main.tex#L297) | [Basic](#file-1), [Imaginary](#file-5) |
| [def:alternating-product](../../sources/2609.11588/main.tex#L330) | [Imaginary](#file-5) |
| [eq:cross-def](../../sources/2609.11588/main.tex#L332) | [Imaginary](#file-5) |
| [lem:pure-product](../../sources/2609.11588/main.tex#L337) | [Imaginary](#file-5) |
| [eq:pure-product](../../sources/2609.11588/main.tex#L339) | [Imaginary](#file-5) |
| [prop:scalar--imaginary](../../sources/2609.11588/main.tex#L397) | [Imaginary](#file-5), [RootArithmetic](#file-52), [PackedReconstruction](#file-77) |
| [eq:scalar--imaginary](../../sources/2609.11588/main.tex#L400) | [Imaginary](#file-5), [SharpResidual](#file-69), [SharpScalarImaginary](#file-74), [PackedReconstruction](#file-77), [SharpMultiplication](#file-78), [BranchMultiplication](#file-88) |
| [eq:imaginary-splitting](../../sources/2609.11588/main.tex#L430) | [Recursion](#file-9), [PackedNonrecursive](#file-36), [PackedCoordinates](#file-43) |
| [prop:doubled-alt](../../sources/2609.11588/main.tex#L434) | [Recursion](#file-9) |
| [eq:DH](../../sources/2609.11588/main.tex#L437) | [Recursion](#file-9), [Coefficients](#file-19) |
| [eq:doubled-alt](../../sources/2609.11588/main.tex#L444) | [Recursion](#file-9) |
| [eq:cross-expanded](../../sources/2609.11588/main.tex#L460) | [Recursion](#file-9) |
| [eq:coefficient-hypothesis](../../sources/2609.11588/main.tex#L503) | [Coefficients](#file-19), [BranchRoot](#file-80) |
| [thm:two-call](../../sources/2609.11588/main.tex#L544) | [Recursion](#file-9), [Algorithm](#file-13), [RecursiveLinear](#file-38), [KernelStep](#file-41), [ExtensionRankSteps](#file-97) |
| [eq:zpm](../../sources/2609.11588/main.tex#L547) | [Recursion](#file-9), [SharpOperands](#file-55), [PackedRecombination](#file-64), [SharpKernelStep](#file-65) |
| [eq:two-call-formula](../../sources/2609.11588/main.tex#L556) | [Recursion](#file-9), [SharpRecombination](#file-60), [PackedRecombination](#file-64), [SharpKernelStep](#file-65) |
| [cor:one-call](../../sources/2609.11588/main.tex#L628) | [Coefficients](#file-19), [SharpOneOperands](#file-59), [SharpOneRoot](#file-68), [PackedOneRoot](#file-76), [BranchRoot](#file-80), [PackedOneMultiplication](#file-84), [ExtensionRankSteps](#file-97) |
| [eq:nonrecursive-map](../../sources/2609.11588/main.tex#L661) | [PairingSchedule](#file-6), [Algorithm](#file-13), [NonrecursiveProgram](#file-25), [SharpNonrecursive](#file-31), [PackedNonrecursive](#file-36), [PackedRoot](#file-72) |
| [eq:coefficient-decomposition](../../sources/2609.11588/main.tex#L674) | [FiniteModel](#file-24), [SparseExtension](#file-32), [ProductProgram](#file-37), [CoefficientFormula](#file-40) |
| [eq:general-fusion](../../sources/2609.11588/main.tex#L682) | [SparseExtension](#file-32), [NonrecursiveExtension](#file-34), [CoefficientFormula](#file-40), [SharpFusion](#file-54), [PackedFusion](#file-57), [SharpKernelStep](#file-65) |
| [alg:multiplication](../../sources/2609.11588/main.tex#L704) | [Basic](#file-1), [Algorithm](#file-13), [PreparedWeights](#file-17), [Coefficients](#file-19), [NonrecursiveProgram](#file-25), [NonrecursiveExtension](#file-34), [RecursiveLinear](#file-38), [KernelStep](#file-41), [PackedCoordinates](#file-43), [KernelProgram](#file-47), [RootArithmetic](#file-52), [UnitCoordinates](#file-56), [RootProgram](#file-58), [SharpOneOperands](#file-59), [SharpRootProjection](#file-61), [SharpKernelStep](#file-65), [PackedKernel](#file-67), [SharpOneRoot](#file-68), [SharpRootStep](#file-70), [PackedRoot](#file-72), [PackedOneRoot](#file-76), [SharpMultiplication](#file-78), [BranchRoot](#file-80), [PackedMultiplication](#file-81), [PackedOneMultiplication](#file-84), [BranchMultiplication](#file-88), [ExtensionRankSteps](#file-97) |
| [prop:correctness](../../sources/2609.11588/main.tex#L756) | [Algorithm](#file-13), [Coefficients](#file-19), [RootProgram](#file-58), [PackedKernel](#file-67), [PackedRoot](#file-72), [PackedOneRoot](#file-76), [BranchRoot](#file-80), [PackedMultiplication](#file-81), [BranchMultiplication](#file-88) |
| [thm:arithmetic](../../sources/2609.11588/main.tex#L804) | [PairingSchedule](#file-6), [WeightsSchedule](#file-12), [PreparedWeights](#file-17), [FiniteModel](#file-24), [CoordinatePrograms](#file-28), [SharpNonrecursive](#file-31), [ProductProgram](#file-37), [CoefficientArithmetic](#file-45), [SharpFusion](#file-54), [SharpOperands](#file-55), [UnitCoordinates](#file-56), [PackedFusion](#file-57), [SharpOneOperands](#file-59), [SharpRecombination](#file-60), [SharpRootProjection](#file-61), [ArithmeticBounds](#file-62), [PackedKernel](#file-67), [SharpResidual](#file-69), [SharpRootStep](#file-70), [SharpScalarImaginary](#file-74), [PackedOneRoot](#file-76), [SharpMultiplication](#file-78), [BranchRoot](#file-80), [PackedMultiplication](#file-81), [PackedOneMultiplication](#file-84), [SharpArithmetic](#file-86), [BranchMultiplication](#file-88), [SharpFields](#file-89) |
| [eq:general-arithmetic-counts](../../sources/2609.11588/main.tex#L815) | [ArithmeticBounds](#file-62), [PackedRoot](#file-72), [PackedMultiplication](#file-81), [SharpArithmetic](#file-86), [BranchMultiplication](#file-88) |
| [eq:one-call-counts](../../sources/2609.11588/main.tex#L830) | [ArithmeticBounds](#file-62), [SharpOneRoot](#file-68), [PackedOneRoot](#file-76), [PackedOneMultiplication](#file-84), [SharpArithmetic](#file-86) |
| [eq:call-bound](../../sources/2609.11588/main.tex#L902) | [ArithmeticBounds](#file-62), [PackedKernel](#file-67) |
| [eq:root-bound](../../sources/2609.11588/main.tex#L927) | [ArithmeticBounds](#file-62), [SharpRootStep](#file-70), [PackedRoot](#file-72), [BranchRoot](#file-80) |
| [cor:quasilinear](../../sources/2609.11588/main.tex#L1000) | [Fields](#file-23) |
| [thm:rank](../../sources/2609.11588/main.tex#L1026) | [Bilinear](#file-63), [SharpMultiplication](#file-78), [PackedMultiplication](#file-81), [PackedOneMultiplication](#file-84), [BranchMultiplication](#file-88), [SharpRank](#file-90), [TensorRank](#file-94) |
| [eq:general-rank-bound](../../sources/2609.11588/main.tex#L1028) | [PackedMultiplication](#file-81), [BranchMultiplication](#file-88), [SharpFields](#file-89), [SharpRank](#file-90), [TensorRank](#file-94) |
| [eq:one-call-rank-bound](../../sources/2609.11588/main.tex#L1035) | [PackedOneMultiplication](#file-84), [SharpRank](#file-90), [TensorRank](#file-94) |
| [cor:field-real](../../sources/2609.11588/main.tex#L1133) | [Fields](#file-23), [CoefficientFormula](#file-40), [PackedMultiplication](#file-81), [PackedOneMultiplication](#file-84), [SharpFields](#file-89), [TensorRank](#file-94), [ExtensionRankSteps](#file-97), [QuadraticRanks](#file-100), [QuadraticTensorRanks](#file-102) |
| [eq:field-one-call-bound](../../sources/2609.11588/main.tex#L1146) | [PackedOneMultiplication](#file-84), [SharpFields](#file-89), [BenchmarkComparisons](#file-92), [TensorRank](#file-94), [QuadraticRanks](#file-100) |
| [eq:field-square-bound](../../sources/2609.11588/main.tex#L1152) | [QuadraticRanks](#file-100), [QuadraticTensorRanks](#file-102) |
| [eq:real-input-products](../../sources/2609.11588/main.tex#L1196) | [QuadraticRanks](#file-100) |
| [prop:workspace](../../sources/2609.11588/main.tex#L1278) | [WeightsSchedule](#file-12), [PreparedWeights](#file-17), [KernelStep](#file-41), [PackedCoordinates](#file-43), [KernelProgram](#file-47), [SharpFusion](#file-54), [RootProgram](#file-58), [ArithmeticBounds](#file-62), [SharpKernelStep](#file-65), [PackedKernel](#file-67), [SharpRootStep](#file-70), [PackedRoot](#file-72), [PackedOneRoot](#file-76), [BranchRoot](#file-80), [PackedMultiplication](#file-81), [PackedOneMultiplication](#file-84), [SharpArithmetic](#file-86), [BranchMultiplication](#file-88) |
| [eq:leaf-maps](../../sources/2609.11588/main.tex#L2106) | [QuadraticRanks](#file-100) |
| [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119) | [ExtensionRankSteps](#file-97), [QuadraticRanks](#file-100) |
| [eq:octonion-leaf](../../sources/2609.11588/main.tex#L2125) | [QuadraticRanks](#file-100) |
| [eq:real-fusion](../../sources/2609.11588/main.tex#L2205) | **No explicit label reference: correspondence review required.** |
| [thm:real-counts](../../sources/2609.11588/main.tex#L2220) | **No explicit label reference: correspondence review required.** |
| [eq:real-counts](../../sources/2609.11588/main.tex#L2223) | **No explicit label reference: correspondence review required.** |
| [eq:kernel-counts](../../sources/2609.11588/main.tex#L2274) | **No explicit label reference: correspondence review required.** |
| [prop:direct-cc-counts](../../sources/2609.11588/main.tex#L2315) | **No explicit label reference: correspondence review required.** |
| [cor:comparisons](../../sources/2609.11588/main.tex#L2397) | **No explicit label reference: correspondence review required.** |
| [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422) | [ExtensionRankSteps](#file-97), [QuadraticRanks](#file-100), [QuadraticTensorRanks](#file-102) |
| [eq:leaf-rank-bound](../../sources/2609.11588/main.tex#L2428) | [QuadraticRanks](#file-100), [QuadraticTensorRanks](#file-102) |
| [lem:transport](../../sources/2609.11588/main.tex#L2453) | [ExtensionRankSteps](#file-97), [QuadraticRanks](#file-100) |

## Complete file inventory

This inventory covers all 204 Lean files in this paper or infrastructure directory (102 specifications and 102 proof files).

| Entry | Purpose | Exact statement coverage |
| --- | --- | --- |
| [1. Basic](#file-1) | Cayley–Dickson coordinates and elementary identities | 46/46 |
| [2. DirectBenchmark](#file-2) | The direct standard-basis multiplication benchmark | 6/6 |
| [3. ImplementationClaims](#file-3) | Mathematical facts stated in the implementation section | 3/3 |
| [4. ClassicalMembers](#file-4) | The familiar first members of the standard real tower | 4/4 |
| [5. Imaginary](#file-5) | Scalar and imaginary parts | 22/22 |
| [6. PairingSchedule](#file-6) | Diagonal weighted pairings and their concrete arithmetic program | 4/4 |
| [7. ScalarNucleus](#file-7) | Scalar elements associate in every position | 3/3 |
| [8. Octonion](#file-8) | The fastCD octonion leaf identity | 13/13 |
| [9. Recursion](#file-9) | The doubled alternating product and the two-call identity | 9/9 |
| [10. StandardBasisGeometry](#file-10) | Standard basis signs used in the Cariow correction | 5/5 |
| [11. TowerScaling](#file-11) | Diagonal changes of Cayley–Dickson doubling parameters | 11/11 |
| [12. WeightsSchedule](#file-12) | Linear-time preparation of the diagonal pairing weights | 14/14 |
| [13. Algorithm](#file-13) | The recursive multiplication algorithm | 4/4 |
| [14. CariowCorrections](#file-14) | Cariow–Cariowa sparse correction identities and sizes | 9/9 |
| [15. OctonionInput](#file-15) | Actual real input preparation for the octonion leaf | 8/8 |
| [16. OctonionRank](#file-16) | Separate product formulas for the fastCD octonion leaf | 6/6 |
| [17. PreparedWeights](#file-17) | Executed weight preparation and installation of the evaluation pool | 13/13 |
| [18. CariowCorrectionProgram](#file-18) | Actual sparse correction products and sums | 6/6 |
| [19. Coefficients](#file-19) | Scalar extension and coefficient recovery | 20/20 |
| [20. Main](#file-20) | Main quasilinear Cayley–Dickson multiplication specification | 1/1 |
| [21. OctonionCross](#file-21) | Actual real cross-product stage of the octonion leaf | 9/9 |
| [22. CariowFinal](#file-22) | Actual Cariow correction doubling, subtraction and output signs | 6/6 |
| [23. Fields](#file-23) | Field specializations of quasilinear multiplication | 11/11 |
| [24. FiniteModel](#file-24) | Finite coordinate representations for the coefficient algebra | 13/13 |
| [25. NonrecursiveProgram](#file-25) | A concrete sparse program for the nonrecursive map | 8/8 |
| [26. OctonionReconstruction](#file-26) | The actual 32-addition, 15-halving octonion reconstruction | 10/10 |
| [27. CariowBenchmark](#file-27) | Complete actual Cariow–Cariowa comparison schedule | 5/5 |
| [28. CoordinatePrograms](#file-28) | Base-ring programs for coefficient-algebra linear arithmetic | 3/3 |
| [29. OctonionLeafProgram](#file-29) | The complete 243-operation octonion leaf | 6/6 |
| [30. ParameterizedOctonion](#file-30) | Transporting the 72-product octonion formula | 2/2 |
| [31. SharpNonrecursive](#file-31) | The nonrecursive map with the source's sharp arithmetic counts | 13/13 |
| [32. SparseExtension](#file-32) | Sparse bilinear scalar extension through finite generators | 8/8 |
| [33. CariowSource](#file-33) | The original Cariow–Cariowa matrix procedure | 14/14 |
| [34. NonrecursiveExtension](#file-34) | Base-ring execution of the nonrecursive coefficient-algebra map | 2/2 |
| [35. NonrecursiveOutputMatrix](#file-35) | The prescribed six-product nonrecursive output matrix | 8/8 |
| [36. PackedNonrecursive](#file-36) | Nonunit tower coordinates for the sharp nonrecursive evaluator | 15/15 |
| [37. ProductProgram](#file-37) | A concrete bilinear base-ring program for coefficient multiplication | 8/8 |
| [38. RecursiveLinear](#file-38) | Counted linear stages of the two-call recursion | 5/5 |
| [39. StandardBFine](#file-39) | The standard nonrecursive map in fine real arithmetic | 5/5 |
| [40. CoefficientFormula](#file-40) | General coefficient formulas and fusion | 7/7 |
| [41. KernelStep](#file-41) | One complete counted step of the two-call kernel | 24/24 |
| [42. NonrecursiveGraphLowerBound](#file-42) | Addition lower bounds with a graph output algorithm | 2/2 |
| [43. PackedCoordinates](#file-43) | Nonunit coordinates across one recursive split | 13/13 |
| [44. StandardBFusion](#file-44) | The actual sharp nonrecursive complex evaluator | 7/7 |
| [45. CoefficientArithmetic](#file-45) | Counted linear arithmetic for general coefficient fusion | 11/11 |
| [46. CoordinateModules](#file-46) | The standard free modules and their imaginary coordinates | 14/14 |
| [47. KernelProgram](#file-47) | The complete recursive kernel as a base-ring program | 6/6 |
| [48. NonrecursiveAdditionLowerBound](#file-48) | The unrestricted addition lower bound in Proposition 4.1 | 5/5 |
| [49. OctonionCoordinates](#file-49) | The source octonion order in exact recursive tower coordinates | 7/7 |
| [50. BrownHopkins](#file-50) | Matrix coordinates and the Brown–Hopkins trace convention | 10/10 |
| [51. OctonionSeparation](#file-51) | Separate real factors in the actual octonion evaluation | 5/5 |
| [52. RootArithmetic](#file-52) | Linear-size arithmetic around the recursive root | 6/6 |
| [53. ScalarExtension](#file-53) | The source tensor products in actual program coordinates | 12/12 |
| [54. SharpFusion](#file-54) | The actual chosen-formula evaluator of the nonrecursive map | 13/13 |
| [55. SharpOperands](#file-55) | Sharing fixed-root products between the two operand signs | 9/9 |
| [56. UnitCoordinates](#file-56) | The source's unit-generator inclusion without arithmetic | 11/11 |
| [57. PackedFusion](#file-57) | Chosen-formula fusion on the tower's nonunit coordinates | 7/7 |
| [58. RootProgram](#file-58) | The full base-ring multiplication program | 9/9 |
| [59. SharpOneOperands](#file-59) | Direct preparation of the one-call root's two plus operands | 6/6 |
| [60. SharpRecombination](#file-60) | Sharp linear recombination of the two recursive results | 15/15 |
| [61. SharpRootProjection](#file-61) | Projecting only the two recovered root vectors | 7/7 |
| [62. ArithmeticBounds](#file-62) | Numerical bookkeeping in the sharp arithmetic-count proof | 21/21 |
| [63. Bilinear](#file-63) | Bilinear decompositions of Cayley--Dickson multiplication | 3/3 |
| [64. PackedRecombination](#file-64) | Connecting the sharp linear programs to the recursive tower | 3/3 |
| [65. SharpKernelStep](#file-65) | One sharp two-call kernel step | 8/8 |
| [66. StandardComplexLinear](#file-66) | Literal real linear stages at a standard complex node | 11/11 |
| [67. PackedKernel](#file-67) | The sharp recursive kernel on nonunit coordinates | 16/16 |
| [68. SharpOneRoot](#file-68) | The actual one-call base-ring root step | 8/8 |
| [69. SharpResidual](#file-69) | Sharp scalar and mixed terms for full multiplication | 10/10 |
| [70. SharpRootStep](#file-70) | The sharp two-call root over the original base ring | 10/10 |
| [71. StandardComplexNode](#file-71) | One complete standard complex recursive node | 7/7 |
| [72. PackedRoot](#file-72) | The optimized root on the original base-ring operands | 16/16 |
| [73. SharpBilinearMaps](#file-73) | The separate-product rank of the two real local maps | 4/4 |
| [74. SharpScalarImaginary](#file-74) | Complete sharp scalar-imaginary reconstruction | 6/6 |
| [75. StandardComplexKernel](#file-75) | The complete standard complex kernel with the octonion leaf | 14/14 |
| [76. PackedOneRoot](#file-76) | The complete one-call root family in the source coordinates | 10/10 |
| [77. PackedReconstruction](#file-77) | Sharp reconstruction in the original tower coordinates | 5/5 |
| [78. SharpMultiplication](#file-78) | Actual composition of an alternating root and reconstruction | 6/6 |
| [79. StandardComplexCounts](#file-79) | Closed counts of the actual standard complex kernel | 2/2 |
| [80. BranchRoot](#file-80) | The branching base-ring routine `AltR_n` | 14/14 |
| [81. PackedMultiplication](#file-81) | Sharp multiplication with an actually evaluated alternating root | 11/11 |
| [82. StandardRealRoot](#file-82) | The actual one-call real root of the standard benchmark | 9/9 |
| [83. StandardReconstructionFine](#file-83) | Fine standard scalar-imaginary reconstruction | 4/4 |
| [84. PackedOneMultiplication](#file-84) | Full multiplication with the source's one-call root | 11/11 |
| [85. StandardRealKernel](#file-85) | Standard real alternating-product family in the tower basis | 10/10 |
| [86. SharpArithmetic](#file-86) | The source's complete sharp arithmetic bounds | 9/9 |
| [87. StandardMultiplication](#file-87) | Complete standard real benchmark multiplication programs | 4/4 |
| [88. BranchMultiplication](#file-88) | Complete multiplication with the branching routine `AltR_n` | 8/8 |
| [89. SharpFields](#file-89) | Sharp rank consequences over the reals and finite fields | 7/7 |
| [90. SharpRank](#file-90) | The sharp rank corollary from the original coefficient hypotheses | 2/2 |
| [91. StandardBenchmark](#file-91) | Exact standard real benchmark evaluation | 3/3 |
| [92. BenchmarkComparisons](#file-92) | Comparisons between the three actual real multiplication programs | 10/10 |
| [93. StandardBenchmarkRank](#file-93) | Bilinear extraction from the actual standard benchmark | 5/5 |
| [94. TensorRank](#file-94) | Rank bounds for the actual multiplication tensor | 8/8 |
| [95. ComplexKernelRank](#file-95) | Real bilinear rank of the complex kernels | 5/5 |
| [96. RankCoordinateMaps](#file-96) | Fixed coordinate maps in the sign-dependent real rank argument | 7/7 |
| [97. ExtensionRankSteps](#file-97) | Rank steps over a base ring and a coefficient extension | 11/11 |
| [98. RealRankSteps](#file-98) | The explicit real one-call identity and the sign-dependent rank steps | 5/5 |
| [99. ParameterizedAlternatingRank](#file-99) | Uniform real alternating-product rank for arbitrary parameter signs | 7/7 |
| [100. QuadraticRanks](#file-100) | Bilinear bounds over fields with a quadratic coefficient extension | 16/16 |
| [101. ParameterizedBenchmarkRank](#file-101) | Full real multiplication rank with arbitrary nonzero parameters | 5/5 |
| [102. QuadraticTensorRanks](#file-102) | Tensor-rank forms of the field bounds | 4/4 |

<a id="file-1"></a>
### 1. Basic

**Purpose:** Cayley–Dickson coordinates and elementary identities.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 2, from the definition of `A₀` through Lemma `lem:involution`. The standard tower in [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), equation `eq:CD-product`, is the specialization `μ k = -1`.

The cited scalar-ring construction is McCrimmon (1985), [sources/literature/McCrimmon1985/paper.pdf](../../sources/literature/McCrimmon1985/paper.pdf), Section 6, printed p. 103/PDF p. 20, equations (6.2)–(6.4). The three pair statements below expose those formulas directly. The source's preceding inline product prints `μ b* d`; equation (6.2) prints `μ d* b`, which is the convention used here and in the main paper's `eq:CD-product`.

An index is an `n`-bit word. Its first bit chooses the first or second half of the recursively concatenated basis. Thus the all-false word is the unit coordinate. Multiplication below is the Cayley–Dickson product; the pointwise multiplication inherited by the coordinate function type is never used to denote the algebra product.

Statements are proposition-valued definitions. Their proof declarations in `proofs/2609.11588/Basic.lean` refer to these exact propositions. There are no unproved theorem declarations or axioms in this file.

**Supports source results through imports:** `thm:intro-main`, `eq:CD-product`, `eq:pairing`, `eq:weights`, `lem:involution`, `def:alternating-product`, `eq:cross-def`, `lem:pure-product`, `eq:pure-product`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `prop:doubled-alt`, `eq:DH`, `eq:doubled-alt`, `eq:cross-expanded`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Basic.lean](Basic.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:involution](../../sources/2609.11588/main.tex#L297): [ConjugateMultiply](Basic.lean#L314), [QuadraticIdentity](Basic.lean#L321).
- [eq:pairing](../../sources/2609.11588/main.tex#L267): [PairingSymmetric](Basic.lean#L287), [PairingAdditive](Basic.lean#L292), [PairingHomogeneous](Basic.lean#L300), [QuadraticAdd](Basic.lean#L308).
- [Scalar multiplication agrees on both sides](../../sources/2609.11588/main.tex#L283): [ScalarMultiplication](Basic.lean#L278).
- [eq:CD-product](../../sources/2609.11588/main.tex#L246): [CayleyDicksonPairProduct](Basic.lean#L135), [CayleyDicksonPairConjugate](Basic.lean#L143), [CayleyDicksonPairNorm](Basic.lean#L150).
- [The introductory direct-recursion multiplication count](../../sources/2609.11588/main.tex#L101): [CayleyDicksonPairProduct](Basic.lean#L135).

Exact cited-source witnesses in this file:

- [Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20): [CayleyDicksonPairProduct](Basic.lean#L135), [CayleyDicksonPairConjugate](Basic.lean#L143), [CayleyDicksonPairNorm](Basic.lean#L150), [ConjugateAdd](Basic.lean#L186), [ConjugateSMul](Basic.lean#L198), [ConjugateConjugate](Basic.lean#L202), [ConjugateMultiply](Basic.lean#L314), [QuadraticIdentity](Basic.lean#L321), [ScalarMultiplication](Basic.lean#L278).

Definitions and structures: [Coordinates](Basic.lean#L45), [left](Basic.lean#L50), [right](Basic.lean#L54), [pair](Basic.lean#L58), [conjugate](Basic.lean#L63), [scalar](Basic.lean#L68), [unitVector](Basic.lean#L73), [multiply](Basic.lean#L80), [pairing](Basic.lean#L92), [quadratic](Basic.lean#L100).

Exact statement coverage: **46/46** aliases have proofs.

Statements: [ZeroIndexCons](Basic.lean#L107), [ScalarCoordinateFormula](Basic.lean#L113), [LeftPair](Basic.lean#L117), [RightPair](Basic.lean#L120), [PairHalves](Basic.lean#L124), [HalvesExt](Basic.lean#L128), [CayleyDicksonPairProduct](Basic.lean#L135), [CayleyDicksonPairConjugate](Basic.lean#L143), [CayleyDicksonPairNorm](Basic.lean#L150), [LeftAdd](Basic.lean#L156), [RightAdd](Basic.lean#L160), [LeftZero](Basic.lean#L164), [RightZero](Basic.lean#L167), [LeftNeg](Basic.lean#L170), [RightNeg](Basic.lean#L174), [LeftSMul](Basic.lean#L178), [RightSMul](Basic.lean#L182), [ConjugateAdd](Basic.lean#L186), [ConjugateZero](Basic.lean#L190), [ConjugateNeg](Basic.lean#L193), [ConjugateSMul](Basic.lean#L198), [ConjugateConjugate](Basic.lean#L202), [AddMultiply](Basic.lean#L206), [MultiplyAdd](Basic.lean#L210), [MultiplicationAdditive](Basic.lean#L215), [SMulMultiply](Basic.lean#L222), [MultiplySMul](Basic.lean#L227), [MultiplicationHomogeneous](Basic.lean#L233), [ZeroMultiply](Basic.lean#L240), [MultiplyZero](Basic.lean#L244), [NegMultiply](Basic.lean#L248), [MultiplyNeg](Basic.lean#L252), [ScalarAdd](Basic.lean#L256), [ScalarSMul](Basic.lean#L260), [ScalarZero](Basic.lean#L264), [ScalarNeg](Basic.lean#L267), [ScalarAsSMul](Basic.lean#L270), [ConjugateScalar](Basic.lean#L273), [ScalarMultiplication](Basic.lean#L278), [ScalarMultiplyScalar](Basic.lean#L283), [PairingSymmetric](Basic.lean#L287), [PairingAdditive](Basic.lean#L292), [PairingHomogeneous](Basic.lean#L300), [QuadraticAdd](Basic.lean#L308), [ConjugateMultiply](Basic.lean#L314), [QuadraticIdentity](Basic.lean#L321).

Proof locations: [proofs/Basic.lean](../../proofs/2609.11588/Basic.lean)

Direct project dependencies: None.

Direct dependents: [proofs/Basic.lean](../../proofs/2609.11588/Basic.lean), [specs/ClassicalMembers.lean](ClassicalMembers.lean), [specs/Imaginary.lean](Imaginary.lean), [specs/PairingSchedule.lean](PairingSchedule.lean), [specs/QuadraticRanks.lean](QuadraticRanks.lean), [specs/ScalarNucleus.lean](ScalarNucleus.lean), [specs/LoopAlgebras/Basic.lean](../LoopAlgebras/Basic.lean)

**Proof file:** [proofs/2609.11588/Basic.lean](../../proofs/2609.11588/Basic.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:involution](../../sources/2609.11588/main.tex#L297): [ConjugateMultiply](Basic.lean#L314), [QuadraticIdentity](Basic.lean#L321).
- [eq:pairing](../../sources/2609.11588/main.tex#L267): [PairingSymmetric](Basic.lean#L287), [PairingAdditive](Basic.lean#L292), [PairingHomogeneous](Basic.lean#L300), [QuadraticAdd](Basic.lean#L308).
- [Scalar multiplication agrees on both sides](../../sources/2609.11588/main.tex#L283): [ScalarMultiplication](Basic.lean#L278).
- [eq:CD-product](../../sources/2609.11588/main.tex#L246): [CayleyDicksonPairProduct](Basic.lean#L135), [CayleyDicksonPairConjugate](Basic.lean#L143), [CayleyDicksonPairNorm](Basic.lean#L150).
- [The introductory direct-recursion multiplication count](../../sources/2609.11588/main.tex#L101): [CayleyDicksonPairProduct](Basic.lean#L135).

Exact cited-source witnesses in this file:

- [Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20): [CayleyDicksonPairProduct](Basic.lean#L135), [CayleyDicksonPairConjugate](Basic.lean#L143), [CayleyDicksonPairNorm](Basic.lean#L150), [ConjugateAdd](Basic.lean#L186), [ConjugateSMul](Basic.lean#L198), [ConjugateConjugate](Basic.lean#L202), [ConjugateMultiply](Basic.lean#L314), [QuadraticIdentity](Basic.lean#L321), [ScalarMultiplication](Basic.lean#L278).

Verifies **46** exact specification aliases: [ZeroIndexCons](Basic.lean#L107), [ScalarCoordinateFormula](Basic.lean#L113), [LeftPair](Basic.lean#L117), [RightPair](Basic.lean#L120), [PairHalves](Basic.lean#L124), [HalvesExt](Basic.lean#L128), [CayleyDicksonPairProduct](Basic.lean#L135), [CayleyDicksonPairConjugate](Basic.lean#L143), [CayleyDicksonPairNorm](Basic.lean#L150), [LeftAdd](Basic.lean#L156), [RightAdd](Basic.lean#L160), [LeftZero](Basic.lean#L164), [RightZero](Basic.lean#L167), [LeftNeg](Basic.lean#L170), [RightNeg](Basic.lean#L174), [LeftSMul](Basic.lean#L178), [RightSMul](Basic.lean#L182), [ConjugateZero](Basic.lean#L190), [ConjugateAdd](Basic.lean#L186), [ConjugateNeg](Basic.lean#L193), [ConjugateSMul](Basic.lean#L198), [ConjugateConjugate](Basic.lean#L202), [MultiplicationAdditive](Basic.lean#L215), [AddMultiply](Basic.lean#L206), [MultiplyAdd](Basic.lean#L210), [MultiplicationHomogeneous](Basic.lean#L233), [SMulMultiply](Basic.lean#L222), [MultiplySMul](Basic.lean#L227), [ZeroMultiply](Basic.lean#L240), [MultiplyZero](Basic.lean#L244), [NegMultiply](Basic.lean#L248), [MultiplyNeg](Basic.lean#L252), [ScalarZero](Basic.lean#L264), [ScalarAdd](Basic.lean#L256), [ScalarSMul](Basic.lean#L260), [ScalarNeg](Basic.lean#L267), [ScalarAsSMul](Basic.lean#L270), [ConjugateScalar](Basic.lean#L273), [ScalarMultiplication](Basic.lean#L278), [PairingSymmetric](Basic.lean#L287), [ScalarMultiplyScalar](Basic.lean#L283), [PairingAdditive](Basic.lean#L292), [PairingHomogeneous](Basic.lean#L300), [QuadraticAdd](Basic.lean#L308), [ConjugateMultiply](Basic.lean#L314), [QuadraticIdentity](Basic.lean#L321).

Direct project dependencies: [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/ClassicalMembers.lean](../../proofs/2609.11588/ClassicalMembers.lean), [proofs/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean), [proofs/PairingSchedule.lean](../../proofs/2609.11588/PairingSchedule.lean), [proofs/ScalarNucleus.lean](../../proofs/2609.11588/ScalarNucleus.lean), [proofs/LoopAlgebras/Basic.lean](../../proofs/LoopAlgebras/Basic.lean), [proofs/LoopAlgebras/Convolution.lean](../../proofs/LoopAlgebras/Convolution.lean), [proofs/LoopAlgebras/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean), [proofs/LoopAlgebras/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean), [proofs.lean](../../proofs.lean)

<a id="file-2"></a>
### 2. DirectBenchmark

**Purpose:** The direct standard-basis multiplication benchmark.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), pp. 15–16, the direct multiplication recurrence and its closed counts. The actual evaluator below expands each output into its `N` signed coordinate products, using the already specified exact standard-basis sign rule. Its `N²` separate products and `N` nonempty sums implement the same direct basis expansion as four recursive half-size products. Only stored signs are used, so its fine fixed-scalar count is zero. The full quadratic coefficient table and all program frames are included in storage.

**Supports source results through imports:** `eq:field-one-call-bound`.

**Specification file:** [specs/2609.11588/DirectBenchmark.lean](DirectBenchmark.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:direct-cc-counts](../../sources/2609.11588/main.tex#L2315): [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78), [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84), [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98).
- [tab:operation-counts](../../sources/2609.11588/main.tex#L2360): [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78).
- [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347): [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84).
- [The introductory direct-recursion multiplication count](../../sources/2609.11588/main.tex#L101): [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98), [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78), [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84).

Definitions and structures: [DirectBasisTerm](DirectBenchmark.lean#L34), [directBasisLeft](DirectBenchmark.lean#L37), [directBasisRight](DirectBenchmark.lean#L40), [directBasisReconstruction](DirectBenchmark.lean#L45), [directMultiplicationProgram](DirectBenchmark.lean#L52).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [DirectProductCoordinates](DirectBenchmark.lean#L60), [DirectBasisReconstructionCounts](DirectBenchmark.lean#L69), [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78), [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84), [DirectMultiplicationProgramSeparated](DirectBenchmark.lean#L93), [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98).

Proof locations: [proofs/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean)

Direct project dependencies: [specs/Arithmetic/EfficientMatrices.lean](../Arithmetic/EfficientMatrices.lean), [specs/Arithmetic/FinePools.lean](../Arithmetic/FinePools.lean), [specs/Arithmetic/ProductResources.lean](../Arithmetic/ProductResources.lean), [specs/LoopAlgebras/Decomposition.lean](../LoopAlgebras/Decomposition.lean)

Direct dependents: [proofs/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean), [specs/BenchmarkComparisons.lean](BenchmarkComparisons.lean), [specs/CariowCorrections.lean](CariowCorrections.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:direct-cc-counts](../../sources/2609.11588/main.tex#L2315): [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78), [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84), [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98).
- [tab:operation-counts](../../sources/2609.11588/main.tex#L2360): [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78).
- [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347): [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84).
- [The introductory direct-recursion multiplication count](../../sources/2609.11588/main.tex#L101): [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98), [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78), [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84).

Verifies **6** exact specification aliases: [DirectProductCoordinates](DirectBenchmark.lean#L60), [DirectBasisReconstructionCounts](DirectBenchmark.lean#L69), [DirectMultiplicationProgramCorrect](DirectBenchmark.lean#L78), [DirectMultiplicationProgramCounts](DirectBenchmark.lean#L84), [DirectMultiplicationProgramSeparated](DirectBenchmark.lean#L93), [DirectBenchmarkRecurrences](DirectBenchmark.lean#L98).

Direct project dependencies: [proofs/Arithmetic/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean), [proofs/Arithmetic/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [proofs/Arithmetic/ProductResources.lean](../../proofs/Arithmetic/ProductResources.lean), [proofs/LoopAlgebras/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [specs/DirectBenchmark.lean](DirectBenchmark.lean)

Direct dependents: [proofs/BenchmarkComparisons.lean](../../proofs/2609.11588/BenchmarkComparisons.lean), [proofs/CariowCorrections.lean](../../proofs/2609.11588/CariowCorrections.lean), [proofs.lean](../../proofs.lean)

<a id="file-3"></a>
### 3. ImplementationClaims

**Purpose:** Mathematical facts stated in the implementation section.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section `sec:implementation`. The section reports software and measurements, which are outside these statements, but it also states three exact facts. Over a finite field `F_q` of odd characteristic, the coefficient algebra `S=F_q[ι]/(ι²+1)` of the finite-field schedule satisfies the hypotheses of Section `sec:recursion` and is a field exactly when `q ≡ 3 (mod 4)`. Over `ℂ`, the counts `(36n-81)2^(n-2)+18` of the kernel and `3N-2` of the reconstruction give `83,722` real multiplications at `N=1024`, against `4,194,304` for direct multiplication, a ratio of about `50.1`. Finally, `A_n` has zero divisors for `n ≥ 4`, among them `(e₁+e₁₀)(e₄-e₁₅)=0` at `N=512`.

**Specification file:** [specs/2609.11588/ImplementationClaims.lean](ImplementationClaims.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The finite-field coefficient algebra satisfies the hypotheses of Section 3](../../sources/2609.11588/main.tex#L1687): [FiniteFieldCoefficientAlgebra](ImplementationClaims.lean#L45).
- [Real multiplication counts over ℂ at N=1024](../../sources/2609.11588/main.tex#L1640): [ComplexScheduleProductCounts](ImplementationClaims.lean#L60).
- [Zero divisors of the standard tower](../../sources/2609.11588/main.tex#L1940): [StandardZeroDivisorPair](ImplementationClaims.lean#L69).

Definitions and structures: [standardIndex](ImplementationClaims.lean#L35).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [FiniteFieldCoefficientAlgebra](ImplementationClaims.lean#L45), [ComplexScheduleProductCounts](ImplementationClaims.lean#L60), [StandardZeroDivisorPair](ImplementationClaims.lean#L69).

Proof locations: [proofs/ImplementationClaims.lean](../../proofs/2609.11588/ImplementationClaims.lean)

Direct project dependencies: [specs/LoopAlgebras/Coefficients.lean](../LoopAlgebras/Coefficients.lean), [specs/LoopAlgebras/Decomposition.lean](../LoopAlgebras/Decomposition.lean)

Direct dependents: [proofs/ImplementationClaims.lean](../../proofs/2609.11588/ImplementationClaims.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ImplementationClaims.lean](../../proofs/2609.11588/ImplementationClaims.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The finite-field coefficient algebra satisfies the hypotheses of Section 3](../../sources/2609.11588/main.tex#L1687): [FiniteFieldCoefficientAlgebra](ImplementationClaims.lean#L45).
- [Real multiplication counts over ℂ at N=1024](../../sources/2609.11588/main.tex#L1640): [ComplexScheduleProductCounts](ImplementationClaims.lean#L60).
- [Zero divisors of the standard tower](../../sources/2609.11588/main.tex#L1940): [StandardZeroDivisorPair](ImplementationClaims.lean#L69).

Verifies **3** exact specification aliases: [ComplexScheduleProductCounts](ImplementationClaims.lean#L60), [StandardZeroDivisorPair](ImplementationClaims.lean#L69), [FiniteFieldCoefficientAlgebra](ImplementationClaims.lean#L45).

Direct project dependencies: [proofs/Fields.lean](../../proofs/2609.11588/Fields.lean), [proofs/LoopAlgebras/Coefficients.lean](../../proofs/LoopAlgebras/Coefficients.lean), [proofs/LoopAlgebras/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [specs/ImplementationClaims.lean](ImplementationClaims.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-4"></a>
### 4. ClassicalMembers

**Purpose:** The familiar first members of the standard real tower.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the first paragraph of the introduction: A₀=R, A₁≅ℂ, A₂≅ℍ and A₃≅𝕆. The coordinate maps below use the source's recursively concatenated basis order. The quaternion identification is valid over every commutative base ring. The octonion target is explicitly the usual doubling of that quaternion algebra, with its actual nonassociative product, rather than the pointwise product on its underlying pair type.

The equivalences are linear and preserve the unit, multiplication and conjugation. The source algebras retain the `multiply` operation from Basic.lean; their coordinate function types are not given the wrong pointwise algebra product.

**Specification file:** [specs/2609.11588/ClassicalMembers.lean](ClassicalMembers.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The scalar, complex, quaternion and octonion members in their literal presentations](../../sources/2609.11588/main.tex#L99): [ClassicalScalarEquivalence](ClassicalMembers.lean#L81), [ClassicalComplexEquivalence](ClassicalMembers.lean#L91), [ClassicalQuaternionEquivalence](ClassicalMembers.lean#L101), [ClassicalOctonionEquivalence](ClassicalMembers.lean#L113).

Definitions and structures: [classicalScalarCoordinates](ClassicalMembers.lean#L34), [classicalComplexCoordinates](ClassicalMembers.lean#L38), [classicalComplexInverse](ClassicalMembers.lean#L42), [classicalQuaternionCoordinates](ClassicalMembers.lean#L47), [classicalQuaternionInverse](ClassicalMembers.lean#L52), [ClassicalOctonion](ClassicalMembers.lean#L58), [classicalOctonionMultiply](ClassicalMembers.lean#L62), [classicalOctonionConjugate](ClassicalMembers.lean#L66), [classicalOctonionCoordinates](ClassicalMembers.lean#L70), [classicalOctonionInverse](ClassicalMembers.lean#L74).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [ClassicalScalarEquivalence](ClassicalMembers.lean#L81), [ClassicalComplexEquivalence](ClassicalMembers.lean#L91), [ClassicalQuaternionEquivalence](ClassicalMembers.lean#L101), [ClassicalOctonionEquivalence](ClassicalMembers.lean#L113).

Proof locations: [proofs/ClassicalMembers.lean](../../proofs/2609.11588/ClassicalMembers.lean)

Direct project dependencies: [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/ClassicalMembers.lean](../../proofs/2609.11588/ClassicalMembers.lean), [specs/LoopAlgebras/SmallRanks.lean](../LoopAlgebras/SmallRanks.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ClassicalMembers.lean](../../proofs/2609.11588/ClassicalMembers.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The scalar, complex, quaternion and octonion members in their literal presentations](../../sources/2609.11588/main.tex#L99): [ClassicalScalarEquivalence](ClassicalMembers.lean#L81), [ClassicalComplexEquivalence](ClassicalMembers.lean#L91), [ClassicalQuaternionEquivalence](ClassicalMembers.lean#L101), [ClassicalOctonionEquivalence](ClassicalMembers.lean#L113).

Verifies **4** exact specification aliases: [ClassicalScalarEquivalence](ClassicalMembers.lean#L81), [ClassicalComplexEquivalence](ClassicalMembers.lean#L91), [ClassicalQuaternionEquivalence](ClassicalMembers.lean#L101), [ClassicalOctonionEquivalence](ClassicalMembers.lean#L113).

Direct project dependencies: [proofs/Basic.lean](../../proofs/2609.11588/Basic.lean), [specs/ClassicalMembers.lean](ClassicalMembers.lean)

Direct dependents: [proofs/LoopAlgebras/SmallRanks.lean](../../proofs/LoopAlgebras/SmallRanks.lean), [proofs.lean](../../proofs.lean)

<a id="file-5"></a>
### 5. Imaginary

**Purpose:** Scalar and imaginary parts.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 2, definitions of `Re`, `Im`, and `Vₙ`, Definition `def:alternating-product`, Lemma `lem:pure-product`, and Proposition `prop:scalar--imaginary`.

The parameter `half` is the inverse of `2`: statements requiring this assume `half * 2 = 1`. This expresses the paper's hypothesis `2 ∈ Rˣ` without introducing a choice of inverse into the coefficient-ring instance. The final normalization statements also spell out the local trace and commutator calculations discussed in Remark `rem:brown--hopkins`. They use the explicitly defined scalar-involution trace `2 Re(x)`; matching a separate literature presentation is a different claim.

**Supports source results through imports:** `thm:intro-main`, `lem:involution`, `def:alternating-product`, `eq:cross-def`, `lem:pure-product`, `eq:pure-product`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `prop:doubled-alt`, `eq:DH`, `eq:doubled-alt`, `eq:cross-expanded`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Imaginary.lean](Imaginary.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:involution](../../sources/2609.11588/main.tex#L297): [ImaginarySquare](Imaginary.lean#L109).
- [lem:pure-product](../../sources/2609.11588/main.tex#L337): [ImaginaryProduct](Imaginary.lean#L120), [AlternatingIsImaginary](Imaginary.lean#L126), [AlternatingBilinear](Imaginary.lean#L132), [AlternatingAlternating](Imaginary.lean#L143).
- [prop:scalar--imaginary](../../sources/2609.11588/main.tex#L397): [ScalarImaginaryProduct](Imaginary.lean#L165).
- [Trace, scalar/imaginary splitting and the characterization of imaginary elements](../../sources/2609.11588/main.tex#L286): [TraceIdentity](Imaginary.lean#L73), [ScalarImaginarySplit](Imaginary.lean#L100), [ImaginaryIff](Imaginary.lean#L82), [ImaginaryPartIsImaginary](Imaginary.lean#L104).
- [rem:brown--hopkins](../../sources/2609.11588/main.tex#L482): [ImaginaryTraceZero](Imaginary.lean#L88), [AlternatingCommutatorNormalization](Imaginary.lean#L150), [ImaginaryTracePairing](Imaginary.lean#L158), [TraceIdentity](Imaginary.lean#L73).

Exact cited-source witnesses in this file:

- [Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20): [TraceIdentity](Imaginary.lean#L73), [RealPartPair](Imaginary.lean#L56).

Definitions and structures: [realPart](Imaginary.lean#L31), [imaginaryPart](Imaginary.lean#L34), [IsImaginary](Imaginary.lean#L38), [alternating](Imaginary.lean#L43).

Exact statement coverage: **22/22** aliases have proofs.

Statements: [ImaginaryCoordinateFormula](Imaginary.lean#L52), [RealPartPair](Imaginary.lean#L56), [RealPartLeft](Imaginary.lean#L60), [RealPartScalar](Imaginary.lean#L64), [RealPartLinear](Imaginary.lean#L67), [TraceIdentity](Imaginary.lean#L73), [RealPartConjugate](Imaginary.lean#L77), [ImaginaryIff](Imaginary.lean#L82), [ImaginaryTraceZero](Imaginary.lean#L88), [ImaginaryAdd](Imaginary.lean#L92), [ImaginarySMul](Imaginary.lean#L96), [ScalarImaginarySplit](Imaginary.lean#L100), [ImaginaryPartIsImaginary](Imaginary.lean#L104), [ImaginarySquare](Imaginary.lean#L109), [ImaginaryAnticommutator](Imaginary.lean#L115), [ImaginaryProduct](Imaginary.lean#L120), [AlternatingIsImaginary](Imaginary.lean#L126), [AlternatingBilinear](Imaginary.lean#L132), [AlternatingAlternating](Imaginary.lean#L143), [AlternatingCommutatorNormalization](Imaginary.lean#L150), [ImaginaryTracePairing](Imaginary.lean#L158), [ScalarImaginaryProduct](Imaginary.lean#L165).

Proof locations: [proofs/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean)

Direct project dependencies: [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean), [specs/Octonion.lean](Octonion.lean), [specs/Recursion.lean](Recursion.lean), [specs/StandardBasisGeometry.lean](StandardBasisGeometry.lean), [specs/TowerScaling.lean](TowerScaling.lean)

**Proof file:** [proofs/2609.11588/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:involution](../../sources/2609.11588/main.tex#L297): [ImaginarySquare](Imaginary.lean#L109).
- [lem:pure-product](../../sources/2609.11588/main.tex#L337): [ImaginaryProduct](Imaginary.lean#L120), [AlternatingIsImaginary](Imaginary.lean#L126), [AlternatingBilinear](Imaginary.lean#L132), [AlternatingAlternating](Imaginary.lean#L143).
- [prop:scalar--imaginary](../../sources/2609.11588/main.tex#L397): [ScalarImaginaryProduct](Imaginary.lean#L165).
- [Trace, scalar/imaginary splitting and the characterization of imaginary elements](../../sources/2609.11588/main.tex#L286): [TraceIdentity](Imaginary.lean#L73), [ScalarImaginarySplit](Imaginary.lean#L100), [ImaginaryIff](Imaginary.lean#L82), [ImaginaryPartIsImaginary](Imaginary.lean#L104).
- [rem:brown--hopkins](../../sources/2609.11588/main.tex#L482): [ImaginaryTraceZero](Imaginary.lean#L88), [AlternatingCommutatorNormalization](Imaginary.lean#L150), [ImaginaryTracePairing](Imaginary.lean#L158), [TraceIdentity](Imaginary.lean#L73).

Exact cited-source witnesses in this file:

- [Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20): [TraceIdentity](Imaginary.lean#L73), [RealPartPair](Imaginary.lean#L56).

Verifies **22** exact specification aliases: [ImaginaryCoordinateFormula](Imaginary.lean#L52), [RealPartPair](Imaginary.lean#L56), [RealPartLeft](Imaginary.lean#L60), [RealPartScalar](Imaginary.lean#L64), [RealPartLinear](Imaginary.lean#L67), [TraceIdentity](Imaginary.lean#L73), [RealPartConjugate](Imaginary.lean#L77), [ImaginaryIff](Imaginary.lean#L82), [ImaginaryTraceZero](Imaginary.lean#L88), [ImaginaryAdd](Imaginary.lean#L92), [ImaginarySMul](Imaginary.lean#L96), [ScalarImaginarySplit](Imaginary.lean#L100), [ImaginaryPartIsImaginary](Imaginary.lean#L104), [ImaginarySquare](Imaginary.lean#L109), [ImaginaryAnticommutator](Imaginary.lean#L115), [ImaginaryProduct](Imaginary.lean#L120), [AlternatingIsImaginary](Imaginary.lean#L126), [AlternatingBilinear](Imaginary.lean#L132), [AlternatingAlternating](Imaginary.lean#L143), [AlternatingCommutatorNormalization](Imaginary.lean#L150), [ImaginaryTracePairing](Imaginary.lean#L158), [ScalarImaginaryProduct](Imaginary.lean#L165).

Direct project dependencies: [proofs/Basic.lean](../../proofs/2609.11588/Basic.lean), [specs/Imaginary.lean](Imaginary.lean)

Direct dependents: [proofs/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean), [proofs/Octonion.lean](../../proofs/2609.11588/Octonion.lean), [proofs/Recursion.lean](../../proofs/2609.11588/Recursion.lean), [proofs/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean), [proofs/TowerScaling.lean](../../proofs/2609.11588/TowerScaling.lean), [proofs.lean](../../proofs.lean)

<a id="file-6"></a>
### 6. PairingSchedule

**Purpose:** Diagonal weighted pairings and their concrete arithmetic program.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 2's diagonal pairing and quadratic form in equation `eq:weights`, the pairing terms in equation `eq:nonrecursive-map`, and the reconstruction and weight preparation in Theorem `thm:arithmetic`.

This file identifies the recursive algebraic pairing with its coordinate weight table and supplies the evaluation program once that fixed table has been prepared. The cost of preparing the table is a separate step; it is not included in this evaluation program's count.

**Supports source results through imports:** `thm:intro-main`, `eq:weights`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PairingSchedule.lean](PairingSchedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [eq:weights](../../sources/2609.11588/main.tex#L272): [PairingWeightHalves](PairingSchedule.lean#L47), [PairingWeightFormula](PairingSchedule.lean#L53), [QuadraticWeightFormula](PairingSchedule.lean#L58).

Definitions and structures: [pairingWeights](PairingSchedule.lean#L32), [pairingProgram](PairingSchedule.lean#L39).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [PairingWeightHalves](PairingSchedule.lean#L47), [PairingWeightFormula](PairingSchedule.lean#L53), [QuadraticWeightFormula](PairingSchedule.lean#L58), [PairingProgramCorrect](PairingSchedule.lean#L63).

Proof locations: [proofs/PairingSchedule.lean](../../proofs/2609.11588/PairingSchedule.lean)

Direct project dependencies: [specs/Basic.lean](Basic.lean), [specs/Arithmetic/Reduction.lean](../Arithmetic/Reduction.lean)

Direct dependents: [proofs/PairingSchedule.lean](../../proofs/2609.11588/PairingSchedule.lean), [specs/NonrecursiveProgram.lean](NonrecursiveProgram.lean), [specs/StandardBasisGeometry.lean](StandardBasisGeometry.lean), [specs/WeightsSchedule.lean](WeightsSchedule.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PairingSchedule.lean](../../proofs/2609.11588/PairingSchedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [eq:weights](../../sources/2609.11588/main.tex#L272): [PairingWeightHalves](PairingSchedule.lean#L47), [PairingWeightFormula](PairingSchedule.lean#L53), [QuadraticWeightFormula](PairingSchedule.lean#L58).

Verifies **4** exact specification aliases: [PairingWeightHalves](PairingSchedule.lean#L47), [PairingWeightFormula](PairingSchedule.lean#L53), [QuadraticWeightFormula](PairingSchedule.lean#L58), [PairingProgramCorrect](PairingSchedule.lean#L63).

Direct project dependencies: [proofs/Basic.lean](../../proofs/2609.11588/Basic.lean), [proofs/Arithmetic/Reduction.lean](../../proofs/Arithmetic/Reduction.lean), [specs/PairingSchedule.lean](PairingSchedule.lean)

Direct dependents: [proofs/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean), [proofs/WeightsSchedule.lean](../../proofs/2609.11588/WeightsSchedule.lean), [proofs.lean](../../proofs.lean)

<a id="file-7"></a>
### 7. ScalarNucleus

**Purpose:** Scalar elements associate in every position.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 2, the assertion that scalar elements are central in every `A_n`, used when moving coefficient factors in the recursive identities. The already specified scalar-multiplication identity gives their commutation with all elements. These statements additionally record all three associating identities explicitly, since the ambient Cayley–Dickson multiplication is not assumed associative.

**Specification file:** [specs/2609.11588/ScalarNucleus.lean](ScalarNucleus.lean).

Exact cited-source witnesses in this file:

- [Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20): [ScalarLeftNucleus](ScalarNucleus.lean#L27), [ScalarMiddleNucleus](ScalarNucleus.lean#L31), [ScalarRightNucleus](ScalarNucleus.lean#L35).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [ScalarLeftNucleus](ScalarNucleus.lean#L27), [ScalarMiddleNucleus](ScalarNucleus.lean#L31), [ScalarRightNucleus](ScalarNucleus.lean#L35).

Proof locations: [proofs/ScalarNucleus.lean](../../proofs/2609.11588/ScalarNucleus.lean)

Direct project dependencies: [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/ScalarNucleus.lean](../../proofs/2609.11588/ScalarNucleus.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ScalarNucleus.lean](../../proofs/2609.11588/ScalarNucleus.lean).

Exact cited-source witnesses in this file:

- [Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20): [ScalarLeftNucleus](ScalarNucleus.lean#L27), [ScalarMiddleNucleus](ScalarNucleus.lean#L31), [ScalarRightNucleus](ScalarNucleus.lean#L35).

Verifies **3** exact specification aliases: [ScalarLeftNucleus](ScalarNucleus.lean#L27), [ScalarMiddleNucleus](ScalarNucleus.lean#L31), [ScalarRightNucleus](ScalarNucleus.lean#L35).

Direct project dependencies: [proofs/Basic.lean](../../proofs/2609.11588/Basic.lean), [specs/ScalarNucleus.lean](ScalarNucleus.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-8"></a>
### 8. Octonion

**Purpose:** The fastCD octonion leaf identity.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1, equations (3.1)–(3.4). This is the octonion base case cited in [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 5 and Table `tab:operation-counts`. The preserved PDF's URL and digest are in its sibling `source.json`.

The seven coordinates have the literal source order `(x₁,x₂,x₃,h,y₁,y₂,y₃)`, after the zero unit coordinate. The formulas are stated over a commutative coefficient ring, with explicit `ι²=-1` and `half*2=1` hypotheses. In particular they apply to the complexified standard real octonions. The transpose is ordinary transpose, without coefficient conjugation. The arithmetic evaluation counts are a separate schedule claim.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Octonion.lean](Octonion.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionLeafCorrect](Octonion.lean#L162), [OctonionLeafLinear](Octonion.lean#L135), [OctonionLeafTransposeIdentity](Octonion.lean#L144).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/FastCD2026/paper.pdf#page=4): [OctonionLeafFormula](Octonion.lean#L156), [OctonionLeafCorrect](Octonion.lean#L162).

Definitions and structures: [cross3](Octonion.lean#L33), [octonionInsert](Octonion.lean#L38), [octonionRead](Octonion.lean#L43), [octonionCross](Octonion.lean#L50), [octonionLeafMap](Octonion.lean#L64), [octonionLeafTranspose](Octonion.lean#L75), [octonionLeaf](Octonion.lean#L83).

Exact statement coverage: **13/13** aliases have proofs.

Statements: [Cross3Alternating](Octonion.lean#L90), [Cross3Bilinear](Octonion.lean#L95), [OctonionInsertRead](Octonion.lean#L102), [OctonionInsertLinear](Octonion.lean#L107), [OctonionReadInsert](Octonion.lean#L113), [OctonionInsertImaginary](Octonion.lean#L118), [OctonionCommutator](Octonion.lean#L122), [OctonionAlternatingFormula](Octonion.lean#L129), [OctonionLeafLinear](Octonion.lean#L135), [OctonionLeafTransposeIdentity](Octonion.lean#L144), [OctonionLeafPolynomial](Octonion.lean#L150), [OctonionLeafFormula](Octonion.lean#L156), [OctonionLeafCorrect](Octonion.lean#L162).

Proof locations: [proofs/Octonion.lean](../../proofs/2609.11588/Octonion.lean)

Direct project dependencies: [specs/Imaginary.lean](Imaginary.lean)

Direct dependents: [proofs/Octonion.lean](../../proofs/2609.11588/Octonion.lean), [specs/OctonionInput.lean](OctonionInput.lean), [specs/OctonionRank.lean](OctonionRank.lean), [specs/QuadraticRanks.lean](QuadraticRanks.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/Octonion.lean](../../proofs/2609.11588/Octonion.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionLeafCorrect](Octonion.lean#L162), [OctonionLeafLinear](Octonion.lean#L135), [OctonionLeafTransposeIdentity](Octonion.lean#L144).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/FastCD2026/paper.pdf#page=4): [OctonionLeafFormula](Octonion.lean#L156), [OctonionLeafCorrect](Octonion.lean#L162).

Verifies **13** exact specification aliases: [Cross3Alternating](Octonion.lean#L90), [Cross3Bilinear](Octonion.lean#L95), [OctonionInsertRead](Octonion.lean#L102), [OctonionInsertLinear](Octonion.lean#L107), [OctonionReadInsert](Octonion.lean#L113), [OctonionInsertImaginary](Octonion.lean#L118), [OctonionCommutator](Octonion.lean#L122), [OctonionAlternatingFormula](Octonion.lean#L129), [OctonionLeafLinear](Octonion.lean#L135), [OctonionLeafTransposeIdentity](Octonion.lean#L144), [OctonionLeafPolynomial](Octonion.lean#L150), [OctonionLeafFormula](Octonion.lean#L156), [OctonionLeafCorrect](Octonion.lean#L162).

Direct project dependencies: [proofs/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean), [specs/Octonion.lean](Octonion.lean)

Direct dependents: [proofs/OctonionInput.lean](../../proofs/2609.11588/OctonionInput.lean), [proofs/OctonionRank.lean](../../proofs/2609.11588/OctonionRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-9"></a>
### 9. Recursion

**Purpose:** The doubled alternating product and the two-call identity.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 3, equation `eq:imaginary-splitting`, equation `eq:cross-expanded` in the proof of Proposition `prop:doubled-alt`, and Theorem `thm:two-call`. The coefficient ring here can be either the paper's `R` or its commutative coefficient algebra `S`. Its involution fixes those coefficients, as specified in `Basic.lean`.

The paper's level is `n+1` below. The formulas are valid at every doubled level; the recursive algorithm uses the two-call identity at levels ≥ 3.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `prop:doubled-alt`, `eq:DH`, `eq:doubled-alt`, `eq:cross-expanded`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Recursion.lean](Recursion.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:doubled-alt](../../sources/2609.11588/main.tex#L434): [DoubledAlternating](Recursion.lean#L86).
- [thm:two-call](../../sources/2609.11588/main.tex#L544): [TwoCallFormula](Recursion.lean#L108), [TwoCallExpansion](Recursion.lean#L98).
- [eq:imaginary-splitting](../../sources/2609.11588/main.tex#L430): [ImaginaryPair](Recursion.lean#L49), [ImaginaryLeft](Recursion.lean#L54).
- [eq:cross-expanded](../../sources/2609.11588/main.tex#L460): [AlternatingPairExpanded](Recursion.lean#L76).
- [Vanishing level-one alternating product and the level-two base formula](../../sources/2609.11588/main.tex#L620): [AlternatingOne](Recursion.lean#L68).

Definitions and structures: [diagonal](Recursion.lean#L29), [mixed](Recursion.lean#L34), [twoCalls](Recursion.lean#L40).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [ImaginaryPair](Recursion.lean#L49), [ImaginaryLeft](Recursion.lean#L54), [ImaginaryZeroDim](Recursion.lean#L59), [AlternatingZero](Recursion.lean#L63), [AlternatingOne](Recursion.lean#L68), [AlternatingPairExpanded](Recursion.lean#L76), [DoubledAlternating](Recursion.lean#L86), [TwoCallExpansion](Recursion.lean#L98), [TwoCallFormula](Recursion.lean#L108).

Proof locations: [proofs/Recursion.lean](../../proofs/2609.11588/Recursion.lean)

Direct project dependencies: [specs/Imaginary.lean](Imaginary.lean)

Direct dependents: [proofs/Recursion.lean](../../proofs/2609.11588/Recursion.lean), [specs/Algorithm.lean](Algorithm.lean), [specs/fastCD/Algebra.lean](../fastCD/Algebra.lean)

**Proof file:** [proofs/2609.11588/Recursion.lean](../../proofs/2609.11588/Recursion.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:doubled-alt](../../sources/2609.11588/main.tex#L434): [DoubledAlternating](Recursion.lean#L86).
- [thm:two-call](../../sources/2609.11588/main.tex#L544): [TwoCallFormula](Recursion.lean#L108), [TwoCallExpansion](Recursion.lean#L98).
- [eq:imaginary-splitting](../../sources/2609.11588/main.tex#L430): [ImaginaryPair](Recursion.lean#L49), [ImaginaryLeft](Recursion.lean#L54).
- [eq:cross-expanded](../../sources/2609.11588/main.tex#L460): [AlternatingPairExpanded](Recursion.lean#L76).
- [Vanishing level-one alternating product and the level-two base formula](../../sources/2609.11588/main.tex#L620): [AlternatingOne](Recursion.lean#L68).

Verifies **9** exact specification aliases: [ImaginaryPair](Recursion.lean#L49), [ImaginaryLeft](Recursion.lean#L54), [ImaginaryZeroDim](Recursion.lean#L59), [AlternatingZero](Recursion.lean#L63), [AlternatingOne](Recursion.lean#L68), [AlternatingPairExpanded](Recursion.lean#L76), [DoubledAlternating](Recursion.lean#L86), [TwoCallExpansion](Recursion.lean#L98), [TwoCallFormula](Recursion.lean#L108).

Direct project dependencies: [proofs/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean), [specs/Recursion.lean](Recursion.lean)

Direct dependents: [proofs/Algorithm.lean](../../proofs/2609.11588/Algorithm.lean), [proofs.lean](../../proofs.lean)

<a id="file-10"></a>
### 10. StandardBasisGeometry

**Purpose:** Standard basis signs used in the Cariow correction.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), p. 16, the standard signed-XOR basis rule, its negative nonunit diagonal, and opposite signs for distinct imaginary factors. The sign statements concern the integer basis, so they retain their meaning independently of the characteristic of a later coefficient ring. The pairing and imaginary-coordinate statements also hold after extension to any commutative coefficient ring.

**Supports source results through imports:** `eq:field-one-call-bound`.

**Specification file:** [specs/2609.11588/StandardBasisGeometry.lean](StandardBasisGeometry.lean).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [NonunitConjugationSign](StandardBasisGeometry.lean#L30), [StandardBasisImaginary](StandardBasisGeometry.lean#L35), [StandardBasisPairing](StandardBasisGeometry.lean#L41), [StandardBasisDiagonalSign](StandardBasisGeometry.lean#L47), [StandardBasisOppositeSigns](StandardBasisGeometry.lean#L52).

Proof locations: [proofs/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean)

Direct project dependencies: [specs/Imaginary.lean](Imaginary.lean), [specs/PairingSchedule.lean](PairingSchedule.lean), [specs/LoopAlgebras/Decomposition.lean](../LoopAlgebras/Decomposition.lean), [specs/LoopAlgebras/SignedLoop.lean](../LoopAlgebras/SignedLoop.lean)

Direct dependents: [proofs/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean), [specs/CariowCorrections.lean](CariowCorrections.lean), [specs/LoopAlgebras/CentralSignedBasis.lean](../LoopAlgebras/CentralSignedBasis.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean).

Verifies **5** exact specification aliases: [NonunitConjugationSign](StandardBasisGeometry.lean#L30), [StandardBasisImaginary](StandardBasisGeometry.lean#L35), [StandardBasisPairing](StandardBasisGeometry.lean#L41), [StandardBasisDiagonalSign](StandardBasisGeometry.lean#L47), [StandardBasisOppositeSigns](StandardBasisGeometry.lean#L52).

Direct project dependencies: [proofs/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean), [proofs/StandardComplexKernel.lean](../../proofs/2609.11588/StandardComplexKernel.lean), [proofs/LoopAlgebras/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [proofs/LoopAlgebras/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [specs/StandardBasisGeometry.lean](StandardBasisGeometry.lean)

Direct dependents: [proofs/CariowCorrections.lean](../../proofs/2609.11588/CariowCorrections.lean), [proofs/LoopAlgebras/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean), [proofs.lean](../../proofs.lean)

<a id="file-11"></a>
### 11. TowerScaling

**Purpose:** Diagonal changes of Cayley–Dickson doubling parameters.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), proof of Corollary 4.3, the maps `D₀=id`, `D_k(a,b)=(D_(k-1)a,τ_k D_(k-1)b)`, their product and involution identities, and the transported octonion formula.

The coordinate result is stated for arbitrary commutative coefficient rings and two parameter families. The required identity is `ν_k τ_k²=μ_k`; the source takes `ν_k=-1` and `τ_k²=-μ_k`. Inverse scalings are explicit. The equivalence preserves the actual possibly nonassociative products.

The introduction and Remark `rem:brown--hopkins` in [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex) also discuss changing the standard parameter −1 to +1 after extending scalars to ℂ. The concrete specialization below proves this coordinate claim, including its inverse, scalar coordinate, pairing and alternating product. It does not assert an identification with an uninspected literature presentation.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/TowerScaling.lean](TowerScaling.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:transport](../../sources/2609.11588/main.tex#L2453): [RescaleTowerEquivalence](TowerScaling.lean#L105), [RescaleTowerAlternating](TowerScaling.lean#L89), [RescaleTowerImaginary](TowerScaling.lean#L69), [RescaleTowerInverse](TowerScaling.lean#L98).
- [The standard complex tower and the normalized all+1 coordinate tower](../../sources/2609.11588/main.tex#L156): [ComplexSplitTowerEquivalence](TowerScaling.lean#L119), [RescaleTowerEquivalence](TowerScaling.lean#L105), [RescaleTowerScalar](TowerScaling.lean#L59), [RescaleTowerRealPart](TowerScaling.lean#L64), [RescaleTowerPairing](TowerScaling.lean#L82), [RescaleTowerAlternating](TowerScaling.lean#L89).

Definitions and structures: [rescaleTower](TowerScaling.lean#L40).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [RescaleTowerLinear](TowerScaling.lean#L49), [RescaleTowerConjugate](TowerScaling.lean#L55), [RescaleTowerScalar](TowerScaling.lean#L59), [RescaleTowerRealPart](TowerScaling.lean#L64), [RescaleTowerImaginary](TowerScaling.lean#L69), [RescaleTowerMultiply](TowerScaling.lean#L74), [RescaleTowerPairing](TowerScaling.lean#L82), [RescaleTowerAlternating](TowerScaling.lean#L89), [RescaleTowerInverse](TowerScaling.lean#L98), [RescaleTowerEquivalence](TowerScaling.lean#L105), [ComplexSplitTowerEquivalence](TowerScaling.lean#L119).

Proof locations: [proofs/TowerScaling.lean](../../proofs/2609.11588/TowerScaling.lean)

Direct project dependencies: [specs/Imaginary.lean](Imaginary.lean)

Direct dependents: [proofs/TowerScaling.lean](../../proofs/2609.11588/TowerScaling.lean), [specs/ExtensionRankSteps.lean](ExtensionRankSteps.lean), [specs/ParameterizedOctonion.lean](ParameterizedOctonion.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/TowerScaling.lean](../../proofs/2609.11588/TowerScaling.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:transport](../../sources/2609.11588/main.tex#L2453): [RescaleTowerEquivalence](TowerScaling.lean#L105), [RescaleTowerAlternating](TowerScaling.lean#L89), [RescaleTowerImaginary](TowerScaling.lean#L69), [RescaleTowerInverse](TowerScaling.lean#L98).
- [The standard complex tower and the normalized all+1 coordinate tower](../../sources/2609.11588/main.tex#L156): [ComplexSplitTowerEquivalence](TowerScaling.lean#L119), [RescaleTowerEquivalence](TowerScaling.lean#L105), [RescaleTowerScalar](TowerScaling.lean#L59), [RescaleTowerRealPart](TowerScaling.lean#L64), [RescaleTowerPairing](TowerScaling.lean#L82), [RescaleTowerAlternating](TowerScaling.lean#L89).

Verifies **11** exact specification aliases: [RescaleTowerLinear](TowerScaling.lean#L49), [RescaleTowerConjugate](TowerScaling.lean#L55), [RescaleTowerScalar](TowerScaling.lean#L59), [RescaleTowerRealPart](TowerScaling.lean#L64), [RescaleTowerImaginary](TowerScaling.lean#L69), [RescaleTowerMultiply](TowerScaling.lean#L74), [RescaleTowerPairing](TowerScaling.lean#L82), [RescaleTowerAlternating](TowerScaling.lean#L89), [RescaleTowerInverse](TowerScaling.lean#L98), [RescaleTowerEquivalence](TowerScaling.lean#L105), [ComplexSplitTowerEquivalence](TowerScaling.lean#L119).

Direct project dependencies: [proofs/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean), [specs/TowerScaling.lean](TowerScaling.lean)

Direct dependents: [proofs/ParameterizedOctonion.lean](../../proofs/2609.11588/ParameterizedOctonion.lean), [proofs.lean](../../proofs.lean)

<a id="file-12"></a>
### 12. WeightsSchedule

**Purpose:** Linear-time preparation of the diagonal pairing weights.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Theorem `thm:arithmetic` (preparation of the pairing weights) and Proposition `prop:workspace` (shared weight arrays).

The constants are only `μ₁,…,μₙ`, zero, and one. The schedule recursively prepares one lower weight array, copies it to the left output half, multiplies it by `μₙ` in a buffer, then subtracts that buffer from zero into the right output half. The prepared weights are not supplied as precomputed constants. All child frames are explicitly counted.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `prop:workspace`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/WeightsSchedule.lean](WeightsSchedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Executed weight preparation, exact counts and shared lower-level tables](../../sources/2609.11588/main.tex#L961): [WeightScheduleCounts](WeightsSchedule.lean#L211), [WeightsProgramCorrect](WeightsSchedule.lean#L230), [WeightAllLevelsCorrect](WeightsSchedule.lean#L223).

Definitions and structures: [WeightRegisters](WeightsSchedule.lean#L31), [weightRegisterFintype](WeightsSchedule.lean#L36), [weightRegisterDecidableEq](WeightsSchedule.lean#L47), [weightOutput](WeightsSchedule.lean#L57), [weightBuffer](WeightsSchedule.lean#L62), [weightZero](WeightsSchedule.lean#L65), [weightChild](WeightsSchedule.lean#L68), [WeightPool](WeightsSchedule.lean#L72), [weightPoolEmbedding](WeightsSchedule.lean#L75), [weightConstants](WeightsSchedule.lean#L80), [weightChildCall](WeightsSchedule.lean#L84), [weightCopy](WeightsSchedule.lean#L89), [weightScale](WeightsSchedule.lean#L95), [weightNegateInputs](WeightsSchedule.lean#L102), [weightNegate](WeightsSchedule.lean#L107), [weightSchedule](WeightsSchedule.lean#L114), [weightDescendant](WeightsSchedule.lean#L121), [weightsProgram](WeightsSchedule.lean#L127).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [WeightRegisterBound](WeightsSchedule.lean#L134), [WeightPoolBound](WeightsSchedule.lean#L137), [WeightChildCorrect](WeightsSchedule.lean#L141), [WeightCopyCorrect](WeightsSchedule.lean#L150), [WeightScaleCorrect](WeightsSchedule.lean#L156), [WeightNegateCorrect](WeightsSchedule.lean#L162), [WeightPhasePreservation](WeightsSchedule.lean#L170), [WeightPhasesPreserveChild](WeightsSchedule.lean#L185), [WeightScheduleChildState](WeightsSchedule.lean#L196), [WeightPhaseCounts](WeightsSchedule.lean#L204), [WeightScheduleCounts](WeightsSchedule.lean#L211), [WeightScheduleCorrect](WeightsSchedule.lean#L215), [WeightAllLevelsCorrect](WeightsSchedule.lean#L223), [WeightsProgramCorrect](WeightsSchedule.lean#L230).

Proof locations: [proofs/WeightsSchedule.lean](../../proofs/2609.11588/WeightsSchedule.lean)

Direct project dependencies: [specs/PairingSchedule.lean](PairingSchedule.lean)

Direct dependents: [proofs/WeightsSchedule.lean](../../proofs/2609.11588/WeightsSchedule.lean), [specs/PreparedWeights.lean](PreparedWeights.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/WeightsSchedule.lean](../../proofs/2609.11588/WeightsSchedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Executed weight preparation, exact counts and shared lower-level tables](../../sources/2609.11588/main.tex#L961): [WeightScheduleCounts](WeightsSchedule.lean#L211), [WeightsProgramCorrect](WeightsSchedule.lean#L230), [WeightAllLevelsCorrect](WeightsSchedule.lean#L223).

Verifies **14** exact specification aliases: [WeightRegisterBound](WeightsSchedule.lean#L134), [WeightPoolBound](WeightsSchedule.lean#L137), [WeightChildCorrect](WeightsSchedule.lean#L141), [WeightCopyCorrect](WeightsSchedule.lean#L150), [WeightScaleCorrect](WeightsSchedule.lean#L156), [WeightNegateCorrect](WeightsSchedule.lean#L162), [WeightPhasePreservation](WeightsSchedule.lean#L170), [WeightPhasesPreserveChild](WeightsSchedule.lean#L185), [WeightScheduleChildState](WeightsSchedule.lean#L196), [WeightPhaseCounts](WeightsSchedule.lean#L204), [WeightScheduleCounts](WeightsSchedule.lean#L211), [WeightScheduleCorrect](WeightsSchedule.lean#L215), [WeightsProgramCorrect](WeightsSchedule.lean#L230), [WeightAllLevelsCorrect](WeightsSchedule.lean#L223).

Direct project dependencies: [proofs/PairingSchedule.lean](../../proofs/2609.11588/PairingSchedule.lean), [specs/WeightsSchedule.lean](WeightsSchedule.lean)

Direct dependents: [proofs/PreparedWeights.lean](../../proofs/2609.11588/PreparedWeights.lean), [proofs.lean](../../proofs.lean)

<a id="file-13"></a>
### 13. Algorithm

**Purpose:** The recursive multiplication algorithm.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication` and Proposition `prop:correctness`. This file specifies the recursive kernel over its coefficient ring, including the level-two base case, and reconstruction of a full product. Scalar extension and recovery over the smaller base ring are separate operations.

These definitions specify values, not a cost model. Arithmetic and storage bounds require an evaluation schedule and cannot be inferred merely from the correctness propositions below.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `eq:DH`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Algorithm.lean](Algorithm.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [RecursiveAlternatingCorrect](Algorithm.lean#L111).
- [Vanishing level-one alternating product and the level-two base formula](../../sources/2609.11588/main.tex#L620): [BaseTwoCorrect](Algorithm.lean#L95).

Definitions and structures: [nonrecursive](Algorithm.lean#L31), [recombine](Algorithm.lean#L46), [recursiveAlternating](Algorithm.lean#L55), [recursiveMultiply](Algorithm.lean#L74), [KernelParameters](Algorithm.lean#L87).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [BaseTwoCorrect](Algorithm.lean#L95), [RecombineCorrect](Algorithm.lean#L102), [RecursiveAlternatingCorrect](Algorithm.lean#L111), [RecursiveMultiplyCorrect](Algorithm.lean#L119).

Proof locations: [proofs/Algorithm.lean](../../proofs/2609.11588/Algorithm.lean)

Direct project dependencies: [specs/Recursion.lean](Recursion.lean)

Direct dependents: [proofs/Algorithm.lean](../../proofs/2609.11588/Algorithm.lean), [specs/Coefficients.lean](Coefficients.lean), [specs/ExtensionRankSteps.lean](ExtensionRankSteps.lean), [specs/Main.lean](Main.lean), [specs/NonrecursiveProgram.lean](NonrecursiveProgram.lean)

**Proof file:** [proofs/2609.11588/Algorithm.lean](../../proofs/2609.11588/Algorithm.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [RecursiveAlternatingCorrect](Algorithm.lean#L111).
- [Vanishing level-one alternating product and the level-two base formula](../../sources/2609.11588/main.tex#L620): [BaseTwoCorrect](Algorithm.lean#L95).

Verifies **4** exact specification aliases: [BaseTwoCorrect](Algorithm.lean#L95), [RecombineCorrect](Algorithm.lean#L102), [RecursiveAlternatingCorrect](Algorithm.lean#L111), [RecursiveMultiplyCorrect](Algorithm.lean#L119).

Direct project dependencies: [proofs/Recursion.lean](../../proofs/2609.11588/Recursion.lean), [specs/Algorithm.lean](Algorithm.lean)

Direct dependents: [proofs/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean), [proofs/fastCD/Algebra.lean](../../proofs/fastCD/Algebra.lean), [proofs.lean](../../proofs.lean)

<a id="file-14"></a>
### 14. CariowCorrections

**Purpose:** Cariow–Cariowa sparse correction identities and sizes.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), pp. 16–17, the sets `I_k`, the corrected convolution, and their cardinalities. The output sign is `ε_0=-1` and `ε_k=1` otherwise. Thus `I_0` is the singleton unit word; for nonzero `k`, `I_k` consists of the negative signed-XOR factors. Translation by `k` exchanges the two signs outside the exceptional pair `{0,k}`. This is the source's exact finite pairing argument, including the empty nonzero correction set in dimension two.

**Supports source results through imports:** `eq:field-one-call-bound`.

**Specification file:** [specs/2609.11588/CariowCorrections.lean](CariowCorrections.lean).

Exact cited-source witnesses in this file:

- [The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [CariowCorrectionTotalClosed](CariowCorrections.lean#L83).

Definitions and structures: [cariowOutputSign](CariowCorrections.lean#L30), [cariowCorrectionSet](CariowCorrections.lean#L35), [CariowCorrectionTerm](CariowCorrections.lean#L41).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [CariowCorrectionCoefficient](CariowCorrections.lean#L48), [CariowCorrectedConvolution](CariowCorrections.lean#L54), [CariowCorrectionExcludesUnits](CariowCorrections.lean#L61), [CariowCorrectionFlip](CariowCorrections.lean#L66), [CariowCorrectionCardinality](CariowCorrections.lean#L72), [CariowCorrectionTotal](CariowCorrections.lean#L78), [CariowCorrectionTotalClosed](CariowCorrections.lean#L83), [CariowCorrectionsNonempty](CariowCorrections.lean#L89), [CariowCorrectionsSmall](CariowCorrections.lean#L94).

Proof locations: [proofs/CariowCorrections.lean](../../proofs/2609.11588/CariowCorrections.lean)

Direct project dependencies: [specs/DirectBenchmark.lean](DirectBenchmark.lean), [specs/StandardBasisGeometry.lean](StandardBasisGeometry.lean)

Direct dependents: [proofs/CariowCorrections.lean](../../proofs/2609.11588/CariowCorrections.lean), [specs/CariowCorrectionProgram.lean](CariowCorrectionProgram.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CariowCorrections.lean](../../proofs/2609.11588/CariowCorrections.lean).

Exact cited-source witnesses in this file:

- [The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [CariowCorrectionTotalClosed](CariowCorrections.lean#L83).

Verifies **9** exact specification aliases: [CariowCorrectionCoefficient](CariowCorrections.lean#L48), [CariowCorrectedConvolution](CariowCorrections.lean#L54), [CariowCorrectionExcludesUnits](CariowCorrections.lean#L61), [CariowCorrectionFlip](CariowCorrections.lean#L66), [CariowCorrectionCardinality](CariowCorrections.lean#L72), [CariowCorrectionTotal](CariowCorrections.lean#L78), [CariowCorrectionTotalClosed](CariowCorrections.lean#L83), [CariowCorrectionsNonempty](CariowCorrections.lean#L89), [CariowCorrectionsSmall](CariowCorrections.lean#L94).

Direct project dependencies: [proofs/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean), [proofs/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean), [specs/CariowCorrections.lean](CariowCorrections.lean)

Direct dependents: [proofs/CariowCorrectionProgram.lean](../../proofs/2609.11588/CariowCorrectionProgram.lean), [proofs.lean](../../proofs.lean)

<a id="file-15"></a>
### 15. OctonionInput

**Purpose:** Actual real input preparation for the octonion leaf.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1, equation (3.1) and its arithmetic-count proof, pp. 6–8. The four maps use nine complex additions per operand. The fusion sums of real and imaginary parts share the common coordinate `p` of `L₁,L₂`, using eleven real sums per operand.

The definitions below emit actual real register instructions. The two original operands are packed separately. `false` selects a real coefficient and `true` its imaginary coefficient. The fixed `-1` pool entry implements the free sign change in `p`.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/OctonionInput.lean](OctonionInput.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionInputProgramCounts](OctonionInput.lean#L240).

Definitions and structures: [OctonionRealInput](OctonionInput.lean#L33), [OctonionPrepared](OctonionInput.lean#L37), [OctonionInputRegisters](OctonionInput.lean#L42), [octonionInputRead](OctonionInput.lean#L50), [octonionInputConstants](OctonionInput.lean#L54), [octonionPRows](OctonionInput.lean#L57), [octonionBaseRows](OctonionInput.lean#L63), [octonionTailRows](OctonionInput.lean#L76), [octonionLeafRead](OctonionInput.lean#L89), [octonionSumKey](OctonionInput.lean#L99), [octonionSumAddress](OctonionInput.lean#L104), [octonionSumRows](OctonionInput.lean#L108), [octonionPCode](OctonionInput.lean#L114), [octonionBaseCode](OctonionInput.lean#L118), [octonionTailCode](OctonionInput.lean#L122), [octonionSumCode](OctonionInput.lean#L126), [octonionInputCode](OctonionInput.lean#L130), [octonionInputOutputs](OctonionInput.lean#L134), [octonionInputProgram](OctonionInput.lean#L141), [octonionComponent](OctonionInput.lean#L146), [octonionOperand](OctonionInput.lean#L150), [octonionBaseValue](OctonionInput.lean#L154), [octonionTailValue](OctonionInput.lean#L160), [octonionInputModel](OctonionInput.lean#L166), [octonionPreparedValue](OctonionInput.lean#L177).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [OctonionSharedSumAddresses](OctonionInput.lean#L189), [OctonionInputReadModel](OctonionInput.lean#L196), [OctonionInputFrozen](OctonionInput.lean#L203), [OctonionInputRowModels](OctonionInput.lean#L211), [OctonionInputScheduleCorrect](OctonionInput.lean#L220), [OctonionInputScheduleCounts](OctonionInput.lean#L228), [OctonionInputProgramCorrect](OctonionInput.lean#L236), [OctonionInputProgramCounts](OctonionInput.lean#L240).

Proof locations: [proofs/OctonionInput.lean](../../proofs/2609.11588/OctonionInput.lean)

Direct project dependencies: [specs/Octonion.lean](Octonion.lean), [specs/Arithmetic/FineFrames.lean](../Arithmetic/FineFrames.lean), [specs/Arithmetic/ReadArrays.lean](../Arithmetic/ReadArrays.lean)

Direct dependents: [proofs/OctonionInput.lean](../../proofs/2609.11588/OctonionInput.lean), [specs/OctonionCross.lean](OctonionCross.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/OctonionInput.lean](../../proofs/2609.11588/OctonionInput.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionInputProgramCounts](OctonionInput.lean#L240).

Verifies **8** exact specification aliases: [OctonionSharedSumAddresses](OctonionInput.lean#L189), [OctonionInputReadModel](OctonionInput.lean#L196), [OctonionInputFrozen](OctonionInput.lean#L203), [OctonionInputRowModels](OctonionInput.lean#L211), [OctonionInputScheduleCorrect](OctonionInput.lean#L220), [OctonionInputScheduleCounts](OctonionInput.lean#L228), [OctonionInputProgramCorrect](OctonionInput.lean#L236), [OctonionInputProgramCounts](OctonionInput.lean#L240).

Direct project dependencies: [proofs/Octonion.lean](../../proofs/2609.11588/Octonion.lean), [proofs/Arithmetic/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean), [proofs/Arithmetic/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/Arithmetic/ReadArrays.lean](../../proofs/Arithmetic/ReadArrays.lean), [specs/OctonionInput.lean](OctonionInput.lean)

Direct dependents: [proofs/OctonionCross.lean](../../proofs/2609.11588/OctonionCross.lean), [proofs.lean](../../proofs.lean)

<a id="file-16"></a>
### 16. OctonionRank

**Purpose:** Separate product formulas for the fastCD octonion leaf.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1 and the bilinear-property argument in Corollary 4.3. Each of the four complex cross products has six separate complex products; the three-real-product coefficient formula therefore gives an actual 72-term real bilinear decomposition. All input maps act separately on the two original operands. This rank statement allows arbitrary fixed linear work; it is distinct from the note's exact addition and halving schedule.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/OctonionRank.lean](OctonionRank.lean).

Definitions and structures: [cross3LeftCoordinate](OctonionRank.lean#L31), [cross3RightCoordinate](OctonionRank.lean#L34), [cross3Weight](OctonionRank.lean#L38).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [Cross3SixProducts](OctonionRank.lean#L45), [Cross3BilinearRank](OctonionRank.lean#L50), [OctonionLeafBilinearRank](OctonionRank.lean#L54), [ComplexCoefficientBilinearRank](OctonionRank.lean#L59), [ComplexOctonionCoordinateRank](OctonionRank.lean#L64), [ComplexOctonionBilinearRank](OctonionRank.lean#L70).

Proof locations: [proofs/OctonionRank.lean](../../proofs/2609.11588/OctonionRank.lean)

Direct project dependencies: [specs/Octonion.lean](Octonion.lean), [specs/Arithmetic/BilinearOperations.lean](../Arithmetic/BilinearOperations.lean)

Direct dependents: [proofs/OctonionRank.lean](../../proofs/2609.11588/OctonionRank.lean), [specs/OctonionCross.lean](OctonionCross.lean), [specs/ParameterizedOctonion.lean](ParameterizedOctonion.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/OctonionRank.lean](../../proofs/2609.11588/OctonionRank.lean).

Verifies **6** exact specification aliases: [Cross3SixProducts](OctonionRank.lean#L45), [Cross3BilinearRank](OctonionRank.lean#L50), [OctonionLeafBilinearRank](OctonionRank.lean#L54), [ComplexCoefficientBilinearRank](OctonionRank.lean#L59), [ComplexOctonionCoordinateRank](OctonionRank.lean#L64), [ComplexOctonionBilinearRank](OctonionRank.lean#L70).

Direct project dependencies: [proofs/Octonion.lean](../../proofs/2609.11588/Octonion.lean), [proofs/Arithmetic/BilinearOperations.lean](../../proofs/Arithmetic/BilinearOperations.lean), [specs/OctonionRank.lean](OctonionRank.lean)

Direct dependents: [proofs/OctonionCross.lean](../../proofs/2609.11588/OctonionCross.lean), [proofs/ParameterizedOctonion.lean](../../proofs/2609.11588/ParameterizedOctonion.lean), [proofs.lean](../../proofs.lean)

<a id="file-17"></a>
### 17. PreparedWeights

**Purpose:** Executed weight preparation and installation of the evaluation pool.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the weight-preparation paragraph of Theorem `thm:arithmetic`, Algorithm `alg:multiplication`, and the shared-data argument of Proposition `prop:workspace`.

The source prepares fixed weights before evaluating the variable operands. We use three actual programs in that order: preparation from `μ₁,…,μₙ,0,1`, installation of the evaluation pool by copies and constant loads, and evaluation with the installed pool. The arithmetic counters add the three instruction-list counters.

The evaluator is already compiled with a fixed pool. To reuse its code, bind every pool entry whose value is a weight to an address of the prepared top table. Equal weights may share an address. All lower tables occur in that top table by inherited left halves. The installation program's other fixed data contain zero in the bound entries; those entries are obtained by actual copies from the preparation output. Other fixed coefficient data are retained. This binding depends only on fixed data, before either operand.

The installed program's variable-input code is unchanged. Its pool is the result of the two preceding actual runs. Preparation is charged separately, as in the source; fixed multiplication in the evaluator remains multiplication by an input-independent coefficient. The storage budget retains every stage's arrays and pools, allowing even separate copies of the installed pool.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `prop:workspace`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/PreparedWeights.lean](PreparedWeights.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Actual full-product reconstruction overhead and prepared-weight accounting](../../sources/2609.11588/main.tex#L954): [WeightPreparedCounts](PreparedWeights.lean#L176).

Definitions and structures: [weightAncestor](PreparedWeights.lean#L48), [weightConstantAddress](PreparedWeights.lean#L55), [weightOtherConstant](PreparedWeights.lean#L62), [weightInstallRow](PreparedWeights.lean#L70), [weightInstallProgram](PreparedWeights.lean#L77), [weightPreparedProgram](PreparedWeights.lean#L84), [weightPreparedVariableProducts](PreparedWeights.lean#L88), [weightPreparedAdditions](PreparedWeights.lean#L93), [weightPreparedFixedProducts](PreparedWeights.lean#L97), [weightPreparedCost](PreparedWeights.lean#L102), [weightPreparedStorage](PreparedWeights.lean#L109).

Exact statement coverage: **13/13** aliases have proofs.

Statements: [WeightPhaseLinearCounts](PreparedWeights.lean#L116), [WeightScheduleLinearCounts](PreparedWeights.lean#L123), [WeightsProgramLinearCounts](PreparedWeights.lean#L128), [WeightAncestorValue](PreparedWeights.lean#L132), [WeightLowerInTop](PreparedWeights.lean#L136), [WeightConstantAddressCorrect](PreparedWeights.lean#L141), [WeightConstantPreparedOrigin](PreparedWeights.lean#L148), [WeightInstallProgramCorrect](PreparedWeights.lean#L156), [WeightInstalledConstants](PreparedWeights.lean#L166), [WeightPreparedProgramEq](PreparedWeights.lean#L171), [WeightPreparedCounts](PreparedWeights.lean#L176), [WeightPreparedCostParts](PreparedWeights.lean#L184), [WeightPreparedStorageBound](PreparedWeights.lean#L192).

Proof locations: [proofs/PreparedWeights.lean](../../proofs/2609.11588/PreparedWeights.lean)

Direct project dependencies: [specs/WeightsSchedule.lean](WeightsSchedule.lean), [specs/Arithmetic/LinearCounts.lean](../Arithmetic/LinearCounts.lean)

Direct dependents: [proofs/PreparedWeights.lean](../../proofs/2609.11588/PreparedWeights.lean), [specs/SharpArithmetic.lean](SharpArithmetic.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PreparedWeights.lean](../../proofs/2609.11588/PreparedWeights.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Actual full-product reconstruction overhead and prepared-weight accounting](../../sources/2609.11588/main.tex#L954): [WeightPreparedCounts](PreparedWeights.lean#L176).

Verifies **13** exact specification aliases: [WeightPhaseLinearCounts](PreparedWeights.lean#L116), [WeightScheduleLinearCounts](PreparedWeights.lean#L123), [WeightsProgramLinearCounts](PreparedWeights.lean#L128), [WeightAncestorValue](PreparedWeights.lean#L132), [WeightLowerInTop](PreparedWeights.lean#L136), [WeightConstantAddressCorrect](PreparedWeights.lean#L141), [WeightConstantPreparedOrigin](PreparedWeights.lean#L148), [WeightInstallProgramCorrect](PreparedWeights.lean#L156), [WeightInstalledConstants](PreparedWeights.lean#L166), [WeightPreparedProgramEq](PreparedWeights.lean#L171), [WeightPreparedCounts](PreparedWeights.lean#L176), [WeightPreparedStorageBound](PreparedWeights.lean#L192), [WeightPreparedCostParts](PreparedWeights.lean#L184).

Direct project dependencies: [proofs/WeightsSchedule.lean](../../proofs/2609.11588/WeightsSchedule.lean), [proofs/Arithmetic/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [specs/PreparedWeights.lean](PreparedWeights.lean)

Direct dependents: [proofs/SharpArithmetic.lean](../../proofs/2609.11588/SharpArithmetic.lean), [proofs.lean](../../proofs.lean)

<a id="file-18"></a>
### 18. CariowCorrectionProgram

**Purpose:** Actual sparse correction products and sums.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), pp. 16–17, the products indexed by `I_k` and their nonempty `r-1` sums. This program computes each correction product once from the two original operands and sums precisely the products for each output. No zero term is added when a correction set is empty. Doubling and subtraction from convolution belong to the subsequent stage.

**Supports source results through imports:** `eq:field-one-call-bound`.

**Specification file:** [specs/2609.11588/CariowCorrectionProgram.lean](CariowCorrectionProgram.lean).

Definitions and structures: [cariowCorrectionKeys](CariowCorrectionProgram.lean#L29), [cariowActiveCount](CariowCorrectionProgram.lean#L34), [cariowCorrectionProgram](CariowCorrectionProgram.lean#L39).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [CariowCorrectionKeysLength](CariowCorrectionProgram.lean#L47), [CariowCorrectionProgramCorrect](CariowCorrectionProgram.lean#L52), [CariowActiveCounts](CariowCorrectionProgram.lean#L58), [CariowSumAdditionCount](CariowCorrectionProgram.lean#L63), [CariowCorrectionProgramCounts](CariowCorrectionProgram.lean#L70), [CariowCorrectionProgramSeparated](CariowCorrectionProgram.lean#L79).

Proof locations: [proofs/CariowCorrectionProgram.lean](../../proofs/2609.11588/CariowCorrectionProgram.lean)

Direct project dependencies: [specs/CariowCorrections.lean](CariowCorrections.lean), [specs/Arithmetic/CopySums.lean](../Arithmetic/CopySums.lean)

Direct dependents: [proofs/CariowCorrectionProgram.lean](../../proofs/2609.11588/CariowCorrectionProgram.lean), [specs/CariowFinal.lean](CariowFinal.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CariowCorrectionProgram.lean](../../proofs/2609.11588/CariowCorrectionProgram.lean).

Verifies **6** exact specification aliases: [CariowCorrectionKeysLength](CariowCorrectionProgram.lean#L47), [CariowCorrectionProgramCorrect](CariowCorrectionProgram.lean#L52), [CariowActiveCounts](CariowCorrectionProgram.lean#L58), [CariowSumAdditionCount](CariowCorrectionProgram.lean#L63), [CariowCorrectionProgramCounts](CariowCorrectionProgram.lean#L70), [CariowCorrectionProgramSeparated](CariowCorrectionProgram.lean#L79).

Direct project dependencies: [proofs/CariowCorrections.lean](../../proofs/2609.11588/CariowCorrections.lean), [proofs/Arithmetic/CopySums.lean](../../proofs/Arithmetic/CopySums.lean), [specs/CariowCorrectionProgram.lean](CariowCorrectionProgram.lean)

Direct dependents: [proofs/CariowFinal.lean](../../proofs/2609.11588/CariowFinal.lean), [proofs.lean](../../proofs.lean)

<a id="file-19"></a>
### 19. Coefficients

**Purpose:** Scalar extension and coefficient recovery.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 3.1 (the fixed coefficient algebra, equation `eq:coefficient-hypothesis`, and coefficientwise recovery), and Corollary `cor:one-call`. The coordinate map induced by a ring homomorphism is the concrete standard-basis realization of scalar extension. It is not the Cayley–Dickson involution, and it does not conjugate coefficients.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `eq:DH`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Coefficients.lean](Coefficients.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:one-call](../../sources/2609.11588/main.tex#L628): [OneCallRoot](Coefficients.lean#L148).
- [prop:correctness](../../sources/2609.11588/main.tex#L756): [CoefficientMultiplyCorrect](Coefficients.lean#L179).
- [eq:coefficient-hypothesis](../../sources/2609.11588/main.tex#L503): [ChooseKernelParameters](Coefficients.lean#L53).
- [Actual tensor scalar extension and its coordinate multiplication, involution, pairing and alternation](../../sources/2609.11588/main.tex#L515): [MapMultiply](Coefficients.lean#L105), [MapPairing](Coefficients.lean#L112), [MapAlternating](Coefficients.lean#L118).
- [Linear retraction and coefficientwise recovery of included base-ring elements](../../sources/2609.11588/main.tex#L523): [RetractsScalars](Coefficients.lean#L166), [ProjectMap](Coefficients.lean#L171).

Exact cited-source witnesses in this file:

- [Corollary 2.1](../../sources/literature/FastCD2026/paper.pdf#page=3): [OneCallRoot](Coefficients.lean#L148).

Definitions and structures: [mapCoefficients](Coefficients.lean#L28), [projectCoefficients](Coefficients.lean#L32), [coefficientMultiply](Coefficients.lean#L40).

Exact statement coverage: **20/20** aliases have proofs.

Statements: [ChooseKernelParameters](Coefficients.lean#L53), [MapPair](Coefficients.lean#L60), [MapLeft](Coefficients.lean#L64), [MapRight](Coefficients.lean#L68), [MapZero](Coefficients.lean#L72), [MapAdd](Coefficients.lean#L76), [MapNeg](Coefficients.lean#L80), [MapSMul](Coefficients.lean#L84), [MapScalar](Coefficients.lean#L89), [MapConjugate](Coefficients.lean#L94), [MapImaginaryPart](Coefficients.lean#L100), [MapMultiply](Coefficients.lean#L105), [MapPairing](Coefficients.lean#L112), [MapAlternating](Coefficients.lean#L118), [MapDiagonal](Coefficients.lean#L126), [MapMixed](Coefficients.lean#L135), [OneCallRoot](Coefficients.lean#L148), [RetractsScalars](Coefficients.lean#L166), [ProjectMap](Coefficients.lean#L171), [CoefficientMultiplyCorrect](Coefficients.lean#L179).

Proof locations: [proofs/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean)

Direct project dependencies: [specs/Algorithm.lean](Algorithm.lean)

Direct dependents: [proofs/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean), [specs/ExtensionRankSteps.lean](ExtensionRankSteps.lean), [specs/FiniteModel.lean](FiniteModel.lean), [specs/NonrecursiveProgram.lean](NonrecursiveProgram.lean), [specs/PackedRoot.lean](PackedRoot.lean), [specs/ScalarExtension.lean](ScalarExtension.lean), [specs/LoopAlgebras/Coefficients.lean](../LoopAlgebras/Coefficients.lean), [specs/LoopAlgebras/Decomposition.lean](../LoopAlgebras/Decomposition.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:one-call](../../sources/2609.11588/main.tex#L628): [OneCallRoot](Coefficients.lean#L148).
- [prop:correctness](../../sources/2609.11588/main.tex#L756): [CoefficientMultiplyCorrect](Coefficients.lean#L179).
- [eq:coefficient-hypothesis](../../sources/2609.11588/main.tex#L503): [ChooseKernelParameters](Coefficients.lean#L53).
- [Actual tensor scalar extension and its coordinate multiplication, involution, pairing and alternation](../../sources/2609.11588/main.tex#L515): [MapMultiply](Coefficients.lean#L105), [MapPairing](Coefficients.lean#L112), [MapAlternating](Coefficients.lean#L118).
- [Linear retraction and coefficientwise recovery of included base-ring elements](../../sources/2609.11588/main.tex#L523): [RetractsScalars](Coefficients.lean#L166), [ProjectMap](Coefficients.lean#L171).

Exact cited-source witnesses in this file:

- [Corollary 2.1](../../sources/literature/FastCD2026/paper.pdf#page=3): [OneCallRoot](Coefficients.lean#L148).

Verifies **20** exact specification aliases: [ChooseKernelParameters](Coefficients.lean#L53), [MapPair](Coefficients.lean#L60), [MapLeft](Coefficients.lean#L64), [MapRight](Coefficients.lean#L68), [MapZero](Coefficients.lean#L72), [MapAdd](Coefficients.lean#L76), [MapNeg](Coefficients.lean#L80), [MapSMul](Coefficients.lean#L84), [MapScalar](Coefficients.lean#L89), [MapConjugate](Coefficients.lean#L94), [MapImaginaryPart](Coefficients.lean#L100), [MapMultiply](Coefficients.lean#L105), [MapPairing](Coefficients.lean#L112), [MapAlternating](Coefficients.lean#L118), [MapDiagonal](Coefficients.lean#L126), [MapMixed](Coefficients.lean#L135), [OneCallRoot](Coefficients.lean#L148), [RetractsScalars](Coefficients.lean#L166), [ProjectMap](Coefficients.lean#L171), [CoefficientMultiplyCorrect](Coefficients.lean#L179).

Direct project dependencies: [proofs/Algorithm.lean](../../proofs/2609.11588/Algorithm.lean), [specs/Coefficients.lean](Coefficients.lean)

Direct dependents: [proofs/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean), [proofs/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean), [proofs/ScalarExtension.lean](../../proofs/2609.11588/ScalarExtension.lean), [proofs/LoopAlgebras/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [proofs/LoopAlgebras/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-20"></a>
### 20. Main

**Purpose:** Main quasilinear Cayley–Dickson multiplication specification.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Theorem `thm:intro-main`. This statement includes the fixed finite coefficient algebra and its linear retraction, correctness of actual base-ring arithmetic programs, separation of their variable products, total arithmetic cost, and auxiliary coefficient storage. Its proof requires more than the kernel correctness result in `Algorithm.lean`.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Main.lean](Main.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:intro-main](../../sources/2609.11588/main.tex#L184): [QuasilinearMultiplication](Main.lean#L36).
- [cor:quasilinear](../../sources/2609.11588/main.tex#L1000): [QuasilinearMultiplication](Main.lean#L36).

Exact statement coverage: **1/1** aliases have proofs.

Statements: [QuasilinearMultiplication](Main.lean#L36).

Proof locations: [proofs/Main.lean](../../proofs/2609.11588/Main.lean)

Direct project dependencies: [specs/Algorithm.lean](Algorithm.lean), [specs/Arithmetic/Programs.lean](../Arithmetic/Programs.lean)

Direct dependents: [specs/Fields.lean](Fields.lean), [specs/RootProgram.lean](RootProgram.lean), [specs/LoopAlgebras/Coefficients.lean](../LoopAlgebras/Coefficients.lean), [specs/fastCD/Algebra.lean](../fastCD/Algebra.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/Main.lean](../../proofs/2609.11588/Main.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:intro-main](../../sources/2609.11588/main.tex#L184): [QuasilinearMultiplication](Main.lean#L36).
- [cor:quasilinear](../../sources/2609.11588/main.tex#L1000): [QuasilinearMultiplication](Main.lean#L36).

Verifies **1** exact specification aliases: [QuasilinearMultiplication](Main.lean#L36).

Direct project dependencies: [proofs/RootProgram.lean](../../proofs/2609.11588/RootProgram.lean)

Direct dependents: [proofs/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [proofs/Fields.lean](../../proofs/2609.11588/Fields.lean), [proofs/LoopAlgebras/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean), [proofs/fastCD/Algebra.lean](../../proofs/fastCD/Algebra.lean), [proofs.lean](../../proofs.lean)

<a id="file-21"></a>
### 21. OctonionCross

**Purpose:** Actual real cross-product stage of the octonion leaf.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1, the four complex cross products evaluated as twelve real cross products. There are 72 separate real products and 36 cross-product subtractions. Only ten complex output coordinates are reconstructed, using 30 more subtractions. The two omitted third coordinates remain available as their six real fusion values for the final `h` reconstruction. The 22 shared input sums are charged to the already executed preparation in `OctonionInput.lean`.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/OctonionCross.lean](OctonionCross.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionCrossProgramCounts](OctonionCross.lean#L231).

Definitions and structures: [OctonionCrossOutput](OctonionCross.lean#L29), [OctonionCrossRegisters](OctonionCross.lean#L34), [octonionCrossSource](OctonionCross.lean#L42), [cross3PositiveProduct](OctonionCross.lean#L46), [cross3NegativeProduct](OctonionCross.lean#L49), [octonionKeptKey](OctonionCross.lean#L53), [octonionCrossProductRows](OctonionCross.lean#L58), [octonionCrossDifferenceRows](OctonionCross.lean#L65), [octonionRealCrossRead](OctonionCross.lean#L71), [octonionCrossRealRows](OctonionCross.lean#L75), [octonionCrossTemporaryRows](OctonionCross.lean#L81), [octonionCrossImaginaryRows](OctonionCross.lean#L87), [octonionCrossProductCode](OctonionCross.lean#L93), [octonionCrossDifferenceCode](OctonionCross.lean#L97), [octonionCrossRealCode](OctonionCross.lean#L101), [octonionCrossTemporaryCode](OctonionCross.lean#L105), [octonionCrossImaginaryCode](OctonionCross.lean#L109), [octonionCrossCode](OctonionCross.lean#L113), [octonionCrossOutputs](OctonionCross.lean#L119), [octonionCrossProgram](OctonionCross.lean#L125), [octonionCrossVector](OctonionCross.lean#L131), [octonionRealCrossValue](OctonionCross.lean#L135), [octonionKeptValue](OctonionCross.lean#L139), [octonionCrossModel](OctonionCross.lean#L147), [octonionCrossValue](OctonionCross.lean#L159).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [OctonionCrossFusion](OctonionCross.lean#L167), [OctonionCrossPreparedReads](OctonionCross.lean#L177), [OctonionCrossRowModels](OctonionCross.lean#L185), [OctonionCrossFrozen](OctonionCross.lean#L195), [OctonionCrossScheduleCorrect](OctonionCross.lean#L204), [OctonionCrossScheduleCounts](OctonionCross.lean#L211), [OctonionCrossProgramCorrect](OctonionCross.lean#L218), [OctonionCrossSourceCorrect](OctonionCross.lean#L222), [OctonionCrossProgramCounts](OctonionCross.lean#L231).

Proof locations: [proofs/OctonionCross.lean](../../proofs/2609.11588/OctonionCross.lean)

Direct project dependencies: [specs/OctonionInput.lean](OctonionInput.lean), [specs/OctonionRank.lean](OctonionRank.lean)

Direct dependents: [proofs/OctonionCross.lean](../../proofs/2609.11588/OctonionCross.lean), [specs/OctonionReconstruction.lean](OctonionReconstruction.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/OctonionCross.lean](../../proofs/2609.11588/OctonionCross.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionCrossProgramCounts](OctonionCross.lean#L231).

Verifies **9** exact specification aliases: [OctonionCrossFusion](OctonionCross.lean#L167), [OctonionCrossPreparedReads](OctonionCross.lean#L177), [OctonionCrossRowModels](OctonionCross.lean#L185), [OctonionCrossFrozen](OctonionCross.lean#L195), [OctonionCrossScheduleCorrect](OctonionCross.lean#L204), [OctonionCrossScheduleCounts](OctonionCross.lean#L211), [OctonionCrossProgramCorrect](OctonionCross.lean#L218), [OctonionCrossSourceCorrect](OctonionCross.lean#L222), [OctonionCrossProgramCounts](OctonionCross.lean#L231).

Direct project dependencies: [proofs/OctonionInput.lean](../../proofs/2609.11588/OctonionInput.lean), [proofs/OctonionRank.lean](../../proofs/2609.11588/OctonionRank.lean), [specs/OctonionCross.lean](OctonionCross.lean)

Direct dependents: [proofs/OctonionReconstruction.lean](../../proofs/2609.11588/OctonionReconstruction.lean), [proofs.lean](../../proofs.lean)

<a id="file-22"></a>
### 22. CariowFinal

**Purpose:** Actual Cariow correction doubling, subtraction and output signs.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), p. 17. The first input array is the already computed XOR convolution; the second is the already computed sparse correction sums. Only a nonempty correction row is doubled and subtracted. The final sign is negative at the scalar output and positive elsewhere. All three stages are literal tabulated programs, composed with their full initialized frames and fixed pools.

**Supports source results through imports:** `eq:field-one-call-bound`.

**Specification file:** [specs/2609.11588/CariowFinal.lean](CariowFinal.lean).

Definitions and structures: [cariowDoubleRow](CariowFinal.lean#L31), [cariowDoubleProgram](CariowFinal.lean#L36), [cariowSubtractRow](CariowFinal.lean#L41), [cariowSubtractProgram](CariowFinal.lean#L45), [cariowSignRow](CariowFinal.lean#L49), [cariowSignProgram](CariowFinal.lean#L53), [cariowFinalProgram](CariowFinal.lean#L58).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [CariowFinalStagesCorrect](CariowFinal.lean#L67), [CariowFinalProgramCorrect](CariowFinal.lean#L77), [CariowDoubleCounts](CariowFinal.lean#L84), [CariowSubtractCounts](CariowFinal.lean#L92), [CariowSignCounts](CariowFinal.lean#L100), [CariowFinalProgramCounts](CariowFinal.lean#L108).

Proof locations: [proofs/CariowFinal.lean](../../proofs/2609.11588/CariowFinal.lean)

Direct project dependencies: [specs/CariowCorrectionProgram.lean](CariowCorrectionProgram.lean), [specs/Arithmetic/FineFrames.lean](../Arithmetic/FineFrames.lean), [specs/Arithmetic/FineTabulation.lean](../Arithmetic/FineTabulation.lean)

Direct dependents: [proofs/CariowFinal.lean](../../proofs/2609.11588/CariowFinal.lean), [specs/CariowBenchmark.lean](CariowBenchmark.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CariowFinal.lean](../../proofs/2609.11588/CariowFinal.lean).

Verifies **6** exact specification aliases: [CariowFinalStagesCorrect](CariowFinal.lean#L67), [CariowFinalProgramCorrect](CariowFinal.lean#L77), [CariowDoubleCounts](CariowFinal.lean#L84), [CariowSubtractCounts](CariowFinal.lean#L92), [CariowSignCounts](CariowFinal.lean#L100), [CariowFinalProgramCounts](CariowFinal.lean#L108).

Direct project dependencies: [proofs/CariowCorrectionProgram.lean](../../proofs/2609.11588/CariowCorrectionProgram.lean), [proofs/Arithmetic/FineTabulation.lean](../../proofs/Arithmetic/FineTabulation.lean), [specs/CariowFinal.lean](CariowFinal.lean)

Direct dependents: [proofs/CariowBenchmark.lean](../../proofs/2609.11588/CariowBenchmark.lean), [proofs.lean](../../proofs.lean)

<a id="file-23"></a>
### 23. Fields

**Purpose:** Field specializations of quasilinear multiplication.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `cor:field-real` and its proof. This file covers the time/storage assertions for a common finite field extension, arbitrary nonzero real parameters, and every finite field of odd characteristic. The corollary's sharper tensor-rank bounds are separate claims, not consequences asserted here.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Fields.lean](Fields.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [FieldExtensionResources](Fields.lean#L54), [RealTowerResources](Fields.lean#L67), [FiniteFieldTowerResources](Fields.lean#L86), [NonsquareRootProjections](Fields.lean#L100), [FiniteQuadraticSquares](Fields.lean#L79), [FiniteFieldNegOneSquare](Fields.lean#L119).
- [Every real and odd-characteristic finite-field tower satisfies the hypotheses](../../sources/2609.11588/main.tex#L84): [RealCoefficientRootSquare](Fields.lean#L62), [FiniteQuadraticSquares](Fields.lean#L79), [RealTowerResources](Fields.lean#L67), [FiniteFieldTowerResources](Fields.lean#L86).

Definitions and structures: [HasQuasilinearPrograms](Fields.lean#L32), [realCoefficientRoot](Fields.lean#L41).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [FieldRetraction](Fields.lean#L49), [FieldExtensionResources](Fields.lean#L54), [RealCoefficientRootSquare](Fields.lean#L62), [RealTowerResources](Fields.lean#L67), [QuadraticSquareExponent](Fields.lean#L73), [FiniteQuadraticSquares](Fields.lean#L79), [FiniteFieldTowerResources](Fields.lean#L86), [NonsquareRootIndependent](Fields.lean#L93), [NonsquareRootProjections](Fields.lean#L100), [QuadraticThreeProducts](Fields.lean#L109), [FiniteFieldNegOneSquare](Fields.lean#L119).

Proof locations: [proofs/Fields.lean](../../proofs/2609.11588/Fields.lean)

Direct project dependencies: [specs/Main.lean](Main.lean)

Direct dependents: [proofs/Fields.lean](../../proofs/2609.11588/Fields.lean), [specs/ParameterizedOctonion.lean](ParameterizedOctonion.lean), [specs/SharpFields.lean](SharpFields.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/Fields.lean](../../proofs/2609.11588/Fields.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [FieldExtensionResources](Fields.lean#L54), [RealTowerResources](Fields.lean#L67), [FiniteFieldTowerResources](Fields.lean#L86), [NonsquareRootProjections](Fields.lean#L100), [FiniteQuadraticSquares](Fields.lean#L79), [FiniteFieldNegOneSquare](Fields.lean#L119).
- [Every real and odd-characteristic finite-field tower satisfies the hypotheses](../../sources/2609.11588/main.tex#L84): [RealCoefficientRootSquare](Fields.lean#L62), [FiniteQuadraticSquares](Fields.lean#L79), [RealTowerResources](Fields.lean#L67), [FiniteFieldTowerResources](Fields.lean#L86).

Verifies **11** exact specification aliases: [FieldRetraction](Fields.lean#L49), [FieldExtensionResources](Fields.lean#L54), [RealCoefficientRootSquare](Fields.lean#L62), [RealTowerResources](Fields.lean#L67), [QuadraticSquareExponent](Fields.lean#L73), [FiniteQuadraticSquares](Fields.lean#L79), [FiniteFieldTowerResources](Fields.lean#L86), [NonsquareRootIndependent](Fields.lean#L93), [NonsquareRootProjections](Fields.lean#L100), [QuadraticThreeProducts](Fields.lean#L109), [FiniteFieldNegOneSquare](Fields.lean#L119).

Direct project dependencies: [proofs/Main.lean](../../proofs/2609.11588/Main.lean), [specs/Fields.lean](Fields.lean)

Direct dependents: [proofs/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean), [proofs/ImplementationClaims.lean](../../proofs/2609.11588/ImplementationClaims.lean), [proofs/ParameterizedOctonion.lean](../../proofs/2609.11588/ParameterizedOctonion.lean), [proofs/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean), [proofs.lean](../../proofs.lean)

<a id="file-24"></a>
### 24. FiniteModel

**Purpose:** Finite coordinate representations for the coefficient algebra.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 3.1, equation `eq:coefficient-decomposition`, and the paragraph "Arithmetic in S" in the proof of Theorem `thm:arithmetic`.

The chosen generators need not be a basis. Representations may be nonunique, and the section choosing representations is not asserted to be linear. Only fixed constants and generator products are passed through that section. Variable coordinate vectors are processed using the explicit linear and bilinear formulas below.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/FiniteModel.lean](FiniteModel.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Fixed finite coefficient representations containing the unit](../../sources/2609.11588/main.tex#L527): [CoefficientModelExists](FiniteModel.lean#L96).

Definitions and structures: [CoefficientModel](FiniteModel.lean#L36), [coefficientDecode](FiniteModel.lean#L46), [coefficientLinearCombination](FiniteModel.lean#L52), [coefficientProducts](FiniteModel.lean#L58), [coefficientTable](FiniteModel.lean#L63), [coefficientProduct](FiniteModel.lean#L70), [coefficientFixedMultiply](FiniteModel.lean#L77), [coefficientInclude](FiniteModel.lean#L83), [coefficientProjection](FiniteModel.lean#L88).

Exact statement coverage: **13/13** aliases have proofs.

Statements: [CoefficientModelExists](FiniteModel.lean#L96), [DecodeRepresentation](FiniteModel.lean#L99), [DecodeAdd](FiniteModel.lean#L103), [DecodeSub](FiniteModel.lean#L107), [DecodeSMul](FiniteModel.lean#L111), [DecodeLinearCombination](FiniteModel.lean#L116), [CoefficientDecomposition](FiniteModel.lean#L122), [DecodeProduct](FiniteModel.lean#L130), [DecodeFixedMultiply](FiniteModel.lean#L136), [DecodeInclude](FiniteModel.lean#L141), [ProjectionDecode](FiniteModel.lean#L146), [CoefficientProductsSeparated](FiniteModel.lean#L152), [CoefficientProductCount](FiniteModel.lean#L159).

Proof locations: [proofs/FiniteModel.lean](../../proofs/2609.11588/FiniteModel.lean)

Direct project dependencies: [specs/Coefficients.lean](Coefficients.lean)

Direct dependents: [proofs/FiniteModel.lean](../../proofs/2609.11588/FiniteModel.lean), [specs/CoordinatePrograms.lean](CoordinatePrograms.lean), [specs/SparseExtension.lean](SparseExtension.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/FiniteModel.lean](../../proofs/2609.11588/FiniteModel.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Fixed finite coefficient representations containing the unit](../../sources/2609.11588/main.tex#L527): [CoefficientModelExists](FiniteModel.lean#L96).

Verifies **13** exact specification aliases: [CoefficientModelExists](FiniteModel.lean#L96), [DecodeRepresentation](FiniteModel.lean#L99), [DecodeAdd](FiniteModel.lean#L103), [DecodeSub](FiniteModel.lean#L107), [DecodeSMul](FiniteModel.lean#L111), [DecodeLinearCombination](FiniteModel.lean#L116), [CoefficientDecomposition](FiniteModel.lean#L122), [DecodeProduct](FiniteModel.lean#L130), [DecodeFixedMultiply](FiniteModel.lean#L136), [DecodeInclude](FiniteModel.lean#L141), [ProjectionDecode](FiniteModel.lean#L146), [CoefficientProductsSeparated](FiniteModel.lean#L152), [CoefficientProductCount](FiniteModel.lean#L159).

Direct project dependencies: [specs/FiniteModel.lean](FiniteModel.lean)

Direct dependents: [proofs/CoordinatePrograms.lean](../../proofs/2609.11588/CoordinatePrograms.lean), [proofs/SparseExtension.lean](../../proofs/2609.11588/SparseExtension.lean), [proofs.lean](../../proofs.lean)

<a id="file-25"></a>
### 25. NonrecursiveProgram

**Purpose:** A concrete sparse program for the nonrecursive map.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:nonrecursive-map` and the nonrecursive step of Algorithm `alg:multiplication`.

The six term families are the four scalar-vector products and two weighted contractions. Unit-coordinate masks implement imaginary-part extraction exactly. Keeping zero-weight terms gives a uniform program correct on arbitrary inputs, including inputs outside the imaginary subspace. Its bounds are deliberately uniform; the source's sharper `6(2^n-1)` count uses imaginary-input restrictions separately.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/NonrecursiveProgram.lean](NonrecursiveProgram.lean).

Definitions and structures: [NonrecursiveTerm](NonrecursiveProgram.lean#L33), [imaginaryMask](NonrecursiveProgram.lean#L36), [nonrecursiveRow](NonrecursiveProgram.lean#L41), [nonrecursiveLeft](NonrecursiveProgram.lean#L48), [nonrecursiveRight](NonrecursiveProgram.lean#L55), [nonrecursiveWeight](NonrecursiveProgram.lean#L63), [nonrecursiveSparse](NonrecursiveProgram.lean#L73), [nonrecursiveProgram](NonrecursiveProgram.lean#L80).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [MapPairingWeights](NonrecursiveProgram.lean#L89), [MapImaginaryMask](NonrecursiveProgram.lean#L93), [MapNonrecursiveWeight](NonrecursiveProgram.lean#L98), [ImaginaryMaskApply](NonrecursiveProgram.lean#L103), [NonrecursiveSparseLeft](NonrecursiveProgram.lean#L107), [NonrecursiveSparseRight](NonrecursiveProgram.lean#L115), [NonrecursiveSparseCorrect](NonrecursiveProgram.lean#L124), [NonrecursiveProgramCorrect](NonrecursiveProgram.lean#L129).

Proof locations: [proofs/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean)

Direct project dependencies: [specs/Algorithm.lean](Algorithm.lean), [specs/Coefficients.lean](Coefficients.lean), [specs/PairingSchedule.lean](PairingSchedule.lean), [specs/Arithmetic/Products.lean](../Arithmetic/Products.lean)

Direct dependents: [proofs/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean), [specs/NonrecursiveExtension.lean](NonrecursiveExtension.lean), [specs/RecursiveLinear.lean](RecursiveLinear.lean), [specs/SharpNonrecursive.lean](SharpNonrecursive.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean).

Verifies **8** exact specification aliases: [MapPairingWeights](NonrecursiveProgram.lean#L89), [MapImaginaryMask](NonrecursiveProgram.lean#L93), [MapNonrecursiveWeight](NonrecursiveProgram.lean#L98), [ImaginaryMaskApply](NonrecursiveProgram.lean#L103), [NonrecursiveSparseLeft](NonrecursiveProgram.lean#L107), [NonrecursiveSparseRight](NonrecursiveProgram.lean#L115), [NonrecursiveSparseCorrect](NonrecursiveProgram.lean#L124), [NonrecursiveProgramCorrect](NonrecursiveProgram.lean#L129).

Direct project dependencies: [proofs/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean), [proofs/Imaginary.lean](../../proofs/2609.11588/Imaginary.lean), [proofs/PairingSchedule.lean](../../proofs/2609.11588/PairingSchedule.lean), [proofs/Arithmetic/Products.lean](../../proofs/Arithmetic/Products.lean), [specs/NonrecursiveProgram.lean](NonrecursiveProgram.lean)

Direct dependents: [proofs/NonrecursiveExtension.lean](../../proofs/2609.11588/NonrecursiveExtension.lean), [proofs/RecursiveLinear.lean](../../proofs/2609.11588/RecursiveLinear.lean), [proofs/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean), [proofs.lean](../../proofs.lean)

<a id="file-26"></a>
### 26. OctonionReconstruction

**Purpose:** The actual 32-addition, 15-halving octonion reconstruction.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1, equation (3.4) and the following optimized `h` reconstruction. The six complex intermediates are `Θ,U,d₁,d₂,e₁,e₂`. The coefficients of `Θ/2` are retained for `h`; `Γ₁,Γ₂` are read through their three real cross-product values, without separately reconstructing those complex coordinates.

Every named real register below has one actual assignment. Its natural level is the source stage at which that assignment runs. The proved dependency-order compiler emits all 47 rows. The sole fixed coefficient in the shared pool is `1/2`.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/OctonionReconstruction.lean](OctonionReconstruction.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionReconstructionProgramCounts](OctonionReconstruction.lean#L285).

Definitions and structures: [OctonionRealOutput](OctonionReconstruction.lean#L32), [OctonionReconstructionRegisters](OctonionReconstruction.lean#L38), [octonionMidRegister](OctonionReconstruction.lean#L45), [octonionHalfRegister](OctonionReconstruction.lean#L48), [octonionPrescaleRegister](OctonionReconstruction.lean#L51), [octonionGammaHalfRegister](OctonionReconstruction.lean#L54), [octonionEFRegister](OctonionReconstruction.lean#L57), [octonionHTemporaryRegister](OctonionReconstruction.lean#L60), [octonionOutputRegister](OctonionReconstruction.lean#L64), [octonionRetainedRead](OctonionReconstruction.lean#L68), [octonionGammaRead](OctonionReconstruction.lean#L73), [octonionReconstructionConstants](OctonionReconstruction.lean#L77), [octonionMidRows](OctonionReconstruction.lean#L80), [octonionPrescaleRows](OctonionReconstruction.lean#L89), [octonionOutputRows](OctonionReconstruction.lean#L101), [octonionReconstructionLevel](OctonionReconstruction.lean#L119), [octonionReconstructionRows](OctonionReconstruction.lean#L131), [octonionReconstructionCode](OctonionReconstruction.lean#L150), [octonionReconstructionOutputs](OctonionReconstruction.lean#L155), [octonionReconstructionProgram](OctonionReconstruction.lean#L160), [octonionMidValue](OctonionReconstruction.lean#L165), [octonionHalfValue](OctonionReconstruction.lean#L170), [octonionPrescaleValue](OctonionReconstruction.lean#L174), [octonionGammaHalfValue](OctonionReconstruction.lean#L182), [octonionEFValue](OctonionReconstruction.lean#L186), [octonionHTemporaryValue](OctonionReconstruction.lean#L191), [octonionReconstructionValue](OctonionReconstruction.lean#L199), [octonionReconstructionModel](OctonionReconstruction.lean#L213), [octonionRetainedComplex](OctonionReconstruction.lean#L223), [octonionGammaComplex](OctonionReconstruction.lean#L229), [octonionDecodedCross](OctonionReconstruction.lean#L235), [octonionReconstructionFormula](OctonionReconstruction.lean#L242).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [OctonionReconstructionLevels](OctonionReconstruction.lean#L251), [OctonionReconstructionEarlierReads](OctonionReconstruction.lean#L255), [OctonionReconstructionRowModels](OctonionReconstruction.lean#L259), [OctonionReconstructionScheduleCorrect](OctonionReconstruction.lean#L265), [OctonionReconstructionScheduleCounts](OctonionReconstruction.lean#L273), [OctonionReconstructionProgramCorrect](OctonionReconstruction.lean#L280), [OctonionReconstructionProgramCounts](OctonionReconstruction.lean#L285), [OctonionReconstructionSourceFormula](OctonionReconstruction.lean#L292), [OctonionDecodedCrossCorrect](OctonionReconstruction.lean#L298), [OctonionReconstructionLeafCorrect](OctonionReconstruction.lean#L305).

Proof locations: [proofs/OctonionReconstruction.lean](../../proofs/2609.11588/OctonionReconstruction.lean)

Direct project dependencies: [specs/OctonionCross.lean](OctonionCross.lean), [specs/Arithmetic/StagedArrays.lean](../Arithmetic/StagedArrays.lean)

Direct dependents: [proofs/OctonionReconstruction.lean](../../proofs/2609.11588/OctonionReconstruction.lean), [specs/OctonionLeafProgram.lean](OctonionLeafProgram.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/OctonionReconstruction.lean](../../proofs/2609.11588/OctonionReconstruction.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionReconstructionProgramCounts](OctonionReconstruction.lean#L285).

Verifies **10** exact specification aliases: [OctonionReconstructionLevels](OctonionReconstruction.lean#L251), [OctonionReconstructionEarlierReads](OctonionReconstruction.lean#L255), [OctonionReconstructionRowModels](OctonionReconstruction.lean#L259), [OctonionReconstructionScheduleCorrect](OctonionReconstruction.lean#L265), [OctonionReconstructionScheduleCounts](OctonionReconstruction.lean#L273), [OctonionReconstructionProgramCorrect](OctonionReconstruction.lean#L280), [OctonionReconstructionProgramCounts](OctonionReconstruction.lean#L285), [OctonionReconstructionSourceFormula](OctonionReconstruction.lean#L292), [OctonionDecodedCrossCorrect](OctonionReconstruction.lean#L298), [OctonionReconstructionLeafCorrect](OctonionReconstruction.lean#L305).

Direct project dependencies: [proofs/OctonionCross.lean](../../proofs/2609.11588/OctonionCross.lean), [proofs/Arithmetic/StagedArrays.lean](../../proofs/Arithmetic/StagedArrays.lean), [specs/OctonionReconstruction.lean](OctonionReconstruction.lean)

Direct dependents: [proofs/OctonionLeafProgram.lean](../../proofs/2609.11588/OctonionLeafProgram.lean), [proofs.lean](../../proofs.lean)

<a id="file-27"></a>
### 27. CariowBenchmark

**Purpose:** Complete actual Cariow–Cariowa comparison schedule.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), pp. 16–17, recovery of Cariow and Cariowa (2015, p. 38) under the note's fine arithmetic convention. The complete program executes the verified Hadamard convolution and every sparse correction, then doubles, subtracts and signs the active outputs. No transform, correction sum, normalization or power-of-two scaling is treated as an uncharged evaluation oracle.

**Supports source results through imports:** `eq:field-one-call-bound`.

**Specification file:** [specs/2609.11588/CariowBenchmark.lean](CariowBenchmark.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:direct-cc-counts](../../sources/2609.11588/main.tex#L2315): [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39), [CariowMultiplicationProgramCounts](CariowBenchmark.lean#L46), [CariowBenchmarkCounts](CariowBenchmark.lean#L63), [CariowBenchmarkSmallCounts](CariowBenchmark.lean#L73).
- [tab:operation-counts](../../sources/2609.11588/main.tex#L2360): [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39).
- [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347): [CariowBenchmarkCounts](CariowBenchmark.lean#L63), [CariowBenchmarkSmallCounts](CariowBenchmark.lean#L73).
- [The uniform Cariow–Cariowa multiplication budget in the introduction](../../sources/2609.11588/main.tex#L134): [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39), [CariowMultiplicationProgramCounts](CariowBenchmark.lean#L46), [CariowProductBudgetClosed](CariowBenchmark.lean#L57), [CariowBenchmarkCounts](CariowBenchmark.lean#L63).

Exact cited-source witnesses in this file:

- [The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [CariowProductBudgetClosed](CariowBenchmark.lean#L57), [CariowBenchmarkCounts](CariowBenchmark.lean#L63).

Definitions and structures: [cariowMultiplicationProgram](CariowBenchmark.lean#L31).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39), [CariowMultiplicationProgramCounts](CariowBenchmark.lean#L46), [CariowProductBudgetClosed](CariowBenchmark.lean#L57), [CariowBenchmarkCounts](CariowBenchmark.lean#L63), [CariowBenchmarkSmallCounts](CariowBenchmark.lean#L73).

Proof locations: [proofs/CariowBenchmark.lean](../../proofs/2609.11588/CariowBenchmark.lean)

Direct project dependencies: [specs/CariowFinal.lean](CariowFinal.lean), [specs/Arithmetic/FineJoins.lean](../Arithmetic/FineJoins.lean), [specs/LoopAlgebras/XorFine.lean](../LoopAlgebras/XorFine.lean)

Direct dependents: [proofs/CariowBenchmark.lean](../../proofs/2609.11588/CariowBenchmark.lean), [specs/BenchmarkComparisons.lean](BenchmarkComparisons.lean), [specs/CariowSource.lean](CariowSource.lean), [specs/fastCD/Algebra.lean](../fastCD/Algebra.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CariowBenchmark.lean](../../proofs/2609.11588/CariowBenchmark.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:direct-cc-counts](../../sources/2609.11588/main.tex#L2315): [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39), [CariowMultiplicationProgramCounts](CariowBenchmark.lean#L46), [CariowBenchmarkCounts](CariowBenchmark.lean#L63), [CariowBenchmarkSmallCounts](CariowBenchmark.lean#L73).
- [tab:operation-counts](../../sources/2609.11588/main.tex#L2360): [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39).
- [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347): [CariowBenchmarkCounts](CariowBenchmark.lean#L63), [CariowBenchmarkSmallCounts](CariowBenchmark.lean#L73).
- [The uniform Cariow–Cariowa multiplication budget in the introduction](../../sources/2609.11588/main.tex#L134): [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39), [CariowMultiplicationProgramCounts](CariowBenchmark.lean#L46), [CariowProductBudgetClosed](CariowBenchmark.lean#L57), [CariowBenchmarkCounts](CariowBenchmark.lean#L63).

Exact cited-source witnesses in this file:

- [The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [CariowProductBudgetClosed](CariowBenchmark.lean#L57), [CariowBenchmarkCounts](CariowBenchmark.lean#L63).

Verifies **5** exact specification aliases: [CariowMultiplicationProgramCorrect](CariowBenchmark.lean#L39), [CariowMultiplicationProgramCounts](CariowBenchmark.lean#L46), [CariowProductBudgetClosed](CariowBenchmark.lean#L57), [CariowBenchmarkCounts](CariowBenchmark.lean#L63), [CariowBenchmarkSmallCounts](CariowBenchmark.lean#L73).

Direct project dependencies: [proofs/CariowFinal.lean](../../proofs/2609.11588/CariowFinal.lean), [proofs/Arithmetic/FineJoins.lean](../../proofs/Arithmetic/FineJoins.lean), [proofs/LoopAlgebras/XorFine.lean](../../proofs/LoopAlgebras/XorFine.lean), [specs/CariowBenchmark.lean](CariowBenchmark.lean)

Direct dependents: [proofs/BenchmarkComparisons.lean](../../proofs/2609.11588/BenchmarkComparisons.lean), [proofs/CariowSource.lean](../../proofs/2609.11588/CariowSource.lean), [proofs/fastCD/Algebra.lean](../../proofs/fastCD/Algebra.lean), [proofs.lean](../../proofs.lean)

<a id="file-28"></a>
### 28. CoordinatePrograms

**Purpose:** Base-ring programs for coefficient-algebra linear arithmetic.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 3.1's inclusion and recovery, and "Arithmetic in S" in Theorem `thm:arithmetic`.

The finite-generator formulas are now instantiated as actual arithmetic programs over `R`. Their matrix entries are fixed coordinate data. No freeness, field structure, or linearity of the representation section is required. These are convenient uniform matrix evaluations; their counts are stated explicitly rather than identified with the source's more economical individual-operation counts.

**Supports source results through imports:** `thm:intro-main`, `eq:coefficient-decomposition`, `thm:arithmetic`.

**Specification file:** [specs/2609.11588/CoordinatePrograms.lean](CoordinatePrograms.lean).

Definitions and structures: [coefficientFixedProgram](CoordinatePrograms.lean#L31), [coefficientProjectionProgram](CoordinatePrograms.lean#L36), [coefficientInclusionProgram](CoordinatePrograms.lean#L42).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [CoefficientFixedProgramCorrect](CoordinatePrograms.lean#L51), [CoefficientProjectionProgramCorrect](CoordinatePrograms.lean#L61), [CoefficientInclusionProgramCorrect](CoordinatePrograms.lean#L69).

Proof locations: [proofs/CoordinatePrograms.lean](../../proofs/2609.11588/CoordinatePrograms.lean)

Direct project dependencies: [specs/FiniteModel.lean](FiniteModel.lean), [specs/Arithmetic/Matrices.lean](../Arithmetic/Matrices.lean)

Direct dependents: [proofs/CoordinatePrograms.lean](../../proofs/2609.11588/CoordinatePrograms.lean), [specs/ProductProgram.lean](ProductProgram.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CoordinatePrograms.lean](../../proofs/2609.11588/CoordinatePrograms.lean).

Verifies **3** exact specification aliases: [CoefficientFixedProgramCorrect](CoordinatePrograms.lean#L51), [CoefficientProjectionProgramCorrect](CoordinatePrograms.lean#L61), [CoefficientInclusionProgramCorrect](CoordinatePrograms.lean#L69).

Direct project dependencies: [proofs/FiniteModel.lean](../../proofs/2609.11588/FiniteModel.lean), [proofs/Arithmetic/Matrices.lean](../../proofs/Arithmetic/Matrices.lean), [specs/CoordinatePrograms.lean](CoordinatePrograms.lean)

Direct dependents: [proofs/ProductProgram.lean](../../proofs/2609.11588/ProductProgram.lean), [proofs.lean](../../proofs.lean)

<a id="file-29"></a>
### 29. OctonionLeafProgram

**Purpose:** The complete 243-operation octonion leaf.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1, the three-stage total `(M,A,E)=(72,156,15)` and its 243 real operations. Both operands' preprocessing is charged. The actual program executes the input preparation, twelve real cross products, ten retained complex-coordinate reconstructions, and optimized sparse transpose reconstruction, in that order.

The real register interpretation of the seven complex input and output coordinates is explicit. Correctness is also stated for the actual Cayley–Dickson alternating product, using the already proved source coordinate identity. Full storage includes every child frame, saved output and fixed coefficient in the compiled composition.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/OctonionLeafProgram.lean](OctonionLeafProgram.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [Octonion243Evaluation](OctonionLeafProgram.lean#L81), [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68), [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74).
- [The counted standard-real schedule and its octonion base case](../../sources/2609.11588/main.tex#L2200): [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68), [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/FastCD2026/paper.pdf#page=4): [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68), [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74), [Octonion243Evaluation](OctonionLeafProgram.lean#L81).

Definitions and structures: [octonionPreparedCrossProgram](OctonionLeafProgram.lean#L33), [octonionLeafProgram](OctonionLeafProgram.lean#L37), [octonionLeafValue](OctonionLeafProgram.lean#L42), [octonionLeafDecoded](OctonionLeafProgram.lean#L47).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [OctonionPreparedCrossProgramCorrect](OctonionLeafProgram.lean#L53), [OctonionPreparedCrossProgramCounts](OctonionLeafProgram.lean#L58), [OctonionLeafProgramCorrect](OctonionLeafProgram.lean#L64), [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68), [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74), [Octonion243Evaluation](OctonionLeafProgram.lean#L81).

Proof locations: [proofs/OctonionLeafProgram.lean](../../proofs/2609.11588/OctonionLeafProgram.lean)

Direct project dependencies: [specs/OctonionReconstruction.lean](OctonionReconstruction.lean), [specs/Arithmetic/Composition.lean](../Arithmetic/Composition.lean)

Direct dependents: [proofs/OctonionLeafProgram.lean](../../proofs/2609.11588/OctonionLeafProgram.lean), [specs/OctonionCoordinates.lean](OctonionCoordinates.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/OctonionLeafProgram.lean](../../proofs/2609.11588/OctonionLeafProgram.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [Octonion243Evaluation](OctonionLeafProgram.lean#L81), [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68), [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74).
- [The counted standard-real schedule and its octonion base case](../../sources/2609.11588/main.tex#L2200): [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68), [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/FastCD2026/paper.pdf#page=4): [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68), [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74), [Octonion243Evaluation](OctonionLeafProgram.lean#L81).

Verifies **6** exact specification aliases: [OctonionPreparedCrossProgramCorrect](OctonionLeafProgram.lean#L53), [OctonionPreparedCrossProgramCounts](OctonionLeafProgram.lean#L58), [OctonionLeafProgramCorrect](OctonionLeafProgram.lean#L64), [OctonionLeafProgramAlternating](OctonionLeafProgram.lean#L68), [OctonionLeafProgramCounts](OctonionLeafProgram.lean#L74), [Octonion243Evaluation](OctonionLeafProgram.lean#L81).

Direct project dependencies: [proofs/OctonionReconstruction.lean](../../proofs/2609.11588/OctonionReconstruction.lean), [proofs/Arithmetic/Composition.lean](../../proofs/Arithmetic/Composition.lean), [proofs/Arithmetic/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean), [specs/OctonionLeafProgram.lean](OctonionLeafProgram.lean)

Direct dependents: [proofs/OctonionCoordinates.lean](../../proofs/2609.11588/OctonionCoordinates.lean), [proofs.lean](../../proofs.lean)

<a id="file-30"></a>
### 30. ParameterizedOctonion

**Purpose:** Transporting the 72-product octonion formula.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), proof of Corollary 4.3. The complex scalings satisfy `τ_k²=-μ_k`, and the maps `D₃,D₃⁻¹` are fixed real-linear coordinate changes. They preserve the imaginary subspaces and add no separate input-dependent products to Proposition 3.1's 72-term formula. The exact standard-tower addition and halving counts are not asserted for the transported formula.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/ParameterizedOctonion.lean](ParameterizedOctonion.lean).

Exact statement coverage: **2/2** aliases have proofs.

Statements: [RealStandardizingScalings](ParameterizedOctonion.lean#L28), [ParameterizedComplexOctonionRank](ParameterizedOctonion.lean#L35).

Proof locations: [proofs/ParameterizedOctonion.lean](../../proofs/2609.11588/ParameterizedOctonion.lean)

Direct project dependencies: [specs/Fields.lean](Fields.lean), [specs/OctonionRank.lean](OctonionRank.lean), [specs/TowerScaling.lean](TowerScaling.lean)

Direct dependents: [proofs/ParameterizedOctonion.lean](../../proofs/2609.11588/ParameterizedOctonion.lean), [specs/ComplexKernelRank.lean](ComplexKernelRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ParameterizedOctonion.lean](../../proofs/2609.11588/ParameterizedOctonion.lean).

Verifies **2** exact specification aliases: [RealStandardizingScalings](ParameterizedOctonion.lean#L28), [ParameterizedComplexOctonionRank](ParameterizedOctonion.lean#L35).

Direct project dependencies: [proofs/Fields.lean](../../proofs/2609.11588/Fields.lean), [proofs/OctonionRank.lean](../../proofs/2609.11588/OctonionRank.lean), [proofs/TowerScaling.lean](../../proofs/2609.11588/TowerScaling.lean), [specs/ParameterizedOctonion.lean](ParameterizedOctonion.lean)

Direct dependents: [proofs/ComplexKernelRank.lean](../../proofs/2609.11588/ComplexKernelRank.lean), [proofs/ExtensionRankSteps.lean](../../proofs/2609.11588/ExtensionRankSteps.lean), [proofs.lean](../../proofs.lean)

<a id="file-31"></a>
### 31. SharpNonrecursive

**Purpose:** The nonrecursive map with the source's sharp arithmetic counts.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:nonrecursive-map` and "The nonrecursive map over R" in the proof of Theorem `thm:arithmetic`. The vector index has `m` elements and an operand is `(u,γ,s)` with `2m+1` coordinates. In the tower application it is the set of nonunit lower coordinates, of size `2^(j-1)-1`.

Six separate product arrays give `6m` products. Vector differences cost `2m` subtractions, their first component is scaled at cost `m`, and two weighted contractions plus one subtraction cost `2m-1` additions/subtractions and `2m` fixed products. All are actual finite instructions. The contraction subroutine has its own initialized frame and shared pool; these are included in auxiliary storage.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpNonrecursive.lean](SharpNonrecursive.lean).

Definitions and structures: [SharpBIndex](SharpNonrecursive.lean#L35), [SharpBTerm](SharpNonrecursive.lean#L38), [sharpBLeft](SharpNonrecursive.lean#L42), [sharpBRight](SharpNonrecursive.lean#L49), [sharpBDifferenceLeft](SharpNonrecursive.lean#L57), [sharpBDifferenceRight](SharpNonrecursive.lean#L60), [sharpDotRead](SharpNonrecursive.lean#L63), [sharpDotProgram](SharpNonrecursive.lean#L67), [SharpBChildRegisters](SharpNonrecursive.lean#L72), [SharpBChildPool](SharpNonrecursive.lean#L75), [SharpBRegisters](SharpNonrecursive.lean#L79), [SharpBPool](SharpNonrecursive.lean#L83), [sharpBProductFrame](SharpNonrecursive.lean#L86), [sharpBDifferenceFrame](SharpNonrecursive.lean#L89), [sharpBScaledFrame](SharpNonrecursive.lean#L92), [sharpBScalarFrame](SharpNonrecursive.lean#L95), [sharpBDotFrame](SharpNonrecursive.lean#L98), [sharpBConstants](SharpNonrecursive.lean#L102), [sharpBProductInputs](SharpNonrecursive.lean#L106), [sharpBDifferenceInputs](SharpNonrecursive.lean#L111), [sharpBScaleInputs](SharpNonrecursive.lean#L115), [sharpBProducts](SharpNonrecursive.lean#L119), [sharpBDifferences](SharpNonrecursive.lean#L125), [sharpBScale](SharpNonrecursive.lean#L132), [sharpBDotCall](SharpNonrecursive.lean#L138), [sharpBScalarSubtract](SharpNonrecursive.lean#L143), [sharpBSchedule](SharpNonrecursive.lean#L148), [sharpBOutputs](SharpNonrecursive.lean#L153), [sharpBValue](SharpNonrecursive.lean#L160), [sharpBProgram](SharpNonrecursive.lean#L168).

Exact statement coverage: **13/13** aliases have proofs.

Statements: [SharpDotProgramCorrect](SharpNonrecursive.lean#L178), [SharpBPlacements](SharpNonrecursive.lean#L188), [SharpBProductsCorrect](SharpNonrecursive.lean#L195), [SharpBDifferencesCorrect](SharpNonrecursive.lean#L202), [SharpBScaleCorrect](SharpNonrecursive.lean#L210), [SharpBDotCallCorrect](SharpNonrecursive.lean#L217), [SharpBArrayCounts](SharpNonrecursive.lean#L225), [SharpBScheduleCounts](SharpNonrecursive.lean#L235), [SharpBScheduleCorrect](SharpNonrecursive.lean#L243), [SharpBScheduleSeparated](SharpNonrecursive.lean#L252), [SharpBProgramCorrect](SharpNonrecursive.lean#L257), [SharpBProgramCounts](SharpNonrecursive.lean#L263), [SharpBProgramSeparated](SharpNonrecursive.lean#L271).

Proof locations: [proofs/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean)

Direct project dependencies: [specs/NonrecursiveProgram.lean](NonrecursiveProgram.lean), [specs/Arithmetic/EfficientMatrices.lean](../Arithmetic/EfficientMatrices.lean)

Direct dependents: [proofs/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean), [specs/NonrecursiveOutputMatrix.lean](NonrecursiveOutputMatrix.lean), [specs/PackedNonrecursive.lean](PackedNonrecursive.lean), [specs/SharpBilinearMaps.lean](SharpBilinearMaps.lean), [specs/SharpFusion.lean](SharpFusion.lean), [specs/SharpOperands.lean](SharpOperands.lean), [specs/SharpRootProjection.lean](SharpRootProjection.lean), [specs/StandardBFine.lean](StandardBFine.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean).

Verifies **13** exact specification aliases: [SharpDotProgramCorrect](SharpNonrecursive.lean#L178), [SharpBPlacements](SharpNonrecursive.lean#L188), [SharpBProductsCorrect](SharpNonrecursive.lean#L195), [SharpBDifferencesCorrect](SharpNonrecursive.lean#L202), [SharpBScaleCorrect](SharpNonrecursive.lean#L210), [SharpBDotCallCorrect](SharpNonrecursive.lean#L217), [SharpBArrayCounts](SharpNonrecursive.lean#L225), [SharpBScheduleCounts](SharpNonrecursive.lean#L235), [SharpBProgramCounts](SharpNonrecursive.lean#L263), [SharpBScheduleCorrect](SharpNonrecursive.lean#L243), [SharpBScheduleSeparated](SharpNonrecursive.lean#L252), [SharpBProgramCorrect](SharpNonrecursive.lean#L257), [SharpBProgramSeparated](SharpNonrecursive.lean#L271).

Direct project dependencies: [proofs/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean), [proofs/Arithmetic/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean), [specs/SharpNonrecursive.lean](SharpNonrecursive.lean)

Direct dependents: [proofs/PackedNonrecursive.lean](../../proofs/2609.11588/PackedNonrecursive.lean), [proofs/SharpBilinearMaps.lean](../../proofs/2609.11588/SharpBilinearMaps.lean), [proofs/SharpFusion.lean](../../proofs/2609.11588/SharpFusion.lean), [proofs/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean), [proofs/StandardBFine.lean](../../proofs/2609.11588/StandardBFine.lean), [proofs.lean](../../proofs.lean)

<a id="file-32"></a>
### 32. SparseExtension

**Purpose:** Sparse bilinear scalar extension through finite generators.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equations `eq:coefficient-decomposition` and `eq:general-fusion`.

For each selected coefficient product, compute its `d²` base-ring cross-products once. Each reconstruction edge is expanded by two input generator indices and one output coordinate. The fixed weight is multiplied by the chosen multiplication-table entry. This realizes the bilinear extension over `S` with arithmetic over `R`; it uses no basis or linear choice of representatives.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SparseExtension.lean](SparseExtension.lean).

Definitions and structures: [decodeArray](SparseExtension.lean#L32), [LiftProducts](SparseExtension.lean#L36), [LiftEdges](SparseExtension.lean#L40), [liftBilinearRow](SparseExtension.lean#L44), [liftBilinearColumn](SparseExtension.lean#L48), [liftBilinearWeight](SparseExtension.lean#L52), [liftBilinearLeft](SparseExtension.lean#L56), [liftBilinearRight](SparseExtension.lean#L60), [liftedBilinearValue](SparseExtension.lean#L65), [liftedBilinearProgram](SparseExtension.lean#L75), [LinearLiftEdges](SparseExtension.lean#L83), [liftLinearRow](SparseExtension.lean#L87), [liftLinearColumn](SparseExtension.lean#L91), [liftLinearWeight](SparseExtension.lean#L96), [liftedLinearValue](SparseExtension.lean#L100), [liftedLinearProgram](SparseExtension.lean#L108), [liftedLinearMap](SparseExtension.lean#L115).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [LiftedBilinearCoordinateFormula](SparseExtension.lean#L124), [LiftedBilinearProgramCorrect](SparseExtension.lean#L135), [DecodeLiftedBilinearValue](SparseExtension.lean#L152), [LiftedBilinearProgramDecode](SparseExtension.lean#L162), [LiftedLinearCoordinateFormula](SparseExtension.lean#L173), [LiftedLinearProgramCorrect](SparseExtension.lean#L183), [DecodeLiftedLinearValue](SparseExtension.lean#L195), [LiftedLinearProgramDecode](SparseExtension.lean#L203).

Proof locations: [proofs/SparseExtension.lean](../../proofs/2609.11588/SparseExtension.lean)

Direct project dependencies: [specs/FiniteModel.lean](FiniteModel.lean), [specs/Arithmetic/Products.lean](../Arithmetic/Products.lean)

Direct dependents: [proofs/SparseExtension.lean](../../proofs/2609.11588/SparseExtension.lean), [specs/NonrecursiveExtension.lean](NonrecursiveExtension.lean), [specs/RecursiveLinear.lean](RecursiveLinear.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SparseExtension.lean](../../proofs/2609.11588/SparseExtension.lean).

Verifies **8** exact specification aliases: [LiftedBilinearCoordinateFormula](SparseExtension.lean#L124), [LiftedBilinearProgramCorrect](SparseExtension.lean#L135), [DecodeLiftedBilinearValue](SparseExtension.lean#L152), [LiftedBilinearProgramDecode](SparseExtension.lean#L162), [LiftedLinearCoordinateFormula](SparseExtension.lean#L173), [LiftedLinearProgramCorrect](SparseExtension.lean#L183), [DecodeLiftedLinearValue](SparseExtension.lean#L195), [LiftedLinearProgramDecode](SparseExtension.lean#L203).

Direct project dependencies: [proofs/FiniteModel.lean](../../proofs/2609.11588/FiniteModel.lean), [proofs/Arithmetic/Products.lean](../../proofs/Arithmetic/Products.lean), [specs/SparseExtension.lean](SparseExtension.lean)

Direct dependents: [proofs/NonrecursiveExtension.lean](../../proofs/2609.11588/NonrecursiveExtension.lean), [proofs/RecursiveLinear.lean](../../proofs/2609.11588/RecursiveLinear.lean), [proofs.lean](../../proofs.lean)

<a id="file-33"></a>
### 33. CariowSource

**Purpose:** The original Cariow–Cariowa matrix procedure.

Source: [sources/literature/CariowCariowa2015/paper.pdf](../../sources/literature/CariowCariowa2015/paper.pdf), printed pp.37–38, equations(5)–(8), Figures3–4 and the arithmetic formulas. The right-multiplication matrix is split after negating its scalar row. We distinguish the unscaled sparse matrix C from the correction 2C; the typed factorization and procedure below fix that normalization. The printed block notation in(7), including its undefined modified Hadamard block, is not asserted verbatim. The source comparison in REVIEW.md records this boundary and the N=256 table discrepancies.

The primary paper omits powers-of-two scalings from its counts. The existing executed program counts them separately. Moving normalization from the operand transform to the result is justified explicitly here.

**Specification file:** [specs/2609.11588/CariowSource.lean](CariowSource.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The uniform Cariow–Cariowa multiplication budget in the introduction](../../sources/2609.11588/main.tex#L134): [CariowSourceMatrixFactorization](CariowSource.lean#L107), [CariowProgramSourceProduct](CariowSource.lean#L120), [CariowPublishedArithmeticCounts](CariowSource.lean#L127), [CariowPublishedDimension256](CariowSource.lean#L137).

Exact cited-source witnesses in this file:

- [Equations (5)–(8) and Figures 3–4](../../sources/literature/CariowCariowa2015/paper.pdf#page=2): [CariowRightMatrixProduct](CariowSource.lean#L63), [CariowToeplitzMatrixProduct](CariowSource.lean#L67), [CariowSparseMatrixProduct](CariowSource.lean#L71), [CariowHadamardMatrixProduct](CariowSource.lean#L76), [CariowSignMatrixInvolution](CariowSource.lean#L80), [CariowSignedMatrixDecomposition](CariowSource.lean#L84), [CariowRightMatrixFactorization](CariowSource.lean#L89), [CariowSourceNormalization](CariowSource.lean#L95), [CariowToeplitzHadamardFactorization](CariowSource.lean#L100), [CariowSourceMatrixFactorization](CariowSource.lean#L107), [CariowSourceProductCorrect](CariowSource.lean#L114), [CariowProgramSourceProduct](CariowSource.lean#L120).
- [The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [CariowPublishedArithmeticCounts](CariowSource.lean#L127).
- [Tables 1–3 at dimension 256](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [CariowPublishedDimension256](CariowSource.lean#L137).

Definitions and structures: [cariowRightMatrix](CariowSource.lean#L34), [cariowToeplitzMatrix](CariowSource.lean#L38), [cariowSparseMatrix](CariowSource.lean#L42), [cariowSignMatrix](CariowSource.lean#L46), [cariowHadamardMatrix](CariowSource.lean#L50), [cariowSourceProduct](CariowSource.lean#L55).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [CariowRightMatrixProduct](CariowSource.lean#L63), [CariowToeplitzMatrixProduct](CariowSource.lean#L67), [CariowSparseMatrixProduct](CariowSource.lean#L71), [CariowHadamardMatrixProduct](CariowSource.lean#L76), [CariowSignMatrixInvolution](CariowSource.lean#L80), [CariowSignedMatrixDecomposition](CariowSource.lean#L84), [CariowRightMatrixFactorization](CariowSource.lean#L89), [CariowSourceNormalization](CariowSource.lean#L95), [CariowToeplitzHadamardFactorization](CariowSource.lean#L100), [CariowSourceMatrixFactorization](CariowSource.lean#L107), [CariowSourceProductCorrect](CariowSource.lean#L114), [CariowProgramSourceProduct](CariowSource.lean#L120), [CariowPublishedArithmeticCounts](CariowSource.lean#L127), [CariowPublishedDimension256](CariowSource.lean#L137).

Proof locations: [proofs/CariowSource.lean](../../proofs/2609.11588/CariowSource.lean)

Direct project dependencies: [specs/CariowBenchmark.lean](CariowBenchmark.lean)

Direct dependents: [proofs/CariowSource.lean](../../proofs/2609.11588/CariowSource.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CariowSource.lean](../../proofs/2609.11588/CariowSource.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The uniform Cariow–Cariowa multiplication budget in the introduction](../../sources/2609.11588/main.tex#L134): [CariowSourceMatrixFactorization](CariowSource.lean#L107), [CariowProgramSourceProduct](CariowSource.lean#L120), [CariowPublishedArithmeticCounts](CariowSource.lean#L127), [CariowPublishedDimension256](CariowSource.lean#L137).

Exact cited-source witnesses in this file:

- [Equations (5)–(8) and Figures 3–4](../../sources/literature/CariowCariowa2015/paper.pdf#page=2): [CariowRightMatrixProduct](CariowSource.lean#L63), [CariowToeplitzMatrixProduct](CariowSource.lean#L67), [CariowSparseMatrixProduct](CariowSource.lean#L71), [CariowHadamardMatrixProduct](CariowSource.lean#L76), [CariowSignMatrixInvolution](CariowSource.lean#L80), [CariowSignedMatrixDecomposition](CariowSource.lean#L84), [CariowRightMatrixFactorization](CariowSource.lean#L89), [CariowSourceNormalization](CariowSource.lean#L95), [CariowToeplitzHadamardFactorization](CariowSource.lean#L100), [CariowSourceMatrixFactorization](CariowSource.lean#L107), [CariowSourceProductCorrect](CariowSource.lean#L114), [CariowProgramSourceProduct](CariowSource.lean#L120).
- [The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [CariowPublishedArithmeticCounts](CariowSource.lean#L127).
- [Tables 1–3 at dimension 256](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [CariowPublishedDimension256](CariowSource.lean#L137).

Verifies **14** exact specification aliases: [CariowRightMatrixProduct](CariowSource.lean#L63), [CariowToeplitzMatrixProduct](CariowSource.lean#L67), [CariowSparseMatrixProduct](CariowSource.lean#L71), [CariowHadamardMatrixProduct](CariowSource.lean#L76), [CariowSignMatrixInvolution](CariowSource.lean#L80), [CariowSignedMatrixDecomposition](CariowSource.lean#L84), [CariowRightMatrixFactorization](CariowSource.lean#L89), [CariowSourceNormalization](CariowSource.lean#L95), [CariowToeplitzHadamardFactorization](CariowSource.lean#L100), [CariowSourceMatrixFactorization](CariowSource.lean#L107), [CariowSourceProductCorrect](CariowSource.lean#L114), [CariowProgramSourceProduct](CariowSource.lean#L120), [CariowPublishedArithmeticCounts](CariowSource.lean#L127), [CariowPublishedDimension256](CariowSource.lean#L137).

Direct project dependencies: [proofs/CariowBenchmark.lean](../../proofs/2609.11588/CariowBenchmark.lean), [specs/CariowSource.lean](CariowSource.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-34"></a>
### 34. NonrecursiveExtension

**Purpose:** Base-ring execution of the nonrecursive coefficient-algebra map.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:general-fusion` and the `B_n^S` step of Algorithm `alg:multiplication`.

The six families of nonrecursive products are expanded in a fixed finite-generator model. Every variable multiplication is in `R`, and each has separated first/second original coordinate operands. Decoding the result gives the exact map over `S`. No coordinates are chosen for input-dependent algebra elements.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/NonrecursiveExtension.lean](NonrecursiveExtension.lean).

Definitions and structures: [nonrecursiveExtensionProgram](NonrecursiveExtension.lean#L30).

Exact statement coverage: **2/2** aliases have proofs.

Statements: [NonrecursiveExtensionCorrect](NonrecursiveExtension.lean#L41), [NonrecursiveExtensionCounts](NonrecursiveExtension.lean#L51).

Proof locations: [proofs/NonrecursiveExtension.lean](../../proofs/2609.11588/NonrecursiveExtension.lean)

Direct project dependencies: [specs/NonrecursiveProgram.lean](NonrecursiveProgram.lean), [specs/SparseExtension.lean](SparseExtension.lean)

Direct dependents: [proofs/NonrecursiveExtension.lean](../../proofs/2609.11588/NonrecursiveExtension.lean), [specs/CoefficientFormula.lean](CoefficientFormula.lean), [specs/KernelStep.lean](KernelStep.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/NonrecursiveExtension.lean](../../proofs/2609.11588/NonrecursiveExtension.lean).

Verifies **2** exact specification aliases: [NonrecursiveExtensionCorrect](NonrecursiveExtension.lean#L41), [NonrecursiveExtensionCounts](NonrecursiveExtension.lean#L51).

Direct project dependencies: [proofs/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean), [proofs/SparseExtension.lean](../../proofs/2609.11588/SparseExtension.lean), [specs/NonrecursiveExtension.lean](NonrecursiveExtension.lean)

Direct dependents: [proofs/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean), [proofs/KernelStep.lean](../../proofs/2609.11588/KernelStep.lean), [proofs.lean](../../proofs.lean)

<a id="file-35"></a>
### 35. NonrecursiveOutputMatrix

**Purpose:** The prescribed six-product nonrecursive output matrix.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 8–10. The prescribed elementary products are the six families already indexed by `SharpBTerm κ`. In the standard tower, output `F_i` has coefficients `-1,+1` on families 0,1; `G_i` has coefficients `+1,-1` on families 2,3; and the scalar pairing difference has coefficients `+1,-1` on families 4,5. No elementary product contributes to any other real output. These explicit rows and signs instantiate the fusion output blocks independently of algebraic relations among products.

**Specification file:** [specs/2609.11588/NonrecursiveOutputMatrix.lean](NonrecursiveOutputMatrix.lean).

Definitions and structures: [sharpBOutputRow](NonrecursiveOutputMatrix.lean#L32), [sharpBOutputSign](NonrecursiveOutputMatrix.lean#L37), [sharpBIndependentOutput](NonrecursiveOutputMatrix.lean#L42).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [SharpBOutputSigns](NonrecursiveOutputMatrix.lean#L50), [SharpBOutputRowsSurjective](NonrecursiveOutputMatrix.lean#L55), [SharpBOutputMatrixCorrect](NonrecursiveOutputMatrix.lean#L61), [SharpBFusedOutputDimensions](NonrecursiveOutputMatrix.lean#L71), [SharpBFusedOutputNoZeroRowsColumns](NonrecursiveOutputMatrix.lean#L77), [SharpBFusedTransposeLowerBound](NonrecursiveOutputMatrix.lean#L85), [SharpBFactorSelectorsSurjective](NonrecursiveOutputMatrix.lean#L94), [SharpBFusedInputLowerBound](NonrecursiveOutputMatrix.lean#L100).

Proof locations: [proofs/NonrecursiveOutputMatrix.lean](../../proofs/2609.11588/NonrecursiveOutputMatrix.lean)

Direct project dependencies: [specs/SharpNonrecursive.lean](SharpNonrecursive.lean), [specs/Arithmetic/FusionOutputMatrix.lean](../Arithmetic/FusionOutputMatrix.lean)

Direct dependents: [proofs/NonrecursiveOutputMatrix.lean](../../proofs/2609.11588/NonrecursiveOutputMatrix.lean), [specs/NonrecursiveAdditionLowerBound.lean](NonrecursiveAdditionLowerBound.lean), [specs/NonrecursiveGraphLowerBound.lean](NonrecursiveGraphLowerBound.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/NonrecursiveOutputMatrix.lean](../../proofs/2609.11588/NonrecursiveOutputMatrix.lean).

Verifies **8** exact specification aliases: [SharpBOutputSigns](NonrecursiveOutputMatrix.lean#L50), [SharpBOutputRowsSurjective](NonrecursiveOutputMatrix.lean#L55), [SharpBOutputMatrixCorrect](NonrecursiveOutputMatrix.lean#L61), [SharpBFusedOutputDimensions](NonrecursiveOutputMatrix.lean#L71), [SharpBFusedOutputNoZeroRowsColumns](NonrecursiveOutputMatrix.lean#L77), [SharpBFusedTransposeLowerBound](NonrecursiveOutputMatrix.lean#L85), [SharpBFactorSelectorsSurjective](NonrecursiveOutputMatrix.lean#L94), [SharpBFusedInputLowerBound](NonrecursiveOutputMatrix.lean#L100).

Direct project dependencies: [proofs/Arithmetic/FineCounts.lean](../../proofs/Arithmetic/FineCounts.lean), [proofs/Arithmetic/FusionOutputMatrix.lean](../../proofs/Arithmetic/FusionOutputMatrix.lean), [specs/NonrecursiveOutputMatrix.lean](NonrecursiveOutputMatrix.lean)

Direct dependents: [proofs/NonrecursiveAdditionLowerBound.lean](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean), [proofs/NonrecursiveGraphLowerBound.lean](../../proofs/2609.11588/NonrecursiveGraphLowerBound.lean), [proofs.lean](../../proofs.lean)

<a id="file-36"></a>
### 36. PackedNonrecursive

**Purpose:** Nonunit tower coordinates for the sharp nonrecursive evaluator.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), `eq:imaginary-splitting`, `eq:nonrecursive-map`, and the arithmetic-count proof. The source's top level `j` is `n+1` here. Removing the lower unit coordinate gives `m=2^n-1` indices, and `(u,γ,s)` has `2m+1=2^(n+1)-1` coordinates.

Packing and unpacking are fixed linear coordinate maps. Unpacking sets the whole unit coordinate to zero. Under invertibility of two this is exactly the imaginary subspace, by the earlier `ImaginaryIff`. The decoder identity below proves that the actual sharp program is the source's nonrecursive map, rather than an unrelated split formula.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PackedNonrecursive.lean](PackedNonrecursive.lean).

Definitions and structures: [NonunitIndex](PackedNonrecursive.lean#L33), [sharpBFullIndex](PackedNonrecursive.lean#L37), [sharpBReadIndex](PackedNonrecursive.lean#L43), [packSharp](PackedNonrecursive.lean#L50), [unpackSharp](PackedNonrecursive.lean#L56), [packedNonrecursiveProgram](PackedNonrecursive.lean#L62).

Exact statement coverage: **15/15** aliases have proofs.

Statements: [NonunitIndexCard](PackedNonrecursive.lean#L69), [NonunitIndexNonempty](PackedNonrecursive.lean#L73), [PackedSharpIndexCard](PackedNonrecursive.lean#L76), [SharpBReadFullIndex](PackedNonrecursive.lean#L80), [PackUnpackSharp](PackedNonrecursive.lean#L84), [UnpackSharpCoordinates](PackedNonrecursive.lean#L89), [UnpackPackSharp](PackedNonrecursive.lean#L97), [ImaginaryUnpackPackSharp](PackedNonrecursive.lean#L102), [NonunitSum](PackedNonrecursive.lean#L107), [NonunitPairing](PackedNonrecursive.lean#L112), [PackedContraction](PackedNonrecursive.lean#L118), [PackedNonrecursiveBridge](PackedNonrecursive.lean#L124), [PackedNonrecursiveProgramCorrect](PackedNonrecursive.lean#L131), [PackedNonrecursiveProgramCounts](PackedNonrecursive.lean#L138), [NonrecursiveSourceEvaluation](PackedNonrecursive.lean#L150).

Proof locations: [proofs/PackedNonrecursive.lean](../../proofs/2609.11588/PackedNonrecursive.lean)

Direct project dependencies: [specs/SharpNonrecursive.lean](SharpNonrecursive.lean)

Direct dependents: [proofs/PackedNonrecursive.lean](../../proofs/2609.11588/PackedNonrecursive.lean), [specs/PackedCoordinates.lean](PackedCoordinates.lean), [specs/PackedFusion.lean](PackedFusion.lean), [specs/PackedReconstruction.lean](PackedReconstruction.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedNonrecursive.lean](../../proofs/2609.11588/PackedNonrecursive.lean).

Verifies **15** exact specification aliases: [NonunitIndexCard](PackedNonrecursive.lean#L69), [NonunitIndexNonempty](PackedNonrecursive.lean#L73), [PackedSharpIndexCard](PackedNonrecursive.lean#L76), [SharpBReadFullIndex](PackedNonrecursive.lean#L80), [PackUnpackSharp](PackedNonrecursive.lean#L84), [UnpackSharpCoordinates](PackedNonrecursive.lean#L89), [UnpackPackSharp](PackedNonrecursive.lean#L97), [ImaginaryUnpackPackSharp](PackedNonrecursive.lean#L102), [NonunitSum](PackedNonrecursive.lean#L107), [NonunitPairing](PackedNonrecursive.lean#L112), [PackedContraction](PackedNonrecursive.lean#L118), [PackedNonrecursiveBridge](PackedNonrecursive.lean#L124), [PackedNonrecursiveProgramCorrect](PackedNonrecursive.lean#L131), [PackedNonrecursiveProgramCounts](PackedNonrecursive.lean#L138), [NonrecursiveSourceEvaluation](PackedNonrecursive.lean#L150).

Direct project dependencies: [proofs/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean), [specs/PackedNonrecursive.lean](PackedNonrecursive.lean)

Direct dependents: [proofs/PackedCoordinates.lean](../../proofs/2609.11588/PackedCoordinates.lean), [proofs/PackedFusion.lean](../../proofs/2609.11588/PackedFusion.lean), [proofs/PackedReconstruction.lean](../../proofs/2609.11588/PackedReconstruction.lean), [proofs.lean](../../proofs.lean)

<a id="file-37"></a>
### 37. ProductProgram

**Purpose:** A concrete bilinear base-ring program for coefficient multiplication.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:coefficient-decomposition` and "Arithmetic in S" in Theorem `thm:arithmetic`.

The program computes the `d²` products `aᵢbⱼ` once, then calls the counted fixed matrix program to reconstruct all `d` output coordinates. The full matrix program, its initialization, frame, and constant pool are included. The representation section is only used on fixed generator products. Counts below concern this uniform implementation; they do not assert optimality of its additions or fixed multiplications.

**Supports source results through imports:** `thm:intro-main`, `eq:coefficient-decomposition`, `thm:arithmetic`.

**Specification file:** [specs/2609.11588/ProductProgram.lean](ProductProgram.lean).

Definitions and structures: [coefficientReconstructionProgram](ProductProgram.lean#L33), [CoefficientProductRegisters](ProductProgram.lean#L39), [coefficientTermInputs](ProductProgram.lean#L45), [coefficientTerms](ProductProgram.lean#L51), [coefficientReconstructionCall](ProductProgram.lean#L61), [coefficientProductSchedule](ProductProgram.lean#L68), [coefficientProductProgram](ProductProgram.lean#L76).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [CoefficientTermsCorrect](ProductProgram.lean#L86), [CoefficientTermsCounts](ProductProgram.lean#L93), [CoefficientReconstructionCallCorrect](ProductProgram.lean#L99), [CoefficientReconstructionCallCounts](ProductProgram.lean#L107), [CoefficientProductScheduleCorrect](ProductProgram.lean#L113), [CoefficientProductScheduleCounts](ProductProgram.lean#L120), [CoefficientProductScheduleSeparated](ProductProgram.lean#L126), [CoefficientProductProgramCorrect](ProductProgram.lean#L132).

Proof locations: [proofs/ProductProgram.lean](../../proofs/2609.11588/ProductProgram.lean)

Direct project dependencies: [specs/CoordinatePrograms.lean](CoordinatePrograms.lean), [specs/Arithmetic/Calls.lean](../Arithmetic/Calls.lean)

Direct dependents: [proofs/ProductProgram.lean](../../proofs/2609.11588/ProductProgram.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ProductProgram.lean](../../proofs/2609.11588/ProductProgram.lean).

Verifies **8** exact specification aliases: [CoefficientTermsCorrect](ProductProgram.lean#L86), [CoefficientTermsCounts](ProductProgram.lean#L93), [CoefficientReconstructionCallCorrect](ProductProgram.lean#L99), [CoefficientReconstructionCallCounts](ProductProgram.lean#L107), [CoefficientProductScheduleCorrect](ProductProgram.lean#L113), [CoefficientProductScheduleCounts](ProductProgram.lean#L120), [CoefficientProductScheduleSeparated](ProductProgram.lean#L126), [CoefficientProductProgramCorrect](ProductProgram.lean#L132).

Direct project dependencies: [proofs/CoordinatePrograms.lean](../../proofs/2609.11588/CoordinatePrograms.lean), [proofs/Arithmetic/Calls.lean](../../proofs/Arithmetic/Calls.lean), [specs/ProductProgram.lean](ProductProgram.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-38"></a>
### 38. RecursiveLinear

**Purpose:** Counted linear stages of the two-call recursion.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication`, the two operand preparations `u±ρs`, and the final recombination in Theorem `thm:two-call`. The program for one operand can be called on each input; changing `ρ` to `-ρ` supplies the second recursive call.

All programs execute in `R` on finite-generator coordinates. Their decoded results are the stated operations in `S`, and their exact `R`-linear transformations are bundled for separated-product composition.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/RecursiveLinear.lean](RecursiveLinear.lean).

Definitions and structures: [OperandEdge](RecursiveLinear.lean#L30), [operandRow](RecursiveLinear.lean#L33), [operandColumn](RecursiveLinear.lean#L36), [operandWeight](RecursiveLinear.lean#L39), [operandProgram](RecursiveLinear.lean#L43), [operandLinearMap](RecursiveLinear.lean#L48), [RecombinationInput](RecursiveLinear.lean#L55), [RecombinationEdge](RecursiveLinear.lean#L59), [recombinationRow](RecursiveLinear.lean#L63), [recombinationColumn](RecursiveLinear.lean#L68), [recombinationWeight](RecursiveLinear.lean#L73), [recombinationValue](RecursiveLinear.lean#L80), [recombinationProgram](RecursiveLinear.lean#L86), [recombinationLinearMap](RecursiveLinear.lean#L91).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [OperandExpansion](RecursiveLinear.lean#L99), [OperandProgramCorrect](RecursiveLinear.lean#L105), [OperandLinearMapDecode](RecursiveLinear.lean#L116), [RecombinationExpansion](RecursiveLinear.lean#L123), [RecombinationProgramCorrect](RecursiveLinear.lean#L131).

Proof locations: [proofs/RecursiveLinear.lean](../../proofs/2609.11588/RecursiveLinear.lean)

Direct project dependencies: [specs/NonrecursiveProgram.lean](NonrecursiveProgram.lean), [specs/SparseExtension.lean](SparseExtension.lean)

Direct dependents: [proofs/RecursiveLinear.lean](../../proofs/2609.11588/RecursiveLinear.lean), [specs/KernelStep.lean](KernelStep.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/RecursiveLinear.lean](../../proofs/2609.11588/RecursiveLinear.lean).

Verifies **5** exact specification aliases: [OperandExpansion](RecursiveLinear.lean#L99), [OperandProgramCorrect](RecursiveLinear.lean#L105), [OperandLinearMapDecode](RecursiveLinear.lean#L116), [RecombinationExpansion](RecursiveLinear.lean#L123), [RecombinationProgramCorrect](RecursiveLinear.lean#L131).

Direct project dependencies: [proofs/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean), [proofs/SparseExtension.lean](../../proofs/2609.11588/SparseExtension.lean), [specs/RecursiveLinear.lean](RecursiveLinear.lean)

Direct dependents: [proofs/KernelStep.lean](../../proofs/2609.11588/KernelStep.lean), [proofs.lean](../../proofs.lean)

<a id="file-39"></a>
### 39. StandardBFine

**Purpose:** The standard nonrecursive map in fine real arithmetic.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1 and the nonrecursive rows of Proposition 4.2. Standard doubling parameter `-1` and standard pairing weights `1` cost no fixed products in the fine convention. The existing actual sharp program already has exactly `6m` products and `4m-1` additions. This file checks its entire stored pool and proves the precise fine cost, retaining the initialized contraction child and storage.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardBFine.lean](StandardBFine.lean).

Definitions and structures: [standardBProgram](StandardBFine.lean#L31).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [SharpDotFreePool](StandardBFine.lean#L39), [SharpBFreePool](StandardBFine.lean#L45), [StandardBProgramCorrect](StandardBFine.lean#L52), [StandardBProgramCounts](StandardBFine.lean#L59), [StandardBProgramSeparated](StandardBFine.lean#L68).

Proof locations: [proofs/StandardBFine.lean](../../proofs/2609.11588/StandardBFine.lean)

Direct project dependencies: [specs/SharpNonrecursive.lean](SharpNonrecursive.lean), [specs/Arithmetic/FinePools.lean](../Arithmetic/FinePools.lean)

Direct dependents: [proofs/StandardBFine.lean](../../proofs/2609.11588/StandardBFine.lean), [specs/StandardBFusion.lean](StandardBFusion.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardBFine.lean](../../proofs/2609.11588/StandardBFine.lean).

Verifies **5** exact specification aliases: [SharpDotFreePool](StandardBFine.lean#L39), [SharpBFreePool](StandardBFine.lean#L45), [StandardBProgramCorrect](StandardBFine.lean#L52), [StandardBProgramCounts](StandardBFine.lean#L59), [StandardBProgramSeparated](StandardBFine.lean#L68).

Direct project dependencies: [proofs/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean), [proofs/Arithmetic/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [specs/StandardBFine.lean](StandardBFine.lean)

Direct dependents: [proofs/StandardBFusion.lean](../../proofs/2609.11588/StandardBFusion.lean), [proofs.lean](../../proofs.lean)

<a id="file-40"></a>
### 40. CoefficientFormula

**Purpose:** General coefficient formulas and fusion.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equations `eq:coefficient-decomposition` and `eq:general-fusion`. The fixed coefficient formula may use any number `β_S` of separate linear-form products. It is specified on all coordinate representatives, without assuming that the generating set of the coefficient algebra is free. The naive `d²` formula proves existence. The fusion statement below uses the chosen `β_S`, rather than replacing it by `d²`.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/CoefficientFormula.lean](CoefficientFormula.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [eq:coefficient-decomposition](../../sources/2609.11588/main.tex#L674): [CoefficientFormulaExists](CoefficientFormula.lean#L49), [DecodeCoefficientFormulaProduct](CoefficientFormula.lean#L54), [CoefficientFormulaBilinearRank](CoefficientFormula.lean#L61).
- [eq:general-fusion](../../sources/2609.11588/main.tex#L682): [CoefficientFormulaListFusion](CoefficientFormula.lean#L69), [NonrecursiveGeneralFusion](CoefficientFormula.lean#L79).

Definitions and structures: [CoefficientFormula](CoefficientFormula.lean#L31), [coefficientFormulaProduct](CoefficientFormula.lean#L40).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [CoefficientFormulaExists](CoefficientFormula.lean#L49), [DecodeCoefficientFormulaProduct](CoefficientFormula.lean#L54), [CoefficientFormulaBilinearRank](CoefficientFormula.lean#L61), [CoefficientFormulaListFusion](CoefficientFormula.lean#L69), [NonrecursiveGeneralFusion](CoefficientFormula.lean#L79), [ScalarCoefficientFormulaExists](CoefficientFormula.lean#L89), [QuadraticCoefficientFormulaExists](CoefficientFormula.lean#L97).

Proof locations: [proofs/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean)

Direct project dependencies: [specs/NonrecursiveExtension.lean](NonrecursiveExtension.lean), [specs/Arithmetic/Bilinear.lean](../Arithmetic/Bilinear.lean)

Direct dependents: [proofs/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean), [specs/CoefficientArithmetic.lean](CoefficientArithmetic.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [eq:coefficient-decomposition](../../sources/2609.11588/main.tex#L674): [CoefficientFormulaExists](CoefficientFormula.lean#L49), [DecodeCoefficientFormulaProduct](CoefficientFormula.lean#L54), [CoefficientFormulaBilinearRank](CoefficientFormula.lean#L61).
- [eq:general-fusion](../../sources/2609.11588/main.tex#L682): [CoefficientFormulaListFusion](CoefficientFormula.lean#L69), [NonrecursiveGeneralFusion](CoefficientFormula.lean#L79).

Verifies **7** exact specification aliases: [CoefficientFormulaExists](CoefficientFormula.lean#L49), [DecodeCoefficientFormulaProduct](CoefficientFormula.lean#L54), [CoefficientFormulaBilinearRank](CoefficientFormula.lean#L61), [CoefficientFormulaListFusion](CoefficientFormula.lean#L69), [NonrecursiveGeneralFusion](CoefficientFormula.lean#L79), [ScalarCoefficientFormulaExists](CoefficientFormula.lean#L89), [QuadraticCoefficientFormulaExists](CoefficientFormula.lean#L97).

Direct project dependencies: [proofs/Fields.lean](../../proofs/2609.11588/Fields.lean), [proofs/NonrecursiveExtension.lean](../../proofs/2609.11588/NonrecursiveExtension.lean), [proofs/Arithmetic/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [specs/CoefficientFormula.lean](CoefficientFormula.lean)

Direct dependents: [proofs/CoefficientArithmetic.lean](../../proofs/2609.11588/CoefficientArithmetic.lean), [proofs/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean), [proofs/LoopAlgebras/SharpCoefficients.lean](../../proofs/LoopAlgebras/SharpCoefficients.lean), [proofs/LoopAlgebras/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-41"></a>
### 41. KernelStep

**Purpose:** One complete counted step of the two-call kernel.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication`, Theorem `thm:two-call`, and the sequential frame reuse in Proposition `prop:workspace`.

Both recursive calls execute the same supplied child program in the same frame and share its constant pool. The plus result is saved before that frame is reused for the minus call. Operand preparation and final recombination are the verified base-ring linear programs; the nonrecursive term is the verified general-fusion program.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/KernelStep.lean](KernelStep.lean).

Definitions and structures: [CoefficientIndex](KernelStep.lean#L32), [KernelChildProgram](KernelStep.lean#L35), [CallRegisters](KernelStep.lean#L39), [CallPool](KernelStep.lean#L42), [KernelStepRegisters](KernelStep.lean#L46), [KernelStepPool](KernelStep.lean#L56), [kernelStepConstants](KernelStep.lean#L70), [kernelOperandRegister](KernelStep.lean#L78), [kernelSavedRegister](KernelStep.lean#L83), [kernelNonrecursiveFrame](KernelStep.lean#L88), [kernelPlusFrame](KernelStep.lean#L93), [kernelMinusFrame](KernelStep.lean#L98), [kernelChildFrame](KernelStep.lean#L103), [kernelRecombinationFrame](KernelStep.lean#L108), [kernelNonrecursiveCall](KernelStep.lean#L113), [kernelPlusCall](KernelStep.lean#L121), [kernelMinusCall](KernelStep.lean#L129), [kernelCopyOperand](KernelStep.lean#L137), [kernelPrepareOperands](KernelStep.lean#L148), [kernelOperandMap](KernelStep.lean#L158), [kernelRecursiveCall](KernelStep.lean#L163), [kernelSavePlus](KernelStep.lean#L171), [kernelRecombinationInputs](KernelStep.lean#L181), [kernelRecombinationCall](KernelStep.lean#L190), [kernelStepSchedule](KernelStep.lean#L199), [kernelStepProgram](KernelStep.lean#L211), [kernelStepData](KernelStep.lean#L220), [kernelStepResult](KernelStep.lean#L232), [kernelStepValue](KernelStep.lean#L239).

Exact statement coverage: **24/24** aliases have proofs.

Statements: [KernelCallPlacements](KernelStep.lean#L250), [KernelOperandCopyPlacement](KernelStep.lean#L270), [KernelSavePlacement](KernelStep.lean#L278), [KernelPreparationCallCorrect](KernelStep.lean#L286), [KernelCopyCorrect](KernelStep.lean#L297), [KernelSaveCorrect](KernelStep.lean#L308), [KernelCallCounts](KernelStep.lean#L318), [KernelCopyCounts](KernelStep.lean#L333), [KernelPrepareCounts](KernelStep.lean#L342), [KernelStepScheduleCounts](KernelStep.lean#L349), [KernelStepStorage](KernelStep.lean#L359), [KernelPreparationCallOutside](KernelStep.lean#L366), [KernelCopyOutside](KernelStep.lean#L377), [KernelSaveOutside](KernelStep.lean#L386), [KernelPrepareCorrect](KernelStep.lean#L397), [KernelPrepareOutside](KernelStep.lean#L408), [KernelRecursiveCallCorrect](KernelStep.lean#L419), [KernelNonrecursiveCallCorrect](KernelStep.lean#L429), [KernelRecombinationCallCorrect](KernelStep.lean#L439), [KernelStepScheduleCorrect](KernelStep.lean#L450), [KernelStepProgramCorrect](KernelStep.lean#L461), [KernelStepSeparated](KernelStep.lean#L471), [KernelStepDecodeResult](KernelStep.lean#L477), [KernelStepValueRecursion](KernelStep.lean#L490).

Proof locations: [proofs/KernelStep.lean](../../proofs/2609.11588/KernelStep.lean)

Direct project dependencies: [specs/NonrecursiveExtension.lean](NonrecursiveExtension.lean), [specs/RecursiveLinear.lean](RecursiveLinear.lean), [specs/Arithmetic/Separation.lean](../Arithmetic/Separation.lean)

Direct dependents: [proofs/KernelStep.lean](../../proofs/2609.11588/KernelStep.lean), [specs/KernelProgram.lean](KernelProgram.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/KernelStep.lean](../../proofs/2609.11588/KernelStep.lean).

Verifies **24** exact specification aliases: [KernelCallPlacements](KernelStep.lean#L250), [KernelOperandCopyPlacement](KernelStep.lean#L270), [KernelSavePlacement](KernelStep.lean#L278), [KernelPreparationCallCorrect](KernelStep.lean#L286), [KernelCopyCorrect](KernelStep.lean#L297), [KernelSaveCorrect](KernelStep.lean#L308), [KernelCallCounts](KernelStep.lean#L318), [KernelCopyCounts](KernelStep.lean#L333), [KernelPrepareCounts](KernelStep.lean#L342), [KernelStepScheduleCounts](KernelStep.lean#L349), [KernelStepStorage](KernelStep.lean#L359), [KernelPreparationCallOutside](KernelStep.lean#L366), [KernelCopyOutside](KernelStep.lean#L377), [KernelSaveOutside](KernelStep.lean#L386), [KernelPrepareCorrect](KernelStep.lean#L397), [KernelPrepareOutside](KernelStep.lean#L408), [KernelRecursiveCallCorrect](KernelStep.lean#L419), [KernelNonrecursiveCallCorrect](KernelStep.lean#L429), [KernelRecombinationCallCorrect](KernelStep.lean#L439), [KernelStepScheduleCorrect](KernelStep.lean#L450), [KernelStepProgramCorrect](KernelStep.lean#L461), [KernelStepSeparated](KernelStep.lean#L471), [KernelStepDecodeResult](KernelStep.lean#L477), [KernelStepValueRecursion](KernelStep.lean#L490).

Direct project dependencies: [proofs/NonrecursiveExtension.lean](../../proofs/2609.11588/NonrecursiveExtension.lean), [proofs/RecursiveLinear.lean](../../proofs/2609.11588/RecursiveLinear.lean), [proofs/Arithmetic/Separation.lean](../../proofs/Arithmetic/Separation.lean), [specs/KernelStep.lean](KernelStep.lean)

Direct dependents: [proofs/KernelProgram.lean](../../proofs/2609.11588/KernelProgram.lean), [proofs.lean](../../proofs.lean)

<a id="file-42"></a>
### 42. NonrecursiveGraphLowerBound

**Purpose:** Addition lower bounds with a graph output algorithm.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10. There are `6m` real products in each of three evaluations, hence `18m` independent product inputs to the complex reconstruction. The precise row/sign data already specified for that reconstruction meet the fusion hypotheses. These statements establish the output and total lower bounds for the cited transposition paper's graph model. The passage from arbitrary linear traces to that model remains separate.

**Specification file:** [specs/2609.11588/NonrecursiveGraphLowerBound.lean](NonrecursiveGraphLowerBound.lean).

Exact statement coverage: **2/2** aliases have proofs.

Statements: [SharpBGraphOutputAdditionLowerBound](NonrecursiveGraphLowerBound.lean#L34), [SharpBFusedGraphAdditionLowerBound](NonrecursiveGraphLowerBound.lean#L44).

Proof locations: [proofs/NonrecursiveGraphLowerBound.lean](../../proofs/2609.11588/NonrecursiveGraphLowerBound.lean)

Direct project dependencies: [specs/NonrecursiveOutputMatrix.lean](NonrecursiveOutputMatrix.lean), [specs/Arithmetic/FusionGraphLowerBound.lean](../Arithmetic/FusionGraphLowerBound.lean)

Direct dependents: [proofs/NonrecursiveGraphLowerBound.lean](../../proofs/2609.11588/NonrecursiveGraphLowerBound.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/NonrecursiveGraphLowerBound.lean](../../proofs/2609.11588/NonrecursiveGraphLowerBound.lean).

Verifies **2** exact specification aliases: [SharpBGraphOutputAdditionLowerBound](NonrecursiveGraphLowerBound.lean#L34), [SharpBFusedGraphAdditionLowerBound](NonrecursiveGraphLowerBound.lean#L44).

Direct project dependencies: [proofs/NonrecursiveOutputMatrix.lean](../../proofs/2609.11588/NonrecursiveOutputMatrix.lean), [proofs/Arithmetic/FusionGraphLowerBound.lean](../../proofs/Arithmetic/FusionGraphLowerBound.lean), [specs/NonrecursiveGraphLowerBound.lean](NonrecursiveGraphLowerBound.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-43"></a>
### 43. PackedCoordinates

**Purpose:** Nonunit coordinates across one recursive split.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:imaginary-splitting`, the standard-coordinate convention in Algorithm `alg:multiplication`, and Proposition `prop:workspace`. The recursive kernel stores only the `2^n-1` nonunit coordinates. Its doubled split `(u,γ,s)` is an equivalent fixed indexing of those same coordinates. The layout below records that equivalence with the exact source addresses, rather than choosing an arbitrary bijection of finite sets of the same cardinality.

All maps here select addresses or insert zeros. They introduce no base-ring arithmetic and do not choose variable coefficient representatives.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:imaginary-splitting`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PackedCoordinates.lean](PackedCoordinates.lean).

Definitions and structures: [PackedTowerLayout](PackedCoordinates.lean#L33), [restrictNonunit](PackedCoordinates.lean#L38), [insertNonunit](PackedCoordinates.lean#L43), [splitNonunit](PackedCoordinates.lean#L48), [joinNonunit](PackedCoordinates.lean#L54).

Exact statement coverage: **13/13** aliases have proofs.

Statements: [SharpBFullIndexNonzero](PackedCoordinates.lean#L61), [PackedTowerLayoutExists](PackedCoordinates.lean#L66), [RestrictInsertNonunit](PackedCoordinates.lean#L69), [InsertRestrictNonunit](PackedCoordinates.lean#L74), [InsertNonunitRealPart](PackedCoordinates.lean#L78), [InsertNonunitIsImaginary](PackedCoordinates.lean#L82), [ImaginaryInsertRestrict](PackedCoordinates.lean#L86), [SplitJoinNonunit](PackedCoordinates.lean#L90), [SplitRestrictNonunit](PackedCoordinates.lean#L96), [InsertJoinNonunit](PackedCoordinates.lean#L101), [UnpackSplitNonunit](PackedCoordinates.lean#L106), [UnpackSharpLeftNonunit](PackedCoordinates.lean#L111), [UnpackSharpRightImaginaryNonunit](PackedCoordinates.lean#L116).

Proof locations: [proofs/PackedCoordinates.lean](../../proofs/2609.11588/PackedCoordinates.lean)

Direct project dependencies: [specs/PackedNonrecursive.lean](PackedNonrecursive.lean)

Direct dependents: [proofs/PackedCoordinates.lean](../../proofs/2609.11588/PackedCoordinates.lean), [specs/CoordinateModules.lean](CoordinateModules.lean), [specs/OctonionCoordinates.lean](OctonionCoordinates.lean), [specs/PackedRecombination.lean](PackedRecombination.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedCoordinates.lean](../../proofs/2609.11588/PackedCoordinates.lean).

Verifies **13** exact specification aliases: [SharpBFullIndexNonzero](PackedCoordinates.lean#L61), [PackedTowerLayoutExists](PackedCoordinates.lean#L66), [RestrictInsertNonunit](PackedCoordinates.lean#L69), [InsertRestrictNonunit](PackedCoordinates.lean#L74), [InsertNonunitRealPart](PackedCoordinates.lean#L78), [InsertNonunitIsImaginary](PackedCoordinates.lean#L82), [ImaginaryInsertRestrict](PackedCoordinates.lean#L86), [SplitJoinNonunit](PackedCoordinates.lean#L90), [SplitRestrictNonunit](PackedCoordinates.lean#L96), [InsertJoinNonunit](PackedCoordinates.lean#L101), [UnpackSplitNonunit](PackedCoordinates.lean#L106), [UnpackSharpLeftNonunit](PackedCoordinates.lean#L111), [UnpackSharpRightImaginaryNonunit](PackedCoordinates.lean#L116).

Direct project dependencies: [proofs/PackedNonrecursive.lean](../../proofs/2609.11588/PackedNonrecursive.lean), [specs/PackedCoordinates.lean](PackedCoordinates.lean)

Direct dependents: [proofs/CoordinateModules.lean](../../proofs/2609.11588/CoordinateModules.lean), [proofs/OctonionCoordinates.lean](../../proofs/2609.11588/OctonionCoordinates.lean), [proofs/PackedRecombination.lean](../../proofs/2609.11588/PackedRecombination.lean), [proofs.lean](../../proofs.lean)

<a id="file-44"></a>
### 44. StandardBFusion

**Purpose:** The actual sharp nonrecursive complex evaluator.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), equation (2.2) and the attaining construction in Proposition 4.1. With `m = |κ|` and `q = 2m+1`, prepare the real parts, imaginary parts and their sums, execute three complete standard real `B` calls, and reconstruct the `q` complex results. The actual programs have `(M,A,E)=(18m,22m+2,0)` in the fine real convention.

This file states the evaluation and its exact cost. The source's separate lower-bound assertion about all minimal-product separated evaluations is not part of the evaluation assertion below.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardBFusion.lean](StandardBFusion.lean).

Definitions and structures: [StandardBComplexInput](StandardBFusion.lean#L34), [StandardBComplexOutput](StandardBFusion.lean#L37), [standardBComplexOperand](StandardBFusion.lean#L40), [standardBComplexMode](StandardBFusion.lean#L44), [standardBThreeRealValue](StandardBFusion.lean#L48), [standardBPreparedCalls](StandardBFusion.lean#L56), [standardComplexBProgram](StandardBFusion.lean#L63).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [StandardBComplexFusion](StandardBFusion.lean#L71), [StandardBPreparedCallsCorrect](StandardBFusion.lean#L79), [StandardBPreparedCallsCounts](StandardBFusion.lean#L84), [StandardComplexBProgramCorrect](StandardBFusion.lean#L93), [StandardComplexBProgramComplex](StandardBFusion.lean#L99), [StandardComplexBProgramCounts](StandardBFusion.lean#L109), [StandardComplexBProgramSeparated](StandardBFusion.lean#L118).

Proof locations: [proofs/StandardBFusion.lean](../../proofs/2609.11588/StandardBFusion.lean)

Direct project dependencies: [specs/StandardBFine.lean](StandardBFine.lean), [specs/Arithmetic/ComplexFusion.lean](../Arithmetic/ComplexFusion.lean)

Direct dependents: [proofs/StandardBFusion.lean](../../proofs/2609.11588/StandardBFusion.lean), [specs/NonrecursiveAdditionLowerBound.lean](NonrecursiveAdditionLowerBound.lean), [specs/StandardComplexLinear.lean](StandardComplexLinear.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardBFusion.lean](../../proofs/2609.11588/StandardBFusion.lean).

Verifies **7** exact specification aliases: [StandardBComplexFusion](StandardBFusion.lean#L71), [StandardBPreparedCallsCorrect](StandardBFusion.lean#L79), [StandardBPreparedCallsCounts](StandardBFusion.lean#L84), [StandardComplexBProgramCorrect](StandardBFusion.lean#L93), [StandardComplexBProgramComplex](StandardBFusion.lean#L99), [StandardComplexBProgramCounts](StandardBFusion.lean#L109), [StandardComplexBProgramSeparated](StandardBFusion.lean#L118).

Direct project dependencies: [proofs/StandardBFine.lean](../../proofs/2609.11588/StandardBFine.lean), [proofs/Arithmetic/ComplexFusion.lean](../../proofs/Arithmetic/ComplexFusion.lean), [specs/StandardBFusion.lean](StandardBFusion.lean)

Direct dependents: [proofs/NonrecursiveAdditionLowerBound.lean](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean), [proofs/StandardComplexLinear.lean](../../proofs/2609.11588/StandardComplexLinear.lean), [proofs.lean](../../proofs.lean)

<a id="file-45"></a>
### 45. CoefficientArithmetic

**Purpose:** Counted linear arithmetic for general coefficient fusion.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), "Arithmetic in S" and the input-form/output-reconstruction rows of Theorem `thm:arithmetic`. The fixed finite generator model need not be free. Every operation below is an actual base-ring program; fixed representations are used only for constants. Each row starts from its first term, attaining the source's `d-1` or `β_S-1` additions.

For a fixed element `c`, its matrix columns are the fixed coordinates of `cζ_i`. Precomputing those columns is allowed by the source's fixed data convention and gives counts no larger than its displayed `(0,d³-d,d³+d²)` bound. The entire matrix remains counted in storage.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/CoefficientArithmetic.lean](CoefficientArithmetic.lean).

Definitions and structures: [coefficientPivot](CoefficientArithmetic.lean#L35), [efficientCoefficientFixedProgram](CoefficientArithmetic.lean#L39), [efficientCoefficientProjectionProgram](CoefficientArithmetic.lean#L46), [coefficientFormsProgram](CoefficientArithmetic.lean#L53), [coefficientFormulaReconstructionProgram](CoefficientArithmetic.lean#L62), [coefficientScaleProgram](CoefficientArithmetic.lean#L69).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [CoefficientLinearFormCoordinates](CoefficientArithmetic.lean#L77), [EfficientCoefficientFixedCorrect](CoefficientArithmetic.lean#L83), [EfficientCoefficientFixedDecode](CoefficientArithmetic.lean#L92), [CoefficientFixedSourceBounds](CoefficientArithmetic.lean#L98), [EfficientCoefficientProjectionCorrect](CoefficientArithmetic.lean#L105), [EfficientCoefficientProjectionDecode](CoefficientArithmetic.lean#L114), [CoefficientFormsProgramCorrect](CoefficientArithmetic.lean#L120), [CoefficientReconstructionCorrect](CoefficientArithmetic.lean#L132), [CoefficientReconstructionDecode](CoefficientArithmetic.lean#L146), [CoefficientScaleProgramCorrect](CoefficientArithmetic.lean#L153), [CoefficientAdditionSourceCounts](CoefficientArithmetic.lean#L164).

Proof locations: [proofs/CoefficientArithmetic.lean](../../proofs/2609.11588/CoefficientArithmetic.lean)

Direct project dependencies: [specs/CoefficientFormula.lean](CoefficientFormula.lean), [specs/Arithmetic/EfficientMatrices.lean](../Arithmetic/EfficientMatrices.lean)

Direct dependents: [proofs/CoefficientArithmetic.lean](../../proofs/2609.11588/CoefficientArithmetic.lean), [specs/SharpFusion.lean](SharpFusion.lean), [specs/SharpOperands.lean](SharpOperands.lean), [specs/UnitCoordinates.lean](UnitCoordinates.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CoefficientArithmetic.lean](../../proofs/2609.11588/CoefficientArithmetic.lean).

Verifies **11** exact specification aliases: [CoefficientLinearFormCoordinates](CoefficientArithmetic.lean#L77), [EfficientCoefficientFixedCorrect](CoefficientArithmetic.lean#L83), [EfficientCoefficientFixedDecode](CoefficientArithmetic.lean#L92), [CoefficientFixedSourceBounds](CoefficientArithmetic.lean#L98), [EfficientCoefficientProjectionCorrect](CoefficientArithmetic.lean#L105), [EfficientCoefficientProjectionDecode](CoefficientArithmetic.lean#L114), [CoefficientFormsProgramCorrect](CoefficientArithmetic.lean#L120), [CoefficientReconstructionCorrect](CoefficientArithmetic.lean#L132), [CoefficientReconstructionDecode](CoefficientArithmetic.lean#L146), [CoefficientScaleProgramCorrect](CoefficientArithmetic.lean#L153), [CoefficientAdditionSourceCounts](CoefficientArithmetic.lean#L164).

Direct project dependencies: [proofs/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean), [proofs/Arithmetic/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean), [specs/CoefficientArithmetic.lean](CoefficientArithmetic.lean)

Direct dependents: [proofs/SharpFusion.lean](../../proofs/2609.11588/SharpFusion.lean), [proofs/SharpOperands.lean](../../proofs/2609.11588/SharpOperands.lean), [proofs/UnitCoordinates.lean](../../proofs/2609.11588/UnitCoordinates.lean), [proofs.lean](../../proofs.lean)

<a id="file-46"></a>
### 46. CoordinateModules

**Purpose:** The standard free modules and their imaginary coordinates.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 2, the assertions that `A_n` is free of rank `2^n` and `A_n=R⊕V_n` with `V_n` free of rank `2^n-1`; also the standard-basis convention in [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Section 2.

The full basis consists of coordinate unit vectors. The imaginary coordinate submodule is the kernel of the unit coordinate; under invertibility of two it is exactly the source's `conjugate x=-x` space. Its basis and coordinate equivalence use the already specified nonunit read/insert maps, so the structural ranks refer to the actual program coordinates. Basis existence is stated for every coefficient ring; numerical `finrank` assertions assume a nontrivial ring.

**Specification file:** [specs/2609.11588/CoordinateModules.lean](CoordinateModules.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Free coordinate modules, imaginary basis and their dimensions](../../sources/2609.11588/main.tex#L295): [CoordinateModuleFree](CoordinateModules.lean#L82), [CoordinateModuleFinrank](CoordinateModules.lean#L128), [ImaginaryCoordinateBasis](CoordinateModules.lean#L117), [ImaginaryCoordinateModuleFree](CoordinateModules.lean#L123), [ImaginaryCoordinateModuleFinrank](CoordinateModules.lean#L133), [ScalarImaginaryModuleEquiv](CoordinateModules.lean#L108).
- [eq:imaginary-splitting](../../sources/2609.11588/main.tex#L430): [ScalarImaginaryModuleEquiv](CoordinateModules.lean#L108).

Exact cited-source witnesses in this file:

- [Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20): [CoordinateModuleBasisApply](CoordinateModules.lean#L66), [CoordinateModuleBasisCard](CoordinateModules.lean#L70), [CoordinateModuleFree](CoordinateModules.lean#L82).

Definitions and structures: [coordinateModuleBasis](CoordinateModules.lean#L37), [imaginaryCoordinateSubmodule](CoordinateModules.lean#L42), [readImaginaryCoordinates](CoordinateModules.lean#L49), [insertImaginaryCoordinates](CoordinateModules.lean#L55).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [CoordinateModuleBasisApply](CoordinateModules.lean#L66), [CoordinateModuleBasisCard](CoordinateModules.lean#L70), [CoordinateModuleUnitBasis](CoordinateModules.lean#L73), [CoordinateModuleLoopBasis](CoordinateModules.lean#L78), [CoordinateModuleFree](CoordinateModules.lean#L82), [ImaginaryCoordinateSubmoduleIff](CoordinateModules.lean#L86), [ImaginaryCoordinatesReadInsert](CoordinateModules.lean#L91), [ImaginaryCoordinatesInsertRead](CoordinateModules.lean#L96), [ImaginaryCoordinatesEquiv](CoordinateModules.lean#L101), [ScalarImaginaryModuleEquiv](CoordinateModules.lean#L108), [ImaginaryCoordinateBasis](CoordinateModules.lean#L117), [ImaginaryCoordinateModuleFree](CoordinateModules.lean#L123), [CoordinateModuleFinrank](CoordinateModules.lean#L128), [ImaginaryCoordinateModuleFinrank](CoordinateModules.lean#L133).

Proof locations: [proofs/CoordinateModules.lean](../../proofs/2609.11588/CoordinateModules.lean)

Direct project dependencies: [specs/PackedCoordinates.lean](PackedCoordinates.lean), [specs/LoopAlgebras/Decomposition.lean](../LoopAlgebras/Decomposition.lean)

Direct dependents: [proofs/CoordinateModules.lean](../../proofs/2609.11588/CoordinateModules.lean), [specs/BrownHopkins.lean](BrownHopkins.lean), [specs/ScalarExtension.lean](ScalarExtension.lean), [specs/LoopAlgebras/Tensor.lean](../LoopAlgebras/Tensor.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/CoordinateModules.lean](../../proofs/2609.11588/CoordinateModules.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Free coordinate modules, imaginary basis and their dimensions](../../sources/2609.11588/main.tex#L295): [CoordinateModuleFree](CoordinateModules.lean#L82), [CoordinateModuleFinrank](CoordinateModules.lean#L128), [ImaginaryCoordinateBasis](CoordinateModules.lean#L117), [ImaginaryCoordinateModuleFree](CoordinateModules.lean#L123), [ImaginaryCoordinateModuleFinrank](CoordinateModules.lean#L133), [ScalarImaginaryModuleEquiv](CoordinateModules.lean#L108).
- [eq:imaginary-splitting](../../sources/2609.11588/main.tex#L430): [ScalarImaginaryModuleEquiv](CoordinateModules.lean#L108).

Exact cited-source witnesses in this file:

- [Section 6, equations (6.1)–(6.4)](../../sources/literature/McCrimmon1985/paper.pdf#page=20): [CoordinateModuleBasisApply](CoordinateModules.lean#L66), [CoordinateModuleBasisCard](CoordinateModules.lean#L70), [CoordinateModuleFree](CoordinateModules.lean#L82).

Verifies **14** exact specification aliases: [CoordinateModuleBasisApply](CoordinateModules.lean#L66), [CoordinateModuleBasisCard](CoordinateModules.lean#L70), [CoordinateModuleUnitBasis](CoordinateModules.lean#L73), [CoordinateModuleLoopBasis](CoordinateModules.lean#L78), [CoordinateModuleFree](CoordinateModules.lean#L82), [ImaginaryCoordinateSubmoduleIff](CoordinateModules.lean#L86), [ImaginaryCoordinatesReadInsert](CoordinateModules.lean#L91), [ImaginaryCoordinatesInsertRead](CoordinateModules.lean#L96), [ImaginaryCoordinatesEquiv](CoordinateModules.lean#L101), [ScalarImaginaryModuleEquiv](CoordinateModules.lean#L108), [ImaginaryCoordinateBasis](CoordinateModules.lean#L117), [ImaginaryCoordinateModuleFree](CoordinateModules.lean#L123), [CoordinateModuleFinrank](CoordinateModules.lean#L128), [ImaginaryCoordinateModuleFinrank](CoordinateModules.lean#L133).

Direct project dependencies: [proofs/PackedCoordinates.lean](../../proofs/2609.11588/PackedCoordinates.lean), [proofs/LoopAlgebras/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [specs/CoordinateModules.lean](CoordinateModules.lean)

Direct dependents: [proofs/BrownHopkins.lean](../../proofs/2609.11588/BrownHopkins.lean), [proofs/ScalarExtension.lean](../../proofs/2609.11588/ScalarExtension.lean), [proofs/LoopAlgebras/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean), [proofs.lean](../../proofs.lean)

<a id="file-47"></a>
### 47. KernelProgram

**Purpose:** The complete recursive kernel as a base-ring program.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication`, the time recurrence in Section 4, and Proposition `prop:workspace`.

The family below expands every recursive call to a finite instruction list over the original ring `R`. At each positive step the two calls share one child frame and one child coefficient pool. Coefficients of the fixed finite `R`-algebra `S` use a generating set, without requiring a free module or unique representatives. The constants in the bounds are uniform, deliberately larger than the source's optimized counts.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/KernelProgram.lean](KernelProgram.lean).

Definitions and structures: [kernelZeroProgram](KernelProgram.lean#L31), [kernelProgram](KernelProgram.lean#L38), [kernelTimeConstant](KernelProgram.lean#L48), [kernelStorageConstant](KernelProgram.lean#L53).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [KernelZeroProgramCorrect](KernelProgram.lean#L60), [KernelZeroProgramDecode](KernelProgram.lean#L68), [KernelProgramCorrect](KernelProgram.lean#L76), [KernelProgramSeparated](KernelProgram.lean#L87), [KernelProgramVariableProducts](KernelProgram.lean#L95), [KernelProgramResources](KernelProgram.lean#L104).

Proof locations: [proofs/KernelProgram.lean](../../proofs/2609.11588/KernelProgram.lean)

Direct project dependencies: [specs/KernelStep.lean](KernelStep.lean)

Direct dependents: [proofs/KernelProgram.lean](../../proofs/2609.11588/KernelProgram.lean), [specs/RootArithmetic.lean](RootArithmetic.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/KernelProgram.lean](../../proofs/2609.11588/KernelProgram.lean).

Verifies **6** exact specification aliases: [KernelZeroProgramCorrect](KernelProgram.lean#L60), [KernelZeroProgramDecode](KernelProgram.lean#L68), [KernelProgramCorrect](KernelProgram.lean#L76), [KernelProgramSeparated](KernelProgram.lean#L87), [KernelProgramVariableProducts](KernelProgram.lean#L95), [KernelProgramResources](KernelProgram.lean#L104).

Direct project dependencies: [proofs/KernelStep.lean](../../proofs/2609.11588/KernelStep.lean), [specs/KernelProgram.lean](KernelProgram.lean)

Direct dependents: [proofs/RootArithmetic.lean](../../proofs/2609.11588/RootArithmetic.lean), [proofs.lean](../../proofs.lean)

<a id="file-48"></a>
### 48. NonrecursiveAdditionLowerBound

**Purpose:** The unrestricted addition lower bound in Proposition 4.1.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 8–10. Put `m=|κ|` and `q=2m+1`. The two input programs must produce all prescribed factor sums. The output program receives the `18m` elementary product values as independent inputs and computes the literal fusion matrix. Every such input/output trace is allowed arbitrary reuse, copying and free fixed real scaling. The total minimum is `22m+2`, attained by the already verified actual evaluation. No graph-realization assumption remains in these statements.

**Specification file:** [specs/2609.11588/NonrecursiveAdditionLowerBound.lean](NonrecursiveAdditionLowerBound.lean).

Exact cited-source witnesses in this file:

- [Proposition 4.1](../../sources/literature/FastCD2026/paper.pdf#page=8): [FastCDProposition41](NonrecursiveAdditionLowerBound.lean#L81), [SharpBFusedAdditionLowerBound](NonrecursiveAdditionLowerBound.lean#L55), [SharpBFusedOutputAdditionMinimum](NonrecursiveAdditionLowerBound.lean#L48), [SharpBPrescribedAdditionOptimal](NonrecursiveAdditionLowerBound.lean#L72), [SharpBFusedIndependentMatrix](NonrecursiveAdditionLowerBound.lean#L38).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [SharpBFusedIndependentMatrix](NonrecursiveAdditionLowerBound.lean#L38), [SharpBFusedOutputAdditionMinimum](NonrecursiveAdditionLowerBound.lean#L48), [SharpBFusedAdditionLowerBound](NonrecursiveAdditionLowerBound.lean#L55), [SharpBPrescribedAdditionOptimal](NonrecursiveAdditionLowerBound.lean#L72), [FastCDProposition41](NonrecursiveAdditionLowerBound.lean#L81).

Proof locations: [proofs/NonrecursiveAdditionLowerBound.lean](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean)

Direct project dependencies: [specs/NonrecursiveOutputMatrix.lean](NonrecursiveOutputMatrix.lean), [specs/StandardBFusion.lean](StandardBFusion.lean), [specs/Arithmetic/FusionAdditionMinimum.lean](../Arithmetic/FusionAdditionMinimum.lean), [specs/Arithmetic/FusionOutputEvaluation.lean](../Arithmetic/FusionOutputEvaluation.lean)

Direct dependents: [proofs/NonrecursiveAdditionLowerBound.lean](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/NonrecursiveAdditionLowerBound.lean](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean).

Exact cited-source witnesses in this file:

- [Proposition 4.1](../../sources/literature/FastCD2026/paper.pdf#page=8): [FastCDProposition41](NonrecursiveAdditionLowerBound.lean#L81), [SharpBFusedAdditionLowerBound](NonrecursiveAdditionLowerBound.lean#L55), [SharpBFusedOutputAdditionMinimum](NonrecursiveAdditionLowerBound.lean#L48), [SharpBPrescribedAdditionOptimal](NonrecursiveAdditionLowerBound.lean#L72), [SharpBFusedIndependentMatrix](NonrecursiveAdditionLowerBound.lean#L38).

Verifies **5** exact specification aliases: [SharpBFusedIndependentMatrix](NonrecursiveAdditionLowerBound.lean#L38), [SharpBFusedOutputAdditionMinimum](NonrecursiveAdditionLowerBound.lean#L48), [SharpBFusedAdditionLowerBound](NonrecursiveAdditionLowerBound.lean#L55), [SharpBPrescribedAdditionOptimal](NonrecursiveAdditionLowerBound.lean#L72), [FastCDProposition41](NonrecursiveAdditionLowerBound.lean#L81).

Direct project dependencies: [proofs/NonrecursiveOutputMatrix.lean](../../proofs/2609.11588/NonrecursiveOutputMatrix.lean), [proofs/StandardBFusion.lean](../../proofs/2609.11588/StandardBFusion.lean), [proofs/Arithmetic/FusionAdditionMinimum.lean](../../proofs/Arithmetic/FusionAdditionMinimum.lean), [proofs/Arithmetic/FusionOutputEvaluation.lean](../../proofs/Arithmetic/FusionOutputEvaluation.lean), [specs/NonrecursiveAdditionLowerBound.lean](NonrecursiveAdditionLowerBound.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-49"></a>
### 49. OctonionCoordinates

**Purpose:** The source octonion order in exact recursive tower coordinates.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1 and the octonion base case in Proposition 4.2. The seven source coordinates are `e₁,e₂,e₃,e₄,e₅,e₆,e₇` in the recursively concatenated basis. Their literal bit addresses are recorded below. The equivalence must have those addresses; cardinality alone does not identify an octonion multiplication table.

The actual wrapper executes the complete 243-operation program, initializes its full frame, and copies its outputs to the matching nonunit tower addresses. These operations preserve all fine counts.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/OctonionCoordinates.lean](OctonionCoordinates.lean).

Definitions and structures: [octonionSourceAddress](OctonionCoordinates.lean#L34), [OctonionCoordinateLayout](OctonionCoordinates.lean#L40), [octonionCoordinatesProgram](OctonionCoordinates.lean#L46).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [OctonionSourceAddressNonzero](OctonionCoordinates.lean#L54), [OctonionCoordinateLayoutExists](OctonionCoordinates.lean#L58), [OctonionCoordinatesRead](OctonionCoordinates.lean#L62), [OctonionCoordinatesInsert](OctonionCoordinates.lean#L67), [OctonionCoordinatesProgramCorrect](OctonionCoordinates.lean#L72), [OctonionCoordinatesProgramAlternating](OctonionCoordinates.lean#L79), [OctonionCoordinatesProgramCounts](OctonionCoordinates.lean#L89).

Proof locations: [proofs/OctonionCoordinates.lean](../../proofs/2609.11588/OctonionCoordinates.lean)

Direct project dependencies: [specs/OctonionLeafProgram.lean](OctonionLeafProgram.lean), [specs/PackedCoordinates.lean](PackedCoordinates.lean), [specs/Arithmetic/FinePorts.lean](../Arithmetic/FinePorts.lean)

Direct dependents: [proofs/OctonionCoordinates.lean](../../proofs/2609.11588/OctonionCoordinates.lean), [specs/OctonionSeparation.lean](OctonionSeparation.lean), [specs/StandardComplexKernel.lean](StandardComplexKernel.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/OctonionCoordinates.lean](../../proofs/2609.11588/OctonionCoordinates.lean).

Verifies **7** exact specification aliases: [OctonionSourceAddressNonzero](OctonionCoordinates.lean#L54), [OctonionCoordinateLayoutExists](OctonionCoordinates.lean#L58), [OctonionCoordinatesRead](OctonionCoordinates.lean#L62), [OctonionCoordinatesInsert](OctonionCoordinates.lean#L67), [OctonionCoordinatesProgramCorrect](OctonionCoordinates.lean#L72), [OctonionCoordinatesProgramAlternating](OctonionCoordinates.lean#L79), [OctonionCoordinatesProgramCounts](OctonionCoordinates.lean#L89).

Direct project dependencies: [proofs/OctonionLeafProgram.lean](../../proofs/2609.11588/OctonionLeafProgram.lean), [proofs/PackedCoordinates.lean](../../proofs/2609.11588/PackedCoordinates.lean), [proofs/Arithmetic/FinePorts.lean](../../proofs/Arithmetic/FinePorts.lean), [specs/OctonionCoordinates.lean](OctonionCoordinates.lean)

Direct dependents: [proofs/OctonionSeparation.lean](../../proofs/2609.11588/OctonionSeparation.lean), [proofs/StandardComplexKernel.lean](../../proofs/2609.11588/StandardComplexKernel.lean), [proofs.lean](../../proofs.lean)

<a id="file-50"></a>
### 50. BrownHopkins

**Purpose:** Matrix coordinates and the Brown–Hopkins trace convention.

Source: Hopkins's contribution to the 1992 Oberwolfach report on Jordan algebras, printed/PDF pages 7–8, preserved in [sources/literature/Hopkins1992Oberwolfach/paper.pdf](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf). Page 8 displays the product on J(S,B), then describes iteration with the commutator and the bilinear form −(1/2) trace(xy). This supplies a primary source for the comparison in [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), introduction and Remark `rem:brown--hopkins`.

The matrix entries are stored as ((a,b),(α,β)): diagonal scalars first, then the upper and lower off-diagonal vectors. Those vectors use the actual nonunit coordinates of V_n. The matrix product includes the source's factors −2 and +2. For comparison with the standard complex Cayley–Dickson tower, its S product is explicitly normalized as (1/2) ×_n = (1/4) of the coordinate commutator.

This file compares explicit coordinate and trace formulas. The precise 1995 Lemmas 3.17, 4.4 and Theorem 4.6 require their separate source review.

**Specification file:** [specs/2609.11588/BrownHopkins.lean](BrownHopkins.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [rem:brown--hopkins](../../sources/2609.11588/main.tex#L482): [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86), [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93), [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99), [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106), [BrownHopkinsTraceZero](BrownHopkins.lean#L111), [ProductRealPartImaginary](BrownHopkins.lean#L116), [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121), [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127), [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136), [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143).

Exact cited-source witnesses in this file:

- [Hopkins abstract, displayed matrix product](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf#page=8): [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93), [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99), [ProductRealPartImaginary](BrownHopkins.lean#L116), [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136), [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143).
- [Hopkins abstract, final iteration convention](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf#page=8): [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86), [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106), [BrownHopkinsTraceZero](BrownHopkins.lean#L111), [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121), [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127).

Definitions and structures: [BrownHopkinsMatrix](BrownHopkins.lean#L36), [brownHopkinsForm](BrownHopkins.lean#L41), [brownHopkinsVectorProduct](BrownHopkins.lean#L46), [brownHopkinsMultiply](BrownHopkins.lean#L52), [brownHopkinsTrace](BrownHopkins.lean#L61), [brownHopkinsUnit](BrownHopkins.lean#L64), [brownHopkinsCoordinates](BrownHopkins.lean#L68), [brownHopkinsInverse](BrownHopkins.lean#L76).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86), [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93), [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99), [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106), [BrownHopkinsTraceZero](BrownHopkins.lean#L111), [ProductRealPartImaginary](BrownHopkins.lean#L116), [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121), [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127), [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136), [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143).

Proof locations: [proofs/BrownHopkins.lean](../../proofs/2609.11588/BrownHopkins.lean)

Direct project dependencies: [specs/CoordinateModules.lean](CoordinateModules.lean)

Direct dependents: [proofs/BrownHopkins.lean](../../proofs/2609.11588/BrownHopkins.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/BrownHopkins.lean](../../proofs/2609.11588/BrownHopkins.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [rem:brown--hopkins](../../sources/2609.11588/main.tex#L482): [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86), [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93), [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99), [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106), [BrownHopkinsTraceZero](BrownHopkins.lean#L111), [ProductRealPartImaginary](BrownHopkins.lean#L116), [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121), [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127), [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136), [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143).

Exact cited-source witnesses in this file:

- [Hopkins abstract, displayed matrix product](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf#page=8): [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93), [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99), [ProductRealPartImaginary](BrownHopkins.lean#L116), [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136), [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143).
- [Hopkins abstract, final iteration convention](../../sources/literature/Hopkins1992Oberwolfach/paper.pdf#page=8): [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86), [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106), [BrownHopkinsTraceZero](BrownHopkins.lean#L111), [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121), [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127).

Verifies **10** exact specification aliases: [BrownHopkinsVectorNormalization](BrownHopkins.lean#L86), [BrownHopkinsCoordinatesInverse](BrownHopkins.lean#L93), [BrownHopkinsCoordinatesEquivalence](BrownHopkins.lean#L99), [BrownHopkinsTraceCoordinates](BrownHopkins.lean#L106), [BrownHopkinsTraceZero](BrownHopkins.lean#L111), [ProductRealPartImaginary](BrownHopkins.lean#L116), [BrownHopkinsTraceProductCoordinates](BrownHopkins.lean#L121), [BrownHopkinsImaginaryTraceForm](BrownHopkins.lean#L127), [BrownHopkinsMatrixMultiplication](BrownHopkins.lean#L136), [BrownHopkinsAlgebraEquivalence](BrownHopkins.lean#L143).

Direct project dependencies: [proofs/CoordinateModules.lean](../../proofs/2609.11588/CoordinateModules.lean), [specs/BrownHopkins.lean](BrownHopkins.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-51"></a>
### 51. OctonionSeparation

**Purpose:** Separate real factors in the actual octonion evaluation.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), proof of Corollary 4.3, the bilinear property of the Proposition 3.1 leaf. All source input maps and fusion sums act on one original operand at a time. The actual cross-stage products pair one prepared coordinate from each operand, and every later row is linear. These statements certify the prefixes of the emitted programs, including their initialized frames and final address selection.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/OctonionSeparation.lean](OctonionSeparation.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionLeafProgramSeparated](OctonionSeparation.lean#L49).

Definitions and structures: [OctonionPreparedOne](OctonionSeparation.lean#L28).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [OctonionPreparedLinear](OctonionSeparation.lean#L34), [OctonionCrossCodeSeparated](OctonionSeparation.lean#L41), [OctonionCrossProgramSeparated](OctonionSeparation.lean#L45), [OctonionLeafProgramSeparated](OctonionSeparation.lean#L49), [OctonionCoordinatesProgramSeparated](OctonionSeparation.lean#L53).

Proof locations: [proofs/OctonionSeparation.lean](../../proofs/2609.11588/OctonionSeparation.lean)

Direct project dependencies: [specs/OctonionCoordinates.lean](OctonionCoordinates.lean), [specs/Arithmetic/BilinearOperations.lean](../Arithmetic/BilinearOperations.lean)

Direct dependents: [proofs/OctonionSeparation.lean](../../proofs/2609.11588/OctonionSeparation.lean), [specs/StandardBenchmarkRank.lean](StandardBenchmarkRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/OctonionSeparation.lean](../../proofs/2609.11588/OctonionSeparation.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionLeafProgramSeparated](OctonionSeparation.lean#L49).

Verifies **5** exact specification aliases: [OctonionPreparedLinear](OctonionSeparation.lean#L34), [OctonionCrossCodeSeparated](OctonionSeparation.lean#L41), [OctonionCrossProgramSeparated](OctonionSeparation.lean#L45), [OctonionLeafProgramSeparated](OctonionSeparation.lean#L49), [OctonionCoordinatesProgramSeparated](OctonionSeparation.lean#L53).

Direct project dependencies: [proofs/OctonionCoordinates.lean](../../proofs/2609.11588/OctonionCoordinates.lean), [specs/OctonionSeparation.lean](OctonionSeparation.lean)

Direct dependents: [proofs/StandardBenchmarkRank.lean](../../proofs/2609.11588/StandardBenchmarkRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-52"></a>
### 52. RootArithmetic

**Purpose:** Linear-size arithmetic around the recursive root.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the full-product reconstruction in Algorithm `alg:multiplication`, Section 3.1's inclusion and recovery, and Proposition `prop:scalar--imaginary`.

These are actual base-ring programs for the three remaining stages: the scalar and mixed terms, inclusion of the two imaginary operands, and recovery plus addition. Their uniform counts include zero-weight terms and do not assert the source's sharper optimized counts.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/RootArithmetic.lean](RootArithmetic.lean).

Definitions and structures: [rootResidual](RootArithmetic.lean#L30), [RootTerm](RootArithmetic.lean#L36), [rootRow](RootArithmetic.lean#L39), [rootLeft](RootArithmetic.lean#L43), [rootRight](RootArithmetic.lean#L47), [rootWeight](RootArithmetic.lean#L52), [rootResidualSparse](RootArithmetic.lean#L59), [rootResidualProgram](RootArithmetic.lean#L66), [imaginaryInclusionWeight](RootArithmetic.lean#L72), [imaginaryInclusionMap](RootArithmetic.lean#L76), [imaginaryInclusionProgram](RootArithmetic.lean#L82), [rootRecoveryRow](RootArithmetic.lean#L88), [rootRecoveryWeight](RootArithmetic.lean#L94), [rootRecoveryProgram](RootArithmetic.lean#L100).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [RootResidualSparseCorrect](RootArithmetic.lean#L108), [RootResidualProgramCorrect](RootArithmetic.lean#L113), [ImaginaryInclusionMapApply](RootArithmetic.lean#L123), [ImaginaryInclusionDecode](RootArithmetic.lean#L129), [ImaginaryInclusionProgramCorrect](RootArithmetic.lean#L136), [RootRecoveryProgramCorrect](RootArithmetic.lean#L145).

Proof locations: [proofs/RootArithmetic.lean](../../proofs/2609.11588/RootArithmetic.lean)

Direct project dependencies: [specs/KernelProgram.lean](KernelProgram.lean)

Direct dependents: [proofs/RootArithmetic.lean](../../proofs/2609.11588/RootArithmetic.lean), [specs/RootProgram.lean](RootProgram.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/RootArithmetic.lean](../../proofs/2609.11588/RootArithmetic.lean).

Verifies **6** exact specification aliases: [RootResidualSparseCorrect](RootArithmetic.lean#L108), [RootResidualProgramCorrect](RootArithmetic.lean#L113), [ImaginaryInclusionMapApply](RootArithmetic.lean#L123), [ImaginaryInclusionDecode](RootArithmetic.lean#L129), [ImaginaryInclusionProgramCorrect](RootArithmetic.lean#L136), [RootRecoveryProgramCorrect](RootArithmetic.lean#L145).

Direct project dependencies: [proofs/KernelProgram.lean](../../proofs/2609.11588/KernelProgram.lean), [specs/RootArithmetic.lean](RootArithmetic.lean)

Direct dependents: [proofs/RootProgram.lean](../../proofs/2609.11588/RootProgram.lean), [proofs.lean](../../proofs.lean)

<a id="file-53"></a>
### 53. ScalarExtension

**Purpose:** The source tensor products in actual program coordinates.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 3.1, the definitions `A_n^S=A_n⊗_R S`, `V_n^S=V_n⊗_R S`, their standard coordinates, the coefficient-linear involution, and coefficient recovery by π.

This file uses Mathlib's actual tensor product. On a pure tensor `a⊗s`, the coordinate identification is `s * algebraMap(a_i)`. Mathlib's S-linear base change puts S first; the paper-order map uses the canonical factor exchange and is recorded as R-linear. Its compatibility with the natural right S action is explicit. The finite index set supplies the equivalence; S need not be finite over R for these structural identifications.

**Specification file:** [specs/2609.11588/ScalarExtension.lean](ScalarExtension.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Actual tensor scalar extension and its coordinate multiplication, involution, pairing and alternation](../../sources/2609.11588/main.tex#L515): [ScalarExtensionPureTensors](ScalarExtension.lean#L59), [ScalarExtensionInverseBasis](ScalarExtension.lean#L66), [ScalarExtensionInclusion](ScalarExtension.lean#L72), [ScalarExtensionRightScalars](ScalarExtension.lean#L79), [ScalarExtensionRecovery](ScalarExtension.lean#L87), [ScalarExtensionBilinear](ScalarExtension.lean#L96), [ScalarExtensionMultiplication](ScalarExtension.lean#L115), [ScalarExtensionConjugation](ScalarExtension.lean#L130), [ScalarExtensionAlternating](ScalarExtension.lean#L140), [ScalarExtensionPairing](ScalarExtension.lean#L155), [ImaginaryScalarExtensionEquivalence](ScalarExtension.lean#L172), [ScalarExtensionImaginaryRange](ScalarExtension.lean#L183).

Definitions and structures: [scalarExtensionLeftCoordinates](ScalarExtension.lean#L35), [scalarExtensionCoordinates](ScalarExtension.lean#L42), [scalarExtensionRightScalar](ScalarExtension.lean#L49).

Exact statement coverage: **12/12** aliases have proofs.

Statements: [ScalarExtensionPureTensors](ScalarExtension.lean#L59), [ScalarExtensionInverseBasis](ScalarExtension.lean#L66), [ScalarExtensionInclusion](ScalarExtension.lean#L72), [ScalarExtensionRightScalars](ScalarExtension.lean#L79), [ScalarExtensionRecovery](ScalarExtension.lean#L87), [ScalarExtensionBilinear](ScalarExtension.lean#L96), [ScalarExtensionMultiplication](ScalarExtension.lean#L115), [ScalarExtensionConjugation](ScalarExtension.lean#L130), [ScalarExtensionAlternating](ScalarExtension.lean#L140), [ScalarExtensionPairing](ScalarExtension.lean#L155), [ImaginaryScalarExtensionEquivalence](ScalarExtension.lean#L172), [ScalarExtensionImaginaryRange](ScalarExtension.lean#L183).

Proof locations: [proofs/ScalarExtension.lean](../../proofs/2609.11588/ScalarExtension.lean)

Direct project dependencies: [specs/Coefficients.lean](Coefficients.lean), [specs/CoordinateModules.lean](CoordinateModules.lean)

Direct dependents: [proofs/ScalarExtension.lean](../../proofs/2609.11588/ScalarExtension.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ScalarExtension.lean](../../proofs/2609.11588/ScalarExtension.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Actual tensor scalar extension and its coordinate multiplication, involution, pairing and alternation](../../sources/2609.11588/main.tex#L515): [ScalarExtensionPureTensors](ScalarExtension.lean#L59), [ScalarExtensionInverseBasis](ScalarExtension.lean#L66), [ScalarExtensionInclusion](ScalarExtension.lean#L72), [ScalarExtensionRightScalars](ScalarExtension.lean#L79), [ScalarExtensionRecovery](ScalarExtension.lean#L87), [ScalarExtensionBilinear](ScalarExtension.lean#L96), [ScalarExtensionMultiplication](ScalarExtension.lean#L115), [ScalarExtensionConjugation](ScalarExtension.lean#L130), [ScalarExtensionAlternating](ScalarExtension.lean#L140), [ScalarExtensionPairing](ScalarExtension.lean#L155), [ImaginaryScalarExtensionEquivalence](ScalarExtension.lean#L172), [ScalarExtensionImaginaryRange](ScalarExtension.lean#L183).

Verifies **12** exact specification aliases: [ScalarExtensionPureTensors](ScalarExtension.lean#L59), [ScalarExtensionInverseBasis](ScalarExtension.lean#L66), [ScalarExtensionInclusion](ScalarExtension.lean#L72), [ScalarExtensionRightScalars](ScalarExtension.lean#L79), [ScalarExtensionRecovery](ScalarExtension.lean#L87), [ScalarExtensionBilinear](ScalarExtension.lean#L96), [ScalarExtensionMultiplication](ScalarExtension.lean#L115), [ScalarExtensionConjugation](ScalarExtension.lean#L130), [ScalarExtensionAlternating](ScalarExtension.lean#L140), [ScalarExtensionPairing](ScalarExtension.lean#L155), [ImaginaryScalarExtensionEquivalence](ScalarExtension.lean#L172), [ScalarExtensionImaginaryRange](ScalarExtension.lean#L183).

Direct project dependencies: [proofs/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean), [proofs/CoordinateModules.lean](../../proofs/2609.11588/CoordinateModules.lean), [specs/ScalarExtension.lean](ScalarExtension.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-54"></a>
### 54. SharpFusion

**Purpose:** The actual chosen-formula evaluator of the nonrecursive map.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:general-fusion`, and the first three rows of the work-per-call table in the proof of Theorem `thm:arithmetic`. Write `m = card κ`, `q = 2m+1`, `d` for the number of coefficient generators, and `β` for the chosen formula length. These definitions emit the input forms, the `β` base-ring calls, and the fixed reconstruction, in that order.

Each stage is a complete initialized program call. The middle stage reuses one child frame and constant pool. All three outer frames, their saved outputs, and their pools are included in storage. No uniqueness of coefficient representatives is assumed.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpFusion.lean](SharpFusion.lean).

Definitions and structures: [sharpFusionForms](SharpFusion.lean#L36), [sharpFusionPreparation](SharpFusion.lean#L42), [sharpFusionReconstruction](SharpFusion.lean#L49), [SharpFusionRegisters](SharpFusion.lean#L56), [SharpFusionPool](SharpFusion.lean#L64), [sharpFusionPreparationFrame](SharpFusion.lean#L76), [sharpFusionCallsFrame](SharpFusion.lean#L82), [sharpFusionReconstructionFrame](SharpFusion.lean#L88), [sharpFusionConstants](SharpFusion.lean#L94), [sharpFusionPreparationInputs](SharpFusion.lean#L101), [sharpFusionCallsInputs](SharpFusion.lean#L109), [sharpFusionReconstructionInputs](SharpFusion.lean#L117), [sharpFusionPreparationCall](SharpFusion.lean#L124), [sharpFusionCallsCall](SharpFusion.lean#L132), [sharpFusionReconstructionCall](SharpFusion.lean#L140), [sharpFusionSchedule](SharpFusion.lean#L148), [sharpFusionProgramWith](SharpFusion.lean#L156), [sharpFusionPrepared](SharpFusion.lean#L165), [sharpFusionResults](SharpFusion.lean#L171), [sharpFusionResult](SharpFusion.lean#L177), [sharpFusionLeftMap](SharpFusion.lean#L184), [sharpFusionRightMap](SharpFusion.lean#L189), [sharpFusionProgram](SharpFusion.lean#L194).

Exact statement coverage: **13/13** aliases have proofs.

Statements: [SharpBIndexCard](SharpFusion.lean#L203), [SharpBGeneralFusion](SharpFusion.lean#L208), [SharpFusionPlacements](SharpFusion.lean#L217), [SharpFusionScheduleCorrect](SharpFusion.lean#L225), [SharpFusionProgramWithCorrect](SharpFusion.lean#L235), [SharpFusionCallCounts](SharpFusion.lean#L243), [SharpFusionProgramWithCounts](SharpFusion.lean#L263), [SharpFusionProgramWithStorage](SharpFusion.lean#L276), [SharpFusionPreparedLinear](SharpFusion.lean#L286), [SharpFusionProgramWithSeparated](SharpFusion.lean#L299), [SharpFusionProgramCorrect](SharpFusion.lean#L306), [SharpFusionProgramResources](SharpFusion.lean#L315), [SharpFusionProgramStorageBound](SharpFusion.lean#L334).

Proof locations: [proofs/SharpFusion.lean](../../proofs/2609.11588/SharpFusion.lean)

Direct project dependencies: [specs/CoefficientArithmetic.lean](CoefficientArithmetic.lean), [specs/SharpNonrecursive.lean](SharpNonrecursive.lean), [specs/Arithmetic/BatchedCalls.lean](../Arithmetic/BatchedCalls.lean)

Direct dependents: [proofs/SharpFusion.lean](../../proofs/2609.11588/SharpFusion.lean), [specs/PackedFusion.lean](PackedFusion.lean), [specs/SharpKernelStep.lean](SharpKernelStep.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpFusion.lean](../../proofs/2609.11588/SharpFusion.lean).

Verifies **13** exact specification aliases: [SharpBIndexCard](SharpFusion.lean#L203), [SharpBGeneralFusion](SharpFusion.lean#L208), [SharpFusionPlacements](SharpFusion.lean#L217), [SharpFusionScheduleCorrect](SharpFusion.lean#L225), [SharpFusionProgramWithCorrect](SharpFusion.lean#L235), [SharpFusionCallCounts](SharpFusion.lean#L243), [SharpFusionProgramWithCounts](SharpFusion.lean#L263), [SharpFusionProgramWithStorage](SharpFusion.lean#L276), [SharpFusionPreparedLinear](SharpFusion.lean#L286), [SharpFusionProgramWithSeparated](SharpFusion.lean#L299), [SharpFusionProgramCorrect](SharpFusion.lean#L306), [SharpFusionProgramResources](SharpFusion.lean#L315), [SharpFusionProgramStorageBound](SharpFusion.lean#L334).

Direct project dependencies: [proofs/CoefficientArithmetic.lean](../../proofs/2609.11588/CoefficientArithmetic.lean), [proofs/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean), [proofs/Arithmetic/BatchedCalls.lean](../../proofs/Arithmetic/BatchedCalls.lean), [specs/SharpFusion.lean](SharpFusion.lean)

Direct dependents: [proofs/PackedFusion.lean](../../proofs/2609.11588/PackedFusion.lean), [proofs/SharpKernelStep.lean](../../proofs/2609.11588/SharpKernelStep.lean), [proofs.lean](../../proofs.lean)

<a id="file-55"></a>
### 55. SharpOperands

**Purpose:** Sharing fixed-root products between the two operand signs.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:zpm` and "Work per call" in the proof of Theorem `thm:arithmetic`. The source forms `ρs` and `ρt` once, then obtains both signs `u±ρs` and `v±ρt` by four length-`m` coefficient additions.

The fixed multiplications use their precomputed matrices, as permitted by the paper's fixed-data convention. The matrix implementation has stronger counts than the paper's table bound. It uses arbitrary finite generators, without treating the representation section as a linear map on variable inputs.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpOperands.lean](SharpOperands.lean).

Definitions and structures: [SharpOperandScaleIndex](SharpOperands.lean#L33), [SharpOperandOutput](SharpOperands.lean#L37), [sharpOperandScaleRead](SharpOperands.lean#L41), [sharpOperandScaleMatrix](SharpOperands.lean#L46), [sharpOperandScaleProgram](SharpOperands.lean#L51), [sharpOperandScaleMap](SharpOperands.lean#L56), [sharpOperandMap](SharpOperands.lean#L62), [SharpOperandRegisters](SharpOperands.lean#L73), [sharpOperandFinalInputs](SharpOperands.lean#L78), [sharpOperandFinalRow](SharpOperands.lean#L85), [sharpOperandScaleCall](SharpOperands.lean#L91), [sharpOperandFinal](SharpOperands.lean#L97), [sharpOperandSchedule](SharpOperands.lean#L103), [sharpOperandProgram](SharpOperands.lean#L109).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [SharpOperandScaleCorrect](SharpOperands.lean#L120), [SharpOperandScaleValue](SharpOperands.lean#L131), [SharpOperandPlacements](SharpOperands.lean#L138), [SharpOperandFinalCounts](SharpOperands.lean#L147), [SharpOperandScheduleCorrect](SharpOperands.lean#L154), [SharpOperandProgramCorrect](SharpOperands.lean#L162), [SharpOperandProgramDecode](SharpOperands.lean#L167), [SharpOperandProgramResources](SharpOperands.lean#L177), [SharpOperandProgramSourceBounds](SharpOperands.lean#L189).

Proof locations: [proofs/SharpOperands.lean](../../proofs/2609.11588/SharpOperands.lean)

Direct project dependencies: [specs/CoefficientArithmetic.lean](CoefficientArithmetic.lean), [specs/SharpNonrecursive.lean](SharpNonrecursive.lean)

Direct dependents: [proofs/SharpOperands.lean](../../proofs/2609.11588/SharpOperands.lean), [specs/SharpOneOperands.lean](SharpOneOperands.lean), [specs/SharpRecombination.lean](SharpRecombination.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpOperands.lean](../../proofs/2609.11588/SharpOperands.lean).

Verifies **9** exact specification aliases: [SharpOperandScaleCorrect](SharpOperands.lean#L120), [SharpOperandScaleValue](SharpOperands.lean#L131), [SharpOperandPlacements](SharpOperands.lean#L138), [SharpOperandFinalCounts](SharpOperands.lean#L147), [SharpOperandScheduleCorrect](SharpOperands.lean#L154), [SharpOperandProgramCorrect](SharpOperands.lean#L162), [SharpOperandProgramDecode](SharpOperands.lean#L167), [SharpOperandProgramResources](SharpOperands.lean#L177), [SharpOperandProgramSourceBounds](SharpOperands.lean#L189).

Direct project dependencies: [proofs/CoefficientArithmetic.lean](../../proofs/2609.11588/CoefficientArithmetic.lean), [specs/SharpOperands.lean](SharpOperands.lean)

Direct dependents: [proofs/SharpOneOperands.lean](../../proofs/2609.11588/SharpOneOperands.lean), [proofs/SharpRecombination.lean](../../proofs/2609.11588/SharpRecombination.lean), [proofs.lean](../../proofs.lean)

<a id="file-56"></a>
### 56. UnitCoordinates

**Purpose:** The source's unit-generator inclusion without arithmetic.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the choice `ζ₁=1,ζ₂,…,ζ_d` in Section 3.1, Algorithm `alg:multiplication` at the base-ring root, and the root-count proof of Theorem `thm:arithmetic`. A base-ring coefficient `r` is represented by one copy in the unit-generator coordinate and zeros elsewhere. This uses no charged arithmetic. It does not invoke the model's possibly nonlinear choice of representatives on a variable input.

The actual output-inclusion wrapper executes its base-ring child and copies its result into these coordinates. Its original child, all initialized frames, and every fixed zero are counted in storage.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `cor:one-call`, `eq:nonrecursive-map`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/UnitCoordinates.lean](UnitCoordinates.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Fixed finite coefficient representations containing the unit](../../sources/2609.11588/main.tex#L527): [UnitCoefficientModelExists](UnitCoordinates.lean#L70).

Definitions and structures: [CoefficientUnit](UnitCoordinates.lean#L35), [unitCoordinates](UnitCoordinates.lean#L40), [unitArrayMap](UnitCoordinates.lean#L44), [unitArrayProgram](UnitCoordinates.lean#L49), [unitBinaryArrayProgram](UnitCoordinates.lean#L55), [unitLiftProgram](UnitCoordinates.lean#L62).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [UnitCoefficientModelExists](UnitCoordinates.lean#L70), [UnitCoordinatesDecode](UnitCoordinates.lean#L74), [UnitCoordinatesRead](UnitCoordinates.lean#L79), [UnitArrayMapCoordinates](UnitCoordinates.lean#L83), [UnitArrayProgramCorrect](UnitCoordinates.lean#L88), [UnitBinaryArrayProgramCorrect](UnitCoordinates.lean#L98), [UnitArrayProgramDecode](UnitCoordinates.lean#L108), [UnitLiftProgramCorrect](UnitCoordinates.lean#L113), [UnitLiftProgramDecode](UnitCoordinates.lean#L120), [UnitLiftProgramCounts](UnitCoordinates.lean#L128), [UnitLiftProgramSeparated](UnitCoordinates.lean#L138).

Proof locations: [proofs/UnitCoordinates.lean](../../proofs/2609.11588/UnitCoordinates.lean)

Direct project dependencies: [specs/CoefficientArithmetic.lean](CoefficientArithmetic.lean), [specs/Arithmetic/Composition.lean](../Arithmetic/Composition.lean)

Direct dependents: [proofs/UnitCoordinates.lean](../../proofs/2609.11588/UnitCoordinates.lean), [specs/SharpOneOperands.lean](SharpOneOperands.lean), [specs/SharpRootProjection.lean](SharpRootProjection.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/UnitCoordinates.lean](../../proofs/2609.11588/UnitCoordinates.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Fixed finite coefficient representations containing the unit](../../sources/2609.11588/main.tex#L527): [UnitCoefficientModelExists](UnitCoordinates.lean#L70).

Verifies **11** exact specification aliases: [UnitCoefficientModelExists](UnitCoordinates.lean#L70), [UnitCoordinatesDecode](UnitCoordinates.lean#L74), [UnitCoordinatesRead](UnitCoordinates.lean#L79), [UnitArrayMapCoordinates](UnitCoordinates.lean#L83), [UnitArrayProgramCorrect](UnitCoordinates.lean#L88), [UnitBinaryArrayProgramCorrect](UnitCoordinates.lean#L98), [UnitArrayProgramDecode](UnitCoordinates.lean#L108), [UnitLiftProgramCorrect](UnitCoordinates.lean#L113), [UnitLiftProgramDecode](UnitCoordinates.lean#L120), [UnitLiftProgramCounts](UnitCoordinates.lean#L128), [UnitLiftProgramSeparated](UnitCoordinates.lean#L138).

Direct project dependencies: [proofs/CoefficientArithmetic.lean](../../proofs/2609.11588/CoefficientArithmetic.lean), [proofs/Arithmetic/Composition.lean](../../proofs/Arithmetic/Composition.lean), [specs/UnitCoordinates.lean](UnitCoordinates.lean)

Direct dependents: [proofs/SharpOneOperands.lean](../../proofs/2609.11588/SharpOneOperands.lean), [proofs/SharpRootProjection.lean](../../proofs/2609.11588/SharpRootProjection.lean), [proofs.lean](../../proofs.lean)

<a id="file-57"></a>
### 57. PackedFusion

**Purpose:** Chosen-formula fusion on the tower's nonunit coordinates.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:general-fusion` and the first three rows of the work-per-call table in Theorem `thm:arithmetic`. The source's level is `j=n+1`, with `m=2^n-1` and `q=2m+1`. The maps below only select coordinates or insert zeros; they do not choose representatives of variable values. The program specializes the proved sharp fusion schedule, using the actual lower pairing weights of the source tower.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PackedFusion.lean](PackedFusion.lean).

Definitions and structures: [packCoefficientSharp](PackedFusion.lean#L40), [unpackCoefficientSharp](PackedFusion.lean#L47), [packedFusionProgram](PackedFusion.lean#L56).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [DecodePackCoefficientSharp](PackedFusion.lean#L66), [DecodeUnpackCoefficientSharp](PackedFusion.lean#L72), [PackUnpackCoefficientSharp](PackedFusion.lean#L78), [ImaginaryCoefficientSharp](PackedFusion.lean#L84), [PackedFusionProgramCorrect](PackedFusion.lean#L91), [PackedFusionProgramResources](PackedFusion.lean#L101), [CoefficientNonrecursiveSourceEvaluation](PackedFusion.lean#L117).

Proof locations: [proofs/PackedFusion.lean](../../proofs/2609.11588/PackedFusion.lean)

Direct project dependencies: [specs/PackedNonrecursive.lean](PackedNonrecursive.lean), [specs/SharpFusion.lean](SharpFusion.lean)

Direct dependents: [proofs/PackedFusion.lean](../../proofs/2609.11588/PackedFusion.lean), [specs/ArithmeticBounds.lean](ArithmeticBounds.lean), [specs/PackedRecombination.lean](PackedRecombination.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedFusion.lean](../../proofs/2609.11588/PackedFusion.lean).

Verifies **7** exact specification aliases: [DecodePackCoefficientSharp](PackedFusion.lean#L66), [DecodeUnpackCoefficientSharp](PackedFusion.lean#L72), [PackUnpackCoefficientSharp](PackedFusion.lean#L78), [ImaginaryCoefficientSharp](PackedFusion.lean#L84), [PackedFusionProgramCorrect](PackedFusion.lean#L91), [PackedFusionProgramResources](PackedFusion.lean#L101), [CoefficientNonrecursiveSourceEvaluation](PackedFusion.lean#L117).

Direct project dependencies: [proofs/PackedNonrecursive.lean](../../proofs/2609.11588/PackedNonrecursive.lean), [proofs/SharpFusion.lean](../../proofs/2609.11588/SharpFusion.lean), [specs/PackedFusion.lean](PackedFusion.lean)

Direct dependents: [proofs/ArithmeticBounds.lean](../../proofs/2609.11588/ArithmeticBounds.lean), [proofs/PackedRecombination.lean](../../proofs/2609.11588/PackedRecombination.lean), [proofs.lean](../../proofs.lean)

<a id="file-58"></a>
### 58. RootProgram

**Purpose:** The full base-ring multiplication program.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication`, Proposition `prop:correctness`, Theorem `thm:intro-main`, and the auxiliary-storage convention of Proposition `prop:workspace`.

The root includes the imaginary operands, calls the actual expanded kernel, evaluates the scalar and mixed terms over `R`, and applies the fixed recovery form. Each stage is a counted arithmetic program; the kernel is not treated as a unit-cost oracle. The construction deliberately uses uniform rather than optimized constants.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:coefficient-decomposition`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `cor:quasilinear`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/RootProgram.lean](RootProgram.lean).

Definitions and structures: [RootRegisters](RootProgram.lean#L32), [RootPool](RootProgram.lean#L40), [rootConstants](RootProgram.lean#L51), [rootPreparationFrame](RootProgram.lean#L58), [rootKernelFrame](RootProgram.lean#L63), [rootResidualFrame](RootProgram.lean#L68), [rootRecoveryFrame](RootProgram.lean#L73), [rootKernelInputs](RootProgram.lean#L78), [rootRecoveryInputs](RootProgram.lean#L85), [rootPreparationCall](RootProgram.lean#L93), [rootKernelCall](RootProgram.lean#L100), [rootResidualCall](RootProgram.lean#L107), [rootRecoveryCall](RootProgram.lean#L114), [rootSchedule](RootProgram.lean#L121), [rootProgram](RootProgram.lean#L128), [rootData](RootProgram.lean#L136), [rootResult](RootProgram.lean#L143), [multiplicationProgram](RootProgram.lean#L149).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [RootCallPlacements](RootProgram.lean#L158), [RootCallCounts](RootProgram.lean#L169), [RootScheduleCounts](RootProgram.lean#L182), [RootProgramStorage](RootProgram.lean#L189), [RootScheduleCorrect](RootProgram.lean#L196), [RootProgramCorrect](RootProgram.lean#L204), [RootProgramSeparated](RootProgram.lean#L212), [MultiplicationProgramCorrect](RootProgram.lean#L218), [MultiplicationProgramResources](RootProgram.lean#L226).

Proof locations: [proofs/RootProgram.lean](../../proofs/2609.11588/RootProgram.lean)

Direct project dependencies: [specs/Main.lean](Main.lean), [specs/RootArithmetic.lean](RootArithmetic.lean)

Direct dependents: [proofs/RootProgram.lean](../../proofs/2609.11588/RootProgram.lean), [specs/Bilinear.lean](Bilinear.lean), [specs/BoundedCoefficients/QuadraticModel.lean](../BoundedCoefficients/QuadraticModel.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/RootProgram.lean](../../proofs/2609.11588/RootProgram.lean).

Verifies **9** exact specification aliases: [RootCallPlacements](RootProgram.lean#L158), [RootCallCounts](RootProgram.lean#L169), [RootScheduleCounts](RootProgram.lean#L182), [RootProgramStorage](RootProgram.lean#L189), [RootScheduleCorrect](RootProgram.lean#L196), [RootProgramCorrect](RootProgram.lean#L204), [RootProgramSeparated](RootProgram.lean#L212), [MultiplicationProgramCorrect](RootProgram.lean#L218), [MultiplicationProgramResources](RootProgram.lean#L226).

Direct project dependencies: [proofs/RootArithmetic.lean](../../proofs/2609.11588/RootArithmetic.lean), [specs/RootProgram.lean](RootProgram.lean)

Direct dependents: [proofs/Main.lean](../../proofs/2609.11588/Main.lean), [proofs/BoundedCoefficients/QuadraticModel.lean](../../proofs/BoundedCoefficients/QuadraticModel.lean), [proofs.lean](../../proofs.lean)

<a id="file-59"></a>
### 59. SharpOneOperands

**Purpose:** Direct preparation of the one-call root's two plus operands.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `cor:one-call`, the one-call branch of `AltR_n` in Algorithm `alg:multiplication`, and the final paragraph of the proof of Theorem `thm:arithmetic`. The original root coefficients lie in `R`. Each prepared coefficient is `u_i·1+s_i·ρ` or `v_i·1+t_i·ρ`, so a two-column fixed matrix over `R` prepares just the two plus arrays. No minus array is formed. Only the fixed element `ρ` is passed through the chosen section; all variable representatives are computed by actual arithmetic.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpOneOperands.lean](SharpOneOperands.lean).

Definitions and structures: [sharpOneOperandRead](SharpOneOperands.lean#L31), [sharpOneOperandMatrix](SharpOneOperands.lean#L37), [sharpOneOperandVectorMap](SharpOneOperands.lean#L42), [sharpOneOperandProgram](SharpOneOperands.lean#L50).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [SharpOneOperandVectorCoordinates](SharpOneOperands.lean#L58), [SharpOneOperandVectorDecode](SharpOneOperands.lean#L65), [SharpOneOperandProgramCorrect](SharpOneOperands.lean#L72), [SharpOneOperandProgramDecode](SharpOneOperands.lean#L80), [SharpOneOperandProgramResources](SharpOneOperands.lean#L89), [SharpOneOperandSourceBounds](SharpOneOperands.lean#L99).

Proof locations: [proofs/SharpOneOperands.lean](../../proofs/2609.11588/SharpOneOperands.lean)

Direct project dependencies: [specs/SharpOperands.lean](SharpOperands.lean), [specs/UnitCoordinates.lean](UnitCoordinates.lean)

Direct dependents: [proofs/SharpOneOperands.lean](../../proofs/2609.11588/SharpOneOperands.lean), [specs/SharpOneRoot.lean](SharpOneRoot.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpOneOperands.lean](../../proofs/2609.11588/SharpOneOperands.lean).

Verifies **6** exact specification aliases: [SharpOneOperandVectorCoordinates](SharpOneOperands.lean#L58), [SharpOneOperandVectorDecode](SharpOneOperands.lean#L65), [SharpOneOperandProgramCorrect](SharpOneOperands.lean#L72), [SharpOneOperandProgramDecode](SharpOneOperands.lean#L80), [SharpOneOperandProgramResources](SharpOneOperands.lean#L89), [SharpOneOperandSourceBounds](SharpOneOperands.lean#L99).

Direct project dependencies: [proofs/SharpOperands.lean](../../proofs/2609.11588/SharpOperands.lean), [proofs/UnitCoordinates.lean](../../proofs/2609.11588/UnitCoordinates.lean), [specs/SharpOneOperands.lean](SharpOneOperands.lean)

Direct dependents: [proofs/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean), [proofs.lean](../../proofs.lean)

<a id="file-60"></a>
### 60. SharpRecombination

**Purpose:** Sharp linear recombination of the two recursive results.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:two-call-formula` and the last three rows of the work-per-call table in Theorem `thm:arithmetic`. The inputs are the represented nonrecursive result `(F,λ,G)` and the two nonunit recursive result vectors `Z₊,Z₋`, each of length `m=card κ` over `S`.

The emitted stages form `Z₊±Z₋`, halve the sum over `R`, multiply the difference by fixed `c=(2ρ)⁻¹` in `S`, and combine with `F,G`. The scalar `λ` is copied freely. Fixed multiplication uses its precomputed matrix and hence meets the source's table with stronger counts. All constants, result arrays and the complete initialized matrix-child frame are counted in auxiliary storage.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpRecombination.lean](SharpRecombination.lean).

Definitions and structures: [SharpRecombinationInput](SharpRecombination.lean#L34), [SharpRecombinationPairs](SharpRecombination.lean#L39), [sharpRecombinationScaleProgram](SharpRecombination.lean#L43), [sharpRecombinationScaleMap](SharpRecombination.lean#L49), [sharpRecombinationDifferenceMap](SharpRecombination.lean#L54), [sharpRecombinationMap](SharpRecombination.lean#L61), [SharpRecombinationRegisters](SharpRecombination.lean#L73), [SharpRecombinationPool](SharpRecombination.lean#L80), [sharpRecombinationPairFrame](SharpRecombination.lean#L88), [sharpRecombinationHalfFrame](SharpRecombination.lean#L92), [sharpRecombinationScaleFrame](SharpRecombination.lean#L96), [sharpRecombinationFinalFrame](SharpRecombination.lean#L101), [sharpRecombinationConstants](SharpRecombination.lean#L105), [sharpRecombinationPairInputs](SharpRecombination.lean#L110), [sharpRecombinationPairRow](SharpRecombination.lean#L115), [sharpRecombinationHalfInputs](SharpRecombination.lean#L122), [sharpRecombinationScaleInputs](SharpRecombination.lean#L127), [sharpRecombinationFinalInputs](SharpRecombination.lean#L133), [sharpRecombinationFinalRow](SharpRecombination.lean#L142), [sharpRecombinationPairs](SharpRecombination.lean#L151), [sharpRecombinationHalf](SharpRecombination.lean#L158), [sharpRecombinationScaleCall](SharpRecombination.lean#L165), [sharpRecombinationFinal](SharpRecombination.lean#L172), [sharpRecombinationSchedule](SharpRecombination.lean#L179), [sharpRecombinationValue](SharpRecombination.lean#L187), [sharpRecombinationProgram](SharpRecombination.lean#L193).

Exact statement coverage: **15/15** aliases have proofs.

Statements: [SharpRecombinationScaleCorrect](SharpRecombination.lean#L203), [SharpRecombinationScaleValue](SharpRecombination.lean#L213), [SharpRecombinationPlacements](SharpRecombination.lean#L219), [SharpRecombinationPairsCorrect](SharpRecombination.lean#L226), [SharpRecombinationHalfCorrect](SharpRecombination.lean#L235), [SharpRecombinationFinalCorrect](SharpRecombination.lean#L241), [SharpRecombinationArrayCounts](SharpRecombination.lean#L251), [SharpRecombinationMapValues](SharpRecombination.lean#L263), [SharpRecombinationScheduleCorrect](SharpRecombination.lean#L273), [SharpRecombinationScheduleCounts](SharpRecombination.lean#L280), [SharpRecombinationProgramCorrect](SharpRecombination.lean#L288), [SharpRecombinationProgramDecode](SharpRecombination.lean#L293), [SharpRecombinationProgramResources](SharpRecombination.lean#L300), [SharpRecombinationSourceBounds](SharpRecombination.lean#L311), [SharpLinearWorkSourceBounds](SharpRecombination.lean#L319).

Proof locations: [proofs/SharpRecombination.lean](../../proofs/2609.11588/SharpRecombination.lean)

Direct project dependencies: [specs/SharpOperands.lean](SharpOperands.lean)

Direct dependents: [proofs/SharpRecombination.lean](../../proofs/2609.11588/SharpRecombination.lean), [specs/PackedRecombination.lean](PackedRecombination.lean), [specs/SharpKernelStep.lean](SharpKernelStep.lean), [specs/StandardComplexLinear.lean](StandardComplexLinear.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpRecombination.lean](../../proofs/2609.11588/SharpRecombination.lean).

Verifies **15** exact specification aliases: [SharpRecombinationScaleCorrect](SharpRecombination.lean#L203), [SharpRecombinationScaleValue](SharpRecombination.lean#L213), [SharpRecombinationPlacements](SharpRecombination.lean#L219), [SharpRecombinationPairsCorrect](SharpRecombination.lean#L226), [SharpRecombinationHalfCorrect](SharpRecombination.lean#L235), [SharpRecombinationFinalCorrect](SharpRecombination.lean#L241), [SharpRecombinationArrayCounts](SharpRecombination.lean#L251), [SharpRecombinationMapValues](SharpRecombination.lean#L263), [SharpRecombinationScheduleCounts](SharpRecombination.lean#L280), [SharpRecombinationScheduleCorrect](SharpRecombination.lean#L273), [SharpRecombinationProgramCorrect](SharpRecombination.lean#L288), [SharpRecombinationProgramDecode](SharpRecombination.lean#L293), [SharpRecombinationProgramResources](SharpRecombination.lean#L300), [SharpRecombinationSourceBounds](SharpRecombination.lean#L311), [SharpLinearWorkSourceBounds](SharpRecombination.lean#L319).

Direct project dependencies: [proofs/SharpOperands.lean](../../proofs/2609.11588/SharpOperands.lean), [specs/SharpRecombination.lean](SharpRecombination.lean)

Direct dependents: [proofs/PackedRecombination.lean](../../proofs/2609.11588/PackedRecombination.lean), [proofs/SharpKernelStep.lean](../../proofs/2609.11588/SharpKernelStep.lean), [proofs.lean](../../proofs.lean)

<a id="file-61"></a>
### 61. SharpRootProjection

**Purpose:** Projecting only the two recovered root vectors.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the base-ring root in Algorithm `alg:multiplication` and its `2m` applications of `π` in the root-count proof of Theorem `thm:arithmetic`.

The `F,G` vectors each have `m=card κ` coefficients over `S`. The scalar `λ` comes directly from the base-ring nonrecursive map and is represented in the unit-generator coordinate. It is copied freely; there is no extra application of `π` at that coordinate. The projection matrix, complete initialized child frame and final output array are all included in storage.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `cor:one-call`, `eq:nonrecursive-map`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpRootProjection.lean](SharpRootProjection.lean).

Definitions and structures: [sharpRootVectorIndex](SharpRootProjection.lean#L32), [sharpRootVectorProjection](SharpRootProjection.lean#L36), [sharpRootProjectionMap](SharpRootProjection.lean#L42), [SharpRootProjectionRegisters](SharpRootProjection.lean#L50), [sharpRootProjectionFinalInputs](SharpRootProjection.lean#L55), [sharpRootProjectionFinalRow](SharpRootProjection.lean#L62), [sharpRootProjectionCall](SharpRootProjection.lean#L72), [sharpRootProjectionFinal](SharpRootProjection.lean#L78), [sharpRootProjectionSchedule](SharpRootProjection.lean#L84), [sharpRootProjectionProgram](SharpRootProjection.lean#L90).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [SharpRootVectorProjectionCorrect](SharpRootProjection.lean#L100), [SharpRootProjectionPlacements](SharpRootProjection.lean#L109), [SharpRootProjectionFinalCounts](SharpRootProjection.lean#L116), [SharpRootProjectionScheduleCorrect](SharpRootProjection.lean#L123), [SharpRootProjectionProgramCorrect](SharpRootProjection.lean#L130), [SharpRootProjectionProgramResources](SharpRootProjection.lean#L136), [SharpRootProjectionUnitScalar](SharpRootProjection.lean#L146).

Proof locations: [proofs/SharpRootProjection.lean](../../proofs/2609.11588/SharpRootProjection.lean)

Direct project dependencies: [specs/SharpNonrecursive.lean](SharpNonrecursive.lean), [specs/UnitCoordinates.lean](UnitCoordinates.lean)

Direct dependents: [proofs/SharpRootProjection.lean](../../proofs/2609.11588/SharpRootProjection.lean), [specs/SharpRootStep.lean](SharpRootStep.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpRootProjection.lean](../../proofs/2609.11588/SharpRootProjection.lean).

Verifies **7** exact specification aliases: [SharpRootVectorProjectionCorrect](SharpRootProjection.lean#L100), [SharpRootProjectionPlacements](SharpRootProjection.lean#L109), [SharpRootProjectionFinalCounts](SharpRootProjection.lean#L116), [SharpRootProjectionScheduleCorrect](SharpRootProjection.lean#L123), [SharpRootProjectionProgramCorrect](SharpRootProjection.lean#L130), [SharpRootProjectionProgramResources](SharpRootProjection.lean#L136), [SharpRootProjectionUnitScalar](SharpRootProjection.lean#L146).

Direct project dependencies: [proofs/UnitCoordinates.lean](../../proofs/2609.11588/UnitCoordinates.lean), [specs/SharpRootProjection.lean](SharpRootProjection.lean)

Direct dependents: [proofs/SharpRootStep.lean](../../proofs/2609.11588/SharpRootStep.lean), [proofs.lean](../../proofs.lean)

<a id="file-62"></a>
### 62. ArithmeticBounds

**Purpose:** Numerical bookkeeping in the sharp arithmetic-count proof.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Theorem `thm:arithmetic`, its work-per-call table, equations `eq:call-bound`, `eq:root-bound`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, and the call sums in its proof. These statements verify the numerical identities and inequalities separately from construction of the optimized full recursive and root programs. They do not assume those programs exist.

All instruction budgets and per-call bounds are natural numbers. The closed product formulas use integers: the displayed `n-3` is signed, in particular at `n=2`, and is never truncated subtraction.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `cor:one-call`, `eq:nonrecursive-map`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/ArithmeticBounds.lean](ArithmeticBounds.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:workspace](../../sources/2609.11588/main.tex#L1278): [PairingWeightTotalLength](ArithmeticBounds.lean#L214).
- [eq:call-bound](../../sources/2609.11588/main.tex#L902): [CallAdditionTableTotal](ArithmeticBounds.lean#L100), [CallFixedTableTotal](ArithmeticBounds.lean#L105), [CallConstantAbsorption](ArithmeticBounds.lean#L110), [CallTableBound](ArithmeticBounds.lean#L115), [PackedFusionCallBound](ArithmeticBounds.lean#L140).
- [eq:root-bound](../../sources/2609.11588/main.tex#L927): [RootTableTotal](ArithmeticBounds.lean#L121), [RootConstantsDominated](ArithmeticBounds.lean#L127), [RootTableBound](ArithmeticBounds.lean#L133).
- [Binary-tree call multiplicities and both product sums](../../sources/2609.11588/main.tex#L935): [KernelLevelCallsFormula](ArithmeticBounds.lean#L149), [RootLevelCallsFormula](ArithmeticBounds.lean#L155), [TwoRootProductSumFormula](ArithmeticBounds.lean#L177), [OneRootProductSumFormula](ArithmeticBounds.lean#L182).

Definitions and structures: [arithmeticKappaA](ArithmeticBounds.lean#L31), [arithmeticKappaE](ArithmeticBounds.lean#L34), [callAdditionTable](ArithmeticBounds.lean#L39), [callFixedTable](ArithmeticBounds.lean#L45), [rootAdditionTable](ArithmeticBounds.lean#L52), [rootFixedTable](ArithmeticBounds.lean#L57), [kernelLevelCalls](ArithmeticBounds.lean#L64), [twoRootLevelCalls](ArithmeticBounds.lean#L72), [oneRootLevelCalls](ArithmeticBounds.lean#L75), [twoRootProductSum](ArithmeticBounds.lean#L80), [oneRootProductSum](ArithmeticBounds.lean#L84), [generalProductBound](ArithmeticBounds.lean#L89), [oneCallProductBound](ArithmeticBounds.lean#L93).

Exact statement coverage: **21/21** aliases have proofs.

Statements: [CallAdditionTableTotal](ArithmeticBounds.lean#L100), [CallFixedTableTotal](ArithmeticBounds.lean#L105), [CallConstantAbsorption](ArithmeticBounds.lean#L110), [CallTableBound](ArithmeticBounds.lean#L115), [RootTableTotal](ArithmeticBounds.lean#L121), [RootConstantsDominated](ArithmeticBounds.lean#L127), [RootTableBound](ArithmeticBounds.lean#L133), [PackedFusionCallBound](ArithmeticBounds.lean#L140), [KernelLevelCallsFormula](ArithmeticBounds.lean#L149), [RootLevelCallsFormula](ArithmeticBounds.lean#L155), [SameLevelLinearBudget](ArithmeticBounds.lean#L161), [HalfLevelCalls](ArithmeticBounds.lean#L166), [AllLevelsLinearBudget](ArithmeticBounds.lean#L171), [TwoRootProductSumFormula](ArithmeticBounds.lean#L177), [OneRootProductSumFormula](ArithmeticBounds.lean#L182), [GeneralProductBudgetIdentity](ArithmeticBounds.lean#L188), [OneCallProductBudgetIdentity](ArithmeticBounds.lean#L194), [GeneralLinearBudgetIdentities](ArithmeticBounds.lean#L200), [QuadraticProductBudget](ArithmeticBounds.lean#L208), [PairingWeightTotalLength](ArithmeticBounds.lean#L214), [LevelLeDimension](ArithmeticBounds.lean#L219).

Proof locations: [proofs/ArithmeticBounds.lean](../../proofs/2609.11588/ArithmeticBounds.lean)

Direct project dependencies: [specs/PackedFusion.lean](PackedFusion.lean)

Direct dependents: [proofs/ArithmeticBounds.lean](../../proofs/2609.11588/ArithmeticBounds.lean), [specs/PackedKernel.lean](PackedKernel.lean), [specs/SharpOneRoot.lean](SharpOneRoot.lean), [specs/SharpResidual.lean](SharpResidual.lean), [specs/SharpRootStep.lean](SharpRootStep.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ArithmeticBounds.lean](../../proofs/2609.11588/ArithmeticBounds.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:workspace](../../sources/2609.11588/main.tex#L1278): [PairingWeightTotalLength](ArithmeticBounds.lean#L214).
- [eq:call-bound](../../sources/2609.11588/main.tex#L902): [CallAdditionTableTotal](ArithmeticBounds.lean#L100), [CallFixedTableTotal](ArithmeticBounds.lean#L105), [CallConstantAbsorption](ArithmeticBounds.lean#L110), [CallTableBound](ArithmeticBounds.lean#L115), [PackedFusionCallBound](ArithmeticBounds.lean#L140).
- [eq:root-bound](../../sources/2609.11588/main.tex#L927): [RootTableTotal](ArithmeticBounds.lean#L121), [RootConstantsDominated](ArithmeticBounds.lean#L127), [RootTableBound](ArithmeticBounds.lean#L133).
- [Binary-tree call multiplicities and both product sums](../../sources/2609.11588/main.tex#L935): [KernelLevelCallsFormula](ArithmeticBounds.lean#L149), [RootLevelCallsFormula](ArithmeticBounds.lean#L155), [TwoRootProductSumFormula](ArithmeticBounds.lean#L177), [OneRootProductSumFormula](ArithmeticBounds.lean#L182).

Verifies **21** exact specification aliases: [CallAdditionTableTotal](ArithmeticBounds.lean#L100), [CallFixedTableTotal](ArithmeticBounds.lean#L105), [CallConstantAbsorption](ArithmeticBounds.lean#L110), [CallTableBound](ArithmeticBounds.lean#L115), [RootTableTotal](ArithmeticBounds.lean#L121), [RootConstantsDominated](ArithmeticBounds.lean#L127), [RootTableBound](ArithmeticBounds.lean#L133), [PackedFusionCallBound](ArithmeticBounds.lean#L140), [SameLevelLinearBudget](ArithmeticBounds.lean#L161), [KernelLevelCallsFormula](ArithmeticBounds.lean#L149), [RootLevelCallsFormula](ArithmeticBounds.lean#L155), [HalfLevelCalls](ArithmeticBounds.lean#L166), [AllLevelsLinearBudget](ArithmeticBounds.lean#L171), [TwoRootProductSumFormula](ArithmeticBounds.lean#L177), [OneRootProductSumFormula](ArithmeticBounds.lean#L182), [GeneralProductBudgetIdentity](ArithmeticBounds.lean#L188), [OneCallProductBudgetIdentity](ArithmeticBounds.lean#L194), [GeneralLinearBudgetIdentities](ArithmeticBounds.lean#L200), [QuadraticProductBudget](ArithmeticBounds.lean#L208), [PairingWeightTotalLength](ArithmeticBounds.lean#L214), [LevelLeDimension](ArithmeticBounds.lean#L219).

Direct project dependencies: [proofs/PackedFusion.lean](../../proofs/2609.11588/PackedFusion.lean), [specs/ArithmeticBounds.lean](ArithmeticBounds.lean)

Direct dependents: [proofs/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean), [proofs/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean), [proofs/SharpRootStep.lean](../../proofs/2609.11588/SharpRootStep.lean), [proofs.lean](../../proofs.lean)

<a id="file-63"></a>
### 63. Bilinear

**Purpose:** Bilinear decompositions of Cayley--Dickson multiplication.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `thm:rank` and its proof's normal form. The actual uniform program already checked in `RootProgram.lean` supplies the decompositions below. Its counts are larger than the source's optimized bounds: this file proves the quasilinear rank consequence and an explicit bound for that uniform program. The sharp formulas from the optimized programs are specified separately in `SharpRank.lean`.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `thm:two-call`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/Bilinear.lean](Bilinear.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:rank](../../sources/2609.11588/main.tex#L1026): [QuasilinearBilinearComplexity](Bilinear.lean#L51).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [MultiplicationBilinearMap](Bilinear.lean#L31), [MultiplicationProgramBilinearRank](Bilinear.lean#L39), [QuasilinearBilinearComplexity](Bilinear.lean#L51).

Proof locations: [proofs/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean)

Direct project dependencies: [specs/RootProgram.lean](RootProgram.lean), [specs/Arithmetic/Bilinear.lean](../Arithmetic/Bilinear.lean)

Direct dependents: [proofs/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [specs/TensorRank.lean](TensorRank.lean), [specs/LoopAlgebras/Tensor.lean](../LoopAlgebras/Tensor.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:rank](../../sources/2609.11588/main.tex#L1026): [QuasilinearBilinearComplexity](Bilinear.lean#L51).

Verifies **3** exact specification aliases: [MultiplicationBilinearMap](Bilinear.lean#L31), [MultiplicationProgramBilinearRank](Bilinear.lean#L39), [QuasilinearBilinearComplexity](Bilinear.lean#L51).

Direct project dependencies: [proofs/Main.lean](../../proofs/2609.11588/Main.lean), [proofs/Arithmetic/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [specs/Bilinear.lean](Bilinear.lean)

Direct dependents: [proofs/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean), [proofs/TensorRank.lean](../../proofs/2609.11588/TensorRank.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/LoopAlgebras/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean), [proofs/LoopAlgebras/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean), [proofs/LoopAlgebras/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-64"></a>
### 64. PackedRecombination

**Purpose:** Connecting the sharp linear programs to the recursive tower.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equations `eq:zpm` and `eq:two-call-formula`. The level is `n+1`; each child vector has `2^n-1` stored nonunit coordinates. Insertion restores its known zero unit coordinate. These statements connect the actual linear programs to the previously proved full-coordinate algorithm.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PackedRecombination.lean](PackedRecombination.lean).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [PackedRecombinationBridge](PackedRecombination.lean#L37), [PackedOperandPreparationBridge](PackedRecombination.lean#L46), [PackedRecombinationProgramBridge](PackedRecombination.lean#L55).

Proof locations: [proofs/PackedRecombination.lean](../../proofs/2609.11588/PackedRecombination.lean)

Direct project dependencies: [specs/PackedCoordinates.lean](PackedCoordinates.lean), [specs/PackedFusion.lean](PackedFusion.lean), [specs/SharpRecombination.lean](SharpRecombination.lean)

Direct dependents: [proofs/PackedRecombination.lean](../../proofs/2609.11588/PackedRecombination.lean), [specs/PackedKernel.lean](PackedKernel.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedRecombination.lean](../../proofs/2609.11588/PackedRecombination.lean).

Verifies **3** exact specification aliases: [PackedRecombinationBridge](PackedRecombination.lean#L37), [PackedOperandPreparationBridge](PackedRecombination.lean#L46), [PackedRecombinationProgramBridge](PackedRecombination.lean#L55).

Direct project dependencies: [proofs/PackedCoordinates.lean](../../proofs/2609.11588/PackedCoordinates.lean), [proofs/PackedFusion.lean](../../proofs/2609.11588/PackedFusion.lean), [proofs/SharpRecombination.lean](../../proofs/2609.11588/SharpRecombination.lean), [specs/PackedRecombination.lean](PackedRecombination.lean)

Direct dependents: [proofs/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean), [proofs.lean](../../proofs.lean)

<a id="file-65"></a>
### 65. SharpKernelStep

**Purpose:** One sharp two-call kernel step.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication`, equations `eq:general-fusion`, `eq:zpm`, `eq:two-call-formula`, and the shared-child-frame convention of Proposition `prop:workspace`.

The nonrecursive and recursive subroutines below are actual finite programs. Each one's instructions, constants and workspace are included in the compiled parent. Both child calls share one initialized frame and pool; the batch saves its results before reuse. The preparation computes both signs from shared fixed products. The last call is the sharp linear recombination proved separately.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `eq:zpm`, `eq:two-call-formula`, `cor:one-call`, `eq:nonrecursive-map`, `eq:general-fusion`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpKernelStep.lean](SharpKernelStep.lean).

Definitions and structures: [SharpKernelStepData](SharpKernelStep.lean#L35), [SharpKernelStepRegisters](SharpKernelStep.lean#L44), [SharpKernelStepPool](SharpKernelStep.lean#L53), [sharpStepNonrecursiveFrame](SharpKernelStep.lean#L64), [sharpStepOperandFrame](SharpKernelStep.lean#L68), [sharpStepChildFrame](SharpKernelStep.lean#L73), [sharpStepRecombinationFrame](SharpKernelStep.lean#L78), [sharpStepConstants](SharpKernelStep.lean#L84), [sharpStepChildInputs](SharpKernelStep.lean#L92), [sharpStepRecombinationInputs](SharpKernelStep.lean#L99), [sharpStepNonrecursiveCall](SharpKernelStep.lean#L107), [sharpStepOperandCall](SharpKernelStep.lean#L112), [sharpStepChildCall](SharpKernelStep.lean#L117), [sharpStepRecombinationCall](SharpKernelStep.lean#L122), [sharpKernelStepSchedule](SharpKernelStep.lean#L128), [sharpKernelStepProgram](SharpKernelStep.lean#L134), [sharpStepPrepared](SharpKernelStep.lean#L141), [sharpStepData](SharpKernelStep.lean#L147), [sharpStepResult](SharpKernelStep.lean#L154), [sharpStepOperandMap](SharpKernelStep.lean#L161).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [SharpStepPreparedIndependent](SharpKernelStep.lean#L170), [SharpKernelStepPlacements](SharpKernelStep.lean#L177), [SharpKernelStepScheduleCorrect](SharpKernelStep.lean#L187), [SharpKernelStepProgramCorrect](SharpKernelStep.lean#L195), [SharpKernelStepProgramDecode](SharpKernelStep.lean#L200), [SharpKernelStepProgramCounts](SharpKernelStep.lean#L207), [SharpKernelStepProgramStorage](SharpKernelStep.lean#L217), [SharpKernelStepProgramSeparated](SharpKernelStep.lean#L224).

Proof locations: [proofs/SharpKernelStep.lean](../../proofs/2609.11588/SharpKernelStep.lean)

Direct project dependencies: [specs/SharpFusion.lean](SharpFusion.lean), [specs/SharpRecombination.lean](SharpRecombination.lean)

Direct dependents: [proofs/SharpKernelStep.lean](../../proofs/2609.11588/SharpKernelStep.lean), [specs/PackedKernel.lean](PackedKernel.lean), [specs/SharpRootStep.lean](SharpRootStep.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpKernelStep.lean](../../proofs/2609.11588/SharpKernelStep.lean).

Verifies **8** exact specification aliases: [SharpStepPreparedIndependent](SharpKernelStep.lean#L170), [SharpKernelStepPlacements](SharpKernelStep.lean#L177), [SharpKernelStepScheduleCorrect](SharpKernelStep.lean#L187), [SharpKernelStepProgramCorrect](SharpKernelStep.lean#L195), [SharpKernelStepProgramDecode](SharpKernelStep.lean#L200), [SharpKernelStepProgramCounts](SharpKernelStep.lean#L207), [SharpKernelStepProgramStorage](SharpKernelStep.lean#L217), [SharpKernelStepProgramSeparated](SharpKernelStep.lean#L224).

Direct project dependencies: [proofs/SharpFusion.lean](../../proofs/2609.11588/SharpFusion.lean), [proofs/SharpRecombination.lean](../../proofs/2609.11588/SharpRecombination.lean), [specs/SharpKernelStep.lean](SharpKernelStep.lean)

Direct dependents: [proofs/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean), [proofs/SharpRootStep.lean](../../proofs/2609.11588/SharpRootStep.lean), [proofs.lean](../../proofs.lean)

<a id="file-66"></a>
### 66. StandardComplexLinear

**Purpose:** Literal real linear stages at a standard complex node.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.2, the transformed-input, recursive sum/difference, vector-recombination and halving rows. Multiplication by `i` is implemented directly by reading the other component with the appropriate sign.

The operand rows use one real addition or subtraction each. The reconstruction executes the recursive sums/differences, their halvings, and the final vector additions. The scalar `λ` is copied into its output without an addition. Every retained real register and the stored coefficient `1/2` is explicit.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardComplexLinear.lean](StandardComplexLinear.lean).

Definitions and structures: [StandardComplexOperandOutput](StandardComplexLinear.lean#L33), [standardComplexOperandRows](StandardComplexLinear.lean#L37), [standardComplexOperandProgram](StandardComplexLinear.lean#L45), [standardComplexOperandMap](StandardComplexLinear.lean#L50), [StandardComplexRecombinationInput](StandardComplexLinear.lean#L60), [StandardComplexRecombinationRegisters](StandardComplexLinear.lean#L65), [standardComplexRecombinationLevel](StandardComplexLinear.lean#L73), [standardComplexRecombinationConstants](StandardComplexLinear.lean#L79), [standardComplexRecombinationRows](StandardComplexLinear.lean#L84), [standardComplexRecombinationCode](StandardComplexLinear.lean#L98), [standardComplexPairValue](StandardComplexLinear.lean#L103), [standardComplexRecombinationValue](StandardComplexLinear.lean#L108), [standardComplexRecombinationModel](StandardComplexLinear.lean#L117), [standardComplexRecombinationDecoded](StandardComplexLinear.lean#L125), [standardComplexRecombinationProgram](StandardComplexLinear.lean#L133).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [StandardComplexOperandCorrect](StandardComplexLinear.lean#L142), [StandardComplexOperandDecode](StandardComplexLinear.lean#L149), [StandardComplexOperandCounts](StandardComplexLinear.lean#L160), [StandardComplexRecombinationLevels](StandardComplexLinear.lean#L168), [StandardComplexRecombinationEarlierReads](StandardComplexLinear.lean#L172), [StandardComplexRecombinationRowModels](StandardComplexLinear.lean#L177), [StandardComplexRecombinationScheduleCorrect](StandardComplexLinear.lean#L183), [StandardComplexRecombinationCorrect](StandardComplexLinear.lean#L191), [StandardComplexRecombinationDecode](StandardComplexLinear.lean#L196), [StandardComplexInverseTwoRoot](StandardComplexLinear.lean#L203), [StandardComplexRecombinationCounts](StandardComplexLinear.lean#L207).

Proof locations: [proofs/StandardComplexLinear.lean](../../proofs/2609.11588/StandardComplexLinear.lean)

Direct project dependencies: [specs/SharpRecombination.lean](SharpRecombination.lean), [specs/StandardBFusion.lean](StandardBFusion.lean)

Direct dependents: [proofs/StandardComplexLinear.lean](../../proofs/2609.11588/StandardComplexLinear.lean), [specs/StandardComplexNode.lean](StandardComplexNode.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardComplexLinear.lean](../../proofs/2609.11588/StandardComplexLinear.lean).

Verifies **11** exact specification aliases: [StandardComplexOperandCorrect](StandardComplexLinear.lean#L142), [StandardComplexOperandDecode](StandardComplexLinear.lean#L149), [StandardComplexOperandCounts](StandardComplexLinear.lean#L160), [StandardComplexRecombinationLevels](StandardComplexLinear.lean#L168), [StandardComplexRecombinationEarlierReads](StandardComplexLinear.lean#L172), [StandardComplexRecombinationRowModels](StandardComplexLinear.lean#L177), [StandardComplexRecombinationScheduleCorrect](StandardComplexLinear.lean#L183), [StandardComplexRecombinationCorrect](StandardComplexLinear.lean#L191), [StandardComplexRecombinationDecode](StandardComplexLinear.lean#L196), [StandardComplexInverseTwoRoot](StandardComplexLinear.lean#L203), [StandardComplexRecombinationCounts](StandardComplexLinear.lean#L207).

Direct project dependencies: [proofs/StandardBFusion.lean](../../proofs/2609.11588/StandardBFusion.lean), [proofs/Arithmetic/StagedArrays.lean](../../proofs/Arithmetic/StagedArrays.lean), [specs/StandardComplexLinear.lean](StandardComplexLinear.lean)

Direct dependents: [proofs/StandardComplexNode.lean](../../proofs/2609.11588/StandardComplexNode.lean), [proofs.lean](../../proofs.lean)

<a id="file-67"></a>
### 67. PackedKernel

**Purpose:** The sharp recursive kernel on nonunit coordinates.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication`, Proposition `prop:correctness`, equation `eq:call-bound`, and the call-count proof of Theorem `thm:arithmetic`.

The public arrays contain precisely the `2^n-1` nonunit coefficients. Zero insertion is a decoding operation, not an uncharged arithmetic subroutine. Fixed address selection connects these arrays to each split `(u,γ,s)`. Every recursive call is expanded into an actual instruction list; the two calls at each node share one child frame and coefficient pool. Level two uses only the chosen-formula fused nonrecursive evaluator. Higher nodes use all four sharp stages.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `cor:one-call`, `eq:nonrecursive-map`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:call-bound`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PackedKernel.lean](PackedKernel.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:two-call](../../sources/2609.11588/main.tex#L544): [PackedKernelNodeCounts](PackedKernel.lean#L192), [PackedKernelNodeStorageBound](PackedKernel.lean#L211).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [PackedKernelProgramAlternating](PackedKernel.lean#L258).

Definitions and structures: [PackedKernelChoices](PackedKernel.lean#L36), [PackedKernelData](PackedKernel.lean#L44), [PackedKernelProgram](PackedKernel.lean#L56), [packedKernelRead](PackedKernel.lean#L66), [packedKernelOutput](PackedKernel.lean#L71), [packedKernelRelabel](PackedKernel.lean#L77), [packedKernelReadInput](PackedKernel.lean#L83), [packedKernelZero](PackedKernel.lean#L90), [packedKernelStepData](PackedKernel.lean#L95), [packedKernelNode](PackedKernel.lean#L104), [packedKernelProgram](PackedKernel.lean#L110), [packedKernelChildInput](PackedKernel.lean#L120), [packedKernelNodeValue](PackedKernel.lean#L128), [packedKernelStorageConstant](PackedKernel.lean#L142).

Exact statement coverage: **16/16** aliases have proofs.

Statements: [PackedKernelChoicesExist](PackedKernel.lean#L148), [PackedKernelRelabelDecode](PackedKernel.lean#L151), [PackedKernelReadDecode](PackedKernel.lean#L159), [PackedKernelZeroCorrect](PackedKernel.lean#L166), [PackedKernelNodeDecode](PackedKernel.lean#L175), [PackedKernelChildDecode](PackedKernel.lean#L183), [PackedKernelNodeCounts](PackedKernel.lean#L192), [PackedKernelNodeStorage](PackedKernel.lean#L203), [PackedKernelNodeStorageBound](PackedKernel.lean#L211), [PackedKernelProgramCorrect](PackedKernel.lean#L218), [PackedKernelProgramSeparated](PackedKernel.lean#L227), [PackedKernelProgramVariableProducts](PackedKernel.lean#L233), [PackedKernelProgramLinearBounds](PackedKernel.lean#L239), [PackedKernelProgramStorage](PackedKernel.lean#L246), [PackedKernelProgramTimeBound](PackedKernel.lean#L251), [PackedKernelProgramAlternating](PackedKernel.lean#L258).

Proof locations: [proofs/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean)

Direct project dependencies: [specs/ArithmeticBounds.lean](ArithmeticBounds.lean), [specs/PackedRecombination.lean](PackedRecombination.lean), [specs/SharpKernelStep.lean](SharpKernelStep.lean), [specs/Arithmetic/Ports.lean](../Arithmetic/Ports.lean)

Direct dependents: [proofs/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean), [specs/PackedRoot.lean](PackedRoot.lean), [specs/StandardComplexKernel.lean](StandardComplexKernel.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:two-call](../../sources/2609.11588/main.tex#L544): [PackedKernelNodeCounts](PackedKernel.lean#L192), [PackedKernelNodeStorageBound](PackedKernel.lean#L211).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [PackedKernelProgramAlternating](PackedKernel.lean#L258).

Verifies **16** exact specification aliases: [PackedKernelChoicesExist](PackedKernel.lean#L148), [PackedKernelRelabelDecode](PackedKernel.lean#L151), [PackedKernelReadDecode](PackedKernel.lean#L159), [PackedKernelZeroCorrect](PackedKernel.lean#L166), [PackedKernelChildDecode](PackedKernel.lean#L183), [PackedKernelNodeDecode](PackedKernel.lean#L175), [PackedKernelNodeCounts](PackedKernel.lean#L192), [PackedKernelProgramCorrect](PackedKernel.lean#L218), [PackedKernelProgramSeparated](PackedKernel.lean#L227), [PackedKernelProgramVariableProducts](PackedKernel.lean#L233), [PackedKernelProgramLinearBounds](PackedKernel.lean#L239), [PackedKernelNodeStorage](PackedKernel.lean#L203), [PackedKernelNodeStorageBound](PackedKernel.lean#L211), [PackedKernelProgramStorage](PackedKernel.lean#L246), [PackedKernelProgramTimeBound](PackedKernel.lean#L251), [PackedKernelProgramAlternating](PackedKernel.lean#L258).

Direct project dependencies: [proofs/ArithmeticBounds.lean](../../proofs/2609.11588/ArithmeticBounds.lean), [proofs/PackedRecombination.lean](../../proofs/2609.11588/PackedRecombination.lean), [proofs/SharpKernelStep.lean](../../proofs/2609.11588/SharpKernelStep.lean), [proofs/Arithmetic/Ports.lean](../../proofs/Arithmetic/Ports.lean), [specs/PackedKernel.lean](PackedKernel.lean)

Direct dependents: [proofs/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean), [proofs/StandardComplexKernel.lean](../../proofs/2609.11588/StandardComplexKernel.lean), [proofs/LoopAlgebras/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-68"></a>
### 68. SharpOneRoot

**Purpose:** The actual one-call base-ring root step.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `cor:one-call`, Algorithm `alg:multiplication`, equation `eq:one-call-counts`, and the one-call arithmetic and storage arguments.

The root evaluates `B_n` once over `R`, prepares only the two plus operands, executes the supplied actual coefficient kernel once, and applies `π₀,π₁` to its result. The two vector updates are over `R`; the scalar `λ` is copied. The full child execution and every fixed pool and saved output are included in counts and storage. Execution and resource identities here require no recovery-map identities. Identifying the output with the source alternating product additionally requires precisely the hypotheses of the already specified and proved `OneCallRoot` identity.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpOneRoot.lean](SharpOneRoot.lean).

Definitions and structures: [SharpOneRootData](SharpOneRoot.lean#L37), [sharpOneProjectionProgram](SharpOneRoot.lean#L48), [sharpOneRootRecursiveProgram](SharpOneRoot.lean#L55), [sharpOneRootFinalRow](SharpOneRoot.lean#L61), [sharpOneRootFinalValue](SharpOneRoot.lean#L69), [sharpOneRootFinalProgram](SharpOneRoot.lean#L75), [sharpOneRootProgram](SharpOneRoot.lean#L81), [sharpOneRootChildInput](SharpOneRoot.lean#L87), [sharpOneRootChildResult](SharpOneRoot.lean#L92), [sharpOneRootValue](SharpOneRoot.lean#L98).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [SharpOneProjectionCorrect](SharpOneRoot.lean#L109), [SharpOneRootFinalCorrect](SharpOneRoot.lean#L121), [SharpOneRootProgramCorrect](SharpOneRoot.lean#L130), [SharpOneRootProgramCounts](SharpOneRoot.lean#L137), [SharpOneRootProgramStorage](SharpOneRoot.lean#L145), [SharpOneRootSourceBounds](SharpOneRoot.lean#L152), [SharpOneRootKappaBounds](SharpOneRoot.lean#L159), [SharpOneRootProgramSeparated](SharpOneRoot.lean#L166).

Proof locations: [proofs/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean)

Direct project dependencies: [specs/ArithmeticBounds.lean](ArithmeticBounds.lean), [specs/SharpOneOperands.lean](SharpOneOperands.lean), [specs/Arithmetic/Joins.lean](../Arithmetic/Joins.lean)

Direct dependents: [proofs/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean), [specs/PackedOneRoot.lean](PackedOneRoot.lean), [specs/StandardRealRoot.lean](StandardRealRoot.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean).

Verifies **8** exact specification aliases: [SharpOneProjectionCorrect](SharpOneRoot.lean#L109), [SharpOneRootFinalCorrect](SharpOneRoot.lean#L121), [SharpOneRootProgramCorrect](SharpOneRoot.lean#L130), [SharpOneRootProgramCounts](SharpOneRoot.lean#L137), [SharpOneRootProgramStorage](SharpOneRoot.lean#L145), [SharpOneRootSourceBounds](SharpOneRoot.lean#L152), [SharpOneRootKappaBounds](SharpOneRoot.lean#L159), [SharpOneRootProgramSeparated](SharpOneRoot.lean#L166).

Direct project dependencies: [proofs/ArithmeticBounds.lean](../../proofs/2609.11588/ArithmeticBounds.lean), [proofs/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean), [proofs/SharpOneOperands.lean](../../proofs/2609.11588/SharpOneOperands.lean), [proofs/Arithmetic/Joins.lean](../../proofs/Arithmetic/Joins.lean), [specs/SharpOneRoot.lean](SharpOneRoot.lean)

Direct dependents: [proofs/PackedOneRoot.lean](../../proofs/2609.11588/PackedOneRoot.lean), [proofs/StandardRealRoot.lean](../../proofs/2609.11588/StandardRealRoot.lean), [proofs.lean](../../proofs.lean)

<a id="file-69"></a>
### 69. SharpResidual

**Purpose:** Sharp scalar and mixed terms for full multiplication.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:scalar--imaginary`, and "Reconstruction and weights" in the proof of Theorem `thm:arithmetic`. An operand is `(α,X)` with `m=card κ` nonunit coordinates and `N=m+1` total coordinates.

This program forms `αβ-⟨X,Y⟩` and `αY+βX`. The alternating result is supplied by the other root stage and needs a further `m` additions. The present stage has exactly `3m+1=3N-2` variable products, `2m` additions/subtractions, and `m` fixed products. A contraction starts from its first term, so there is no addition for initializing the sum. All fixed weights and the initialized contraction frame are included in storage.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `thm:two-call`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpResidual.lean](SharpResidual.lean).

Definitions and structures: [SharpResidualIndex](SharpResidual.lean#L34), [SharpResidualTerm](SharpResidual.lean#L38), [sharpResidualLeft](SharpResidual.lean#L41), [sharpResidualRight](SharpResidual.lean#L45), [sharpResidualDot](SharpResidual.lean#L50), [SharpResidualRegisters](SharpResidual.lean#L56), [sharpResidualProductFrame](SharpResidual.lean#L60), [sharpResidualDotFrame](SharpResidual.lean#L64), [sharpResidualFinalFrame](SharpResidual.lean#L68), [sharpResidualProductInputs](SharpResidual.lean#L72), [sharpResidualDotInputs](SharpResidual.lean#L77), [sharpResidualFinalInputs](SharpResidual.lean#L82), [sharpResidualFinalRow](SharpResidual.lean#L90), [sharpResidualProducts](SharpResidual.lean#L97), [sharpResidualDotCall](SharpResidual.lean#L104), [sharpResidualFinal](SharpResidual.lean#L109), [sharpResidualSchedule](SharpResidual.lean#L114), [sharpResidualValue](SharpResidual.lean#L120), [sharpResidualProgram](SharpResidual.lean#L126).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [SharpResidualDotCorrect](SharpResidual.lean#L136), [SharpResidualPlacements](SharpResidual.lean#L145), [SharpResidualProductsCorrect](SharpResidual.lean#L151), [SharpResidualFinalCorrect](SharpResidual.lean#L159), [SharpResidualArrayCounts](SharpResidual.lean#L168), [SharpResidualScheduleCorrect](SharpResidual.lean#L176), [SharpResidualScheduleCounts](SharpResidual.lean#L185), [SharpResidualScheduleSeparated](SharpResidual.lean#L192), [SharpResidualProgramCorrect](SharpResidual.lean#L197), [SharpResidualProgramResources](SharpResidual.lean#L203).

Proof locations: [proofs/SharpResidual.lean](../../proofs/2609.11588/SharpResidual.lean)

Direct project dependencies: [specs/ArithmeticBounds.lean](ArithmeticBounds.lean), [specs/Arithmetic/EfficientMatrices.lean](../Arithmetic/EfficientMatrices.lean)

Direct dependents: [proofs/SharpResidual.lean](../../proofs/2609.11588/SharpResidual.lean), [specs/SharpBilinearMaps.lean](SharpBilinearMaps.lean), [specs/SharpScalarImaginary.lean](SharpScalarImaginary.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpResidual.lean](../../proofs/2609.11588/SharpResidual.lean).

Verifies **10** exact specification aliases: [SharpResidualDotCorrect](SharpResidual.lean#L136), [SharpResidualPlacements](SharpResidual.lean#L145), [SharpResidualProductsCorrect](SharpResidual.lean#L151), [SharpResidualFinalCorrect](SharpResidual.lean#L159), [SharpResidualArrayCounts](SharpResidual.lean#L168), [SharpResidualScheduleCorrect](SharpResidual.lean#L176), [SharpResidualScheduleCounts](SharpResidual.lean#L185), [SharpResidualScheduleSeparated](SharpResidual.lean#L192), [SharpResidualProgramCorrect](SharpResidual.lean#L197), [SharpResidualProgramResources](SharpResidual.lean#L203).

Direct project dependencies: [proofs/Arithmetic/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean), [proofs/Arithmetic/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [specs/SharpResidual.lean](SharpResidual.lean)

Direct dependents: [proofs/SharpBilinearMaps.lean](../../proofs/2609.11588/SharpBilinearMaps.lean), [proofs/SharpScalarImaginary.lean](../../proofs/2609.11588/SharpScalarImaginary.lean), [proofs.lean](../../proofs.lean)

<a id="file-70"></a>
### 70. SharpRootStep

**Purpose:** The sharp two-call root over the original base ring.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the two-call branch of `AltR_n` in Algorithm `alg:multiplication`, the root-count proof of Theorem `thm:arithmetic`, and Proposition `prop:workspace`.

Original coefficients enter `S` in the unit-generator coordinate, using only copies and zero loads. The nonrecursive evaluator still runs once over `R`, while the two recursive calls run over the fixed coefficient model and share one child frame and pool. Only the two vector components are projected by `π`; the base-ring scalar `λ` is copied. All stages execute actual finite programs.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `cor:one-call`, `eq:nonrecursive-map`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpRootStep.lean](SharpRootStep.lean).

Definitions and structures: [SharpRootStepData](SharpRootStep.lean#L35), [sharpRootIncluded](SharpRootStep.lean#L48), [sharpRootKernelData](SharpRootStep.lean#L55), [sharpRootStepProgram](SharpRootStep.lean#L65), [sharpRootChildInput](SharpRootStep.lean#L72), [sharpRootChildResult](SharpRootStep.lean#L77), [sharpRootStepValue](SharpRootStep.lean#L84).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [SharpRootIncludedRead](SharpRootStep.lean#L97), [SharpRootIncludedDecode](SharpRootStep.lean#L102), [SharpRootStepScalarRepresentative](SharpRootStep.lean#L109), [SharpRootStepProgramCorrect](SharpRootStep.lean#L116), [SharpRootStepProjection](SharpRootStep.lean#L123), [SharpRootStepProgramCounts](SharpRootStep.lean#L131), [SharpRootStepProgramStorage](SharpRootStep.lean#L142), [SharpRootStepSourceBounds](SharpRootStep.lean#L150), [SharpRootStepKappaBound](SharpRootStep.lean#L157), [SharpRootStepProgramSeparated](SharpRootStep.lean#L164).

Proof locations: [proofs/SharpRootStep.lean](../../proofs/2609.11588/SharpRootStep.lean)

Direct project dependencies: [specs/ArithmeticBounds.lean](ArithmeticBounds.lean), [specs/SharpKernelStep.lean](SharpKernelStep.lean), [specs/SharpRootProjection.lean](SharpRootProjection.lean)

Direct dependents: [proofs/SharpRootStep.lean](../../proofs/2609.11588/SharpRootStep.lean), [specs/PackedRoot.lean](PackedRoot.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpRootStep.lean](../../proofs/2609.11588/SharpRootStep.lean).

Verifies **10** exact specification aliases: [SharpRootIncludedRead](SharpRootStep.lean#L97), [SharpRootIncludedDecode](SharpRootStep.lean#L102), [SharpRootStepScalarRepresentative](SharpRootStep.lean#L109), [SharpRootStepProgramCorrect](SharpRootStep.lean#L116), [SharpRootStepProjection](SharpRootStep.lean#L123), [SharpRootStepProgramCounts](SharpRootStep.lean#L131), [SharpRootStepProgramStorage](SharpRootStep.lean#L142), [SharpRootStepSourceBounds](SharpRootStep.lean#L150), [SharpRootStepKappaBound](SharpRootStep.lean#L157), [SharpRootStepProgramSeparated](SharpRootStep.lean#L164).

Direct project dependencies: [proofs/ArithmeticBounds.lean](../../proofs/2609.11588/ArithmeticBounds.lean), [proofs/SharpKernelStep.lean](../../proofs/2609.11588/SharpKernelStep.lean), [proofs/SharpRootProjection.lean](../../proofs/2609.11588/SharpRootProjection.lean), [specs/SharpRootStep.lean](SharpRootStep.lean)

Direct dependents: [proofs/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean), [proofs.lean](../../proofs.lean)

<a id="file-71"></a>
### 71. StandardComplexNode

**Purpose:** One complete standard complex recursive node.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.2, the complex-node table and its three recurrences. The actual parent executes the sharp complex nonrecursive evaluator and the two transformed child calls, then executes the literal reconstruction. Both recursive calls reuse a complete child frame.

All arithmetic counts below concern the actual emitted programs. The node's execution assertions hold for an arbitrary actual child; the tower application supplies its alternating-product semantics.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardComplexNode.lean](StandardComplexNode.lean).

Definitions and structures: [StandardComplexChild](StandardComplexNode.lean#L31), [standardComplexChildInput](StandardComplexNode.lean#L35), [standardComplexRecursiveCalls](StandardComplexNode.lean#L40), [standardComplexNodeStages](StandardComplexNode.lean#L46), [standardComplexNodeProgram](StandardComplexNode.lean#L53), [standardComplexNodeRaw](StandardComplexNode.lean#L59), [standardComplexNodeDecoded](StandardComplexNode.lean#L66).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [StandardComplexRecursiveCallsCorrect](StandardComplexNode.lean#L77), [StandardComplexRecursiveCallsCounts](StandardComplexNode.lean#L83), [StandardComplexRecursiveCallsSeparated](StandardComplexNode.lean#L92), [StandardComplexNodeCorrect](StandardComplexNode.lean#L97), [StandardComplexNodeComplex](StandardComplexNode.lean#L103), [StandardComplexNodeCounts](StandardComplexNode.lean#L111), [StandardComplexNodeSeparated](StandardComplexNode.lean#L122).

Proof locations: [proofs/StandardComplexNode.lean](../../proofs/2609.11588/StandardComplexNode.lean)

Direct project dependencies: [specs/StandardComplexLinear.lean](StandardComplexLinear.lean), [specs/Arithmetic/FineJoins.lean](../Arithmetic/FineJoins.lean)

Direct dependents: [proofs/StandardComplexNode.lean](../../proofs/2609.11588/StandardComplexNode.lean), [specs/StandardComplexKernel.lean](StandardComplexKernel.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardComplexNode.lean](../../proofs/2609.11588/StandardComplexNode.lean).

Verifies **7** exact specification aliases: [StandardComplexRecursiveCallsCorrect](StandardComplexNode.lean#L77), [StandardComplexRecursiveCallsCounts](StandardComplexNode.lean#L83), [StandardComplexRecursiveCallsSeparated](StandardComplexNode.lean#L92), [StandardComplexNodeCorrect](StandardComplexNode.lean#L97), [StandardComplexNodeComplex](StandardComplexNode.lean#L103), [StandardComplexNodeCounts](StandardComplexNode.lean#L111), [StandardComplexNodeSeparated](StandardComplexNode.lean#L122).

Direct project dependencies: [proofs/StandardComplexLinear.lean](../../proofs/2609.11588/StandardComplexLinear.lean), [proofs/Arithmetic/FineJoins.lean](../../proofs/Arithmetic/FineJoins.lean), [specs/StandardComplexNode.lean](StandardComplexNode.lean)

Direct dependents: [proofs/StandardComplexKernel.lean](../../proofs/2609.11588/StandardComplexKernel.lean), [proofs.lean](../../proofs.lean)

<a id="file-72"></a>
### 72. PackedRoot

**Purpose:** The optimized root on the original base-ring operands.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), `AltR_n` in Algorithm `alg:multiplication`, Proposition `prop:correctness`, equations `eq:root-bound` and `eq:general-arithmetic-counts`, and Proposition `prop:workspace`. The public arrays contain exactly `2^n-1` nonunit coefficients in `R`. A level-two root runs only `B_2` over `R`. A higher root runs `B_n` once over `R`, two actual calls of the sharp coefficient kernel, and the vector projections. The scalar output of `B_n` is copied in its unit representation.

The coordinate commutation statements below justify scalar extension and recovery through the source's omitted-zero layout. They assert equalities of values, without adding arithmetic to the actual counted program.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `thm:two-call`, `cor:one-call`, `eq:nonrecursive-map`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PackedRoot.lean](PackedRoot.lean).

Definitions and structures: [PackedRootData](PackedRoot.lean#L38), [PackedRootProgram](PackedRoot.lean#L46), [packedRootReadInput](PackedRoot.lean#L50), [packedRootRelabel](PackedRoot.lean#L55), [packedRootZero](PackedRoot.lean#L61), [packedRootStepData](PackedRoot.lean#L66), [packedRootNode](PackedRoot.lean#L81), [packedRootProgram](PackedRoot.lean#L87), [packedRootChildInput](PackedRoot.lean#L97), [packedRootNodeValue](PackedRoot.lean#L105), [packedRootStorageConstant](PackedRoot.lean#L119).

Exact statement coverage: **16/16** aliases have proofs.

Statements: [MapInsertNonunit](PackedRoot.lean#L126), [ProjectInsertNonunit](PackedRoot.lean#L130), [MapUnpackSharp](PackedRoot.lean#L134), [ProjectUnpackSharp](PackedRoot.lean#L138), [MapNonrecursive](PackedRoot.lean#L143), [PackedRootRelabelCorrect](PackedRoot.lean#L148), [PackedRootReadCorrect](PackedRoot.lean#L156), [PackedRootZeroCorrect](PackedRoot.lean#L163), [PackedRootIncludedDecode](PackedRoot.lean#L171), [PackedRootChildDecode](PackedRoot.lean#L179), [PackedRootNodeCorrect](PackedRoot.lean#L189), [PackedRootProgramCorrect](PackedRoot.lean#L196), [PackedRootProgramSeparated](PackedRoot.lean#L207), [PackedRootProgramVariableProducts](PackedRoot.lean#L213), [PackedRootProgramLinearBounds](PackedRoot.lean#L219), [PackedRootProgramStorage](PackedRoot.lean#L226).

Proof locations: [proofs/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean)

Direct project dependencies: [specs/Coefficients.lean](Coefficients.lean), [specs/PackedKernel.lean](PackedKernel.lean), [specs/SharpRootStep.lean](SharpRootStep.lean)

Direct dependents: [proofs/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean), [specs/PackedMultiplication.lean](PackedMultiplication.lean), [specs/PackedOneRoot.lean](PackedOneRoot.lean), [specs/StandardRealKernel.lean](StandardRealKernel.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean).

Verifies **16** exact specification aliases: [MapInsertNonunit](PackedRoot.lean#L126), [ProjectInsertNonunit](PackedRoot.lean#L130), [MapUnpackSharp](PackedRoot.lean#L134), [ProjectUnpackSharp](PackedRoot.lean#L138), [MapNonrecursive](PackedRoot.lean#L143), [PackedRootRelabelCorrect](PackedRoot.lean#L148), [PackedRootReadCorrect](PackedRoot.lean#L156), [PackedRootZeroCorrect](PackedRoot.lean#L163), [PackedRootIncludedDecode](PackedRoot.lean#L171), [PackedRootChildDecode](PackedRoot.lean#L179), [PackedRootNodeCorrect](PackedRoot.lean#L189), [PackedRootProgramCorrect](PackedRoot.lean#L196), [PackedRootProgramSeparated](PackedRoot.lean#L207), [PackedRootProgramVariableProducts](PackedRoot.lean#L213), [PackedRootProgramLinearBounds](PackedRoot.lean#L219), [PackedRootProgramStorage](PackedRoot.lean#L226).

Direct project dependencies: [proofs/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean), [proofs/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean), [proofs/SharpRootStep.lean](../../proofs/2609.11588/SharpRootStep.lean), [specs/PackedRoot.lean](PackedRoot.lean)

Direct dependents: [proofs/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean), [proofs/PackedOneRoot.lean](../../proofs/2609.11588/PackedOneRoot.lean), [proofs/StandardRealKernel.lean](../../proofs/2609.11588/StandardRealKernel.lean), [proofs.lean](../../proofs.lean)

<a id="file-73"></a>
### 73. SharpBilinearMaps

**Purpose:** The separate-product rank of the two real local maps.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), proof of Corollary 4.3, the `6m` real products of the nonrecursive map and the `3N-2=3m+1` scalar/mixed reconstruction products. The coefficients and pairing weights are arbitrary fixed values. Both maps are bilinear, and their actual previously specified programs already certify every separate product prefix. Extraction therefore supplies literal bilinear decompositions with these counts.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpBilinearMaps.lean](SharpBilinearMaps.lean).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [SharpBBilinearMap](SharpBilinearMaps.lean#L31), [SharpResidualBilinearMap](SharpBilinearMaps.lean#L37), [SharpBProductRank](SharpBilinearMaps.lean#L43), [SharpResidualProductRank](SharpBilinearMaps.lean#L49).

Proof locations: [proofs/SharpBilinearMaps.lean](../../proofs/2609.11588/SharpBilinearMaps.lean)

Direct project dependencies: [specs/SharpNonrecursive.lean](SharpNonrecursive.lean), [specs/SharpResidual.lean](SharpResidual.lean), [specs/Arithmetic/Bilinear.lean](../Arithmetic/Bilinear.lean)

Direct dependents: [proofs/SharpBilinearMaps.lean](../../proofs/2609.11588/SharpBilinearMaps.lean), [specs/ParameterizedBenchmarkRank.lean](ParameterizedBenchmarkRank.lean), [specs/RankCoordinateMaps.lean](RankCoordinateMaps.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpBilinearMaps.lean](../../proofs/2609.11588/SharpBilinearMaps.lean).

Verifies **4** exact specification aliases: [SharpBBilinearMap](SharpBilinearMaps.lean#L31), [SharpResidualBilinearMap](SharpBilinearMaps.lean#L37), [SharpBProductRank](SharpBilinearMaps.lean#L43), [SharpResidualProductRank](SharpBilinearMaps.lean#L49).

Direct project dependencies: [proofs/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean), [proofs/SharpResidual.lean](../../proofs/2609.11588/SharpResidual.lean), [proofs/Arithmetic/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [specs/SharpBilinearMaps.lean](SharpBilinearMaps.lean)

Direct dependents: [proofs/RankCoordinateMaps.lean](../../proofs/2609.11588/RankCoordinateMaps.lean), [proofs.lean](../../proofs.lean)

<a id="file-74"></a>
### 74. SharpScalarImaginary

**Purpose:** Complete sharp scalar-imaginary reconstruction.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:scalar--imaginary` and "Reconstruction and weights" in the proof of Theorem `thm:arithmetic`. The root's already computed alternating vector is supplied as a separate input array. Its evaluation cost belongs to the other root stage.

Here `m=card κ=N-1`. A complete initialized scalar/mixed call is followed by the `m` additions of the alternating result. The actual full reconstruction therefore has counts `(3m+1,3m,m)=(3N-2,3N-3,N-1)`. Its constant pool, full child frame and final result frame are counted. A prefix certificate allows the supplied alternating vector to depend arbitrarily on both original operands; all variable products still use separate linear coordinates of those original operands.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `thm:two-call`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpScalarImaginary.lean](SharpScalarImaginary.lean).

Definitions and structures: [SharpScalarImaginaryInput](SharpScalarImaginary.lean#L36), [SharpScalarImaginaryRegisters](SharpScalarImaginary.lean#L39), [sharpScalarImaginaryChildFrame](SharpScalarImaginary.lean#L43), [sharpScalarImaginaryFinalFrame](SharpScalarImaginary.lean#L47), [sharpScalarImaginaryChildInputs](SharpScalarImaginary.lean#L51), [sharpScalarImaginaryFinalInputs](SharpScalarImaginary.lean#L56), [sharpScalarImaginaryRow](SharpScalarImaginary.lean#L62), [sharpScalarImaginaryCall](SharpScalarImaginary.lean#L69), [sharpScalarImaginaryFinal](SharpScalarImaginary.lean#L75), [sharpScalarImaginarySchedule](SharpScalarImaginary.lean#L82), [sharpScalarImaginaryValue](SharpScalarImaginary.lean#L90), [sharpScalarImaginaryProgram](SharpScalarImaginary.lean#L97).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [SharpScalarImaginaryPlacements](SharpScalarImaginary.lean#L107), [SharpScalarImaginaryFinalCounts](SharpScalarImaginary.lean#L113), [SharpScalarImaginaryScheduleCorrect](SharpScalarImaginary.lean#L121), [SharpScalarImaginarySeparatedFrom](SharpScalarImaginary.lean#L133), [SharpScalarImaginaryProgramCorrect](SharpScalarImaginary.lean#L142), [SharpScalarImaginaryProgramResources](SharpScalarImaginary.lean#L148).

Proof locations: [proofs/SharpScalarImaginary.lean](../../proofs/2609.11588/SharpScalarImaginary.lean)

Direct project dependencies: [specs/SharpResidual.lean](SharpResidual.lean)

Direct dependents: [proofs/SharpScalarImaginary.lean](../../proofs/2609.11588/SharpScalarImaginary.lean), [specs/PackedReconstruction.lean](PackedReconstruction.lean), [specs/SharpMultiplication.lean](SharpMultiplication.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpScalarImaginary.lean](../../proofs/2609.11588/SharpScalarImaginary.lean).

Verifies **6** exact specification aliases: [SharpScalarImaginaryPlacements](SharpScalarImaginary.lean#L107), [SharpScalarImaginaryFinalCounts](SharpScalarImaginary.lean#L113), [SharpScalarImaginaryScheduleCorrect](SharpScalarImaginary.lean#L121), [SharpScalarImaginarySeparatedFrom](SharpScalarImaginary.lean#L133), [SharpScalarImaginaryProgramCorrect](SharpScalarImaginary.lean#L142), [SharpScalarImaginaryProgramResources](SharpScalarImaginary.lean#L148).

Direct project dependencies: [proofs/SharpResidual.lean](../../proofs/2609.11588/SharpResidual.lean), [specs/SharpScalarImaginary.lean](SharpScalarImaginary.lean)

Direct dependents: [proofs/PackedReconstruction.lean](../../proofs/2609.11588/PackedReconstruction.lean), [proofs/SharpMultiplication.lean](../../proofs/2609.11588/SharpMultiplication.lean), [proofs.lean](../../proofs.lean)

<a id="file-75"></a>
### 75. StandardComplexKernel

**Purpose:** The complete standard complex kernel with the octonion leaf.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.2, its complex kernels `C_k`, level-two direct evaluation, level-three octonion base case, and the exact complex-node recurrences.

The public arrays contain the real and imaginary parts of precisely the `2^k-1` nonunit tower coordinates. All recursive calls expand into actual programs. The exact source-address equivalences connect the split nodes and the seven-coordinate leaf to this common basis. The zero unit coefficient is inserted only when decoding results.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardComplexKernel.lean](StandardComplexKernel.lean).

Definitions and structures: [standardComplexArray](StandardComplexKernel.lean#L32), [StandardComplexKernelChoices](StandardComplexKernel.lean#L37), [StandardComplexKernelProgram](StandardComplexKernel.lean#L42), [standardComplexKernelOperand](StandardComplexKernel.lean#L55), [standardComplexKernelReadInput](StandardComplexKernel.lean#L59), [standardComplexKernelRelabel](StandardComplexKernel.lean#L65), [standardComplexKernelZero](StandardComplexKernel.lean#L73), [standardComplexKernelNode](StandardComplexKernel.lean#L77), [standardComplexKernelProgram](StandardComplexKernel.lean#L83), [standardComplexKernelChildInput](StandardComplexKernel.lean#L94), [standardComplexKernelNodeValue](StandardComplexKernel.lean#L101).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [StandardComplexKernelChoicesExist](StandardComplexKernel.lean#L114), [StandardPairingWeights](StandardComplexKernel.lean#L117), [StandardNonrecursiveBridge](StandardComplexKernel.lean#L122), [StandardComplexKernelRelabelDecode](StandardComplexKernel.lean#L127), [StandardComplexKernelReadDecode](StandardComplexKernel.lean#L136), [StandardComplexKernelZeroCorrect](StandardComplexKernel.lean#L144), [StandardComplexKernelChildDecode](StandardComplexKernel.lean#L155), [StandardComplexKernelNodeDecode](StandardComplexKernel.lean#L165), [StandardComplexKernelNodeCounts](StandardComplexKernel.lean#L173), [StandardComplexKernelNodeAlternating](StandardComplexKernel.lean#L184), [StandardComplexKernelProgramAlternating](StandardComplexKernel.lean#L195), [StandardComplexKernelSmallCounts](StandardComplexKernel.lean#L202), [StandardComplexKernelRecurrences](StandardComplexKernel.lean#L216), [StandardComplexKernelStorage](StandardComplexKernel.lean#L229).

Proof locations: [proofs/StandardComplexKernel.lean](../../proofs/2609.11588/StandardComplexKernel.lean)

Direct project dependencies: [specs/OctonionCoordinates.lean](OctonionCoordinates.lean), [specs/PackedKernel.lean](PackedKernel.lean), [specs/StandardComplexNode.lean](StandardComplexNode.lean)

Direct dependents: [proofs/StandardComplexKernel.lean](../../proofs/2609.11588/StandardComplexKernel.lean), [specs/StandardComplexCounts.lean](StandardComplexCounts.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardComplexKernel.lean](../../proofs/2609.11588/StandardComplexKernel.lean).

Verifies **14** exact specification aliases: [StandardComplexKernelChoicesExist](StandardComplexKernel.lean#L114), [StandardPairingWeights](StandardComplexKernel.lean#L117), [StandardNonrecursiveBridge](StandardComplexKernel.lean#L122), [StandardComplexKernelRelabelDecode](StandardComplexKernel.lean#L127), [StandardComplexKernelReadDecode](StandardComplexKernel.lean#L136), [StandardComplexKernelZeroCorrect](StandardComplexKernel.lean#L144), [StandardComplexKernelChildDecode](StandardComplexKernel.lean#L155), [StandardComplexKernelNodeDecode](StandardComplexKernel.lean#L165), [StandardComplexKernelNodeCounts](StandardComplexKernel.lean#L173), [StandardComplexKernelNodeAlternating](StandardComplexKernel.lean#L184), [StandardComplexKernelProgramAlternating](StandardComplexKernel.lean#L195), [StandardComplexKernelSmallCounts](StandardComplexKernel.lean#L202), [StandardComplexKernelRecurrences](StandardComplexKernel.lean#L216), [StandardComplexKernelStorage](StandardComplexKernel.lean#L229).

Direct project dependencies: [proofs/OctonionCoordinates.lean](../../proofs/2609.11588/OctonionCoordinates.lean), [proofs/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean), [proofs/StandardComplexNode.lean](../../proofs/2609.11588/StandardComplexNode.lean), [specs/StandardComplexKernel.lean](StandardComplexKernel.lean)

Direct dependents: [proofs/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean), [proofs/StandardComplexCounts.lean](../../proofs/2609.11588/StandardComplexCounts.lean), [proofs.lean](../../proofs.lean)

<a id="file-76"></a>
### 76. PackedOneRoot

**Purpose:** The complete one-call root family in the source coordinates.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `cor:one-call`, the one-call branch of `AltR_n` in Algorithm `alg:multiplication`, Theorem `thm:arithmetic`, equation `eq:one-call-counts`, and Proposition `prop:workspace`. Only the root uses the two recovery maps; every lower coefficient-kernel node still uses the verified two-call algorithm. The two root operands have coefficients in `R`.

The actual plus-only step calls the complete sharp level-`n-1` coefficient kernel exactly once. Levels zero and one return zero, and level two directly evaluates `B_2` over `R`. No recovery-map hypothesis or square root is used by those direct base cases.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `prop:workspace`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/PackedOneRoot.lean](PackedOneRoot.lean).

Definitions and structures: [PackedOneRootData](PackedOneRoot.lean#L34), [OneRootRecoveryAt](PackedOneRoot.lean#L42), [OneRootRecovery](PackedOneRoot.lean#L48), [packedOneRootStepData](PackedOneRoot.lean#L53), [packedOneRootNode](PackedOneRoot.lean#L65), [packedOneRootProgram](PackedOneRoot.lean#L71), [packedOneRootChildInput](PackedOneRoot.lean#L80), [packedOneRootChildResult](PackedOneRoot.lean#L87), [packedOneRootNodeValue](PackedOneRoot.lean#L95), [packedOneRootStorageConstant](PackedOneRoot.lean#L105).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [PackedOneRootUnpackValue](PackedOneRoot.lean#L113), [PackedOneRootChildDecode](PackedOneRoot.lean#L122), [PackedOneRootNodeCorrect](PackedOneRoot.lean#L131), [PackedOneRootChildCorrect](PackedOneRoot.lean#L137), [PackedOneRootProgramCorrectAt](PackedOneRoot.lean#L153), [PackedOneRootProgramCorrect](PackedOneRoot.lean#L165), [PackedOneRootProgramSeparated](PackedOneRoot.lean#L176), [PackedOneRootProgramVariableProducts](PackedOneRoot.lean#L181), [PackedOneRootProgramLinearBounds](PackedOneRoot.lean#L187), [PackedOneRootProgramStorage](PackedOneRoot.lean#L194).

Proof locations: [proofs/PackedOneRoot.lean](../../proofs/2609.11588/PackedOneRoot.lean)

Direct project dependencies: [specs/PackedRoot.lean](PackedRoot.lean), [specs/SharpOneRoot.lean](SharpOneRoot.lean)

Direct dependents: [proofs/PackedOneRoot.lean](../../proofs/2609.11588/PackedOneRoot.lean), [specs/BranchRoot.lean](BranchRoot.lean), [specs/PackedOneMultiplication.lean](PackedOneMultiplication.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedOneRoot.lean](../../proofs/2609.11588/PackedOneRoot.lean).

Verifies **10** exact specification aliases: [PackedOneRootUnpackValue](PackedOneRoot.lean#L113), [PackedOneRootChildDecode](PackedOneRoot.lean#L122), [PackedOneRootNodeCorrect](PackedOneRoot.lean#L131), [PackedOneRootChildCorrect](PackedOneRoot.lean#L137), [PackedOneRootProgramCorrectAt](PackedOneRoot.lean#L153), [PackedOneRootProgramCorrect](PackedOneRoot.lean#L165), [PackedOneRootProgramSeparated](PackedOneRoot.lean#L176), [PackedOneRootProgramVariableProducts](PackedOneRoot.lean#L181), [PackedOneRootProgramLinearBounds](PackedOneRoot.lean#L187), [PackedOneRootProgramStorage](PackedOneRoot.lean#L194).

Direct project dependencies: [proofs/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean), [proofs/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean), [specs/PackedOneRoot.lean](PackedOneRoot.lean)

Direct dependents: [proofs/BranchRoot.lean](../../proofs/2609.11588/BranchRoot.lean), [proofs/PackedOneMultiplication.lean](../../proofs/2609.11588/PackedOneMultiplication.lean), [proofs.lean](../../proofs.lean)

<a id="file-77"></a>
### 77. PackedReconstruction

**Purpose:** Sharp reconstruction in the original tower coordinates.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Proposition `prop:scalar--imaginary`, equation `eq:scalar--imaginary`, and the reconstruction row of the arithmetic-count proof. The scalar coordinate is the all-false word, and the other coordinates form `NonunitIndex n`, of size `2^n-1`.

The correctness theorem supplies the already evaluated alternating vector through explicit input ports. It proves that the counted reconstruction program gives actual tower multiplication; it does not count that supplied vector as free in a full multiplication algorithm. Its computation remains the optimized root's separate obligation. The level-one omission of the zero alternating vector is a separate optimization.

**Supports source results through imports:** `thm:intro-main`, `prop:scalar--imaginary`, `eq:scalar--imaginary`, `thm:two-call`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PackedReconstruction.lean](PackedReconstruction.lean).

Definitions and structures: [scalarVectorFullIndex](PackedReconstruction.lean#L36), [packScalarVector](PackedReconstruction.lean#L41), [unpackScalarVector](PackedReconstruction.lean#L46), [packedReconstructionProgram](PackedReconstruction.lean#L51), [packedReconstructionInput](PackedReconstruction.lean#L58).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [ScalarVectorPackingInverse](PackedReconstruction.lean#L67), [ReconstructionNonunitPairing](PackedReconstruction.lean#L73), [SharpReconstructionBridge](PackedReconstruction.lean#L79), [PackedReconstructionProgramCorrect](PackedReconstruction.lean#L87), [PackedReconstructionProgramResources](PackedReconstruction.lean#L94).

Proof locations: [proofs/PackedReconstruction.lean](../../proofs/2609.11588/PackedReconstruction.lean)

Direct project dependencies: [specs/PackedNonrecursive.lean](PackedNonrecursive.lean), [specs/SharpScalarImaginary.lean](SharpScalarImaginary.lean)

Direct dependents: [proofs/PackedReconstruction.lean](../../proofs/2609.11588/PackedReconstruction.lean), [specs/PackedMultiplication.lean](PackedMultiplication.lean), [specs/ParameterizedBenchmarkRank.lean](ParameterizedBenchmarkRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedReconstruction.lean](../../proofs/2609.11588/PackedReconstruction.lean).

Verifies **5** exact specification aliases: [ScalarVectorPackingInverse](PackedReconstruction.lean#L67), [ReconstructionNonunitPairing](PackedReconstruction.lean#L73), [SharpReconstructionBridge](PackedReconstruction.lean#L79), [PackedReconstructionProgramCorrect](PackedReconstruction.lean#L87), [PackedReconstructionProgramResources](PackedReconstruction.lean#L94).

Direct project dependencies: [proofs/PackedNonrecursive.lean](../../proofs/2609.11588/PackedNonrecursive.lean), [proofs/SharpScalarImaginary.lean](../../proofs/2609.11588/SharpScalarImaginary.lean), [specs/PackedReconstruction.lean](PackedReconstruction.lean)

Direct dependents: [proofs/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean), [proofs/ParameterizedBenchmarkRank.lean](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-78"></a>
### 78. SharpMultiplication

**Purpose:** Actual composition of an alternating root and reconstruction.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), `Mul_n` in Algorithm `alg:multiplication`, equation `eq:scalar--imaginary`, the reconstruction counts in Theorem `thm:arithmetic`, and the separation proof of Corollary `thm:rank`.

The supplied child is an actual program on the nonunit imaginary coordinates. Its complete initialized execution is included before reconstruction reads its output. The reconstruction's original operand ports still read the external inputs, so its variable products remain separated even though the saved child result depends on both operands.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `thm:two-call`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/SharpMultiplication.lean](SharpMultiplication.lean).

Definitions and structures: [SharpMultiplicationRegisters](SharpMultiplication.lean#L33), [SharpMultiplicationPool](SharpMultiplication.lean#L38), [sharpMultiplicationChildInputs](SharpMultiplication.lean#L43), [sharpMultiplicationReconstructionInputs](SharpMultiplication.lean#L49), [sharpMultiplicationChildCall](SharpMultiplication.lean#L55), [sharpMultiplicationReconstruction](SharpMultiplication.lean#L62), [sharpMultiplicationSchedule](SharpMultiplication.lean#L69), [sharpMultiplicationValue](SharpMultiplication.lean#L75), [sharpMultiplicationProgram](SharpMultiplication.lean#L82).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [SharpMultiplicationPlacements](SharpMultiplication.lean#L93), [SharpMultiplicationReconstructionCounts](SharpMultiplication.lean#L102), [SharpMultiplicationScheduleCorrect](SharpMultiplication.lean#L110), [SharpMultiplicationProgramCorrect](SharpMultiplication.lean#L120), [SharpMultiplicationProgramCounts](SharpMultiplication.lean#L126), [SharpMultiplicationProgramSeparated](SharpMultiplication.lean#L135).

Proof locations: [proofs/SharpMultiplication.lean](../../proofs/2609.11588/SharpMultiplication.lean)

Direct project dependencies: [specs/SharpScalarImaginary.lean](SharpScalarImaginary.lean)

Direct dependents: [proofs/SharpMultiplication.lean](../../proofs/2609.11588/SharpMultiplication.lean), [specs/PackedMultiplication.lean](PackedMultiplication.lean), [specs/StandardReconstructionFine.lean](StandardReconstructionFine.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpMultiplication.lean](../../proofs/2609.11588/SharpMultiplication.lean).

Verifies **6** exact specification aliases: [SharpMultiplicationPlacements](SharpMultiplication.lean#L93), [SharpMultiplicationReconstructionCounts](SharpMultiplication.lean#L102), [SharpMultiplicationScheduleCorrect](SharpMultiplication.lean#L110), [SharpMultiplicationProgramCorrect](SharpMultiplication.lean#L120), [SharpMultiplicationProgramCounts](SharpMultiplication.lean#L126), [SharpMultiplicationProgramSeparated](SharpMultiplication.lean#L135).

Direct project dependencies: [proofs/SharpScalarImaginary.lean](../../proofs/2609.11588/SharpScalarImaginary.lean), [specs/SharpMultiplication.lean](SharpMultiplication.lean)

Direct dependents: [proofs/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean), [proofs/StandardReconstructionFine.lean](../../proofs/2609.11588/StandardReconstructionFine.lean), [proofs.lean](../../proofs.lean)

<a id="file-79"></a>
### 79. StandardComplexCounts

**Purpose:** Closed counts of the actual standard complex kernel.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), proof of Proposition 4.2, the displayed closed formulas for `M_k,P_k,H_k`. The counters belong to the complete actual recursive program with its executed 243-operation octonion leaf. Integer subtraction in the printed coefficients is interpreted literally. Exponents are natural numbers under the explicit hypothesis `k≥3`.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardComplexCounts.lean](StandardComplexCounts.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:real-counts](../../sources/2609.11588/main.tex#L2220): [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26), [StandardComplexKernelFineTotal](StandardComplexCounts.lean#L37).
- [eq:kernel-counts](../../sources/2609.11588/main.tex#L2274): [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26), [StandardComplexKernelFineTotal](StandardComplexCounts.lean#L37).
- [Real multiplication counts over ℂ at N=1024](../../sources/2609.11588/main.tex#L1640): [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26).

Exact cited-source witnesses in this file:

- [Proposition 4.2](../../sources/literature/FastCD2026/paper.pdf#page=10): [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26).

Exact statement coverage: **2/2** aliases have proofs.

Statements: [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26), [StandardComplexKernelFineTotal](StandardComplexCounts.lean#L37).

Proof locations: [proofs/StandardComplexCounts.lean](../../proofs/2609.11588/StandardComplexCounts.lean)

Direct project dependencies: [specs/StandardComplexKernel.lean](StandardComplexKernel.lean)

Direct dependents: [proofs/StandardComplexCounts.lean](../../proofs/2609.11588/StandardComplexCounts.lean), [specs/StandardRealRoot.lean](StandardRealRoot.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardComplexCounts.lean](../../proofs/2609.11588/StandardComplexCounts.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:real-counts](../../sources/2609.11588/main.tex#L2220): [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26), [StandardComplexKernelFineTotal](StandardComplexCounts.lean#L37).
- [eq:kernel-counts](../../sources/2609.11588/main.tex#L2274): [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26), [StandardComplexKernelFineTotal](StandardComplexCounts.lean#L37).
- [Real multiplication counts over ℂ at N=1024](../../sources/2609.11588/main.tex#L1640): [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26).

Exact cited-source witnesses in this file:

- [Proposition 4.2](../../sources/literature/FastCD2026/paper.pdf#page=10): [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26).

Verifies **2** exact specification aliases: [StandardComplexKernelClosedCounts](StandardComplexCounts.lean#L26), [StandardComplexKernelFineTotal](StandardComplexCounts.lean#L37).

Direct project dependencies: [proofs/StandardComplexKernel.lean](../../proofs/2609.11588/StandardComplexKernel.lean), [specs/StandardComplexCounts.lean](StandardComplexCounts.lean)

Direct dependents: [proofs/StandardRealRoot.lean](../../proofs/2609.11588/StandardRealRoot.lean), [proofs.lean](../../proofs.lean)

<a id="file-80"></a>
### 80. BranchRoot

**Purpose:** The branching base-ring routine `AltR_n`.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication` (the routine `AltR_n` with its three branches), Corollary `cor:one-call` and the paragraph following it, Proposition `prop:correctness`, the paragraph "The `R`-valued calls" in the proof of Theorem `thm:arithmetic`, and the proof of Proposition `prop:workspace`.

For operands with coefficients in `R`, a call to `AltR_k` with `k ≥ 3` evaluates `B_k` over `R` and then takes one of three branches: the one-call root of Corollary `cor:one-call` when its maps `π₀,π₁` are given; two calls to `AltR_{k-1}` on `u ± ρ_k s`, `v ± ρ_k t` over `R` when `ρ_k ∈ R`; and otherwise two calls to the kernel `AltC_{k-1}` over `S` followed by `π`. A branch choice is fixed for every level together with the other data, before the level `n` of a product.

The first part states the algorithm on coordinate values and Proposition `prop:correctness` for it. The second part builds the actual arithmetic program. Its base-ring branch is the verified sharp root step over the dimension-one coefficient model of `R` over itself, with `π` the identity and the recursive base-ring program as its child. The other two branches are the verified one-call and two-call root nodes over `S`.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `eq:coefficient-hypothesis`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:root-bound`, `thm:rank`, `eq:general-rank-bound`, `prop:workspace`.

**Specification file:** [specs/2609.11588/BranchRoot.lean](BranchRoot.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [BranchRootAlternatingCorrect](BranchRoot.lean#L243), [BranchRootMultiplyCorrect](BranchRoot.lean#L252), [BranchRootProgramCorrect](BranchRoot.lean#L311), [SourceRootPolicyAdmissible](BranchRoot.lean#L232).
- [thm:arithmetic](../../sources/2609.11588/main.tex#L804): [BranchBaseNodeCounts](BranchRoot.lean#L287), [BranchRootProgramVariableProducts](BranchRoot.lean#L330), [BranchRootProgramLinearBounds](BranchRoot.lean#L337).
- [prop:workspace](../../sources/2609.11588/main.tex#L1278): [BranchRootProgramStorage](BranchRoot.lean#L347).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [BranchRootAlternatingCorrect](BranchRoot.lean#L243), [BranchRootMultiplyCorrect](BranchRoot.lean#L252), [BranchRootProgramCorrect](BranchRoot.lean#L311), [SourceRootPolicyAdmissible](BranchRoot.lean#L232).

Definitions and structures: [RootBranch](BranchRoot.lean#L47), [RootBranch](BranchRoot.lean#L56), [AdmissibleRootPolicy](BranchRoot.lean#L64), [sourceRootPolicy](BranchRoot.lean#L71), [branchRootAlternating](BranchRoot.lean#L89), [branchRootMultiply](BranchRoot.lean#L128), [baseRingModel](BranchRoot.lean#L136), [baseRingUnit](BranchRoot.lean#L146), [branchBaseStepData](BranchRoot.lean#L155), [branchBaseNode](BranchRoot.lean#L172), [branchBaseChildInput](BranchRoot.lean#L179), [branchOneData](BranchRoot.lean#L189), [branchRootNode](BranchRoot.lean#L199), [branchRootProgram](BranchRoot.lean#L211), [branchRootStorageConstant](BranchRoot.lean#L223).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [SourceRootPolicyAdmissible](BranchRoot.lean#L232), [BranchRootAlternatingCorrect](BranchRoot.lean#L243), [BranchRootMultiplyCorrect](BranchRoot.lean#L252), [BaseRingDecode](BranchRoot.lean#L260), [BranchBaseChildDecode](BranchRoot.lean#L265), [BranchBaseNodeCorrect](BranchRoot.lean#L274), [BranchBaseNodeCounts](BranchRoot.lean#L287), [BranchBaseNodeStorage](BranchRoot.lean#L298), [BranchBaseNodeSeparated](BranchRoot.lean#L304), [BranchRootProgramCorrect](BranchRoot.lean#L311), [BranchRootProgramSeparated](BranchRoot.lean#L323), [BranchRootProgramVariableProducts](BranchRoot.lean#L330), [BranchRootProgramLinearBounds](BranchRoot.lean#L337), [BranchRootProgramStorage](BranchRoot.lean#L347).

Proof locations: [proofs/BranchRoot.lean](../../proofs/2609.11588/BranchRoot.lean)

Direct project dependencies: [specs/PackedOneRoot.lean](PackedOneRoot.lean)

Direct dependents: [proofs/BranchRoot.lean](../../proofs/2609.11588/BranchRoot.lean), [specs/BranchMultiplication.lean](BranchMultiplication.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/BranchRoot.lean](../../proofs/2609.11588/BranchRoot.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [BranchRootAlternatingCorrect](BranchRoot.lean#L243), [BranchRootMultiplyCorrect](BranchRoot.lean#L252), [BranchRootProgramCorrect](BranchRoot.lean#L311), [SourceRootPolicyAdmissible](BranchRoot.lean#L232).
- [thm:arithmetic](../../sources/2609.11588/main.tex#L804): [BranchBaseNodeCounts](BranchRoot.lean#L287), [BranchRootProgramVariableProducts](BranchRoot.lean#L330), [BranchRootProgramLinearBounds](BranchRoot.lean#L337).
- [prop:workspace](../../sources/2609.11588/main.tex#L1278): [BranchRootProgramStorage](BranchRoot.lean#L347).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [BranchRootAlternatingCorrect](BranchRoot.lean#L243), [BranchRootMultiplyCorrect](BranchRoot.lean#L252), [BranchRootProgramCorrect](BranchRoot.lean#L311), [SourceRootPolicyAdmissible](BranchRoot.lean#L232).

Verifies **14** exact specification aliases: [SourceRootPolicyAdmissible](BranchRoot.lean#L232), [BranchRootAlternatingCorrect](BranchRoot.lean#L243), [BranchRootMultiplyCorrect](BranchRoot.lean#L252), [BaseRingDecode](BranchRoot.lean#L260), [BranchBaseChildDecode](BranchRoot.lean#L265), [BranchBaseNodeCorrect](BranchRoot.lean#L274), [BranchBaseNodeCounts](BranchRoot.lean#L287), [BranchBaseNodeStorage](BranchRoot.lean#L298), [BranchBaseNodeSeparated](BranchRoot.lean#L304), [BranchRootProgramCorrect](BranchRoot.lean#L311), [BranchRootProgramSeparated](BranchRoot.lean#L323), [BranchRootProgramVariableProducts](BranchRoot.lean#L330), [BranchRootProgramLinearBounds](BranchRoot.lean#L337), [BranchRootProgramStorage](BranchRoot.lean#L347).

Direct project dependencies: [proofs/PackedOneRoot.lean](../../proofs/2609.11588/PackedOneRoot.lean), [specs/BranchRoot.lean](BranchRoot.lean)

Direct dependents: [proofs/BranchMultiplication.lean](../../proofs/2609.11588/BranchMultiplication.lean), [proofs.lean](../../proofs.lean)

<a id="file-81"></a>
### 81. PackedMultiplication

**Purpose:** Sharp multiplication with an actually evaluated alternating root.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication`, Proposition `prop:correctness`, Theorem `thm:arithmetic`, Corollary `thm:rank`, and Proposition `prop:workspace`.

At levels at least two this family includes the complete optimized two-call root, followed by scalar-imaginary reconstruction. Level one uses only scalar/mixed reconstruction and omits the addition of a zero alternating vector. Level zero uses one scalar product. The counters below are the evaluation counters with a prepared fixed pool. The separately charged pairing-weight preparation is not part of this definition; the product/rank formulas are unaffected by that preparation, which contains no variable products.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `thm:two-call`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `prop:workspace`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/PackedMultiplication.lean](PackedMultiplication.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90).
- [Actual full-product reconstruction overhead and prepared-weight accounting](../../sources/2609.11588/main.tex#L954): [PackedMultiplicationProgramCounts](PackedMultiplication.lean#L104).

Definitions and structures: [scalarVectorReadIndex](PackedMultiplication.lean#L37), [packedMultiplicationZero](PackedMultiplication.lean#L42), [packedMultiplicationOne](PackedMultiplication.lean#L47), [packedMultiplicationProgram](PackedMultiplication.lean#L54).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [PackedMultiplicationZeroCorrect](PackedMultiplication.lean#L66), [PackedMultiplicationOneCorrect](PackedMultiplication.lean#L78), [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90), [PackedMultiplicationProgramSeparated](PackedMultiplication.lean#L99), [PackedMultiplicationProgramCounts](PackedMultiplication.lean#L104), [PackedMultiplicationProgramVariableProducts](PackedMultiplication.lean#L114), [PackedMultiplicationEvaluationLinearBounds](PackedMultiplication.lean#L119), [PackedMultiplicationProgramStorage](PackedMultiplication.lean#L126), [PackedMultiplicationBilinearRank](PackedMultiplication.lean#L133), [PackedMultiplicationBilinearRankOne](PackedMultiplication.lean#L141), [PackedMultiplicationQuadraticRank](PackedMultiplication.lean#L148).

Proof locations: [proofs/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean)

Direct project dependencies: [specs/PackedReconstruction.lean](PackedReconstruction.lean), [specs/PackedRoot.lean](PackedRoot.lean), [specs/SharpMultiplication.lean](SharpMultiplication.lean), [specs/Arithmetic/Bilinear.lean](../Arithmetic/Bilinear.lean)

Direct dependents: [proofs/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean), [specs/PackedOneMultiplication.lean](PackedOneMultiplication.lean), [specs/StandardMultiplication.lean](StandardMultiplication.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90).
- [Actual full-product reconstruction overhead and prepared-weight accounting](../../sources/2609.11588/main.tex#L954): [PackedMultiplicationProgramCounts](PackedMultiplication.lean#L104).

Verifies **11** exact specification aliases: [PackedMultiplicationZeroCorrect](PackedMultiplication.lean#L66), [PackedMultiplicationOneCorrect](PackedMultiplication.lean#L78), [PackedMultiplicationProgramCorrect](PackedMultiplication.lean#L90), [PackedMultiplicationProgramSeparated](PackedMultiplication.lean#L99), [PackedMultiplicationProgramCounts](PackedMultiplication.lean#L104), [PackedMultiplicationProgramVariableProducts](PackedMultiplication.lean#L114), [PackedMultiplicationEvaluationLinearBounds](PackedMultiplication.lean#L119), [PackedMultiplicationProgramStorage](PackedMultiplication.lean#L126), [PackedMultiplicationBilinearRank](PackedMultiplication.lean#L133), [PackedMultiplicationBilinearRankOne](PackedMultiplication.lean#L141), [PackedMultiplicationQuadraticRank](PackedMultiplication.lean#L148).

Direct project dependencies: [proofs/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [proofs/PackedReconstruction.lean](../../proofs/2609.11588/PackedReconstruction.lean), [proofs/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean), [proofs/SharpMultiplication.lean](../../proofs/2609.11588/SharpMultiplication.lean), [specs/PackedMultiplication.lean](PackedMultiplication.lean)

Direct dependents: [proofs/PackedOneMultiplication.lean](../../proofs/2609.11588/PackedOneMultiplication.lean), [proofs/StandardMultiplication.lean](../../proofs/2609.11588/StandardMultiplication.lean), [proofs/LoopAlgebras/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-82"></a>
### 82. StandardRealRoot

**Purpose:** The actual one-call real root of the standard benchmark.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Corollary 2.1 and the real-root paragraph of Proposition 4.2. The operands `u+is,v+it` are formed by interleaving their original real coordinates, using copies only. Exactly one complete complex child is executed. Its real and imaginary parts are selected by copies and passed to the already specified final vector updates `(F+Re Z,λ,G-Im Z)`.

The independent standard real nonrecursive call is charged once. All initialized frames, output copies, and shared fixed pools are included, so there is no uncharged coefficient preparation or recovery.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardRealRoot.lean](StandardRealRoot.lean).

Definitions and structures: [standardRealRootChildInput](StandardRealRoot.lean#L34), [standardRealRootPreparationMap](StandardRealRoot.lean#L38), [standardRealRootPreparationRows](StandardRealRoot.lean#L43), [standardRealRootPreparationProgram](StandardRealRoot.lean#L48), [standardRealRootSelectedChild](StandardRealRoot.lean#L54), [standardRealRootRecursiveProgram](StandardRealRoot.lean#L59), [standardRealRootProgram](StandardRealRoot.lean#L65), [standardRealRootValue](StandardRealRoot.lean#L72).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [StandardRealRootPreparationCorrect](StandardRealRoot.lean#L82), [StandardRealRootInputComplex](StandardRealRoot.lean#L90), [StandardRealRootPreparationCounts](StandardRealRoot.lean#L97), [StandardRealRootRecursiveCorrect](StandardRealRoot.lean#L106), [StandardRealRootRecursiveCounts](StandardRealRoot.lean#L112), [StandardRealRootFinalFine](StandardRealRoot.lean#L121), [StandardRealRootCorrect](StandardRealRoot.lean#L127), [StandardRealRootCounts](StandardRealRoot.lean#L133), [StandardRealRootSeparated](StandardRealRoot.lean#L143).

Proof locations: [proofs/StandardRealRoot.lean](../../proofs/2609.11588/StandardRealRoot.lean)

Direct project dependencies: [specs/SharpOneRoot.lean](SharpOneRoot.lean), [specs/StandardComplexCounts.lean](StandardComplexCounts.lean)

Direct dependents: [proofs/StandardRealRoot.lean](../../proofs/2609.11588/StandardRealRoot.lean), [specs/StandardRealKernel.lean](StandardRealKernel.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardRealRoot.lean](../../proofs/2609.11588/StandardRealRoot.lean).

Verifies **9** exact specification aliases: [StandardRealRootPreparationCorrect](StandardRealRoot.lean#L82), [StandardRealRootInputComplex](StandardRealRoot.lean#L90), [StandardRealRootPreparationCounts](StandardRealRoot.lean#L97), [StandardRealRootRecursiveCorrect](StandardRealRoot.lean#L106), [StandardRealRootRecursiveCounts](StandardRealRoot.lean#L112), [StandardRealRootFinalFine](StandardRealRoot.lean#L121), [StandardRealRootCorrect](StandardRealRoot.lean#L127), [StandardRealRootCounts](StandardRealRoot.lean#L133), [StandardRealRootSeparated](StandardRealRoot.lean#L143).

Direct project dependencies: [proofs/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean), [proofs/StandardComplexCounts.lean](../../proofs/2609.11588/StandardComplexCounts.lean), [specs/StandardRealRoot.lean](StandardRealRoot.lean)

Direct dependents: [proofs/StandardRealKernel.lean](../../proofs/2609.11588/StandardRealKernel.lean), [proofs.lean](../../proofs.lean)

<a id="file-83"></a>
### 83. StandardReconstructionFine

**Purpose:** Fine standard scalar-imaginary reconstruction.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.2, the reconstruction paragraph following the real-root count. All standard pairing weights are one. Thus the actual stored pool of the existing contraction and reconstruction programs has only free coefficients. No charged fixed products are added to the actual alternating child, even when that child contains charged halvings.

The existing programs' exact variable-product and addition counters give reconstruction overhead `(3m+1,3m,0)` for `m=N-1`.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardReconstructionFine.lean](StandardReconstructionFine.lean).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [StandardResidualPoolFree](StandardReconstructionFine.lean#L32), [StandardResidualFine](StandardReconstructionFine.lean#L37), [StandardReconstructionFine](StandardReconstructionFine.lean#L43), [StandardMultiplicationFine](StandardReconstructionFine.lean#L50).

Proof locations: [proofs/StandardReconstructionFine.lean](../../proofs/2609.11588/StandardReconstructionFine.lean)

Direct project dependencies: [specs/SharpMultiplication.lean](SharpMultiplication.lean), [specs/Arithmetic/FinePools.lean](../Arithmetic/FinePools.lean)

Direct dependents: [proofs/StandardReconstructionFine.lean](../../proofs/2609.11588/StandardReconstructionFine.lean), [specs/StandardMultiplication.lean](StandardMultiplication.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardReconstructionFine.lean](../../proofs/2609.11588/StandardReconstructionFine.lean).

Verifies **4** exact specification aliases: [StandardResidualPoolFree](StandardReconstructionFine.lean#L32), [StandardResidualFine](StandardReconstructionFine.lean#L37), [StandardReconstructionFine](StandardReconstructionFine.lean#L43), [StandardMultiplicationFine](StandardReconstructionFine.lean#L50).

Direct project dependencies: [proofs/SharpMultiplication.lean](../../proofs/2609.11588/SharpMultiplication.lean), [proofs/Arithmetic/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [specs/StandardReconstructionFine.lean](StandardReconstructionFine.lean)

Direct dependents: [proofs/StandardMultiplication.lean](../../proofs/2609.11588/StandardMultiplication.lean), [proofs.lean](../../proofs.lean)

<a id="file-84"></a>
### 84. PackedOneMultiplication

**Purpose:** Full multiplication with the source's one-call root.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `cor:one-call`, equation `eq:one-call-counts` in Theorem `thm:arithmetic`, equation `eq:one-call-rank-bound` in Corollary `thm:rank`, and equation `eq:field-one-call-bound` in Corollary `cor:field-real`.

This family runs the actual one-call root before reconstruction reads its saved output. Levels zero and one use the already proved direct scalar and scalar-imaginary programs; level two uses the direct `B_2` root and does not require recovery identities. At a higher level, only that top level's identities are required. The counters are evaluation counts with a prepared fixed pool; the separately charged weight-preparation linkage is additional.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `cor:one-call`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `prop:workspace`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/PackedOneMultiplication.lean](PackedOneMultiplication.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49).
- [Actual full-product reconstruction overhead and prepared-weight accounting](../../sources/2609.11588/main.tex#L954): [PackedOneMultiplicationProgramCounts](PackedOneMultiplication.lean#L64).

Definitions and structures: [packedOneMultiplicationProgram](PackedOneMultiplication.lean#L35).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49), [PackedOneMultiplicationProgramSeparated](PackedOneMultiplication.lean#L59), [PackedOneMultiplicationProgramCounts](PackedOneMultiplication.lean#L64), [PackedOneMultiplicationProgramVariableProducts](PackedOneMultiplication.lean#L74), [PackedOneMultiplicationEvaluationLinearBounds](PackedOneMultiplication.lean#L80), [PackedOneMultiplicationProgramStorage](PackedOneMultiplication.lean#L87), [PackedOneMultiplicationBilinearRank](PackedOneMultiplication.lean#L92), [OneCallProductBoundOne](PackedOneMultiplication.lean#L101), [PackedOneMultiplicationBilinearRankAll](PackedOneMultiplication.lean#L105), [QuadraticOneCallProductBudget](PackedOneMultiplication.lean#L114), [PackedOneMultiplicationQuadraticRank](PackedOneMultiplication.lean#L121).

Proof locations: [proofs/PackedOneMultiplication.lean](../../proofs/2609.11588/PackedOneMultiplication.lean)

Direct project dependencies: [specs/PackedMultiplication.lean](PackedMultiplication.lean), [specs/PackedOneRoot.lean](PackedOneRoot.lean)

Direct dependents: [proofs/PackedOneMultiplication.lean](../../proofs/2609.11588/PackedOneMultiplication.lean), [specs/SharpArithmetic.lean](SharpArithmetic.lean), [specs/SharpFields.lean](SharpFields.lean), [specs/LoopAlgebras/UniformSchedules.lean](../LoopAlgebras/UniformSchedules.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/PackedOneMultiplication.lean](../../proofs/2609.11588/PackedOneMultiplication.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49).
- [Actual full-product reconstruction overhead and prepared-weight accounting](../../sources/2609.11588/main.tex#L954): [PackedOneMultiplicationProgramCounts](PackedOneMultiplication.lean#L64).

Verifies **11** exact specification aliases: [PackedOneMultiplicationProgramCorrect](PackedOneMultiplication.lean#L49), [PackedOneMultiplicationProgramSeparated](PackedOneMultiplication.lean#L59), [PackedOneMultiplicationProgramCounts](PackedOneMultiplication.lean#L64), [PackedOneMultiplicationProgramVariableProducts](PackedOneMultiplication.lean#L74), [PackedOneMultiplicationEvaluationLinearBounds](PackedOneMultiplication.lean#L80), [PackedOneMultiplicationProgramStorage](PackedOneMultiplication.lean#L87), [PackedOneMultiplicationBilinearRank](PackedOneMultiplication.lean#L92), [OneCallProductBoundOne](PackedOneMultiplication.lean#L101), [PackedOneMultiplicationBilinearRankAll](PackedOneMultiplication.lean#L105), [QuadraticOneCallProductBudget](PackedOneMultiplication.lean#L114), [PackedOneMultiplicationQuadraticRank](PackedOneMultiplication.lean#L121).

Direct project dependencies: [proofs/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean), [proofs/PackedOneRoot.lean](../../proofs/2609.11588/PackedOneRoot.lean), [specs/PackedOneMultiplication.lean](PackedOneMultiplication.lean)

Direct dependents: [proofs/SharpArithmetic.lean](../../proofs/2609.11588/SharpArithmetic.lean), [proofs/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean), [proofs/LoopAlgebras/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-85"></a>
### 85. StandardRealKernel

**Purpose:** Standard real alternating-product family in the tower basis.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Corollary 2.1, Proposition 4.2's real-root paragraph, and the small-dimensional counts in its proof. Original real operands are supplied in the `2^n-1` nonunit coordinates. Direct levels zero, one and two do not execute a complex child. Every higher root executes exactly one complete complex kernel of the preceding level.

The exact source address layout is used on entry and exit. Recovery uses the actual real/imaginary output ports of that child; the identities below connect the copies and final updates to the source's one-call alternating-product formula.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardRealKernel.lean](StandardRealKernel.lean).

Definitions and structures: [standardRealKernelOperand](StandardRealKernel.lean#L31), [standardRealKernelChildInput](StandardRealKernel.lean#L36), [standardRealKernelNode](StandardRealKernel.lean#L42), [standardRealKernelProgram](StandardRealKernel.lean#L48), [standardRealKernelNodeValue](StandardRealKernel.lean#L58).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [StandardRealComplexRecovery](StandardRealKernel.lean#L70), [StandardRealKernelUnpackValue](StandardRealKernel.lean#L77), [StandardRealKernelChildDecode](StandardRealKernel.lean#L87), [StandardRealKernelNodeCorrect](StandardRealKernel.lean#L95), [StandardRealKernelNodeCounts](StandardRealKernel.lean#L102), [StandardRealKernelNodeAlternating](StandardRealKernel.lean#L112), [StandardRealKernelProgramAlternating](StandardRealKernel.lean#L123), [StandardRealKernelSmallCounts](StandardRealKernel.lean#L131), [StandardRealKernelRecursiveCounts](StandardRealKernel.lean#L145), [StandardRealKernelStorage](StandardRealKernel.lean#L159).

Proof locations: [proofs/StandardRealKernel.lean](../../proofs/2609.11588/StandardRealKernel.lean)

Direct project dependencies: [specs/PackedRoot.lean](PackedRoot.lean), [specs/StandardRealRoot.lean](StandardRealRoot.lean)

Direct dependents: [proofs/StandardRealKernel.lean](../../proofs/2609.11588/StandardRealKernel.lean), [specs/StandardMultiplication.lean](StandardMultiplication.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardRealKernel.lean](../../proofs/2609.11588/StandardRealKernel.lean).

Verifies **10** exact specification aliases: [StandardRealComplexRecovery](StandardRealKernel.lean#L70), [StandardRealKernelUnpackValue](StandardRealKernel.lean#L77), [StandardRealKernelChildDecode](StandardRealKernel.lean#L87), [StandardRealKernelNodeCorrect](StandardRealKernel.lean#L95), [StandardRealKernelNodeCounts](StandardRealKernel.lean#L102), [StandardRealKernelNodeAlternating](StandardRealKernel.lean#L112), [StandardRealKernelProgramAlternating](StandardRealKernel.lean#L123), [StandardRealKernelRecursiveCounts](StandardRealKernel.lean#L145), [StandardRealKernelSmallCounts](StandardRealKernel.lean#L131), [StandardRealKernelStorage](StandardRealKernel.lean#L159).

Direct project dependencies: [proofs/PackedRoot.lean](../../proofs/2609.11588/PackedRoot.lean), [proofs/StandardRealRoot.lean](../../proofs/2609.11588/StandardRealRoot.lean), [specs/StandardRealKernel.lean](StandardRealKernel.lean)

Direct dependents: [proofs/StandardMultiplication.lean](../../proofs/2609.11588/StandardMultiplication.lean), [proofs.lean](../../proofs.lean)

<a id="file-86"></a>
### 86. SharpArithmetic

**Purpose:** The source's complete sharp arithmetic bounds.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Theorem `thm:arithmetic`, equations `eq:general-arithmetic-counts` and `eq:one-call-counts`, and Proposition `prop:workspace`. The work counters include the actual weight-preparation program, actual installation of its output into the evaluation pool, and actual full multiplication.

Installation consists only of copies and fixed loads. Every pool entry equal to a lower-level pairing weight is bound to a value read from the executed top preparation, by PreparedWeights. Thus the evaluation counts and the preparation charge refer to one connected three-stage computation. All allocations are retained in the conservative storage budget used here.

The printed product polynomials use signed integer subtraction. The `A,E` bounds express the printed corrections `-4,-2` by adding `4,2` to the left, avoiding truncated natural-number expressions.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `eq:one-call-counts`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `prop:workspace`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/SharpArithmetic.lean](SharpArithmetic.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:arithmetic](../../sources/2609.11588/main.tex#L804): [SharpArithmeticSourceEvaluation](SharpArithmetic.lean#L118), [SharpOneArithmeticSourceEvaluation](SharpArithmetic.lean#L140), [SharpPreparedSmallCounts](SharpArithmetic.lean#L105).
- [prop:workspace](../../sources/2609.11588/main.tex#L1278): [SharpPreparedMultiplicationStorage](SharpArithmetic.lean#L92), [SharpPreparedOneMultiplicationStorage](SharpArithmetic.lean#L98).

Definitions and structures: [sharpPreparedMultiplication](SharpArithmetic.lean#L39), [sharpPreparedOneMultiplication](SharpArithmetic.lean#L43).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [SharpArithmeticCounts](SharpArithmetic.lean#L50), [SharpOneArithmeticCounts](SharpArithmetic.lean#L60), [SharpPreparedMultiplicationCorrect](SharpArithmetic.lean#L70), [SharpPreparedOneMultiplicationCorrect](SharpArithmetic.lean#L81), [SharpPreparedMultiplicationStorage](SharpArithmetic.lean#L92), [SharpPreparedOneMultiplicationStorage](SharpArithmetic.lean#L98), [SharpPreparedSmallCounts](SharpArithmetic.lean#L105), [SharpArithmeticSourceEvaluation](SharpArithmetic.lean#L118), [SharpOneArithmeticSourceEvaluation](SharpArithmetic.lean#L140).

Proof locations: [proofs/SharpArithmetic.lean](../../proofs/2609.11588/SharpArithmetic.lean)

Direct project dependencies: [specs/PackedOneMultiplication.lean](PackedOneMultiplication.lean), [specs/PreparedWeights.lean](PreparedWeights.lean)

Direct dependents: [proofs/SharpArithmetic.lean](../../proofs/2609.11588/SharpArithmetic.lean), [specs/BranchMultiplication.lean](BranchMultiplication.lean), [specs/SharpFields.lean](SharpFields.lean), [specs/SharpRank.lean](SharpRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpArithmetic.lean](../../proofs/2609.11588/SharpArithmetic.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:arithmetic](../../sources/2609.11588/main.tex#L804): [SharpArithmeticSourceEvaluation](SharpArithmetic.lean#L118), [SharpOneArithmeticSourceEvaluation](SharpArithmetic.lean#L140), [SharpPreparedSmallCounts](SharpArithmetic.lean#L105).
- [prop:workspace](../../sources/2609.11588/main.tex#L1278): [SharpPreparedMultiplicationStorage](SharpArithmetic.lean#L92), [SharpPreparedOneMultiplicationStorage](SharpArithmetic.lean#L98).

Verifies **9** exact specification aliases: [SharpArithmeticCounts](SharpArithmetic.lean#L50), [SharpOneArithmeticCounts](SharpArithmetic.lean#L60), [SharpPreparedMultiplicationCorrect](SharpArithmetic.lean#L70), [SharpPreparedOneMultiplicationCorrect](SharpArithmetic.lean#L81), [SharpPreparedMultiplicationStorage](SharpArithmetic.lean#L92), [SharpPreparedOneMultiplicationStorage](SharpArithmetic.lean#L98), [SharpPreparedSmallCounts](SharpArithmetic.lean#L105), [SharpArithmeticSourceEvaluation](SharpArithmetic.lean#L118), [SharpOneArithmeticSourceEvaluation](SharpArithmetic.lean#L140).

Direct project dependencies: [proofs/PackedOneMultiplication.lean](../../proofs/2609.11588/PackedOneMultiplication.lean), [proofs/PreparedWeights.lean](../../proofs/2609.11588/PreparedWeights.lean), [specs/SharpArithmetic.lean](SharpArithmetic.lean)

Direct dependents: [proofs/BranchMultiplication.lean](../../proofs/2609.11588/BranchMultiplication.lean), [proofs/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean), [proofs/SharpRank.lean](../../proofs/2609.11588/SharpRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-87"></a>
### 87. StandardMultiplication

**Purpose:** Complete standard real benchmark multiplication programs.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.2, the real root, reconstruction and small-dimensional cases. The actual one-call real alternating root is executed before the actual scalar-imaginary reconstruction. Both full child frames and their fixed pools are retained in the storage count.

The standard pairing weights are one. All charged fixed products therefore come from actual halvings inside the complex child. Level one omits the zero alternating vector; its two additions and four products are exactly the displayed direct formula.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardMultiplication.lean](StandardMultiplication.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:real-counts](../../sources/2609.11588/main.tex#L2220): [StandardMultiplicationCorrect](StandardMultiplication.lean#L46), [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68).
- [The counted standard-real schedule and its octonion base case](../../sources/2609.11588/main.tex#L2200): [StandardMultiplicationCorrect](StandardMultiplication.lean#L46), [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68).
- [tab:operation-counts](../../sources/2609.11588/main.tex#L2360): [StandardMultiplicationCorrect](StandardMultiplication.lean#L46).
- [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347): [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68).

Exact cited-source witnesses in this file:

- [Proposition 4.2](../../sources/literature/FastCD2026/paper.pdf#page=10): [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68), [StandardMultiplicationCorrect](StandardMultiplication.lean#L46).

Definitions and structures: [standardMultiplicationProgram](StandardMultiplication.lean#L32).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [StandardMultiplicationCorrect](StandardMultiplication.lean#L46), [StandardMultiplicationOverhead](StandardMultiplication.lean#L53), [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68), [StandardMultiplicationStorage](StandardMultiplication.lean#L87).

Proof locations: [proofs/StandardMultiplication.lean](../../proofs/2609.11588/StandardMultiplication.lean)

Direct project dependencies: [specs/PackedMultiplication.lean](PackedMultiplication.lean), [specs/StandardRealKernel.lean](StandardRealKernel.lean), [specs/StandardReconstructionFine.lean](StandardReconstructionFine.lean)

Direct dependents: [proofs/StandardMultiplication.lean](../../proofs/2609.11588/StandardMultiplication.lean), [specs/StandardBenchmark.lean](StandardBenchmark.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardMultiplication.lean](../../proofs/2609.11588/StandardMultiplication.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:real-counts](../../sources/2609.11588/main.tex#L2220): [StandardMultiplicationCorrect](StandardMultiplication.lean#L46), [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68).
- [The counted standard-real schedule and its octonion base case](../../sources/2609.11588/main.tex#L2200): [StandardMultiplicationCorrect](StandardMultiplication.lean#L46), [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68).
- [tab:operation-counts](../../sources/2609.11588/main.tex#L2360): [StandardMultiplicationCorrect](StandardMultiplication.lean#L46).
- [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347): [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68).

Exact cited-source witnesses in this file:

- [Proposition 4.2](../../sources/literature/FastCD2026/paper.pdf#page=10): [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68), [StandardMultiplicationCorrect](StandardMultiplication.lean#L46).

Verifies **4** exact specification aliases: [StandardMultiplicationCorrect](StandardMultiplication.lean#L46), [StandardMultiplicationOverhead](StandardMultiplication.lean#L53), [StandardMultiplicationSmallCounts](StandardMultiplication.lean#L68), [StandardMultiplicationStorage](StandardMultiplication.lean#L87).

Direct project dependencies: [proofs/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean), [proofs/StandardRealKernel.lean](../../proofs/2609.11588/StandardRealKernel.lean), [proofs/StandardReconstructionFine.lean](../../proofs/2609.11588/StandardReconstructionFine.lean), [specs/StandardMultiplication.lean](StandardMultiplication.lean)

Direct dependents: [proofs/StandardBenchmark.lean](../../proofs/2609.11588/StandardBenchmark.lean), [proofs.lean](../../proofs.lean)

<a id="file-88"></a>
### 88. BranchMultiplication

**Purpose:** Complete multiplication with the branching routine `AltR_n`.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication` (`Mul_n` calling `AltR_n`), Proposition `prop:correctness`, Theorem `thm:arithmetic` (the bounds `eq:general-arithmetic-counts` for `n ≥ 1`), Proposition `prop:workspace`, and Corollary `thm:rank` (the bound `eq:general-rank-bound`).

`Mul_n` reconstructs the product from the scalar and imaginary parts and the output of `AltR_n` by `eq:scalar--imaginary`. Levels `0` and `1` are the direct base cases. The counted computation also includes the executed preparation of the pairing weights and its installation in the fixed pool, as in `SharpArithmetic.lean`. The constructed data depend only on the source hypotheses; the branch choice is any admissible one, in particular the selection rule of the algorithm.

**Supports source results through imports:** `thm:intro-main`, `eq:scalar--imaginary`, `alg:multiplication`, `prop:correctness`, `thm:arithmetic`, `eq:general-arithmetic-counts`, `thm:rank`, `eq:general-rank-bound`, `prop:workspace`.

**Specification file:** [specs/2609.11588/BranchMultiplication.lean](BranchMultiplication.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [BranchMultiplicationProgramCorrect](BranchMultiplication.lean#L56), [BranchPreparedMultiplicationCorrect](BranchMultiplication.lean#L98).
- [thm:arithmetic](../../sources/2609.11588/main.tex#L804): [BranchArithmeticSourceEvaluation](BranchMultiplication.lean#L135), [BranchArithmeticCounts](BranchMultiplication.lean#L87).
- [thm:rank](../../sources/2609.11588/main.tex#L1026): [BranchMultiplicationBilinearRank](BranchMultiplication.lean#L118).
- [prop:workspace](../../sources/2609.11588/main.tex#L1278): [BranchPreparedMultiplicationStorage](BranchMultiplication.lean#L111).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [BranchMultiplicationProgramCorrect](BranchMultiplication.lean#L56), [BranchPreparedMultiplicationCorrect](BranchMultiplication.lean#L98).

Definitions and structures: [branchMultiplicationProgram](BranchMultiplication.lean#L37), [branchPreparedMultiplication](BranchMultiplication.lean#L48).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [BranchMultiplicationProgramCorrect](BranchMultiplication.lean#L56), [BranchMultiplicationProgramSeparated](BranchMultiplication.lean#L65), [BranchMultiplicationProgramCounts](BranchMultiplication.lean#L71), [BranchArithmeticCounts](BranchMultiplication.lean#L87), [BranchPreparedMultiplicationCorrect](BranchMultiplication.lean#L98), [BranchPreparedMultiplicationStorage](BranchMultiplication.lean#L111), [BranchMultiplicationBilinearRank](BranchMultiplication.lean#L118), [BranchArithmeticSourceEvaluation](BranchMultiplication.lean#L135).

Proof locations: [proofs/BranchMultiplication.lean](../../proofs/2609.11588/BranchMultiplication.lean)

Direct project dependencies: [specs/BranchRoot.lean](BranchRoot.lean), [specs/SharpArithmetic.lean](SharpArithmetic.lean)

Direct dependents: [proofs/BranchMultiplication.lean](../../proofs/2609.11588/BranchMultiplication.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/BranchMultiplication.lean](../../proofs/2609.11588/BranchMultiplication.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:correctness](../../sources/2609.11588/main.tex#L756): [BranchMultiplicationProgramCorrect](BranchMultiplication.lean#L56), [BranchPreparedMultiplicationCorrect](BranchMultiplication.lean#L98).
- [thm:arithmetic](../../sources/2609.11588/main.tex#L804): [BranchArithmeticSourceEvaluation](BranchMultiplication.lean#L135), [BranchArithmeticCounts](BranchMultiplication.lean#L87).
- [thm:rank](../../sources/2609.11588/main.tex#L1026): [BranchMultiplicationBilinearRank](BranchMultiplication.lean#L118).
- [prop:workspace](../../sources/2609.11588/main.tex#L1278): [BranchPreparedMultiplicationStorage](BranchMultiplication.lean#L111).
- [alg:multiplication](../../sources/2609.11588/main.tex#L704): [BranchMultiplicationProgramCorrect](BranchMultiplication.lean#L56), [BranchPreparedMultiplicationCorrect](BranchMultiplication.lean#L98).

Verifies **8** exact specification aliases: [BranchMultiplicationProgramCorrect](BranchMultiplication.lean#L56), [BranchMultiplicationProgramSeparated](BranchMultiplication.lean#L65), [BranchMultiplicationProgramCounts](BranchMultiplication.lean#L71), [BranchArithmeticCounts](BranchMultiplication.lean#L87), [BranchPreparedMultiplicationCorrect](BranchMultiplication.lean#L98), [BranchPreparedMultiplicationStorage](BranchMultiplication.lean#L111), [BranchMultiplicationBilinearRank](BranchMultiplication.lean#L118), [BranchArithmeticSourceEvaluation](BranchMultiplication.lean#L135).

Direct project dependencies: [proofs/BranchRoot.lean](../../proofs/2609.11588/BranchRoot.lean), [proofs/SharpArithmetic.lean](../../proofs/2609.11588/SharpArithmetic.lean), [specs/BranchMultiplication.lean](BranchMultiplication.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-89"></a>
### 89. SharpFields

**Purpose:** Sharp rank consequences over the reals and finite fields.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `cor:field-real` and its proof, equations `eq:general-rank-bound` and `eq:field-one-call-bound`. The coefficient model has exactly the generators `1,θ`, where `θ²=ε` and `ε` is a nonsquare in the base field, so `K=F(√ε)`. The three-product coefficient formula is actual formula data for the already compiled sharp programs.

The bound `eq:field-one-call-bound` holds for every choice of nonzero parameters. Its proof, in `QuadraticRanks.lean`, uses the one-call root at the levels `k ≥ 3` where `μ_k` is a nonsquare in `F` (that is, `ρ_k ∉ F`) and the branch `ρ_k ∈ R` at the other levels.

**Supports source results through imports:** `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/SharpFields.lean](SharpFields.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [QuadraticCoefficientModelExists](SharpFields.lean#L36), [QuadraticExtensionArithmeticBounds](SharpFields.lean#L63), [QuadraticExtensionSharpRanks](SharpFields.lean#L47), [RealTowerSharpRanks](SharpFields.lean#L84), [StandardRealSharpRank](SharpFields.lean#L93), [FiniteFieldTowerSharpRanks](SharpFields.lean#L100), [StandardFiniteFieldSharpRank](SharpFields.lean#L109).
- [eq:field-one-call-bound](../../sources/2609.11588/main.tex#L1146): [QuadraticExtensionSharpRanks](SharpFields.lean#L47), [RealTowerSharpRanks](SharpFields.lean#L84), [FiniteFieldTowerSharpRanks](SharpFields.lean#L100).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [QuadraticCoefficientModelExists](SharpFields.lean#L36), [QuadraticExtensionSharpRanks](SharpFields.lean#L47), [QuadraticExtensionArithmeticBounds](SharpFields.lean#L63), [RealTowerSharpRanks](SharpFields.lean#L84), [StandardRealSharpRank](SharpFields.lean#L93), [FiniteFieldTowerSharpRanks](SharpFields.lean#L100), [StandardFiniteFieldSharpRank](SharpFields.lean#L109).

Proof locations: [proofs/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean)

Direct project dependencies: [specs/Fields.lean](Fields.lean), [specs/PackedOneMultiplication.lean](PackedOneMultiplication.lean), [specs/SharpArithmetic.lean](SharpArithmetic.lean)

Direct dependents: [proofs/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean), [specs/TensorRank.lean](TensorRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [QuadraticCoefficientModelExists](SharpFields.lean#L36), [QuadraticExtensionArithmeticBounds](SharpFields.lean#L63), [QuadraticExtensionSharpRanks](SharpFields.lean#L47), [RealTowerSharpRanks](SharpFields.lean#L84), [StandardRealSharpRank](SharpFields.lean#L93), [FiniteFieldTowerSharpRanks](SharpFields.lean#L100), [StandardFiniteFieldSharpRank](SharpFields.lean#L109).
- [eq:field-one-call-bound](../../sources/2609.11588/main.tex#L1146): [QuadraticExtensionSharpRanks](SharpFields.lean#L47), [RealTowerSharpRanks](SharpFields.lean#L84), [FiniteFieldTowerSharpRanks](SharpFields.lean#L100).

Verifies **7** exact specification aliases: [QuadraticCoefficientModelExists](SharpFields.lean#L36), [QuadraticExtensionSharpRanks](SharpFields.lean#L47), [QuadraticExtensionArithmeticBounds](SharpFields.lean#L63), [RealTowerSharpRanks](SharpFields.lean#L84), [StandardRealSharpRank](SharpFields.lean#L93), [FiniteFieldTowerSharpRanks](SharpFields.lean#L100), [StandardFiniteFieldSharpRank](SharpFields.lean#L109).

Direct project dependencies: [proofs/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean), [proofs/Fields.lean](../../proofs/2609.11588/Fields.lean), [proofs/PackedOneMultiplication.lean](../../proofs/2609.11588/PackedOneMultiplication.lean), [proofs/QuadraticRanks.lean](../../proofs/2609.11588/QuadraticRanks.lean), [proofs/SharpArithmetic.lean](../../proofs/2609.11588/SharpArithmetic.lean), [specs/SharpFields.lean](SharpFields.lean)

Direct dependents: [proofs/TensorRank.lean](../../proofs/2609.11588/TensorRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-90"></a>
### 90. SharpRank

**Purpose:** The sharp rank corollary from the original coefficient hypotheses.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `thm:rank`, equations `eq:general-rank-bound` and `eq:one-call-rank-bound`. These statements take the original fixed unit generators, chosen coefficient formula, square roots, inverse-of-two hypothesis and recovery maps. The intermediate actual-program data and resource proofs are constructed, rather than assumed as additional inputs.

**Supports source results through imports:** `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/SharpRank.lean](SharpRank.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:rank](../../sources/2609.11588/main.tex#L1026): [SharpBilinearSourceBound](SharpRank.lean#L29), [SharpOneBilinearSourceBound](SharpRank.lean#L38).
- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [SharpBilinearSourceBound](SharpRank.lean#L29).

Exact statement coverage: **2/2** aliases have proofs.

Statements: [SharpBilinearSourceBound](SharpRank.lean#L29), [SharpOneBilinearSourceBound](SharpRank.lean#L38).

Proof locations: [proofs/SharpRank.lean](../../proofs/2609.11588/SharpRank.lean)

Direct project dependencies: [specs/SharpArithmetic.lean](SharpArithmetic.lean)

Direct dependents: [proofs/SharpRank.lean](../../proofs/2609.11588/SharpRank.lean), [specs/TensorRank.lean](TensorRank.lean), [specs/LoopAlgebras/SharpCoefficients.lean](../LoopAlgebras/SharpCoefficients.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/SharpRank.lean](../../proofs/2609.11588/SharpRank.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:rank](../../sources/2609.11588/main.tex#L1026): [SharpBilinearSourceBound](SharpRank.lean#L29), [SharpOneBilinearSourceBound](SharpRank.lean#L38).
- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [SharpBilinearSourceBound](SharpRank.lean#L29).

Verifies **2** exact specification aliases: [SharpBilinearSourceBound](SharpRank.lean#L29), [SharpOneBilinearSourceBound](SharpRank.lean#L38).

Direct project dependencies: [proofs/SharpArithmetic.lean](../../proofs/2609.11588/SharpArithmetic.lean), [specs/SharpRank.lean](SharpRank.lean)

Direct dependents: [proofs/TensorRank.lean](../../proofs/2609.11588/TensorRank.lean), [proofs/LoopAlgebras/SharpCoefficients.lean](../../proofs/LoopAlgebras/SharpCoefficients.lean), [proofs.lean](../../proofs.lean)

<a id="file-91"></a>
### 91. StandardBenchmark

**Purpose:** Exact standard real benchmark evaluation.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.2, equation (4.1), and the benchmark table cited in Section 5 of [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex). With `N=2^n`, the factors `N/8` and `N/16` in that display are written as `2^(n-3)` and `2^(n-4)` under the stated `n≥4` hypothesis. The integer coefficients retain the printed signed subtraction literally.

All counters are the counters of the complete actual program, including both operands' preparation, the actual octonion leaf, the sole root child, and full scalar-imaginary reconstruction.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardBenchmark.lean](StandardBenchmark.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:real-counts](../../sources/2609.11588/main.tex#L2220): [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44), [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58), [StandardMultiplicationKernelOverhead](StandardBenchmark.lean#L31).
- [The counted standard-real schedule and its octonion base case](../../sources/2609.11588/main.tex#L2200): [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44), [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58).
- [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347): [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44).
- [rem:leaf-rank](../../sources/2609.11588/main.tex#L2436): [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44).

Exact cited-source witnesses in this file:

- [Proposition 4.2](../../sources/literature/FastCD2026/paper.pdf#page=10): [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58), [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [StandardMultiplicationKernelOverhead](StandardBenchmark.lean#L31), [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44), [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58).

Proof locations: [proofs/StandardBenchmark.lean](../../proofs/2609.11588/StandardBenchmark.lean)

Direct project dependencies: [specs/StandardMultiplication.lean](StandardMultiplication.lean)

Direct dependents: [proofs/StandardBenchmark.lean](../../proofs/2609.11588/StandardBenchmark.lean), [specs/BenchmarkComparisons.lean](BenchmarkComparisons.lean), [specs/StandardBenchmarkRank.lean](StandardBenchmarkRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardBenchmark.lean](../../proofs/2609.11588/StandardBenchmark.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:real-counts](../../sources/2609.11588/main.tex#L2220): [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44), [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58), [StandardMultiplicationKernelOverhead](StandardBenchmark.lean#L31).
- [The counted standard-real schedule and its octonion base case](../../sources/2609.11588/main.tex#L2200): [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44), [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58).
- [Fine fixed-scalar charges, including all exceptional small dimensions](../../sources/2609.11588/main.tex#L2347): [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44).
- [rem:leaf-rank](../../sources/2609.11588/main.tex#L2436): [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44).

Exact cited-source witnesses in this file:

- [Proposition 4.2](../../sources/literature/FastCD2026/paper.pdf#page=10): [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58), [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44).

Verifies **3** exact specification aliases: [StandardMultiplicationKernelOverhead](StandardBenchmark.lean#L31), [StandardMultiplicationClosedCounts](StandardBenchmark.lean#L44), [StandardBenchmarkEvaluation](StandardBenchmark.lean#L58).

Direct project dependencies: [proofs/StandardMultiplication.lean](../../proofs/2609.11588/StandardMultiplication.lean), [specs/StandardBenchmark.lean](StandardBenchmark.lean)

Direct dependents: [proofs/BenchmarkComparisons.lean](../../proofs/2609.11588/BenchmarkComparisons.lean), [proofs/StandardBenchmarkRank.lean](../../proofs/2609.11588/StandardBenchmarkRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-92"></a>
### 92. BenchmarkComparisons

**Purpose:** Comparisons between the three actual real multiplication programs.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 5.1, Table `tab:operation-counts` and the preceding comparison with `eq:field-one-call-bound`; [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), pp. 17–18, the normalized differences, their signs, and the comparison thresholds. All quantities below are counters of the already specified complete programs. Integer-scaled identities avoid division and retain the source's signed subtractions. Elementary power growth then proves the displayed advantages uniformly.

**Supports source results through imports:** `eq:field-one-call-bound`.

**Specification file:** [specs/2609.11588/BenchmarkComparisons.lean](BenchmarkComparisons.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:comparisons](../../sources/2609.11588/main.tex#L2397): [BenchmarkThresholds](BenchmarkComparisons.lean#L136), [BenchmarkLargeComparisons](BenchmarkComparisons.lean#L116), [BenchmarkCariowProductComparison](BenchmarkComparisons.lean#L126), [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34), [BenchmarkDimensionSixteenCounts](BenchmarkComparisons.lean#L154).
- [tab:operation-counts](../../sources/2609.11588/main.tex#L2360): [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34).
- [Equality with the general one-call count at small levels and strict octonion-base improvement thereafter](../../sources/2609.11588/main.tex#L2350): [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61), [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69).
- [The two approximate operation-count ratios at dimension 1024](../../sources/2609.11588/main.tex#L1590): [BenchmarkOperationRatiosAt1024](BenchmarkComparisons.lean#L81).
- [The introductory leaf-improved rank bound](../../sources/2609.11588/main.tex#L210): [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69).
- [rem:leaf-rank](../../sources/2609.11588/main.tex#L2436): [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69), [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61).

Exact cited-source witnesses in this file:

- [The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34), [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61), [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69), [BenchmarkOperationRatiosAt1024](BenchmarkComparisons.lean#L81), [BenchmarkPowerGrowth](BenchmarkComparisons.lean#L91), [BenchmarkIntegerCounts](BenchmarkComparisons.lean#L97), [BenchmarkLargeComparisons](BenchmarkComparisons.lean#L116), [BenchmarkCariowProductComparison](BenchmarkComparisons.lean#L126), [BenchmarkThresholds](BenchmarkComparisons.lean#L136), [BenchmarkDimensionSixteenCounts](BenchmarkComparisons.lean#L154).

Proof locations: [proofs/BenchmarkComparisons.lean](../../proofs/2609.11588/BenchmarkComparisons.lean)

Direct project dependencies: [specs/CariowBenchmark.lean](CariowBenchmark.lean), [specs/DirectBenchmark.lean](DirectBenchmark.lean), [specs/StandardBenchmark.lean](StandardBenchmark.lean)

Direct dependents: [proofs/BenchmarkComparisons.lean](../../proofs/2609.11588/BenchmarkComparisons.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/BenchmarkComparisons.lean](../../proofs/2609.11588/BenchmarkComparisons.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:comparisons](../../sources/2609.11588/main.tex#L2397): [BenchmarkThresholds](BenchmarkComparisons.lean#L136), [BenchmarkLargeComparisons](BenchmarkComparisons.lean#L116), [BenchmarkCariowProductComparison](BenchmarkComparisons.lean#L126), [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34), [BenchmarkDimensionSixteenCounts](BenchmarkComparisons.lean#L154).
- [tab:operation-counts](../../sources/2609.11588/main.tex#L2360): [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34).
- [Equality with the general one-call count at small levels and strict octonion-base improvement thereafter](../../sources/2609.11588/main.tex#L2350): [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61), [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69).
- [The two approximate operation-count ratios at dimension 1024](../../sources/2609.11588/main.tex#L1590): [BenchmarkOperationRatiosAt1024](BenchmarkComparisons.lean#L81).
- [The introductory leaf-improved rank bound](../../sources/2609.11588/main.tex#L210): [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69).
- [rem:leaf-rank](../../sources/2609.11588/main.tex#L2436): [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69), [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61).

Exact cited-source witnesses in this file:

- [The printed multiplication and addition formulas](../../sources/literature/CariowCariowa2015/paper.pdf#page=3): [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34).

Verifies **10** exact specification aliases: [PaperRealOperationCountTable](BenchmarkComparisons.lean#L34), [BenchmarkSmallOneCallCounts](BenchmarkComparisons.lean#L61), [BenchmarkOctonionProductSaving](BenchmarkComparisons.lean#L69), [BenchmarkOperationRatiosAt1024](BenchmarkComparisons.lean#L81), [BenchmarkPowerGrowth](BenchmarkComparisons.lean#L91), [BenchmarkIntegerCounts](BenchmarkComparisons.lean#L97), [BenchmarkLargeComparisons](BenchmarkComparisons.lean#L116), [BenchmarkCariowProductComparison](BenchmarkComparisons.lean#L126), [BenchmarkThresholds](BenchmarkComparisons.lean#L136), [BenchmarkDimensionSixteenCounts](BenchmarkComparisons.lean#L154).

Direct project dependencies: [proofs/CariowBenchmark.lean](../../proofs/2609.11588/CariowBenchmark.lean), [proofs/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean), [proofs/StandardBenchmark.lean](../../proofs/2609.11588/StandardBenchmark.lean), [specs/BenchmarkComparisons.lean](BenchmarkComparisons.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-93"></a>
### 93. StandardBenchmarkRank

**Purpose:** Bilinear extraction from the actual standard benchmark.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), proof of Corollary 4.3, the separate-linear-factor property throughout the complex and real recursions, and collection of the products in full scalar-imaginary reconstruction. These prefix claims concern the complete actual programs with the 243-operation leaf.

The rank conclusions here specialize Corollary 4.3 to the standard real parameters. Its assertion for arbitrary nonzero real parameters is proved separately in `ParameterizedBenchmarkRank.lean` using parameter transport and the sign-dependent real-root argument.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/StandardBenchmarkRank.lean](StandardBenchmarkRank.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:real-counts](../../sources/2609.11588/main.tex#L2220): [StandardMultiplicationSeparated](StandardBenchmarkRank.lean#L41).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [StandardComplexKernelSeparated](StandardBenchmarkRank.lean#L31), [StandardRealKernelSeparated](StandardBenchmarkRank.lean#L36), [StandardMultiplicationSeparated](StandardBenchmarkRank.lean#L41), [StandardBenchmarkRank](StandardBenchmarkRank.lean#L46), [StandardBenchmarkSmallRanks](StandardBenchmarkRank.lean#L52).

Proof locations: [proofs/StandardBenchmarkRank.lean](../../proofs/2609.11588/StandardBenchmarkRank.lean)

Direct project dependencies: [specs/OctonionSeparation.lean](OctonionSeparation.lean), [specs/StandardBenchmark.lean](StandardBenchmark.lean)

Direct dependents: [proofs/StandardBenchmarkRank.lean](../../proofs/2609.11588/StandardBenchmarkRank.lean), [specs/ComplexKernelRank.lean](ComplexKernelRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/StandardBenchmarkRank.lean](../../proofs/2609.11588/StandardBenchmarkRank.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:real-counts](../../sources/2609.11588/main.tex#L2220): [StandardMultiplicationSeparated](StandardBenchmarkRank.lean#L41).

Verifies **5** exact specification aliases: [StandardComplexKernelSeparated](StandardBenchmarkRank.lean#L31), [StandardRealKernelSeparated](StandardBenchmarkRank.lean#L36), [StandardMultiplicationSeparated](StandardBenchmarkRank.lean#L41), [StandardBenchmarkRank](StandardBenchmarkRank.lean#L46), [StandardBenchmarkSmallRanks](StandardBenchmarkRank.lean#L52).

Direct project dependencies: [proofs/OctonionSeparation.lean](../../proofs/2609.11588/OctonionSeparation.lean), [proofs/StandardBenchmark.lean](../../proofs/2609.11588/StandardBenchmark.lean), [specs/StandardBenchmarkRank.lean](StandardBenchmarkRank.lean)

Direct dependents: [proofs/ComplexKernelRank.lean](../../proofs/2609.11588/ComplexKernelRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-94"></a>
### 94. TensorRank

**Purpose:** Rank bounds for the actual multiplication tensor.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 4.1's tensor-rank interpretation, Corollary `thm:rank`, and Corollary `cor:field-real`. The source's T_Aₙ is defined below in the actual three-factor tensor product Aₙ*⊗Aₙ*⊗Aₙ, using the standard-basis structure constants. Its numerical rank is the attained minimum of pure-tensor summands.

These statements transfer the already proved bilinear decompositions to that literal tensor. The formulas are upper bounds and do not assert that the complete multiplication algorithm is optimal.

**Supports source results through imports:** `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/TensorRank.lean](TensorRank.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:intro-main](../../sources/2609.11588/main.tex#L184): [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52).
- [thm:rank](../../sources/2609.11588/main.tex#L1026): [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63), [SharpOneMultiplicationTensorSourceBound](TensorRank.lean#L74), [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52).
- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63), [RealMultiplicationTensorRanks](TensorRank.lean#L88), [StandardRealMultiplicationTensorRank](TensorRank.lean#L97), [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104), [StandardFiniteFieldMultiplicationTensorRank](TensorRank.lean#L113).
- [Bilinear complexity is the rank of the actual multiplication tensor](../../sources/2609.11588/main.tex#L1023): [MultiplicationTensorRankIff](TensorRank.lean#L46).
- [Every real and odd-characteristic finite-field tower satisfies the hypotheses](../../sources/2609.11588/main.tex#L84): [RealMultiplicationTensorRanks](TensorRank.lean#L88), [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104).

Definitions and structures: [multiplicationTensor](TensorRank.lean#L35).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [MultiplicationTensorRankIff](TensorRank.lean#L46), [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52), [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63), [SharpOneMultiplicationTensorSourceBound](TensorRank.lean#L74), [RealMultiplicationTensorRanks](TensorRank.lean#L88), [StandardRealMultiplicationTensorRank](TensorRank.lean#L97), [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104), [StandardFiniteFieldMultiplicationTensorRank](TensorRank.lean#L113).

Proof locations: [proofs/TensorRank.lean](../../proofs/2609.11588/TensorRank.lean)

Direct project dependencies: [specs/Bilinear.lean](Bilinear.lean), [specs/SharpFields.lean](SharpFields.lean), [specs/SharpRank.lean](SharpRank.lean), [specs/Arithmetic/BilinearTensors.lean](../Arithmetic/BilinearTensors.lean)

Direct dependents: [proofs/TensorRank.lean](../../proofs/2609.11588/TensorRank.lean), [specs/QuadraticTensorRanks.lean](QuadraticTensorRanks.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/TensorRank.lean](../../proofs/2609.11588/TensorRank.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:intro-main](../../sources/2609.11588/main.tex#L184): [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52).
- [thm:rank](../../sources/2609.11588/main.tex#L1026): [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63), [SharpOneMultiplicationTensorSourceBound](TensorRank.lean#L74), [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52).
- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63), [RealMultiplicationTensorRanks](TensorRank.lean#L88), [StandardRealMultiplicationTensorRank](TensorRank.lean#L97), [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104), [StandardFiniteFieldMultiplicationTensorRank](TensorRank.lean#L113).
- [Bilinear complexity is the rank of the actual multiplication tensor](../../sources/2609.11588/main.tex#L1023): [MultiplicationTensorRankIff](TensorRank.lean#L46).
- [Every real and odd-characteristic finite-field tower satisfies the hypotheses](../../sources/2609.11588/main.tex#L84): [RealMultiplicationTensorRanks](TensorRank.lean#L88), [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104).

Verifies **8** exact specification aliases: [MultiplicationTensorRankIff](TensorRank.lean#L46), [QuasilinearMultiplicationTensorRank](TensorRank.lean#L52), [SharpMultiplicationTensorSourceBound](TensorRank.lean#L63), [SharpOneMultiplicationTensorSourceBound](TensorRank.lean#L74), [RealMultiplicationTensorRanks](TensorRank.lean#L88), [StandardRealMultiplicationTensorRank](TensorRank.lean#L97), [FiniteFieldMultiplicationTensorRanks](TensorRank.lean#L104), [StandardFiniteFieldMultiplicationTensorRank](TensorRank.lean#L113).

Direct project dependencies: [proofs/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [proofs/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean), [proofs/SharpRank.lean](../../proofs/2609.11588/SharpRank.lean), [proofs/Arithmetic/BilinearTensors.lean](../../proofs/Arithmetic/BilinearTensors.lean), [specs/TensorRank.lean](TensorRank.lean)

Direct dependents: [proofs/QuadraticTensorRanks.lean](../../proofs/2609.11588/QuadraticTensorRanks.lean), [proofs.lean](../../proofs.lean)

<a id="file-95"></a>
### 95. ComplexKernelRank

**Purpose:** Real bilinear rank of the complex kernels.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), proof of Corollary 4.3, the complex-kernel rank count `M₂=18` and `M_k=(36k-81)2^(k-2)+18` for `k≥3`, including arbitrary nonzero real doubling parameters. Real-port extraction gives the standard kernel's actual product decomposition. The source diagonal complex coordinate changes transport that decomposition to the prescribed parameters without adding real products.

The input arrays below contain only nonunit complex coordinates; the output is the literal alternating product in full tower coordinates.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/ComplexKernelRank.lean](ComplexKernelRank.lean).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [PackedAlternatingBilinearMap](ComplexKernelRank.lean#L33), [StandardComplexKernelBilinearRank](ComplexKernelRank.lean#L41), [StandardComplexKernelClosedRanks](ComplexKernelRank.lean#L49), [ComplexAlternatingRankTransport](ComplexKernelRank.lean#L58), [ParameterizedComplexKernelRanks](ComplexKernelRank.lean#L70).

Proof locations: [proofs/ComplexKernelRank.lean](../../proofs/2609.11588/ComplexKernelRank.lean)

Direct project dependencies: [specs/ParameterizedOctonion.lean](ParameterizedOctonion.lean), [specs/StandardBenchmarkRank.lean](StandardBenchmarkRank.lean), [specs/Arithmetic/ComplexPorts.lean](../Arithmetic/ComplexPorts.lean)

Direct dependents: [proofs/ComplexKernelRank.lean](../../proofs/2609.11588/ComplexKernelRank.lean), [specs/RankCoordinateMaps.lean](RankCoordinateMaps.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ComplexKernelRank.lean](../../proofs/2609.11588/ComplexKernelRank.lean).

Verifies **5** exact specification aliases: [PackedAlternatingBilinearMap](ComplexKernelRank.lean#L33), [StandardComplexKernelBilinearRank](ComplexKernelRank.lean#L41), [StandardComplexKernelClosedRanks](ComplexKernelRank.lean#L49), [ComplexAlternatingRankTransport](ComplexKernelRank.lean#L58), [ParameterizedComplexKernelRanks](ComplexKernelRank.lean#L70).

Direct project dependencies: [proofs/ParameterizedOctonion.lean](../../proofs/2609.11588/ParameterizedOctonion.lean), [proofs/StandardBenchmarkRank.lean](../../proofs/2609.11588/StandardBenchmarkRank.lean), [proofs/Arithmetic/ComplexPorts.lean](../../proofs/Arithmetic/ComplexPorts.lean), [specs/ComplexKernelRank.lean](ComplexKernelRank.lean)

Direct dependents: [proofs/RankCoordinateMaps.lean](../../proofs/2609.11588/RankCoordinateMaps.lean), [proofs.lean](../../proofs.lean)

<a id="file-96"></a>
### 96. RankCoordinateMaps

**Purpose:** Fixed coordinate maps in the sign-dependent real rank argument.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), equations (1.5)–(1.6), Corollary 2.1, and proof of Corollary 4.3. The source splitting is `X=(u,γ+s)`. All input transformations are fixed linear maps on one original operand. The displayed output maps are the fixed linear recombinations of actual lower alternating-product values used in the rank argument.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/RankCoordinateMaps.lean](RankCoordinateMaps.lean).

Definitions and structures: [rankUpperPart](RankCoordinateMaps.lean#L28), [rankLowerPart](RankCoordinateMaps.lean#L34), [rankRealChild](RankCoordinateMaps.lean#L39), [rankComplexChild](RankCoordinateMaps.lean#L45), [rankRealOutput](RankCoordinateMaps.lean#L54), [rankComplexOutput](RankCoordinateMaps.lean#L59).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [RankSplitHalves](RankCoordinateMaps.lean#L68), [RankRealChildDecode](RankCoordinateMaps.lean#L73), [RankComplexChildDecode](RankCoordinateMaps.lean#L79), [RankRealOutputDecode](RankCoordinateMaps.lean#L86), [RankComplexOutputDecode](RankCoordinateMaps.lean#L90), [RankTwoCallOutputSum](RankCoordinateMaps.lean#L95), [NonrecursiveImaginaryRank](RankCoordinateMaps.lean#L102).

Proof locations: [proofs/RankCoordinateMaps.lean](../../proofs/2609.11588/RankCoordinateMaps.lean)

Direct project dependencies: [specs/ComplexKernelRank.lean](ComplexKernelRank.lean), [specs/SharpBilinearMaps.lean](SharpBilinearMaps.lean)

Direct dependents: [proofs/RankCoordinateMaps.lean](../../proofs/2609.11588/RankCoordinateMaps.lean), [specs/ExtensionRankSteps.lean](ExtensionRankSteps.lean), [specs/RealRankSteps.lean](RealRankSteps.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/RankCoordinateMaps.lean](../../proofs/2609.11588/RankCoordinateMaps.lean).

Verifies **7** exact specification aliases: [RankSplitHalves](RankCoordinateMaps.lean#L68), [RankRealChildDecode](RankCoordinateMaps.lean#L73), [RankComplexChildDecode](RankCoordinateMaps.lean#L79), [RankRealOutputDecode](RankCoordinateMaps.lean#L86), [RankComplexOutputDecode](RankCoordinateMaps.lean#L90), [RankTwoCallOutputSum](RankCoordinateMaps.lean#L95), [NonrecursiveImaginaryRank](RankCoordinateMaps.lean#L102).

Direct project dependencies: [proofs/ComplexKernelRank.lean](../../proofs/2609.11588/ComplexKernelRank.lean), [proofs/SharpBilinearMaps.lean](../../proofs/2609.11588/SharpBilinearMaps.lean), [specs/RankCoordinateMaps.lean](RankCoordinateMaps.lean)

Direct dependents: [proofs/RealRankSteps.lean](../../proofs/2609.11588/RealRankSteps.lean), [proofs.lean](../../proofs.lean)

<a id="file-97"></a>
### 97. ExtensionRankSteps

**Purpose:** Rank steps over a base ring and a coefficient extension.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the proofs of Corollary `cor:field-real` and Theorem `thm:leaf-rank`. These proofs count the input-dependent products of Algorithm `alg:multiplication` one call at a time. A call to `AltC_k` over the coefficient algebra adds the `6(2^(k-1)-1)` products of its nonrecursive map to those of its two recursive calls. A call to `AltR_k` on base-ring inputs either makes one call to `AltC_(k-1)` (the one-call root of `cor:one-call`) or, in the branch `ρ_k ∈ R`, two calls to `AltR_(k-1)`. The statements below are these steps for the bilinear complexity `R_R(·)` of Section 4.2, written `HasBilinearRankAtMost`, together with the parameter transport of Lemma `lem:transport` and the product formula of the octonion base case of Theorem `thm:octonion-leaf`.

The coefficient extension is any commutative `F`-algebra `K`. The one-call child input `u+ρs` is formed in `K` from a stored base-ring operand, and its output is recovered by the two fixed maps `π₀,π₁`.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/ExtensionRankSteps.lean](ExtensionRankSteps.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [QuadraticExtensionProductRank](ExtensionRankSteps.lean#L124).
- [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422): [OctonionLeafCoefficientRank](ExtensionRankSteps.lean#L166), [KernelLevelThreeRanks](ExtensionRankSteps.lean#L153), [GeneralAlternatingRankTransport](ExtensionRankSteps.lean#L110), [QuadraticExtensionProductRank](ExtensionRankSteps.lean#L124).
- [A two-call step with ρ_n∈R keeps base-ring operands](../../sources/2609.11588/main.tex#L649): [BaseRingTransformedOperands](ExtensionRankSteps.lean#L175), [GeneralTwoCallRankStep](ExtensionRankSteps.lean#L77).
- [eq:real-input-products](../../sources/2609.11588/main.tex#L1196): [KernelLevelTwoRanks](ExtensionRankSteps.lean#L142), [LevelTwoAlternatingRank](ExtensionRankSteps.lean#L132), [GeneralOneCallRankStep](ExtensionRankSteps.lean#L92), [GeneralTwoCallRankStep](ExtensionRankSteps.lean#L77), [RankExtensionChildDecode](ExtensionRankSteps.lean#L60), [RankExtensionOutputDecode](ExtensionRankSteps.lean#L67).

Definitions and structures: [rankExtensionChild](ExtensionRankSteps.lean#L42), [rankExtensionOutput](ExtensionRankSteps.lean#L51).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [RankExtensionChildDecode](ExtensionRankSteps.lean#L60), [RankExtensionOutputDecode](ExtensionRankSteps.lean#L67), [GeneralTwoCallRankStep](ExtensionRankSteps.lean#L77), [GeneralOneCallRankStep](ExtensionRankSteps.lean#L92), [GeneralAlternatingRankTransport](ExtensionRankSteps.lean#L110), [QuadraticExtensionProductRank](ExtensionRankSteps.lean#L124), [LevelTwoAlternatingRank](ExtensionRankSteps.lean#L132), [KernelLevelTwoRanks](ExtensionRankSteps.lean#L142), [KernelLevelThreeRanks](ExtensionRankSteps.lean#L153), [OctonionLeafCoefficientRank](ExtensionRankSteps.lean#L166), [BaseRingTransformedOperands](ExtensionRankSteps.lean#L175).

Proof locations: [proofs/ExtensionRankSteps.lean](../../proofs/2609.11588/ExtensionRankSteps.lean)

Direct project dependencies: [specs/Algorithm.lean](Algorithm.lean), [specs/Coefficients.lean](Coefficients.lean), [specs/RankCoordinateMaps.lean](RankCoordinateMaps.lean), [specs/TowerScaling.lean](TowerScaling.lean)

Direct dependents: [proofs/ExtensionRankSteps.lean](../../proofs/2609.11588/ExtensionRankSteps.lean), [specs/QuadraticRanks.lean](QuadraticRanks.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ExtensionRankSteps.lean](../../proofs/2609.11588/ExtensionRankSteps.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [QuadraticExtensionProductRank](ExtensionRankSteps.lean#L124).
- [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422): [OctonionLeafCoefficientRank](ExtensionRankSteps.lean#L166), [KernelLevelThreeRanks](ExtensionRankSteps.lean#L153), [GeneralAlternatingRankTransport](ExtensionRankSteps.lean#L110), [QuadraticExtensionProductRank](ExtensionRankSteps.lean#L124).
- [A two-call step with ρ_n∈R keeps base-ring operands](../../sources/2609.11588/main.tex#L649): [BaseRingTransformedOperands](ExtensionRankSteps.lean#L175), [GeneralTwoCallRankStep](ExtensionRankSteps.lean#L77).
- [eq:real-input-products](../../sources/2609.11588/main.tex#L1196): [KernelLevelTwoRanks](ExtensionRankSteps.lean#L142), [LevelTwoAlternatingRank](ExtensionRankSteps.lean#L132), [GeneralOneCallRankStep](ExtensionRankSteps.lean#L92), [GeneralTwoCallRankStep](ExtensionRankSteps.lean#L77), [RankExtensionChildDecode](ExtensionRankSteps.lean#L60), [RankExtensionOutputDecode](ExtensionRankSteps.lean#L67).

Verifies **11** exact specification aliases: [RankExtensionChildDecode](ExtensionRankSteps.lean#L60), [RankExtensionOutputDecode](ExtensionRankSteps.lean#L67), [GeneralTwoCallRankStep](ExtensionRankSteps.lean#L77), [GeneralOneCallRankStep](ExtensionRankSteps.lean#L92), [GeneralAlternatingRankTransport](ExtensionRankSteps.lean#L110), [QuadraticExtensionProductRank](ExtensionRankSteps.lean#L124), [LevelTwoAlternatingRank](ExtensionRankSteps.lean#L132), [KernelLevelTwoRanks](ExtensionRankSteps.lean#L142), [KernelLevelThreeRanks](ExtensionRankSteps.lean#L153), [OctonionLeafCoefficientRank](ExtensionRankSteps.lean#L166), [BaseRingTransformedOperands](ExtensionRankSteps.lean#L175).

Direct project dependencies: [proofs/ParameterizedOctonion.lean](../../proofs/2609.11588/ParameterizedOctonion.lean), [proofs/RealRankSteps.lean](../../proofs/2609.11588/RealRankSteps.lean), [specs/ExtensionRankSteps.lean](ExtensionRankSteps.lean)

Direct dependents: [proofs/QuadraticRanks.lean](../../proofs/2609.11588/QuadraticRanks.lean), [proofs.lean](../../proofs.lean)

<a id="file-98"></a>
### 98. RealRankSteps

**Purpose:** The explicit real one-call identity and the sign-dependent rank steps.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Corollary 2.1 and proof of Corollary 4.3, pp. 14–15. A positive top parameter has a real square root and uses two real-input child decompositions. A negative top parameter has a nonsquare real value, so the complex-root recovery maps give one complex child decomposition. All child input and output changes are fixed real-linear maps.

The one-call identity keeps the source's explicit square root and real/imaginary coefficient projections. The two rank-step statements expose the exact square-root, inverse, and recovery identities. The final two construct these data from the top parameter's sign. Other levels' parameters enter only the given child decomposition and the fixed nonrecursive weights.

**Supports source results through imports:** `thm:two-call`, `cor:one-call`, `alg:multiplication`, `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/RealRankSteps.lean](RealRankSteps.lean).

Exact cited-source witnesses in this file:

- [Corollary 2.1](../../sources/literature/FastCD2026/paper.pdf#page=3): [NegativeRealOneCallFormula](RealRankSteps.lean#L37).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [NegativeRealOneCallFormula](RealRankSteps.lean#L37), [TwoCallAlternatingRankStep](RealRankSteps.lean#L54), [OneCallAlternatingRankStep](RealRankSteps.lean#L65), [PositiveParameterRankStep](RealRankSteps.lean#L78), [NegativeParameterRankStep](RealRankSteps.lean#L88).

Proof locations: [proofs/RealRankSteps.lean](../../proofs/2609.11588/RealRankSteps.lean)

Direct project dependencies: [specs/RankCoordinateMaps.lean](RankCoordinateMaps.lean)

Direct dependents: [proofs/RealRankSteps.lean](../../proofs/2609.11588/RealRankSteps.lean), [specs/ParameterizedAlternatingRank.lean](ParameterizedAlternatingRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/RealRankSteps.lean](../../proofs/2609.11588/RealRankSteps.lean).

Exact cited-source witnesses in this file:

- [Corollary 2.1](../../sources/literature/FastCD2026/paper.pdf#page=3): [NegativeRealOneCallFormula](RealRankSteps.lean#L37).

Verifies **5** exact specification aliases: [NegativeRealOneCallFormula](RealRankSteps.lean#L37), [TwoCallAlternatingRankStep](RealRankSteps.lean#L54), [OneCallAlternatingRankStep](RealRankSteps.lean#L65), [PositiveParameterRankStep](RealRankSteps.lean#L78), [NegativeParameterRankStep](RealRankSteps.lean#L88).

Direct project dependencies: [proofs/RankCoordinateMaps.lean](../../proofs/2609.11588/RankCoordinateMaps.lean), [specs/RealRankSteps.lean](RealRankSteps.lean)

Direct dependents: [proofs/ExtensionRankSteps.lean](../../proofs/2609.11588/ExtensionRankSteps.lean), [proofs/ParameterizedAlternatingRank.lean](../../proofs/2609.11588/ParameterizedAlternatingRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-99"></a>
### 99. ParameterizedAlternatingRank

**Purpose:** Uniform real alternating-product rank for arbitrary parameter signs.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Corollary 4.3, equation (4.2) and its proof, pp. 14–15. The complex budgets are `M₁=0,M₂=18,M_k=(36k-81)2^(k-2)+18`. The real budgets are `C₁=0,C₂=6,C₃≤36` and `U_n=(36n-93)2^(n-3)+12` for `n≥4`.

The natural-number definitions below expand their positive-level closed cases to avoid truncated subtraction. Their equalities with the source's signed integer formulas are stated explicitly. The sign-step lemmas construct actual separate-product lists, so the numerical inequalities are applied to bilinear decompositions.

**Supports source results through imports:** `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/ParameterizedAlternatingRank.lean](ParameterizedAlternatingRank.lean).

Exact cited-source witnesses in this file:

- [Corollary 4.3](../../sources/literature/FastCD2026/paper.pdf#page=13): [ParameterizedRealAlternatingRanks](ParameterizedAlternatingRank.lean#L86), [ParameterizedComplexBudgetRank](ParameterizedAlternatingRank.lean#L69), [ComplexRankBudgetClosed](ParameterizedAlternatingRank.lean#L49), [RealRankBudgetClosed](ParameterizedAlternatingRank.lean#L53).

Definitions and structures: [complexAlternatingRankBudget](ParameterizedAlternatingRank.lean#L30), [realAlternatingRankBudget](ParameterizedAlternatingRank.lean#L38).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [ComplexRankBudgetClosed](ParameterizedAlternatingRank.lean#L49), [RealRankBudgetClosed](ParameterizedAlternatingRank.lean#L53), [ComplexToRealRankBudget](ParameterizedAlternatingRank.lean#L58), [TwoRealRankBudget](ParameterizedAlternatingRank.lean#L63), [ParameterizedComplexBudgetRank](ParameterizedAlternatingRank.lean#L69), [ParameterizedRealBudgetRank](ParameterizedAlternatingRank.lean#L78), [ParameterizedRealAlternatingRanks](ParameterizedAlternatingRank.lean#L86).

Proof locations: [proofs/ParameterizedAlternatingRank.lean](../../proofs/2609.11588/ParameterizedAlternatingRank.lean)

Direct project dependencies: [specs/RealRankSteps.lean](RealRankSteps.lean)

Direct dependents: [proofs/ParameterizedAlternatingRank.lean](../../proofs/2609.11588/ParameterizedAlternatingRank.lean), [specs/ParameterizedBenchmarkRank.lean](ParameterizedBenchmarkRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ParameterizedAlternatingRank.lean](../../proofs/2609.11588/ParameterizedAlternatingRank.lean).

Exact cited-source witnesses in this file:

- [Corollary 4.3](../../sources/literature/FastCD2026/paper.pdf#page=13): [ParameterizedRealAlternatingRanks](ParameterizedAlternatingRank.lean#L86), [ParameterizedComplexBudgetRank](ParameterizedAlternatingRank.lean#L69), [ComplexRankBudgetClosed](ParameterizedAlternatingRank.lean#L49), [RealRankBudgetClosed](ParameterizedAlternatingRank.lean#L53).

Verifies **7** exact specification aliases: [ComplexRankBudgetClosed](ParameterizedAlternatingRank.lean#L49), [RealRankBudgetClosed](ParameterizedAlternatingRank.lean#L53), [ComplexToRealRankBudget](ParameterizedAlternatingRank.lean#L58), [TwoRealRankBudget](ParameterizedAlternatingRank.lean#L63), [ParameterizedComplexBudgetRank](ParameterizedAlternatingRank.lean#L69), [ParameterizedRealBudgetRank](ParameterizedAlternatingRank.lean#L78), [ParameterizedRealAlternatingRanks](ParameterizedAlternatingRank.lean#L86).

Direct project dependencies: [proofs/RealRankSteps.lean](../../proofs/2609.11588/RealRankSteps.lean), [specs/ParameterizedAlternatingRank.lean](ParameterizedAlternatingRank.lean)

Direct dependents: [proofs/ParameterizedBenchmarkRank.lean](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-100"></a>
### 100. QuadraticRanks

**Purpose:** Bilinear bounds over fields with a quadratic coefficient extension.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Corollary `cor:field-real` (equations `eq:field-one-call-bound`, `eq:field-square-bound` and `eq:real-input-products`, and the count `M_k` in its proof), and Appendix `sec:real-schedule`: Theorem `thm:octonion-leaf`, Theorem `thm:leaf-rank` with Remark `rem:leaf-rank`, and Lemma `lem:transport`.

Throughout, `F` is a field of characteristic other than `2`, the doubling parameters `μ_k` are nonzero, and `K=F(√ν)` is a quadratic extension: `θ` is a square root of a nonsquare `ν ∈ F` and `[K:F]=2`. The source's `ρ_k` are square roots of `μ_k` in `K` for `k ≥ 3`. The bilinear complexity `R_F(T_(A_n))` is `HasBilinearRankAtMost`, which `MultiplicationTensorRankIff` identifies with the rank of the actual multiplication tensor.

The one-call root is used at a level `k` exactly when `ρ_k ∉ F`, which for `ρ_k² = μ_k` in the field `K` means that `μ_k` is a nonsquare in `F`; otherwise the branch `ρ_k ∈ R` is used. These choices are made in the proofs; every rank statement below holds for all nonzero parameters.

**Supports source results through imports:** `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/QuadraticRanks.lean](QuadraticRanks.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [QuadraticKernelProductRanks](QuadraticRanks.lean#L45), [QuadraticRootRanks](QuadraticRanks.lean#L58), [SquareParameterRootRanks](QuadraticRanks.lean#L71), [SquareParameterRecurrence](QuadraticRanks.lean#L80), [SquareParameterRanks](QuadraticRanks.lean#L88), [RealPositiveParameterRanks](QuadraticRanks.lean#L95), [StandardFiniteFieldSquareRank](QuadraticRanks.lean#L103), [LeafImprovedBilinearBound](QuadraticRanks.lean#L179), [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212).
- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionLeafTheorem](QuadraticRanks.lean#L118).
- [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422): [LeafImprovedBilinearBound](QuadraticRanks.lean#L179), [QuadraticLeafKernelRanks](QuadraticRanks.lean#L147), [QuadraticLeafRootRanks](QuadraticRanks.lean#L161), [RealLeafHypotheses](QuadraticRanks.lean#L192), [FiniteFieldLeafHypotheses](QuadraticRanks.lean#L202), [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212).
- [lem:transport](../../sources/2609.11588/main.tex#L2453): [BaseCaseTransport](QuadraticRanks.lean#L132).
- [eq:field-one-call-bound](../../sources/2609.11588/main.tex#L1146): [QuadraticRootRanks](QuadraticRanks.lean#L58).
- [The introductory leaf-improved rank bound](../../sources/2609.11588/main.tex#L210): [LeafImprovedBilinearBound](QuadraticRanks.lean#L179), [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212).
- [eq:field-square-bound](../../sources/2609.11588/main.tex#L1152): [SquareParameterRanks](QuadraticRanks.lean#L88), [SquareParameterRootRanks](QuadraticRanks.lean#L71), [SquareParameterRecurrence](QuadraticRanks.lean#L80), [RealPositiveParameterRanks](QuadraticRanks.lean#L95), [StandardFiniteFieldSquareRank](QuadraticRanks.lean#L103).
- [eq:real-input-products](../../sources/2609.11588/main.tex#L1196): [QuadraticRootRanks](QuadraticRanks.lean#L58), [QuadraticKernelProductRanks](QuadraticRanks.lean#L45).
- [rem:leaf-rank](../../sources/2609.11588/main.tex#L2436): [LeafRankRemark](QuadraticRanks.lean#L221).

Exact statement coverage: **16/16** aliases have proofs.

Statements: [QuadraticKernelProductRanks](QuadraticRanks.lean#L45), [QuadraticRootRanks](QuadraticRanks.lean#L58), [SquareParameterRootRanks](QuadraticRanks.lean#L71), [SquareParameterRecurrence](QuadraticRanks.lean#L80), [SquareParameterRanks](QuadraticRanks.lean#L88), [RealPositiveParameterRanks](QuadraticRanks.lean#L95), [StandardFiniteFieldSquareRank](QuadraticRanks.lean#L103), [OctonionLeafTheorem](QuadraticRanks.lean#L118), [BaseCaseTransport](QuadraticRanks.lean#L132), [QuadraticLeafKernelRanks](QuadraticRanks.lean#L147), [QuadraticLeafRootRanks](QuadraticRanks.lean#L161), [LeafImprovedBilinearBound](QuadraticRanks.lean#L179), [RealLeafHypotheses](QuadraticRanks.lean#L192), [FiniteFieldLeafHypotheses](QuadraticRanks.lean#L202), [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212), [LeafRankRemark](QuadraticRanks.lean#L221).

Proof locations: [proofs/QuadraticRanks.lean](../../proofs/2609.11588/QuadraticRanks.lean)

Direct project dependencies: [specs/Basic.lean](Basic.lean), [specs/ExtensionRankSteps.lean](ExtensionRankSteps.lean), [specs/Octonion.lean](Octonion.lean)

Direct dependents: [proofs/QuadraticRanks.lean](../../proofs/2609.11588/QuadraticRanks.lean), [proofs/LoopAlgebras/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [specs/QuadraticTensorRanks.lean](QuadraticTensorRanks.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/QuadraticRanks.lean](../../proofs/2609.11588/QuadraticRanks.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [QuadraticKernelProductRanks](QuadraticRanks.lean#L45), [QuadraticRootRanks](QuadraticRanks.lean#L58), [SquareParameterRootRanks](QuadraticRanks.lean#L71), [SquareParameterRecurrence](QuadraticRanks.lean#L80), [SquareParameterRanks](QuadraticRanks.lean#L88), [RealPositiveParameterRanks](QuadraticRanks.lean#L95), [StandardFiniteFieldSquareRank](QuadraticRanks.lean#L103), [LeafImprovedBilinearBound](QuadraticRanks.lean#L179), [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212).
- [thm:octonion-leaf](../../sources/2609.11588/main.tex#L2119): [OctonionLeafTheorem](QuadraticRanks.lean#L118).
- [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422): [LeafImprovedBilinearBound](QuadraticRanks.lean#L179), [QuadraticLeafKernelRanks](QuadraticRanks.lean#L147), [QuadraticLeafRootRanks](QuadraticRanks.lean#L161), [RealLeafHypotheses](QuadraticRanks.lean#L192), [FiniteFieldLeafHypotheses](QuadraticRanks.lean#L202), [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212).
- [lem:transport](../../sources/2609.11588/main.tex#L2453): [BaseCaseTransport](QuadraticRanks.lean#L132).
- [eq:field-one-call-bound](../../sources/2609.11588/main.tex#L1146): [QuadraticRootRanks](QuadraticRanks.lean#L58).
- [The introductory leaf-improved rank bound](../../sources/2609.11588/main.tex#L210): [LeafImprovedBilinearBound](QuadraticRanks.lean#L179), [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212).
- [eq:field-square-bound](../../sources/2609.11588/main.tex#L1152): [SquareParameterRanks](QuadraticRanks.lean#L88), [SquareParameterRootRanks](QuadraticRanks.lean#L71), [SquareParameterRecurrence](QuadraticRanks.lean#L80), [RealPositiveParameterRanks](QuadraticRanks.lean#L95), [StandardFiniteFieldSquareRank](QuadraticRanks.lean#L103).
- [eq:real-input-products](../../sources/2609.11588/main.tex#L1196): [QuadraticRootRanks](QuadraticRanks.lean#L58), [QuadraticKernelProductRanks](QuadraticRanks.lean#L45).
- [rem:leaf-rank](../../sources/2609.11588/main.tex#L2436): [LeafRankRemark](QuadraticRanks.lean#L221).

Verifies **16** exact specification aliases: [QuadraticKernelProductRanks](QuadraticRanks.lean#L45), [QuadraticRootRanks](QuadraticRanks.lean#L58), [SquareParameterRootRanks](QuadraticRanks.lean#L71), [SquareParameterRecurrence](QuadraticRanks.lean#L80), [SquareParameterRanks](QuadraticRanks.lean#L88), [RealPositiveParameterRanks](QuadraticRanks.lean#L95), [StandardFiniteFieldSquareRank](QuadraticRanks.lean#L103), [OctonionLeafTheorem](QuadraticRanks.lean#L118), [BaseCaseTransport](QuadraticRanks.lean#L132), [QuadraticLeafKernelRanks](QuadraticRanks.lean#L147), [QuadraticLeafRootRanks](QuadraticRanks.lean#L161), [LeafImprovedBilinearBound](QuadraticRanks.lean#L179), [RealLeafHypotheses](QuadraticRanks.lean#L192), [FiniteFieldLeafHypotheses](QuadraticRanks.lean#L202), [FiniteFieldLeafImprovedRanks](QuadraticRanks.lean#L212), [LeafRankRemark](QuadraticRanks.lean#L221).

Direct project dependencies: [proofs/ExtensionRankSteps.lean](../../proofs/2609.11588/ExtensionRankSteps.lean), [proofs/ParameterizedBenchmarkRank.lean](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean), [specs/QuadraticRanks.lean](QuadraticRanks.lean)

Direct dependents: [proofs/QuadraticTensorRanks.lean](../../proofs/2609.11588/QuadraticTensorRanks.lean), [proofs/SharpFields.lean](../../proofs/2609.11588/SharpFields.lean), [proofs/LoopAlgebras/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [proofs.lean](../../proofs.lean)

<a id="file-101"></a>
### 101. ParameterizedBenchmarkRank

**Purpose:** Full real multiplication rank with arbitrary nonzero parameters.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Corollary 4.3, equation (4.3), and its proof on p. 15. Scalar and imaginary coordinate extraction are fixed linear maps. The scalar/mixed stage contributes `3N-2` products, and the imaginary stage contributes its already proved real alternating-product budget. Collecting the two actual separate-product lists gives the full real bilinear decomposition, without any restriction on the signs of the nonzero real doubling parameters.

**Supports source results through imports:** `thm:arithmetic`, `thm:rank`, `eq:general-rank-bound`, `eq:one-call-rank-bound`, `cor:field-real`, `eq:field-one-call-bound`, `eq:field-square-bound`, `eq:real-input-products`, `eq:leaf-maps`, `thm:octonion-leaf`, `eq:octonion-leaf`, `thm:leaf-rank`, `eq:leaf-rank-bound`, `lem:transport`.

**Specification file:** [specs/2609.11588/ParameterizedBenchmarkRank.lean](ParameterizedBenchmarkRank.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67).
- [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422): [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67).
- [The introductory leaf-improved rank bound](../../sources/2609.11588/main.tex#L210): [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67).

Exact cited-source witnesses in this file:

- [Corollary 4.3](../../sources/literature/FastCD2026/paper.pdf#page=13): [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67), [FullRankBudgetClosed](ParameterizedBenchmarkRank.lean#L53).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [SharpResidualReconstructionBridge](ParameterizedBenchmarkRank.lean#L33), [FullMultiplicationRankStep](ParameterizedBenchmarkRank.lean#L45), [FullRankBudgetClosed](ParameterizedBenchmarkRank.lean#L53), [ParameterizedFullBudgetRank](ParameterizedBenchmarkRank.lean#L59), [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67).

Proof locations: [proofs/ParameterizedBenchmarkRank.lean](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean)

Direct project dependencies: [specs/PackedReconstruction.lean](PackedReconstruction.lean), [specs/ParameterizedAlternatingRank.lean](ParameterizedAlternatingRank.lean), [specs/SharpBilinearMaps.lean](SharpBilinearMaps.lean)

Direct dependents: [proofs/ParameterizedBenchmarkRank.lean](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/ParameterizedBenchmarkRank.lean](../../proofs/2609.11588/ParameterizedBenchmarkRank.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67).
- [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422): [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67).
- [The introductory leaf-improved rank bound](../../sources/2609.11588/main.tex#L210): [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67).

Exact cited-source witnesses in this file:

- [Corollary 4.3](../../sources/literature/FastCD2026/paper.pdf#page=13): [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67), [FullRankBudgetClosed](ParameterizedBenchmarkRank.lean#L53).

Verifies **5** exact specification aliases: [SharpResidualReconstructionBridge](ParameterizedBenchmarkRank.lean#L33), [FullMultiplicationRankStep](ParameterizedBenchmarkRank.lean#L45), [FullRankBudgetClosed](ParameterizedBenchmarkRank.lean#L53), [ParameterizedFullBudgetRank](ParameterizedBenchmarkRank.lean#L59), [ParameterizedMultiplicationRanks](ParameterizedBenchmarkRank.lean#L67).

Direct project dependencies: [proofs/PackedReconstruction.lean](../../proofs/2609.11588/PackedReconstruction.lean), [proofs/ParameterizedAlternatingRank.lean](../../proofs/2609.11588/ParameterizedAlternatingRank.lean), [specs/ParameterizedBenchmarkRank.lean](ParameterizedBenchmarkRank.lean)

Direct dependents: [proofs/QuadraticRanks.lean](../../proofs/2609.11588/QuadraticRanks.lean), [proofs.lean](../../proofs.lean)

<a id="file-102"></a>
### 102. QuadraticTensorRanks

**Purpose:** Tensor-rank forms of the field bounds.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section `subsec:bilinear-complexity` (`R_R(T_(A_n))` is the usual tensor rank over a field), Corollary `cor:field-real`, equation `eq:field-square-bound`, and Theorem `thm:leaf-rank`. Each statement repeats a bound of `QuadraticRanks.lean` for the actual three-factor multiplication tensor `T_(A_n)`, whose rank `MultiplicationTensorRankIff` identifies with the linear-form bound.

**Supports source results through imports:** `cor:field-real`, `eq:field-square-bound`, `thm:leaf-rank`, `eq:leaf-rank-bound`.

**Specification file:** [specs/2609.11588/QuadraticTensorRanks.lean](QuadraticTensorRanks.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [SquareParameterTensorRanks](QuadraticTensorRanks.lean#L27).
- [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422): [LeafImprovedTensorRank](QuadraticTensorRanks.lean#L33), [RealLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L51), [FiniteFieldLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L45).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [SquareParameterTensorRanks](QuadraticTensorRanks.lean#L27), [LeafImprovedTensorRank](QuadraticTensorRanks.lean#L33), [FiniteFieldLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L45), [RealLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L51).

Proof locations: [proofs/QuadraticTensorRanks.lean](../../proofs/2609.11588/QuadraticTensorRanks.lean)

Direct project dependencies: [specs/QuadraticRanks.lean](QuadraticRanks.lean), [specs/TensorRank.lean](TensorRank.lean)

Direct dependents: [proofs/QuadraticTensorRanks.lean](../../proofs/2609.11588/QuadraticTensorRanks.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/2609.11588/QuadraticTensorRanks.lean](../../proofs/2609.11588/QuadraticTensorRanks.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [cor:field-real](../../sources/2609.11588/main.tex#L1133): [SquareParameterTensorRanks](QuadraticTensorRanks.lean#L27).
- [thm:leaf-rank](../../sources/2609.11588/main.tex#L2422): [LeafImprovedTensorRank](QuadraticTensorRanks.lean#L33), [RealLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L51), [FiniteFieldLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L45).

Verifies **4** exact specification aliases: [SquareParameterTensorRanks](QuadraticTensorRanks.lean#L27), [LeafImprovedTensorRank](QuadraticTensorRanks.lean#L33), [FiniteFieldLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L45), [RealLeafImprovedTensorRanks](QuadraticTensorRanks.lean#L51).

Direct project dependencies: [proofs/QuadraticRanks.lean](../../proofs/2609.11588/QuadraticRanks.lean), [proofs/TensorRank.lean](../../proofs/2609.11588/TensorRank.lean), [specs/QuadraticTensorRanks.lean](QuadraticTensorRanks.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

## Maintaining this guide

Run `python3 scripts/review-guides` after changing modules, imports, source comments, or statements. Run `python3 scripts/review-guides --check` to check every guide without writing them. Every project Lean file must be rooted, indexed, and linked; all project imports must resolve. Run `scripts/check` for the separate Lean build and kernel-axiom audit.
