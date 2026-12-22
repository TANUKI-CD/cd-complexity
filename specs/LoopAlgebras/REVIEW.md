# Review guide: Quasilinear multiplication in Cayley–Dickson loop algebras

Theorems A and B for the compiled algorithms, the scalar-schedule theorem with its exact product count, the splitting and scalar-summand lemmas, both decomposition theorems, the operation counts and separated products of both algorithms, the rank identities and explicit rank bounds, and the characteristic-2 results have kernel-checked proofs for arXiv:2611.39853v1 (26 November 2026). Every named result carries a correspondence note in the source map. Remark rem:k-fold and the literature values quoted in Remark rem:loop-rank-small are not formalized.

Paper: [preserved source](../../sources/quasilinear-loop-algebras/main.tex).

## Reading this guide

Start with the statements in the entry points below. The numbered entries follow specification dependencies; the separate proof dependencies may cross this order. Read each specification's definitions, hypotheses, quantifier order, and source comments before its proof. Each proof declaration has an exact `Statements.*` specification; the proof file introduces no new definitions.

The compiled-type audit requires each proof to quantify exactly its specification's parameters and universes. Extra proof hypotheses and specializations are rejected. Intended field, dimension and finiteness assumptions are retained explicitly in aliases when their bodies would otherwise omit them.

Each entry documents the specification and proof separately, including every direct project import and every direct importer. Reverse links include both specification and proof users and the root import files. Mathlib imports remain visible in the linked Lean headers. ‘Supports’ follows transitive imports at file level; a public import can expose more declarations than a particular proof uses.

A statement with a conditional premise proves that implication. The presence of a proof does not remove its premises. Counts below describe exact specification aliases with proof declarations; `scripts/check` independently builds and kernel-checks all those declarations and audits their axioms.

The public declaration namespace remains `MachineProofs.LoopAlgebras`; filesystem directories identify the source paper. Dots in arXiv directory names are quoted in imports, for example `specs.«2610.26737».Main`. For a single-file build, pass its path to `scripts/lake build`.

## Entry points

- [Main](#file-6)
- [AlgorithmResources](#file-33)
- [UniformSchedules](#file-26)
- [Splitting](#file-3)
- [BilinearComplexity](#file-30)
- [CharacteristicTwo](#file-28)
- [Lifting](#file-34)
- [CentralAlgorithm](#file-31)
- [ScalarSchedule](#file-18)
- [Tensor](#file-29)
- [CentralProduct](#file-23)
- [CentralSignedBasis](#file-32)
- [Schedule](#file-25)
- [Structure](#file-20)
- [NormalDecomposition](#file-17)
- [SharpCoefficients](#file-19)
- [Cited mathematical results](#cited-mathematical-results)
- [Shared arithmetic infrastructure](../Arithmetic/REVIEW.md)

## Exact statement map

This explicit correspondence covers every named theorem, lemma, corollary, and proposition in the preserved source, followed by selected additional claims. Each alias links to its exact specification; completed witnesses also link to their proofs. Explicitly incomplete results are marked unproved or partial. Ordinary hypotheses remain in the statements; the last column identifies additional theorem inputs. The correspondence is recorded in [the source statement map](../../sources/quasilinear-loop-algebras/lean-coverage.json). Its check detects a changed source, omitted review entries, missing required proof witnesses, unresolved source references, or stale links. Semantic accuracy still requires reviewing the linked statements against the source.

### Named results

| Source claim | Exact specifications and proofs | Additional inputs |
| --- | --- | --- |
| [thm:main-a: Theorem A: quasilinear multiplication in R[Q_n] by Algorithm alg:loop](../../sources/quasilinear-loop-algebras/main.tex#L142) Correspondence: exact. For every commutative ring R with 2 a unit there are constants such that, for every n >= 1, a scalar arithmetic program computes the product of R[Q_n] with at most C*n*2^n operations and C'*2^n auxiliary coefficients (QuasilinearLoopMultiplication), and this program is the compiled Algorithm alg:loop calling the schedule of Theorem thm:schedule (LoopAlgorithmQuasilinear). As in the source, the constants are chosen after R; the proof takes them from UniformScalarSchedules, whose constants do not depend on R either. | [QuasilinearLoopMultiplication](Main.lean#L96) ([proof](../../proofs/LoopAlgebras/Main.lean#L20)); [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L295)) | none |
| [thm:main-b: Theorem B: quasilinear multiplication in R[Q_n * Q_m] by Algorithm alg:central](../../sources/quasilinear-loop-algebras/main.tex#L161) Correspondence: exact. O(D log N_n log N_m) = O(nmD) is written C*n*m*D and O(D) is written C'*D, with constants chosen after R and independent of n, m and the inputs. CentralAlgorithmQuasilinear states the bounds for the compiled Algorithm alg:central calling the schedules of Theorem thm:schedule. | [QuasilinearCentralMultiplication](CentralAlgorithm.lean#L104) ([proof](../../proofs/LoopAlgebras/Main.lean#L23)); [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L315)) | none |
| [thm:schedule: Theorem 2.1: the scalar schedule E_n of A_n and its properties (i)-(iii)](../../sources/quasilinear-loop-algebras/main.tex#L223) Correspondence: exact. The schedule is that of the proof: Algorithm 3.5 of 2609.11588 with every parameter -1 over S = R[t]/(t^2+1) with basis {1, iota}, rho_k = iota, the projections Re and Im, the level-two base case and the one-call root. Property (i) is the ordered product contract: each input-dependent product is L_i(a)M_i(a') with each form computed from one operand, and the output satisfies eq:bilinear-identity. Properties (ii) and (iii) are the bounds tau_n <= C*n*2^n and C'*2^n auxiliary coefficients, with constants independent of n and, in UniformScalarSchedules, of R; that schedule has exactly p_n = (9n-15)2^(n-1)+10 products for every n >= 1, as in Remark rem:products. Copies and loads of the stored zero are the free bookkeeping instructions of the operation model. | [StandardScalarSchedules](ScalarSchedule.lean#L126) ([proof](../../proofs/LoopAlgebras/ScalarSchedule.lean#L216)); [ScalarScheduleContractCorrect](ScalarSchedule.lean#L117) ([proof](../../proofs/LoopAlgebras/ScalarSchedule.lean#L180)); [ScalarRegisterInvariant](ScalarSchedule.lean#L110) ([proof](../../proofs/LoopAlgebras/ScalarSchedule.lean#L130)); [ScalarProductCount](ScalarSchedule.lean#L76) ([proof](../../proofs/LoopAlgebras/ScalarSchedule.lean#L28)); [UniformScalarSchedules](UniformSchedules.lean#L86) ([proof](../../proofs/LoopAlgebras/UniformSchedules.lean#L54)) | none |
| [lem:splitting: Lemma 2.3: the splitting R[L] \cong R[G] \oplus R^sigma[G] for a central involution](../../sources/quasilinear-loop-algebras/main.tex#L403) Correspondence: exact. L is an arbitrary finite loop given by its product and identity, z a central element of order two, G the quotient of L by the equivalence relation generated by w ~ zw with the induced product, u a transversal with u_1 = 1 and sigma its sign table. The statement gives the linear bijection (kappa, epsilon), its inverse eq:loop-inverse, multiplicativity for both products and the image of the unit; 2 in R^x is given by an element half with half*2 = 1. | [SplittingLemma](Splitting.lean#L198) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L140)); [InvolutionQuotientProduct](Splitting.lean#L150) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L60)); [InvolutionClassPairs](Splitting.lean#L160) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L32)); [TransversalUniqueExpression](Splitting.lean#L175) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L88)); [TransversalSignEquation](Splitting.lean#L183) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L117)) | none |
| [lem:scalar-summand: Lemma 2.4: R_F(F^k \oplus B) = k + R_F(B)](../../sources/quasilinear-loop-algebras/main.tex#L511) Correspondence: exact. B is a finite-dimensional F-vector space with an F-bilinear multiplication, neither associativity nor a unit being assumed; F^k \oplus B is (Fin k -> F) x B with componentwise products; R_F is the least length of an expression (bilinearComplexity). ScalarSummandIndexed proves the identity for any finite index set and any multiplication of B with a finite expression. | [ScalarSummandRank](BilinearComplexity.lean#L126) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L230)); [ScalarSummandIndexed](BilinearComplexity.lean#L118) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L172)); [ScalarSummandStep](BilinearComplexity.lean#L110) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L129)); [BilinearComplexityLeIff](BilinearComplexity.lean#L63) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L33)); [FiniteDimensionalBilinearExists](BilinearComplexity.lean#L72) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L42)) | none |
| [thm:decomposition: Theorem 3.2: R[Q_n] \cong R[C_2^n] \oplus A_n(R) \cong R^N \oplus A_n(R)](../../sources/quasilinear-loop-algebras/main.tex#L580) Correspondence: exact. The equivalences are R-linear bijections preserving products, with the displayed formulas for kappa, epsilon and the unit. | [LoopDecompositionEquivalence](Structure.lean#L62) ([proof](../../proofs/LoopAlgebras/Structure.lean#L41)); [LoopDecompositionUnits](BasisAlgebra.lean#L75) ([proof](../../proofs/LoopAlgebras/BasisAlgebra.lean#L129)); [LoopDiagonalizedEquivalence](Structure.lean#L88) ([proof](../../proofs/LoopAlgebras/Structure.lean#L103)) | none |
| [prop:loop-correctness: Proposition 3.4: correctness, cost, storage and separated products of Algorithm alg:loop](../../sources/quasilinear-loop-algebras/main.tex#L660) Correspondence: exact, with every count an equality. For any called schedule of A_n the compiled algorithm has tau_n + 3nN + 10N operations: 6N additions and subtractions and 2N halvings for the changes of coordinates, and 3nN additions and subtractions, N products and N scalings by N^-1 for the transform step. Its auxiliary storage is at most that of the schedule plus 18N. If the schedule has separated products, so has the algorithm, with exactly N + p_n products for E_n. | [LoopAlgorithmCorrect](Main.lean#L86) ([proof](../../proofs/LoopAlgebras/Algorithm.lean#L19)); [LoopProgramCorrect](Schedule.lean#L244) ([proof](../../proofs/LoopAlgebras/Schedule.lean#L257)); [LoopProgramTypeCounts](AlgorithmResources.lean#L54) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L98)); [LoopPhaseTypeCounts](AlgorithmResources.lean#L39) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L37)); [LoopProgramSeparated](AlgorithmResources.lean#L75) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L208)); [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L295)) | none |
| [prop:loop-rank: Proposition 3.5: R_F(F[Q_n]) = N + R_F(A_n(F))](../../sources/quasilinear-loop-algebras/main.tex#L732) Correspondence: exact, for every field F of characteristic different from 2 and every n >= 1. | [LoopRankIdentity](BilinearComplexity.lean#L134) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L237)) | none |
| [cor:loop-rank-bounds: Corollary 3.6: explicit bounds for R_F(A_n(F)) and R_F(F[Q_n])](../../sources/quasilinear-loop-algebras/main.tex#L752) Correspondence: exact. Part (i) holds for n >= 4 and part (ii), when -1 is a square in F, for n >= 2. The proof uses Theorem A.5 and Corollary 4.4 of 2609.11588 (LeafImprovedBilinearBound and SquareParameterRanks of that formalization) with every parameter -1; the difference of the two bounds is (12n-45)2^(n-3)+6 > 0. | [LoopRankExplicitBounds](BilinearComplexity.lean#L143) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L272)); [LoopRankBoundDifference](BilinearComplexity.lean#L158) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L250)) | none |
| [thm:central-decomposition: Theorem 4.2: R[Q_n * Q_m] \cong R[C_2^(n+m)] \oplus (A_n \otimes_R A_m) \cong R^D \oplus (A_n \otimes_R A_m)](../../sources/quasilinear-loop-algebras/main.tex#L921) Correspondence: exact, with the module tensor product A_n(R) \otimes_R A_m(R) and its product (a \otimes b)(a' \otimes b') = aa' \otimes bb'. | [CentralTensorDecomposition](Tensor.lean#L56) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L157)); [CentralDiagonalizedDecomposition](Tensor.lean#L69) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L178)) | none |
| [lem:coefficient-extension: Lemma 4.3: ordered coefficient extension](../../sources/quasilinear-loop-algebras/main.tex#L996) Correspondence: exact. The expression of A_n may be any finite expression, in particular that of Theorem thm:schedule(i); the order of the operands is preserved. | [TensorCoefficientExtension](Tensor.lean#L84) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L20)) | none |
| [lem:signed-correctness: Lemma 4.5: correctness of the signed routine](../../sources/quasilinear-loop-algebras/main.tex#L1055) Correspondence: exact for every pair of schedules computing the products of A_n and A_m, the outer one with separated products, in particular E_n and E_m. | [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L21)) | none |
| [prop:central-correctness: Proposition 4.7: correctness, cost, storage and separated products of Algorithm alg:central](../../sources/quasilinear-loop-algebras/main.tex#L1113) Correspondence: exact. The count N_m l_n + p_n tau_m + 3(n+m)D + 10D holds with equality, the auxiliary storage is at most s_n N_m + 20D + N_m + s_m + 2, and the algorithm has exactly D + p_n p_m products, which are separated when both schedules have separated products. | [CentralAlgorithmCorrect](CentralAlgorithm.lean#L80) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L52)); [CentralProgramCorrect](CentralAlgorithm.lean#L85) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L65)); [CentralProgramProducts](AlgorithmResources.lean#L98) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L277)); [CentralProgramSeparated](AlgorithmResources.lean#L107) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L286)); [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L315)) | none |
| [prop:central-rank: Proposition 4.8: R_F(F[Q_n * Q_m]) = D + R_F(A_n(F) \otimes_F A_m(F))](../../sources/quasilinear-loop-algebras/main.tex#L1206) Correspondence: exact, for every field F of characteristic different from 2 and n, m >= 1, including the bound by R_F(A_n(F)) R_F(A_m(F)) and, for n, m >= 4, the explicit product bound. | [CentralRankIdentity](BilinearComplexity.lean#L175) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L346)); [TensorProductComplexityBound](BilinearComplexity.lean#L98) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L120)); [TensorProductRankBound](BilinearComplexity.lean#L89) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L84)) | none |
| [prop:char2-no-splitting: Proposition 5.1: no splitting in characteristic 2](../../sources/quasilinear-loop-algebras/main.tex#L1290) Correspondence: exact, over every field of characteristic 2, for Q_n with n >= 1 and for Q_n * Q_m with n, m >= 1. Bracketings are binary trees; a decomposition as a direct sum of two nonzero ideals is a pair of nonzero complementary two-sided ideals. CharTwoSignedNoSplitting proves the statement for every sign table vanishing at the identity index. | [CharTwoNoSplitting](CharacteristicTwo.lean#L142) ([proof](../../proofs/LoopAlgebras/CharacteristicTwo.lean#L364)); [CharTwoSignedNoSplitting](CharacteristicTwo.lean#L127) ([proof](../../proofs/LoopAlgebras/CharacteristicTwo.lean#L149)) | none |
| [lem:lifting: Lemma 5.2: lifting to Z[t] and to E = F_p[t]/(phi)](../../sources/quasilinear-loop-algebras/main.tex#L1395) Correspondence: exact. The lift of x has the binary digit polynomials of its coefficients; the product of the lifts has degree at most 2k-2 and coefficients in [0, 2kD], and it is the unique digit representative of the product in E[L], for every prime p > 2kD and every monic phi of degree 2k-1. | [LiftingLemma](Lifting.lean#L116) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L232)); [CentralLiftingLemma](Lifting.lean#L130) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L236)); [SignedLiftingLemma](Lifting.lean#L100) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L113)); [DigitRepresentativeUnique](Lifting.lean#L83) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L39)); [BinaryIrreducibleMonic](Lifting.lean#L91) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L28)) | none |
| [prop:lift-correctness: Proposition 5.4: correctness and cost of Algorithm alg:lift](../../sources/quasilinear-loop-algebras/main.tex#L1463) Correspondence: exact. Algorithm alg:lift returns xy; its arithmetic in E is one run of the compiled Algorithm alg:loop or alg:central, with at most C*n*N or C*n*m*D operations for a constant independent of n, m, p, phi and f, and the remaining work is one reduction of each of the |L| = 2N or 2D coordinates. | [LiftedLoopMultiplication](Lifting.lean#L152) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L242)); [LiftedCentralMultiplication](Lifting.lean#L173) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L276)) | none |

### Additional source claims

| Source claim | Exact specifications and proofs | Additional inputs |
| --- | --- | --- |
| [The signed-XOR rule and the standard product over every ring](../../sources/quasilinear-loop-algebras/main.tex#L216) | [UnsignedBasisRule](Basic.lean#L143) ([proof](../../proofs/LoopAlgebras/SignedBasis.lean#L53)); [SignedBasisRule](Basic.lean#L169) ([proof](../../proofs/LoopAlgebras/SignedBasis.lean#L86)); [StandardProductConvolution](Decomposition.lean#L70) ([proof](../../proofs/LoopAlgebras/Decomposition.lean#L56)); [CoefficientBasisProduct](Decomposition.lean#L51) ([proof](../../proofs/LoopAlgebras/Decomposition.lean#L30)) | none |
| [Remark 2.2: the three-product identity, the kernel count c_j and p_n](../../sources/quasilinear-loop-algebras/main.tex#L273) Correspondence: exact. | [RemarkThreeProductIdentity](UniformSchedules.lean#L62) ([proof](../../proofs/LoopAlgebras/UniformSchedules.lean#L40)); [RemarkKernelProducts](UniformSchedules.lean#L71) ([proof](../../proofs/LoopAlgebras/UniformSchedules.lean#L44)); [RemarkProductArithmetic](UniformSchedules.lean#L51) ([proof](../../proofs/LoopAlgebras/UniformSchedules.lean#L27)); [UniformScalarSchedules](UniformSchedules.lean#L86) ([proof](../../proofs/LoopAlgebras/UniformSchedules.lean#L54)); [LoopCoefficientQuotientBasis](Coefficients.lean#L92) ([proof](../../proofs/LoopAlgebras/Coefficients.lean#L68)); [LoopCoefficientQuotientEquivalence](Coefficients.lean#L80) ([proof](../../proofs/LoopAlgebras/Coefficients.lean#L34)); [LoopCoefficientProperties](Coefficients.lean#L62) ([proof](../../proofs/LoopAlgebras/Coefficients.lean#L18)) | none |
| [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342) | [HadamardMatrixEntries](HadamardMatrix.lean#L35) ([proof](../../proofs/LoopAlgebras/HadamardMatrix.lean#L19)); [HadamardSquare](Main.lean#L70) ([proof](../../proofs/LoopAlgebras/Hadamard.lean#L49)); [HadamardConvolution](Main.lean#L75) ([proof](../../proofs/LoopAlgebras/Hadamard.lean#L59)); [HadamardLinearEquivalence](Structure.lean#L80) ([proof](../../proofs/LoopAlgebras/Structure.lean#L82)); [HadScheduleLinearCounts](XorFine.lean#L29) ([proof](../../proofs/LoopAlgebras/XorFine.lean#L20)); [HadProgramCorrect](HadamardSchedule.lean#L208) ([proof](../../proofs/LoopAlgebras/HadamardSchedule.lean#L226)) | none |
| [Signs, transversal and the maps kappa and epsilon for a central involution](../../sources/quasilinear-loop-algebras/main.tex#L365) | [InvolutionSigns](Splitting.lean#L167) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L23)); [TransversalSignEquation](Splitting.lean#L183) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L117)); [TransversalUniqueExpression](Splitting.lean#L175) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L88)); [SplittingLemma](Splitting.lean#L198) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L140)) | none |
| [The splitting as an instance of de Barros, Proposition 3.1, and the basis delta_t of the kernel](../../sources/quasilinear-loop-algebras/main.tex#L460) The literature proposition is proved in its quotient-map form; the delta_t basis and the identification of the kernel with R^sigma[G] are proved for Q_n and its quotient C_2^n. | [DeBarrosProposition31](NormalDecomposition.lean#L98) ([proof](../../proofs/LoopAlgebras/NormalDecomposition.lean#L115)); [GeneralNormalQuotientDecomposition](NormalDecomposition.lean#L85) ([proof](../../proofs/LoopAlgebras/NormalDecomposition.lean#L77)); [QuotientKernelDecomposition](Structure.lean#L71) ([proof](../../proofs/LoopAlgebras/Structure.lean#L65)); [QuotientKernelBasis](Kernel.lean#L108) ([proof](../../proofs/LoopAlgebras/Kernel.lean#L91)); [KernelAlgebraIdentification](Kernel.lean#L133) ([proof](../../proofs/LoopAlgebras/Kernel.lean#L135)) | none |
| [Bilinear complexity: least length, isomorphism invariance and tensor rank](../../sources/quasilinear-loop-algebras/main.tex#L480) The least length is attained when an expression exists, which holds for every finite-dimensional algebra; the shared statement BilinearTensorRankIff in specs/Arithmetic identifies it with the tensor rank of the multiplication tensor. | [BilinearComplexityLeIff](BilinearComplexity.lean#L63) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L33)); [BilinearComplexityIsomorphism](BilinearComplexity.lean#L79) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L59)); [FiniteDimensionalBilinearExists](BilinearComplexity.lean#L72) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L42)) | none |
| [Equation eq:rank-tensor](../../sources/quasilinear-loop-algebras/main.tex#L496) | [TensorProductRankBound](BilinearComplexity.lean#L89) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L84)); [TensorProductComplexityBound](BilinearComplexity.lean#L98) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L120)) | none |
| [R_F(A_n(F)) <= p_n over a field of characteristic different from 2](../../sources/quasilinear-loop-algebras/main.tex#L500) | [StandardCDSharpRank](SharpCoefficients.lean#L37) ([proof](../../proofs/LoopAlgebras/SharpCoefficients.lean#L36)) | none |
| [The Cayley-Dickson loop and its loop algebra](../../sources/quasilinear-loop-algebras/main.tex#L565) | [SignedBasisInjective](Basic.lean#L176) ([proof](../../proofs/LoopAlgebras/Basic.lean#L16)); [SignedLoopLaws](SignedLoop.lean#L126) ([proof](../../proofs/LoopAlgebras/SignedLoop.lean#L89)); [SignedSignInterpretation](SignedLoop.lean#L204) ([proof](../../proofs/LoopAlgebras/SignedLoop.lean#L210)); [LoopBasisExpansion](BasisAlgebra.lean#L35) ([proof](../../proofs/LoopAlgebras/BasisAlgebra.lean#L18)); [LoopBasisProduct](BasisAlgebra.lean#L39) ([proof](../../proofs/LoopAlgebras/BasisAlgebra.lean#L23)); [LoopProductAdd](BasisAlgebra.lean#L45) ([proof](../../proofs/LoopAlgebras/BasisAlgebra.lean#L35)); [LoopProductSMul](BasisAlgebra.lean#L50) ([proof](../../proofs/LoopAlgebras/BasisAlgebra.lean#L48)); [LoopProductUnit](BasisAlgebra.lean#L55) ([proof](../../proofs/LoopAlgebras/BasisAlgebra.lean#L62)) | none |
| [The central element -1 and the quotient loop of Q_n](../../sources/quasilinear-loop-algebras/main.tex#L603) | [SignSubloopCard](SignedLoop.lean#L144) ([proof](../../proofs/LoopAlgebras/SignedLoop.lean#L119)); [SignSubloopCentral](SignedLoop.lean#L148) ([proof](../../proofs/LoopAlgebras/SignedLoop.lean#L134)); [SignSubloopNormal](SignedLoop.lean#L173) ([proof](../../proofs/LoopAlgebras/SignedLoop.lean#L178)); [SignQuotientEquivalence](SignedLoop.lean#L197) ([proof](../../proofs/LoopAlgebras/SignedLoop.lean#L200)) | none |
| [Algorithm alg:loop as a program](../../sources/quasilinear-loop-algebras/main.tex#L642) | [LoopScheduleCorrect](Schedule.lean#L234) ([proof](../../proofs/LoopAlgebras/Schedule.lean#L228)); [LoopProgramCorrect](Schedule.lean#L244) ([proof](../../proofs/LoopAlgebras/Schedule.lean#L257)); [LoopAlgorithmCorrect](Main.lean#L86) ([proof](../../proofs/LoopAlgebras/Algorithm.lean#L19)) | none |
| [The exact product count N + p_n of Algorithm alg:loop](../../sources/quasilinear-loop-algebras/main.tex#L717) | [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L295)); [LoopProgramTypeCounts](AlgorithmResources.lean#L54) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L98)) | none |
| [Remark 3.7: R_R(C) = 3, R_R(R[Q_1]) = 5 and R_R(R[Q_2]) = 4 + R_R(A_2(R))](../../sources/quasilinear-loop-algebras/main.tex#L794) Over the real numbers. The value 8 for the quaternions, hence 12 for R[Q_2], is quoted from the literature and is recorded under Context below. | [ComplexRealComplexity](SmallRanks.lean#L25) ([proof](../../proofs/LoopAlgebras/SmallRanks.lean#L19)); [SmallLoopRanks](SmallRanks.lean#L30) ([proof](../../proofs/LoopAlgebras/SmallRanks.lean#L75)) | none |
| [The level-two schedule exceeds the leaf bound by 9*2^(n-3) products](../../sources/quasilinear-loop-algebras/main.tex#L792) | [LevelTwoScheduleExcess](BilinearComplexity.lean#L165) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L263)) | none |
| [Definition of the central product as the signed basis tensors](../../sources/quasilinear-loop-algebras/main.tex#L854) | [CentralSignedBasisRule](CentralSignedBasis.lean#L59) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L79)); [CentralPairMap](CentralSignedBasis.lean#L74) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L132)); [CentralCosets](CentralProduct.lean#L108) ([proof](../../proofs/LoopAlgebras/CentralProduct.lean#L21)); [CentralCoordinateEquivalence](CentralProduct.lean#L115) ([proof](../../proofs/LoopAlgebras/CentralProduct.lean#L41)); [CentralQuotientProduct](CentralProduct.lean#L123) ([proof](../../proofs/LoopAlgebras/CentralProduct.lean#L57)); [CentralOrder](CentralProduct.lean#L129) ([proof](../../proofs/LoopAlgebras/CentralProduct.lean#L74)); [CentralSignedOrder](CentralSignedBasis.lean#L85) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L22)); [CentralInterchangeIsomorphism](CentralSignedBasis.lean#L90) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L26)); [SignedLoopCenter](CentralSignedBasis.lean#L97) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L47)) | none |
| [The index map h is a group isomorphism](../../sources/quasilinear-loop-algebras/main.tex#L894) | [CentralIndexXor](CentralProduct.lean#L102) ([proof](../../proofs/LoopAlgebras/CentralProduct.lean#L15)) | none |
| [Standard tensor basis and multiplication of A_n \otimes_R A_m](../../sources/quasilinear-loop-algebras/main.tex#L849) | [CentralTensorBasis](Tensor.lean#L100) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L42)); [CentralTensorPureCoordinates](Tensor.lean#L95) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L46)); [CentralTensorProduct](Tensor.lean#L107) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L93)); [CentralSignedExtension](Tensor.lean#L117) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L51)) | none |
| [Algorithm alg:signed and its resources](../../sources/quasilinear-loop-algebras/main.tex#L1035) The expanded row program has exactly p_n p_m products, and they are separated (RowProgramProducts and RowProgramSeparated in specs/Arithmetic/RowSeparation.lean). | [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L21)); [CentralSignedProgramCost](CentralAlgorithm.lean#L64) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L40)); [CentralSignedProgramStorage](CentralAlgorithm.lean#L72) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L45)); [CentralProgramProducts](AlgorithmResources.lean#L98) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L277)); [CentralProgramSeparated](AlgorithmResources.lean#L107) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L286)) | none |
| [Algorithm alg:central as a program](../../sources/quasilinear-loop-algebras/main.tex#L1093) | [CentralAlgorithmCorrect](CentralAlgorithm.lean#L80) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L52)); [CentralProgramCorrect](CentralAlgorithm.lean#L85) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L65)) | none |
| [The exact product count D + p_n p_m of Algorithm alg:central](../../sources/quasilinear-loop-algebras/main.tex#L1190) | [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L315)); [CentralProgramProducts](AlgorithmResources.lean#L98) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L277)) | none |
| [Algorithm alg:lift](../../sources/quasilinear-loop-algebras/main.tex#L1446) | [LiftedLoopMultiplication](Lifting.lean#L152) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L242)); [LiftedCentralMultiplication](Lifting.lean#L173) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L276)) | none |
| [The historical n=4 case: the 1996 M_1 presentation and Proposition 6.6(i)](../../sources/quasilinear-loop-algebras/main.tex#L628) M_1 is defined independently by the cited quaternion and natural-involution doubling rules and is isomorphic to Q_n at n=4; its loop algebra decomposes as stated. | [SignedDoublingInverse](LiteratureDoubling.lean#L123) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L18)); [SignedDoublingMultiplication](LiteratureDoubling.lean#L129) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L28)); [LiteratureQuaternionPresentation](LiteratureDoubling.lean#L136) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L40)); [LiteratureOctonionPresentation](LiteratureDoubling.lean#L146) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L45)); [LiteratureOctonionCommutant](LiteratureDoubling.lean#L156) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L50)); [LiteratureOctonionCenter](LiteratureDoubling.lean#L162) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L55)); [LiteratureFlexiblePresentation](LiteratureDoubling.lean#L176) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L63)); [LiteratureFlexibleAlgebraEquivalence](LiteratureDoubling.lean#L187) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L103)); [DeBarrosJuriaansProposition66i](LiteratureDoubling.lean#L199) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L126)); [DeBarrosJuriaansProposition66iField](LiteratureDoubling.lean#L210) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L136)) | none |

### Context and coverage boundary

The following source passages provide context or nonmathematical prose. Their reference checks are separate from Lean proofs, and none is an additional theorem input.

| Source passage | Role and Lean status | Reference check |
| --- | --- | --- |
| [Applications, history and the cited decompositions](../../sources/quasilinear-loop-algebras/main.tex#L109) | Motivation and literature context; no Lean proof claimed | Applications to codes and cryptosystems and the priority discussion are not mathematical claims of the paper. |
| [The quaternion rank 8 and Winograd's rank formula](../../sources/quasilinear-loop-algebras/main.tex#L805) | Cited literature values; no Lean proof claimed | The real rank 8 of the quaternions (Howell-Lafon, Lysikov), hence the value 12 for R[Q_2], and Winograd's formula for F[t]/(f) are cited without a Lean proof. The other values of Remark rem:loop-rank-small are proved (SmallLoopRanks). |
| [Remark rem:k-fold for more than two factors](../../sources/quasilinear-loop-algebras/main.tex#L1232) | Remark on k-fold central products; no Lean proof claimed | The k-fold decomposition, its operation count and its rank inequality are not formalized, and no named result uses them. |
| [The model of Algorithm alg:lift](../../sources/quasilinear-loop-algebras/main.tex#L1491) | Scope remark; no Lean proof claimed | No bound in operations over K is claimed; the proved statements count operations in E and coefficient reductions, as in Proposition prop:lift-correctness. |
| [The pycdloop implementation, benchmarks and floating-point measurements](../../sources/quasilinear-loop-algebras/main.tex#L1503) | Software and empirical assertions; no Lean proof claimed | Timings, error measurements, software availability and default selections are outside the Lean claims. The counts quoted there (p_4 = 178, p_7 = 3082, N_n^2 products for the rows, and 37,258 products of the real octonion-leaf schedule of 2609.11588 at N = 1024) follow from proved product formulas. |
| [Outlook and applications](../../sources/quasilinear-loop-algebras/main.tex#L1904) | Motivation and future work; no Lean proof claimed | Open questions and proposed applications are not claims of the paper. |

**Remaining source coverage:**

- All seventeen named results of arXiv:2611.39853v1 have exact proved witnesses, and each named-result note records the correspondence. The entries below state the limits of the verification.
- Remark rem:k-fold (central products of more than two factors) is not formalized.
- Remark rem:loop-rank-small cites the real rank 8 of the quaternions (Howell-Lafon, Lysikov) and Winograd's rank formula without Lean proofs; its other values are proved.
- Implementation behavior, benchmark times, floating-point measurements and software availability in Section 6 are outside the Lean arithmetic-program theorems.

### Source review record

These entries record comparisons of the source argument with the exact specifications. Each entry states its scope and links the proof witnesses; it does not certify unlisted sections.

**[Preliminaries: the scalar schedule, the transform, the splitting and scalar summands](../../sources/quasilinear-loop-algebras/main.tex#L191).** Section 2: the Cayley-Dickson product and the signed-XOR rule, Theorem thm:schedule and Remark rem:products, the Walsh-Hadamard transform, loops with a central involution and Lemma lem:splitting, bilinear complexity and Lemma lem:scalar-summand.

- The schedule of Theorem thm:schedule is the one-call program of 2609.11588 for S = R[t]/(t^2+1) with the three-product formula, compiled so that every constant assignment loads zero. Its product count is exactly (9n-15)2^(n-1)+10 for n >= 2, and its time and storage constants do not depend on n or on the ring.
- The splitting lemma holds for an arbitrary finite loop with a central element of order two, the quotient by {1, z}, an arbitrary transversal with u_1 = 1 and its sign table. The map is a linear bijection preserving both products and the units, with the displayed inverse.
- R_F is the least length of an expression with linear forms, and Lemma lem:scalar-summand follows by removing one scalar coordinate and one term at a time, for any finite index set.
- The citations of 2609.11588 (Algorithm 3.5, Proposition 3.6, Corollaries 3.4, 4.2, 4.3 and 4.4, Proposition 4.5, Theorem A.5, Appendix A and Table 7) match its arXiv v5 numbering and content. The branch of Algorithm 3.5 for rho_n in R is never taken, since the one-call root is used at the top and iota is not in the image of R.

Review witnesses: [StandardScalarSchedules](ScalarSchedule.lean#L126) ([proof](../../proofs/LoopAlgebras/ScalarSchedule.lean#L216)); [UniformScalarSchedules](UniformSchedules.lean#L86) ([proof](../../proofs/LoopAlgebras/UniformSchedules.lean#L54)); [SplittingLemma](Splitting.lean#L198) ([proof](../../proofs/LoopAlgebras/Splitting.lean#L140)); [ScalarSummandRank](BilinearComplexity.lean#L126) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L230)); [HadamardSquare](Main.lean#L70) ([proof](../../proofs/LoopAlgebras/Hadamard.lean#L49)).

**[The Cayley-Dickson loop, its decomposition, Algorithm alg:loop and the rank identity](../../sources/quasilinear-loop-algebras/main.tex#L558).** Section 3: the definition of Q_n and R[Q_n], Theorem thm:decomposition, Algorithm alg:loop, Proposition prop:loop-correctness with its cost proof and product count, Proposition prop:loop-rank, Corollary cor:loop-rank-bounds and Remark rem:loop-rank-small.

- The formal signed basis is injective in A_n(Z) and multiplies by the signed-XOR rule; the loop laws and the bilinear loop-algebra product follow.
- The compiled Algorithm alg:loop has exactly tau_n + 3nN + 10N operations, split into additions, halvings, products and normalizations as in the cost proof, at most 18N further auxiliary coefficients, and separated products whenever its schedule has separated products.
- The rank identity follows from the diagonalized decomposition, isomorphism invariance and the scalar-summand lemma; the explicit bounds use the leaf-improved bound and the square-parameter bound of 2609.11588 with every parameter -1.
- In Remark rem:loop-rank-small the values R_R(C) = 3 and R_R(R[Q_1]) = 5 and the identity R_R(R[Q_2]) = 4 + R_R(A_2(R)) hold over the real numbers; the quoted quaternion rank 8 and Winograd's formula are cited without proof.

Review witnesses: [SignedBasisRule](Basic.lean#L169) ([proof](../../proofs/LoopAlgebras/SignedBasis.lean#L86)); [LoopDecompositionEquivalence](Structure.lean#L62) ([proof](../../proofs/LoopAlgebras/Structure.lean#L41)); [LoopProgramCorrect](Schedule.lean#L244) ([proof](../../proofs/LoopAlgebras/Schedule.lean#L257)); [LoopProgramTypeCounts](AlgorithmResources.lean#L54) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L98)); [LoopProgramSeparated](AlgorithmResources.lean#L75) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L208)); [LoopRankIdentity](BilinearComplexity.lean#L134) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L237)); [LoopRankExplicitBounds](BilinearComplexity.lean#L143) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L272)); [SmallLoopRanks](SmallRanks.lean#L30) ([proof](../../proofs/LoopAlgebras/SmallRanks.lean#L75)).

**[The central product and its decomposition](../../sources/quasilinear-loop-algebras/main.tex#L835).** Sections 4.1 and 4.2: the tensor product algebra, Definition def:central-product, its quotient description, the interchange isomorphism, the index map h and Theorem thm:central-decomposition.

- The signed basis tensors +-e_p \otimes e_q are distinct in A_n(Z) \otimes A_m(Z) and multiply by the central sign rule; they correspond to signed words and to the quotient of Q_n x Q_m by the diagonal signs.
- The interchange is a product-preserving bijection from Q_n * Q_m to Q_m * Q_n, the order is 2D, and the centre of Q_n is {+-1} for n >= 2.
- The two decomposition equivalences preserve the XOR-tensor and pointwise-tensor products, with the module tensor product.

Review witnesses: [CentralSignedBasisRule](CentralSignedBasis.lean#L59) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L79)); [CentralPairMap](CentralSignedBasis.lean#L74) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L132)); [CentralInterchangeIsomorphism](CentralSignedBasis.lean#L90) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L26)); [SignedLoopCenter](CentralSignedBasis.lean#L97) ([proof](../../proofs/LoopAlgebras/CentralSignedBasis.lean#L47)); [CentralTensorDecomposition](Tensor.lean#L56) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L157)); [CentralDiagonalizedDecomposition](Tensor.lean#L69) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L178)).

**[Coefficient extension, the signed routine and Algorithm alg:central](../../sources/quasilinear-loop-algebras/main.tex#L965).** Sections 4.3 and 4.4: Lemma lem:coefficient-extension, Algorithms alg:signed and alg:central, Lemma lem:signed-correctness, Proposition prop:central-correctness, Proposition prop:central-rank and Remark rem:k-fold.

- Coefficient extension holds on tensor products for any bilinear multiplication and preserves the order of the operands.
- The expanded row program computes the signed component with exactly N_m l_n + p_n tau_m operations and p_n p_m separated products; Algorithm alg:central adds 3(n+m)D + 10D operations and D products.
- The rank identity for F[Q_n * Q_m] and the bound by the product of ranks hold; Remark rem:k-fold for more than two factors is not formalized.

Review witnesses: [TensorCoefficientExtension](Tensor.lean#L84) ([proof](../../proofs/LoopAlgebras/Tensor.lean#L20)); [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L21)); [CentralProgramCorrect](CentralAlgorithm.lean#L85) ([proof](../../proofs/LoopAlgebras/CentralAlgorithm.lean#L65)); [CentralProgramSeparated](AlgorithmResources.lean#L107) ([proof](../../proofs/LoopAlgebras/AlgorithmResources.lean#L286)); [CentralRankIdentity](BilinearComplexity.lean#L175) ([proof](../../proofs/LoopAlgebras/BilinearComplexity.lean#L346)).

**[Characteristic 2: no splitting, lifting and the lifted algorithm](../../sources/quasilinear-loop-algebras/main.tex#L1261).** Section 5: Proposition prop:char2-no-splitting, Lemma lem:lifting, Algorithm alg:lift and Proposition prop:lift-correctness.

- For both loops and every field of characteristic two, every square is central, all bracketings of a power agree, x^4 = aug(x)^4, the only idempotents are 0 and 1, and the algebra is not a direct sum of two nonzero two-sided ideals.
- The binary lifts multiply to integer polynomials of degree at most 2k-2 with coefficients in [0, 2kD], which are the unique digit representatives of the product in E[L].
- The lifted algorithm returns xy, and its arithmetic in E is one run of the compiled Algorithm alg:loop or alg:central with constants independent of n, m, p, phi and f. The closing statement that no bound in operations over K is claimed is contextual.

Review witnesses: [CharTwoNoSplitting](CharacteristicTwo.lean#L142) ([proof](../../proofs/LoopAlgebras/CharacteristicTwo.lean#L364)); [LiftingLemma](Lifting.lean#L116) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L232)); [CentralLiftingLemma](Lifting.lean#L130) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L236)); [LiftedLoopMultiplication](Lifting.lean#L152) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L242)); [LiftedCentralMultiplication](Lifting.lean#L173) ([proof](../../proofs/LoopAlgebras/Lifting.lean#L276)).

**[The older loop presentation and the n=4 algebra decomposition](../../sources/quasilinear-loop-algebras/main.tex#L627).** The sentence after Theorem thm:decomposition comparing the case n=4 with de Barros and Juriaans (1996), Proposition 6.6(i).

- Q_4 here is shorthand for the main paper's defined Q_n at n=4: it is the 32-element signed basis in the 16-dimensional algebra A_4. It is not an additional loop introduced by the formalization.
- The 1996 paper, printed p.198/PDF p.10, defines M(L,*,s)=L union Lv by three explicit doubling rules. Proposition 6.6(i), printed p.204/PDF p.16, uses L=M_16(Q), where Q is the quaternion group of order eight. The page image says order32; its embedded OCR reads92.
- The primary RT-MAT21-94 paper by de Barros and Milies, printed p.2/PDF p.3, explicitly presents M_16(Q)=Q union Qu, using inversion on Q and u^2=s=a^2. That preserved page image was inspected to fix the convention, rather than inferring it solely from the loop's name. The source says "unique central element"; s is its nonidentity central involution.
- LiteratureDoubling.lean defines both source doublings before their coordinate maps. LiteratureQuaternionPresentation identifies the actual quaternion group, multiplication, inverse, unit and central sign with Q_2. SignedDoublingMultiplication proves the source rules agree with the signed integer basis multiplication in every dimension.
- LiteratureOctonionPresentation proves the first doubling is Q_3 and its natural involution is conjugation. LiteratureOctonionCenter proves its center is exactly {1,s}, including commutation and all three nuclear associativity identities. LiteratureFlexiblePresentation proves bijectivity and multiplicativity of the second doubling's explicit map to Q_4.
- LiteratureFlexibleAlgebraEquivalence extends this map linearly and proves preservation of the actual bilinear products. DeBarrosJuriaansProposition66i composes it with the proved diagonalized loop-algebra decomposition. The first factor is the 16-dimensional pointwise algebra; the second uses the standard four-step Cayley-Dickson product.
- The 1996 source, printed p.193/PDF p.5, describes D(K,alpha,beta,gamma,delta) by the same doubling product (ac+delta*d*b, da+bc*) over the preceding octonion algebra. Taking all four parameters to be -1 gives the A_4 factor in the exact proved statement. The formal result permits any commutative ring with an explicit inverse of two, so it includes every source field of characteristic different from two. DeBarrosJuriaansProposition66iField states the field case directly with the sole characteristic premise (2:K) != 0.
- This proves part(i) of the cited proposition and the mathematical content of the main paper's n=4 comparison. It does not assert part(ii), a classification of other R.F. loops, implementation behavior, or historical priority. No unproved literature theorem is used.

Review witnesses: [SignedDoublingInverse](LiteratureDoubling.lean#L123) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L18)); [SignedDoublingMultiplication](LiteratureDoubling.lean#L129) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L28)); [LiteratureQuaternionPresentation](LiteratureDoubling.lean#L136) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L40)); [LiteratureOctonionPresentation](LiteratureDoubling.lean#L146) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L45)); [LiteratureOctonionCommutant](LiteratureDoubling.lean#L156) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L50)); [LiteratureOctonionCenter](LiteratureDoubling.lean#L162) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L55)); [LiteratureFlexiblePresentation](LiteratureDoubling.lean#L176) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L63)); [LiteratureFlexibleAlgebraEquivalence](LiteratureDoubling.lean#L187) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L103)); [DeBarrosJuriaansProposition66i](LiteratureDoubling.lean#L199) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L126)); [DeBarrosJuriaansProposition66iField](LiteratureDoubling.lean#L210) ([proof](../../proofs/LoopAlgebras/LiteratureDoubling.lean#L136)).


## Cited mathematical results

The following named results and explicitly selected passages in cited literature have exact proved witnesses. The check reads each preserved PDF, verifies its recorded source hash, page locations and every linked specification and proof. Named-result maps check the complete named-result inventory; selected-passage maps check their declared passage boundaries and do not claim a complete paper inventory. The source-comparison notes state the mathematical scope that a human should review.

### [Loop Rings of I.P. Loops: the general finite-normal-subloop decomposition](../../sources/literature/DeBarros1994/paper.pdf)

Explicit correspondence: [literature statement map](../../sources/literature/DeBarros1994/lean-coverage.json). All listed witnesses have proofs; ordinary source hypotheses remain in their statements.

| Cited result | Exact specifications and proofs | Scope |
| --- | --- | --- |
| [Proposition 3.1: Decomposition by a finite normal subloop](../../sources/literature/DeBarros1994/paper.pdf#page=7) | [LoopQuotientKernelIdeal](NormalAveraging.lean#L81) ([proof](../../proofs/LoopAlgebras/NormalAveraging.lean#L19)); [LoopQuotientKernelGenerated](NormalAveraging.lean#L91) ([proof](../../proofs/LoopAlgebras/NormalAveraging.lean#L29)); [NormalQuotientKernelGenerated](NormalAveraging.lean#L100) ([proof](../../proofs/LoopAlgebras/NormalAveraging.lean#L84)); [NormalQuotientCosets](NormalQuotient.lean#L107) ([proof](../../proofs/LoopAlgebras/NormalQuotient.lean#L89)); [NormalQuotientFiberCard](NormalQuotient.lean#L93) ([proof](../../proofs/LoopAlgebras/NormalQuotient.lean#L48)); [NormalAveragingElementFormula](NormalAveraging.lean#L107) ([proof](../../proofs/LoopAlgebras/NormalAveraging.lean#L96)); [NormalQuotientSectionRightInverse](NormalAveraging.lean#L144) ([proof](../../proofs/LoopAlgebras/NormalAveraging.lean#L147)); [NormalSectionMultiply](NormalSection.lean#L71) ([proof](../../proofs/LoopAlgebras/NormalSection.lean#L87)); [NormalAveragingCentralIdempotent](NormalSection.lean#L90) ([proof](../../proofs/LoopAlgebras/NormalSection.lean#L104)); [NormalAveragingElementProjection](NormalSection.lean#L81) ([proof](../../proofs/LoopAlgebras/NormalSection.lean#L97)); [NormalKernelProjectionComplement](NormalDecomposition.lean#L47) ([proof](../../proofs/LoopAlgebras/NormalDecomposition.lean#L29)); [NormalKernelProjectionMultiply](NormalDecomposition.lean#L53) ([proof](../../proofs/LoopAlgebras/NormalDecomposition.lean#L33)); [NormalAveragingPrincipalFactor](NormalDecomposition.lean#L68) ([proof](../../proofs/LoopAlgebras/NormalDecomposition.lean#L53)); [NormalKernelPrincipalFactor](NormalDecomposition.lean#L75) ([proof](../../proofs/LoopAlgebras/NormalDecomposition.lean#L64)); [GeneralNormalQuotientDecomposition](NormalDecomposition.lean#L85) ([proof](../../proofs/LoopAlgebras/NormalDecomposition.lean#L77)); [DeBarrosProposition31](NormalDecomposition.lean#L98) ([proof](../../proofs/LoopAlgebras/NormalDecomposition.lean#L115)) | The cited proposition is proved for arbitrary loops and arbitrary commutative coefficient rings with identity, when the finite normal-subloop order is a unit. The quotient kernel, its generators, and both complementary factors are identified with the actual loop-algebra operations. |

Source comparison:

**[Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7).**

- Printed page 6 (PDF page 7) states R[L] ≅ R[L/N] ⊕ Δ_R(L:N) for a finite normal subloop of an arbitrary loop; the preceding paragraph explicitly extends beyond I.P. loops. HasLoopDivision supplies both loop division laws, and FiniteNormalQuotient records the surjective natural quotient map and its exact finite identity fiber. No associativity, I.P. law, finiteness of L, or centrality of N is assumed.
- Section 2, printed pages 2–3 (PDF pages 3–4), defines normality by the three coset identities, identifies Δ_R(L:N) with the quotient kernel, and describes it as generated by 1−n, equivalently R[L]Δ_R(N). NormalQuotientCosets identifies both cosets with quotient fibers. LoopQuotientKernelGenerated proves the coefficient-span formula for `[a](1−[n])` even for infinite kernels; LoopQuotientKernelIdeal proves two-sided multiplication closure. NormalQuotientKernelGenerated gives the finite-kernel instance without inverting its order.
- The proof uses e=|N|⁻¹Σ[n]. NormalAveragingElementFormula gives that literal sum. NormalAveragingCentralIdempotent proves e²=e, commutation with every element, and all three nuclear associativity identities, as required in the nonassociative loop algebra.
- NormalAveragingPrincipalFactor and NormalKernelPrincipalFactor identify the two factors literally with R[L]e and `R[L](1−e)`=Δ_R(L:N). The averaged quotient section is multiplicative and a right inverse of the actual quotient map; the complementary projection is x(1−e) and is multiplicative.
- GeneralNormalQuotientDecomposition supplies the R-linear equivalence x↦(q(x),x(1−e)), its inverse (a,b)↦s(a)+b, and componentwise preservation of the actual products. DeBarrosProposition31 has the literal IsUnit(|N|) premise. The direct sum has two factors, represented by a product; the second factor carries its inherited kernel multiplication.
- The preserved PDF page image was compared with the extracted statement and proof. The OCR word “normed” in the heading is a normal subloop in the mathematical statement and surrounding definitions. The source hash and all 14 named-result locations are checked by the guide generator.

Other named results in this source:

These entries record the source's additional applications and their role in the current formalization. They are included in the checked PDF inventory.

| Source result | Current role and proof status |
| --- | --- |
| [Proposition 2.1](../../sources/literature/DeBarros1994/paper.pdf#page=4) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Corollary 2.2](../../sources/literature/DeBarros1994/paper.pdf#page=5) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Corollary 2.3](../../sources/literature/DeBarros1994/paper.pdf#page=5) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Corollary 2.4](../../sources/literature/DeBarros1994/paper.pdf#page=6) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Corollary 2.5](../../sources/literature/DeBarros1994/paper.pdf#page=6) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Corollary 2.6](../../sources/literature/DeBarros1994/paper.pdf#page=7) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Proposition 3.2](../../sources/literature/DeBarros1994/paper.pdf#page=7) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Theorem 3.3](../../sources/literature/DeBarros1994/paper.pdf#page=8) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Corollary 3.4](../../sources/literature/DeBarros1994/paper.pdf#page=8) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Corollary 3.5](../../sources/literature/DeBarros1994/paper.pdf#page=8) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Proposition 4.1](../../sources/literature/DeBarros1994/paper.pdf#page=9) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Theorem 4.2](../../sources/literature/DeBarros1994/paper.pdf#page=9) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |
| [Theorem 4.3](../../sources/literature/DeBarros1994/paper.pdf#page=9) | This additional result is not an input to the loop paper’s use of Proposition 3.1. No separate Lean proof is claimed in this literature map. |

Remaining literature coverage:

- The proposition used by the loop paper and its Section 2 kernel/generator framework have been compared with the preserved source and proved. The other thirteen named results are inventoried explicitly and are not proof inputs; their formalization is not asserted here.
- This map does not claim formalization of every unnamed assertion or cited reference in the 1994 paper.


## Source-result map

The labels below are the paper's exact LaTeX labels. Linked entries cite the source result or specify its conditional main-theorem entry point; their statement lists show which part is formalized. This map records the correspondence and leaves source coverage review distinct from proof checking.

| Source result or formula | Review entries |
| --- | --- |
| [thm:main-a](../../sources/quasilinear-loop-algebras/main.tex#L142) | [Main](#file-6), [AlgorithmResources](#file-33) |
| [thm:main-b](../../sources/quasilinear-loop-algebras/main.tex#L161) | [CentralAlgorithm](#file-31), [AlgorithmResources](#file-33) |
| [eq:CD-product](../../sources/quasilinear-loop-algebras/main.tex#L204) | [Basic](#file-1) |
| [eq:signed-xor](../../sources/quasilinear-loop-algebras/main.tex#L216) | [Basic](#file-1), [Decomposition](#file-5) |
| [thm:schedule](../../sources/quasilinear-loop-algebras/main.tex#L223) | [ScalarSchedule](#file-18), [UniformSchedules](#file-26), [AlgorithmResources](#file-33) |
| [eq:bilinear-identity](../../sources/quasilinear-loop-algebras/main.tex#L240) | [ScalarSchedule](#file-18) |
| [eq:scalar-schedule-cost](../../sources/quasilinear-loop-algebras/main.tex#L246) | [ScalarSchedule](#file-18) |
| [eq:signs](../../sources/quasilinear-loop-algebras/main.tex#L365) | [Splitting](#file-3) |
| [eq:transversal](../../sources/quasilinear-loop-algebras/main.tex#L375) | [Splitting](#file-3) |
| [eq:split](../../sources/quasilinear-loop-algebras/main.tex#L394) | [Splitting](#file-3), [Structure](#file-20) |
| [lem:splitting](../../sources/quasilinear-loop-algebras/main.tex#L403) | [Splitting](#file-3) |
| [eq:loop-inverse](../../sources/quasilinear-loop-algebras/main.tex#L416) | [Splitting](#file-3) |
| [eq:rank-tensor](../../sources/quasilinear-loop-algebras/main.tex#L496) | [BilinearComplexity](#file-30) |
| [lem:scalar-summand](../../sources/quasilinear-loop-algebras/main.tex#L511) | [BilinearComplexity](#file-30) |
| [thm:decomposition](../../sources/quasilinear-loop-algebras/main.tex#L580) | [Basic](#file-1), [Decomposition](#file-5), [SignedLoop](#file-8), [Kernel](#file-13), [NormalDecomposition](#file-17), [Structure](#file-20), [BasisAlgebra](#file-22), [LiteratureDoubling](#file-24) |
| [eq:split-n](../../sources/quasilinear-loop-algebras/main.tex#L586) | [Structure](#file-20) |
| [alg:loop](../../sources/quasilinear-loop-algebras/main.tex#L642) | [Basic](#file-1), [Main](#file-6), [Coefficients](#file-9), [HadamardSchedule](#file-12), [SharpCoefficients](#file-19), [Structure](#file-20), [XorSchedule](#file-21), [BasisAlgebra](#file-22), [Schedule](#file-25), [AlgorithmResources](#file-33), [Lifting](#file-34) |
| [prop:loop-correctness](../../sources/quasilinear-loop-algebras/main.tex#L660) | [Main](#file-6), [HadamardSchedule](#file-12), [Structure](#file-20), [XorSchedule](#file-21), [Schedule](#file-25), [AlgorithmResources](#file-33) |
| [prop:loop-rank](../../sources/quasilinear-loop-algebras/main.tex#L732) | [BilinearComplexity](#file-30), [SmallRanks](#file-35) |
| [cor:loop-rank-bounds](../../sources/quasilinear-loop-algebras/main.tex#L752) | [BilinearComplexity](#file-30) |
| [eq:central-tensor-product](../../sources/quasilinear-loop-algebras/main.tex#L849) | [CentralProduct](#file-23), [Tensor](#file-29) |
| [def:central-product](../../sources/quasilinear-loop-algebras/main.tex#L854) | [CentralProduct](#file-23), [CentralSignedBasis](#file-32) |
| [eq:central-split](../../sources/quasilinear-loop-algebras/main.tex#L911) | [Tensor](#file-29) |
| [thm:central-decomposition](../../sources/quasilinear-loop-algebras/main.tex#L921) | [CentralProduct](#file-23), [Tensor](#file-29) |
| [lem:coefficient-extension](../../sources/quasilinear-loop-algebras/main.tex#L996) | [Tensor](#file-29) |
| [alg:signed](../../sources/quasilinear-loop-algebras/main.tex#L1035) | [CentralAlgorithm](#file-31) |
| [lem:signed-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1055) | [CentralAlgorithm](#file-31) |
| [alg:central](../../sources/quasilinear-loop-algebras/main.tex#L1093) | [Schedule](#file-25), [CentralAlgorithm](#file-31), [AlgorithmResources](#file-33), [Lifting](#file-34) |
| [prop:central-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1113) | [CentralAlgorithm](#file-31), [AlgorithmResources](#file-33) |
| [prop:central-rank](../../sources/quasilinear-loop-algebras/main.tex#L1206) | [BilinearComplexity](#file-30) |
| [prop:char2-no-splitting](../../sources/quasilinear-loop-algebras/main.tex#L1290) | [CharacteristicTwo](#file-28) |
| [lem:lifting](../../sources/quasilinear-loop-algebras/main.tex#L1395) | [Lifting](#file-34) |
| [alg:lift](../../sources/quasilinear-loop-algebras/main.tex#L1446) | [Lifting](#file-34) |
| [prop:lift-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1463) | [Lifting](#file-34) |

## Complete file inventory

This inventory covers all 66 Lean files in this paper or infrastructure directory (31 specifications and 35 proof files).

| Entry | Purpose | Exact statement coverage |
| --- | --- | --- |
| [1. Basic](#file-1) | Signed Cayley–Dickson basis loops and their loop algebras | 16/16 |
| [2. NormalQuotient](#file-2) | Finite normal subloops and their quotient fibers | 9/9 |
| [3. Splitting](#file-3) | Loops with a central involution and the splitting lemma | 6/6 |
| [4. Convolution](#file-4) | Coordinate proofs for the elementary abelian group-algebra product, with statements in `specs/LoopAlgebras/Basic.lean` | Proofs of statements in another entry |
| [5. Decomposition](#file-5) | Coordinate verification of the loop algebra decomposition | 7/7 |
| [6. Main](#file-6) | Loop algebra multiplication algorithm and its full resource claim | 8/8 |
| [7. NormalAveraging](#file-7) | Averaging over a finite normal subloop | 12/12 |
| [8. SignedLoop](#file-8) | The signed loop, its central sign subloop and the XOR quotient | 24/24 |
| [9. Coefficients](#file-9) | The fixed quadratic coefficient algebra for the standard tower | 7/7 |
| [10. Hadamard](#file-10) | Proofs of the Hadamard transform statements in `specs/LoopAlgebras/Main.lean` | Proofs of statements in another entry |
| [11. HadamardMatrix](#file-11) | The Walsh-Hadamard matrix | 1/1 |
| [12. HadamardSchedule](#file-12) | A depth-first Hadamard schedule with reusable workspace | 15/15 |
| [13. Kernel](#file-13) | The quotient ideal and its difference basis | 14/14 |
| [14. NormalSection](#file-14) | Multiplication and centrality of normal-subloop averaging | 10/10 |
| [15. SignedBasis](#file-15) | Verification that the signed-XOR loop is precisely the signed standard basis in the integer Cayley–Dickson algebra. Statements are in `specs/LoopAlgebras/Basic.lean` | Proofs of statements in another entry |
| [16. Algorithm](#file-16) | Correctness of Algorithm `alg:loop`, stated exactly in `specs/LoopAlgebras/Main.lean`. Resource bounds are separate obligations | Proofs of statements in another entry |
| [17. NormalDecomposition](#file-17) | De Barros's general normal-subloop decomposition | 10/10 |
| [18. ScalarSchedule](#file-18) | The scalar schedule and its actual register invariant | 9/9 |
| [19. SharpCoefficients](#file-19) | The compiled three-product coefficient formula over any base ring | 2/2 |
| [20. Structure](#file-20) | Explicit equivalences for the source decomposition proof | 6/6 |
| [21. XorSchedule](#file-21) | A counted program for multiplication in the XOR group algebra | 15/15 |
| [22. BasisAlgebra](#file-22) | Basis, bilinearity and units of the source loop algebra | 9/9 |
| [23. CentralProduct](#file-23) | The central product and its signed standard coordinates | 7/7 |
| [24. LiteratureDoubling](#file-24) | The loop presentations in the n=4 historical comparison | 10/10 |
| [25. Schedule](#file-25) | The complete loop-algebra arithmetic schedule | 17/17 |
| [26. UniformSchedules](#file-26) | The scalar schedule of Theorem 2.1 with the choices of Remark 2.2 | 4/4 |
| [27. XorFine](#file-27) | Fine Hadamard and XOR-convolution counts for the comparisons | 6/6 |
| [28. CharacteristicTwo](#file-28) | The absence of a splitting in characteristic two | 7/7 |
| [29. Tensor](#file-29) | Genuine tensor products and ordered coefficient extension | 7/7 |
| [30. BilinearComplexity](#file-30) | Bilinear complexity, scalar summands and the loop-algebra ranks | 13/13 |
| [31. CentralAlgorithm](#file-31) | The signed-component and central-product multiplication programs | 6/6 |
| [32. CentralSignedBasis](#file-32) | The central product as signed basis tensors | 5/5 |
| [33. AlgorithmResources](#file-33) | Exact operation types, product separation and the main algorithms | 8/8 |
| [34. Lifting](#file-34) | Multiplication in characteristic two by lifting | 7/7 |
| [35. SmallRanks](#file-35) | Small cases of the loop-algebra rank identity | 2/2 |

<a id="file-1"></a>
### 1. Basic

**Purpose:** Signed Cayley–Dickson basis loops and their loop algebras.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Section 2, equations `eq:CD-product` and `eq:signed-xor`, Definition `def:CD-loop`, and Theorem `thm:decomposition`.

Signed basis elements are indexed abstractly and identified with their values in the standard Cayley–Dickson algebra over `ℤ`, as in the source. This preserves distinct formal loop basis elements even when the coefficient ring has characteristic two.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `eq:CD-product`, `eq:signed-xor`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Basic.lean](Basic.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The signed-XOR rule and the standard product over every ring](../../sources/quasilinear-loop-algebras/main.tex#L216): [UnsignedBasisRule](Basic.lean#L143), [SignedBasisRule](Basic.lean#L169).
- [The Cayley-Dickson loop and its loop algebra](../../sources/quasilinear-loop-algebras/main.tex#L565): [SignedBasisInjective](Basic.lean#L176).

Definitions and structures: [Index](Basic.lean#L31), [xorIndex](Basic.lean#L34), [conjugationSign](Basic.lean#L38), [twist](Basic.lean#L44), [SignedIndex](Basic.lean#L57), [signedMultiply](Basic.lean#L61), [integerBasis](Basic.lean#L65), [integerSignedBasis](Basic.lean#L71), [LoopCoordinates](Basic.lean#L76), [loopProduct](Basic.lean#L83), [xorProduct](Basic.lean#L88), [quotientCoordinates](Basic.lean#L95), [evaluationCoordinates](Basic.lean#L100), [joinCoordinates](Basic.lean#L105).

Exact statement coverage: **16/16** aliases have proofs.

Statements: [XorSolve](Basic.lean#L113), [XorCons](Basic.lean#L117), [XorCommutative](Basic.lean#L121), [ConjugationSignCons](Basic.lean#L125), [IntegerBasisFalse](Basic.lean#L129), [IntegerBasisTrue](Basic.lean#L133), [ConjugateIntegerBasis](Basic.lean#L137), [UnsignedBasisRule](Basic.lean#L143), [BitSum](Basic.lean#L149), [XorProductSingle](Basic.lean#L155), [XorProductDoubling](Basic.lean#L160), [SignedBasisRule](Basic.lean#L169), [SignedBasisInjective](Basic.lean#L176), [DecompositionInverse](Basic.lean#L180), [DecompositionLinear](Basic.lean#L188), [DecompositionMultiplicative](Basic.lean#L200).

Proof locations: [proofs/Basic.lean](../../proofs/LoopAlgebras/Basic.lean), [proofs/Convolution.lean](../../proofs/LoopAlgebras/Convolution.lean), [proofs/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [proofs/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean)

Direct project dependencies: [specs/2609.11588/Basic.lean](../2609.11588/Basic.lean)

Direct dependents: [proofs/Basic.lean](../../proofs/LoopAlgebras/Basic.lean), [proofs/Convolution.lean](../../proofs/LoopAlgebras/Convolution.lean), [proofs/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean), [specs/Decomposition.lean](Decomposition.lean), [specs/Main.lean](Main.lean), [specs/SignedLoop.lean](SignedLoop.lean)

**Proof file:** [proofs/LoopAlgebras/Basic.lean](../../proofs/LoopAlgebras/Basic.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Cayley-Dickson loop and its loop algebra](../../sources/quasilinear-loop-algebras/main.tex#L565): [SignedBasisInjective](Basic.lean#L176).

Verifies **3** exact specification aliases: [SignedBasisInjective](Basic.lean#L176), [DecompositionInverse](Basic.lean#L180), [DecompositionLinear](Basic.lean#L188).

Direct project dependencies: [proofs/2609.11588/Basic.lean](../../proofs/2609.11588/Basic.lean), [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/Algorithm.lean](../../proofs/LoopAlgebras/Algorithm.lean), [proofs/Kernel.lean](../../proofs/LoopAlgebras/Kernel.lean), [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [proofs.lean](../../proofs.lean)

<a id="file-2"></a>
### 2. NormalQuotient

**Purpose:** Finite normal subloops and their quotient fibers.

Source: de Barros, *Loop Rings of I.P. Loops* (1994), Proposition 3.1, preserved in [sources/literature/DeBarros1994/paper.pdf](../../sources/literature/DeBarros1994/paper.pdf). This proposition applies to arbitrary loops, not only I.P. loops.

The normal subloop N is represented by the identity fiber of its natural quotient epimorphism q : L → L/N. Both L and L/N have the loop division laws. The finite list `kernel` is exactly N. This is the quotient-map formulation of a finite normal subloop, with no associativity, centrality, or finiteness assumption on L.

Fibers are defined by translating N by a chosen representative. The statements below prove that these are the actual fibers, have cardinality |N|, and are permuted by left and right translations. These are the facts needed for de Barros's averaging argument.

**Supports source results through imports:** `thm:decomposition`.

**Specification file:** [specs/LoopAlgebras/NormalQuotient.lean](NormalQuotient.lean).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7): [NormalQuotientCosets](NormalQuotient.lean#L107), [NormalQuotientFiberCard](NormalQuotient.lean#L93).

Definitions and structures: [HasLoopDivision](NormalQuotient.lean#L39), [FiniteNormalQuotient](NormalQuotient.lean#L45), [normalQuotientRepresentative](NormalQuotient.lean#L63), [normalQuotientFiber](NormalQuotient.lean#L69).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [NormalQuotientKernelOne](NormalQuotient.lean#L76), [NormalQuotientKernelMultiply](NormalQuotient.lean#L79), [NormalQuotientRepresentativeMap](NormalQuotient.lean#L83), [NormalQuotientFiberMembership](NormalQuotient.lean#L88), [NormalQuotientFiberCard](NormalQuotient.lean#L93), [NormalQuotientFiberLeft](NormalQuotient.lean#L98), [NormalQuotientFiberRight](NormalQuotient.lean#L102), [NormalQuotientCosets](NormalQuotient.lean#L107), [NormalQuotientKernelCardPositive](NormalQuotient.lean#L112).

Proof locations: [proofs/NormalQuotient.lean](../../proofs/LoopAlgebras/NormalQuotient.lean)

Direct project dependencies: None.

Direct dependents: [proofs/NormalQuotient.lean](../../proofs/LoopAlgebras/NormalQuotient.lean), [specs/NormalAveraging.lean](NormalAveraging.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/NormalQuotient.lean](../../proofs/LoopAlgebras/NormalQuotient.lean).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7): [NormalQuotientCosets](NormalQuotient.lean#L107), [NormalQuotientFiberCard](NormalQuotient.lean#L93).

Verifies **9** exact specification aliases: [NormalQuotientKernelOne](NormalQuotient.lean#L76), [NormalQuotientKernelMultiply](NormalQuotient.lean#L79), [NormalQuotientRepresentativeMap](NormalQuotient.lean#L83), [NormalQuotientFiberMembership](NormalQuotient.lean#L88), [NormalQuotientFiberCard](NormalQuotient.lean#L93), [NormalQuotientFiberLeft](NormalQuotient.lean#L98), [NormalQuotientFiberRight](NormalQuotient.lean#L102), [NormalQuotientCosets](NormalQuotient.lean#L107), [NormalQuotientKernelCardPositive](NormalQuotient.lean#L112).

Direct project dependencies: [specs/NormalQuotient.lean](NormalQuotient.lean)

Direct dependents: [proofs/NormalAveraging.lean](../../proofs/LoopAlgebras/NormalAveraging.lean), [proofs.lean](../../proofs.lean)

<a id="file-3"></a>
### 3. Splitting

**Purpose:** Loops with a central involution and the splitting lemma.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Section 2.3 (`Loops with a central involution`), equations `eq:signs`, `eq:transversal`, `eq:split` and `eq:loop-inverse`, and Lemma `lem:splitting`.

A loop is a set with a binary operation and an identity whose left and right translations are bijective. No associativity is assumed. The central element `z` commutes with every element and associates with every pair in each position, and has order two. The quotient `G = L/{1,z}` is the literal quotient by the relation generated by `w ~ zw`; its product is computed from arbitrary representatives, and its independence of them is a statement below. The transversal `u` and the signs `σ` are those of the source. The loop algebra `R[L]` is the free module of functions `L → R` with the bilinear extension of `[x][y] = [xy]`; `R^σ[G]` is the twisted product on functions `G → R`.

**Supports source results through imports:** `eq:signs`, `eq:transversal`, `eq:split`, `lem:splitting`, `eq:loop-inverse`.

**Specification file:** [specs/LoopAlgebras/Splitting.lean](Splitting.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:splitting](../../sources/quasilinear-loop-algebras/main.tex#L403): [SplittingLemma](Splitting.lean#L198), [InvolutionQuotientProduct](Splitting.lean#L150), [InvolutionClassPairs](Splitting.lean#L160), [TransversalUniqueExpression](Splitting.lean#L175), [TransversalSignEquation](Splitting.lean#L183).
- [Signs, transversal and the maps kappa and epsilon for a central involution](../../sources/quasilinear-loop-algebras/main.tex#L365): [InvolutionSigns](Splitting.lean#L167), [TransversalSignEquation](Splitting.lean#L183), [TransversalUniqueExpression](Splitting.lean#L175), [SplittingLemma](Splitting.lean#L198).

Definitions and structures: [LoopStructure](Splitting.lean#L44), [IsCentralElement](Splitting.lean#L63), [HasOrderTwo](Splitting.lean#L70), [involutionPairSetoid](Splitting.lean#L75), [InvolutionQuotient](Splitting.lean#L80), [involutionClass](Splitting.lean#L83), [involutionQuotientMul](Splitting.lean#L89), [transversalTwist](Splitting.lean#L100), [transversalSign](Splitting.lean#L106), [finiteConvolution](Splitting.lean#L115), [twistedConvolution](Splitting.lean#L121), [splitQuotient](Splitting.lean#L127), [splitSigned](Splitting.lean#L132), [splitInverse](Splitting.lean#L140).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [InvolutionQuotientProduct](Splitting.lean#L150), [InvolutionClassPairs](Splitting.lean#L160), [InvolutionSigns](Splitting.lean#L167), [TransversalUniqueExpression](Splitting.lean#L175), [TransversalSignEquation](Splitting.lean#L183), [SplittingLemma](Splitting.lean#L198).

Proof locations: [proofs/Splitting.lean](../../proofs/LoopAlgebras/Splitting.lean)

Direct project dependencies: None.

Direct dependents: [proofs/Splitting.lean](../../proofs/LoopAlgebras/Splitting.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Splitting.lean](../../proofs/LoopAlgebras/Splitting.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:splitting](../../sources/quasilinear-loop-algebras/main.tex#L403): [SplittingLemma](Splitting.lean#L198), [InvolutionQuotientProduct](Splitting.lean#L150), [InvolutionClassPairs](Splitting.lean#L160), [TransversalUniqueExpression](Splitting.lean#L175), [TransversalSignEquation](Splitting.lean#L183).
- [Signs, transversal and the maps kappa and epsilon for a central involution](../../sources/quasilinear-loop-algebras/main.tex#L365): [InvolutionSigns](Splitting.lean#L167), [TransversalSignEquation](Splitting.lean#L183), [TransversalUniqueExpression](Splitting.lean#L175), [SplittingLemma](Splitting.lean#L198).

Verifies **6** exact specification aliases: [InvolutionSigns](Splitting.lean#L167), [InvolutionClassPairs](Splitting.lean#L160), [InvolutionQuotientProduct](Splitting.lean#L150), [TransversalUniqueExpression](Splitting.lean#L175), [TransversalSignEquation](Splitting.lean#L183), [SplittingLemma](Splitting.lean#L198).

Direct project dependencies: [specs/Splitting.lean](Splitting.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-4"></a>
### 4. Convolution

**Purpose:** Coordinate proofs for the elementary abelian group-algebra product, with statements in `specs/LoopAlgebras/Basic.lean`.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `eq:CD-product`, `eq:signed-xor`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Proof file:** [proofs/LoopAlgebras/Convolution.lean](../../proofs/LoopAlgebras/Convolution.lean).

Verifies **5** exact specification aliases: [XorSolve](Basic.lean#L113), [XorCons](Basic.lean#L117), [BitSum](Basic.lean#L149), [XorProductSingle](Basic.lean#L155), [XorProductDoubling](Basic.lean#L160).

Direct project dependencies: [proofs/2609.11588/Basic.lean](../../proofs/2609.11588/Basic.lean), [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/CharacteristicTwo.lean](../../proofs/LoopAlgebras/CharacteristicTwo.lean), [proofs/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean), [proofs/HadamardMatrix.lean](../../proofs/LoopAlgebras/HadamardMatrix.lean), [proofs/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean), [proofs.lean](../../proofs.lean)

<a id="file-5"></a>
### 5. Decomposition

**Purpose:** Coordinate verification of the loop algebra decomposition.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), equation `eq:signed-xor`, Definition `def:CD-loop`, and Theorem `thm:decomposition`. These intermediate statements connect the integer signed-basis rule to multiplication over an arbitrary coefficient ring.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `eq:CD-product`, `eq:signed-xor`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Decomposition.lean](Decomposition.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The signed-XOR rule and the standard product over every ring](../../sources/quasilinear-loop-algebras/main.tex#L216): [StandardProductConvolution](Decomposition.lean#L70), [CoefficientBasisProduct](Decomposition.lean#L51).

Definitions and structures: [signCoefficient](Decomposition.lean#L24), [coefficientBasis](Decomposition.lean#L28), [twistedProduct](Decomposition.lean#L35).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [CoefficientBasisApply](Decomposition.lean#L43), [BasisExpansion](Decomposition.lean#L47), [CoefficientBasisProduct](Decomposition.lean#L51), [MultiplySumLeft](Decomposition.lean#L58), [MultiplySumRight](Decomposition.lean#L64), [StandardProductConvolution](Decomposition.lean#L70), [LoopProductCoordinates](Decomposition.lean#L76).

Proof locations: [proofs/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean)

Direct project dependencies: [specs/2609.11588/Coefficients.lean](../2609.11588/Coefficients.lean), [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [specs/2609.11588/CoordinateModules.lean](../2609.11588/CoordinateModules.lean), [specs/2609.11588/DirectBenchmark.lean](../2609.11588/DirectBenchmark.lean), [specs/2609.11588/ImplementationClaims.lean](../2609.11588/ImplementationClaims.lean), [specs/2609.11588/StandardBasisGeometry.lean](../2609.11588/StandardBasisGeometry.lean), [specs/BoundedCoefficients/CayleyDicksonBasis.lean](../BoundedCoefficients/CayleyDicksonBasis.lean), [specs/Kernel.lean](Kernel.lean), [specs/fastCD/Norms.lean](../fastCD/Norms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The signed-XOR rule and the standard product over every ring](../../sources/quasilinear-loop-algebras/main.tex#L216): [StandardProductConvolution](Decomposition.lean#L70), [CoefficientBasisProduct](Decomposition.lean#L51).

Verifies **8** exact specification aliases: [CoefficientBasisApply](Decomposition.lean#L43), [BasisExpansion](Decomposition.lean#L47), [CoefficientBasisProduct](Decomposition.lean#L51), [MultiplySumLeft](Decomposition.lean#L58), [MultiplySumRight](Decomposition.lean#L64), [StandardProductConvolution](Decomposition.lean#L70), [LoopProductCoordinates](Decomposition.lean#L76), [DecompositionMultiplicative](Basic.lean#L200).

Direct project dependencies: [proofs/2609.11588/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean), [proofs/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean), [specs/Decomposition.lean](Decomposition.lean)

Direct dependents: [proofs/2609.11588/CoordinateModules.lean](../../proofs/2609.11588/CoordinateModules.lean), [proofs/2609.11588/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean), [proofs/2609.11588/ImplementationClaims.lean](../../proofs/2609.11588/ImplementationClaims.lean), [proofs/2609.11588/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean), [proofs/BoundedCoefficients/Examples.lean](../../proofs/BoundedCoefficients/Examples.lean), [proofs/Algorithm.lean](../../proofs/LoopAlgebras/Algorithm.lean), [proofs/Kernel.lean](../../proofs/LoopAlgebras/Kernel.lean), [proofs/fastCD/Norms.lean](../../proofs/fastCD/Norms.lean), [proofs.lean](../../proofs.lean)

<a id="file-6"></a>
### 6. Main

**Purpose:** Loop algebra multiplication algorithm and its full resource claim.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Algorithm `alg:loop`, Proposition `prop:loop-correctness`, and Theorem A (`thm:main-a`). `N = 2^n` throughout.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Main.lean](Main.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:main-a](../../sources/quasilinear-loop-algebras/main.tex#L142): [QuasilinearLoopMultiplication](Main.lean#L96).
- [prop:loop-correctness](../../sources/quasilinear-loop-algebras/main.tex#L660): [LoopAlgorithmCorrect](Main.lean#L86).
- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadamardSquare](Main.lean#L70), [HadamardConvolution](Main.lean#L75).
- [Algorithm alg:loop as a program](../../sources/quasilinear-loop-algebras/main.tex#L642): [LoopAlgorithmCorrect](Main.lean#L86).

Definitions and structures: [hadamard](Main.lean#L24), [coordinateProduct](Main.lean#L32), [hadamardProduct](Main.lean#L38), [loopAlgorithm](Main.lean#L46).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [HadamardAdd](Main.lean#L58), [HadamardSMul](Main.lean#L62), [HadamardSub](Main.lean#L66), [HadamardSquare](Main.lean#L70), [HadamardConvolution](Main.lean#L75), [HadamardProductCorrect](Main.lean#L80), [LoopAlgorithmCorrect](Main.lean#L86), [QuasilinearLoopMultiplication](Main.lean#L96).

Proof locations: [proofs/Algorithm.lean](../../proofs/LoopAlgebras/Algorithm.lean), [proofs/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean), [proofs/Main.lean](../../proofs/LoopAlgebras/Main.lean)

Direct project dependencies: [specs/Arithmetic/Programs.lean](../Arithmetic/Programs.lean), [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/Algorithm.lean](../../proofs/LoopAlgebras/Algorithm.lean), [proofs/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean), [specs/BoundedCoefficients/HadamardCircuits.lean](../BoundedCoefficients/HadamardCircuits.lean), [specs/BilinearComplexity.lean](BilinearComplexity.lean), [specs/Coefficients.lean](Coefficients.lean), [specs/HadamardMatrix.lean](HadamardMatrix.lean), [specs/HadamardSchedule.lean](HadamardSchedule.lean), [specs/Structure.lean](Structure.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Main.lean](../../proofs/LoopAlgebras/Main.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:main-a](../../sources/quasilinear-loop-algebras/main.tex#L142): [QuasilinearLoopMultiplication](Main.lean#L96).
- [thm:main-b](../../sources/quasilinear-loop-algebras/main.tex#L161): [QuasilinearCentralMultiplication](CentralAlgorithm.lean#L104).

Verifies **2** exact specification aliases: [QuasilinearLoopMultiplication](Main.lean#L96), [QuasilinearCentralMultiplication](CentralAlgorithm.lean#L104).

Direct project dependencies: [proofs/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean)

Direct dependents: [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [proofs.lean](../../proofs.lean)

<a id="file-7"></a>
### 7. NormalAveraging

**Purpose:** Averaging over a finite normal subloop.

Source: de Barros (1994), Section 2's quotient-kernel and generator description (printed pp. 2–3, PDF pp. 3–4), and Proposition 3.1 and its proof (printed p. 6, PDF p. 7). The coefficient ring R is arbitrary and commutative. The loop algebra is Mathlib's actual finitely supported convolution algebra `MonoidAlgebra R L`, which permits nonassociative multiplication and does not require L to be finite.

Write m=|N| and let c*m=1. The source's central idempotent is `c * Σ_(n∈N) [n]`. More generally, averaging a quotient basis element [t] means `c * Σ_(q(a)=t) [a]`. The section defined below extends this assignment linearly. Its multiplication properties and its splitting of the actual quotient map are proved separately.

**Supports source results through imports:** `thm:decomposition`.

**Specification file:** [specs/LoopAlgebras/NormalAveraging.lean](NormalAveraging.lean).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7): [LoopQuotientKernelIdeal](NormalAveraging.lean#L81), [LoopQuotientKernelGenerated](NormalAveraging.lean#L91), [NormalQuotientKernelGenerated](NormalAveraging.lean#L100), [NormalAveragingElementFormula](NormalAveraging.lean#L107), [NormalQuotientSectionRightInverse](NormalAveraging.lean#L144).

Definitions and structures: [normalFiberSum](NormalAveraging.lean#L37), [normalAverage](NormalAveraging.lean#L41), [normalQuotientAlgebraMap](NormalAveraging.lean#L46), [normalQuotientSection](NormalAveraging.lean#L52), [normalQuotientKernel](NormalAveraging.lean#L59), [normalKernelProjection](NormalAveraging.lean#L64), [normalAveragingElement](NormalAveraging.lean#L70).

Exact statement coverage: **12/12** aliases have proofs.

Statements: [LoopQuotientKernelIdeal](NormalAveraging.lean#L81), [LoopQuotientKernelGenerated](NormalAveraging.lean#L91), [NormalQuotientKernelGenerated](NormalAveraging.lean#L100), [NormalAveragingElementFormula](NormalAveraging.lean#L107), [NormalFiberSumLeft](NormalAveraging.lean#L112), [NormalFiberSumRight](NormalAveraging.lean#L117), [NormalQuotientAlgebraMapSingle](NormalAveraging.lean#L123), [NormalQuotientAlgebraMapMultiply](NormalAveraging.lean#L128), [NormalAverageQuotient](NormalAveraging.lean#L134), [NormalQuotientSectionSingle](NormalAveraging.lean#L139), [NormalQuotientSectionRightInverse](NormalAveraging.lean#L144), [NormalQuotientKernelIdeal](NormalAveraging.lean#L150).

Proof locations: [proofs/NormalAveraging.lean](../../proofs/LoopAlgebras/NormalAveraging.lean)

Direct project dependencies: [specs/NormalQuotient.lean](NormalQuotient.lean)

Direct dependents: [proofs/NormalAveraging.lean](../../proofs/LoopAlgebras/NormalAveraging.lean), [specs/NormalSection.lean](NormalSection.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/NormalAveraging.lean](../../proofs/LoopAlgebras/NormalAveraging.lean).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7): [LoopQuotientKernelIdeal](NormalAveraging.lean#L81), [LoopQuotientKernelGenerated](NormalAveraging.lean#L91), [NormalQuotientKernelGenerated](NormalAveraging.lean#L100), [NormalAveragingElementFormula](NormalAveraging.lean#L107), [NormalQuotientSectionRightInverse](NormalAveraging.lean#L144).

Verifies **12** exact specification aliases: [LoopQuotientKernelIdeal](NormalAveraging.lean#L81), [LoopQuotientKernelGenerated](NormalAveraging.lean#L91), [NormalQuotientKernelGenerated](NormalAveraging.lean#L100), [NormalAveragingElementFormula](NormalAveraging.lean#L107), [NormalFiberSumLeft](NormalAveraging.lean#L112), [NormalFiberSumRight](NormalAveraging.lean#L117), [NormalQuotientAlgebraMapSingle](NormalAveraging.lean#L123), [NormalQuotientAlgebraMapMultiply](NormalAveraging.lean#L128), [NormalAverageQuotient](NormalAveraging.lean#L134), [NormalQuotientSectionSingle](NormalAveraging.lean#L139), [NormalQuotientSectionRightInverse](NormalAveraging.lean#L144), [NormalQuotientKernelIdeal](NormalAveraging.lean#L150).

Direct project dependencies: [proofs/NormalQuotient.lean](../../proofs/LoopAlgebras/NormalQuotient.lean), [specs/NormalAveraging.lean](NormalAveraging.lean)

Direct dependents: [proofs/NormalSection.lean](../../proofs/LoopAlgebras/NormalSection.lean), [proofs.lean](../../proofs.lean)

<a id="file-8"></a>
### 8. SignedLoop

**Purpose:** The signed loop, its central sign subloop and the XOR quotient.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Definition `def:CD-loop` and the first paragraph of the proof of Theorem `thm:decomposition`: `H={±1}` is a central normal subloop and `Q_n/H≅C₂^n`. SignedIndex is already identified injectively with the actual signed integer Cayley–Dickson basis in Basic.

Here the loop laws are explicit: a two-sided identity and unique solutions of left and right multiplication equations. Associativity is not assumed. Centrality includes commutation and all three nucleus identities. Normality is witnessed by a congruence for multiplication and both divisions whose identity class is `H`. The quotient is constructed as that actual setoid quotient, and its product is proved to be the product induced by signedMultiply.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/SignedLoop.lean](SignedLoop.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Cayley-Dickson loop and its loop algebra](../../sources/quasilinear-loop-algebras/main.tex#L565): [SignedLoopLaws](SignedLoop.lean#L126), [SignedSignInterpretation](SignedLoop.lean#L204).
- [The central element -1 and the quotient loop of Q_n](../../sources/quasilinear-loop-algebras/main.tex#L603): [SignSubloopCard](SignedLoop.lean#L144), [SignSubloopCentral](SignedLoop.lean#L148), [SignSubloopNormal](SignedLoop.lean#L173), [SignQuotientEquivalence](SignedLoop.lean#L197).

Definitions and structures: [indexZero](SignedLoop.lean#L32), [signedSign](SignedLoop.lean#L35), [signedOne](SignedLoop.lean#L38), [signSubloop](SignedLoop.lean#L42), [signedLeftDivide](SignedLoop.lean#L46), [signedRightDivide](SignedLoop.lean#L51), [signCongruence](SignedLoop.lean#L57), [SignQuotient](SignedLoop.lean#L62), [signQuotientIndex](SignedLoop.lean#L66), [signQuotientClass](SignedLoop.lean#L70), [signQuotientProduct](SignedLoop.lean#L75).

Exact statement coverage: **24/24** aliases have proofs.

Statements: [XorIndexAssociative](SignedLoop.lean#L81), [XorIndexZero](SignedLoop.lean#L85), [XorIndexSelf](SignedLoop.lean#L89), [XorIndexCancel](SignedLoop.lean#L92), [ConjugationSignZero](SignedLoop.lean#L96), [TwistIndexZero](SignedLoop.lean#L99), [SignedSignProducts](SignedLoop.lean#L104), [SignedOneIdentity](SignedLoop.lean#L109), [SignedDivisionProducts](SignedLoop.lean#L113), [SignedDivisionCancel](SignedLoop.lean#L119), [SignedLoopLaws](SignedLoop.lean#L126), [SignedSignMultiplication](SignedLoop.lean#L133), [SignSubloopClosed](SignedLoop.lean#L138), [SignSubloopCard](SignedLoop.lean#L144), [SignSubloopCentral](SignedLoop.lean#L148), [SignCongruenceMultiplication](SignedLoop.lean#L156), [SignCongruenceDivisions](SignedLoop.lean#L161), [SignCosetDescription](SignedLoop.lean#L167), [SignSubloopNormal](SignedLoop.lean#L173), [SignQuotientEquality](SignedLoop.lean#L181), [SignQuotientIndexInverse](SignedLoop.lean#L185), [SignQuotientMultiply](SignedLoop.lean#L191), [SignQuotientEquivalence](SignedLoop.lean#L197), [SignedSignInterpretation](SignedLoop.lean#L204).

Proof locations: [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean)

Direct project dependencies: [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [specs/2609.11588/StandardBasisGeometry.lean](../2609.11588/StandardBasisGeometry.lean), [specs/BoundedCoefficients/Examples.lean](../BoundedCoefficients/Examples.lean), [specs/CentralSignedBasis.lean](CentralSignedBasis.lean), [specs/CharacteristicTwo.lean](CharacteristicTwo.lean), [specs/LiteratureDoubling.lean](LiteratureDoubling.lean), [specs/Structure.lean](Structure.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Cayley-Dickson loop and its loop algebra](../../sources/quasilinear-loop-algebras/main.tex#L565): [SignedLoopLaws](SignedLoop.lean#L126), [SignedSignInterpretation](SignedLoop.lean#L204).
- [The central element -1 and the quotient loop of Q_n](../../sources/quasilinear-loop-algebras/main.tex#L603): [SignSubloopCard](SignedLoop.lean#L144), [SignSubloopCentral](SignedLoop.lean#L148), [SignSubloopNormal](SignedLoop.lean#L173), [SignQuotientEquivalence](SignedLoop.lean#L197).

Verifies **24** exact specification aliases: [XorIndexAssociative](SignedLoop.lean#L81), [XorIndexZero](SignedLoop.lean#L85), [XorIndexSelf](SignedLoop.lean#L89), [XorIndexCancel](SignedLoop.lean#L92), [ConjugationSignZero](SignedLoop.lean#L96), [TwistIndexZero](SignedLoop.lean#L99), [SignedSignProducts](SignedLoop.lean#L104), [SignedOneIdentity](SignedLoop.lean#L109), [SignedDivisionProducts](SignedLoop.lean#L113), [SignedDivisionCancel](SignedLoop.lean#L119), [SignedLoopLaws](SignedLoop.lean#L126), [SignedSignMultiplication](SignedLoop.lean#L133), [SignSubloopClosed](SignedLoop.lean#L138), [SignSubloopCard](SignedLoop.lean#L144), [SignSubloopCentral](SignedLoop.lean#L148), [SignCongruenceMultiplication](SignedLoop.lean#L156), [SignCongruenceDivisions](SignedLoop.lean#L161), [SignCosetDescription](SignedLoop.lean#L167), [SignSubloopNormal](SignedLoop.lean#L173), [SignQuotientEquality](SignedLoop.lean#L181), [SignQuotientIndexInverse](SignedLoop.lean#L185), [SignQuotientMultiply](SignedLoop.lean#L191), [SignQuotientEquivalence](SignedLoop.lean#L197), [SignedSignInterpretation](SignedLoop.lean#L204).

Direct project dependencies: [proofs/Basic.lean](../../proofs/LoopAlgebras/Basic.lean), [proofs/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean), [specs/SignedLoop.lean](SignedLoop.lean)

Direct dependents: [proofs/2609.11588/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean), [proofs/BoundedCoefficients/Examples.lean](../../proofs/BoundedCoefficients/Examples.lean), [proofs/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean), [proofs/CharacteristicTwo.lean](../../proofs/LoopAlgebras/CharacteristicTwo.lean), [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [proofs/LiteratureDoubling.lean](../../proofs/LoopAlgebras/LiteratureDoubling.lean), [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean), [proofs.lean](../../proofs.lean)

<a id="file-9"></a>
### 9. Coefficients

**Purpose:** The fixed quadratic coefficient algebra for the standard tower.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), the paragraph immediately before Algorithm `alg:loop`: `S=R[t]/(t²+1)`, its two coordinate projections, and its three-product multiplication formula. `QuadraticAlgebra R (-1) 0` is Mathlib's concrete two-coordinate model of this quotient, valid for every commutative ring, including rings with zero divisors. Its agreement with the literal polynomial quotient, including its generator and basis `{1,ι}`, is stated explicitly below.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `eq:rank-tensor`, `lem:scalar-summand`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Coefficients.lean](Coefficients.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Remark 2.2: the three-product identity, the kernel count c_j and p_n](../../sources/quasilinear-loop-algebras/main.tex#L273): [LoopCoefficientQuotientBasis](Coefficients.lean#L92), [LoopCoefficientQuotientEquivalence](Coefficients.lean#L80), [LoopCoefficientProperties](Coefficients.lean#L62).

Definitions and structures: [LoopCoefficientAlgebra](Coefficients.lean#L33), [loopCoefficientPolynomial](Coefficients.lean#L36), [LoopCoefficientQuotient](Coefficients.lean#L42), [loopCoefficientQuotientRoot](Coefficients.lean#L46), [loopCoefficientRoot](Coefficients.lean#L50), [loopCoefficientReal](Coefficients.lean#L53), [loopCoefficientImaginary](Coefficients.lean#L56).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [LoopCoefficientProperties](Coefficients.lean#L62), [LoopCoefficientQuotientRelation](Coefficients.lean#L74), [LoopCoefficientQuotientEquivalence](Coefficients.lean#L80), [LoopCoefficientQuotientBasis](Coefficients.lean#L92), [LoopCoefficientThreeProducts](Coefficients.lean#L99), [StandardCDResources](Coefficients.lean#L110), [StandardCDFromGeneral](Coefficients.lean#L122).

Proof locations: [proofs/Coefficients.lean](../../proofs/LoopAlgebras/Coefficients.lean), [proofs/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean)

Direct project dependencies: [specs/2609.11588/Coefficients.lean](../2609.11588/Coefficients.lean), [specs/2609.11588/Main.lean](../2609.11588/Main.lean), [specs/Main.lean](Main.lean)

Direct dependents: [proofs/Coefficients.lean](../../proofs/LoopAlgebras/Coefficients.lean), [specs/2609.11588/ImplementationClaims.lean](../2609.11588/ImplementationClaims.lean), [specs/ScalarSchedule.lean](ScalarSchedule.lean), [specs/Schedule.lean](Schedule.lean), [specs/SharpCoefficients.lean](SharpCoefficients.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Coefficients.lean](../../proofs/LoopAlgebras/Coefficients.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Remark 2.2: the three-product identity, the kernel count c_j and p_n](../../sources/quasilinear-loop-algebras/main.tex#L273): [LoopCoefficientQuotientBasis](Coefficients.lean#L92), [LoopCoefficientQuotientEquivalence](Coefficients.lean#L80), [LoopCoefficientProperties](Coefficients.lean#L62).

Verifies **6** exact specification aliases: [LoopCoefficientProperties](Coefficients.lean#L62), [LoopCoefficientQuotientRelation](Coefficients.lean#L74), [LoopCoefficientQuotientEquivalence](Coefficients.lean#L80), [LoopCoefficientQuotientBasis](Coefficients.lean#L92), [LoopCoefficientThreeProducts](Coefficients.lean#L99), [StandardCDFromGeneral](Coefficients.lean#L122).

Direct project dependencies: [specs/Coefficients.lean](Coefficients.lean)

Direct dependents: [proofs/2609.11588/ImplementationClaims.lean](../../proofs/2609.11588/ImplementationClaims.lean), [proofs/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean), [proofs/SharpCoefficients.lean](../../proofs/LoopAlgebras/SharpCoefficients.lean), [proofs/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-10"></a>
### 10. Hadamard

**Purpose:** Proofs of the Hadamard transform statements in `specs/LoopAlgebras/Main.lean`.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Proof file:** [proofs/LoopAlgebras/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadamardSquare](Main.lean#L70), [HadamardConvolution](Main.lean#L75).

Verifies **6** exact specification aliases: [HadamardAdd](Main.lean#L58), [HadamardSMul](Main.lean#L62), [HadamardSub](Main.lean#L66), [HadamardSquare](Main.lean#L70), [HadamardConvolution](Main.lean#L75), [HadamardProductCorrect](Main.lean#L80).

Direct project dependencies: [proofs/2609.11588/Basic.lean](../../proofs/2609.11588/Basic.lean), [proofs/Convolution.lean](../../proofs/LoopAlgebras/Convolution.lean), [specs/Main.lean](Main.lean)

Direct dependents: [proofs/BoundedCoefficients/HadamardCircuits.lean](../../proofs/BoundedCoefficients/HadamardCircuits.lean), [proofs/Algorithm.lean](../../proofs/LoopAlgebras/Algorithm.lean), [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean), [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean), [proofs.lean](../../proofs.lean)

<a id="file-11"></a>
### 11. HadamardMatrix

**Purpose:** The Walsh-Hadamard matrix.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Section 2.2 (`The Walsh--Hadamard transform`). The source defines `H_N` by its entries `(-1)^(a·b)`, with `a·b` the dot product of the binary digits of the two indices modulo `2`. The transform `hadamard` used by the algorithms is the recursive butterfly; the statement below shows that it is multiplication by this matrix.

**Specification file:** [specs/LoopAlgebras/HadamardMatrix.lean](HadamardMatrix.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadamardMatrixEntries](HadamardMatrix.lean#L35).

Definitions and structures: [hadamardEntry](HadamardMatrix.lean#L28).

Exact statement coverage: **1/1** aliases have proofs.

Statements: [HadamardMatrixEntries](HadamardMatrix.lean#L35).

Proof locations: [proofs/HadamardMatrix.lean](../../proofs/LoopAlgebras/HadamardMatrix.lean)

Direct project dependencies: [specs/Main.lean](Main.lean)

Direct dependents: [proofs/HadamardMatrix.lean](../../proofs/LoopAlgebras/HadamardMatrix.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/HadamardMatrix.lean](../../proofs/LoopAlgebras/HadamardMatrix.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadamardMatrixEntries](HadamardMatrix.lean#L35).

Verifies **1** exact specification aliases: [HadamardMatrixEntries](HadamardMatrix.lean#L35).

Direct project dependencies: [proofs/Convolution.lean](../../proofs/LoopAlgebras/Convolution.lean), [specs/HadamardMatrix.lean](HadamardMatrix.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-12"></a>
### 12. HadamardSchedule

**Purpose:** A depth-first Hadamard schedule with reusable workspace.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Algorithm `alg:loop` and the transform counts in Proposition `prop:loop-correctness`. A transform of `N=2^n` coordinates uses `nN` additions/subtractions.

At a doubled level the schedule uses one output array, one half-size operand buffer, and a single child frame. It completes the plus call, saves that result into the first output half, then reuses the operand buffer and child frame for the minus call. All fixed-coefficient pools are empty: these transforms only copy, add, and subtract.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `eq:rank-tensor`, `lem:scalar-summand`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `def:central-product`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/HadamardSchedule.lean](HadamardSchedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadProgramCorrect](HadamardSchedule.lean#L208).

Definitions and structures: [HadRegisters](HadamardSchedule.lean#L35), [hadRegisterFintype](HadamardSchedule.lean#L40), [hadRegisterDecidableEq](HadamardSchedule.lean#L51), [hadOutput](HadamardSchedule.lean#L61), [hadBuffer](HadamardSchedule.lean#L66), [hadChildRegister](HadamardSchedule.lean#L69), [hadChildInput](HadamardSchedule.lean#L72), [hadPrepare](HadamardSchedule.lean#L77), [hadChildCall](HadamardSchedule.lean#L86), [hadSave](HadamardSchedule.lean#L92), [hadSchedule](HadamardSchedule.lean#L100), [hadProgram](HadamardSchedule.lean#L107).

Exact statement coverage: **15/15** aliases have proofs.

Statements: [IndexCardinality](HadamardSchedule.lean#L115), [HadRegisterBound](HadamardSchedule.lean#L118), [HadChildPlacement](HadamardSchedule.lean#L121), [HadPreparePlacement](HadamardSchedule.lean#L125), [HadSavePlacement](HadamardSchedule.lean#L129), [HadPrepareCorrect](HadamardSchedule.lean#L135), [HadSaveCorrect](HadamardSchedule.lean#L142), [HadChildCallCorrect](HadamardSchedule.lean#L150), [HadPreparePreservesOutput](HadamardSchedule.lean#L161), [HadChildPreservesOutput](HadamardSchedule.lean#L169), [HadSavePreservesOther](HadamardSchedule.lean#L177), [HadPhaseCounts](HadamardSchedule.lean#L186), [HadScheduleCounts](HadamardSchedule.lean#L194), [HadScheduleCorrect](HadamardSchedule.lean#L200), [HadProgramCorrect](HadamardSchedule.lean#L208).

Proof locations: [proofs/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean)

Direct project dependencies: [specs/Arithmetic/Frames.lean](../Arithmetic/Frames.lean), [specs/Main.lean](Main.lean)

Direct dependents: [proofs/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean), [specs/XorSchedule.lean](XorSchedule.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadProgramCorrect](HadamardSchedule.lean#L208).

Verifies **15** exact specification aliases: [IndexCardinality](HadamardSchedule.lean#L115), [HadRegisterBound](HadamardSchedule.lean#L118), [HadChildPlacement](HadamardSchedule.lean#L121), [HadPreparePlacement](HadamardSchedule.lean#L125), [HadSavePlacement](HadamardSchedule.lean#L129), [HadPrepareCorrect](HadamardSchedule.lean#L135), [HadSaveCorrect](HadamardSchedule.lean#L142), [HadChildCallCorrect](HadamardSchedule.lean#L150), [HadPreparePreservesOutput](HadamardSchedule.lean#L161), [HadChildPreservesOutput](HadamardSchedule.lean#L169), [HadSavePreservesOther](HadamardSchedule.lean#L177), [HadPhaseCounts](HadamardSchedule.lean#L186), [HadScheduleCounts](HadamardSchedule.lean#L194), [HadScheduleCorrect](HadamardSchedule.lean#L200), [HadProgramCorrect](HadamardSchedule.lean#L208).

Direct project dependencies: [proofs/Arithmetic/Frames.lean](../../proofs/Arithmetic/Frames.lean), [proofs/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean), [specs/HadamardSchedule.lean](HadamardSchedule.lean)

Direct dependents: [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [proofs/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean), [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [proofs/XorSchedule.lean](../../proofs/LoopAlgebras/XorSchedule.lean), [proofs.lean](../../proofs.lean)

<a id="file-13"></a>
### 13. Kernel

**Purpose:** The quotient ideal and its difference basis.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), proof of Theorem `thm:decomposition`, from the definition of `Δ_R(Q_n:H)` through the rule `d_p d_q=σ_n(p,q)d_(p⊕q)`. The kernel is a submodule closed under multiplication on either side by arbitrary loop-algebra elements. Its multiplication is the original possibly nonassociative loop-algebra product.

The coefficient ring is any commutative ring with an inverse of two. No field, domain or associativity assumption is introduced. The linear equivalence and explicit product preservation below state the algebra identification without imposing an associative algebra structure on a Cayley–Dickson algebra.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Kernel.lean](Kernel.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The splitting as an instance of de Barros, Proposition 3.1, and the basis delta_t of the kernel](../../sources/quasilinear-loop-algebras/main.tex#L460): [QuotientKernelBasis](Kernel.lean#L108), [KernelAlgebraIdentification](Kernel.lean#L133).

Definitions and structures: [quotientLinear](Kernel.lean#L34), [evaluationLinear](Kernel.lean#L39), [quotientKernel](Kernel.lean#L45), [differenceVector](Kernel.lean#L51), [kernelLift](Kernel.lean#L56).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [KernelCoordinateMaps](Kernel.lean#L65), [QuotientKernelMembership](Kernel.lean#L70), [KernelLiftJoin](Kernel.lean#L75), [KernelLiftQuotient](Kernel.lean#L79), [KernelLiftInverse](Kernel.lean#L84), [KernelEvaluationEquivalence](Kernel.lean#L90), [KernelLiftBasisVector](Kernel.lean#L96), [DifferenceVectorQuotient](Kernel.lean#L100), [DifferenceVectorEvaluation](Kernel.lean#L104), [QuotientKernelBasis](Kernel.lean#L108), [KernelCoordinatesExt](Kernel.lean#L113), [QuotientKernelIdeal](Kernel.lean#L120), [DifferenceVectorProduct](Kernel.lean#L125), [KernelAlgebraIdentification](Kernel.lean#L133).

Proof locations: [proofs/Kernel.lean](../../proofs/LoopAlgebras/Kernel.lean)

Direct project dependencies: [specs/Decomposition.lean](Decomposition.lean)

Direct dependents: [proofs/Kernel.lean](../../proofs/LoopAlgebras/Kernel.lean), [specs/Structure.lean](Structure.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Kernel.lean](../../proofs/LoopAlgebras/Kernel.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The splitting as an instance of de Barros, Proposition 3.1, and the basis delta_t of the kernel](../../sources/quasilinear-loop-algebras/main.tex#L460): [QuotientKernelBasis](Kernel.lean#L108), [KernelAlgebraIdentification](Kernel.lean#L133).

Verifies **14** exact specification aliases: [KernelCoordinateMaps](Kernel.lean#L65), [QuotientKernelMembership](Kernel.lean#L70), [KernelLiftJoin](Kernel.lean#L75), [KernelLiftQuotient](Kernel.lean#L79), [KernelLiftInverse](Kernel.lean#L84), [KernelEvaluationEquivalence](Kernel.lean#L90), [KernelLiftBasisVector](Kernel.lean#L96), [DifferenceVectorQuotient](Kernel.lean#L100), [DifferenceVectorEvaluation](Kernel.lean#L104), [QuotientKernelBasis](Kernel.lean#L108), [KernelCoordinatesExt](Kernel.lean#L113), [QuotientKernelIdeal](Kernel.lean#L120), [DifferenceVectorProduct](Kernel.lean#L125), [KernelAlgebraIdentification](Kernel.lean#L133).

Direct project dependencies: [proofs/Basic.lean](../../proofs/LoopAlgebras/Basic.lean), [proofs/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [specs/Kernel.lean](Kernel.lean)

Direct dependents: [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean), [proofs.lean](../../proofs.lean)

<a id="file-14"></a>
### 14. NormalSection

**Purpose:** Multiplication and centrality of normal-subloop averaging.

Source: de Barros (1994), Proposition 3.1, the assertions that the normalized sum of N is a central idempotent and that R[L] splits into its two complementary factors.

The multiplication identities below are proved for the actual finitely supported loop algebra, with arbitrary loop and quotient, over any commutative coefficient ring. In particular, nuclear associativity of the averaging element is part of the assertion; ordinary commutation alone would not justify the splitting in a possibly nonassociative loop algebra.

**Supports source results through imports:** `thm:decomposition`.

**Specification file:** [specs/LoopAlgebras/NormalSection.lean](NormalSection.lean).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7): [NormalSectionMultiply](NormalSection.lean#L71), [NormalAveragingCentralIdempotent](NormalSection.lean#L90), [NormalAveragingElementProjection](NormalSection.lean#L81).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [NormalAverageBasisLeft](NormalSection.lean#L32), [NormalAverageBasisRight](NormalSection.lean#L38), [NormalBasisSectionLeft](NormalSection.lean#L44), [NormalBasisSectionRight](NormalSection.lean#L50), [NormalSectionLeft](NormalSection.lean#L57), [NormalSectionRight](NormalSection.lean#L64), [NormalSectionMultiply](NormalSection.lean#L71), [NormalSectionOne](NormalSection.lean#L76), [NormalAveragingElementProjection](NormalSection.lean#L81), [NormalAveragingCentralIdempotent](NormalSection.lean#L90).

Proof locations: [proofs/NormalSection.lean](../../proofs/LoopAlgebras/NormalSection.lean)

Direct project dependencies: [specs/NormalAveraging.lean](NormalAveraging.lean)

Direct dependents: [proofs/NormalSection.lean](../../proofs/LoopAlgebras/NormalSection.lean), [specs/NormalDecomposition.lean](NormalDecomposition.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/NormalSection.lean](../../proofs/LoopAlgebras/NormalSection.lean).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7): [NormalSectionMultiply](NormalSection.lean#L71), [NormalAveragingCentralIdempotent](NormalSection.lean#L90), [NormalAveragingElementProjection](NormalSection.lean#L81).

Verifies **10** exact specification aliases: [NormalAverageBasisLeft](NormalSection.lean#L32), [NormalAverageBasisRight](NormalSection.lean#L38), [NormalBasisSectionLeft](NormalSection.lean#L44), [NormalBasisSectionRight](NormalSection.lean#L50), [NormalSectionLeft](NormalSection.lean#L57), [NormalSectionRight](NormalSection.lean#L64), [NormalSectionMultiply](NormalSection.lean#L71), [NormalSectionOne](NormalSection.lean#L76), [NormalAveragingElementProjection](NormalSection.lean#L81), [NormalAveragingCentralIdempotent](NormalSection.lean#L90).

Direct project dependencies: [proofs/NormalAveraging.lean](../../proofs/LoopAlgebras/NormalAveraging.lean), [specs/NormalSection.lean](NormalSection.lean)

Direct dependents: [proofs/NormalDecomposition.lean](../../proofs/LoopAlgebras/NormalDecomposition.lean), [proofs.lean](../../proofs.lean)

<a id="file-15"></a>
### 15. SignedBasis

**Purpose:** Verification that the signed-XOR loop is precisely the signed standard basis in the integer Cayley–Dickson algebra. Statements are in `specs/LoopAlgebras/Basic.lean`.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `eq:CD-product`, `eq:signed-xor`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Proof file:** [proofs/LoopAlgebras/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The signed-XOR rule and the standard product over every ring](../../sources/quasilinear-loop-algebras/main.tex#L216): [UnsignedBasisRule](Basic.lean#L143), [SignedBasisRule](Basic.lean#L169).

Verifies **7** exact specification aliases: [XorCommutative](Basic.lean#L121), [ConjugationSignCons](Basic.lean#L125), [IntegerBasisFalse](Basic.lean#L129), [IntegerBasisTrue](Basic.lean#L133), [ConjugateIntegerBasis](Basic.lean#L137), [UnsignedBasisRule](Basic.lean#L143), [SignedBasisRule](Basic.lean#L169).

Direct project dependencies: [proofs/2609.11588/Basic.lean](../../proofs/2609.11588/Basic.lean), [proofs/Convolution.lean](../../proofs/LoopAlgebras/Convolution.lean), [specs/Basic.lean](Basic.lean)

Direct dependents: [proofs/BoundedCoefficients/CayleyDicksonBasis.lean](../../proofs/BoundedCoefficients/CayleyDicksonBasis.lean), [proofs/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean), [proofs/CharacteristicTwo.lean](../../proofs/LoopAlgebras/CharacteristicTwo.lean), [proofs/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [proofs.lean](../../proofs.lean)

<a id="file-16"></a>
### 16. Algorithm

**Purpose:** Correctness of Algorithm `alg:loop`, stated exactly in `specs/LoopAlgebras/Main.lean`. Resource bounds are separate obligations.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `alg:loop`, `prop:loop-correctness`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Proof file:** [proofs/LoopAlgebras/Algorithm.lean](../../proofs/LoopAlgebras/Algorithm.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:loop-correctness](../../sources/quasilinear-loop-algebras/main.tex#L660): [LoopAlgorithmCorrect](Main.lean#L86).
- [Algorithm alg:loop as a program](../../sources/quasilinear-loop-algebras/main.tex#L642): [LoopAlgorithmCorrect](Main.lean#L86).

Verifies **1** exact specification aliases: [LoopAlgorithmCorrect](Main.lean#L86).

Direct project dependencies: [proofs/Basic.lean](../../proofs/LoopAlgebras/Basic.lean), [proofs/Decomposition.lean](../../proofs/LoopAlgebras/Decomposition.lean), [proofs/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean), [specs/Main.lean](Main.lean)

Direct dependents: [proofs/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean), [proofs.lean](../../proofs.lean)

<a id="file-17"></a>
### 17. NormalDecomposition

**Purpose:** De Barros's general normal-subloop decomposition.

Source: de Barros, *Loop Rings of I.P. Loops* (1994), Proposition 3.1, used in [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), proof of Theorem `thm:decomposition`.

For an arbitrary loop L, finite normal subloop N, and commutative ring R in which |N| is invertible, the source asserts R[L] ≅ R[L/N] ⊕ Δ_R(L:N). The quotient is represented by its natural epimorphism in `FiniteNormalQuotient`. The final statement gives an explicit R-linear bijection, its inverse, and preservation of both actual component products. This expresses the algebra isomorphism without assuming associativity of either loop algebra.

The complementary factors are also identified literally as R[L]e and `R[L](1-e)`, where e is the source's averaging idempotent.

**Supports source results through imports:** `thm:decomposition`.

**Specification file:** [specs/LoopAlgebras/NormalDecomposition.lean](NormalDecomposition.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The splitting as an instance of de Barros, Proposition 3.1, and the basis delta_t of the kernel](../../sources/quasilinear-loop-algebras/main.tex#L460): [DeBarrosProposition31](NormalDecomposition.lean#L98), [GeneralNormalQuotientDecomposition](NormalDecomposition.lean#L85).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7): [NormalKernelProjectionComplement](NormalDecomposition.lean#L47), [NormalKernelProjectionMultiply](NormalDecomposition.lean#L53), [NormalAveragingPrincipalFactor](NormalDecomposition.lean#L68), [NormalKernelPrincipalFactor](NormalDecomposition.lean#L75), [GeneralNormalQuotientDecomposition](NormalDecomposition.lean#L85), [DeBarrosProposition31](NormalDecomposition.lean#L98).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [NormalKernelProjectionApply](NormalDecomposition.lean#L35), [NormalKernelProjectionMembership](NormalDecomposition.lean#L41), [NormalKernelProjectionComplement](NormalDecomposition.lean#L47), [NormalKernelProjectionMultiply](NormalDecomposition.lean#L53), [NormalKernelProjectionFixesKernel](NormalDecomposition.lean#L58), [NormalKernelProjectionKillsSection](NormalDecomposition.lean#L62), [NormalAveragingPrincipalFactor](NormalDecomposition.lean#L68), [NormalKernelPrincipalFactor](NormalDecomposition.lean#L75), [GeneralNormalQuotientDecomposition](NormalDecomposition.lean#L85), [DeBarrosProposition31](NormalDecomposition.lean#L98).

Proof locations: [proofs/NormalDecomposition.lean](../../proofs/LoopAlgebras/NormalDecomposition.lean)

Direct project dependencies: [specs/NormalSection.lean](NormalSection.lean)

Direct dependents: [proofs/NormalDecomposition.lean](../../proofs/LoopAlgebras/NormalDecomposition.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/NormalDecomposition.lean](../../proofs/LoopAlgebras/NormalDecomposition.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The splitting as an instance of de Barros, Proposition 3.1, and the basis delta_t of the kernel](../../sources/quasilinear-loop-algebras/main.tex#L460): [DeBarrosProposition31](NormalDecomposition.lean#L98), [GeneralNormalQuotientDecomposition](NormalDecomposition.lean#L85).

Exact cited-source witnesses in this file:

- [Proposition 3.1](../../sources/literature/DeBarros1994/paper.pdf#page=7): [NormalKernelProjectionComplement](NormalDecomposition.lean#L47), [NormalKernelProjectionMultiply](NormalDecomposition.lean#L53), [NormalAveragingPrincipalFactor](NormalDecomposition.lean#L68), [NormalKernelPrincipalFactor](NormalDecomposition.lean#L75), [GeneralNormalQuotientDecomposition](NormalDecomposition.lean#L85), [DeBarrosProposition31](NormalDecomposition.lean#L98).

Verifies **10** exact specification aliases: [NormalKernelProjectionApply](NormalDecomposition.lean#L35), [NormalKernelProjectionMembership](NormalDecomposition.lean#L41), [NormalKernelProjectionComplement](NormalDecomposition.lean#L47), [NormalKernelProjectionMultiply](NormalDecomposition.lean#L53), [NormalKernelProjectionFixesKernel](NormalDecomposition.lean#L58), [NormalKernelProjectionKillsSection](NormalDecomposition.lean#L62), [NormalAveragingPrincipalFactor](NormalDecomposition.lean#L68), [NormalKernelPrincipalFactor](NormalDecomposition.lean#L75), [GeneralNormalQuotientDecomposition](NormalDecomposition.lean#L85), [DeBarrosProposition31](NormalDecomposition.lean#L98).

Direct project dependencies: [proofs/NormalSection.lean](../../proofs/LoopAlgebras/NormalSection.lean), [specs/NormalDecomposition.lean](NormalDecomposition.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-18"></a>
### 18. ScalarSchedule

**Purpose:** The scalar schedule and its actual register invariant.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Theorem `thm:schedule`, parts (i)--(iii). The finite quadratic coefficient model has already expanded the CD procedure into base-ring instructions. The harmless normalization below replaces constant loads by zero loads; separation ensures that no product operand changes, and a bilinear output has no constant term. Counts and register storage are preserved, with one explicitly stored zero added to the coefficient pool.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `alg:loop`, `prop:loop-correctness`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/ScalarSchedule.lean](ScalarSchedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:schedule](../../sources/quasilinear-loop-algebras/main.tex#L223): [StandardScalarSchedules](ScalarSchedule.lean#L126), [ScalarScheduleContractCorrect](ScalarSchedule.lean#L117), [ScalarRegisterInvariant](ScalarSchedule.lean#L110), [ScalarProductCount](ScalarSchedule.lean#L76).

Definitions and structures: [scalarInstruction](ScalarSchedule.lean#L30), [scalarProgram](ScalarSchedule.lean#L42), [scalarRegisterSpan](ScalarSchedule.lean#L51), [ZeroAssignments](ScalarSchedule.lean#L58), [ScalarScheduleContract](ScalarSchedule.lean#L64).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [ScalarProductCount](ScalarSchedule.lean#L76), [ScalarNormalizationStep](ScalarSchedule.lean#L81), [ScalarNormalizationPrefix](ScalarSchedule.lean#L86), [ScalarNormalizationCorrect](ScalarSchedule.lean#L92), [ScalarNormalizationSeparated](ScalarSchedule.lean#L99), [ScalarNormalizationCounts](ScalarSchedule.lean#L103), [ScalarRegisterInvariant](ScalarSchedule.lean#L110), [ScalarScheduleContractCorrect](ScalarSchedule.lean#L117), [StandardScalarSchedules](ScalarSchedule.lean#L126).

Proof locations: [proofs/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean)

Direct project dependencies: [specs/Arithmetic/CoefficientExtension.lean](../Arithmetic/CoefficientExtension.lean), [specs/Arithmetic/Counts.lean](../Arithmetic/Counts.lean), [specs/Coefficients.lean](Coefficients.lean)

Direct dependents: [proofs/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean), [specs/CentralAlgorithm.lean](CentralAlgorithm.lean), [specs/UniformSchedules.lean](UniformSchedules.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:schedule](../../sources/quasilinear-loop-algebras/main.tex#L223): [StandardScalarSchedules](ScalarSchedule.lean#L126), [ScalarScheduleContractCorrect](ScalarSchedule.lean#L117), [ScalarRegisterInvariant](ScalarSchedule.lean#L110), [ScalarProductCount](ScalarSchedule.lean#L76).

Verifies **10** exact specification aliases: [StandardCDResources](Coefficients.lean#L110), [ScalarProductCount](ScalarSchedule.lean#L76), [ScalarNormalizationStep](ScalarSchedule.lean#L81), [ScalarNormalizationPrefix](ScalarSchedule.lean#L86), [ScalarNormalizationCorrect](ScalarSchedule.lean#L92), [ScalarNormalizationSeparated](ScalarSchedule.lean#L99), [ScalarNormalizationCounts](ScalarSchedule.lean#L103), [ScalarRegisterInvariant](ScalarSchedule.lean#L110), [ScalarScheduleContractCorrect](ScalarSchedule.lean#L117), [StandardScalarSchedules](ScalarSchedule.lean#L126).

Direct project dependencies: [proofs/2609.11588/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [proofs/2609.11588/Main.lean](../../proofs/2609.11588/Main.lean), [proofs/Arithmetic/CoefficientExtension.lean](../../proofs/Arithmetic/CoefficientExtension.lean), [proofs/Arithmetic/Counts.lean](../../proofs/Arithmetic/Counts.lean), [proofs/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean), [specs/ScalarSchedule.lean](ScalarSchedule.lean)

Direct dependents: [proofs/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean), [proofs/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-19"></a>
### 19. SharpCoefficients

**Purpose:** The compiled three-product coefficient formula over any base ring.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), the paragraph immediately before Algorithm `alg:loop`, and its use of the one-call root from [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex). The concrete quadratic algebra has generators `1,ι` over every commutative ring; no field, domain or nonsquare hypothesis is required. Its coordinate projections recover both coefficients of `r+ιs`.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:rank-tensor`, `lem:scalar-summand`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/SharpCoefficients.lean](SharpCoefficients.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [R_F(A_n(F)) <= p_n over a field of characteristic different from 2](../../sources/quasilinear-loop-algebras/main.tex#L500): [StandardCDSharpRank](SharpCoefficients.lean#L37).

Exact statement coverage: **2/2** aliases have proofs.

Statements: [LoopSharpCoefficientData](SharpCoefficients.lean#L28), [StandardCDSharpRank](SharpCoefficients.lean#L37).

Proof locations: [proofs/SharpCoefficients.lean](../../proofs/LoopAlgebras/SharpCoefficients.lean)

Direct project dependencies: [specs/2609.11588/SharpRank.lean](../2609.11588/SharpRank.lean), [specs/Coefficients.lean](Coefficients.lean)

Direct dependents: [proofs/SharpCoefficients.lean](../../proofs/LoopAlgebras/SharpCoefficients.lean), [specs/UniformSchedules.lean](UniformSchedules.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/SharpCoefficients.lean](../../proofs/LoopAlgebras/SharpCoefficients.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [R_F(A_n(F)) <= p_n over a field of characteristic different from 2](../../sources/quasilinear-loop-algebras/main.tex#L500): [StandardCDSharpRank](SharpCoefficients.lean#L37).

Verifies **2** exact specification aliases: [LoopSharpCoefficientData](SharpCoefficients.lean#L28), [StandardCDSharpRank](SharpCoefficients.lean#L37).

Direct project dependencies: [proofs/2609.11588/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean), [proofs/2609.11588/SharpRank.lean](../../proofs/2609.11588/SharpRank.lean), [proofs/Coefficients.lean](../../proofs/LoopAlgebras/Coefficients.lean), [specs/SharpCoefficients.lean](SharpCoefficients.lean)

Direct dependents: [proofs/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [proofs.lean](../../proofs.lean)

<a id="file-20"></a>
### 20. Structure

**Purpose:** Explicit equivalences for the source decomposition proof.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Theorem `thm:decomposition`, its application of de Barros, Proposition 3.1 to `H={±1}`, and the Hadamard isomorphism used in Algorithm `alg:loop` and Proposition `prop:loop-correctness`.

The quotient/kernel splitting is proved directly for this source instance. Its explicit kernel projection is multiplicative, and the resulting linear equivalence preserves both component products. The final two equivalences express the untransformed and Hadamard coordinate versions of the source algebra decomposition. Product preservation is stated using the actual nonassociative products; no associative-algebra structure is imposed on the second factor.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:split`, `eq:rank-tensor`, `lem:scalar-summand`, `thm:decomposition`, `eq:split-n`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Structure.lean](Structure.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:decomposition](../../sources/quasilinear-loop-algebras/main.tex#L580): [LoopDecompositionEquivalence](Structure.lean#L62), [LoopDiagonalizedEquivalence](Structure.lean#L88).
- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadamardLinearEquivalence](Structure.lean#L80).
- [The splitting as an instance of de Barros, Proposition 3.1, and the basis delta_t of the kernel](../../sources/quasilinear-loop-algebras/main.tex#L460): [QuotientKernelDecomposition](Structure.lean#L71).

Definitions and structures: [kernelProjection](Structure.lean#L35), [decompositionLinear](Structure.lean#L39).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [KernelProjectionProperties](Structure.lean#L47), [KernelProjectionMultiplicative](Structure.lean#L55), [LoopDecompositionEquivalence](Structure.lean#L62), [QuotientKernelDecomposition](Structure.lean#L71), [HadamardLinearEquivalence](Structure.lean#L80), [LoopDiagonalizedEquivalence](Structure.lean#L88).

Proof locations: [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean)

Direct project dependencies: [specs/Kernel.lean](Kernel.lean), [specs/Main.lean](Main.lean), [specs/SignedLoop.lean](SignedLoop.lean)

Direct dependents: [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean), [specs/BasisAlgebra.lean](BasisAlgebra.lean), [specs/BilinearComplexity.lean](BilinearComplexity.lean), [specs/CentralProduct.lean](CentralProduct.lean), [specs/LiteratureDoubling.lean](LiteratureDoubling.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Structure.lean](../../proofs/LoopAlgebras/Structure.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:decomposition](../../sources/quasilinear-loop-algebras/main.tex#L580): [LoopDecompositionEquivalence](Structure.lean#L62), [LoopDiagonalizedEquivalence](Structure.lean#L88).
- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadamardLinearEquivalence](Structure.lean#L80).
- [The splitting as an instance of de Barros, Proposition 3.1, and the basis delta_t of the kernel](../../sources/quasilinear-loop-algebras/main.tex#L460): [QuotientKernelDecomposition](Structure.lean#L71).

Verifies **6** exact specification aliases: [KernelProjectionProperties](Structure.lean#L47), [KernelProjectionMultiplicative](Structure.lean#L55), [LoopDecompositionEquivalence](Structure.lean#L62), [QuotientKernelDecomposition](Structure.lean#L71), [HadamardLinearEquivalence](Structure.lean#L80), [LoopDiagonalizedEquivalence](Structure.lean#L88).

Direct project dependencies: [proofs/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean), [proofs/Kernel.lean](../../proofs/LoopAlgebras/Kernel.lean), [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [specs/Structure.lean](Structure.lean)

Direct dependents: [proofs/BasisAlgebra.lean](../../proofs/LoopAlgebras/BasisAlgebra.lean), [proofs/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [proofs/CentralProduct.lean](../../proofs/LoopAlgebras/CentralProduct.lean), [proofs/LiteratureDoubling.lean](../../proofs/LoopAlgebras/LiteratureDoubling.lean), [proofs.lean](../../proofs.lean)

<a id="file-21"></a>
### 21. XorSchedule

**Purpose:** A counted program for multiplication in the XOR group algebra.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Algorithm `alg:loop`, the line computing `f`, and Proposition `prop:loop-correctness`. The schedule executes two forward transforms, `N` coordinate products, one more transform, and `N` fixed scalings by `N⁻¹ = half^n`.

Two saved transform arrays, a product array, and one reused transform frame are all included in the workspace. The single fixed coefficient is also counted. No part of the recursive transform is treated as a unit-cost oracle.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `alg:loop`, `prop:loop-correctness`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/XorSchedule.lean](XorSchedule.lean).

Definitions and structures: [XorRegisters](XorSchedule.lean#L30), [xorSaved](XorSchedule.lean#L33), [xorProducts](XorSchedule.lean#L36), [xorTransformRegister](XorSchedule.lean#L39), [xorTransform](XorSchedule.lean#L43), [xorSave](XorSchedule.lean#L49), [xorMultiply](XorSchedule.lean#L56), [xorNormalize](XorSchedule.lean#L64), [xorSchedule](XorSchedule.lean#L72), [xorProgram](XorSchedule.lean#L80).

Exact statement coverage: **15/15** aliases have proofs.

Statements: [XorRegisterBound](XorSchedule.lean#L88), [XorInputPlacement](XorSchedule.lean#L92), [XorProductInputPlacement](XorSchedule.lean#L97), [XorSavePlacement](XorSchedule.lean#L102), [XorMultiplyPlacement](XorSchedule.lean#L107), [XorTransformCorrect](XorSchedule.lean#L112), [XorTransformPreservesSaved](XorSchedule.lean#L121), [XorSaveCorrect](XorSchedule.lean#L129), [XorSavePreservesOther](XorSchedule.lean#L135), [XorMultiplyCorrect](XorSchedule.lean#L141), [XorNormalizeCorrect](XorSchedule.lean#L147), [XorArrayCounts](XorSchedule.lean#L153), [XorScheduleCounts](XorSchedule.lean#L160), [XorScheduleCorrect](XorSchedule.lean#L166), [XorProgramCorrect](XorSchedule.lean#L173).

Proof locations: [proofs/XorSchedule.lean](../../proofs/LoopAlgebras/XorSchedule.lean)

Direct project dependencies: [specs/HadamardSchedule.lean](HadamardSchedule.lean)

Direct dependents: [proofs/XorSchedule.lean](../../proofs/LoopAlgebras/XorSchedule.lean), [specs/Schedule.lean](Schedule.lean), [specs/XorFine.lean](XorFine.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/XorSchedule.lean](../../proofs/LoopAlgebras/XorSchedule.lean).

Verifies **15** exact specification aliases: [XorRegisterBound](XorSchedule.lean#L88), [XorInputPlacement](XorSchedule.lean#L92), [XorProductInputPlacement](XorSchedule.lean#L97), [XorSavePlacement](XorSchedule.lean#L102), [XorMultiplyPlacement](XorSchedule.lean#L107), [XorTransformCorrect](XorSchedule.lean#L112), [XorTransformPreservesSaved](XorSchedule.lean#L121), [XorSaveCorrect](XorSchedule.lean#L129), [XorSavePreservesOther](XorSchedule.lean#L135), [XorMultiplyCorrect](XorSchedule.lean#L141), [XorNormalizeCorrect](XorSchedule.lean#L147), [XorArrayCounts](XorSchedule.lean#L153), [XorScheduleCounts](XorSchedule.lean#L160), [XorScheduleCorrect](XorSchedule.lean#L166), [XorProgramCorrect](XorSchedule.lean#L173).

Direct project dependencies: [proofs/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean), [specs/XorSchedule.lean](XorSchedule.lean)

Direct dependents: [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean), [proofs/XorFine.lean](../../proofs/LoopAlgebras/XorFine.lean), [proofs.lean](../../proofs.lean)

<a id="file-22"></a>
### 22. BasisAlgebra

**Purpose:** Basis, bilinearity and units of the source loop algebra.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), the Definition of Cayley–Dickson loops and loop algebras in Section 3 (`[a][b]=[ab]`, extended bilinearly), Theorem `thm:decomposition` as an isomorphism of unital `R`-algebras, and the Hadamard isomorphism used in Algorithm `alg:loop`. The products here remain the actual coordinate products, without an associativity hypothesis on `R[Q_n]` or `A_n(R)`.

**Supports source results through imports:** `thm:decomposition`, `alg:loop`, `prop:char2-no-splitting`.

**Specification file:** [specs/LoopAlgebras/BasisAlgebra.lean](BasisAlgebra.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:decomposition](../../sources/quasilinear-loop-algebras/main.tex#L580): [LoopDecompositionUnits](BasisAlgebra.lean#L75).
- [The Cayley-Dickson loop and its loop algebra](../../sources/quasilinear-loop-algebras/main.tex#L565): [LoopBasisExpansion](BasisAlgebra.lean#L35), [LoopBasisProduct](BasisAlgebra.lean#L39), [LoopProductAdd](BasisAlgebra.lean#L45), [LoopProductSMul](BasisAlgebra.lean#L50), [LoopProductUnit](BasisAlgebra.lean#L55).

Definitions and structures: [loopBasis](BasisAlgebra.lean#L27), [loopUnit](BasisAlgebra.lean#L30).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [LoopBasisExpansion](BasisAlgebra.lean#L35), [LoopBasisProduct](BasisAlgebra.lean#L39), [LoopProductAdd](BasisAlgebra.lean#L45), [LoopProductSMul](BasisAlgebra.lean#L50), [LoopProductUnit](BasisAlgebra.lean#L55), [LoopBasisProjections](BasisAlgebra.lean#L60), [CoefficientBasisZero](BasisAlgebra.lean#L65), [HadamardUnit](BasisAlgebra.lean#L70), [LoopDecompositionUnits](BasisAlgebra.lean#L75).

Proof locations: [proofs/BasisAlgebra.lean](../../proofs/LoopAlgebras/BasisAlgebra.lean)

Direct project dependencies: [specs/Structure.lean](Structure.lean)

Direct dependents: [proofs/BasisAlgebra.lean](../../proofs/LoopAlgebras/BasisAlgebra.lean), [specs/CharacteristicTwo.lean](CharacteristicTwo.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/BasisAlgebra.lean](../../proofs/LoopAlgebras/BasisAlgebra.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:decomposition](../../sources/quasilinear-loop-algebras/main.tex#L580): [LoopDecompositionUnits](BasisAlgebra.lean#L75).
- [The Cayley-Dickson loop and its loop algebra](../../sources/quasilinear-loop-algebras/main.tex#L565): [LoopBasisExpansion](BasisAlgebra.lean#L35), [LoopBasisProduct](BasisAlgebra.lean#L39), [LoopProductAdd](BasisAlgebra.lean#L45), [LoopProductSMul](BasisAlgebra.lean#L50), [LoopProductUnit](BasisAlgebra.lean#L55).

Verifies **9** exact specification aliases: [LoopBasisExpansion](BasisAlgebra.lean#L35), [LoopBasisProduct](BasisAlgebra.lean#L39), [LoopProductAdd](BasisAlgebra.lean#L45), [LoopProductSMul](BasisAlgebra.lean#L50), [LoopProductUnit](BasisAlgebra.lean#L55), [LoopBasisProjections](BasisAlgebra.lean#L60), [CoefficientBasisZero](BasisAlgebra.lean#L65), [HadamardUnit](BasisAlgebra.lean#L70), [LoopDecompositionUnits](BasisAlgebra.lean#L75).

Direct project dependencies: [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean), [specs/BasisAlgebra.lean](BasisAlgebra.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-23"></a>
### 23. CentralProduct

**Purpose:** The central product and its signed standard coordinates.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Definition `def:central-product`, the paragraph after it, which identifies `Q_n * Q_m` with the quotient of `Q_n × Q_m` by the diagonal signs, and equation `eq:central-tensor-product`. The quotient identifies simultaneous changes of sign in the two factors. Its canonical signed coordinates have one sign and `n+m` bits; the index equivalence concatenates the two bit words.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:rank-tensor`, `lem:scalar-summand`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `prop:char2-no-splitting`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/CentralProduct.lean](CentralProduct.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Definition of the central product as the signed basis tensors](../../sources/quasilinear-loop-algebras/main.tex#L854): [CentralCosets](CentralProduct.lean#L108), [CentralCoordinateEquivalence](CentralProduct.lean#L115), [CentralQuotientProduct](CentralProduct.lean#L123), [CentralOrder](CentralProduct.lean#L129).
- [The index map h is a group isomorphism](../../sources/quasilinear-loop-algebras/main.tex#L894): [CentralIndexXor](CentralProduct.lean#L102).

Definitions and structures: [centralIndex](CentralProduct.lean#L25), [centralNormalize](CentralProduct.lean#L29), [centralSetoid](CentralProduct.lean#L34), [CentralLoop](CentralProduct.lean#L40), [centralCoordinates](CentralProduct.lean#L43), [centralRepresentative](CentralProduct.lean#L47), [centralTwist](CentralProduct.lean#L53), [signedMultiplyWith](CentralProduct.lean#L59), [centralMultiply](CentralProduct.lean#L64), [centralQuotientMultiply](CentralProduct.lean#L68), [CentralLoopCoordinates](CentralProduct.lean#L77), [loopProductWith](CentralProduct.lean#L80), [coordinateProductWith](CentralProduct.lean#L87), [centralLoopProduct](CentralProduct.lean#L93), [centralSignedProduct](CentralProduct.lean#L96).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [CentralIndexXor](CentralProduct.lean#L102), [CentralCosets](CentralProduct.lean#L108), [CentralCoordinateEquivalence](CentralProduct.lean#L115), [CentralQuotientProduct](CentralProduct.lean#L123), [CentralOrder](CentralProduct.lean#L129), [TwistedDecompositionMultiplicative](CentralProduct.lean#L133), [CentralDecomposition](CentralProduct.lean#L142).

Proof locations: [proofs/CentralProduct.lean](../../proofs/LoopAlgebras/CentralProduct.lean)

Direct project dependencies: [specs/Structure.lean](Structure.lean)

Direct dependents: [proofs/CentralProduct.lean](../../proofs/LoopAlgebras/CentralProduct.lean), [specs/CharacteristicTwo.lean](CharacteristicTwo.lean), [specs/Tensor.lean](Tensor.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/CentralProduct.lean](../../proofs/LoopAlgebras/CentralProduct.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Definition of the central product as the signed basis tensors](../../sources/quasilinear-loop-algebras/main.tex#L854): [CentralCosets](CentralProduct.lean#L108), [CentralCoordinateEquivalence](CentralProduct.lean#L115), [CentralQuotientProduct](CentralProduct.lean#L123), [CentralOrder](CentralProduct.lean#L129).
- [The index map h is a group isomorphism](../../sources/quasilinear-loop-algebras/main.tex#L894): [CentralIndexXor](CentralProduct.lean#L102).

Verifies **7** exact specification aliases: [CentralIndexXor](CentralProduct.lean#L102), [CentralCosets](CentralProduct.lean#L108), [CentralCoordinateEquivalence](CentralProduct.lean#L115), [CentralQuotientProduct](CentralProduct.lean#L123), [CentralOrder](CentralProduct.lean#L129), [TwistedDecompositionMultiplicative](CentralProduct.lean#L133), [CentralDecomposition](CentralProduct.lean#L142).

Direct project dependencies: [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean), [specs/CentralProduct.lean](CentralProduct.lean)

Direct dependents: [proofs/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean), [proofs/CharacteristicTwo.lean](../../proofs/LoopAlgebras/CharacteristicTwo.lean), [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [proofs/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean), [proofs.lean](../../proofs.lean)

<a id="file-24"></a>
### 24. LiteratureDoubling

**Purpose:** The loop presentations in the n=4 historical comparison.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), the final sentence of the proof of `thm:decomposition`. Here Q₄ means that paper's Qₙ with n=4; it has 32 signed basis elements in the 16-dimensional algebra A₄.

De Barros–Juriaans (1996), printed p. 198/PDF p. 10, defines M(L,*,s) by three doubling rules, and Proposition 6.6(i), printed p. 204/PDF p. 16, uses L=M₁₆(Q). De Barros–Milies, *Loop Algebras of Code Loops*, RT-MAT 21-94, printed p. 2/PDF p. 3, gives the latter presentation explicitly: double the quaternion group of order eight, use inversion as *, and set the new generator's square to s=a². The preserved primary sources are [sources/literature/DeBarrosMilies1994/paper.pdf](../../sources/literature/DeBarrosMilies1994/paper.pdf) and [sources/literature/DeBarrosJuriaans1996/paper.pdf](../../sources/literature/DeBarrosJuriaans1996/paper.pdf).

The definitions below retain those presentations before identifying them with signed integer Cayley–Dickson basis loops. No identification with Q₃ or Q₄ is assumed in their multiplication definitions.

**Supports source results through imports:** `thm:decomposition`.

**Specification file:** [specs/LoopAlgebras/LiteratureDoubling.lean](LiteratureDoubling.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The historical n=4 case: the 1996 M_1 presentation and Proposition 6.6(i)](../../sources/quasilinear-loop-algebras/main.tex#L628): [SignedDoublingInverse](LiteratureDoubling.lean#L123), [SignedDoublingMultiplication](LiteratureDoubling.lean#L129), [LiteratureQuaternionPresentation](LiteratureDoubling.lean#L136), [LiteratureOctonionPresentation](LiteratureDoubling.lean#L146), [LiteratureOctonionCommutant](LiteratureDoubling.lean#L156), [LiteratureOctonionCenter](LiteratureDoubling.lean#L162), [LiteratureFlexiblePresentation](LiteratureDoubling.lean#L176), [LiteratureFlexibleAlgebraEquivalence](LiteratureDoubling.lean#L187), [DeBarrosJuriaansProposition66i](LiteratureDoubling.lean#L199), [DeBarrosJuriaansProposition66iField](LiteratureDoubling.lean#L210).

Definitions and structures: [literatureDoublingProduct](LiteratureDoubling.lean#L40), [signedNegative](LiteratureDoubling.lean#L49), [signedConjugate](LiteratureDoubling.lean#L53), [signedDoublingMap](LiteratureDoubling.lean#L58), [signedDoublingInverse](LiteratureDoubling.lean#L63), [literatureQuaternionSign](LiteratureDoubling.lean#L67), [literatureQuaternionMap](LiteratureDoubling.lean#L71), [LiteratureOctonionLoop](LiteratureDoubling.lean#L79), [literatureOctonionProduct](LiteratureDoubling.lean#L82), [literatureOctonionSign](LiteratureDoubling.lean#L86), [literatureOctonionStar](LiteratureDoubling.lean#L91), [literatureOctonionMap](LiteratureDoubling.lean#L96), [LiteratureFlexibleLoop](LiteratureDoubling.lean#L101), [literatureFlexibleProduct](LiteratureDoubling.lean#L105), [literatureFlexibleMap](LiteratureDoubling.lean#L110), [literatureFlexibleAlgebraProduct](LiteratureDoubling.lean#L115).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [SignedDoublingInverse](LiteratureDoubling.lean#L123), [SignedDoublingMultiplication](LiteratureDoubling.lean#L129), [LiteratureQuaternionPresentation](LiteratureDoubling.lean#L136), [LiteratureOctonionPresentation](LiteratureDoubling.lean#L146), [LiteratureOctonionCommutant](LiteratureDoubling.lean#L156), [LiteratureOctonionCenter](LiteratureDoubling.lean#L162), [LiteratureFlexiblePresentation](LiteratureDoubling.lean#L176), [LiteratureFlexibleAlgebraEquivalence](LiteratureDoubling.lean#L187), [DeBarrosJuriaansProposition66i](LiteratureDoubling.lean#L199), [DeBarrosJuriaansProposition66iField](LiteratureDoubling.lean#L210).

Proof locations: [proofs/LiteratureDoubling.lean](../../proofs/LoopAlgebras/LiteratureDoubling.lean)

Direct project dependencies: [specs/SignedLoop.lean](SignedLoop.lean), [specs/Structure.lean](Structure.lean)

Direct dependents: [proofs/LiteratureDoubling.lean](../../proofs/LoopAlgebras/LiteratureDoubling.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/LiteratureDoubling.lean](../../proofs/LoopAlgebras/LiteratureDoubling.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The historical n=4 case: the 1996 M_1 presentation and Proposition 6.6(i)](../../sources/quasilinear-loop-algebras/main.tex#L628): [SignedDoublingInverse](LiteratureDoubling.lean#L123), [SignedDoublingMultiplication](LiteratureDoubling.lean#L129), [LiteratureQuaternionPresentation](LiteratureDoubling.lean#L136), [LiteratureOctonionPresentation](LiteratureDoubling.lean#L146), [LiteratureOctonionCommutant](LiteratureDoubling.lean#L156), [LiteratureOctonionCenter](LiteratureDoubling.lean#L162), [LiteratureFlexiblePresentation](LiteratureDoubling.lean#L176), [LiteratureFlexibleAlgebraEquivalence](LiteratureDoubling.lean#L187), [DeBarrosJuriaansProposition66i](LiteratureDoubling.lean#L199), [DeBarrosJuriaansProposition66iField](LiteratureDoubling.lean#L210).

Verifies **10** exact specification aliases: [SignedDoublingInverse](LiteratureDoubling.lean#L123), [SignedDoublingMultiplication](LiteratureDoubling.lean#L129), [LiteratureQuaternionPresentation](LiteratureDoubling.lean#L136), [LiteratureOctonionPresentation](LiteratureDoubling.lean#L146), [LiteratureOctonionCommutant](LiteratureDoubling.lean#L156), [LiteratureOctonionCenter](LiteratureDoubling.lean#L162), [LiteratureFlexiblePresentation](LiteratureDoubling.lean#L176), [LiteratureFlexibleAlgebraEquivalence](LiteratureDoubling.lean#L187), [DeBarrosJuriaansProposition66i](LiteratureDoubling.lean#L199), [DeBarrosJuriaansProposition66iField](LiteratureDoubling.lean#L210).

Direct project dependencies: [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean), [specs/LiteratureDoubling.lean](LiteratureDoubling.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-25"></a>
### 25. Schedule

**Purpose:** The complete loop-algebra arithmetic schedule.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Algorithm `alg:loop` and Proposition `prop:loop-correctness`.

This construction accepts an actual Cayley–Dickson arithmetic program, rather than a unit-cost multiplication oracle. It includes the four sum/difference arrays, the counted XOR subroutine, the entire called program frame and constant pool, and the final additions and halvings. The last statements isolate the source's reduction from the general Cayley–Dickson resource theorem; they do not assume that theorem silently.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:bilinear-identity`, `eq:scalar-schedule-cost`, `alg:loop`, `prop:loop-correctness`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Schedule.lean](Schedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:loop-correctness](../../sources/quasilinear-loop-algebras/main.tex#L660): [LoopProgramCorrect](Schedule.lean#L244).
- [Algorithm alg:loop as a program](../../sources/quasilinear-loop-algebras/main.tex#L642): [LoopScheduleCorrect](Schedule.lean#L234), [LoopProgramCorrect](Schedule.lean#L244).

Definitions and structures: [LoopRegisters](Schedule.lean#L35), [loopPrepared](Schedule.lean#L43), [loopXorRegister](Schedule.lean#L47), [loopCDRegister](Schedule.lean#L50), [loopCombined](Schedule.lean#L53), [loopOutput](Schedule.lean#L56), [LoopPool](Schedule.lean#L60), [loopConstants](Schedule.lean#L64), [loopPrepare](Schedule.lean#L69), [loopXorCall](Schedule.lean#L79), [loopCDCall](Schedule.lean#L87), [loopRecombineInputs](Schedule.lean#L94), [loopCombine](Schedule.lean#L100), [loopScale](Schedule.lean#L109), [loopSchedule](Schedule.lean#L116), [loopProgram](Schedule.lean#L122).

Exact statement coverage: **17/17** aliases have proofs.

Statements: [LoopRegisterBound](Schedule.lean#L130), [LoopPoolCardinality](Schedule.lean#L134), [LoopPreparationCorrect](Schedule.lean#L138), [LoopXorCallCorrect](Schedule.lean#L148), [LoopXorPreservesPrepared](Schedule.lean#L157), [LoopCDCallCorrect](Schedule.lean#L167), [LoopCDPreservesXor](Schedule.lean#L175), [LoopCombineCorrect](Schedule.lean#L182), [LoopScaleCorrect](Schedule.lean#L193), [LoopPhaseCounts](Schedule.lean#L201), [LoopScheduleCounts](Schedule.lean#L209), [LoopScheduleEvaluation](Schedule.lean#L215), [LoopProgramEvaluation](Schedule.lean#L224), [LoopScheduleCorrect](Schedule.lean#L234), [LoopProgramCorrect](Schedule.lean#L244), [LoopResourcesFromStandardCD](Schedule.lean#L255), [LoopResourcesFromGeneral](Schedule.lean#L260).

Proof locations: [proofs/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean)

Direct project dependencies: [specs/Arithmetic/Calls.lean](../Arithmetic/Calls.lean), [specs/Coefficients.lean](Coefficients.lean), [specs/XorSchedule.lean](XorSchedule.lean)

Direct dependents: [proofs/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean), [specs/CentralAlgorithm.lean](CentralAlgorithm.lean), [specs/Lifting.lean](Lifting.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:loop-correctness](../../sources/quasilinear-loop-algebras/main.tex#L660): [LoopProgramCorrect](Schedule.lean#L244).
- [Algorithm alg:loop as a program](../../sources/quasilinear-loop-algebras/main.tex#L642): [LoopScheduleCorrect](Schedule.lean#L234), [LoopProgramCorrect](Schedule.lean#L244).

Verifies **17** exact specification aliases: [LoopRegisterBound](Schedule.lean#L130), [LoopPoolCardinality](Schedule.lean#L134), [LoopPreparationCorrect](Schedule.lean#L138), [LoopXorCallCorrect](Schedule.lean#L148), [LoopXorPreservesPrepared](Schedule.lean#L157), [LoopCDCallCorrect](Schedule.lean#L167), [LoopCDPreservesXor](Schedule.lean#L175), [LoopCombineCorrect](Schedule.lean#L182), [LoopScaleCorrect](Schedule.lean#L193), [LoopPhaseCounts](Schedule.lean#L201), [LoopScheduleCounts](Schedule.lean#L209), [LoopScheduleEvaluation](Schedule.lean#L215), [LoopScheduleCorrect](Schedule.lean#L234), [LoopProgramEvaluation](Schedule.lean#L224), [LoopProgramCorrect](Schedule.lean#L244), [LoopResourcesFromStandardCD](Schedule.lean#L255), [LoopResourcesFromGeneral](Schedule.lean#L260).

Direct project dependencies: [proofs/Arithmetic/Calls.lean](../../proofs/Arithmetic/Calls.lean), [proofs/Algorithm.lean](../../proofs/LoopAlgebras/Algorithm.lean), [proofs/Coefficients.lean](../../proofs/LoopAlgebras/Coefficients.lean), [proofs/XorSchedule.lean](../../proofs/LoopAlgebras/XorSchedule.lean), [specs/Schedule.lean](Schedule.lean)

Direct dependents: [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [proofs/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean), [proofs.lean](../../proofs.lean)

<a id="file-26"></a>
### 26. UniformSchedules

**Purpose:** The scalar schedule of Theorem 2.1 with the choices of Remark 2.2.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Theorem `thm:schedule`, its proof, and Remark `rem:products`.

The schedule `E_n` is Algorithm 3.5 of [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex) with every doubling parameter `-1`, the coefficient algebra `S = R[t]/(t²+1)` with basis `{1, ι}`, `ρ_k = ι`, the level-two base case, the three-product multiplication of `S` through `ac`, `bd` and `(a+b)(c+d)`, and the one-call root for `n ≥ 3` with the two coordinate projections of `S`. It is compiled into one arithmetic program in which the only constant assignments load zero (`scalarProgram`). The predicate `IsScalarSchedule` records the properties of Theorem `thm:schedule`(i) together with the exact product count `p_n = (9n-15)2^(n-1)+10` of Remark `rem:products`.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `alg:loop`, `prop:loop-correctness`, `alg:central`, `prop:central-correctness`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/UniformSchedules.lean](UniformSchedules.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:schedule](../../sources/quasilinear-loop-algebras/main.tex#L223): [UniformScalarSchedules](UniformSchedules.lean#L86).
- [Remark 2.2: the three-product identity, the kernel count c_j and p_n](../../sources/quasilinear-loop-algebras/main.tex#L273): [RemarkThreeProductIdentity](UniformSchedules.lean#L62), [RemarkKernelProducts](UniformSchedules.lean#L71), [RemarkProductArithmetic](UniformSchedules.lean#L51), [UniformScalarSchedules](UniformSchedules.lean#L86).

Definitions and structures: [IsScalarSchedule](UniformSchedules.lean#L39).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [RemarkProductArithmetic](UniformSchedules.lean#L51), [RemarkThreeProductIdentity](UniformSchedules.lean#L62), [RemarkKernelProducts](UniformSchedules.lean#L71), [UniformScalarSchedules](UniformSchedules.lean#L86).

Proof locations: [proofs/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean)

Direct project dependencies: [specs/2609.11588/PackedOneMultiplication.lean](../2609.11588/PackedOneMultiplication.lean), [specs/ScalarSchedule.lean](ScalarSchedule.lean), [specs/SharpCoefficients.lean](SharpCoefficients.lean)

Direct dependents: [proofs/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [specs/AlgorithmResources.lean](AlgorithmResources.lean), [specs/Lifting.lean](Lifting.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:schedule](../../sources/quasilinear-loop-algebras/main.tex#L223): [UniformScalarSchedules](UniformSchedules.lean#L86).
- [Remark 2.2: the three-product identity, the kernel count c_j and p_n](../../sources/quasilinear-loop-algebras/main.tex#L273): [RemarkThreeProductIdentity](UniformSchedules.lean#L62), [RemarkKernelProducts](UniformSchedules.lean#L71), [RemarkProductArithmetic](UniformSchedules.lean#L51), [UniformScalarSchedules](UniformSchedules.lean#L86).

Verifies **4** exact specification aliases: [RemarkProductArithmetic](UniformSchedules.lean#L51), [RemarkThreeProductIdentity](UniformSchedules.lean#L62), [RemarkKernelProducts](UniformSchedules.lean#L71), [UniformScalarSchedules](UniformSchedules.lean#L86).

Direct project dependencies: [proofs/2609.11588/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [proofs/2609.11588/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean), [proofs/2609.11588/Coefficients.lean](../../proofs/2609.11588/Coefficients.lean), [proofs/2609.11588/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean), [proofs/2609.11588/PackedMultiplication.lean](../../proofs/2609.11588/PackedMultiplication.lean), [proofs/2609.11588/PackedOneMultiplication.lean](../../proofs/2609.11588/PackedOneMultiplication.lean), [proofs/Arithmetic/Counts.lean](../../proofs/Arithmetic/Counts.lean), [proofs/Coefficients.lean](../../proofs/LoopAlgebras/Coefficients.lean), [proofs/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean), [specs/UniformSchedules.lean](UniformSchedules.lean)

Direct dependents: [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [proofs.lean](../../proofs.lean)

<a id="file-27"></a>
### 27. XorFine

**Purpose:** Fine Hadamard and XOR-convolution counts for the comparisons.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), p. 17, the three transforms, coordinate products and normalization in the Cariow–Cariowa comparison; also the actual transform and convolution programs in the loop-algebra paper. The existing schedules are unchanged. These statements distinguish their additions and their actual normalization-pool scalar charges.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `alg:loop`, `prop:loop-correctness`, `alg:central`, `prop:central-correctness`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/XorFine.lean](XorFine.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadScheduleLinearCounts](XorFine.lean#L29).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [HadScheduleLinearCounts](XorFine.lean#L29), [XorScheduleLinearCounts](XorFine.lean#L34), [XorScheduleFineFixedProducts](XorFine.lean#L39), [XorProgramFineCounts](XorFine.lean#L44), [RealNormalizationFineCharge](XorFine.lean#L52), [RealXorFineCounts](XorFine.lean#L57).

Proof locations: [proofs/XorFine.lean](../../proofs/LoopAlgebras/XorFine.lean)

Direct project dependencies: [specs/Arithmetic/FineFrames.lean](../Arithmetic/FineFrames.lean), [specs/Arithmetic/LinearCounts.lean](../Arithmetic/LinearCounts.lean), [specs/XorSchedule.lean](XorSchedule.lean)

Direct dependents: [proofs/XorFine.lean](../../proofs/LoopAlgebras/XorFine.lean), [specs/2609.11588/CariowBenchmark.lean](../2609.11588/CariowBenchmark.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/XorFine.lean](../../proofs/LoopAlgebras/XorFine.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [The Walsh-Hadamard transform: entries, H_N^2 = N I, multiplicativity and nN butterflies](../../sources/quasilinear-loop-algebras/main.tex#L342): [HadScheduleLinearCounts](XorFine.lean#L29).

Verifies **6** exact specification aliases: [HadScheduleLinearCounts](XorFine.lean#L29), [XorScheduleLinearCounts](XorFine.lean#L34), [XorScheduleFineFixedProducts](XorFine.lean#L39), [XorProgramFineCounts](XorFine.lean#L44), [RealNormalizationFineCharge](XorFine.lean#L52), [RealXorFineCounts](XorFine.lean#L57).

Direct project dependencies: [proofs/Arithmetic/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean), [proofs/Arithmetic/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/XorSchedule.lean](../../proofs/LoopAlgebras/XorSchedule.lean), [specs/XorFine.lean](XorFine.lean)

Direct dependents: [proofs/2609.11588/CariowBenchmark.lean](../../proofs/2609.11588/CariowBenchmark.lean), [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs.lean](../../proofs.lean)

<a id="file-28"></a>
### 28. CharacteristicTwo

**Purpose:** The absence of a splitting in characteristic two.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Section 5.1 (`The absence of a splitting`) and Proposition `prop:char2-no-splitting`.

The two loops of the section are `Q_n` and `Q_n * Q_m`. In signed coordinates both are a loop of signed indices `(s, p)`, with `p` in the elementary abelian group of `l`-bit words and product `(s,p)(s',p') = (s ⊕ s' ⊕ σ(p,p'), p ⊕ p')` for a sign table `σ` with `σ(0,p) = σ(p,0) = 0`: `σ` is `twist n` for `Q_n` (`l = n`) and `centralTwist n m` for `Q_n * Q_m` (`l = n + m`). The statement for an arbitrary such `σ` contains both cases, which are stated separately afterwards.

An element of an algebra is central if it commutes with every element and associates with every pair of elements in each position. Powers of `x` are compared over all bracketings, the binary trees with `j` leaves. A direct sum of two nonzero ideals is a pair of nonzero complementary submodules that are both two-sided ideals.

**Supports source results through imports:** `prop:char2-no-splitting`.

**Specification file:** [specs/LoopAlgebras/CharacteristicTwo.lean](CharacteristicTwo.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:char2-no-splitting](../../sources/quasilinear-loop-algebras/main.tex#L1290): [CharTwoNoSplitting](CharacteristicTwo.lean#L142), [CharTwoSignedNoSplitting](CharacteristicTwo.lean#L127).

Definitions and structures: [Bracketing](CharacteristicTwo.lean#L43), [Bracketing](CharacteristicTwo.lean#L50), [Bracketing](CharacteristicTwo.lean#L55), [IsAlgebraCentral](CharacteristicTwo.lean#L61), [IsTwoSidedIdeal](CharacteristicTwo.lean#L67), [augmentation](CharacteristicTwo.lean#L75), [signLift](CharacteristicTwo.lean#L80), [indexUnit](CharacteristicTwo.lean#L83).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [SignedProductBilinear](CharacteristicTwo.lean#L88), [SignedProductUnit](CharacteristicTwo.lean#L97), [SignLiftProducts](CharacteristicTwo.lean#L105), [XorProductCommAssoc](CharacteristicTwo.lean#L112), [XorProductFrobenius](CharacteristicTwo.lean#L119), [CharTwoSignedNoSplitting](CharacteristicTwo.lean#L127), [CharTwoNoSplitting](CharacteristicTwo.lean#L142).

Proof locations: [proofs/CharacteristicTwo.lean](../../proofs/LoopAlgebras/CharacteristicTwo.lean)

Direct project dependencies: [specs/BasisAlgebra.lean](BasisAlgebra.lean), [specs/CentralProduct.lean](CentralProduct.lean), [specs/SignedLoop.lean](SignedLoop.lean)

Direct dependents: [proofs/CharacteristicTwo.lean](../../proofs/LoopAlgebras/CharacteristicTwo.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/CharacteristicTwo.lean](../../proofs/LoopAlgebras/CharacteristicTwo.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [prop:char2-no-splitting](../../sources/quasilinear-loop-algebras/main.tex#L1290): [CharTwoNoSplitting](CharacteristicTwo.lean#L142), [CharTwoSignedNoSplitting](CharacteristicTwo.lean#L127).

Verifies **7** exact specification aliases: [SignedProductBilinear](CharacteristicTwo.lean#L88), [SignedProductUnit](CharacteristicTwo.lean#L97), [SignLiftProducts](CharacteristicTwo.lean#L105), [XorProductCommAssoc](CharacteristicTwo.lean#L112), [XorProductFrobenius](CharacteristicTwo.lean#L119), [CharTwoSignedNoSplitting](CharacteristicTwo.lean#L127), [CharTwoNoSplitting](CharacteristicTwo.lean#L142).

Direct project dependencies: [proofs/CentralProduct.lean](../../proofs/LoopAlgebras/CentralProduct.lean), [proofs/Convolution.lean](../../proofs/LoopAlgebras/Convolution.lean), [proofs/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean), [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [specs/CharacteristicTwo.lean](CharacteristicTwo.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-29"></a>
### 29. Tensor

**Purpose:** Genuine tensor products and ordered coefficient extension.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), equation `eq:central-tensor-product` and Lemma `lem:coefficient-extension`. The tensor products here are Mathlib's module tensor products. Their products are `TensorProduct.map₂` of the two supplied bilinear products, which imposes no associativity or commutativity on either factor.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `eq:rank-tensor`, `lem:scalar-summand`, `alg:loop`, `prop:loop-correctness`, `prop:loop-rank`, `cor:loop-rank-bounds`, `eq:central-tensor-product`, `def:central-product`, `eq:central-split`, `thm:central-decomposition`, `lem:coefficient-extension`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `prop:central-rank`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Tensor.lean](Tensor.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:central-decomposition](../../sources/quasilinear-loop-algebras/main.tex#L921): [CentralTensorDecomposition](Tensor.lean#L56), [CentralDiagonalizedDecomposition](Tensor.lean#L69).
- [lem:coefficient-extension](../../sources/quasilinear-loop-algebras/main.tex#L996): [TensorCoefficientExtension](Tensor.lean#L84).
- [Standard tensor basis and multiplication of A_n \otimes_R A_m](../../sources/quasilinear-loop-algebras/main.tex#L849): [CentralTensorBasis](Tensor.lean#L100), [CentralTensorPureCoordinates](Tensor.lean#L95), [CentralTensorProduct](Tensor.lean#L107), [CentralSignedExtension](Tensor.lean#L117).

Definitions and structures: [CentralTensor](Tensor.lean#L28), [centralTensorBasis](Tensor.lean#L32), [centralTensorCoordinates](Tensor.lean#L38), [tensorExtendLinear](Tensor.lean#L45).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [CentralTensorDecomposition](Tensor.lean#L56), [CentralDiagonalizedDecomposition](Tensor.lean#L69), [TensorCoefficientExtension](Tensor.lean#L84), [CentralTensorPureCoordinates](Tensor.lean#L95), [CentralTensorBasis](Tensor.lean#L100), [CentralTensorProduct](Tensor.lean#L107), [CentralSignedExtension](Tensor.lean#L117).

Proof locations: [proofs/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean)

Direct project dependencies: [specs/2609.11588/Bilinear.lean](../2609.11588/Bilinear.lean), [specs/2609.11588/CoordinateModules.lean](../2609.11588/CoordinateModules.lean), [specs/Arithmetic/CoefficientExtension.lean](../Arithmetic/CoefficientExtension.lean), [specs/CentralProduct.lean](CentralProduct.lean)

Direct dependents: [proofs/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean), [specs/BilinearComplexity.lean](BilinearComplexity.lean), [specs/CentralAlgorithm.lean](CentralAlgorithm.lean), [specs/CentralSignedBasis.lean](CentralSignedBasis.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:central-decomposition](../../sources/quasilinear-loop-algebras/main.tex#L921): [CentralTensorDecomposition](Tensor.lean#L56), [CentralDiagonalizedDecomposition](Tensor.lean#L69).
- [lem:coefficient-extension](../../sources/quasilinear-loop-algebras/main.tex#L996): [TensorCoefficientExtension](Tensor.lean#L84).
- [Standard tensor basis and multiplication of A_n \otimes_R A_m](../../sources/quasilinear-loop-algebras/main.tex#L849): [CentralTensorBasis](Tensor.lean#L100), [CentralTensorPureCoordinates](Tensor.lean#L95), [CentralTensorProduct](Tensor.lean#L107), [CentralSignedExtension](Tensor.lean#L117).

Verifies **7** exact specification aliases: [TensorCoefficientExtension](Tensor.lean#L84), [CentralTensorBasis](Tensor.lean#L100), [CentralTensorPureCoordinates](Tensor.lean#L95), [CentralSignedExtension](Tensor.lean#L117), [CentralTensorProduct](Tensor.lean#L107), [CentralTensorDecomposition](Tensor.lean#L56), [CentralDiagonalizedDecomposition](Tensor.lean#L69).

Direct project dependencies: [proofs/2609.11588/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [proofs/2609.11588/CoordinateModules.lean](../../proofs/2609.11588/CoordinateModules.lean), [proofs/Arithmetic/CoefficientExtension.lean](../../proofs/Arithmetic/CoefficientExtension.lean), [proofs/CentralProduct.lean](../../proofs/LoopAlgebras/CentralProduct.lean), [specs/Tensor.lean](Tensor.lean)

Direct dependents: [proofs/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [proofs/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean), [proofs/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean), [proofs.lean](../../proofs.lean)

<a id="file-30"></a>
### 30. BilinearComplexity

**Purpose:** Bilinear complexity, scalar summands and the loop-algebra ranks.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Section 2.4 (`Bilinear complexity and scalar summands`), equation `eq:rank-tensor`, Lemma `lem:scalar-summand`, Proposition `prop:loop-rank`, Corollary `cor:loop-rank-bounds`, the arithmetic after it, and Proposition `prop:central-rank`.

For a field `F`, the bilinear complexity `R_F` of a bilinear map is the least number `r` of terms `α_i(b)β_i(b')w_i`, with `F`-linear forms `α_i, β_i` and fixed vectors `w_i`, whose sum is the map. The predicate `HasBilinearRankAtMost` of `specs/Arithmetic/Bilinear.lean` expresses such a sum of at most `r` terms, and `bilinearComplexity` is the least such `r`. `BilinearTensorRankIff` in that directory identifies this with the tensor rank of the multiplication tensor.

The direct sum `F^k ⊕ B` carries componentwise operations. It is represented by pairs in `(ι → F) × B` with the coordinatewise product on the first component, for a finite index set `ι` of cardinality `k`.

**Supports source results through imports:** `eq:rank-tensor`, `lem:scalar-summand`, `prop:loop-rank`, `cor:loop-rank-bounds`, `prop:central-rank`.

**Specification file:** [specs/LoopAlgebras/BilinearComplexity.lean](BilinearComplexity.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:scalar-summand](../../sources/quasilinear-loop-algebras/main.tex#L511): [ScalarSummandRank](BilinearComplexity.lean#L126), [ScalarSummandIndexed](BilinearComplexity.lean#L118), [ScalarSummandStep](BilinearComplexity.lean#L110), [BilinearComplexityLeIff](BilinearComplexity.lean#L63), [FiniteDimensionalBilinearExists](BilinearComplexity.lean#L72).
- [prop:loop-rank](../../sources/quasilinear-loop-algebras/main.tex#L732): [LoopRankIdentity](BilinearComplexity.lean#L134).
- [cor:loop-rank-bounds](../../sources/quasilinear-loop-algebras/main.tex#L752): [LoopRankExplicitBounds](BilinearComplexity.lean#L143), [LoopRankBoundDifference](BilinearComplexity.lean#L158).
- [prop:central-rank](../../sources/quasilinear-loop-algebras/main.tex#L1206): [CentralRankIdentity](BilinearComplexity.lean#L175), [TensorProductComplexityBound](BilinearComplexity.lean#L98), [TensorProductRankBound](BilinearComplexity.lean#L89).
- [Bilinear complexity: least length, isomorphism invariance and tensor rank](../../sources/quasilinear-loop-algebras/main.tex#L480): [BilinearComplexityLeIff](BilinearComplexity.lean#L63), [BilinearComplexityIsomorphism](BilinearComplexity.lean#L79), [FiniteDimensionalBilinearExists](BilinearComplexity.lean#L72).
- [Equation eq:rank-tensor](../../sources/quasilinear-loop-algebras/main.tex#L496): [TensorProductRankBound](BilinearComplexity.lean#L89), [TensorProductComplexityBound](BilinearComplexity.lean#L98).
- [The level-two schedule exceeds the leaf bound by 9*2^(n-3) products](../../sources/quasilinear-loop-algebras/main.tex#L792): [LevelTwoScheduleExcess](BilinearComplexity.lean#L165).

Definitions and structures: [bilinearComplexity](BilinearComplexity.lean#L44), [scalarSummandProduct](BilinearComplexity.lean#L53).

Exact statement coverage: **13/13** aliases have proofs.

Statements: [BilinearComplexityLeIff](BilinearComplexity.lean#L63), [FiniteDimensionalBilinearExists](BilinearComplexity.lean#L72), [BilinearComplexityIsomorphism](BilinearComplexity.lean#L79), [TensorProductRankBound](BilinearComplexity.lean#L89), [TensorProductComplexityBound](BilinearComplexity.lean#L98), [ScalarSummandStep](BilinearComplexity.lean#L110), [ScalarSummandIndexed](BilinearComplexity.lean#L118), [ScalarSummandRank](BilinearComplexity.lean#L126), [LoopRankIdentity](BilinearComplexity.lean#L134), [LoopRankExplicitBounds](BilinearComplexity.lean#L143), [LoopRankBoundDifference](BilinearComplexity.lean#L158), [LevelTwoScheduleExcess](BilinearComplexity.lean#L165), [CentralRankIdentity](BilinearComplexity.lean#L175).

Proof locations: [proofs/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean)

Direct project dependencies: [specs/Arithmetic/BilinearOperations.lean](../Arithmetic/BilinearOperations.lean), [specs/Main.lean](Main.lean), [specs/Structure.lean](Structure.lean), [specs/Tensor.lean](Tensor.lean)

Direct dependents: [proofs/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [specs/SmallRanks.lean](SmallRanks.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:scalar-summand](../../sources/quasilinear-loop-algebras/main.tex#L511): [ScalarSummandRank](BilinearComplexity.lean#L126), [ScalarSummandIndexed](BilinearComplexity.lean#L118), [ScalarSummandStep](BilinearComplexity.lean#L110), [BilinearComplexityLeIff](BilinearComplexity.lean#L63), [FiniteDimensionalBilinearExists](BilinearComplexity.lean#L72).
- [prop:loop-rank](../../sources/quasilinear-loop-algebras/main.tex#L732): [LoopRankIdentity](BilinearComplexity.lean#L134).
- [cor:loop-rank-bounds](../../sources/quasilinear-loop-algebras/main.tex#L752): [LoopRankExplicitBounds](BilinearComplexity.lean#L143), [LoopRankBoundDifference](BilinearComplexity.lean#L158).
- [prop:central-rank](../../sources/quasilinear-loop-algebras/main.tex#L1206): [CentralRankIdentity](BilinearComplexity.lean#L175), [TensorProductComplexityBound](BilinearComplexity.lean#L98), [TensorProductRankBound](BilinearComplexity.lean#L89).
- [Bilinear complexity: least length, isomorphism invariance and tensor rank](../../sources/quasilinear-loop-algebras/main.tex#L480): [BilinearComplexityLeIff](BilinearComplexity.lean#L63), [BilinearComplexityIsomorphism](BilinearComplexity.lean#L79), [FiniteDimensionalBilinearExists](BilinearComplexity.lean#L72).
- [Equation eq:rank-tensor](../../sources/quasilinear-loop-algebras/main.tex#L496): [TensorProductRankBound](BilinearComplexity.lean#L89), [TensorProductComplexityBound](BilinearComplexity.lean#L98).
- [The level-two schedule exceeds the leaf bound by 9*2^(n-3) products](../../sources/quasilinear-loop-algebras/main.tex#L792): [LevelTwoScheduleExcess](BilinearComplexity.lean#L165).

Verifies **13** exact specification aliases: [BilinearComplexityLeIff](BilinearComplexity.lean#L63), [FiniteDimensionalBilinearExists](BilinearComplexity.lean#L72), [BilinearComplexityIsomorphism](BilinearComplexity.lean#L79), [TensorProductRankBound](BilinearComplexity.lean#L89), [TensorProductComplexityBound](BilinearComplexity.lean#L98), [ScalarSummandStep](BilinearComplexity.lean#L110), [ScalarSummandIndexed](BilinearComplexity.lean#L118), [ScalarSummandRank](BilinearComplexity.lean#L126), [LoopRankIdentity](BilinearComplexity.lean#L134), [LoopRankBoundDifference](BilinearComplexity.lean#L158), [LevelTwoScheduleExcess](BilinearComplexity.lean#L165), [LoopRankExplicitBounds](BilinearComplexity.lean#L143), [CentralRankIdentity](BilinearComplexity.lean#L175).

Direct project dependencies: [proofs/2609.11588/QuadraticRanks.lean](../../proofs/2609.11588/QuadraticRanks.lean), [proofs/Arithmetic/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [proofs/Arithmetic/BilinearOperations.lean](../../proofs/Arithmetic/BilinearOperations.lean), [proofs/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean), [proofs/SharpCoefficients.lean](../../proofs/LoopAlgebras/SharpCoefficients.lean), [proofs/Structure.lean](../../proofs/LoopAlgebras/Structure.lean), [proofs/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean), [specs/2609.11588/QuadraticRanks.lean](../2609.11588/QuadraticRanks.lean), [specs/BilinearComplexity.lean](BilinearComplexity.lean)

Direct dependents: [proofs/SmallRanks.lean](../../proofs/LoopAlgebras/SmallRanks.lean), [proofs.lean](../../proofs.lean)

<a id="file-31"></a>
### 31. CentralAlgorithm

**Purpose:** The signed-component and central-product multiplication programs.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Algorithms `alg:signed` and `alg:central`, Lemma `lem:signed-correctness`, Proposition `prop:central-correctness`, and Theorem B (`thm:main-b`). Every scalar instruction and both child workspaces are included in the program. Index concatenation is implemented by fixed, free selections.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `alg:loop`, `prop:loop-correctness`, `alg:signed`, `lem:signed-correctness`, `alg:central`, `prop:central-correctness`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/CentralAlgorithm.lean](CentralAlgorithm.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:main-b](../../sources/quasilinear-loop-algebras/main.tex#L161): [QuasilinearCentralMultiplication](CentralAlgorithm.lean#L104).
- [lem:signed-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1055): [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52).
- [prop:central-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1113): [CentralAlgorithmCorrect](CentralAlgorithm.lean#L80), [CentralProgramCorrect](CentralAlgorithm.lean#L85).
- [Algorithm alg:signed and its resources](../../sources/quasilinear-loop-algebras/main.tex#L1035): [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52), [CentralSignedProgramCost](CentralAlgorithm.lean#L64), [CentralSignedProgramStorage](CentralAlgorithm.lean#L72).
- [Algorithm alg:central as a program](../../sources/quasilinear-loop-algebras/main.tex#L1093): [CentralAlgorithmCorrect](CentralAlgorithm.lean#L80), [CentralProgramCorrect](CentralAlgorithm.lean#L85).

Definitions and structures: [centralSignedProgram](CentralAlgorithm.lean#L29), [centralProgram](CentralAlgorithm.lean#L36), [centralAlgorithm](CentralAlgorithm.lean#L44).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52), [CentralSignedProgramCost](CentralAlgorithm.lean#L64), [CentralSignedProgramStorage](CentralAlgorithm.lean#L72), [CentralAlgorithmCorrect](CentralAlgorithm.lean#L80), [CentralProgramCorrect](CentralAlgorithm.lean#L85), [QuasilinearCentralMultiplication](CentralAlgorithm.lean#L104).

Proof locations: [proofs/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean), [proofs/Main.lean](../../proofs/LoopAlgebras/Main.lean)

Direct project dependencies: [specs/Arithmetic/Ports.lean](../Arithmetic/Ports.lean), [specs/Arithmetic/RowPrograms.lean](../Arithmetic/RowPrograms.lean), [specs/ScalarSchedule.lean](ScalarSchedule.lean), [specs/Schedule.lean](Schedule.lean), [specs/Tensor.lean](Tensor.lean)

Direct dependents: [proofs/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean), [specs/AlgorithmResources.lean](AlgorithmResources.lean), [specs/Lifting.lean](Lifting.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:signed-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1055): [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52).
- [prop:central-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1113): [CentralAlgorithmCorrect](CentralAlgorithm.lean#L80), [CentralProgramCorrect](CentralAlgorithm.lean#L85).
- [Algorithm alg:signed and its resources](../../sources/quasilinear-loop-algebras/main.tex#L1035): [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52), [CentralSignedProgramCost](CentralAlgorithm.lean#L64), [CentralSignedProgramStorage](CentralAlgorithm.lean#L72).
- [Algorithm alg:central as a program](../../sources/quasilinear-loop-algebras/main.tex#L1093): [CentralAlgorithmCorrect](CentralAlgorithm.lean#L80), [CentralProgramCorrect](CentralAlgorithm.lean#L85).

Verifies **5** exact specification aliases: [CentralSignedProgramCorrect](CentralAlgorithm.lean#L52), [CentralSignedProgramCost](CentralAlgorithm.lean#L64), [CentralSignedProgramStorage](CentralAlgorithm.lean#L72), [CentralAlgorithmCorrect](CentralAlgorithm.lean#L80), [CentralProgramCorrect](CentralAlgorithm.lean#L85).

Direct project dependencies: [proofs/Arithmetic/Ports.lean](../../proofs/Arithmetic/Ports.lean), [proofs/Arithmetic/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean), [proofs/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean), [proofs/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean), [specs/CentralAlgorithm.lean](CentralAlgorithm.lean)

Direct dependents: [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [proofs/Main.lean](../../proofs/LoopAlgebras/Main.lean), [proofs.lean](../../proofs.lean)

<a id="file-32"></a>
### 32. CentralSignedBasis

**Purpose:** The central product as signed basis tensors.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Section 3.1 (`The central product`), Definition `def:central-product` and the paragraph after it.

The source defines `Q_n * Q_m` as the set of the `2D` signed basis tensors `±e_p ⊗ e_q` in `A_n(ℤ) ⊗_ℤ A_m(ℤ)` with the product of the tensor product algebra. Its elements are indexed by signed words `(s, h(p,q))`, and `integerCentralBasis` is the corresponding tensor. The statements below identify these tensors with the signed indices and the product `centralMultiply`, which defines the loop algebra `R[Q_n * Q_m]` (`centralLoopProduct`), and record the other claims of the paragraph: the product map from `Q_n × Q_m`, its fibers, the order `2D`, the interchange isomorphism, and the centre `{±1}` of `Q_n` for `n ≥ 2`.

**Supports source results through imports:** `def:central-product`.

**Specification file:** [specs/LoopAlgebras/CentralSignedBasis.lean](CentralSignedBasis.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Definition of the central product as the signed basis tensors](../../sources/quasilinear-loop-algebras/main.tex#L854): [CentralSignedBasisRule](CentralSignedBasis.lean#L59), [CentralPairMap](CentralSignedBasis.lean#L74), [CentralSignedOrder](CentralSignedBasis.lean#L85), [CentralInterchangeIsomorphism](CentralSignedBasis.lean#L90), [SignedLoopCenter](CentralSignedBasis.lean#L97).

Definitions and structures: [integerCentralBasis](CentralSignedBasis.lean#L37), [integerTensorOfPair](CentralSignedBasis.lean#L45), [centralInterchange](CentralSignedBasis.lean#L50).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [CentralSignedBasisRule](CentralSignedBasis.lean#L59), [CentralPairMap](CentralSignedBasis.lean#L74), [CentralSignedOrder](CentralSignedBasis.lean#L85), [CentralInterchangeIsomorphism](CentralSignedBasis.lean#L90), [SignedLoopCenter](CentralSignedBasis.lean#L97).

Proof locations: [proofs/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean)

Direct project dependencies: [specs/2609.11588/StandardBasisGeometry.lean](../2609.11588/StandardBasisGeometry.lean), [specs/SignedLoop.lean](SignedLoop.lean), [specs/Tensor.lean](Tensor.lean)

Direct dependents: [proofs/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/CentralSignedBasis.lean](../../proofs/LoopAlgebras/CentralSignedBasis.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Definition of the central product as the signed basis tensors](../../sources/quasilinear-loop-algebras/main.tex#L854): [CentralSignedBasisRule](CentralSignedBasis.lean#L59), [CentralPairMap](CentralSignedBasis.lean#L74), [CentralSignedOrder](CentralSignedBasis.lean#L85), [CentralInterchangeIsomorphism](CentralSignedBasis.lean#L90), [SignedLoopCenter](CentralSignedBasis.lean#L97).

Verifies **5** exact specification aliases: [CentralSignedOrder](CentralSignedBasis.lean#L85), [CentralInterchangeIsomorphism](CentralSignedBasis.lean#L90), [SignedLoopCenter](CentralSignedBasis.lean#L97), [CentralSignedBasisRule](CentralSignedBasis.lean#L59), [CentralPairMap](CentralSignedBasis.lean#L74).

Direct project dependencies: [proofs/2609.11588/StandardBasisGeometry.lean](../../proofs/2609.11588/StandardBasisGeometry.lean), [proofs/CentralProduct.lean](../../proofs/LoopAlgebras/CentralProduct.lean), [proofs/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean), [proofs/SignedBasis.lean](../../proofs/LoopAlgebras/SignedBasis.lean), [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [proofs/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean), [specs/CentralSignedBasis.lean](CentralSignedBasis.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-33"></a>
### 33. AlgorithmResources

**Purpose:** Exact operation types, product separation and the main algorithms.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Theorems `thm:main-a` and `thm:main-b`, Propositions `prop:loop-correctness` and `prop:central-correctness`, their proofs, and the two product counts stated after them.

The cost proof of Proposition `prop:loop-correctness` counts `6N` additions and subtractions and `2N` halvings for the changes of coordinates, and `3nN` additions and subtractions, `N` multiplications and `N` multiplications by `N^{-1}` for the transform step. The statements below give these counts for the compiled program of Algorithm `alg:loop` (`loopProgram`), its separated products, and the main theorems with the program of the algorithm itself.

**Supports source results through imports:** `thm:main-a`, `thm:main-b`, `thm:schedule`, `alg:loop`, `prop:loop-correctness`, `alg:central`, `prop:central-correctness`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/AlgorithmResources.lean](AlgorithmResources.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:main-a](../../sources/quasilinear-loop-algebras/main.tex#L142): [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85).
- [thm:main-b](../../sources/quasilinear-loop-algebras/main.tex#L161): [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121).
- [prop:loop-correctness](../../sources/quasilinear-loop-algebras/main.tex#L660): [LoopProgramTypeCounts](AlgorithmResources.lean#L54), [LoopPhaseTypeCounts](AlgorithmResources.lean#L39), [LoopProgramSeparated](AlgorithmResources.lean#L75), [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85).
- [prop:central-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1113): [CentralProgramProducts](AlgorithmResources.lean#L98), [CentralProgramSeparated](AlgorithmResources.lean#L107), [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121).
- [The exact product count N + p_n of Algorithm alg:loop](../../sources/quasilinear-loop-algebras/main.tex#L717): [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85), [LoopProgramTypeCounts](AlgorithmResources.lean#L54).
- [Algorithm alg:signed and its resources](../../sources/quasilinear-loop-algebras/main.tex#L1035): [CentralProgramProducts](AlgorithmResources.lean#L98), [CentralProgramSeparated](AlgorithmResources.lean#L107).
- [The exact product count D + p_n p_m of Algorithm alg:central](../../sources/quasilinear-loop-algebras/main.tex#L1190): [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121), [CentralProgramProducts](AlgorithmResources.lean#L98).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [LoopPhaseTypeCounts](AlgorithmResources.lean#L39), [LoopProgramTypeCounts](AlgorithmResources.lean#L54), [XorScheduleSeparatedFrom](AlgorithmResources.lean#L64), [LoopProgramSeparated](AlgorithmResources.lean#L75), [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85), [CentralProgramProducts](AlgorithmResources.lean#L98), [CentralProgramSeparated](AlgorithmResources.lean#L107), [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121).

Proof locations: [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean)

Direct project dependencies: [specs/Arithmetic/Counts.lean](../Arithmetic/Counts.lean), [specs/CentralAlgorithm.lean](CentralAlgorithm.lean), [specs/UniformSchedules.lean](UniformSchedules.lean)

Direct dependents: [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [thm:main-a](../../sources/quasilinear-loop-algebras/main.tex#L142): [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85).
- [thm:main-b](../../sources/quasilinear-loop-algebras/main.tex#L161): [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121).
- [prop:loop-correctness](../../sources/quasilinear-loop-algebras/main.tex#L660): [LoopProgramTypeCounts](AlgorithmResources.lean#L54), [LoopPhaseTypeCounts](AlgorithmResources.lean#L39), [LoopProgramSeparated](AlgorithmResources.lean#L75), [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85).
- [prop:central-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1113): [CentralProgramProducts](AlgorithmResources.lean#L98), [CentralProgramSeparated](AlgorithmResources.lean#L107), [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121).
- [The exact product count N + p_n of Algorithm alg:loop](../../sources/quasilinear-loop-algebras/main.tex#L717): [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85), [LoopProgramTypeCounts](AlgorithmResources.lean#L54).
- [Algorithm alg:signed and its resources](../../sources/quasilinear-loop-algebras/main.tex#L1035): [CentralProgramProducts](AlgorithmResources.lean#L98), [CentralProgramSeparated](AlgorithmResources.lean#L107).
- [The exact product count D + p_n p_m of Algorithm alg:central](../../sources/quasilinear-loop-algebras/main.tex#L1190): [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121), [CentralProgramProducts](AlgorithmResources.lean#L98).

Verifies **8** exact specification aliases: [LoopPhaseTypeCounts](AlgorithmResources.lean#L39), [LoopProgramTypeCounts](AlgorithmResources.lean#L54), [XorScheduleSeparatedFrom](AlgorithmResources.lean#L64), [LoopProgramSeparated](AlgorithmResources.lean#L75), [CentralProgramProducts](AlgorithmResources.lean#L98), [CentralProgramSeparated](AlgorithmResources.lean#L107), [LoopAlgorithmQuasilinear](AlgorithmResources.lean#L85), [CentralAlgorithmQuasilinear](AlgorithmResources.lean#L121).

Direct project dependencies: [proofs/2609.11588/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [proofs/Arithmetic/Calls.lean](../../proofs/Arithmetic/Calls.lean), [proofs/Arithmetic/Counts.lean](../../proofs/Arithmetic/Counts.lean), [proofs/Arithmetic/Frames.lean](../../proofs/Arithmetic/Frames.lean), [proofs/Arithmetic/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/Arithmetic/Ports.lean](../../proofs/Arithmetic/Ports.lean), [proofs/Arithmetic/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean), [proofs/Arithmetic/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean), [proofs/Arithmetic/Schedules.lean](../../proofs/Arithmetic/Schedules.lean), [proofs/Arithmetic/Separation.lean](../../proofs/Arithmetic/Separation.lean), [proofs/Arithmetic/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean), [proofs/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean), [proofs/Hadamard.lean](../../proofs/LoopAlgebras/Hadamard.lean), [proofs/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean), [proofs/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean), [proofs/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs/XorFine.lean](../../proofs/LoopAlgebras/XorFine.lean), [proofs/XorSchedule.lean](../../proofs/LoopAlgebras/XorSchedule.lean), [specs/AlgorithmResources.lean](AlgorithmResources.lean)

Direct dependents: [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [proofs.lean](../../proofs.lean)

<a id="file-34"></a>
### 34. Lifting

**Purpose:** Multiplication in characteristic two by lifting.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Section 5.2 (`Multiplication by lifting`), Lemma `lem:lifting`, Algorithm `alg:lift`, and Proposition `prop:lift-correctness`.

`K = 𝔽₂[t]/(f)` for an irreducible `f` of degree `k`, and `E = 𝔽_p[t]/(φ)` for a prime `p > 2kD` and a monic `φ` of degree `2k-1`. The loop algebra `S[L]` over a commutative ring `S` is the module of functions on the signed basis with the loop product; for `L = Q_n` this is `loopProduct n` with `D = N = 2^n`, and for `L = Q_n * Q_m` it is `centralLoopProduct n m` with `D = N_n N_m`. The general statements below hold for every signed loop of `2^l` indices, which contains both.

A polynomial `P ∈ ℤ[t]` represents `s` with degree below `d` and digits below `b` if `deg P < d`, every coefficient lies in `{0, …, b-1}`, and `P` reduces to `s`. `digitRepresentative p φ e` is the representative of `e ∈ 𝔽_p[t]/(φ)` obtained from the remainder modulo `φ` and the integer values `0, …, p-1` of its coefficients. For `p = 2` and `φ = f` it is the lift `x̃` of the source.

**Supports source results through imports:** `alg:loop`, `alg:central`, `lem:lifting`, `alg:lift`, `prop:lift-correctness`.

**Specification file:** [specs/LoopAlgebras/Lifting.lean](Lifting.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:lifting](../../sources/quasilinear-loop-algebras/main.tex#L1395): [LiftingLemma](Lifting.lean#L116), [CentralLiftingLemma](Lifting.lean#L130), [SignedLiftingLemma](Lifting.lean#L100), [DigitRepresentativeUnique](Lifting.lean#L83), [BinaryIrreducibleMonic](Lifting.lean#L91).
- [prop:lift-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1463): [LiftedLoopMultiplication](Lifting.lean#L152), [LiftedCentralMultiplication](Lifting.lean#L173).
- [Algorithm alg:lift](../../sources/quasilinear-loop-algebras/main.tex#L1446): [LiftedLoopMultiplication](Lifting.lean#L152), [LiftedCentralMultiplication](Lifting.lean#L173).

Definitions and structures: [reduceDigits](Lifting.lean#L44), [IsDigitRepresentative](Lifting.lean#L49), [digitRepresentative](Lifting.lean#L56), [binaryLift](Lifting.lean#L62), [liftedProduct](Lifting.lean#L70).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [DigitRepresentativeUnique](Lifting.lean#L83), [BinaryIrreducibleMonic](Lifting.lean#L91), [SignedLiftingLemma](Lifting.lean#L100), [LiftingLemma](Lifting.lean#L116), [CentralLiftingLemma](Lifting.lean#L130), [LiftedLoopMultiplication](Lifting.lean#L152), [LiftedCentralMultiplication](Lifting.lean#L173).

Proof locations: [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean)

Direct project dependencies: [specs/CentralAlgorithm.lean](CentralAlgorithm.lean), [specs/Schedule.lean](Schedule.lean), [specs/UniformSchedules.lean](UniformSchedules.lean)

Direct dependents: [proofs/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/Lifting.lean](../../proofs/LoopAlgebras/Lifting.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [lem:lifting](../../sources/quasilinear-loop-algebras/main.tex#L1395): [LiftingLemma](Lifting.lean#L116), [CentralLiftingLemma](Lifting.lean#L130), [SignedLiftingLemma](Lifting.lean#L100), [DigitRepresentativeUnique](Lifting.lean#L83), [BinaryIrreducibleMonic](Lifting.lean#L91).
- [prop:lift-correctness](../../sources/quasilinear-loop-algebras/main.tex#L1463): [LiftedLoopMultiplication](Lifting.lean#L152), [LiftedCentralMultiplication](Lifting.lean#L173).
- [Algorithm alg:lift](../../sources/quasilinear-loop-algebras/main.tex#L1446): [LiftedLoopMultiplication](Lifting.lean#L152), [LiftedCentralMultiplication](Lifting.lean#L173).

Verifies **7** exact specification aliases: [BinaryIrreducibleMonic](Lifting.lean#L91), [DigitRepresentativeUnique](Lifting.lean#L83), [SignedLiftingLemma](Lifting.lean#L100), [LiftingLemma](Lifting.lean#L116), [CentralLiftingLemma](Lifting.lean#L130), [LiftedLoopMultiplication](Lifting.lean#L152), [LiftedCentralMultiplication](Lifting.lean#L173).

Direct project dependencies: [proofs/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean), [proofs/CentralProduct.lean](../../proofs/LoopAlgebras/CentralProduct.lean), [proofs/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean), [proofs/Main.lean](../../proofs/LoopAlgebras/Main.lean), [proofs/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean), [proofs/SignedLoop.lean](../../proofs/LoopAlgebras/SignedLoop.lean), [proofs/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [specs/Lifting.lean](Lifting.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-35"></a>
### 35. SmallRanks

**Purpose:** Small cases of the loop-algebra rank identity.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Remark `rem:loop-rank-small`. Over `ℝ`, `A_1(ℝ) ≅ ℂ` has multiplication tensor rank `3`, so Proposition `prop:loop-rank` gives `R_ℝ(ℝ[Q_1]) = 2 + 3 = 5`, and `R_ℝ(ℝ[Q_2]) = 4 + R_ℝ(A_2(ℝ))`. The remark's value `R_ℝ(ℍ) = 8` is quoted from Howell–Lafon and Lysikov and is not proved here.

**Supports source results through imports:** `prop:loop-rank`.

**Specification file:** [specs/LoopAlgebras/SmallRanks.lean](SmallRanks.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Remark 3.7: R_R(C) = 3, R_R(R[Q_1]) = 5 and R_R(R[Q_2]) = 4 + R_R(A_2(R))](../../sources/quasilinear-loop-algebras/main.tex#L794): [ComplexRealComplexity](SmallRanks.lean#L25), [SmallLoopRanks](SmallRanks.lean#L30).

Exact statement coverage: **2/2** aliases have proofs.

Statements: [ComplexRealComplexity](SmallRanks.lean#L25), [SmallLoopRanks](SmallRanks.lean#L30).

Proof locations: [proofs/SmallRanks.lean](../../proofs/LoopAlgebras/SmallRanks.lean)

Direct project dependencies: [specs/2609.11588/ClassicalMembers.lean](../2609.11588/ClassicalMembers.lean), [specs/BilinearComplexity.lean](BilinearComplexity.lean)

Direct dependents: [proofs/SmallRanks.lean](../../proofs/LoopAlgebras/SmallRanks.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/LoopAlgebras/SmallRanks.lean](../../proofs/LoopAlgebras/SmallRanks.lean).

Exact source witnesses in this file (each alias contributes the linked part of the source claim):

- [Remark 3.7: R_R(C) = 3, R_R(R[Q_1]) = 5 and R_R(R[Q_2]) = 4 + R_R(A_2(R))](../../sources/quasilinear-loop-algebras/main.tex#L794): [ComplexRealComplexity](SmallRanks.lean#L25), [SmallLoopRanks](SmallRanks.lean#L30).

Verifies **2** exact specification aliases: [ComplexRealComplexity](SmallRanks.lean#L25), [SmallLoopRanks](SmallRanks.lean#L30).

Direct project dependencies: [proofs/2609.11588/ClassicalMembers.lean](../../proofs/2609.11588/ClassicalMembers.lean), [proofs/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [specs/SmallRanks.lean](SmallRanks.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

## Maintaining this guide

Run `python3 scripts/review-guides` after changing modules, imports, source comments, or statements. Run `python3 scripts/review-guides --check` to check every guide without writing them. Every project Lean file must be rooted, indexed, and linked; all project imports must resolve. Run `scripts/check` for the separate Lean build and kernel-axiom audit.
