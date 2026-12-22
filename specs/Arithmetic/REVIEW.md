# Review guide: Shared arithmetic-program infrastructure

These files are shared by the multiplication papers and by their cited arithmetic lower-bound and comparison results. They are kept outside individual paper directories to give each definition and proof a single home.

## Reading this guide

Start with the statements in the entry points below. The numbered entries follow specification dependencies; the separate proof dependencies may cross this order. Read each specification's definitions, hypotheses, quantifier order, and source comments before its proof. Each proof declaration has an exact `Statements.*` specification; the proof file introduces no new definitions.

The compiled-type audit requires each proof to quantify exactly its specification's parameters and universes. Extra proof hypotheses and specializations are rejected. Intended field, dimension and finiteness assumptions are retained explicitly in aliases when their bodies would otherwise omit them.

Each entry documents the specification and proof separately, including every direct project import and every direct importer. Reverse links include both specification and proof users and the root import files. Mathlib imports remain visible in the linked Lean headers. ‘Supports’ follows transitive imports at file level; a public import can expose more declarations than a particular proof uses.

A statement with a conditional premise proves that implication. The presence of a proof does not remove its premises. Counts below describe exact specification aliases with proof declarations; `scripts/check` independently builds and kernel-checks all those declarations and audits their axioms.

The public declaration namespace remains `MachineProofs.Arithmetic`; filesystem directories identify the source paper. Dots in arXiv directory names are quoted in imports, for example `specs.«2610.26737».Main`. For a single-file build, pass its path to `scripts/lake build`.

## Entry points

- [Programs](#file-2)
- [Schedules](#file-3)
- [Frames](#file-5)
- [Bilinear](#file-10)
- [BilinearTensors](#file-14)
- [LinearMatrixTransposition](#file-66)
- [Cited mathematical results](#cited-mathematical-results)
- [fastCD paper guide](../fastCD/REVIEW.md)
- [BoundedCoefficients paper guide](../BoundedCoefficients/REVIEW.md)
- [2609.11588 paper guide](../2609.11588/REVIEW.md)
- [2610.26737 paper guide](../2610.26737/REVIEW.md)
- [LoopAlgebras paper guide](../LoopAlgebras/REVIEW.md)

## Cited mathematical results

The following named results and explicitly selected passages in cited literature have exact proved witnesses. The check reads each preserved PDF, verifies its recorded source hash, page locations and every linked specification and proof. Named-result maps check the complete named-result inventory; selected-passage maps check their declared passage boundaries and do not claim a complete paper inventory. The source-comparison notes state the mathematical scope that a human should review.

### [Addition requirements for matrix and transposed matrix products (TR86-17)](../../sources/literature/KKB1986/paper.pdf)

Explicit correspondence: [literature statement map](../../sources/literature/KKB1986/lean-coverage.json). All listed witnesses have proofs; ordinary source hypotheses remain in their statements.

| Cited result | Exact specifications and proofs | Scope |
| --- | --- | --- |
| [Lemma 1: Vertex values as weighted-path sums](../../sources/literature/KKB1986/paper.pdf#page=4) | [LinearGraphEvaluationPathFormula](LinearGraphEvaluation.lean#L69) ([proof](../../proofs/Arithmetic/LinearGraphEvaluation.lean#L77)); [LinearGraphPathValueEvaluation](LinearGraphEvaluation.lean#L58) ([proof](../../proofs/Arithmetic/LinearGraphEvaluation.lean#L32)); [LinearGraphEvaluationUnique](LinearGraphEvaluation.lean#L63) ([proof](../../proofs/Arithmetic/LinearGraphEvaluation.lean#L62)); [LinearPathLengthBound](LinearGraphPaths.lean#L82) ([proof](../../proofs/Arithmetic/LinearGraphPaths.lean#L79)) | The recursively evaluated form at every vertex has the weighted-path expansion, over arbitrary commutative rings. |
| [Lemma 2: Matrix entries as weighted-path sums](../../sources/literature/KKB1986/paper.pdf#page=5) | [LinearGraphEvaluationMatrix](LinearGraphEvaluation.lean#L77) ([proof](../../proofs/Arithmetic/LinearGraphEvaluation.lean#L82)); [LinearGraphInputPathCoefficient](LinearGraphEvaluation.lean#L50) ([proof](../../proofs/Arithmetic/LinearGraphEvaluation.lean#L25)) | The path matrix computes the output vector. Lean uses output rows and input columns; the printed index order is explained below. |
| [Theorem 1: Reversed graph computes the transposed matrix](../../sources/literature/KKB1986/paper.pdf#page=6) | [LinearGraphPathMatrixTranspose](LinearGraphPathSums.lean#L85) ([proof](../../proofs/Arithmetic/LinearGraphPathSums.lean#L47)); [LinearGraphTransposeEvaluation](LinearGraphEvaluation.lean#L90) ([proof](../../proofs/Arithmetic/LinearGraphEvaluation.lean#L95)); [LinearPathReverseWeight](LinearGraphPaths.lean#L66) ([proof](../../proofs/Arithmetic/LinearGraphPaths.lean#L43)); [LinearGraphTransposeAcyclic](LinearGraphCounts.lean#L70) ([proof](../../proofs/Arithmetic/LinearGraphCounts.lean#L18)); [LinearGraphTransposeAdditions](LinearGraphCounts.lean#L86) ([proof](../../proofs/Arithmetic/LinearGraphCounts.lean#L40)); [LinearGraphTransposeScalarProducts](LinearGraphCounts.lean#L92) ([proof](../../proofs/Arithmetic/LinearGraphCounts.lean#L47)) | Ordinary matrix transposition, path-weight preservation and the accompanying graph cost identities hold over arbitrary commutative rings. |
| [Theorem 2: Minimum-addition transposition identity over commutative rings](../../sources/literature/KKB1986/paper.pdf#page=7) | [KKBGraphTransposeMinimum](LinearMatrixTransposition.lean#L123) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L183)); [KKBGraphMinimumAttained](LinearMatrixTransposition.lean#L107) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L147)); [KKBGraphProgramExists](LinearMatrixTransposition.lean#L78) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L78)); [KKBGraphProgramTranspose](LinearMatrixTransposition.lean#L85) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L89)); [KKBDirectMatrixAcyclic](LinearMatrixTransposition.lean#L59) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L19)); [KKBDirectMatrixPathMatrix](LinearMatrixTransposition.lean#L64) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L32)); [KKBDirectMatrixEndpoints](LinearMatrixTransposition.lean#L69) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L46)); [KKBGraphMinimumEqTrace](LinearMatrixTransposition.lean#L115) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L153)); [KKBGraphProgramTrace](LinearMatrixTransposition.lean#L92) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L114)); [LinearMatrixProgramKKBGraph](LinearMatrixTransposition.lean#L98) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L124)); [LinearMatrixTransposeMinimum](LinearMatrixTransposition.lean#L142) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L166)); [LinearMatrixTransposeProgram](LinearMatrixTransposition.lean#L159) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L178)); [LinearMatrixMinimumDifference](LinearMatrixTransposition.lean#L150) ([proof](../../proofs/Arithmetic/LinearMatrixTransposition.lean#L173)) | The source graph minimum identity is proved over arbitrary commutative rings. A separate equality with real trace minima supplies the fastCD application. |

Source comparison:

**[Lemma 1](../../sources/literature/KKB1986/paper.pdf#page=4).**

- Definition 2 associates an independent input with each source vertex and evaluates every other vertex as the weighted sum of its predecessors. LinearGraphPathValueEvaluation and LinearGraphEvaluationUnique prove existence and uniqueness of that recursion.
- LinearGraphEvaluationPathFormula identifies the actual recursive values with the source-input path sum. A zero-edge path has weight one, exactly as in Definition 3.
- LinearPathLengthBound proves that every valid path in a finite acyclic graph has at most |V| vertices. The finite sum used in Lean therefore contains every source path. These path results retain the source’s arbitrary commutative-ring coefficients.

**[Lemma 2](../../sources/literature/KKB1986/paper.pdf#page=5).**

- Definition 4 fixes the associated matrix by M_A x_t = F_A. LinearGraphEvaluationMatrix proves this equality for the path matrix after enumerating actual source vertices by a bijection.
- The printed Lemma 2 displays β(i),γ(j) beside M_A(i,j). Lean explicitly places outputs in rows and inputs in columns: entry(o,i) sums paths from β(i) to γ(o). This follows Definition 4’s matrix-vector convention and records the printed index-order ambiguity.
- The coefficient formula holds over arbitrary commutative rings and also permits arbitrary selected output vertices. Enumerating the actual sinks gives the source instance.

**[Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6).**

- Reversing each vertex array exchanges the path endpoints, preserves validity in the reversed graph and preserves the product of labels by commutativity. The finite path-sum matrices are ordinary transposes.
- LinearGraphTransposeEvaluation links that path identity to actual recursive graph evaluation. Acyclicity is preserved, and the source input/output vertices exchange under reversal.
- Definition 6 and its second note give a(Aᵀ)=a(A)+s−t and ξ(Aᵀ)=ξ(A). The source’s ξ counts edges labeled by any scalar other than one, including −1; it differs from fastCD’s fine fixed-scalar convention. The minimum theorem concerns additions.

**[Theorem 2](../../sources/literature/KKB1986/paper.pdf#page=7).**

- The page image states μ(Mᵀx_s)=μ(Mx_t)+s−t for an s×t matrix with no zero rows or columns. KKBGraphTransposeMinimum has exactly that convention over the source’s arbitrary commutative coefficient ring. The equivalent difference form used in the real application is stated separately.
- KKBMatrixGraphProgram uses an arbitrary finite weighted acyclic graph, bijections onto its actual sources and sinks, the exact path matrix, and the literal count |E|−|V|+|Vᴵ|. Its minimum is taken over those actual graph algorithms.
- The direct two-layer graph realizes every matrix in the source domain, over any commutative ring. Nonzero rows and columns make its layers precisely the actual sinks and sources. KKBGraphProgramExists and KKBGraphMinimumAttained prove nonemptiness and attainment of the minimum.
- KKBGraphProgramTranspose reverses an actual graph and preserves its path matrix and exact addition-count change. Applying it to attained minima in both directions proves the full arbitrary-ring minimum identity without a field assumption.
- For real coefficients, every graph algorithm yields a semantic trace with the same additions, and every trace under the source hypotheses normalizes to a graph with no greater count. KKBGraphMinimumEqTrace proves equality of the two minima used in the fastCD application.
- The real trace bridge permits free real scaling, zero initialization, copies and reuse. Both source nonzero-row and nonzero-column assumptions remain explicit in its minimum comparison.

Reviewed PDF transcription notes:

- [Theorem 2](../../sources/literature/KKB1986/paper.pdf#page=7): The page image reads “Theorem 2”; the embedded OCR reads “Theorem i” and omits the displayed equation. The statement and sign were checked against the page image.
- [Theorem 3](../../sources/literature/KKB1986/paper.pdf#page=7): The page image labels the following Savage result “Theorem 3”; OCR reads “Theorem 9”.
- [Corollary 3](../../sources/literature/KKB1986/paper.pdf#page=8): The page image reads “Corollary 3”; OCR reads “Corollary 9”. This result is recorded in the additional-source inventory.

Other named results in this source:

These entries record the source's additional applications and their role in the current formalization. They are included in the checked PDF inventory.

| Source result | Current role and proof status |
| --- | --- |
| [Theorem 3](../../sources/literature/KKB1986/paper.pdf#page=7) | Additional source result on Savage’s bounds for matrix products with few distinct coefficients. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |
| [Corollary 1](../../sources/literature/KKB1986/paper.pdf#page=7) | Additional source result on the coefficient-set bounds obtained by transposition. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |
| [Corollary 2](../../sources/literature/KKB1986/paper.pdf#page=8) | Additional source result on the application to Boolean matrix products. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |
| [Corollary 3](../../sources/literature/KKB1986/paper.pdf#page=8) | Additional source result on the minimum for a one-row matrix with nonzero coefficients. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |
| [Corollary 4](../../sources/literature/KKB1986/paper.pdf#page=9) | Additional source result on the lower bound for two-row matrices with independent columns. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |
| [Corollary 5](../../sources/literature/KKB1986/paper.pdf#page=9) | Additional source result on the two-row lower bound using column equivalence classes. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |
| [Theorem 4](../../sources/literature/KKB1986/paper.pdf#page=10) | Additional source result on the application to transposed systems of bilinear forms. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |
| [Theorem 5](../../sources/literature/KKB1986/paper.pdf#page=11) | Additional source result on conversion from an elementary bilinear algorithm to a matrix-vector algorithm. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |
| [Theorem 6](../../sources/literature/KKB1986/paper.pdf#page=11) | Additional source result on the converse conversion to an elementary bilinear algorithm. No separate Lean proof is mapped here; it is not a theorem input to the present transposition formalization. |

Remaining literature coverage:

- Lemmas 1–2 and Theorems 1–2 have source comparisons and proofs over arbitrary commutative rings, including the source graph minimum. The real graph/trace minimum correspondence is also proved for the fastCD application. The nine additional application results remain outside the mapped proof claims.
- The nine other named application results are classified in the PDF inventory with no proof claim. The present source map does not assert a formalization of every result in the KKB paper.


## Source-result map

Source references are given per module below. Arithmetic semantics and counted schedules support both multiplication papers. The linear graph and transposition files additionally formalize the cited KKB1986 and FastCD2026 lower-bound arguments.

## Complete file inventory

This inventory covers all 133 Lean files in this paper or infrastructure directory (67 specifications and 66 proof files).

| Entry | Purpose | Exact statement coverage |
| --- | --- | --- |
| [1. FiniteSupportFibers](#file-1) | Grouping a finite-support sum by fibers | 1/1 |
| [2. Programs](#file-2) | Arithmetic programs with explicit coefficient storage | Definitions |
| [3. Schedules](#file-3) | Executing and placing arithmetic schedules | 14/14 |
| [4. Tabulation](#file-4) | Elementary array schedules | 12/12 |
| [5. Frames](#file-5) | Compiling finite register frames into complete programs | 11/11 |
| [6. Calls](#file-6) | Calling a verified program inside another register schedule | 8/8 |
| [7. Reduction](#file-7) | Accumulation and weighted bilinear contractions | 11/11 |
| [8. Matrices](#file-8) | Fixed matrix evaluation with reused temporary storage | 9/9 |
| [9. Separation](#file-9) | Separated products through sequential calls and linear preparation | 9/9 |
| [10. Bilinear](#file-10) | Extracting a bilinear decomposition from actual program execution | 15/15 |
| [11. Counts](#file-11) | Separate arithmetic counters for the optimized evaluation | 9/9 |
| [12. SparseMatrices](#file-12) | Linear-size evaluation of sparse fixed linear maps | 11/11 |
| [13. BilinearOperations](#file-13) | Collecting and transporting bilinear decompositions | 4/4 |
| [14. BilinearTensors](#file-14) | Bilinear complexity and the actual multiplication tensor | 14/14 |
| [15. CoefficientExtension](#file-15) | Ordered coefficient extension of separated scalar programs | 7/7 |
| [16. FineCounts](#file-16) | The source benchmark's fine arithmetic convention | 13/13 |
| [17. LinearCounts](#file-17) | Exact linear-arithmetic counts through the array compiler | 6/6 |
| [18. Products](#file-18) | Separated coordinate products followed by a counted reconstruction | 9/9 |
| [19. BatchedCalls](#file-19) | Reusing one child frame for a finite family of calls | 10/10 |
| [20. ComplexPorts](#file-20) | Bilinear extraction through actual real complex-coordinate ports | 4/4 |
| [21. EfficientMatrices](#file-21) | Fixed linear forms with the source's exact arithmetic counts | 12/12 |
| [22. FineTabulation](#file-22) | Value-aware costs of actual elementary array programs | 1/1 |
| [23. LinearGraphCounts](#file-23) | The transposition paper's weighted graphs and exact counts | 6/6 |
| [24. NewForms](#file-24) | New linear forms up to free fixed scaling | 6/6 |
| [25. ReadArrays](#file-25) | Array stages reading previously computed registers | 7/7 |
| [26. RowPrograms](#file-26) | Scalar expansion of coefficient-valued instruction schedules | 7/7 |
| [27. CoordinateForms](#file-27) | Distinct required coordinate sums and differences | 4/4 |
| [28. LinearGraphPaths](#file-28) | Weighted path reversal in the transposition argument | 8/8 |
| [29. Ports](#file-29) | Free fixed selection of program input and output coordinates | 4/4 |
| [30. RowSeparation](#file-30) | Separated products of the expanded row program | 3/3 |
| [31. StagedArrays](#file-31) | Executed row schedules in dependency order | 4/4 |
| [32. Composition](#file-32) | Composition of actual complete arithmetic programs | 6/6 |
| [33. CoordinateFormPrograms](#file-33) | Attaining the required sum and sum/difference costs | 4/4 |
| [34. LinearFormPrograms](#file-34) | Addition lower bounds for linear straight-line programs | 4/4 |
| [35. LinearGraphPathSums](#file-35) | Finite weighted path sums and matrix transposition | 4/4 |
| [36. FineFrames](#file-36) | Fine counts through actual program assembly and composition | 3/3 |
| [37. FusionOutputMatrix](#file-37) | The independent-product fusion output matrix and its transpose | 4/4 |
| [38. Joins](#file-38) | Two actual computations sharing the original read-only inputs | 5/5 |
| [39. LinearFormCombinations](#file-39) | Implementing the graph's weighted predecessor sums | 3/3 |
| [40. LinearGraphPathAppend](#file-40) | Splitting a graph path at its final edge | 8/8 |
| [41. FinePools](#file-41) | Fine accounting for free pools and reused batches | 7/7 |
| [42. FusionOutputEvaluation](#file-42) | Forward evaluation of the independent fusion matrix | 1/1 |
| [43. LinearGraphPathRecurrence](#file-43) | The last-edge recurrence for weighted path sums | 6/6 |
| [44. ProductResources](#file-44) | Exact linear and fine counts for selected products | 4/4 |
| [45. ComplexFusion](#file-45) | Actual linear stages of three-real-product complex fusion | 9/9 |
| [46. CopySums](#file-46) | Nonempty sums initialized by copying their first term | 7/7 |
| [47. FineJoins](#file-47) | Fine counts for the actual shared-input two-call compiler | 1/1 |
| [48. FinePorts](#file-48) | Fine counts under actual fixed coordinate selection | 1/1 |
| [49. LinearGraphEvaluation](#file-49) | Recursive evaluation and the associated matrix | 7/7 |
| [50. LinearGraphVertexCounts](#file-50) | Vertex costs and an evaluation order | 7/7 |
| [51. LinearGraphFormPrograms](#file-51) | Executing an acyclic weighted graph as a linear program | 5/5 |
| [52. LinearGraphRestriction](#file-52) | Pruning a predecessor-closed part of a linear algorithm | 7/7 |
| [53. FusionGraphLowerBound](#file-53) | The fusion output lower bound for weighted graph algorithms | 1/1 |
| [54. LinearGraphRestrictionEvaluation](#file-54) | Pruning preserves the computed forms | 5/5 |
| [55. LinearMatrixPrograms](#file-55) | Minimum addition counts of actual linear matrix programs | 4/4 |
| [56. FusionTransposePrograms](#file-56) | Attaining the transposed fusion addition bound | 3/3 |
| [57. LinearGraphMatrixPrograms](#file-57) | Actual matrix traces and transposed graph counts | 4/4 |
| [58. LinearGraphOutputPruning](#file-58) | Keeping exactly the requested output vertices | 6/6 |
| [59. LinearGraphLeafCopies](#file-59) | Free copies as fresh output leaves | 10/10 |
| [60. LinearGraphOutputNormalization](#file-60) | Normalizing a graph's requested output vector | 5/5 |
| [61. LinearGraphSink](#file-61) | Adjoining one computed vertex to a linear algorithm | 10/10 |
| [62. LinearGraphInstructionWeights](#file-62) | Unary and binary instruction edges | 7/7 |
| [63. LinearFormGraphs](#file-63) | Graph representations of available linear forms | 4/4 |
| [64. LinearFormGraphSteps](#file-64) | Converting each trace instruction to a graph | 4/4 |
| [65. LinearTraceGraphs](#file-65) | Every linear trace has a graph with no larger addition count | 5/5 |
| [66. LinearMatrixTransposition](#file-66) | Source graph minima, real trace minima and matrix transposition | 14/14 |
| [67. FusionAdditionMinimum](#file-67) | Exact unrestricted fusion output addition count | 2/2 |

<a id="file-1"></a>
### 1. FiniteSupportFibers

**Purpose:** Grouping a finite-support sum by fibers.

Source: [sources/2610.26737/main.tex](../../sources/2610.26737/main.tex), Section 2.1, the height-normalization argument grouping extension places above each base place. Only finitely many local terms are nonzero. This elementary finite-sum identity records the regrouping without choosing any enumeration of the ambient place sets.

**Specification file:** [specs/Arithmetic/FiniteSupportFibers.lean](FiniteSupportFibers.lean).

Exact statement coverage: **1/1** aliases have proofs.

Statements: [FiniteSupportFiberSum](FiniteSupportFibers.lean#L25).

Proof locations: [proofs/FiniteSupportFibers.lean](../../proofs/Arithmetic/FiniteSupportFibers.lean)

Direct project dependencies: None.

Direct dependents: [proofs/FiniteSupportFibers.lean](../../proofs/Arithmetic/FiniteSupportFibers.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FiniteSupportFibers.lean](../../proofs/Arithmetic/FiniteSupportFibers.lean).

Verifies **1** exact specification aliases: [FiniteSupportFiberSum](FiniteSupportFibers.lean#L25).

Direct project dependencies: [specs/FiniteSupportFibers.lean](FiniteSupportFibers.lean)

Direct dependents: [proofs/2610.26737/FiniteHeightExtension.lean](../../proofs/2610.26737/FiniteHeightExtension.lean), [proofs.lean](../../proofs.lean)

<a id="file-2"></a>
### 2. Programs

**Purpose:** Arithmetic programs with explicit coefficient storage.

This is the evaluation model for the arithmetic and auxiliary-storage claims in Section 4 of [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex) and Theorem A of [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex).

A program has read-only input registers, designated output registers, a fixed number of reusable workspace registers, and a shared pool of fixed coefficients. Each register and each pool entry holds one base-ring coefficient. Assignment updates one register. The abstract machine state retains its current value. Auxiliary storage counts both the workspace and the fixed-coefficient pool, including precomputed shared data. Instructions refer to pool entries by index, so repeated uses share the same stored coefficient. The program and pool are fixed before the input is supplied, matching the papers' precomputation convention.

Addition, subtraction, variable multiplication, and multiplication by a fixed scalar each cost one ring operation. Copying and loading a fixed constant cost no ring arithmetic. They still use the same finite register space. The definition of separated products below separately checks the bilinearity requirement on variable multiplications.

**Specification file:** [specs/Arithmetic/Programs.lean](Programs.lean).

Definitions and structures: [Instruction](Programs.lean#L45), [Instruction](Programs.lean#L54), [Instruction](Programs.lean#L60), [Instruction](Programs.lean#L66), [Program](Programs.lean#L81), [Program](Programs.lean#L89), [Program](Programs.lean#L93), [Program](Programs.lean#L97), [Program](Programs.lean#L103), [Program](Programs.lean#L110), [Program](Programs.lean#L116), [Program](Programs.lean#L126).

Direct project dependencies: None.

Direct dependents: [specs/2609.11588/Main.lean](../2609.11588/Main.lean), [specs/Schedules.lean](Schedules.lean), [specs/LoopAlgebras/Main.lean](../LoopAlgebras/Main.lean)

<a id="file-3"></a>
### 3. Schedules

**Purpose:** Executing and placing arithmetic schedules.

These are implementation lemmas for the evaluation schedules in [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 4 (in particular the depth-first workspace argument in Proposition `prop:workspace`), and the sequential evaluation in [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Proposition `prop:loop-correctness`.

A child schedule may read operands from a parent's input registers or from previously computed temporary arrays. Its writable registers must occupy distinct parent registers, disjoint from those operand locations. Relabeling only changes register and constant-pool indices; it performs no additional arithmetic. The statements below prove both execution compatibility and preservation of registers outside the child's frame.

**Specification file:** [specs/Arithmetic/Schedules.lean](Schedules.lean).

Definitions and structures: [placeAddresses](Schedules.lean#L32), [SafePlacement](Schedules.lean#L39), [Instruction](Schedules.lean#L45), [Schedule](Schedules.lean#L58), [Schedule](Schedules.lean#L62), [Schedule](Schedules.lean#L68), [Schedule](Schedules.lean#L72), [Schedule](Schedules.lean#L80).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [PlacedUpdate](Schedules.lean#L93), [PlacedStep](Schedules.lean#L103), [PlacedExecution](Schedules.lean#L116), [PlacedStepOutside](Schedules.lean#L129), [PlacedExecutionOutside](Schedules.lean#L140), [ExecuteAppend](Schedules.lean#L151), [ExecuteInput](Schedules.lean#L158), [ProgramPrefixInput](Schedules.lean#L166), [PlacedInstructionCounts](Schedules.lean#L172), [PlacedScheduleCounts](Schedules.lean#L181), [ScheduleAppendCounts](Schedules.lean#L191), [ScheduleZeroProductsNoMultiply](Schedules.lean#L200), [ScheduleZeroProductsSeparated](Schedules.lean#L206), [ProgramZeroProductsSeparated](Schedules.lean#L212).

Proof locations: [proofs/Schedules.lean](../../proofs/Arithmetic/Schedules.lean)

Direct project dependencies: [specs/Programs.lean](Programs.lean)

Direct dependents: [proofs/Schedules.lean](../../proofs/Arithmetic/Schedules.lean), [specs/Tabulation.lean](Tabulation.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Schedules.lean](../../proofs/Arithmetic/Schedules.lean).

Verifies **14** exact specification aliases: [PlacedUpdate](Schedules.lean#L93), [PlacedStep](Schedules.lean#L103), [PlacedExecution](Schedules.lean#L116), [PlacedStepOutside](Schedules.lean#L129), [PlacedExecutionOutside](Schedules.lean#L140), [ExecuteAppend](Schedules.lean#L151), [ExecuteInput](Schedules.lean#L158), [ProgramPrefixInput](Schedules.lean#L166), [PlacedInstructionCounts](Schedules.lean#L172), [PlacedScheduleCounts](Schedules.lean#L181), [ScheduleAppendCounts](Schedules.lean#L191), [ScheduleZeroProductsNoMultiply](Schedules.lean#L200), [ScheduleZeroProductsSeparated](Schedules.lean#L206), [ProgramZeroProductsSeparated](Schedules.lean#L212).

Direct project dependencies: [specs/Schedules.lean](Schedules.lean)

Direct dependents: [proofs/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean), [proofs/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs.lean](../../proofs.lean)

<a id="file-4"></a>
### 4. Tabulation

**Purpose:** Elementary array schedules.

Implementation of the coordinatewise additions, subtractions, scalar multiplications, products, copies, and constants used in [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication` and the work-per-call counts of Section 4, and in the butterfly transforms of [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Algorithm `alg:loop`.

Each row reads its operands from input ports and writes one output. The correctness statement allows any initial writable state, which is needed when a recursive schedule reuses memory. The generated programs have no temporary registers and store fixed data only in the shared pool.

**Specification file:** [specs/Arithmetic/Tabulation.lean](Tabulation.lean).

Definitions and structures: [InputOperation](Tabulation.lean#L32), [InputOperation](Tabulation.lean#L41), [InputOperation](Tabulation.lean#L52), [InputOperation](Tabulation.lean#L62), [InputOperation](Tabulation.lean#L67), [tabulateSchedule](Tabulation.lean#L74), [placedArray](Tabulation.lean#L80), [tabulateProgram](Tabulation.lean#L88), [pointwiseAddProgram](Tabulation.lean#L97), [pointwiseSubtractProgram](Tabulation.lean#L102), [pointwiseMultiplyProgram](Tabulation.lean#L108).

Exact statement coverage: **12/12** aliases have proofs.

Statements: [InputOperationStep](Tabulation.lean#L116), [InputOperationCounts](Tabulation.lean#L123), [InputOperationCostBound](Tabulation.lean#L128), [TabulatedExecution](Tabulation.lean#L134), [TabulatedCounts](Tabulation.lean#L145), [PlacedArrayExecution](Tabulation.lean#L154), [PlacedArrayOutside](Tabulation.lean#L165), [PlacedArrayCounts](Tabulation.lean#L175), [TabulateProgramCorrect](Tabulation.lean#L185), [TabulateProgramCounts](Tabulation.lean#L192), [TabulateProgramSeparated](Tabulation.lean#L201), [PointwisePrograms](Tabulation.lean#L210).

Proof locations: [proofs/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean)

Direct project dependencies: [specs/Schedules.lean](Schedules.lean)

Direct dependents: [proofs/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean), [specs/CoordinateFormPrograms.lean](CoordinateFormPrograms.lean), [specs/FineTabulation.lean](FineTabulation.lean), [specs/Frames.lean](Frames.lean), [specs/RowPrograms.lean](RowPrograms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean).

Verifies **12** exact specification aliases: [InputOperationStep](Tabulation.lean#L116), [InputOperationCounts](Tabulation.lean#L123), [InputOperationCostBound](Tabulation.lean#L128), [TabulatedExecution](Tabulation.lean#L134), [TabulatedCounts](Tabulation.lean#L145), [PlacedArrayExecution](Tabulation.lean#L154), [PlacedArrayOutside](Tabulation.lean#L165), [PlacedArrayCounts](Tabulation.lean#L175), [TabulateProgramCorrect](Tabulation.lean#L185), [TabulateProgramCounts](Tabulation.lean#L192), [TabulateProgramSeparated](Tabulation.lean#L201), [PointwisePrograms](Tabulation.lean#L210).

Direct project dependencies: [proofs/Schedules.lean](../../proofs/Arithmetic/Schedules.lean), [specs/Tabulation.lean](Tabulation.lean)

Direct dependents: [proofs/CoordinateFormPrograms.lean](../../proofs/Arithmetic/CoordinateFormPrograms.lean), [proofs/Frames.lean](../../proofs/Arithmetic/Frames.lean), [proofs/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean), [proofs/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs.lean](../../proofs.lean)

<a id="file-5"></a>
### 5. Frames

**Purpose:** Compiling finite register frames into complete programs.

Internal implementation of the sequential workspace evaluation in [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Proposition `prop:workspace`, and [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Proposition `prop:loop-correctness`.

A schedule can use a finite type of symbolic register names while it is being constructed. The compiler below enumerates those names into the program's physical workspace and likewise enumerates a shared constant pool. It finishes by copying the selected results into the designated output array. These copies perform no ring arithmetic. Every temporary register and pool entry is counted in auxiliary storage.

**Specification file:** [specs/Arithmetic/Frames.lean](Frames.lean).

Definitions and structures: [frameAddresses](Frames.lean#L31), [placeFrameCode](Frames.lean#L36), [copyFrameOutputs](Frames.lean#L44), [assembleProgram](Frames.lean#L55).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [FramePlacement](Frames.lean#L67), [OutputPlacement](Frames.lean#L74), [FrameInitialState](Frames.lean#L81), [FrameExecution](Frames.lean#L89), [CopyFrameOutputsExecution](Frames.lean#L100), [FrameCounts](Frames.lean#L112), [AssembleProgramCorrect](Frames.lean#L125), [AssembleProgramCounts](Frames.lean#L136), [AssembleProgramPrefix](Frames.lean#L149), [CopyFrameOutputsNoMultiply](Frames.lean#L161), [AssembleProgramSeparated](Frames.lean#L171).

Proof locations: [proofs/Frames.lean](../../proofs/Arithmetic/Frames.lean)

Direct project dependencies: [specs/Tabulation.lean](Tabulation.lean)

Direct dependents: [proofs/Frames.lean](../../proofs/Arithmetic/Frames.lean), [specs/Calls.lean](Calls.lean), [specs/Reduction.lean](Reduction.lean), [specs/LoopAlgebras/HadamardSchedule.lean](../LoopAlgebras/HadamardSchedule.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Frames.lean](../../proofs/Arithmetic/Frames.lean).

Verifies **11** exact specification aliases: [FramePlacement](Frames.lean#L67), [OutputPlacement](Frames.lean#L74), [FrameInitialState](Frames.lean#L81), [FrameExecution](Frames.lean#L89), [CopyFrameOutputsExecution](Frames.lean#L100), [FrameCounts](Frames.lean#L112), [AssembleProgramCorrect](Frames.lean#L125), [AssembleProgramCounts](Frames.lean#L136), [AssembleProgramPrefix](Frames.lean#L149), [CopyFrameOutputsNoMultiply](Frames.lean#L161), [AssembleProgramSeparated](Frames.lean#L171).

Direct project dependencies: [proofs/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean), [specs/Frames.lean](Frames.lean)

Direct dependents: [proofs/Calls.lean](../../proofs/Arithmetic/Calls.lean), [proofs/Reduction.lean](../../proofs/Arithmetic/Reduction.lean), [proofs/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/LoopAlgebras/HadamardSchedule.lean](../../proofs/LoopAlgebras/HadamardSchedule.lean), [proofs.lean](../../proofs.lean)

<a id="file-6"></a>
### 6. Calls

**Purpose:** Calling a verified program inside another register schedule.

Implementation of subroutine composition used in [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Algorithm `alg:loop` and Proposition `prop:loop-correctness`, and in the coefficient arithmetic of [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 4.

A complete program is specified with zero initial writable registers. A call first initializes its entire writable frame, then executes its actual instructions. It therefore works in reused storage with arbitrary old values. The extended constant pool contains one shared zero in addition to the original constants. Initialization is assignment, with no ring operations under the arithmetic model of `Programs.lean`.

**Specification file:** [specs/Arithmetic/Calls.lean](Calls.lean).

Definitions and structures: [Program](Calls.lean#L33), [Program](Calls.lean#L38), [Program](Calls.lean#L44), [Program](Calls.lean#L49).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [ProgramInitialization](Calls.lean#L57), [ProgramCallBodyExecution](Calls.lean#L64), [ProgramCallCorrect](Calls.lean#L73), [ProgramInitializationCounts](Calls.lean#L80), [ProgramCallCounts](Calls.lean#L86), [ProgramCallBodyPrefix](Calls.lean#L93), [ProgramCallPrefix](Calls.lean#L102), [ProgramInitializationNoMultiply](Calls.lean#L109).

Proof locations: [proofs/Calls.lean](../../proofs/Arithmetic/Calls.lean)

Direct project dependencies: [specs/Frames.lean](Frames.lean)

Direct dependents: [proofs/Calls.lean](../../proofs/Arithmetic/Calls.lean), [specs/2609.11588/ProductProgram.lean](../2609.11588/ProductProgram.lean), [specs/Products.lean](Products.lean), [specs/Separation.lean](Separation.lean), [specs/LoopAlgebras/Schedule.lean](../LoopAlgebras/Schedule.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Calls.lean](../../proofs/Arithmetic/Calls.lean).

Verifies **8** exact specification aliases: [ProgramInitialization](Calls.lean#L57), [ProgramCallBodyExecution](Calls.lean#L64), [ProgramCallCorrect](Calls.lean#L73), [ProgramInitializationCounts](Calls.lean#L80), [ProgramCallCounts](Calls.lean#L86), [ProgramCallBodyPrefix](Calls.lean#L93), [ProgramCallPrefix](Calls.lean#L102), [ProgramInitializationNoMultiply](Calls.lean#L109).

Direct project dependencies: [proofs/Frames.lean](../../proofs/Arithmetic/Frames.lean), [specs/Calls.lean](Calls.lean)

Direct dependents: [proofs/2609.11588/ProductProgram.lean](../../proofs/2609.11588/ProductProgram.lean), [proofs/Products.lean](../../proofs/Arithmetic/Products.lean), [proofs/Separation.lean](../../proofs/Arithmetic/Separation.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/LoopAlgebras/Schedule.lean](../../proofs/LoopAlgebras/Schedule.lean), [proofs.lean](../../proofs.lean)

<a id="file-7"></a>
### 7. Reduction

**Purpose:** Accumulation and weighted bilinear contractions.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:nonrecursive-map`, the weighted pairings in Algorithm `alg:multiplication`, and the nonrecursive work estimates in Theorem `thm:arithmetic`.

The list reduction below is a concrete sequential sum, with a single accumulator distinct from all terms. The weighted dot-product program computes each variable product once, scales it by its fixed weight, then sums the weighted terms. Its instruction counts and storage are part of its specification, not inferred from the mathematical formula.

**Specification file:** [specs/Arithmetic/Reduction.lean](Reduction.lean).

Definitions and structures: [accumulate](Reduction.lean#L31), [DotRegisters](Reduction.lean#L36), [dotResult](Reduction.lean#L39), [dotProductRegister](Reduction.lean#L42), [dotWeightedRegister](Reduction.lean#L45), [dotProducts](Reduction.lean#L48), [dotWeight](Reduction.lean#L54), [dotSchedule](Reduction.lean#L62), [dotConstants](Reduction.lean#L68), [weightedDotProgram](Reduction.lean#L73).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [AccumulateOutside](Reduction.lean#L81), [AccumulateCorrect](Reduction.lean#L90), [AccumulateCounts](Reduction.lean#L99), [DotProductsCorrect](Reduction.lean#L105), [DotWeightCorrect](Reduction.lean#L111), [DotPhaseCounts](Reduction.lean#L117), [DotScheduleCounts](Reduction.lean#L125), [DotMultiplyOperands](Reduction.lean#L130), [DotScheduleSeparated](Reduction.lean#L137), [DotScheduleCorrect](Reduction.lean#L141), [WeightedDotProgramCorrect](Reduction.lean#L148).

Proof locations: [proofs/Reduction.lean](../../proofs/Arithmetic/Reduction.lean)

Direct project dependencies: [specs/Frames.lean](Frames.lean)

Direct dependents: [proofs/Reduction.lean](../../proofs/Arithmetic/Reduction.lean), [specs/2609.11588/PairingSchedule.lean](../2609.11588/PairingSchedule.lean), [specs/LinearCounts.lean](LinearCounts.lean), [specs/Matrices.lean](Matrices.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Reduction.lean](../../proofs/Arithmetic/Reduction.lean).

Verifies **11** exact specification aliases: [AccumulateOutside](Reduction.lean#L81), [AccumulateCorrect](Reduction.lean#L90), [AccumulateCounts](Reduction.lean#L99), [DotProductsCorrect](Reduction.lean#L105), [DotWeightCorrect](Reduction.lean#L111), [DotPhaseCounts](Reduction.lean#L117), [DotScheduleCounts](Reduction.lean#L125), [DotMultiplyOperands](Reduction.lean#L130), [DotScheduleSeparated](Reduction.lean#L137), [DotScheduleCorrect](Reduction.lean#L141), [WeightedDotProgramCorrect](Reduction.lean#L148).

Direct project dependencies: [proofs/Frames.lean](../../proofs/Arithmetic/Frames.lean), [specs/Reduction.lean](Reduction.lean)

Direct dependents: [proofs/2609.11588/PairingSchedule.lean](../../proofs/2609.11588/PairingSchedule.lean), [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/Matrices.lean](../../proofs/Arithmetic/Matrices.lean), [proofs.lean](../../proofs.lean)

<a id="file-8"></a>
### 8. Matrices

**Purpose:** Fixed matrix evaluation with reused temporary storage.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), "Arithmetic in S" and the input forms and output reconstruction in the proof of Theorem `thm:arithmetic`. All these steps are fixed linear maps between finite coordinate arrays.

One row scales the original input into a reusable term buffer, clears its output coefficient, and sums those terms. Rows execute sequentially and share that buffer. The matrix entries and one zero are the entire constant pool. Both the buffer and every symbolic output cell are included in the compiled auxiliary-storage count.

**Specification file:** [specs/Arithmetic/Matrices.lean](Matrices.lean).

Definitions and structures: [MatrixRegisters](Matrices.lean#L29), [matrixConstants](Matrices.lean#L32), [matrixScale](Matrices.lean#L37), [matrixRow](Matrices.lean#L43), [matrixRows](Matrices.lean#L49), [matrixProgram](Matrices.lean#L54).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [MatrixScaleCorrect](Matrices.lean#L63), [MatrixScalePreservesOutput](Matrices.lean#L70), [MatrixRowCorrect](Matrices.lean#L76), [MatrixRowPreservesOther](Matrices.lean#L84), [MatrixRowCounts](Matrices.lean#L91), [MatrixRowsCorrect](Matrices.lean#L97), [MatrixRowsCounts](Matrices.lean#L104), [MatrixProgramCorrect](Matrices.lean#L111), [MatrixProgramSeparated](Matrices.lean#L121).

Proof locations: [proofs/Matrices.lean](../../proofs/Arithmetic/Matrices.lean)

Direct project dependencies: [specs/Reduction.lean](Reduction.lean)

Direct dependents: [proofs/Matrices.lean](../../proofs/Arithmetic/Matrices.lean), [specs/2609.11588/CoordinatePrograms.lean](../2609.11588/CoordinatePrograms.lean), [specs/EfficientMatrices.lean](EfficientMatrices.lean), [specs/SparseMatrices.lean](SparseMatrices.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Matrices.lean](../../proofs/Arithmetic/Matrices.lean).

Verifies **9** exact specification aliases: [MatrixScaleCorrect](Matrices.lean#L63), [MatrixScalePreservesOutput](Matrices.lean#L70), [MatrixRowCorrect](Matrices.lean#L76), [MatrixRowPreservesOther](Matrices.lean#L84), [MatrixRowCounts](Matrices.lean#L91), [MatrixRowsCorrect](Matrices.lean#L97), [MatrixRowsCounts](Matrices.lean#L104), [MatrixProgramCorrect](Matrices.lean#L111), [MatrixProgramSeparated](Matrices.lean#L121).

Direct project dependencies: [proofs/Reduction.lean](../../proofs/Arithmetic/Reduction.lean), [specs/Matrices.lean](Matrices.lean)

Direct dependents: [proofs/2609.11588/CoordinatePrograms.lean](../../proofs/2609.11588/CoordinatePrograms.lean), [proofs/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean), [proofs/SparseMatrices.lean](../../proofs/Arithmetic/SparseMatrices.lean), [proofs.lean](../../proofs.lean)

<a id="file-9"></a>
### 9. Separation

**Purpose:** Separated products through sequential calls and linear preparation.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Theorem `thm:intro-main`, the two-call recursion in Algorithm `alg:multiplication`, and the bilinearity argument in Section 4.

An intermediate frame may contain saved bilinear results. Separation is therefore tracked from an arbitrary family of current states, parameterized by the original two operands. A child call initializes its writable frame and reads fixed linear transformations of those original operands. Its multiplication forms compose with those linear maps, so workspace reuse preserves separation at every actual prefix.

**Specification file:** [specs/Arithmetic/Separation.lean](Separation.lean).

Definitions and structures: [Schedule](Separation.lean#L32), [Program](Separation.lean#L43).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [SeparatedFromZero](Separation.lean#L53), [SeparatedFromNoProducts](Separation.lean#L62), [SeparatedFromAppend](Separation.lean#L70), [PlacedSeparatedFrom](Separation.lean#L80), [ProgramCallSeparatedFrom](Separation.lean#L93), [PlacedProgramCallCorrect](Separation.lean#L103), [PlacedProgramCallOutside](Separation.lean#L114), [PlacedProgramCallCounts](Separation.lean#L122), [PlacedProgramCallSeparatedFrom](Separation.lean#L132).

Proof locations: [proofs/Separation.lean](../../proofs/Arithmetic/Separation.lean)

Direct project dependencies: [specs/Calls.lean](Calls.lean)

Direct dependents: [proofs/Separation.lean](../../proofs/Arithmetic/Separation.lean), [specs/2609.11588/KernelStep.lean](../2609.11588/KernelStep.lean), [specs/Bilinear.lean](Bilinear.lean), [specs/Counts.lean](Counts.lean), [specs/RowSeparation.lean](RowSeparation.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Separation.lean](../../proofs/Arithmetic/Separation.lean).

Verifies **9** exact specification aliases: [SeparatedFromZero](Separation.lean#L53), [SeparatedFromNoProducts](Separation.lean#L62), [SeparatedFromAppend](Separation.lean#L70), [PlacedSeparatedFrom](Separation.lean#L80), [ProgramCallSeparatedFrom](Separation.lean#L93), [PlacedProgramCallCorrect](Separation.lean#L103), [PlacedProgramCallOutside](Separation.lean#L114), [PlacedProgramCallCounts](Separation.lean#L122), [PlacedProgramCallSeparatedFrom](Separation.lean#L132).

Direct project dependencies: [proofs/Calls.lean](../../proofs/Arithmetic/Calls.lean), [specs/Separation.lean](Separation.lean)

Direct dependents: [proofs/2609.11588/KernelStep.lean](../../proofs/2609.11588/KernelStep.lean), [proofs/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [proofs/Counts.lean](../../proofs/Arithmetic/Counts.lean), [proofs/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean), [proofs/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs.lean](../../proofs.lean)

<a id="file-10"></a>
### 10. Bilinear

**Purpose:** Extracting a bilinear decomposition from actual program execution.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), proof of Corollary `thm:rank`, especially items (1)--(3) and the normal form `C(Ax⊙By)`. Separation already verifies items (1) and (2) at every actual multiplication. The statements here verify item (3), including programs that load constants or retain linear terms: the mixed difference `g(x,y)-g(x,0)-g(0,y)+g(0,0)` removes those terms. For a bilinear output it is the output itself. Only multiplication instructions contribute generators, so the resulting decomposition uses exactly the number counted by `Program.variableProducts`.

**Specification file:** [specs/Arithmetic/Bilinear.lean](Bilinear.lean).

Definitions and structures: [PairFunction](Bilinear.lean#L32), [pairedInput](Bilinear.lean#L35), [mixedDifference](Bilinear.lean#L39), [Program](Bilinear.lean#L43), [Instruction](Bilinear.lean#L50), [Program](Bilinear.lean#L57), [Program](Bilinear.lean#L61), [Program](Bilinear.lean#L67), [Instruction](Bilinear.lean#L74), [HasBilinearRankAtMost](Bilinear.lean#L87), [HasBilinearNormalForm](Bilinear.lean#L95).

Exact statement coverage: **15/15** aliases have proofs.

Statements: [MixedDifferenceLinear](Bilinear.lean#L105), [MixedDifferenceConstant](Bilinear.lean#L111), [MixedDifferenceSingleInput](Bilinear.lean#L116), [MixedDifferenceProduct](Bilinear.lean#L122), [MixedDifferenceInstructionStep](Bilinear.lean#L127), [LinearizedStepSpan](Bilinear.lean#L137), [ProductSitesCard](Bilinear.lean#L145), [ProgramPrefixSuccessor](Bilinear.lean#L150), [ProductFunctionMixedMem](Bilinear.lean#L156), [PrefixMixedSpan](Bilinear.lean#L163), [ProductFunctionSeparated](Bilinear.lean#L169), [SeparatedProgramBilinearRank](Bilinear.lean#L177), [BilinearNormalFormIff](Bilinear.lean#L185), [BilinearRankMonotone](Bilinear.lean#L192), [VariableProductsLeCost](Bilinear.lean#L200).

Proof locations: [proofs/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean)

Direct project dependencies: [specs/Separation.lean](Separation.lean)

Direct dependents: [proofs/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [specs/2609.11588/Bilinear.lean](../2609.11588/Bilinear.lean), [specs/2609.11588/CoefficientFormula.lean](../2609.11588/CoefficientFormula.lean), [specs/2609.11588/PackedMultiplication.lean](../2609.11588/PackedMultiplication.lean), [specs/2609.11588/SharpBilinearMaps.lean](../2609.11588/SharpBilinearMaps.lean), [specs/BilinearOperations.lean](BilinearOperations.lean), [specs/BilinearTensors.lean](BilinearTensors.lean), [specs/CoefficientExtension.lean](CoefficientExtension.lean), [specs/Composition.lean](Composition.lean), [specs/BoundedCoefficients/ScalarWhitelist.lean](../BoundedCoefficients/ScalarWhitelist.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean).

Verifies **15** exact specification aliases: [MixedDifferenceLinear](Bilinear.lean#L105), [MixedDifferenceConstant](Bilinear.lean#L111), [MixedDifferenceSingleInput](Bilinear.lean#L116), [MixedDifferenceProduct](Bilinear.lean#L122), [MixedDifferenceInstructionStep](Bilinear.lean#L127), [LinearizedStepSpan](Bilinear.lean#L137), [ProductSitesCard](Bilinear.lean#L145), [ProgramPrefixSuccessor](Bilinear.lean#L150), [ProductFunctionMixedMem](Bilinear.lean#L156), [PrefixMixedSpan](Bilinear.lean#L163), [ProductFunctionSeparated](Bilinear.lean#L169), [SeparatedProgramBilinearRank](Bilinear.lean#L177), [BilinearNormalFormIff](Bilinear.lean#L185), [BilinearRankMonotone](Bilinear.lean#L192), [VariableProductsLeCost](Bilinear.lean#L200).

Direct project dependencies: [proofs/Separation.lean](../../proofs/Arithmetic/Separation.lean), [specs/Bilinear.lean](Bilinear.lean)

Direct dependents: [proofs/2609.11588/Bilinear.lean](../../proofs/2609.11588/Bilinear.lean), [proofs/2609.11588/CoefficientFormula.lean](../../proofs/2609.11588/CoefficientFormula.lean), [proofs/2609.11588/SharpBilinearMaps.lean](../../proofs/2609.11588/SharpBilinearMaps.lean), [proofs/BilinearOperations.lean](../../proofs/Arithmetic/BilinearOperations.lean), [proofs/BilinearTensors.lean](../../proofs/Arithmetic/BilinearTensors.lean), [proofs/CoefficientExtension.lean](../../proofs/Arithmetic/CoefficientExtension.lean), [proofs/BoundedCoefficients/ProgramCoefficients.lean](../../proofs/BoundedCoefficients/ProgramCoefficients.lean), [proofs/LoopAlgebras/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [proofs.lean](../../proofs.lean)

<a id="file-11"></a>
### 11. Counts

**Purpose:** Separate arithmetic counters for the optimized evaluation.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Theorem `thm:arithmetic` and its proof's triples `(M,A,E)`. `M` is already the actual instruction count `variableProducts`; `A` counts additions and subtractions, and `E` counts multiplication by fixed scalars. These counters inspect the same executed instructions as `cost`. Relabeling a subroutine and initializing its reused frame preserve the separate counts, so subsequent optimized schedules can use them without detached recurrences or uncounted call overhead.

**Specification file:** [specs/Arithmetic/Counts.lean](Counts.lean).

Definitions and structures: [Instruction](Counts.lean#L28), [Instruction](Counts.lean#L34), [Schedule](Counts.lean#L39), [Schedule](Counts.lean#L43), [Program](Counts.lean#L47), [Program](Counts.lean#L51).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [InstructionCostParts](Counts.lean#L58), [InstructionPlacedLinearCounts](Counts.lean#L63), [ScheduleCostParts](Counts.lean#L70), [ScheduleLinearCountsAppend](Counts.lean#L75), [SchedulePlacedLinearCounts](Counts.lean#L81), [ProgramCostParts](Counts.lean#L89), [InitializationLinearCounts](Counts.lean#L94), [ProgramCallLinearCounts](Counts.lean#L99), [PlacedProgramCallLinearCounts](Counts.lean#L106).

Proof locations: [proofs/Counts.lean](../../proofs/Arithmetic/Counts.lean)

Direct project dependencies: [specs/Separation.lean](Separation.lean)

Direct dependents: [proofs/Counts.lean](../../proofs/Arithmetic/Counts.lean), [specs/FineCounts.lean](FineCounts.lean), [specs/LinearCounts.lean](LinearCounts.lean), [specs/RowPrograms.lean](RowPrograms.lean), [specs/LoopAlgebras/AlgorithmResources.lean](../LoopAlgebras/AlgorithmResources.lean), [specs/LoopAlgebras/ScalarSchedule.lean](../LoopAlgebras/ScalarSchedule.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Counts.lean](../../proofs/Arithmetic/Counts.lean).

Verifies **9** exact specification aliases: [InstructionCostParts](Counts.lean#L58), [InstructionPlacedLinearCounts](Counts.lean#L63), [ScheduleCostParts](Counts.lean#L70), [ScheduleLinearCountsAppend](Counts.lean#L75), [SchedulePlacedLinearCounts](Counts.lean#L81), [ProgramCostParts](Counts.lean#L89), [InitializationLinearCounts](Counts.lean#L94), [ProgramCallLinearCounts](Counts.lean#L99), [PlacedProgramCallLinearCounts](Counts.lean#L106).

Direct project dependencies: [proofs/Separation.lean](../../proofs/Arithmetic/Separation.lean), [specs/Counts.lean](Counts.lean)

Direct dependents: [proofs/FineCounts.lean](../../proofs/Arithmetic/FineCounts.lean), [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/LoopAlgebras/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean), [proofs/LoopAlgebras/UniformSchedules.lean](../../proofs/LoopAlgebras/UniformSchedules.lean), [proofs.lean](../../proofs.lean)

<a id="file-12"></a>
### 12. SparseMatrices

**Purpose:** Linear-size evaluation of sparse fixed linear maps.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), preparation of the two recursive operands and recombination in Algorithm `alg:multiplication`, and the linear work per call in Theorem `thm:arithmetic`.

An edge specifies a single fixed matrix term: its output row, input column, and coefficient. The program computes each edge term once and then sums the terms assigned to each row. Costs depend on the number of listed terms, without paying for unlisted zero matrix entries. Different edges may have identical rows and columns; their contributions are added, as required by fixed-table coefficient reconstruction.

**Specification file:** [specs/Arithmetic/SparseMatrices.lean](SparseMatrices.lean).

Definitions and structures: [SparseRegisters](SparseMatrices.lean#L30), [sparseKeys](SparseMatrices.lean#L33), [sparseScale](SparseMatrices.lean#L38), [sparseRow](SparseMatrices.lean#L44), [sparseRows](SparseMatrices.lean#L50), [sparseSchedule](SparseMatrices.lean#L56), [sparseProgram](SparseMatrices.lean#L63), [sparseLinearMap](SparseMatrices.lean#L72).

Exact statement coverage: **11/11** aliases have proofs.

Statements: [SparseSupportCount](SparseMatrices.lean#L82), [SparseScaleCorrect](SparseMatrices.lean#L86), [SparseRowCorrect](SparseMatrices.lean#L93), [SparseRowPreservesTerms](SparseMatrices.lean#L100), [SparseRowPreservesOther](SparseMatrices.lean#L106), [SparseRowsCorrect](SparseMatrices.lean#L113), [SparseRowCounts](SparseMatrices.lean#L120), [SparseRowsCounts](SparseMatrices.lean#L125), [SparseProgramCorrect](SparseMatrices.lean#L133), [SparseLinearMapApply](SparseMatrices.lean#L144), [SparseProgramLinear](SparseMatrices.lean#L152).

Proof locations: [proofs/SparseMatrices.lean](../../proofs/Arithmetic/SparseMatrices.lean)

Direct project dependencies: [specs/Matrices.lean](Matrices.lean)

Direct dependents: [proofs/SparseMatrices.lean](../../proofs/Arithmetic/SparseMatrices.lean), [specs/Products.lean](Products.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/SparseMatrices.lean](../../proofs/Arithmetic/SparseMatrices.lean).

Verifies **11** exact specification aliases: [SparseSupportCount](SparseMatrices.lean#L82), [SparseScaleCorrect](SparseMatrices.lean#L86), [SparseRowCorrect](SparseMatrices.lean#L93), [SparseRowPreservesTerms](SparseMatrices.lean#L100), [SparseRowPreservesOther](SparseMatrices.lean#L106), [SparseRowsCorrect](SparseMatrices.lean#L113), [SparseRowCounts](SparseMatrices.lean#L120), [SparseRowsCounts](SparseMatrices.lean#L125), [SparseProgramCorrect](SparseMatrices.lean#L133), [SparseLinearMapApply](SparseMatrices.lean#L144), [SparseProgramLinear](SparseMatrices.lean#L152).

Direct project dependencies: [proofs/Matrices.lean](../../proofs/Arithmetic/Matrices.lean), [specs/SparseMatrices.lean](SparseMatrices.lean)

Direct dependents: [proofs/Products.lean](../../proofs/Arithmetic/Products.lean), [proofs.lean](../../proofs.lean)

<a id="file-13"></a>
### 13. BilinearOperations

**Purpose:** Collecting and transporting bilinear decompositions.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), proof of Corollary `thm:rank`, the collection of separate linear-form products and composition with fixed linear coordinate changes; and [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Corollary 4.3. Restriction of scalars replaces each coefficient-algebra product by its actual base-ring bilinear formula. The product of the two numbers of terms is proved from the formulas, without assuming a unit-cost coefficient-algebra multiplication.

**Specification file:** [specs/Arithmetic/BilinearOperations.lean](BilinearOperations.lean).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [FiniteIndexedBilinearRank](BilinearOperations.lean#L30), [BilinearRankLinearComposition](BilinearOperations.lean#L40), [BilinearRankAddition](BilinearOperations.lean#L52), [BilinearRankRestrictScalars](BilinearOperations.lean#L63).

Proof locations: [proofs/BilinearOperations.lean](../../proofs/Arithmetic/BilinearOperations.lean)

Direct project dependencies: [specs/Bilinear.lean](Bilinear.lean)

Direct dependents: [proofs/BilinearOperations.lean](../../proofs/Arithmetic/BilinearOperations.lean), [specs/2609.11588/OctonionRank.lean](../2609.11588/OctonionRank.lean), [specs/2609.11588/OctonionSeparation.lean](../2609.11588/OctonionSeparation.lean), [specs/ComplexPorts.lean](ComplexPorts.lean), [specs/LoopAlgebras/BilinearComplexity.lean](../LoopAlgebras/BilinearComplexity.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/BilinearOperations.lean](../../proofs/Arithmetic/BilinearOperations.lean).

Verifies **4** exact specification aliases: [FiniteIndexedBilinearRank](BilinearOperations.lean#L30), [BilinearRankLinearComposition](BilinearOperations.lean#L40), [BilinearRankAddition](BilinearOperations.lean#L52), [BilinearRankRestrictScalars](BilinearOperations.lean#L63).

Direct project dependencies: [proofs/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [specs/BilinearOperations.lean](BilinearOperations.lean)

Direct dependents: [proofs/2609.11588/OctonionRank.lean](../../proofs/2609.11588/OctonionRank.lean), [proofs/ComplexPorts.lean](../../proofs/Arithmetic/ComplexPorts.lean), [proofs/LoopAlgebras/BilinearComplexity.lean](../../proofs/LoopAlgebras/BilinearComplexity.lean), [proofs.lean](../../proofs.lean)

<a id="file-14"></a>
### 14. BilinearTensors

**Purpose:** Bilinear complexity and the actual multiplication tensor.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 4.1's definition of bilinear complexity and its identification with tensor rank over a field. The source tensor is in U*⊗V*⊗W. Parentheses below are U*⊗(V*⊗W); a rank-one term has three independent factors.

The general definitions use actual Mathlib tensor products and the minimum number of pure three-factor summands. The finite-free coordinate equivalence proves that this minimum is exactly the existing linear-form decomposition bound. The equivalence holds over a commutative ring, so in particular over every source field.

**Specification file:** [specs/Arithmetic/BilinearTensors.lean](BilinearTensors.lean).

Definitions and structures: [BilinearTensor](BilinearTensors.lean#L37), [HasTensorRankAtMost](BilinearTensors.lean#L44), [bilinearTensorRank](BilinearTensors.lean#L50), [bilinearTensorEquivOfBases](BilinearTensors.lean#L60), [bilinearTensorEquiv](BilinearTensors.lean#L70), [coordinateBilinearTensor](BilinearTensors.lean#L80).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [FiniteIndexedTensorRank](BilinearTensors.lean#L90), [TensorRankZero](BilinearTensors.lean#L96), [TensorRankPure](BilinearTensors.lean#L100), [TensorRankAddition](BilinearTensors.lean#L104), [TensorRankMonotone](BilinearTensors.lean#L108), [TensorRankExists](BilinearTensors.lean#L112), [TensorRankAttained](BilinearTensors.lean#L117), [TensorRankLeIff](BilinearTensors.lean#L122), [BilinearTensorPureEvaluationOfBases](BilinearTensors.lean#L127), [BilinearTensorRankOfBasesIff](BilinearTensors.lean#L136), [BilinearTensorPureEvaluation](BilinearTensors.lean#L144), [BilinearTensorStructureConstants](BilinearTensors.lean#L151), [BilinearTensorEvaluation](BilinearTensors.lean#L157), [BilinearTensorRankIff](BilinearTensors.lean#L164).

Proof locations: [proofs/BilinearTensors.lean](../../proofs/Arithmetic/BilinearTensors.lean)

Direct project dependencies: [specs/Bilinear.lean](Bilinear.lean)

Direct dependents: [proofs/BilinearTensors.lean](../../proofs/Arithmetic/BilinearTensors.lean), [specs/2609.11588/TensorRank.lean](../2609.11588/TensorRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/BilinearTensors.lean](../../proofs/Arithmetic/BilinearTensors.lean).

Verifies **14** exact specification aliases: [FiniteIndexedTensorRank](BilinearTensors.lean#L90), [TensorRankZero](BilinearTensors.lean#L96), [TensorRankPure](BilinearTensors.lean#L100), [TensorRankAddition](BilinearTensors.lean#L104), [TensorRankMonotone](BilinearTensors.lean#L108), [TensorRankExists](BilinearTensors.lean#L112), [TensorRankAttained](BilinearTensors.lean#L117), [TensorRankLeIff](BilinearTensors.lean#L122), [BilinearTensorPureEvaluationOfBases](BilinearTensors.lean#L127), [BilinearTensorRankOfBasesIff](BilinearTensors.lean#L136), [BilinearTensorPureEvaluation](BilinearTensors.lean#L144), [BilinearTensorStructureConstants](BilinearTensors.lean#L151), [BilinearTensorEvaluation](BilinearTensors.lean#L157), [BilinearTensorRankIff](BilinearTensors.lean#L164).

Direct project dependencies: [proofs/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [specs/BilinearTensors.lean](BilinearTensors.lean)

Direct dependents: [proofs/2609.11588/TensorRank.lean](../../proofs/2609.11588/TensorRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-15"></a>
### 15. CoefficientExtension

**Purpose:** Ordered coefficient extension of separated scalar programs.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Lemma `lem:coefficient-extension` and the scalar schedule preceding Algorithm `alg:signed`. The coefficient module needs only a bilinear product. Neither associativity, commutativity, nor a multiplicative identity is used. Constant assignments are normalized to zero; the constant part of every register function is removed. Separated product operands are linear, so this normalization preserves every bilinear output and every product's order.

**Specification file:** [specs/Arithmetic/CoefficientExtension.lean](CoefficientExtension.lean).

Definitions and structures: [pairEvaluation](CoefficientExtension.lean#L27), [extendLinear](CoefficientExtension.lean#L34), [extendRegister](CoefficientExtension.lean#L40), [extendBilinear](CoefficientExtension.lean#L49), [Instruction](CoefficientExtension.lean#L56), [Schedule](CoefficientExtension.lean#L67), [Program](CoefficientExtension.lean#L74).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [CoefficientExtensionIdentity](CoefficientExtension.lean#L83), [ExtendRegisterLeft](CoefficientExtension.lean#L92), [ExtendRegisterRight](CoefficientExtension.lean#L96), [ExtendRegisterProduct](CoefficientExtension.lean#L100), [CoefficientInstructionCorrect](CoefficientExtension.lean#L107), [CoefficientPrefixCorrect](CoefficientExtension.lean#L117), [CoefficientProgramCorrect](CoefficientExtension.lean#L127).

Proof locations: [proofs/CoefficientExtension.lean](../../proofs/Arithmetic/CoefficientExtension.lean)

Direct project dependencies: [specs/Bilinear.lean](Bilinear.lean)

Direct dependents: [proofs/CoefficientExtension.lean](../../proofs/Arithmetic/CoefficientExtension.lean), [specs/RowPrograms.lean](RowPrograms.lean), [specs/LoopAlgebras/ScalarSchedule.lean](../LoopAlgebras/ScalarSchedule.lean), [specs/LoopAlgebras/Tensor.lean](../LoopAlgebras/Tensor.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/CoefficientExtension.lean](../../proofs/Arithmetic/CoefficientExtension.lean).

Verifies **7** exact specification aliases: [CoefficientExtensionIdentity](CoefficientExtension.lean#L83), [ExtendRegisterLeft](CoefficientExtension.lean#L92), [ExtendRegisterRight](CoefficientExtension.lean#L96), [ExtendRegisterProduct](CoefficientExtension.lean#L100), [CoefficientInstructionCorrect](CoefficientExtension.lean#L107), [CoefficientPrefixCorrect](CoefficientExtension.lean#L117), [CoefficientProgramCorrect](CoefficientExtension.lean#L127).

Direct project dependencies: [proofs/Bilinear.lean](../../proofs/Arithmetic/Bilinear.lean), [specs/CoefficientExtension.lean](CoefficientExtension.lean)

Direct dependents: [proofs/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean), [proofs/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean), [proofs/LoopAlgebras/ScalarSchedule.lean](../../proofs/LoopAlgebras/ScalarSchedule.lean), [proofs/LoopAlgebras/Tensor.lean](../../proofs/LoopAlgebras/Tensor.lean), [proofs.lean](../../proofs.lean)

<a id="file-16"></a>
### 16. FineCounts

**Purpose:** The source benchmark's fine arithmetic convention.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Section 5, arithmetic convention preceding Table `tab:operation-counts`; and [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), end of Section 2. Here fixed multiplication by `0,1,-1` is free. In particular a sign change can be executed by the existing scale instruction with stored coefficient `-1`. The register execution, storage, variable-product counter and addition counter are unchanged.

These counters inspect the actual instruction list and the actual coefficient pool. They do not replace an executed program by an uncharged linear-map oracle. The earlier conservative `fixedScalarProducts` counter remains available separately.

**Specification file:** [specs/Arithmetic/FineCounts.lean](FineCounts.lean).

Definitions and structures: [fineScalarCost](FineCounts.lean#L34), [Instruction](FineCounts.lean#L40), [Instruction](FineCounts.lean#L47), [Schedule](FineCounts.lean#L52), [Schedule](FineCounts.lean#L57), [Program](FineCounts.lean#L62), [Program](FineCounts.lean#L66).

Exact statement coverage: **13/13** aliases have proofs.

Statements: [FineScalarValues](FineCounts.lean#L73), [FineScalarCostBound](FineCounts.lean#L78), [FineInstructionBounds](FineCounts.lean#L82), [FineScheduleCostParts](FineCounts.lean#L87), [FineScheduleAppend](FineCounts.lean#L92), [FineInstructionPlacement](FineCounts.lean#L99), [FineSchedulePlacement](FineCounts.lean#L108), [FineScheduleBounds](FineCounts.lean#L118), [FineProgramCounts](FineCounts.lean#L123), [FineInitializationCounts](FineCounts.lean#L128), [FineCallCounts](FineCounts.lean#L134), [FineSignChange](FineCounts.lean#L142), [FineRealHalving](FineCounts.lean#L151).

Proof locations: [proofs/FineCounts.lean](../../proofs/Arithmetic/FineCounts.lean)

Direct project dependencies: [specs/Counts.lean](Counts.lean)

Direct dependents: [proofs/FineCounts.lean](../../proofs/Arithmetic/FineCounts.lean), [specs/FineFrames.lean](FineFrames.lean), [specs/FineTabulation.lean](FineTabulation.lean), [specs/LinearGraphCounts.lean](LinearGraphCounts.lean), [specs/NewForms.lean](NewForms.lean), [specs/ReadArrays.lean](ReadArrays.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FineCounts.lean](../../proofs/Arithmetic/FineCounts.lean).

Verifies **13** exact specification aliases: [FineScalarValues](FineCounts.lean#L73), [FineScalarCostBound](FineCounts.lean#L78), [FineInstructionBounds](FineCounts.lean#L82), [FineScheduleCostParts](FineCounts.lean#L87), [FineScheduleAppend](FineCounts.lean#L92), [FineInstructionPlacement](FineCounts.lean#L99), [FineSchedulePlacement](FineCounts.lean#L108), [FineScheduleBounds](FineCounts.lean#L118), [FineProgramCounts](FineCounts.lean#L123), [FineInitializationCounts](FineCounts.lean#L128), [FineCallCounts](FineCounts.lean#L134), [FineSignChange](FineCounts.lean#L142), [FineRealHalving](FineCounts.lean#L151).

Direct project dependencies: [proofs/Counts.lean](../../proofs/Arithmetic/Counts.lean), [specs/FineCounts.lean](FineCounts.lean)

Direct dependents: [proofs/2609.11588/NonrecursiveOutputMatrix.lean](../../proofs/2609.11588/NonrecursiveOutputMatrix.lean), [proofs/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean), [proofs/ReadArrays.lean](../../proofs/Arithmetic/ReadArrays.lean), [proofs.lean](../../proofs.lean)

<a id="file-17"></a>
### 17. LinearCounts

**Purpose:** Exact linear-arithmetic counts through the array compiler.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the input forms and output reconstruction in the proof of Theorem `thm:arithmetic`. The separate `A,E` counts must hold for actual emitted and compiled instructions. These statements extend the existing total/product counting rules to array rows, accumulation, and finite-frame compilation.

**Specification file:** [specs/Arithmetic/LinearCounts.lean](LinearCounts.lean).

Definitions and structures: [InputOperation](LinearCounts.lean#L25), [InputOperation](LinearCounts.lean#L30).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [InputOperationLinearCounts](LinearCounts.lean#L37), [TabulatedLinearCounts](LinearCounts.lean#L43), [PlacedArrayLinearCounts](LinearCounts.lean#L50), [TabulateProgramLinearCounts](LinearCounts.lean#L60), [AssembleProgramLinearCounts](LinearCounts.lean#L67), [AccumulateLinearCounts](LinearCounts.lean#L77).

Proof locations: [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean)

Direct project dependencies: [specs/Counts.lean](Counts.lean), [specs/Reduction.lean](Reduction.lean)

Direct dependents: [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [specs/2609.11588/PreparedWeights.lean](../2609.11588/PreparedWeights.lean), [specs/BatchedCalls.lean](BatchedCalls.lean), [specs/CopySums.lean](CopySums.lean), [specs/EfficientMatrices.lean](EfficientMatrices.lean), [specs/ProductResources.lean](ProductResources.lean), [specs/ReadArrays.lean](ReadArrays.lean), [specs/LoopAlgebras/XorFine.lean](../LoopAlgebras/XorFine.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean).

Verifies **6** exact specification aliases: [InputOperationLinearCounts](LinearCounts.lean#L37), [TabulatedLinearCounts](LinearCounts.lean#L43), [PlacedArrayLinearCounts](LinearCounts.lean#L50), [TabulateProgramLinearCounts](LinearCounts.lean#L60), [AssembleProgramLinearCounts](LinearCounts.lean#L67), [AccumulateLinearCounts](LinearCounts.lean#L77).

Direct project dependencies: [proofs/Counts.lean](../../proofs/Arithmetic/Counts.lean), [proofs/Reduction.lean](../../proofs/Arithmetic/Reduction.lean), [specs/LinearCounts.lean](LinearCounts.lean)

Direct dependents: [proofs/2609.11588/OctonionInput.lean](../../proofs/2609.11588/OctonionInput.lean), [proofs/2609.11588/PreparedWeights.lean](../../proofs/2609.11588/PreparedWeights.lean), [proofs/2609.11588/SharpResidual.lean](../../proofs/2609.11588/SharpResidual.lean), [proofs/BatchedCalls.lean](../../proofs/Arithmetic/BatchedCalls.lean), [proofs/ComplexFusion.lean](../../proofs/Arithmetic/ComplexFusion.lean), [proofs/CoordinateFormPrograms.lean](../../proofs/Arithmetic/CoordinateFormPrograms.lean), [proofs/CopySums.lean](../../proofs/Arithmetic/CopySums.lean), [proofs/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean), [proofs/ProductResources.lean](../../proofs/Arithmetic/ProductResources.lean), [proofs/ReadArrays.lean](../../proofs/Arithmetic/ReadArrays.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/LoopAlgebras/XorFine.lean](../../proofs/LoopAlgebras/XorFine.lean), [proofs.lean](../../proofs.lean)

<a id="file-18"></a>
### 18. Products

**Purpose:** Separated coordinate products followed by a counted reconstruction.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equations `eq:coefficient-decomposition` and `eq:general-fusion`, and the nonrecursive bilinear work in Algorithm `alg:multiplication`.

Compute a finite collection of selected cross-products once, then call an actual reconstruction program. When that program uses only fixed linear arithmetic, all variable products remain separated. The full subroutine initialization and writable/constant frames are counted.

**Specification file:** [specs/Arithmetic/Products.lean](Products.lean).

Definitions and structures: [ProductRegisters](Products.lean#L29), [productInputs](Products.lean#L32), [productTerms](Products.lean#L37), [productReconstruction](Products.lean#L44), [productSchedule](Products.lean#L49), [productProgram](Products.lean#L55), [bilinearSparseProgram](Products.lean#L62).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [ProductTermsCorrect](Products.lean#L71), [ProductTermsCounts](Products.lean#L77), [ProductReconstructionCorrect](Products.lean#L82), [ProductReconstructionCounts](Products.lean#L89), [ProductScheduleCorrect](Products.lean#L95), [ProductScheduleCounts](Products.lean#L102), [ProductScheduleSeparated](Products.lean#L109), [ProductProgramCorrect](Products.lean#L116), [BilinearSparseProgramCorrect](Products.lean#L129).

Proof locations: [proofs/Products.lean](../../proofs/Arithmetic/Products.lean)

Direct project dependencies: [specs/Calls.lean](Calls.lean), [specs/SparseMatrices.lean](SparseMatrices.lean)

Direct dependents: [proofs/Products.lean](../../proofs/Arithmetic/Products.lean), [specs/2609.11588/NonrecursiveProgram.lean](../2609.11588/NonrecursiveProgram.lean), [specs/2609.11588/SparseExtension.lean](../2609.11588/SparseExtension.lean), [specs/ProductResources.lean](ProductResources.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Products.lean](../../proofs/Arithmetic/Products.lean).

Verifies **9** exact specification aliases: [ProductTermsCorrect](Products.lean#L71), [ProductTermsCounts](Products.lean#L77), [ProductReconstructionCorrect](Products.lean#L82), [ProductReconstructionCounts](Products.lean#L89), [ProductScheduleCorrect](Products.lean#L95), [ProductScheduleCounts](Products.lean#L102), [ProductScheduleSeparated](Products.lean#L109), [ProductProgramCorrect](Products.lean#L116), [BilinearSparseProgramCorrect](Products.lean#L129).

Direct project dependencies: [proofs/Calls.lean](../../proofs/Arithmetic/Calls.lean), [proofs/SparseMatrices.lean](../../proofs/Arithmetic/SparseMatrices.lean), [specs/Products.lean](Products.lean)

Direct dependents: [proofs/2609.11588/NonrecursiveProgram.lean](../../proofs/2609.11588/NonrecursiveProgram.lean), [proofs/2609.11588/SparseExtension.lean](../../proofs/2609.11588/SparseExtension.lean), [proofs/ProductResources.lean](../../proofs/Arithmetic/ProductResources.lean), [proofs.lean](../../proofs.lean)

<a id="file-19"></a>
### 19. BatchedCalls

**Purpose:** Reusing one child frame for a finite family of calls.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), equation `eq:general-fusion`, the `β_S` evaluations of `B_j` in Theorem `thm:arithmetic`, and the shared-workspace convention of Proposition `prop:workspace`.

Each iteration initializes and executes the same child program, then copies its outputs to a distinct saved row. Child workspace and fixed coefficients occur once. Copies and initialization add no arithmetic. The two operand sides remain explicit, so separation can be proved at the actual prefixes even after earlier rows have been saved.

**Specification file:** [specs/Arithmetic/BatchedCalls.lean](BatchedCalls.lean).

Definitions and structures: [BatchRegisters](BatchedCalls.lean#L29), [batchCallInputs](BatchedCalls.lean#L32), [batchCall](BatchedCalls.lean#L36), [batchSaveInputs](BatchedCalls.lean#L41), [batchSave](BatchedCalls.lean#L45), [batchStep](BatchedCalls.lean#L51), [batchSchedule](BatchedCalls.lean#L56), [batchProgram](BatchedCalls.lean#L62).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [BatchPlacements](BatchedCalls.lean#L71), [BatchStepCorrect](BatchedCalls.lean#L77), [BatchStepOtherSaved](BatchedCalls.lean#L84), [BatchScheduleCorrect](BatchedCalls.lean#L91), [BatchStepCounts](BatchedCalls.lean#L99), [BatchScheduleCounts](BatchedCalls.lean#L104), [BatchProgramCorrect](BatchedCalls.lean#L111), [BatchProgramCounts](BatchedCalls.lean#L117), [BatchScheduleSeparatedFrom](BatchedCalls.lean#L124), [BatchProgramSeparated](BatchedCalls.lean#L131).

Proof locations: [proofs/BatchedCalls.lean](../../proofs/Arithmetic/BatchedCalls.lean)

Direct project dependencies: [specs/LinearCounts.lean](LinearCounts.lean)

Direct dependents: [proofs/BatchedCalls.lean](../../proofs/Arithmetic/BatchedCalls.lean), [specs/2609.11588/SharpFusion.lean](../2609.11588/SharpFusion.lean), [specs/FinePools.lean](FinePools.lean), [specs/Ports.lean](Ports.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/BatchedCalls.lean](../../proofs/Arithmetic/BatchedCalls.lean).

Verifies **10** exact specification aliases: [BatchPlacements](BatchedCalls.lean#L71), [BatchStepCorrect](BatchedCalls.lean#L77), [BatchStepOtherSaved](BatchedCalls.lean#L84), [BatchScheduleCorrect](BatchedCalls.lean#L91), [BatchStepCounts](BatchedCalls.lean#L99), [BatchScheduleCounts](BatchedCalls.lean#L104), [BatchProgramCorrect](BatchedCalls.lean#L111), [BatchProgramCounts](BatchedCalls.lean#L117), [BatchScheduleSeparatedFrom](BatchedCalls.lean#L124), [BatchProgramSeparated](BatchedCalls.lean#L131).

Direct project dependencies: [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [specs/BatchedCalls.lean](BatchedCalls.lean)

Direct dependents: [proofs/2609.11588/SharpFusion.lean](../../proofs/2609.11588/SharpFusion.lean), [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [proofs/Ports.lean](../../proofs/Arithmetic/Ports.lean), [proofs.lean](../../proofs.lean)

<a id="file-20"></a>
### 20. ComplexPorts

**Purpose:** Bilinear extraction through actual real complex-coordinate ports.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), proof of Corollary 4.3. Each complex coefficient is represented by its real and imaginary parts. These two coordinate conventions are inverse fixed real-linear maps. A separated actual real program for a complex bilinear map therefore gives a real bilinear decomposition with exactly its counted real products.

**Specification file:** [specs/Arithmetic/ComplexPorts.lean](ComplexPorts.lean).

Definitions and structures: [complexCoordinateParts](ComplexPorts.lean#L29), [complexCoordinateJoin](ComplexPorts.lean#L35), [complexRealBilinear](ComplexPorts.lean#L42).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [ComplexCoordinateJoinValue](ComplexPorts.lean#L50), [ComplexCoordinateInverse](ComplexPorts.lean#L54), [ComplexRealBilinearValue](ComplexPorts.lean#L60), [ComplexProgramBilinearRank](ComplexPorts.lean#L67).

Proof locations: [proofs/ComplexPorts.lean](../../proofs/Arithmetic/ComplexPorts.lean)

Direct project dependencies: [specs/BilinearOperations.lean](BilinearOperations.lean)

Direct dependents: [proofs/ComplexPorts.lean](../../proofs/Arithmetic/ComplexPorts.lean), [specs/2609.11588/ComplexKernelRank.lean](../2609.11588/ComplexKernelRank.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/ComplexPorts.lean](../../proofs/Arithmetic/ComplexPorts.lean).

Verifies **4** exact specification aliases: [ComplexCoordinateJoinValue](ComplexPorts.lean#L50), [ComplexCoordinateInverse](ComplexPorts.lean#L54), [ComplexRealBilinearValue](ComplexPorts.lean#L60), [ComplexProgramBilinearRank](ComplexPorts.lean#L67).

Direct project dependencies: [proofs/BilinearOperations.lean](../../proofs/Arithmetic/BilinearOperations.lean), [specs/ComplexPorts.lean](ComplexPorts.lean)

Direct dependents: [proofs/2609.11588/ComplexKernelRank.lean](../../proofs/2609.11588/ComplexKernelRank.lean), [proofs.lean](../../proofs.lean)

<a id="file-21"></a>
### 21. EfficientMatrices

**Purpose:** Fixed linear forms with the source's exact arithmetic counts.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), "Arithmetic in S" and the input-form/output-reconstruction rows in Theorem `thm:arithmetic`. Each nonempty row first computes its fixed multiples, copies one term into the accumulator, and adds the remaining terms. Thus a row with `d` terms uses exactly `d` fixed products and `d-1` additions.

`read o i` selects the original input port for term `i` of row `o`. It permits the paper's separate forms on many coefficient arrays without evaluating a dense matrix over unrelated coordinates. All rows share one term buffer; correctness includes arbitrary old writable values, and the compiled storage includes the constant pool.

**Specification file:** [specs/Arithmetic/EfficientMatrices.lean](EfficientMatrices.lean).

Definitions and structures: [efficientMatrixScale](EfficientMatrices.lean#L32), [efficientMatrixRow](EfficientMatrices.lean#L39), [efficientMatrixRows](EfficientMatrices.lean#L46), [efficientMatrixProgram](EfficientMatrices.lean#L52), [efficientMatrixMap](EfficientMatrices.lean#L60).

Exact statement coverage: **12/12** aliases have proofs.

Statements: [EfficientMatrixScaleCorrect](EfficientMatrices.lean#L67), [EfficientMatrixScalePreservesOutput](EfficientMatrices.lean#L74), [EfficientMatrixScaleCounts](EfficientMatrices.lean#L80), [EfficientMatrixRowCorrect](EfficientMatrices.lean#L88), [EfficientMatrixRowPreservesOther](EfficientMatrices.lean#L96), [EfficientMatrixRowCounts](EfficientMatrices.lean#L104), [EfficientMatrixRowsCorrect](EfficientMatrices.lean#L113), [EfficientMatrixRowsCounts](EfficientMatrices.lean#L121), [EfficientMatrixProgramCorrect](EfficientMatrices.lean#L130), [EfficientMatrixProgramSeparated](EfficientMatrices.lean#L143), [EfficientMatrixProgramComputesLinearMap](EfficientMatrices.lean#L150), [EfficientLinearForm](EfficientMatrices.lean#L157).

Proof locations: [proofs/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean)

Direct project dependencies: [specs/LinearCounts.lean](LinearCounts.lean), [specs/Matrices.lean](Matrices.lean)

Direct dependents: [proofs/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean), [specs/2609.11588/CoefficientArithmetic.lean](../2609.11588/CoefficientArithmetic.lean), [specs/2609.11588/DirectBenchmark.lean](../2609.11588/DirectBenchmark.lean), [specs/2609.11588/SharpNonrecursive.lean](../2609.11588/SharpNonrecursive.lean), [specs/2609.11588/SharpResidual.lean](../2609.11588/SharpResidual.lean), [specs/FinePools.lean](FinePools.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/EfficientMatrices.lean](../../proofs/Arithmetic/EfficientMatrices.lean).

Verifies **12** exact specification aliases: [EfficientMatrixScaleCorrect](EfficientMatrices.lean#L67), [EfficientMatrixScalePreservesOutput](EfficientMatrices.lean#L74), [EfficientMatrixScaleCounts](EfficientMatrices.lean#L80), [EfficientMatrixRowCorrect](EfficientMatrices.lean#L88), [EfficientMatrixRowPreservesOther](EfficientMatrices.lean#L96), [EfficientMatrixRowCounts](EfficientMatrices.lean#L104), [EfficientMatrixRowsCorrect](EfficientMatrices.lean#L113), [EfficientMatrixRowsCounts](EfficientMatrices.lean#L121), [EfficientMatrixProgramCorrect](EfficientMatrices.lean#L130), [EfficientMatrixProgramSeparated](EfficientMatrices.lean#L143), [EfficientLinearForm](EfficientMatrices.lean#L157), [EfficientMatrixProgramComputesLinearMap](EfficientMatrices.lean#L150).

Direct project dependencies: [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/Matrices.lean](../../proofs/Arithmetic/Matrices.lean), [specs/EfficientMatrices.lean](EfficientMatrices.lean)

Direct dependents: [proofs/2609.11588/CoefficientArithmetic.lean](../../proofs/2609.11588/CoefficientArithmetic.lean), [proofs/2609.11588/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean), [proofs/2609.11588/SharpNonrecursive.lean](../../proofs/2609.11588/SharpNonrecursive.lean), [proofs/2609.11588/SharpResidual.lean](../../proofs/2609.11588/SharpResidual.lean), [proofs.lean](../../proofs.lean)

<a id="file-22"></a>
### 22. FineTabulation

**Purpose:** Value-aware costs of actual elementary array programs.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), p. 17, normalization, correction doubling and free output signs. This is the fine-counter counterpart of the existing exact tabulation rule; it inspects the actual coefficient pool.

**Specification file:** [specs/Arithmetic/FineTabulation.lean](FineTabulation.lean).

Exact statement coverage: **1/1** aliases have proofs.

Statements: [FineTabulateProgramCounts](FineTabulation.lean#L25).

Proof locations: [proofs/FineTabulation.lean](../../proofs/Arithmetic/FineTabulation.lean)

Direct project dependencies: [specs/FineCounts.lean](FineCounts.lean), [specs/Tabulation.lean](Tabulation.lean)

Direct dependents: [proofs/FineTabulation.lean](../../proofs/Arithmetic/FineTabulation.lean), [specs/2609.11588/CariowFinal.lean](../2609.11588/CariowFinal.lean), [specs/CoordinateFormPrograms.lean](CoordinateFormPrograms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FineTabulation.lean](../../proofs/Arithmetic/FineTabulation.lean).

Verifies **1** exact specification aliases: [FineTabulateProgramCounts](FineTabulation.lean#L25).

Direct project dependencies: [specs/FineTabulation.lean](FineTabulation.lean)

Direct dependents: [proofs/2609.11588/CariowFinal.lean](../../proofs/2609.11588/CariowFinal.lean), [proofs.lean](../../proofs.lean)

<a id="file-23"></a>
### 23. LinearGraphCounts

**Purpose:** The transposition paper's weighted graphs and exact counts.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definitions 1, 5–6 and Note 2 following Definition 6, printed pp. 3, 5–6. This is the authors' technical-report version of the 1988 transposition result used in FastCD2026 Proposition 4.1.

The matrix entry `weight u v` is the label of the edge from `u` to `v`; its nonzero support is exactly the graph edge set. The explicit acyclicity predicate distinguishes linear algorithms from arbitrary weighted graphs. Reversal swaps inputs and outputs and preserves edges and their labels. The numerical count identities hold for every finite support, so their proofs do not need the extra acyclicity hypothesis.

**Specification file:** [specs/Arithmetic/LinearGraphCounts.lean](LinearGraphCounts.lean).

Exact cited-source witnesses in this file:

- [Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6): [LinearGraphTransposeAcyclic](LinearGraphCounts.lean#L70), [LinearGraphTransposeAdditions](LinearGraphCounts.lean#L86), [LinearGraphTransposeScalarProducts](LinearGraphCounts.lean#L92).

Definitions and structures: [acyclicLinearWeights](LinearGraphCounts.lean#L35), [linearGraphEdges](LinearGraphCounts.lean#L40), [linearGraphInputs](LinearGraphCounts.lean#L45), [linearGraphOutputs](LinearGraphCounts.lean#L50), [linearGraphAdditions](LinearGraphCounts.lean#L57), [linearGraphScalarProducts](LinearGraphCounts.lean#L62).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [LinearGraphTransposeAcyclic](LinearGraphCounts.lean#L70), [LinearGraphTransposeEdges](LinearGraphCounts.lean#L75), [LinearGraphTransposeEndpoints](LinearGraphCounts.lean#L80), [LinearGraphTransposeAdditions](LinearGraphCounts.lean#L86), [LinearGraphTransposeScalarProducts](LinearGraphCounts.lean#L92), [LinearGraphAdditionsNonnegative](LinearGraphCounts.lean#L97).

Proof locations: [proofs/LinearGraphCounts.lean](../../proofs/Arithmetic/LinearGraphCounts.lean)

Direct project dependencies: [specs/FineCounts.lean](FineCounts.lean)

Direct dependents: [proofs/LinearGraphCounts.lean](../../proofs/Arithmetic/LinearGraphCounts.lean), [specs/LinearGraphPaths.lean](LinearGraphPaths.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphCounts.lean](../../proofs/Arithmetic/LinearGraphCounts.lean).

Exact cited-source witnesses in this file:

- [Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6): [LinearGraphTransposeAcyclic](LinearGraphCounts.lean#L70), [LinearGraphTransposeAdditions](LinearGraphCounts.lean#L86), [LinearGraphTransposeScalarProducts](LinearGraphCounts.lean#L92).

Verifies **6** exact specification aliases: [LinearGraphTransposeAcyclic](LinearGraphCounts.lean#L70), [LinearGraphTransposeEdges](LinearGraphCounts.lean#L75), [LinearGraphTransposeEndpoints](LinearGraphCounts.lean#L80), [LinearGraphTransposeAdditions](LinearGraphCounts.lean#L86), [LinearGraphTransposeScalarProducts](LinearGraphCounts.lean#L92), [LinearGraphAdditionsNonnegative](LinearGraphCounts.lean#L97).

Direct project dependencies: [specs/LinearGraphCounts.lean](LinearGraphCounts.lean)

Direct dependents: [proofs/LinearGraphPaths.lean](../../proofs/Arithmetic/LinearGraphPaths.lean), [proofs.lean](../../proofs.lean)

<a id="file-24"></a>
### 24. NewForms

**Purpose:** New linear forms up to free fixed scaling.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10, the first-appearance argument for required input sums and for transposed output sums and differences. The vector space below will be a space of linear forms. Distinct nonzero target forms are compared up to multiplication by an arbitrary real scalar. Free copying and scaling create no new such target class, while one new value can supply at most one previously missing target class. Allowing the new value to be arbitrary makes this last bound applicable to both addition and subtraction without restricting their inputs.

**Specification file:** [specs/Arithmetic/NewForms.lean](NewForms.lean).

Definitions and structures: [formMultiple](NewForms.lean#L32), [seenFormIndices](NewForms.lean#L36).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [FormMultipleNonzeroScale](NewForms.lean#L44), [SeenFormAppend](NewForms.lean#L49), [SeenFormAppendCard](NewForms.lean#L58), [SeenFormScale](NewForms.lean#L66), [SeenFormZero](NewForms.lean#L71), [SeenFormCopy](NewForms.lean#L76).

Proof locations: [proofs/NewForms.lean](../../proofs/Arithmetic/NewForms.lean)

Direct project dependencies: [specs/FineCounts.lean](FineCounts.lean)

Direct dependents: [proofs/NewForms.lean](../../proofs/Arithmetic/NewForms.lean), [specs/CoordinateForms.lean](CoordinateForms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/NewForms.lean](../../proofs/Arithmetic/NewForms.lean).

Verifies **6** exact specification aliases: [FormMultipleNonzeroScale](NewForms.lean#L44), [SeenFormAppend](NewForms.lean#L49), [SeenFormAppendCard](NewForms.lean#L58), [SeenFormScale](NewForms.lean#L66), [SeenFormZero](NewForms.lean#L71), [SeenFormCopy](NewForms.lean#L76).

Direct project dependencies: [specs/NewForms.lean](NewForms.lean)

Direct dependents: [proofs/CoordinateForms.lean](../../proofs/Arithmetic/CoordinateForms.lean), [proofs.lean](../../proofs.lean)

<a id="file-25"></a>
### 25. ReadArrays

**Purpose:** Array stages reading previously computed registers.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1, the successive input-map, cross-product and reconstruction stages. Each stage reads original inputs or earlier registers and writes distinct destinations. The disjointness condition below refers only to addresses actually read by the rows, allowing a direct, human-readable register schedule with shared intermediate values.

Execution and all counts are those of the existing register machine. No simultaneous-update or uncharged evaluation oracle is added by this array notation.

**Specification file:** [specs/Arithmetic/ReadArrays.lean](ReadArrays.lean).

Definitions and structures: [InputOperation](ReadArrays.lean#L31), [InputOperation](ReadArrays.lean#L38), [InputOperation](ReadArrays.lean#L48), [readArray](ReadArrays.lean#L54), [ArrayReadsFrozen](ReadArrays.lean#L60).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [InputOperationReadCongruence](ReadArrays.lean#L68), [InputOperationStepAt](ReadArrays.lean#L74), [InputOperationEmitAtCounts](ReadArrays.lean#L81), [ReadArrayExecution](ReadArrays.lean#L91), [ReadArrayOutside](ReadArrays.lean#L102), [ReadArrayCounts](ReadArrays.lean#L112), [ReadArrayModelExecution](ReadArrays.lean#L124).

Proof locations: [proofs/ReadArrays.lean](../../proofs/Arithmetic/ReadArrays.lean)

Direct project dependencies: [specs/FineCounts.lean](FineCounts.lean), [specs/LinearCounts.lean](LinearCounts.lean)

Direct dependents: [proofs/ReadArrays.lean](../../proofs/Arithmetic/ReadArrays.lean), [specs/2609.11588/OctonionInput.lean](../2609.11588/OctonionInput.lean), [specs/StagedArrays.lean](StagedArrays.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/ReadArrays.lean](../../proofs/Arithmetic/ReadArrays.lean).

Verifies **7** exact specification aliases: [InputOperationReadCongruence](ReadArrays.lean#L68), [InputOperationStepAt](ReadArrays.lean#L74), [InputOperationEmitAtCounts](ReadArrays.lean#L81), [ReadArrayExecution](ReadArrays.lean#L91), [ReadArrayOutside](ReadArrays.lean#L102), [ReadArrayCounts](ReadArrays.lean#L112), [ReadArrayModelExecution](ReadArrays.lean#L124).

Direct project dependencies: [proofs/FineCounts.lean](../../proofs/Arithmetic/FineCounts.lean), [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [specs/ReadArrays.lean](ReadArrays.lean)

Direct dependents: [proofs/2609.11588/OctonionInput.lean](../../proofs/2609.11588/OctonionInput.lean), [proofs/StagedArrays.lean](../../proofs/Arithmetic/StagedArrays.lean), [proofs.lean](../../proofs.lean)

<a id="file-26"></a>
### 26. RowPrograms

**Purpose:** Scalar expansion of coefficient-valued instruction schedules.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), Algorithm `alg:signed` and Proposition `prop:central-correctness`. One shared child frame evaluates one row product at a time. Every operation first writes a temporary row and then copies it to its destination, so even an aliased source/destination is safe. Copies and zero assignments cost no arithmetic.

**Specification file:** [specs/Arithmetic/RowPrograms.lean](RowPrograms.lean).

Definitions and structures: [RowRegisters](RowPrograms.lean#L27), [RowPool](RowPrograms.lean#L31), [rowConstants](RowPrograms.lean#L35), [rowAddress](RowPrograms.lean#L39), [rowTemporary](RowPrograms.lean#L47), [Instruction](RowPrograms.lean#L51), [rowLinearOperation](RowPrograms.lean#L57), [rowLinear](RowPrograms.lean#L69), [rowProduct](RowPrograms.lean#L77), [rowSave](RowPrograms.lean#L84), [rowInstruction](RowPrograms.lean#L92), [rowSchedule](RowPrograms.lean#L100), [rowProgram](RowPrograms.lean#L106).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [RowPreparationCorrect](RowPrograms.lean#L115), [RowSaveCorrect](RowPrograms.lean#L128), [RowInstructionCorrect](RowPrograms.lean#L136), [RowProgramCorrect](RowPrograms.lean#L145), [RowInstructionCost](RowPrograms.lean#L153), [RowProgramCost](RowPrograms.lean#L160), [RowProgramStorage](RowPrograms.lean#L166).

Proof locations: [proofs/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean)

Direct project dependencies: [specs/CoefficientExtension.lean](CoefficientExtension.lean), [specs/Counts.lean](Counts.lean), [specs/Tabulation.lean](Tabulation.lean)

Direct dependents: [proofs/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean), [specs/RowSeparation.lean](RowSeparation.lean), [specs/LoopAlgebras/CentralAlgorithm.lean](../LoopAlgebras/CentralAlgorithm.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean).

Verifies **7** exact specification aliases: [RowPreparationCorrect](RowPrograms.lean#L115), [RowSaveCorrect](RowPrograms.lean#L128), [RowInstructionCorrect](RowPrograms.lean#L136), [RowProgramCorrect](RowPrograms.lean#L145), [RowInstructionCost](RowPrograms.lean#L153), [RowProgramCost](RowPrograms.lean#L160), [RowProgramStorage](RowPrograms.lean#L166).

Direct project dependencies: [proofs/CoefficientExtension.lean](../../proofs/Arithmetic/CoefficientExtension.lean), [proofs/Counts.lean](../../proofs/Arithmetic/Counts.lean), [proofs/Separation.lean](../../proofs/Arithmetic/Separation.lean), [proofs/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean), [specs/RowPrograms.lean](RowPrograms.lean)

Direct dependents: [proofs/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/LoopAlgebras/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean), [proofs.lean](../../proofs.lean)

<a id="file-27"></a>
### 27. CoordinateForms

**Purpose:** Distinct required coordinate sums and differences.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10. The input factors require one sum for each independent real/imaginary coordinate pair. The transposed output blocks require both the sum and difference for each pair. All these forms are nonzero, pairwise distinct up to fixed scaling, and unavailable up to scaling from a single input coordinate or the initial zero. This verifies the independence conditions of the source's new-form argument.

**Specification file:** [specs/Arithmetic/CoordinateForms.lean](CoordinateForms.lean).

Definitions and structures: [coordinatePairForm](CoordinateForms.lean#L30), [coordinateInputForms](CoordinateForms.lean#L35).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [CoordinatePairFormNonzero](CoordinateForms.lean#L41), [CoordinatePairFormsDistinct](CoordinateForms.lean#L45), [CoordinatePairFormNotInput](CoordinateForms.lean#L50), [CoordinatePairFormsInitiallyAbsent](CoordinateForms.lean#L55).

Proof locations: [proofs/CoordinateForms.lean](../../proofs/Arithmetic/CoordinateForms.lean)

Direct project dependencies: [specs/NewForms.lean](NewForms.lean)

Direct dependents: [proofs/CoordinateForms.lean](../../proofs/Arithmetic/CoordinateForms.lean), [specs/CoordinateFormPrograms.lean](CoordinateFormPrograms.lean), [specs/LinearFormPrograms.lean](LinearFormPrograms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/CoordinateForms.lean](../../proofs/Arithmetic/CoordinateForms.lean).

Verifies **4** exact specification aliases: [CoordinatePairFormNonzero](CoordinateForms.lean#L41), [CoordinatePairFormsDistinct](CoordinateForms.lean#L45), [CoordinatePairFormNotInput](CoordinateForms.lean#L50), [CoordinatePairFormsInitiallyAbsent](CoordinateForms.lean#L55).

Direct project dependencies: [proofs/NewForms.lean](../../proofs/Arithmetic/NewForms.lean), [specs/CoordinateForms.lean](CoordinateForms.lean)

Direct dependents: [proofs/LinearFormPrograms.lean](../../proofs/Arithmetic/LinearFormPrograms.lean), [proofs.lean](../../proofs.lean)

<a id="file-28"></a>
### 28. LinearGraphPaths

**Purpose:** Weighted path reversal in the transposition argument.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 3 and the proof of Theorem 1, printed pp. 4–6. A path with `n` edges is an array of `n+1` vertices. Its validity checks each consecutive edge in the nonzero support, and its weight is the product of their labels. A zero-edge path has weight one. Reversing the array while reversing the graph preserves validity and weight over the source commutative coefficient ring; endpoints exchange. These facts supply the path bijection used for transposing the associated matrix.

**Specification file:** [specs/Arithmetic/LinearGraphPaths.lean](LinearGraphPaths.lean).

Exact cited-source witnesses in this file:

- [Lemma 1](../../sources/literature/KKB1986/paper.pdf#page=4): [LinearPathLengthBound](LinearGraphPaths.lean#L82).
- [Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6): [LinearPathReverseWeight](LinearGraphPaths.lean#L66).

Definitions and structures: [linearPathValid](LinearGraphPaths.lean#L32), [linearPathWeight](LinearGraphPaths.lean#L37), [linearPathReverse](LinearGraphPaths.lean#L41).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [LinearPathWeightZero](LinearGraphPaths.lean#L47), [LinearPathReverseInvolution](LinearGraphPaths.lean#L51), [LinearPathReverseEndpoints](LinearGraphPaths.lean#L55), [LinearPathReverseValidity](LinearGraphPaths.lean#L61), [LinearPathReverseWeight](LinearGraphPaths.lean#L66), [LinearPathReachability](LinearGraphPaths.lean#L71), [LinearPathInjective](LinearGraphPaths.lean#L77), [LinearPathLengthBound](LinearGraphPaths.lean#L82).

Proof locations: [proofs/LinearGraphPaths.lean](../../proofs/Arithmetic/LinearGraphPaths.lean)

Direct project dependencies: [specs/LinearGraphCounts.lean](LinearGraphCounts.lean)

Direct dependents: [proofs/LinearGraphPaths.lean](../../proofs/Arithmetic/LinearGraphPaths.lean), [specs/LinearGraphPathSums.lean](LinearGraphPathSums.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphPaths.lean](../../proofs/Arithmetic/LinearGraphPaths.lean).

Exact cited-source witnesses in this file:

- [Lemma 1](../../sources/literature/KKB1986/paper.pdf#page=4): [LinearPathLengthBound](LinearGraphPaths.lean#L82).
- [Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6): [LinearPathReverseWeight](LinearGraphPaths.lean#L66).

Verifies **8** exact specification aliases: [LinearPathWeightZero](LinearGraphPaths.lean#L47), [LinearPathReverseInvolution](LinearGraphPaths.lean#L51), [LinearPathReverseEndpoints](LinearGraphPaths.lean#L55), [LinearPathReverseValidity](LinearGraphPaths.lean#L61), [LinearPathReverseWeight](LinearGraphPaths.lean#L66), [LinearPathReachability](LinearGraphPaths.lean#L71), [LinearPathInjective](LinearGraphPaths.lean#L77), [LinearPathLengthBound](LinearGraphPaths.lean#L82).

Direct project dependencies: [proofs/LinearGraphCounts.lean](../../proofs/Arithmetic/LinearGraphCounts.lean), [specs/LinearGraphPaths.lean](LinearGraphPaths.lean)

Direct dependents: [proofs/LinearGraphPathSums.lean](../../proofs/Arithmetic/LinearGraphPathSums.lean), [proofs.lean](../../proofs.lean)

<a id="file-29"></a>
### 29. Ports

**Purpose:** Free fixed selection of program input and output coordinates.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the standard-coordinate convention of Algorithm `alg:multiplication`, equations `eq:imaginary-splitting` and `eq:general-fusion`, and Proposition `prop:workspace`. Coordinate selection and copies add no arithmetic. The wrapper below executes a complete initialized actual child, then copies the selected outputs. Its full child frame and shared pool are counted. Selection may repeat coordinates.

**Specification file:** [specs/Arithmetic/Ports.lean](Ports.lean).

Definitions and structures: [selectedInputs](Ports.lean#L27), [selectProgram](Ports.lean#L32).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [SelectedPlacement](Ports.lean#L40), [SelectProgramCorrect](Ports.lean#L45), [SelectProgramCounts](Ports.lean#L52), [SelectProgramSeparated](Ports.lean#L62).

Proof locations: [proofs/Ports.lean](../../proofs/Arithmetic/Ports.lean)

Direct project dependencies: [specs/BatchedCalls.lean](BatchedCalls.lean)

Direct dependents: [proofs/Ports.lean](../../proofs/Arithmetic/Ports.lean), [specs/2609.11588/PackedKernel.lean](../2609.11588/PackedKernel.lean), [specs/Composition.lean](Composition.lean), [specs/FinePorts.lean](FinePorts.lean), [specs/LoopAlgebras/CentralAlgorithm.lean](../LoopAlgebras/CentralAlgorithm.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Ports.lean](../../proofs/Arithmetic/Ports.lean).

Verifies **4** exact specification aliases: [SelectedPlacement](Ports.lean#L40), [SelectProgramCorrect](Ports.lean#L45), [SelectProgramCounts](Ports.lean#L52), [SelectProgramSeparated](Ports.lean#L62).

Direct project dependencies: [proofs/BatchedCalls.lean](../../proofs/Arithmetic/BatchedCalls.lean), [specs/Ports.lean](Ports.lean)

Direct dependents: [proofs/2609.11588/PackedKernel.lean](../../proofs/2609.11588/PackedKernel.lean), [proofs/Composition.lean](../../proofs/Arithmetic/Composition.lean), [proofs/FinePorts.lean](../../proofs/Arithmetic/FinePorts.lean), [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs/LoopAlgebras/CentralAlgorithm.lean](../../proofs/LoopAlgebras/CentralAlgorithm.lean), [proofs.lean](../../proofs.lean)

<a id="file-30"></a>
### 30. RowSeparation

**Purpose:** Separated products of the expanded row program.

Source: [sources/quasilinear-loop-algebras/main.tex](../../sources/quasilinear-loop-algebras/main.tex), the proof of Proposition `prop:central-correctness`, last paragraph: the products of Algorithm `alg:signed` are the `p_m` products inside each of the `p_n` inner evaluations, and their factors are linear forms in the row factors `L̃_i(d)` and `M̃_i(d')`, hence linear in `x` and in `y`.

When the outer scalar program has separated products and the inner program has separated products and computes a bilinear map, every multiplication of the expanded row program multiplies a linear form in the first operand array by a linear form in the second.

**Specification file:** [specs/Arithmetic/RowSeparation.lean](RowSeparation.lean).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [RowProgramSeparated](RowSeparation.lean#L34), [RowInstructionProducts](RowSeparation.lean#L42), [RowProgramProducts](RowSeparation.lean#L48).

Proof locations: [proofs/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean)

Direct project dependencies: [specs/RowPrograms.lean](RowPrograms.lean), [specs/Separation.lean](Separation.lean)

Direct dependents: [proofs/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/RowSeparation.lean](../../proofs/Arithmetic/RowSeparation.lean).

Verifies **3** exact specification aliases: [RowInstructionProducts](RowSeparation.lean#L42), [RowProgramProducts](RowSeparation.lean#L48), [RowProgramSeparated](RowSeparation.lean#L34).

Direct project dependencies: [proofs/CoefficientExtension.lean](../../proofs/Arithmetic/CoefficientExtension.lean), [proofs/Frames.lean](../../proofs/Arithmetic/Frames.lean), [proofs/RowPrograms.lean](../../proofs/Arithmetic/RowPrograms.lean), [proofs/Schedules.lean](../../proofs/Arithmetic/Schedules.lean), [proofs/Separation.lean](../../proofs/Arithmetic/Separation.lean), [proofs/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean), [specs/RowSeparation.lean](RowSeparation.lean)

Direct dependents: [proofs/LoopAlgebras/AlgorithmResources.lean](../../proofs/LoopAlgebras/AlgorithmResources.lean), [proofs.lean](../../proofs.lean)

<a id="file-31"></a>
### 31. StagedArrays

**Purpose:** Executed row schedules in dependency order.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1, the ordered evaluation of its input forms, cross products and output reconstruction. A register's integer level records the source stage where it is assigned. Each row may read original inputs and strictly earlier register levels. The compiler emits each row once, in increasing level order, and the lemmas below verify actual sequential execution and exact instruction counts.

**Specification file:** [specs/Arithmetic/StagedArrays.lean](StagedArrays.lean).

Definitions and structures: [ArrayEarlierReads](StagedArrays.lean#L28), [levelArray](StagedArrays.lean#L34), [stagedArray](StagedArrays.lean#L42).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [LevelArrayFrozen](StagedArrays.lean#L51), [StagedArrayPrefixCorrect](StagedArrays.lean#L59), [StagedArrayCorrect](StagedArrays.lean#L71), [StagedArrayCounter](StagedArrays.lean#L84).

Proof locations: [proofs/StagedArrays.lean](../../proofs/Arithmetic/StagedArrays.lean)

Direct project dependencies: [specs/ReadArrays.lean](ReadArrays.lean)

Direct dependents: [proofs/StagedArrays.lean](../../proofs/Arithmetic/StagedArrays.lean), [specs/2609.11588/OctonionReconstruction.lean](../2609.11588/OctonionReconstruction.lean), [specs/ComplexFusion.lean](ComplexFusion.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/StagedArrays.lean](../../proofs/Arithmetic/StagedArrays.lean).

Verifies **4** exact specification aliases: [LevelArrayFrozen](StagedArrays.lean#L51), [StagedArrayPrefixCorrect](StagedArrays.lean#L59), [StagedArrayCorrect](StagedArrays.lean#L71), [StagedArrayCounter](StagedArrays.lean#L84).

Direct project dependencies: [proofs/ReadArrays.lean](../../proofs/Arithmetic/ReadArrays.lean), [specs/StagedArrays.lean](StagedArrays.lean)

Direct dependents: [proofs/2609.11588/OctonionReconstruction.lean](../../proofs/2609.11588/OctonionReconstruction.lean), [proofs/2609.11588/StandardComplexLinear.lean](../../proofs/2609.11588/StandardComplexLinear.lean), [proofs/ComplexFusion.lean](../../proofs/Arithmetic/ComplexFusion.lean), [proofs.lean](../../proofs.lean)

<a id="file-32"></a>
### 32. Composition

**Purpose:** Composition of actual complete arithmetic programs.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), Algorithm `alg:multiplication`, the successive inclusion, recursive evaluation and projection stages of the base-ring root, and Proposition `prop:workspace`.

Both programs below execute their actual instruction lists in disjoint complete initialized frames. Fixed pools occur once. Connecting their ports and copying results costs no arithmetic, but every frame, saved output and initialization zero is included in storage.

**Specification file:** [specs/Arithmetic/Composition.lean](Composition.lean).

Definitions and structures: [CompositionRegisters](Composition.lean#L29), [CompositionPool](Composition.lean#L33), [compositionSecondInputs](Composition.lean#L40), [compositionConstants](Composition.lean#L44), [compositionFirstCall](Composition.lean#L48), [compositionSecondCall](Composition.lean#L52), [compositionSchedule](Composition.lean#L57), [composeProgram](Composition.lean#L62).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [CompositionPlacements](Composition.lean#L69), [CompositionScheduleCorrect](Composition.lean#L75), [ComposeProgramCorrect](Composition.lean#L82), [ComposeProgramCounts](Composition.lean#L87), [ComposeSeparatedPostLinear](Composition.lean#L96), [ComposeSeparatedPreLinear](Composition.lean#L104).

Proof locations: [proofs/Composition.lean](../../proofs/Arithmetic/Composition.lean)

Direct project dependencies: [specs/Bilinear.lean](Bilinear.lean), [specs/Ports.lean](Ports.lean)

Direct dependents: [proofs/Composition.lean](../../proofs/Arithmetic/Composition.lean), [specs/2609.11588/OctonionLeafProgram.lean](../2609.11588/OctonionLeafProgram.lean), [specs/2609.11588/UnitCoordinates.lean](../2609.11588/UnitCoordinates.lean), [specs/FineFrames.lean](FineFrames.lean), [specs/Joins.lean](Joins.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Composition.lean](../../proofs/Arithmetic/Composition.lean).

Verifies **6** exact specification aliases: [CompositionPlacements](Composition.lean#L69), [CompositionScheduleCorrect](Composition.lean#L75), [ComposeProgramCorrect](Composition.lean#L82), [ComposeProgramCounts](Composition.lean#L87), [ComposeSeparatedPostLinear](Composition.lean#L96), [ComposeSeparatedPreLinear](Composition.lean#L104).

Direct project dependencies: [proofs/Ports.lean](../../proofs/Arithmetic/Ports.lean), [specs/Composition.lean](Composition.lean)

Direct dependents: [proofs/2609.11588/OctonionLeafProgram.lean](../../proofs/2609.11588/OctonionLeafProgram.lean), [proofs/2609.11588/UnitCoordinates.lean](../../proofs/2609.11588/UnitCoordinates.lean), [proofs/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean), [proofs/Joins.lean](../../proofs/Arithmetic/Joins.lean), [proofs.lean](../../proofs.lean)

<a id="file-33"></a>
### 33. CoordinateFormPrograms

**Purpose:** Attaining the required sum and sum/difference costs.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10. Directly forming `q` input sums costs `q` additions; directly forming the `2q` transposed sum/difference forms costs `2q`. These literal tabulated programs attain those costs without any variable or fixed product. The transposed block's repeated and signed copies can therefore read these forms without further addition or subtraction.

**Specification file:** [specs/Arithmetic/CoordinateFormPrograms.lean](CoordinateFormPrograms.lean).

Definitions and structures: [coordinateSumProgram](CoordinateFormPrograms.lean#L29), [coordinatePairRow](CoordinateFormPrograms.lean#L34), [coordinatePairProgram](CoordinateFormPrograms.lean#L38).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [CoordinateSumProgramCorrect](CoordinateFormPrograms.lean#L45), [CoordinateSumProgramCounts](CoordinateFormPrograms.lean#L49), [CoordinatePairProgramCorrect](CoordinateFormPrograms.lean#L58), [CoordinatePairProgramCounts](CoordinateFormPrograms.lean#L62).

Proof locations: [proofs/CoordinateFormPrograms.lean](../../proofs/Arithmetic/CoordinateFormPrograms.lean)

Direct project dependencies: [specs/CoordinateForms.lean](CoordinateForms.lean), [specs/FineTabulation.lean](FineTabulation.lean), [specs/Tabulation.lean](Tabulation.lean)

Direct dependents: [proofs/CoordinateFormPrograms.lean](../../proofs/Arithmetic/CoordinateFormPrograms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/CoordinateFormPrograms.lean](../../proofs/Arithmetic/CoordinateFormPrograms.lean).

Verifies **4** exact specification aliases: [CoordinateSumProgramCorrect](CoordinateFormPrograms.lean#L45), [CoordinateSumProgramCounts](CoordinateFormPrograms.lean#L49), [CoordinatePairProgramCorrect](CoordinateFormPrograms.lean#L58), [CoordinatePairProgramCounts](CoordinateFormPrograms.lean#L62).

Direct project dependencies: [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/Tabulation.lean](../../proofs/Arithmetic/Tabulation.lean), [specs/CoordinateFormPrograms.lean](CoordinateFormPrograms.lean)

Direct dependents: [proofs.lean](../../proofs.lean)

<a id="file-34"></a>
### 34. LinearFormPrograms

**Purpose:** Addition lower bounds for linear straight-line programs.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10. The linear programs in that proposition allow copies, reuse and free fixed real scalings, with one charge per binary addition or subtraction. The semantic instruction trace below records every generated linear form, so earlier values can be reused arbitrarily. Zero initialization is free. The new-form bound applies to any such trace, independently of its chosen temporary storage or order of intermediate values.

**Specification file:** [specs/Arithmetic/LinearFormPrograms.lean](LinearFormPrograms.lean).

Definitions and structures: [LinearFormProgram](LinearFormPrograms.lean#L30).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [GeneratedFormCountBound](LinearFormPrograms.lean#L49), [GeneratedFormAdditionLowerBound](LinearFormPrograms.lean#L58), [CoordinateSumAdditionLowerBound](LinearFormPrograms.lean#L68), [CoordinatePairAdditionLowerBound](LinearFormPrograms.lean#L77).

Proof locations: [proofs/LinearFormPrograms.lean](../../proofs/Arithmetic/LinearFormPrograms.lean)

Direct project dependencies: [specs/CoordinateForms.lean](CoordinateForms.lean)

Direct dependents: [proofs/LinearFormPrograms.lean](../../proofs/Arithmetic/LinearFormPrograms.lean), [specs/FusionOutputMatrix.lean](FusionOutputMatrix.lean), [specs/LinearFormCombinations.lean](LinearFormCombinations.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearFormPrograms.lean](../../proofs/Arithmetic/LinearFormPrograms.lean).

Verifies **4** exact specification aliases: [GeneratedFormCountBound](LinearFormPrograms.lean#L49), [GeneratedFormAdditionLowerBound](LinearFormPrograms.lean#L58), [CoordinateSumAdditionLowerBound](LinearFormPrograms.lean#L68), [CoordinatePairAdditionLowerBound](LinearFormPrograms.lean#L77).

Direct project dependencies: [proofs/CoordinateForms.lean](../../proofs/Arithmetic/CoordinateForms.lean), [specs/LinearFormPrograms.lean](LinearFormPrograms.lean)

Direct dependents: [proofs/FusionOutputMatrix.lean](../../proofs/Arithmetic/FusionOutputMatrix.lean), [proofs.lean](../../proofs.lean)

<a id="file-35"></a>
### 35. LinearGraphPathSums

**Purpose:** Finite weighted path sums and matrix transposition.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 3, Lemma 2 and Theorem 1, printed pp. 4–6. In an acyclic graph on `|V|` vertices, the preceding path-length bound shows that every path is represented among arrays with fewer than `|V|` edges. The finite path sums below implement Lemma 2's matrix coefficient formula. Reversal gives its transpose identity.

This is the path-sum representation of the matrix. Its link to Definition 2's recursively evaluated vertex forms is a separate semantic obligation, rather than an assumed theorem.

**Specification file:** [specs/Arithmetic/LinearGraphPathSums.lean](LinearGraphPathSums.lean).

Exact cited-source witnesses in this file:

- [Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6): [LinearGraphPathMatrixTranspose](LinearGraphPathSums.lean#L85).

Definitions and structures: [LinearGraphPathData](LinearGraphPathSums.lean#L33), [linearGraphPathReverse](LinearGraphPathSums.lean#L37), [linearGraphPaths](LinearGraphPathSums.lean#L42), [linearGraphPathCoefficient](LinearGraphPathSums.lean#L49), [linearGraphPathMatrix](LinearGraphPathSums.lean#L59).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [LinearGraphPathReverseInvolution](LinearGraphPathSums.lean#L67), [LinearGraphPathReverseMembership](LinearGraphPathSums.lean#L72), [LinearGraphPathCoefficientTranspose](LinearGraphPathSums.lean#L80), [LinearGraphPathMatrixTranspose](LinearGraphPathSums.lean#L85).

Proof locations: [proofs/LinearGraphPathSums.lean](../../proofs/Arithmetic/LinearGraphPathSums.lean)

Direct project dependencies: [specs/LinearGraphPaths.lean](LinearGraphPaths.lean)

Direct dependents: [proofs/LinearGraphPathSums.lean](../../proofs/Arithmetic/LinearGraphPathSums.lean), [specs/LinearGraphPathAppend.lean](LinearGraphPathAppend.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphPathSums.lean](../../proofs/Arithmetic/LinearGraphPathSums.lean).

Exact cited-source witnesses in this file:

- [Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6): [LinearGraphPathMatrixTranspose](LinearGraphPathSums.lean#L85).

Verifies **4** exact specification aliases: [LinearGraphPathReverseInvolution](LinearGraphPathSums.lean#L67), [LinearGraphPathReverseMembership](LinearGraphPathSums.lean#L72), [LinearGraphPathCoefficientTranspose](LinearGraphPathSums.lean#L80), [LinearGraphPathMatrixTranspose](LinearGraphPathSums.lean#L85).

Direct project dependencies: [proofs/LinearGraphPaths.lean](../../proofs/Arithmetic/LinearGraphPaths.lean), [specs/LinearGraphPathSums.lean](LinearGraphPathSums.lean)

Direct dependents: [proofs/LinearGraphPathAppend.lean](../../proofs/Arithmetic/LinearGraphPathAppend.lean), [proofs.lean](../../proofs.lean)

<a id="file-36"></a>
### 36. FineFrames

**Purpose:** Fine counts through actual program assembly and composition.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 3.1 and Proposition 4.2, the successive actual arithmetic stages and recursive calls. Register enumeration, result copies and call initialization preserve the fine counters, with coefficient values checked under each pool embedding.

**Specification file:** [specs/Arithmetic/FineFrames.lean](FineFrames.lean).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [FineAssembleProgramCounts](FineFrames.lean#L27), [FinePlacedCallCounts](FineFrames.lean#L37), [FineComposeProgramCounts](FineFrames.lean#L47).

Proof locations: [proofs/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean)

Direct project dependencies: [specs/Composition.lean](Composition.lean), [specs/FineCounts.lean](FineCounts.lean)

Direct dependents: [proofs/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean), [specs/2609.11588/CariowFinal.lean](../2609.11588/CariowFinal.lean), [specs/2609.11588/OctonionInput.lean](../2609.11588/OctonionInput.lean), [specs/FinePools.lean](FinePools.lean), [specs/ProductResources.lean](ProductResources.lean), [specs/LoopAlgebras/XorFine.lean](../LoopAlgebras/XorFine.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean).

Verifies **3** exact specification aliases: [FineAssembleProgramCounts](FineFrames.lean#L27), [FinePlacedCallCounts](FineFrames.lean#L37), [FineComposeProgramCounts](FineFrames.lean#L47).

Direct project dependencies: [proofs/Composition.lean](../../proofs/Arithmetic/Composition.lean), [proofs/FineCounts.lean](../../proofs/Arithmetic/FineCounts.lean), [specs/FineFrames.lean](FineFrames.lean)

Direct dependents: [proofs/2609.11588/OctonionInput.lean](../../proofs/2609.11588/OctonionInput.lean), [proofs/2609.11588/OctonionLeafProgram.lean](../../proofs/2609.11588/OctonionLeafProgram.lean), [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [proofs/ProductResources.lean](../../proofs/Arithmetic/ProductResources.lean), [proofs/LoopAlgebras/XorFine.lean](../../proofs/LoopAlgebras/XorFine.lean), [proofs.lean](../../proofs.lean)

<a id="file-37"></a>
### 37. FusionOutputMatrix

**Purpose:** The independent-product fusion output matrix and its transpose.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10, the blocks `W_{B,j}` and their transposes. `row t` is the unique real output receiving elementary product `t`, and `ε_t` is its nonzero fixed sign. The three copies of the product family are ordered `Δ,Ω,W`. Output components are ordered real then imaginary. Surjectivity of `row` says each real output has at least one elementary product, as in the source's counts `r_j=2` or `r_j=2m` with `m≥1`.

**Specification file:** [specs/Arithmetic/FusionOutputMatrix.lean](FusionOutputMatrix.lean).

Definitions and structures: [fusionOutputWeight](FusionOutputMatrix.lean#L30), [fusionOutputMatrix](FusionOutputMatrix.lean#L36), [fusionTransposeForm](FusionOutputMatrix.lean#L41).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [FusionTransposeFormEvaluation](FusionOutputMatrix.lean#L49), [FusionTransposePairForms](FusionOutputMatrix.lean#L56), [FusionOutputNoZeroRowsColumns](FusionOutputMatrix.lean#L64), [FusionTransposeAdditionLowerBound](FusionOutputMatrix.lean#L72).

Proof locations: [proofs/FusionOutputMatrix.lean](../../proofs/Arithmetic/FusionOutputMatrix.lean)

Direct project dependencies: [specs/LinearFormPrograms.lean](LinearFormPrograms.lean)

Direct dependents: [proofs/FusionOutputMatrix.lean](../../proofs/Arithmetic/FusionOutputMatrix.lean), [specs/2609.11588/NonrecursiveOutputMatrix.lean](../2609.11588/NonrecursiveOutputMatrix.lean), [specs/FusionGraphLowerBound.lean](FusionGraphLowerBound.lean), [specs/FusionOutputEvaluation.lean](FusionOutputEvaluation.lean), [specs/FusionTransposePrograms.lean](FusionTransposePrograms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FusionOutputMatrix.lean](../../proofs/Arithmetic/FusionOutputMatrix.lean).

Verifies **4** exact specification aliases: [FusionTransposeFormEvaluation](FusionOutputMatrix.lean#L49), [FusionTransposePairForms](FusionOutputMatrix.lean#L56), [FusionOutputNoZeroRowsColumns](FusionOutputMatrix.lean#L64), [FusionTransposeAdditionLowerBound](FusionOutputMatrix.lean#L72).

Direct project dependencies: [proofs/LinearFormPrograms.lean](../../proofs/Arithmetic/LinearFormPrograms.lean), [specs/FusionOutputMatrix.lean](FusionOutputMatrix.lean)

Direct dependents: [proofs/2609.11588/NonrecursiveOutputMatrix.lean](../../proofs/2609.11588/NonrecursiveOutputMatrix.lean), [proofs/FusionGraphLowerBound.lean](../../proofs/Arithmetic/FusionGraphLowerBound.lean), [proofs/FusionTransposePrograms.lean](../../proofs/Arithmetic/FusionTransposePrograms.lean), [proofs.lean](../../proofs.lean)

<a id="file-38"></a>
### 38. Joins

**Purpose:** Two actual computations sharing the original read-only inputs.

Source: [sources/2609.11588/main.tex](../../sources/2609.11588/main.tex), the independent nonrecursive and recursive parts of `AltR_n` in Algorithm `alg:multiplication`, Corollary `cor:one-call`, and Proposition `prop:workspace`. Both programs execute sequentially in disjoint complete initialized frames; the first result survives the second call. The joined output contains both actual results and costs only free copies beyond the two complete instruction lists. All saved outputs and pools count.

**Specification file:** [specs/Arithmetic/Joins.lean](Joins.lean).

Definitions and structures: [JoinRegisters](Joins.lean#L27), [JoinPool](Joins.lean#L31), [joinConstants](Joins.lean#L38), [joinFirstCall](Joins.lean#L42), [joinSecondCall](Joins.lean#L46), [joinSchedule](Joins.lean#L50), [joinOutputs](Joins.lean#L54), [joinProgram](Joins.lean#L58).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [JoinPlacements](Joins.lean#L66), [JoinScheduleCorrect](Joins.lean#L72), [JoinProgramCorrect](Joins.lean#L79), [JoinProgramCounts](Joins.lean#L84), [JoinProgramSeparated](Joins.lean#L94).

Proof locations: [proofs/Joins.lean](../../proofs/Arithmetic/Joins.lean)

Direct project dependencies: [specs/Composition.lean](Composition.lean)

Direct dependents: [proofs/Joins.lean](../../proofs/Arithmetic/Joins.lean), [specs/2609.11588/SharpOneRoot.lean](../2609.11588/SharpOneRoot.lean), [specs/FineJoins.lean](FineJoins.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/Joins.lean](../../proofs/Arithmetic/Joins.lean).

Verifies **5** exact specification aliases: [JoinPlacements](Joins.lean#L66), [JoinScheduleCorrect](Joins.lean#L72), [JoinProgramCorrect](Joins.lean#L79), [JoinProgramCounts](Joins.lean#L84), [JoinProgramSeparated](Joins.lean#L94).

Direct project dependencies: [proofs/Composition.lean](../../proofs/Arithmetic/Composition.lean), [specs/Joins.lean](Joins.lean)

Direct dependents: [proofs/2609.11588/SharpOneRoot.lean](../../proofs/2609.11588/SharpOneRoot.lean), [proofs/FineJoins.lean](../../proofs/Arithmetic/FineJoins.lean), [proofs.lean](../../proofs.lean)

<a id="file-39"></a>
### 39. LinearFormCombinations

**Purpose:** Implementing the graph's weighted predecessor sums.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 2 and Definition 6, printed pp. 4, 6. A vertex with `r > 0` incoming edges evaluates a weighted sum using `r-1` additions when scalar multiplications and copies are free. The statements below construct actual semantic linear-program traces, retaining every previously available form. Empty sums are freely zeroed.

**Specification file:** [specs/Arithmetic/LinearFormCombinations.lean](LinearFormCombinations.lean).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [LinearFormProgramRetainsInputs](LinearFormCombinations.lean#L29), [LinearFormProgramCombination](LinearFormCombinations.lean#L35), [LinearFormProgramCombinationBatch](LinearFormCombinations.lean#L46).

Proof locations: [proofs/LinearFormCombinations.lean](../../proofs/Arithmetic/LinearFormCombinations.lean)

Direct project dependencies: [specs/LinearFormPrograms.lean](LinearFormPrograms.lean)

Direct dependents: [proofs/LinearFormCombinations.lean](../../proofs/Arithmetic/LinearFormCombinations.lean), [specs/LinearGraphFormPrograms.lean](LinearGraphFormPrograms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearFormCombinations.lean](../../proofs/Arithmetic/LinearFormCombinations.lean).

Verifies **3** exact specification aliases: [LinearFormProgramRetainsInputs](LinearFormCombinations.lean#L29), [LinearFormProgramCombination](LinearFormCombinations.lean#L35), [LinearFormProgramCombinationBatch](LinearFormCombinations.lean#L46).

Direct project dependencies: [specs/LinearFormCombinations.lean](LinearFormCombinations.lean)

Direct dependents: [proofs/LinearGraphFormPrograms.lean](../../proofs/Arithmetic/LinearGraphFormPrograms.lean), [proofs/LinearMatrixPrograms.lean](../../proofs/Arithmetic/LinearMatrixPrograms.lean), [proofs.lean](../../proofs.lean)

<a id="file-40"></a>
### 40. LinearGraphPathAppend

**Purpose:** Splitting a graph path at its final edge.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 3 and Lemma 1, printed pp. 4–5. The recursive evaluation at a vertex sums over its incoming edges. The corresponding path recursion removes the last vertex of each nonempty path, or appends one outgoing edge to a prefix. These definitions and identities retain the literal finite vertex arrays used in the already specified weighted path sums.

**Specification file:** [specs/Arithmetic/LinearGraphPathAppend.lean](LinearGraphPathAppend.lean).

Definitions and structures: [linearGraphPathAppend](LinearGraphPathAppend.lean#L30), [linearGraphPathPrefix](LinearGraphPathAppend.lean#L37).

Exact statement coverage: **8/8** aliases have proofs.

Statements: [LinearPathAppendValidity](LinearGraphPathAppend.lean#L46), [LinearPathAppendWeight](LinearGraphPathAppend.lean#L53), [LinearGraphPathAppendBound](LinearGraphPathAppend.lean#L60), [LinearGraphPathAppendMembership](LinearGraphPathAppend.lean#L67), [LinearGraphPathPrefixMembership](LinearGraphPathAppend.lean#L75), [LinearGraphPathPrefixAppend](LinearGraphPathAppend.lean#L83), [LinearGraphPathAppendPrefix](LinearGraphPathAppend.lean#L89), [LinearGraphPathPrefixLength](LinearGraphPathAppend.lean#L94).

Proof locations: [proofs/LinearGraphPathAppend.lean](../../proofs/Arithmetic/LinearGraphPathAppend.lean)

Direct project dependencies: [specs/LinearGraphPathSums.lean](LinearGraphPathSums.lean)

Direct dependents: [proofs/LinearGraphPathAppend.lean](../../proofs/Arithmetic/LinearGraphPathAppend.lean), [specs/LinearGraphPathRecurrence.lean](LinearGraphPathRecurrence.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphPathAppend.lean](../../proofs/Arithmetic/LinearGraphPathAppend.lean).

Verifies **8** exact specification aliases: [LinearPathAppendValidity](LinearGraphPathAppend.lean#L46), [LinearPathAppendWeight](LinearGraphPathAppend.lean#L53), [LinearGraphPathAppendBound](LinearGraphPathAppend.lean#L60), [LinearGraphPathAppendMembership](LinearGraphPathAppend.lean#L67), [LinearGraphPathPrefixMembership](LinearGraphPathAppend.lean#L75), [LinearGraphPathPrefixAppend](LinearGraphPathAppend.lean#L83), [LinearGraphPathAppendPrefix](LinearGraphPathAppend.lean#L89), [LinearGraphPathPrefixLength](LinearGraphPathAppend.lean#L94).

Direct project dependencies: [proofs/LinearGraphPathSums.lean](../../proofs/Arithmetic/LinearGraphPathSums.lean), [specs/LinearGraphPathAppend.lean](LinearGraphPathAppend.lean)

Direct dependents: [proofs/LinearGraphPathRecurrence.lean](../../proofs/Arithmetic/LinearGraphPathRecurrence.lean), [proofs.lean](../../proofs.lean)

<a id="file-41"></a>
### 41. FinePools

**Purpose:** Fine accounting for free pools and reused batches.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1 and the complex-node count in Proposition 4.2. Standard-tower weights and signs belong to `0,1,-1`, so all their stored fixed products are free. Each complex nonrecursive map executes three real child calls, with copies and initialization uncharged. The statements below inspect the actual stored values and the actual emitted call lists, preserving the existing execution.

**Specification file:** [specs/Arithmetic/FinePools.lean](FinePools.lean).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [FineFreePoolSchedule](FinePools.lean#L30), [FineFreePoolProgram](FinePools.lean#L35), [FineCallPoolFree](FinePools.lean#L40), [FineMatrixPoolFree](FinePools.lean#L45), [FineBatchStepCounts](FinePools.lean#L53), [FineBatchScheduleCounts](FinePools.lean#L59), [FineBatchProgramCounts](FinePools.lean#L66).

Proof locations: [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean)

Direct project dependencies: [specs/BatchedCalls.lean](BatchedCalls.lean), [specs/EfficientMatrices.lean](EfficientMatrices.lean), [specs/FineFrames.lean](FineFrames.lean)

Direct dependents: [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [specs/2609.11588/DirectBenchmark.lean](../2609.11588/DirectBenchmark.lean), [specs/2609.11588/StandardBFine.lean](../2609.11588/StandardBFine.lean), [specs/2609.11588/StandardReconstructionFine.lean](../2609.11588/StandardReconstructionFine.lean), [specs/ComplexFusion.lean](ComplexFusion.lean), [specs/CopySums.lean](CopySums.lean), [specs/FineJoins.lean](FineJoins.lean), [specs/FinePorts.lean](FinePorts.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FinePools.lean](../../proofs/Arithmetic/FinePools.lean).

Verifies **7** exact specification aliases: [FineFreePoolSchedule](FinePools.lean#L30), [FineFreePoolProgram](FinePools.lean#L35), [FineCallPoolFree](FinePools.lean#L40), [FineMatrixPoolFree](FinePools.lean#L45), [FineBatchStepCounts](FinePools.lean#L53), [FineBatchScheduleCounts](FinePools.lean#L59), [FineBatchProgramCounts](FinePools.lean#L66).

Direct project dependencies: [proofs/BatchedCalls.lean](../../proofs/Arithmetic/BatchedCalls.lean), [proofs/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean), [specs/FinePools.lean](FinePools.lean)

Direct dependents: [proofs/2609.11588/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean), [proofs/2609.11588/StandardBFine.lean](../../proofs/2609.11588/StandardBFine.lean), [proofs/2609.11588/StandardReconstructionFine.lean](../../proofs/2609.11588/StandardReconstructionFine.lean), [proofs/ComplexFusion.lean](../../proofs/Arithmetic/ComplexFusion.lean), [proofs/CoordinateFormPrograms.lean](../../proofs/Arithmetic/CoordinateFormPrograms.lean), [proofs/CopySums.lean](../../proofs/Arithmetic/CopySums.lean), [proofs/FineJoins.lean](../../proofs/Arithmetic/FineJoins.lean), [proofs/FinePorts.lean](../../proofs/Arithmetic/FinePorts.lean), [proofs.lean](../../proofs.lean)

<a id="file-42"></a>
### 42. FusionOutputEvaluation

**Purpose:** Forward evaluation of the independent fusion matrix.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), equation (2.2) and Proposition 4.1, pp. 9–10. Each real evaluation sums its assigned signed product inputs. The full matrix then reconstructs the real output as `Δ-Ω` and the imaginary output as `W-Δ-Ω`. This verifies the forward matrix semantics on completely independent elementary-product values.

**Specification file:** [specs/Arithmetic/FusionOutputEvaluation.lean](FusionOutputEvaluation.lean).

Definitions and structures: [fusionRealOutputValue](FusionOutputEvaluation.lean#L27).

Exact statement coverage: **1/1** aliases have proofs.

Statements: [FusionOutputMatrixEvaluation](FusionOutputEvaluation.lean#L35).

Proof locations: [proofs/FusionOutputEvaluation.lean](../../proofs/Arithmetic/FusionOutputEvaluation.lean)

Direct project dependencies: [specs/FusionOutputMatrix.lean](FusionOutputMatrix.lean)

Direct dependents: [proofs/FusionOutputEvaluation.lean](../../proofs/Arithmetic/FusionOutputEvaluation.lean), [specs/2609.11588/NonrecursiveAdditionLowerBound.lean](../2609.11588/NonrecursiveAdditionLowerBound.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FusionOutputEvaluation.lean](../../proofs/Arithmetic/FusionOutputEvaluation.lean).

Verifies **1** exact specification aliases: [FusionOutputMatrixEvaluation](FusionOutputEvaluation.lean#L35).

Direct project dependencies: [specs/FusionOutputEvaluation.lean](FusionOutputEvaluation.lean)

Direct dependents: [proofs/2609.11588/NonrecursiveAdditionLowerBound.lean](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean), [proofs.lean](../../proofs.lean)

<a id="file-43"></a>
### 43. LinearGraphPathRecurrence

**Purpose:** The last-edge recurrence for weighted path sums.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 2, Definition 3 and Lemma 1, printed pp. 4–5. A path into a vertex is either the singleton path at that vertex or a prefix followed by one incoming edge. This disjoint decomposition gives the coefficient recurrence needed to identify the finite path sums with recursive vertex evaluation.

**Specification file:** [specs/Arithmetic/LinearGraphPathRecurrence.lean](LinearGraphPathRecurrence.lean).

Definitions and structures: [linearGraphEmptyPath](LinearGraphPathRecurrence.lean#L27), [linearGraphPathExtensions](LinearGraphPathRecurrence.lean#L33).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [LinearGraphEmptyPathMembership](LinearGraphPathRecurrence.lean#L43), [LinearGraphEmptyPathCharacterization](LinearGraphPathRecurrence.lean#L48), [LinearGraphZeroPathSet](LinearGraphPathRecurrence.lean#L53), [LinearGraphExtensionSum](LinearGraphPathRecurrence.lean#L61), [LinearGraphPositivePathSum](LinearGraphPathRecurrence.lean#L68), [LinearGraphPathCoefficientRecurrence](LinearGraphPathRecurrence.lean#L77).

Proof locations: [proofs/LinearGraphPathRecurrence.lean](../../proofs/Arithmetic/LinearGraphPathRecurrence.lean)

Direct project dependencies: [specs/LinearGraphPathAppend.lean](LinearGraphPathAppend.lean)

Direct dependents: [proofs/LinearGraphPathRecurrence.lean](../../proofs/Arithmetic/LinearGraphPathRecurrence.lean), [specs/LinearGraphEvaluation.lean](LinearGraphEvaluation.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphPathRecurrence.lean](../../proofs/Arithmetic/LinearGraphPathRecurrence.lean).

Verifies **6** exact specification aliases: [LinearGraphEmptyPathMembership](LinearGraphPathRecurrence.lean#L43), [LinearGraphEmptyPathCharacterization](LinearGraphPathRecurrence.lean#L48), [LinearGraphZeroPathSet](LinearGraphPathRecurrence.lean#L53), [LinearGraphExtensionSum](LinearGraphPathRecurrence.lean#L61), [LinearGraphPositivePathSum](LinearGraphPathRecurrence.lean#L68), [LinearGraphPathCoefficientRecurrence](LinearGraphPathRecurrence.lean#L77).

Direct project dependencies: [proofs/LinearGraphPathAppend.lean](../../proofs/Arithmetic/LinearGraphPathAppend.lean), [specs/LinearGraphPathRecurrence.lean](LinearGraphPathRecurrence.lean)

Direct dependents: [proofs/LinearGraphEvaluation.lean](../../proofs/Arithmetic/LinearGraphEvaluation.lean), [proofs.lean](../../proofs.lean)

<a id="file-44"></a>
### 44. ProductResources

**Purpose:** Exact linear and fine counts for selected products.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), pp. 15–17, direct basis multiplication and the Cariow–Cariowa correction products. Selected original-coordinate products are computed once and passed to an actual reconstruction program. These compiler statements preserve its additions and value-aware fixed-scalar charges, including its initialization and pool.

**Specification file:** [specs/Arithmetic/ProductResources.lean](ProductResources.lean).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [ProductTermsLinearCounts](ProductResources.lean#L28), [ProductReconstructionLinearCounts](ProductResources.lean#L35), [ProductProgramLinearCounts](ProductResources.lean#L41), [ProductProgramFineCounts](ProductResources.lean#L48).

Proof locations: [proofs/ProductResources.lean](../../proofs/Arithmetic/ProductResources.lean)

Direct project dependencies: [specs/FineFrames.lean](FineFrames.lean), [specs/LinearCounts.lean](LinearCounts.lean), [specs/Products.lean](Products.lean)

Direct dependents: [proofs/ProductResources.lean](../../proofs/Arithmetic/ProductResources.lean), [specs/2609.11588/DirectBenchmark.lean](../2609.11588/DirectBenchmark.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/ProductResources.lean](../../proofs/Arithmetic/ProductResources.lean).

Verifies **4** exact specification aliases: [ProductTermsLinearCounts](ProductResources.lean#L28), [ProductReconstructionLinearCounts](ProductResources.lean#L35), [ProductProgramLinearCounts](ProductResources.lean#L41), [ProductProgramFineCounts](ProductResources.lean#L48).

Direct project dependencies: [proofs/FineFrames.lean](../../proofs/Arithmetic/FineFrames.lean), [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/Products.lean](../../proofs/Arithmetic/Products.lean), [specs/ProductResources.lean](ProductResources.lean)

Direct dependents: [proofs/2609.11588/DirectBenchmark.lean](../../proofs/2609.11588/DirectBenchmark.lean), [proofs.lean](../../proofs.lean)

<a id="file-45"></a>
### 45. ComplexFusion

**Purpose:** Actual linear stages of three-real-product complex fusion.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), equation (2.2) and Proposition 4.1. For each operand, the real and imaginary arrays are copied directly; only their sum is added. After the three actual real calls, each complex output uses `Δ-Ω` and `(W-Δ)-Ω`, for exactly three real subtractions per coordinate.

These stages work over any commutative real-coefficient ring. The complex interpretation is supplied by the source applications. There are no dense zero-coefficient additions in either program.

**Specification file:** [specs/Arithmetic/ComplexFusion.lean](ComplexFusion.lean).

Definitions and structures: [complexFusionPreparationRows](ComplexFusion.lean#L30), [complexFusionPreparationProgram](ComplexFusion.lean#L37), [complexFusionPreparationValue](ComplexFusion.lean#L44), [complexFusionPreparationMap](ComplexFusion.lean#L50), [ComplexFusionReconstructionRegisters](ComplexFusion.lean#L58), [complexFusionReconstructionLevel](ComplexFusion.lean#L62), [complexFusionReconstructionRows](ComplexFusion.lean#L67), [complexFusionReconstructionCode](ComplexFusion.lean#L74), [complexFusionReconstructionValue](ComplexFusion.lean#L79), [complexFusionReconstructionModel](ComplexFusion.lean#L84), [complexFusionReconstructionProgram](ComplexFusion.lean#L90).

Exact statement coverage: **9/9** aliases have proofs.

Statements: [ComplexFusionPreparationCorrect](ComplexFusion.lean#L98), [ComplexFusionPreparationLinear](ComplexFusion.lean#L103), [ComplexFusionPreparationCounts](ComplexFusion.lean#L110), [ComplexFusionReconstructionLevels](ComplexFusion.lean#L118), [ComplexFusionReconstructionEarlierReads](ComplexFusion.lean#L122), [ComplexFusionReconstructionRowModels](ComplexFusion.lean#L126), [ComplexFusionReconstructionScheduleCorrect](ComplexFusion.lean#L132), [ComplexFusionReconstructionCorrect](ComplexFusion.lean#L139), [ComplexFusionReconstructionCounts](ComplexFusion.lean#L144).

Proof locations: [proofs/ComplexFusion.lean](../../proofs/Arithmetic/ComplexFusion.lean)

Direct project dependencies: [specs/FinePools.lean](FinePools.lean), [specs/StagedArrays.lean](StagedArrays.lean)

Direct dependents: [proofs/ComplexFusion.lean](../../proofs/Arithmetic/ComplexFusion.lean), [specs/2609.11588/StandardBFusion.lean](../2609.11588/StandardBFusion.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/ComplexFusion.lean](../../proofs/Arithmetic/ComplexFusion.lean).

Verifies **9** exact specification aliases: [ComplexFusionPreparationCorrect](ComplexFusion.lean#L98), [ComplexFusionPreparationLinear](ComplexFusion.lean#L103), [ComplexFusionPreparationCounts](ComplexFusion.lean#L110), [ComplexFusionReconstructionLevels](ComplexFusion.lean#L118), [ComplexFusionReconstructionEarlierReads](ComplexFusion.lean#L122), [ComplexFusionReconstructionRowModels](ComplexFusion.lean#L126), [ComplexFusionReconstructionScheduleCorrect](ComplexFusion.lean#L132), [ComplexFusionReconstructionCorrect](ComplexFusion.lean#L139), [ComplexFusionReconstructionCounts](ComplexFusion.lean#L144).

Direct project dependencies: [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [proofs/StagedArrays.lean](../../proofs/Arithmetic/StagedArrays.lean), [specs/ComplexFusion.lean](ComplexFusion.lean)

Direct dependents: [proofs/2609.11588/StandardBFusion.lean](../../proofs/2609.11588/StandardBFusion.lean), [proofs.lean](../../proofs.lean)

<a id="file-46"></a>
### 46. CopySums

**Purpose:** Nonempty sums initialized by copying their first term.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), p. 17, the `r-1` additions for each nonempty correction sum. Different output rows can have different finite lists, including empty lists. Copies and zero loads cost no arithmetic; every remaining term costs one addition. The program executes these literal instructions and stores all output accumulators in its frame.

**Specification file:** [specs/Arithmetic/CopySums.lean](CopySums.lean).

Definitions and structures: [copySumRow](CopySums.lean#L27), [copySumRows](CopySums.lean#L34), [copySumProgram](CopySums.lean#L39).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [CopySumRowCorrect](CopySums.lean#L48), [CopySumRowPreservesOther](CopySums.lean#L54), [CopySumRowCounts](CopySums.lean#L61), [CopySumRowsCorrect](CopySums.lean#L69), [CopySumRowsCounts](CopySums.lean#L76), [CopySumProgramCorrect](CopySums.lean#L83), [CopySumProgramCounts](CopySums.lean#L89).

Proof locations: [proofs/CopySums.lean](../../proofs/Arithmetic/CopySums.lean)

Direct project dependencies: [specs/FinePools.lean](FinePools.lean), [specs/LinearCounts.lean](LinearCounts.lean)

Direct dependents: [proofs/CopySums.lean](../../proofs/Arithmetic/CopySums.lean), [specs/2609.11588/CariowCorrectionProgram.lean](../2609.11588/CariowCorrectionProgram.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/CopySums.lean](../../proofs/Arithmetic/CopySums.lean).

Verifies **7** exact specification aliases: [CopySumRowCorrect](CopySums.lean#L48), [CopySumRowPreservesOther](CopySums.lean#L54), [CopySumRowCounts](CopySums.lean#L61), [CopySumRowsCorrect](CopySums.lean#L69), [CopySumRowsCounts](CopySums.lean#L76), [CopySumProgramCorrect](CopySums.lean#L83), [CopySumProgramCounts](CopySums.lean#L89).

Direct project dependencies: [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [proofs/LinearCounts.lean](../../proofs/Arithmetic/LinearCounts.lean), [specs/CopySums.lean](CopySums.lean)

Direct dependents: [proofs/2609.11588/CariowCorrectionProgram.lean](../../proofs/2609.11588/CariowCorrectionProgram.lean), [proofs.lean](../../proofs.lean)

<a id="file-47"></a>
### 47. FineJoins

**Purpose:** Fine counts for the actual shared-input two-call compiler.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.2, the nonrecursive and recursive work on the same original input. The existing `joinProgram` executes both children with disjoint initialized frames, retains both outputs, and counts their pools. Its value-aware fine counts add exactly over those actual calls.

**Specification file:** [specs/Arithmetic/FineJoins.lean](FineJoins.lean).

Exact statement coverage: **1/1** aliases have proofs.

Statements: [FineJoinProgramCounts](FineJoins.lean#L27).

Proof locations: [proofs/FineJoins.lean](../../proofs/Arithmetic/FineJoins.lean)

Direct project dependencies: [specs/FinePools.lean](FinePools.lean), [specs/Joins.lean](Joins.lean)

Direct dependents: [proofs/FineJoins.lean](../../proofs/Arithmetic/FineJoins.lean), [specs/2609.11588/CariowBenchmark.lean](../2609.11588/CariowBenchmark.lean), [specs/2609.11588/StandardComplexNode.lean](../2609.11588/StandardComplexNode.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FineJoins.lean](../../proofs/Arithmetic/FineJoins.lean).

Verifies **1** exact specification aliases: [FineJoinProgramCounts](FineJoins.lean#L27).

Direct project dependencies: [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [proofs/Joins.lean](../../proofs/Arithmetic/Joins.lean), [specs/FineJoins.lean](FineJoins.lean)

Direct dependents: [proofs/2609.11588/CariowBenchmark.lean](../../proofs/2609.11588/CariowBenchmark.lean), [proofs/2609.11588/StandardComplexNode.lean](../../proofs/2609.11588/StandardComplexNode.lean), [proofs.lean](../../proofs.lean)

<a id="file-48"></a>
### 48. FinePorts

**Purpose:** Fine counts under actual fixed coordinate selection.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.2, the fixed coordinate conventions connecting real/imaginary ports and the recursive basis. The wrapper initializes and executes its actual child and then copies its selected outputs. Every added instruction is a zero load or a copy, so the fine counts are exact.

**Specification file:** [specs/Arithmetic/FinePorts.lean](FinePorts.lean).

Exact statement coverage: **1/1** aliases have proofs.

Statements: [FineSelectProgramCounts](FinePorts.lean#L27).

Proof locations: [proofs/FinePorts.lean](../../proofs/Arithmetic/FinePorts.lean)

Direct project dependencies: [specs/FinePools.lean](FinePools.lean), [specs/Ports.lean](Ports.lean)

Direct dependents: [proofs/FinePorts.lean](../../proofs/Arithmetic/FinePorts.lean), [specs/2609.11588/OctonionCoordinates.lean](../2609.11588/OctonionCoordinates.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FinePorts.lean](../../proofs/Arithmetic/FinePorts.lean).

Verifies **1** exact specification aliases: [FineSelectProgramCounts](FinePorts.lean#L27).

Direct project dependencies: [proofs/FinePools.lean](../../proofs/Arithmetic/FinePools.lean), [proofs/Ports.lean](../../proofs/Arithmetic/Ports.lean), [specs/FinePorts.lean](FinePorts.lean)

Direct dependents: [proofs/2609.11588/OctonionCoordinates.lean](../../proofs/2609.11588/OctonionCoordinates.lean), [proofs.lean](../../proofs.lean)

<a id="file-49"></a>
### 49. LinearGraphEvaluation

**Purpose:** Recursive evaluation and the associated matrix.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 2, Lemmas 1–2 and Theorem 1, printed pp. 4–6. Source vertices carry their assigned inputs; every other vertex sums its weighted predecessor values. The literal finite path sums satisfy these equations uniquely. Consequently their matrix is the matrix of the recursively evaluated algorithm, and edge reversal computes its transpose.

**Specification file:** [specs/Arithmetic/LinearGraphEvaluation.lean](LinearGraphEvaluation.lean).

Exact cited-source witnesses in this file:

- [Lemma 1](../../sources/literature/KKB1986/paper.pdf#page=4): [LinearGraphEvaluationPathFormula](LinearGraphEvaluation.lean#L69), [LinearGraphPathValueEvaluation](LinearGraphEvaluation.lean#L58), [LinearGraphEvaluationUnique](LinearGraphEvaluation.lean#L63).
- [Lemma 2](../../sources/literature/KKB1986/paper.pdf#page=5): [LinearGraphEvaluationMatrix](LinearGraphEvaluation.lean#L77), [LinearGraphInputPathCoefficient](LinearGraphEvaluation.lean#L50).
- [Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6): [LinearGraphTransposeEvaluation](LinearGraphEvaluation.lean#L90).

Definitions and structures: [LinearGraphEvaluation](LinearGraphEvaluation.lean#L30), [linearGraphPathValue](LinearGraphEvaluation.lean#L37).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [LinearGraphPredecessorsWellFounded](LinearGraphEvaluation.lean#L45), [LinearGraphInputPathCoefficient](LinearGraphEvaluation.lean#L50), [LinearGraphPathValueEvaluation](LinearGraphEvaluation.lean#L58), [LinearGraphEvaluationUnique](LinearGraphEvaluation.lean#L63), [LinearGraphEvaluationPathFormula](LinearGraphEvaluation.lean#L69), [LinearGraphEvaluationMatrix](LinearGraphEvaluation.lean#L77), [LinearGraphTransposeEvaluation](LinearGraphEvaluation.lean#L90).

Proof locations: [proofs/LinearGraphEvaluation.lean](../../proofs/Arithmetic/LinearGraphEvaluation.lean)

Direct project dependencies: [specs/LinearGraphPathRecurrence.lean](LinearGraphPathRecurrence.lean)

Direct dependents: [proofs/LinearGraphEvaluation.lean](../../proofs/Arithmetic/LinearGraphEvaluation.lean), [specs/LinearGraphVertexCounts.lean](LinearGraphVertexCounts.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphEvaluation.lean](../../proofs/Arithmetic/LinearGraphEvaluation.lean).

Exact cited-source witnesses in this file:

- [Lemma 1](../../sources/literature/KKB1986/paper.pdf#page=4): [LinearGraphEvaluationPathFormula](LinearGraphEvaluation.lean#L69), [LinearGraphPathValueEvaluation](LinearGraphEvaluation.lean#L58), [LinearGraphEvaluationUnique](LinearGraphEvaluation.lean#L63).
- [Lemma 2](../../sources/literature/KKB1986/paper.pdf#page=5): [LinearGraphEvaluationMatrix](LinearGraphEvaluation.lean#L77), [LinearGraphInputPathCoefficient](LinearGraphEvaluation.lean#L50).
- [Theorem 1](../../sources/literature/KKB1986/paper.pdf#page=6): [LinearGraphTransposeEvaluation](LinearGraphEvaluation.lean#L90).

Verifies **7** exact specification aliases: [LinearGraphPredecessorsWellFounded](LinearGraphEvaluation.lean#L45), [LinearGraphInputPathCoefficient](LinearGraphEvaluation.lean#L50), [LinearGraphPathValueEvaluation](LinearGraphEvaluation.lean#L58), [LinearGraphEvaluationUnique](LinearGraphEvaluation.lean#L63), [LinearGraphEvaluationPathFormula](LinearGraphEvaluation.lean#L69), [LinearGraphEvaluationMatrix](LinearGraphEvaluation.lean#L77), [LinearGraphTransposeEvaluation](LinearGraphEvaluation.lean#L90).

Direct project dependencies: [proofs/LinearGraphPathRecurrence.lean](../../proofs/Arithmetic/LinearGraphPathRecurrence.lean), [specs/LinearGraphEvaluation.lean](LinearGraphEvaluation.lean)

Direct dependents: [proofs/LinearGraphVertexCounts.lean](../../proofs/Arithmetic/LinearGraphVertexCounts.lean), [proofs.lean](../../proofs.lean)

<a id="file-50"></a>
### 50. LinearGraphVertexCounts

**Purpose:** Vertex costs and an evaluation order.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 2, the depth induction in Lemma 1, and Definition 6, printed pp. 4–6. Each vertex contributes its indegree minus one, with source vertices contributing zero. Their sum is the source count `|E|-|V|+|Vᴵ|`. To execute the graph as a trace, we use the number of strict ancestors as a finite level: it strictly increases along every edge of an acyclic graph.

**Specification file:** [specs/Arithmetic/LinearGraphVertexCounts.lean](LinearGraphVertexCounts.lean).

Definitions and structures: [linearGraphPredecessors](LinearGraphVertexCounts.lean#L28), [linearGraphVertexAdditions](LinearGraphVertexCounts.lean#L34), [linearGraphAncestors](LinearGraphVertexCounts.lean#L39), [linearGraphLevel](LinearGraphVertexCounts.lean#L47), [linearGraphStage](LinearGraphVertexCounts.lean#L51), [linearGraphLayer](LinearGraphVertexCounts.lean#L56).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [LinearGraphPredecessorsEmpty](LinearGraphVertexCounts.lean#L63), [LinearGraphIndegreeSum](LinearGraphVertexCounts.lean#L68), [LinearGraphVertexAdditionSum](LinearGraphVertexCounts.lean#L73), [LinearGraphLevelStrict](LinearGraphVertexCounts.lean#L78), [LinearGraphLevelBound](LinearGraphVertexCounts.lean#L83), [LinearGraphStageSuccessor](LinearGraphVertexCounts.lean#L88), [LinearGraphStageExhaustive](LinearGraphVertexCounts.lean#L95).

Proof locations: [proofs/LinearGraphVertexCounts.lean](../../proofs/Arithmetic/LinearGraphVertexCounts.lean)

Direct project dependencies: [specs/LinearGraphEvaluation.lean](LinearGraphEvaluation.lean)

Direct dependents: [proofs/LinearGraphVertexCounts.lean](../../proofs/Arithmetic/LinearGraphVertexCounts.lean), [specs/LinearGraphFormPrograms.lean](LinearGraphFormPrograms.lean), [specs/LinearGraphRestriction.lean](LinearGraphRestriction.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphVertexCounts.lean](../../proofs/Arithmetic/LinearGraphVertexCounts.lean).

Verifies **7** exact specification aliases: [LinearGraphPredecessorsEmpty](LinearGraphVertexCounts.lean#L63), [LinearGraphIndegreeSum](LinearGraphVertexCounts.lean#L68), [LinearGraphVertexAdditionSum](LinearGraphVertexCounts.lean#L73), [LinearGraphLevelStrict](LinearGraphVertexCounts.lean#L78), [LinearGraphLevelBound](LinearGraphVertexCounts.lean#L83), [LinearGraphStageSuccessor](LinearGraphVertexCounts.lean#L88), [LinearGraphStageExhaustive](LinearGraphVertexCounts.lean#L95).

Direct project dependencies: [proofs/LinearGraphEvaluation.lean](../../proofs/Arithmetic/LinearGraphEvaluation.lean), [specs/LinearGraphVertexCounts.lean](LinearGraphVertexCounts.lean)

Direct dependents: [proofs/LinearGraphFormPrograms.lean](../../proofs/Arithmetic/LinearGraphFormPrograms.lean), [proofs/LinearGraphRestriction.lean](../../proofs/Arithmetic/LinearGraphRestriction.lean), [proofs.lean](../../proofs.lean)

<a id="file-51"></a>
### 51. LinearGraphFormPrograms

**Purpose:** Executing an acyclic weighted graph as a linear program.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definitions 2, 4 and 6, printed pp. 4–6. Predecessors are evaluated before their destination. The weighted sum at each noninput vertex uses indegree minus one additions. This file specifies actual `LinearFormProgram` traces with exactly the source graph count, including free fixed scaling and unrestricted reuse.

**Specification file:** [specs/Arithmetic/LinearGraphFormPrograms.lean](LinearGraphFormPrograms.lean).

Definitions and structures: [linearInputForms](LinearGraphFormPrograms.lean#L30), [linearGraphVertexForm](LinearGraphFormPrograms.lean#L36).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [LinearGraphPredecessorSum](LinearGraphFormPrograms.lean#L44), [LinearGraphFormProgram](LinearGraphFormPrograms.lean#L54), [LinearGraphVertexFormInput](LinearGraphFormPrograms.lean#L64), [LinearGraphVertexFormRecursion](LinearGraphFormPrograms.lean#L72), [LinearGraphVertexFormProgram](LinearGraphFormPrograms.lean#L81).

Proof locations: [proofs/LinearGraphFormPrograms.lean](../../proofs/Arithmetic/LinearGraphFormPrograms.lean)

Direct project dependencies: [specs/LinearFormCombinations.lean](LinearFormCombinations.lean), [specs/LinearGraphVertexCounts.lean](LinearGraphVertexCounts.lean)

Direct dependents: [proofs/LinearGraphFormPrograms.lean](../../proofs/Arithmetic/LinearGraphFormPrograms.lean), [specs/FusionGraphLowerBound.lean](FusionGraphLowerBound.lean), [specs/LinearMatrixPrograms.lean](LinearMatrixPrograms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphFormPrograms.lean](../../proofs/Arithmetic/LinearGraphFormPrograms.lean).

Verifies **5** exact specification aliases: [LinearGraphPredecessorSum](LinearGraphFormPrograms.lean#L44), [LinearGraphFormProgram](LinearGraphFormPrograms.lean#L54), [LinearGraphVertexFormInput](LinearGraphFormPrograms.lean#L64), [LinearGraphVertexFormRecursion](LinearGraphFormPrograms.lean#L72), [LinearGraphVertexFormProgram](LinearGraphFormPrograms.lean#L81).

Direct project dependencies: [proofs/LinearFormCombinations.lean](../../proofs/Arithmetic/LinearFormCombinations.lean), [proofs/LinearGraphVertexCounts.lean](../../proofs/Arithmetic/LinearGraphVertexCounts.lean), [specs/LinearGraphFormPrograms.lean](LinearGraphFormPrograms.lean)

Direct dependents: [proofs/FusionGraphLowerBound.lean](../../proofs/Arithmetic/FusionGraphLowerBound.lean), [proofs/LinearFormGraphs.lean](../../proofs/Arithmetic/LinearFormGraphs.lean), [proofs/LinearGraphMatrixPrograms.lean](../../proofs/Arithmetic/LinearGraphMatrixPrograms.lean), [proofs.lean](../../proofs.lean)

<a id="file-52"></a>
### 52. LinearGraphRestriction

**Purpose:** Pruning a predecessor-closed part of a linear algorithm.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Note 1 after Definition 6, printed p. 6. Removing vertices unused by the requested outputs must retain every predecessor of a retained vertex. Such restriction preserves the retained predecessor sums, their source status, and acyclicity. Its addition count is the sum of the original local costs at retained vertices; both addition and fixed-scalar counts therefore cannot increase. This is the pruning component of the source normalization claim.

**Specification file:** [specs/Arithmetic/LinearGraphRestriction.lean](LinearGraphRestriction.lean).

Definitions and structures: [LinearGraphPredecessorClosed](LinearGraphRestriction.lean#L29), [linearGraphRestrictedWeights](LinearGraphRestriction.lean#L34).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [LinearGraphRestrictionReachability](LinearGraphRestriction.lean#L41), [LinearGraphRestrictionAcyclic](LinearGraphRestriction.lean#L47), [LinearGraphRestrictionPredecessorCount](LinearGraphRestriction.lean#L52), [LinearGraphRestrictionInput](LinearGraphRestriction.lean#L59), [LinearGraphRestrictionAdditionCount](LinearGraphRestriction.lean#L66), [LinearGraphRestrictionAdditionsLe](LinearGraphRestriction.lean#L73), [LinearGraphRestrictionScalarProductsLe](LinearGraphRestriction.lean#L79).

Proof locations: [proofs/LinearGraphRestriction.lean](../../proofs/Arithmetic/LinearGraphRestriction.lean)

Direct project dependencies: [specs/LinearGraphVertexCounts.lean](LinearGraphVertexCounts.lean)

Direct dependents: [proofs/LinearGraphRestriction.lean](../../proofs/Arithmetic/LinearGraphRestriction.lean), [specs/LinearGraphRestrictionEvaluation.lean](LinearGraphRestrictionEvaluation.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphRestriction.lean](../../proofs/Arithmetic/LinearGraphRestriction.lean).

Verifies **7** exact specification aliases: [LinearGraphRestrictionReachability](LinearGraphRestriction.lean#L41), [LinearGraphRestrictionAcyclic](LinearGraphRestriction.lean#L47), [LinearGraphRestrictionPredecessorCount](LinearGraphRestriction.lean#L52), [LinearGraphRestrictionInput](LinearGraphRestriction.lean#L59), [LinearGraphRestrictionAdditionCount](LinearGraphRestriction.lean#L66), [LinearGraphRestrictionAdditionsLe](LinearGraphRestriction.lean#L73), [LinearGraphRestrictionScalarProductsLe](LinearGraphRestriction.lean#L79).

Direct project dependencies: [proofs/LinearGraphVertexCounts.lean](../../proofs/Arithmetic/LinearGraphVertexCounts.lean), [specs/LinearGraphRestriction.lean](LinearGraphRestriction.lean)

Direct dependents: [proofs/LinearGraphRestrictionEvaluation.lean](../../proofs/Arithmetic/LinearGraphRestrictionEvaluation.lean), [proofs.lean](../../proofs.lean)

<a id="file-53"></a>
### 53. FusionGraphLowerBound

**Purpose:** The fusion output lower bound for weighted graph algorithms.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10; [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Theorem 1 and Note 2, printed pp. 5–6. Reversing a graph computing the independent-product fusion matrix gives a trace computing its transpose. The `2q` new-form lower bound and the exact reversal count imply at least `3|τ|` output additions in the original graph.

This statement quantifies over the cited paper's weighted graph algorithms. Converting an arbitrary semantic linear trace into such a graph is a separate remaining obligation for the unrestricted straight-line-program conclusion.

**Specification file:** [specs/Arithmetic/FusionGraphLowerBound.lean](FusionGraphLowerBound.lean).

Exact statement coverage: **1/1** aliases have proofs.

Statements: [FusionGraphOutputAdditionLowerBound](FusionGraphLowerBound.lean#L34).

Proof locations: [proofs/FusionGraphLowerBound.lean](../../proofs/Arithmetic/FusionGraphLowerBound.lean)

Direct project dependencies: [specs/FusionOutputMatrix.lean](FusionOutputMatrix.lean), [specs/LinearGraphFormPrograms.lean](LinearGraphFormPrograms.lean)

Direct dependents: [proofs/FusionGraphLowerBound.lean](../../proofs/Arithmetic/FusionGraphLowerBound.lean), [specs/2609.11588/NonrecursiveGraphLowerBound.lean](../2609.11588/NonrecursiveGraphLowerBound.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FusionGraphLowerBound.lean](../../proofs/Arithmetic/FusionGraphLowerBound.lean).

Verifies **1** exact specification aliases: [FusionGraphOutputAdditionLowerBound](FusionGraphLowerBound.lean#L34).

Direct project dependencies: [proofs/FusionOutputMatrix.lean](../../proofs/Arithmetic/FusionOutputMatrix.lean), [proofs/LinearGraphFormPrograms.lean](../../proofs/Arithmetic/LinearGraphFormPrograms.lean), [specs/FusionGraphLowerBound.lean](FusionGraphLowerBound.lean)

Direct dependents: [proofs/2609.11588/NonrecursiveGraphLowerBound.lean](../../proofs/2609.11588/NonrecursiveGraphLowerBound.lean), [proofs.lean](../../proofs.lean)

<a id="file-54"></a>
### 54. LinearGraphRestrictionEvaluation

**Purpose:** Pruning preserves the computed forms.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 2, Lemmas 1–2 and Note 1 following Definition 6, printed pp. 4–6. Predecessor-closed restriction keeps every summand needed at a retained vertex. The restricted evaluation therefore agrees with the original evaluation. Uniqueness identifies their finite path formulas, giving equality of every retained source coefficient and hence of the selected output matrix.

**Specification file:** [specs/Arithmetic/LinearGraphRestrictionEvaluation.lean](LinearGraphRestrictionEvaluation.lean).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [LinearGraphRestrictionWeightedSum](LinearGraphRestrictionEvaluation.lean#L28), [LinearGraphRestrictionEvaluation](LinearGraphRestrictionEvaluation.lean#L35), [LinearGraphRestrictionPathValue](LinearGraphRestrictionEvaluation.lean#L43), [LinearGraphRestrictionSourceCoefficient](LinearGraphRestrictionEvaluation.lean#L51), [LinearGraphRestrictionMatrix](LinearGraphRestrictionEvaluation.lean#L60).

Proof locations: [proofs/LinearGraphRestrictionEvaluation.lean](../../proofs/Arithmetic/LinearGraphRestrictionEvaluation.lean)

Direct project dependencies: [specs/LinearGraphRestriction.lean](LinearGraphRestriction.lean)

Direct dependents: [proofs/LinearGraphRestrictionEvaluation.lean](../../proofs/Arithmetic/LinearGraphRestrictionEvaluation.lean), [specs/LinearGraphOutputPruning.lean](LinearGraphOutputPruning.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphRestrictionEvaluation.lean](../../proofs/Arithmetic/LinearGraphRestrictionEvaluation.lean).

Verifies **5** exact specification aliases: [LinearGraphRestrictionWeightedSum](LinearGraphRestrictionEvaluation.lean#L28), [LinearGraphRestrictionEvaluation](LinearGraphRestrictionEvaluation.lean#L35), [LinearGraphRestrictionPathValue](LinearGraphRestrictionEvaluation.lean#L43), [LinearGraphRestrictionSourceCoefficient](LinearGraphRestrictionEvaluation.lean#L51), [LinearGraphRestrictionMatrix](LinearGraphRestrictionEvaluation.lean#L60).

Direct project dependencies: [proofs/LinearGraphRestriction.lean](../../proofs/Arithmetic/LinearGraphRestriction.lean), [specs/LinearGraphRestrictionEvaluation.lean](LinearGraphRestrictionEvaluation.lean)

Direct dependents: [proofs/LinearGraphOutputPruning.lean](../../proofs/Arithmetic/LinearGraphOutputPruning.lean), [proofs.lean](../../proofs.lean)

<a id="file-55"></a>
### 55. LinearMatrixPrograms

**Purpose:** Minimum addition counts of actual linear matrix programs.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definition 7, printed p. 6, and [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10, the quantity `a(J)`. Fixed real scalings, copies and reuse are free. A program must produce every output linear form exactly from independent coordinates. Finite matrices always admit such a program; hence the least addition count below is attained rather than a formal infimum of an empty class.

**Specification file:** [specs/Arithmetic/LinearMatrixPrograms.lean](LinearMatrixPrograms.lean).

Definitions and structures: [linearMatrixForm](LinearMatrixPrograms.lean#L31), [LinearMatrixProgram](LinearMatrixPrograms.lean#L37), [linearMatrixAdditionMinimum](LinearMatrixPrograms.lean#L43).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [LinearMatrixFormEvaluation](LinearMatrixPrograms.lean#L51), [LinearMatrixProgramExists](LinearMatrixPrograms.lean#L56), [LinearMatrixMinimumAttained](LinearMatrixPrograms.lean#L60), [LinearMatrixMinimumLe](LinearMatrixPrograms.lean#L65).

Proof locations: [proofs/LinearMatrixPrograms.lean](../../proofs/Arithmetic/LinearMatrixPrograms.lean)

Direct project dependencies: [specs/LinearGraphFormPrograms.lean](LinearGraphFormPrograms.lean)

Direct dependents: [proofs/LinearMatrixPrograms.lean](../../proofs/Arithmetic/LinearMatrixPrograms.lean), [specs/FusionTransposePrograms.lean](FusionTransposePrograms.lean), [specs/LinearFormGraphs.lean](LinearFormGraphs.lean), [specs/LinearGraphMatrixPrograms.lean](LinearGraphMatrixPrograms.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearMatrixPrograms.lean](../../proofs/Arithmetic/LinearMatrixPrograms.lean).

Verifies **4** exact specification aliases: [LinearMatrixFormEvaluation](LinearMatrixPrograms.lean#L51), [LinearMatrixProgramExists](LinearMatrixPrograms.lean#L56), [LinearMatrixMinimumAttained](LinearMatrixPrograms.lean#L60), [LinearMatrixMinimumLe](LinearMatrixPrograms.lean#L65).

Direct project dependencies: [proofs/LinearFormCombinations.lean](../../proofs/Arithmetic/LinearFormCombinations.lean), [specs/LinearMatrixPrograms.lean](LinearMatrixPrograms.lean)

Direct dependents: [proofs/FusionTransposePrograms.lean](../../proofs/Arithmetic/FusionTransposePrograms.lean), [proofs/LinearGraphMatrixPrograms.lean](../../proofs/Arithmetic/LinearGraphMatrixPrograms.lean), [proofs/LinearTraceGraphs.lean](../../proofs/Arithmetic/LinearTraceGraphs.lean), [proofs.lean](../../proofs.lean)

<a id="file-56"></a>
### 56. FusionTransposePrograms

**Purpose:** Attaining the transposed fusion addition bound.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10. Compute each coordinate pair's sum and difference once, then obtain every transposed-block output by free fixed scaling or copying. This is an actual semantic trace with `2q` additions, proving the source equality `a(W_Bᵀ)=2q` together with the new-form lower bound.

**Specification file:** [specs/Arithmetic/FusionTransposePrograms.lean](FusionTransposePrograms.lean).

Exact statement coverage: **3/3** aliases have proofs.

Statements: [CoordinatePairLinearFormProgram](FusionTransposePrograms.lean#L29), [FusionTransposeLinearFormProgram](FusionTransposePrograms.lean#L37), [FusionTransposeAdditionMinimum](FusionTransposePrograms.lean#L46).

Proof locations: [proofs/FusionTransposePrograms.lean](../../proofs/Arithmetic/FusionTransposePrograms.lean)

Direct project dependencies: [specs/FusionOutputMatrix.lean](FusionOutputMatrix.lean), [specs/LinearMatrixPrograms.lean](LinearMatrixPrograms.lean)

Direct dependents: [proofs/FusionTransposePrograms.lean](../../proofs/Arithmetic/FusionTransposePrograms.lean), [specs/FusionAdditionMinimum.lean](FusionAdditionMinimum.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FusionTransposePrograms.lean](../../proofs/Arithmetic/FusionTransposePrograms.lean).

Verifies **3** exact specification aliases: [CoordinatePairLinearFormProgram](FusionTransposePrograms.lean#L29), [FusionTransposeLinearFormProgram](FusionTransposePrograms.lean#L37), [FusionTransposeAdditionMinimum](FusionTransposePrograms.lean#L46).

Direct project dependencies: [proofs/FusionOutputMatrix.lean](../../proofs/Arithmetic/FusionOutputMatrix.lean), [proofs/LinearMatrixPrograms.lean](../../proofs/Arithmetic/LinearMatrixPrograms.lean), [specs/FusionTransposePrograms.lean](FusionTransposePrograms.lean)

Direct dependents: [proofs/FusionAdditionMinimum.lean](../../proofs/Arithmetic/FusionAdditionMinimum.lean), [proofs.lean](../../proofs.lean)

<a id="file-57"></a>
### 57. LinearGraphMatrixPrograms

**Purpose:** Actual matrix traces and transposed graph counts.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Lemma 2, Theorem 1, Definition 6 and Note 2, printed pp. 5–6. Compile a graph into a matrix program, or reverse it first and compile the transpose. Both are actual semantic traces, with exactly the cited graph addition counts. These give upper bounds on the minimum over all matrix traces.

The converse normalization of an arbitrary trace to a graph with exactly the requested inputs and outputs is not assumed here; it is needed to deduce the unrestricted minimum duality.

**Specification file:** [specs/Arithmetic/LinearGraphMatrixPrograms.lean](LinearGraphMatrixPrograms.lean).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [LinearGraphMatrixProgram](LinearGraphMatrixPrograms.lean#L32), [LinearGraphMatrixMinimumBound](LinearGraphMatrixPrograms.lean#L41), [LinearGraphTransposedMatrixProgram](LinearGraphMatrixPrograms.lean#L50), [LinearGraphTransposeMatrixMinimumBound](LinearGraphMatrixPrograms.lean#L61).

Proof locations: [proofs/LinearGraphMatrixPrograms.lean](../../proofs/Arithmetic/LinearGraphMatrixPrograms.lean)

Direct project dependencies: [specs/LinearMatrixPrograms.lean](LinearMatrixPrograms.lean)

Direct dependents: [proofs/LinearGraphMatrixPrograms.lean](../../proofs/Arithmetic/LinearGraphMatrixPrograms.lean), [specs/LinearGraphOutputNormalization.lean](LinearGraphOutputNormalization.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphMatrixPrograms.lean](../../proofs/Arithmetic/LinearGraphMatrixPrograms.lean).

Verifies **4** exact specification aliases: [LinearGraphMatrixProgram](LinearGraphMatrixPrograms.lean#L32), [LinearGraphMatrixMinimumBound](LinearGraphMatrixPrograms.lean#L41), [LinearGraphTransposedMatrixProgram](LinearGraphMatrixPrograms.lean#L50), [LinearGraphTransposeMatrixMinimumBound](LinearGraphMatrixPrograms.lean#L61).

Direct project dependencies: [proofs/LinearGraphFormPrograms.lean](../../proofs/Arithmetic/LinearGraphFormPrograms.lean), [proofs/LinearMatrixPrograms.lean](../../proofs/Arithmetic/LinearMatrixPrograms.lean), [specs/LinearGraphMatrixPrograms.lean](LinearGraphMatrixPrograms.lean)

Direct dependents: [proofs/LinearGraphOutputNormalization.lean](../../proofs/Arithmetic/LinearGraphOutputNormalization.lean), [proofs.lean](../../proofs.lean)

<a id="file-58"></a>
### 58. LinearGraphOutputPruning

**Purpose:** Keeping exactly the requested output vertices.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Note 1 following Definition 6 and the no-zero-column condition in Theorem 2, printed pp. 6–7. Keep precisely the requested outputs and all their ancestors. If the requested vertices are original leaves, they become exactly the restricted algorithm's outputs. A nonzero matrix column ensures its source input is retained. Pruning then preserves the matrix while decreasing neither input coverage nor requested outputs, and never increases either arithmetic count.

**Specification file:** [specs/Arithmetic/LinearGraphOutputPruning.lean](LinearGraphOutputPruning.lean).

Definitions and structures: [linearGraphRequestedVertices](LinearGraphOutputPruning.lean#L31), [linearGraphOutputAncestors](LinearGraphOutputPruning.lean#L37).

Exact statement coverage: **6/6** aliases have proofs.

Statements: [LinearGraphCoefficientReachability](LinearGraphOutputPruning.lean#L46), [LinearGraphOutputAncestorsContainTargets](LinearGraphOutputPruning.lean#L51), [LinearGraphOutputAncestorsClosed](LinearGraphOutputPruning.lean#L55), [LinearGraphPrunedOutputMembership](LinearGraphOutputPruning.lean#L60), [LinearGraphNonzeroCoefficientRetained](LinearGraphOutputPruning.lean#L68), [LinearGraphPruneOutputs](LinearGraphOutputPruning.lean#L78).

Proof locations: [proofs/LinearGraphOutputPruning.lean](../../proofs/Arithmetic/LinearGraphOutputPruning.lean)

Direct project dependencies: [specs/LinearGraphRestrictionEvaluation.lean](LinearGraphRestrictionEvaluation.lean)

Direct dependents: [proofs/LinearGraphOutputPruning.lean](../../proofs/Arithmetic/LinearGraphOutputPruning.lean), [specs/LinearGraphLeafCopies.lean](LinearGraphLeafCopies.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphOutputPruning.lean](../../proofs/Arithmetic/LinearGraphOutputPruning.lean).

Verifies **6** exact specification aliases: [LinearGraphCoefficientReachability](LinearGraphOutputPruning.lean#L46), [LinearGraphOutputAncestorsContainTargets](LinearGraphOutputPruning.lean#L51), [LinearGraphOutputAncestorsClosed](LinearGraphOutputPruning.lean#L55), [LinearGraphPrunedOutputMembership](LinearGraphOutputPruning.lean#L60), [LinearGraphNonzeroCoefficientRetained](LinearGraphOutputPruning.lean#L68), [LinearGraphPruneOutputs](LinearGraphOutputPruning.lean#L78).

Direct project dependencies: [proofs/LinearGraphRestrictionEvaluation.lean](../../proofs/Arithmetic/LinearGraphRestrictionEvaluation.lean), [specs/LinearGraphOutputPruning.lean](LinearGraphOutputPruning.lean)

Direct dependents: [proofs/LinearGraphLeafCopies.lean](../../proofs/Arithmetic/LinearGraphLeafCopies.lean), [proofs.lean](../../proofs.lean)

<a id="file-59"></a>
### 59. LinearGraphLeafCopies

**Purpose:** Free copies as fresh output leaves.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Note 1 following Definition 6, printed p. 6. A requested form can occur at an interior vertex or be requested more than once. Attach a distinct leaf with one coefficient-one edge for each requested occurrence. The leaves copy the selected forms, preserve acyclicity, and add no additions or charged scalar multiplications. Ancestor pruning can then remove unrequested old leaves while retaining this exact output list.

**Specification file:** [specs/Arithmetic/LinearGraphLeafCopies.lean](LinearGraphLeafCopies.lean).

Definitions and structures: [linearGraphLeafCopyWeights](LinearGraphLeafCopies.lean#L31).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [LinearGraphLeafCopyNoReach](LinearGraphLeafCopies.lean#L42), [LinearGraphLeafCopyOldReach](LinearGraphLeafCopies.lean#L49), [LinearGraphLeafCopyAcyclic](LinearGraphLeafCopies.lean#L57), [LinearGraphLeafCopyInput](LinearGraphLeafCopies.lean#L61), [LinearGraphLeafCopyLeaf](LinearGraphLeafCopies.lean#L68), [LinearGraphLeafCopyOldCost](LinearGraphLeafCopies.lean#L75), [LinearGraphLeafCopyNewCost](LinearGraphLeafCopies.lean#L81), [LinearGraphLeafCopyAdditions](LinearGraphLeafCopies.lean#L87), [LinearGraphLeafCopyScalarProducts](LinearGraphLeafCopies.lean#L93), [LinearGraphLeafCopyEvaluation](LinearGraphLeafCopies.lean#L100).

Proof locations: [proofs/LinearGraphLeafCopies.lean](../../proofs/Arithmetic/LinearGraphLeafCopies.lean)

Direct project dependencies: [specs/LinearGraphOutputPruning.lean](LinearGraphOutputPruning.lean)

Direct dependents: [proofs/LinearGraphLeafCopies.lean](../../proofs/Arithmetic/LinearGraphLeafCopies.lean), [specs/LinearGraphOutputNormalization.lean](LinearGraphOutputNormalization.lean), [specs/LinearGraphSink.lean](LinearGraphSink.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphLeafCopies.lean](../../proofs/Arithmetic/LinearGraphLeafCopies.lean).

Verifies **10** exact specification aliases: [LinearGraphLeafCopyNoReach](LinearGraphLeafCopies.lean#L42), [LinearGraphLeafCopyOldReach](LinearGraphLeafCopies.lean#L49), [LinearGraphLeafCopyAcyclic](LinearGraphLeafCopies.lean#L57), [LinearGraphLeafCopyInput](LinearGraphLeafCopies.lean#L61), [LinearGraphLeafCopyLeaf](LinearGraphLeafCopies.lean#L68), [LinearGraphLeafCopyOldCost](LinearGraphLeafCopies.lean#L75), [LinearGraphLeafCopyNewCost](LinearGraphLeafCopies.lean#L81), [LinearGraphLeafCopyAdditions](LinearGraphLeafCopies.lean#L87), [LinearGraphLeafCopyScalarProducts](LinearGraphLeafCopies.lean#L93), [LinearGraphLeafCopyEvaluation](LinearGraphLeafCopies.lean#L100).

Direct project dependencies: [proofs/LinearGraphOutputPruning.lean](../../proofs/Arithmetic/LinearGraphOutputPruning.lean), [specs/LinearGraphLeafCopies.lean](LinearGraphLeafCopies.lean)

Direct dependents: [proofs/LinearGraphOutputNormalization.lean](../../proofs/Arithmetic/LinearGraphOutputNormalization.lean), [proofs/LinearGraphSink.lean](../../proofs/Arithmetic/LinearGraphSink.lean), [proofs.lean](../../proofs.lean)

<a id="file-60"></a>
### 60. LinearGraphOutputNormalization

**Purpose:** Normalizing a graph's requested output vector.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Note 1 after Definition 6 and Theorem 2, printed pp. 6–7. First attach free leaves for every requested occurrence, then retain only their ancestors. This permits repeated requests and interior computed forms. If every selected matrix column is nonzero, all original inputs survive. The resulting algorithm has exactly the requested output vector, the same matrix, and no larger arithmetic counts. Its reversal gives the source transpose inequality for any such original graph algorithm.

**Specification file:** [specs/Arithmetic/LinearGraphOutputNormalization.lean](LinearGraphOutputNormalization.lean).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [LinearGraphLeafCopySourceCoefficient](LinearGraphOutputNormalization.lean#L31), [LinearGraphLeafCopyInputIndexing](LinearGraphOutputNormalization.lean#L39), [LinearGraphLeafCopyMatrix](LinearGraphOutputNormalization.lean#L47), [LinearGraphNormalizeOutputs](LinearGraphOutputNormalization.lean#L57), [LinearGraphNormalizedTransposeMinimumBound](LinearGraphOutputNormalization.lean#L79).

Proof locations: [proofs/LinearGraphOutputNormalization.lean](../../proofs/Arithmetic/LinearGraphOutputNormalization.lean)

Direct project dependencies: [specs/LinearGraphLeafCopies.lean](LinearGraphLeafCopies.lean), [specs/LinearGraphMatrixPrograms.lean](LinearGraphMatrixPrograms.lean)

Direct dependents: [proofs/LinearGraphOutputNormalization.lean](../../proofs/Arithmetic/LinearGraphOutputNormalization.lean), [specs/LinearTraceGraphs.lean](LinearTraceGraphs.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphOutputNormalization.lean](../../proofs/Arithmetic/LinearGraphOutputNormalization.lean).

Verifies **5** exact specification aliases: [LinearGraphLeafCopySourceCoefficient](LinearGraphOutputNormalization.lean#L31), [LinearGraphLeafCopyInputIndexing](LinearGraphOutputNormalization.lean#L39), [LinearGraphLeafCopyMatrix](LinearGraphOutputNormalization.lean#L47), [LinearGraphNormalizeOutputs](LinearGraphOutputNormalization.lean#L57), [LinearGraphNormalizedTransposeMinimumBound](LinearGraphOutputNormalization.lean#L79).

Direct project dependencies: [proofs/LinearGraphLeafCopies.lean](../../proofs/Arithmetic/LinearGraphLeafCopies.lean), [proofs/LinearGraphMatrixPrograms.lean](../../proofs/Arithmetic/LinearGraphMatrixPrograms.lean), [specs/LinearGraphOutputNormalization.lean](LinearGraphOutputNormalization.lean)

Direct dependents: [proofs/LinearTraceGraphs.lean](../../proofs/Arithmetic/LinearTraceGraphs.lean), [proofs.lean](../../proofs.lean)

<a id="file-61"></a>
### 61. LinearGraphSink

**Purpose:** Adjoining one computed vertex to a linear algorithm.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definitions 1–2 and 6, printed pp. 3–6; the linear-program convention in [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10. A new instruction reads earlier values only. Model it by a fresh sink with one edge for each nonzero incoming coefficient. Its addition cost is support size minus one. Unary fixed scaling is therefore free, and a binary operation costs at most one addition. The original sources and vertex equations are preserved whenever the new support is nonempty.

**Specification file:** [specs/Arithmetic/LinearGraphSink.lean](LinearGraphSink.lean).

Definitions and structures: [linearGraphSinkWeights](LinearGraphSink.lean#L31), [linearGraphIncomingSupport](LinearGraphSink.lean#L39), [linearGraphSinkForms](LinearGraphSink.lean#L45).

Exact statement coverage: **10/10** aliases have proofs.

Statements: [LinearGraphSinkNoReach](LinearGraphSink.lean#L52), [LinearGraphSinkOldReach](LinearGraphSink.lean#L57), [LinearGraphSinkAcyclic](LinearGraphSink.lean#L63), [LinearGraphSinkInput](LinearGraphSink.lean#L67), [LinearGraphSinkNotInput](LinearGraphSink.lean#L73), [LinearGraphSinkOldCost](LinearGraphSink.lean#L77), [LinearGraphSinkNewCost](LinearGraphSink.lean#L83), [LinearGraphSinkAdditions](LinearGraphSink.lean#L89), [LinearGraphSinkInputIndexing](LinearGraphSink.lean#L95), [LinearGraphSinkFormRecursion](LinearGraphSink.lean#L104).

Proof locations: [proofs/LinearGraphSink.lean](../../proofs/Arithmetic/LinearGraphSink.lean)

Direct project dependencies: [specs/LinearGraphLeafCopies.lean](LinearGraphLeafCopies.lean)

Direct dependents: [proofs/LinearGraphSink.lean](../../proofs/Arithmetic/LinearGraphSink.lean), [specs/LinearGraphInstructionWeights.lean](LinearGraphInstructionWeights.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphSink.lean](../../proofs/Arithmetic/LinearGraphSink.lean).

Verifies **10** exact specification aliases: [LinearGraphSinkNoReach](LinearGraphSink.lean#L52), [LinearGraphSinkOldReach](LinearGraphSink.lean#L57), [LinearGraphSinkAcyclic](LinearGraphSink.lean#L63), [LinearGraphSinkInput](LinearGraphSink.lean#L67), [LinearGraphSinkNotInput](LinearGraphSink.lean#L73), [LinearGraphSinkOldCost](LinearGraphSink.lean#L77), [LinearGraphSinkNewCost](LinearGraphSink.lean#L83), [LinearGraphSinkAdditions](LinearGraphSink.lean#L89), [LinearGraphSinkInputIndexing](LinearGraphSink.lean#L95), [LinearGraphSinkFormRecursion](LinearGraphSink.lean#L104).

Direct project dependencies: [proofs/LinearGraphLeafCopies.lean](../../proofs/Arithmetic/LinearGraphLeafCopies.lean), [specs/LinearGraphSink.lean](LinearGraphSink.lean)

Direct dependents: [proofs/LinearGraphInstructionWeights.lean](../../proofs/Arithmetic/LinearGraphInstructionWeights.lean), [proofs.lean](../../proofs.lean)

<a id="file-62"></a>
### 62. LinearGraphInstructionWeights

**Purpose:** Unary and binary instruction edges.

Source: the linear programs of [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10, represented using Definitions 1–2 and 6 of [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), pp. 3–6. A fixed scaling contributes one incoming edge; a sum or difference contributes two, combining coefficients when both operands name the same earlier vertex. These identities show that the graph instruction has the exact requested value and uses no more than the trace's charged number of additions.

**Specification file:** [specs/Arithmetic/LinearGraphInstructionWeights.lean](LinearGraphInstructionWeights.lean).

Definitions and structures: [linearGraphUnaryIncoming](LinearGraphInstructionWeights.lean#L28), [linearGraphBinaryIncoming](LinearGraphInstructionWeights.lean#L34).

Exact statement coverage: **7/7** aliases have proofs.

Statements: [LinearGraphUnarySupport](LinearGraphInstructionWeights.lean#L41), [LinearGraphUnarySum](LinearGraphInstructionWeights.lean#L47), [LinearGraphBinarySupport](LinearGraphInstructionWeights.lean#L53), [LinearGraphBinaryCost](LinearGraphInstructionWeights.lean#L60), [LinearGraphBinarySum](LinearGraphInstructionWeights.lean#L65), [LinearGraphBinaryNonzero](LinearGraphInstructionWeights.lean#L72), [LinearGraphBinarySameParent](LinearGraphInstructionWeights.lean#L77).

Proof locations: [proofs/LinearGraphInstructionWeights.lean](../../proofs/Arithmetic/LinearGraphInstructionWeights.lean)

Direct project dependencies: [specs/LinearGraphSink.lean](LinearGraphSink.lean)

Direct dependents: [proofs/LinearGraphInstructionWeights.lean](../../proofs/Arithmetic/LinearGraphInstructionWeights.lean), [specs/LinearFormGraphs.lean](LinearFormGraphs.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearGraphInstructionWeights.lean](../../proofs/Arithmetic/LinearGraphInstructionWeights.lean).

Verifies **7** exact specification aliases: [LinearGraphUnarySupport](LinearGraphInstructionWeights.lean#L41), [LinearGraphUnarySum](LinearGraphInstructionWeights.lean#L47), [LinearGraphBinarySupport](LinearGraphInstructionWeights.lean#L53), [LinearGraphBinaryCost](LinearGraphInstructionWeights.lean#L60), [LinearGraphBinarySum](LinearGraphInstructionWeights.lean#L65), [LinearGraphBinaryNonzero](LinearGraphInstructionWeights.lean#L72), [LinearGraphBinarySameParent](LinearGraphInstructionWeights.lean#L77).

Direct project dependencies: [proofs/LinearGraphSink.lean](../../proofs/Arithmetic/LinearGraphSink.lean), [specs/LinearGraphInstructionWeights.lean](LinearGraphInstructionWeights.lean)

Direct dependents: [proofs/LinearFormGraphs.lean](../../proofs/Arithmetic/LinearFormGraphs.lean), [proofs.lean](../../proofs.lean)

<a id="file-63"></a>
### 63. LinearFormGraphs

**Purpose:** Graph representations of available linear forms.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definitions 1–2 and 6, pp. 3–6, and the linear-program model in [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10. A graph representation has the original independent coordinates as its actual sources. Its vertex forms obey the literal predecessor equations. Every nonzero value available in the trace is represented exactly at some vertex; the freely available zero needs no independent graph input or vertex. The constructors below establish existence of these records.

**Specification file:** [specs/Arithmetic/LinearFormGraphs.lean](LinearFormGraphs.lean).

Definitions and structures: [LinearFormGraph](LinearFormGraphs.lean#L30), [additions](LinearFormGraphs.lean#L58), [Contains](LinearFormGraphs.lean#L61), [Realizes](LinearFormGraphs.lean#L66).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [LinearFormGraphPathForm](LinearFormGraphs.lean#L78), [LinearFormGraphBase](LinearFormGraphs.lean#L83), [LinearFormGraphRealizesAppend](LinearFormGraphs.lean#L88), [LinearFormGraphSink](LinearFormGraphs.lean#L95).

Proof locations: [proofs/LinearFormGraphs.lean](../../proofs/Arithmetic/LinearFormGraphs.lean)

Direct project dependencies: [specs/LinearGraphInstructionWeights.lean](LinearGraphInstructionWeights.lean), [specs/LinearMatrixPrograms.lean](LinearMatrixPrograms.lean)

Direct dependents: [proofs/LinearFormGraphs.lean](../../proofs/Arithmetic/LinearFormGraphs.lean), [specs/LinearFormGraphSteps.lean](LinearFormGraphSteps.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearFormGraphs.lean](../../proofs/Arithmetic/LinearFormGraphs.lean).

Verifies **4** exact specification aliases: [LinearFormGraphPathForm](LinearFormGraphs.lean#L78), [LinearFormGraphBase](LinearFormGraphs.lean#L83), [LinearFormGraphRealizesAppend](LinearFormGraphs.lean#L88), [LinearFormGraphSink](LinearFormGraphs.lean#L95).

Direct project dependencies: [proofs/LinearGraphFormPrograms.lean](../../proofs/Arithmetic/LinearGraphFormPrograms.lean), [proofs/LinearGraphInstructionWeights.lean](../../proofs/Arithmetic/LinearGraphInstructionWeights.lean), [specs/LinearFormGraphs.lean](LinearFormGraphs.lean)

Direct dependents: [proofs/LinearFormGraphSteps.lean](../../proofs/Arithmetic/LinearFormGraphSteps.lean), [proofs.lean](../../proofs.lean)

<a id="file-64"></a>
### 64. LinearFormGraphSteps

**Purpose:** Converting each trace instruction to a graph.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1's free-scalings linear programs, pp. 9–10, represented in the graph model of [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definitions 1–2 and 6, pp. 3–6. Copies reuse vertices and zeros need none. A nonzero fixed scaling adds a unary vertex at zero addition cost. Binary operations use at most two incoming edges; equal-parent subtraction is simply zero. These statements preserve the entire available trace history.

**Specification file:** [specs/Arithmetic/LinearFormGraphSteps.lean](LinearFormGraphSteps.lean).

Exact statement coverage: **4/4** aliases have proofs.

Statements: [LinearFormGraphPreservesRealizes](LinearFormGraphSteps.lean#L29), [LinearFormGraphScale](LinearFormGraphSteps.lean#L35), [LinearFormGraphAdd](LinearFormGraphSteps.lean#L42), [LinearFormGraphSubtract](LinearFormGraphSteps.lean#L49).

Proof locations: [proofs/LinearFormGraphSteps.lean](../../proofs/Arithmetic/LinearFormGraphSteps.lean)

Direct project dependencies: [specs/LinearFormGraphs.lean](LinearFormGraphs.lean)

Direct dependents: [proofs/LinearFormGraphSteps.lean](../../proofs/Arithmetic/LinearFormGraphSteps.lean), [specs/LinearTraceGraphs.lean](LinearTraceGraphs.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearFormGraphSteps.lean](../../proofs/Arithmetic/LinearFormGraphSteps.lean).

Verifies **4** exact specification aliases: [LinearFormGraphPreservesRealizes](LinearFormGraphSteps.lean#L29), [LinearFormGraphScale](LinearFormGraphSteps.lean#L35), [LinearFormGraphAdd](LinearFormGraphSteps.lean#L42), [LinearFormGraphSubtract](LinearFormGraphSteps.lean#L49).

Direct project dependencies: [proofs/LinearFormGraphs.lean](../../proofs/Arithmetic/LinearFormGraphs.lean), [specs/LinearFormGraphSteps.lean](LinearFormGraphSteps.lean)

Direct dependents: [proofs/LinearTraceGraphs.lean](../../proofs/Arithmetic/LinearTraceGraphs.lean), [proofs.lean](../../proofs.lean)

<a id="file-65"></a>
### 65. LinearTraceGraphs

**Purpose:** Every linear trace has a graph with no larger addition count.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10, and [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Definitions 1–2, 6–7 and Theorem 2, pp. 3–7. Convert the actual semantic trace instruction by instruction, keeping all nonzero available forms at graph vertices and preserving the original independent inputs. Nonzero matrix rows permit selection of exact output vertices. Nonzero columns then permit the already proved output normalization and reversal. Thus the graph transposition count applies to every trace, including free scaling, zero initialization, copies and reuse.

**Specification file:** [specs/Arithmetic/LinearTraceGraphs.lean](LinearTraceGraphs.lean).

Exact statement coverage: **5/5** aliases have proofs.

Statements: [LinearMatrixFormBasis](LinearTraceGraphs.lean#L32), [LinearMatrixRowFormNonzero](LinearTraceGraphs.lean#L39), [LinearFormTraceGraph](LinearTraceGraphs.lean#L45), [LinearMatrixProgramGraph](LinearTraceGraphs.lean#L52), [LinearMatrixProgramTransposeBound](LinearTraceGraphs.lean#L62).

Proof locations: [proofs/LinearTraceGraphs.lean](../../proofs/Arithmetic/LinearTraceGraphs.lean)

Direct project dependencies: [specs/LinearFormGraphSteps.lean](LinearFormGraphSteps.lean), [specs/LinearGraphOutputNormalization.lean](LinearGraphOutputNormalization.lean)

Direct dependents: [proofs/LinearTraceGraphs.lean](../../proofs/Arithmetic/LinearTraceGraphs.lean), [specs/LinearMatrixTransposition.lean](LinearMatrixTransposition.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearTraceGraphs.lean](../../proofs/Arithmetic/LinearTraceGraphs.lean).

Verifies **5** exact specification aliases: [LinearMatrixFormBasis](LinearTraceGraphs.lean#L32), [LinearMatrixRowFormNonzero](LinearTraceGraphs.lean#L39), [LinearFormTraceGraph](LinearTraceGraphs.lean#L45), [LinearMatrixProgramGraph](LinearTraceGraphs.lean#L52), [LinearMatrixProgramTransposeBound](LinearTraceGraphs.lean#L62).

Direct project dependencies: [proofs/LinearFormGraphSteps.lean](../../proofs/Arithmetic/LinearFormGraphSteps.lean), [proofs/LinearGraphOutputNormalization.lean](../../proofs/Arithmetic/LinearGraphOutputNormalization.lean), [proofs/LinearMatrixPrograms.lean](../../proofs/Arithmetic/LinearMatrixPrograms.lean), [specs/LinearTraceGraphs.lean](LinearTraceGraphs.lean)

Direct dependents: [proofs/LinearMatrixTransposition.lean](../../proofs/Arithmetic/LinearMatrixTransposition.lean), [proofs.lean](../../proofs.lean)

<a id="file-66"></a>
### 66. LinearMatrixTransposition

**Purpose:** Source graph minima, real trace minima and matrix transposition.

Source: [sources/literature/KKB1986/paper.pdf](../../sources/literature/KKB1986/paper.pdf), Theorem 2, printed p. 7, over arbitrary commutative rings. Its real case is used by [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, p. 10. The source graph minimum is formalized in its full coefficient-ring generality. Over the reals it equals the minimum over actual semantic linear traces, with copying, reuse and fixed scaling free. Both source hypotheses, no zero rows and no zero columns, are explicit. The trace-to-graph conversion, exact-output normalization, graph reversal and graph-to-trace construction are proved separately and are used to obtain these results.

**Specification file:** [specs/Arithmetic/LinearMatrixTransposition.lean](LinearMatrixTransposition.lean).

Exact cited-source witnesses in this file:

- [Theorem 2](../../sources/literature/KKB1986/paper.pdf#page=7): [KKBGraphTransposeMinimum](LinearMatrixTransposition.lean#L123), [KKBGraphMinimumAttained](LinearMatrixTransposition.lean#L107), [KKBGraphProgramExists](LinearMatrixTransposition.lean#L78), [KKBGraphProgramTranspose](LinearMatrixTransposition.lean#L85), [KKBDirectMatrixAcyclic](LinearMatrixTransposition.lean#L59), [KKBDirectMatrixPathMatrix](LinearMatrixTransposition.lean#L64), [KKBDirectMatrixEndpoints](LinearMatrixTransposition.lean#L69), [KKBGraphMinimumEqTrace](LinearMatrixTransposition.lean#L115), [KKBGraphProgramTrace](LinearMatrixTransposition.lean#L92), [LinearMatrixProgramKKBGraph](LinearMatrixTransposition.lean#L98), [LinearMatrixTransposeMinimum](LinearMatrixTransposition.lean#L142), [LinearMatrixTransposeProgram](LinearMatrixTransposition.lean#L159), [LinearMatrixMinimumDifference](LinearMatrixTransposition.lean#L150).

Definitions and structures: [KKBMatrixGraphProgram](LinearMatrixTransposition.lean#L34), [kkbGraphAdditionMinimum](LinearMatrixTransposition.lean#L46), [kkbDirectMatrixWeights](LinearMatrixTransposition.lean#L52).

Exact statement coverage: **14/14** aliases have proofs.

Statements: [KKBDirectMatrixAcyclic](LinearMatrixTransposition.lean#L59), [KKBDirectMatrixPathMatrix](LinearMatrixTransposition.lean#L64), [KKBDirectMatrixEndpoints](LinearMatrixTransposition.lean#L69), [KKBGraphProgramExists](LinearMatrixTransposition.lean#L78), [KKBGraphProgramTranspose](LinearMatrixTransposition.lean#L85), [KKBGraphProgramTrace](LinearMatrixTransposition.lean#L92), [LinearMatrixProgramKKBGraph](LinearMatrixTransposition.lean#L98), [KKBGraphMinimumAttained](LinearMatrixTransposition.lean#L107), [KKBGraphMinimumEqTrace](LinearMatrixTransposition.lean#L115), [KKBGraphTransposeMinimum](LinearMatrixTransposition.lean#L123), [LinearMatrixTransposeMinimumLe](LinearMatrixTransposition.lean#L133), [LinearMatrixTransposeMinimum](LinearMatrixTransposition.lean#L142), [LinearMatrixMinimumDifference](LinearMatrixTransposition.lean#L150), [LinearMatrixTransposeProgram](LinearMatrixTransposition.lean#L159).

Proof locations: [proofs/LinearMatrixTransposition.lean](../../proofs/Arithmetic/LinearMatrixTransposition.lean)

Direct project dependencies: [specs/LinearTraceGraphs.lean](LinearTraceGraphs.lean)

Direct dependents: [proofs/LinearMatrixTransposition.lean](../../proofs/Arithmetic/LinearMatrixTransposition.lean), [specs/FusionAdditionMinimum.lean](FusionAdditionMinimum.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/LinearMatrixTransposition.lean](../../proofs/Arithmetic/LinearMatrixTransposition.lean).

Exact cited-source witnesses in this file:

- [Theorem 2](../../sources/literature/KKB1986/paper.pdf#page=7): [KKBGraphTransposeMinimum](LinearMatrixTransposition.lean#L123), [KKBGraphMinimumAttained](LinearMatrixTransposition.lean#L107), [KKBGraphProgramExists](LinearMatrixTransposition.lean#L78), [KKBGraphProgramTranspose](LinearMatrixTransposition.lean#L85), [KKBDirectMatrixAcyclic](LinearMatrixTransposition.lean#L59), [KKBDirectMatrixPathMatrix](LinearMatrixTransposition.lean#L64), [KKBDirectMatrixEndpoints](LinearMatrixTransposition.lean#L69), [KKBGraphMinimumEqTrace](LinearMatrixTransposition.lean#L115), [KKBGraphProgramTrace](LinearMatrixTransposition.lean#L92), [LinearMatrixProgramKKBGraph](LinearMatrixTransposition.lean#L98), [LinearMatrixTransposeMinimum](LinearMatrixTransposition.lean#L142), [LinearMatrixTransposeProgram](LinearMatrixTransposition.lean#L159), [LinearMatrixMinimumDifference](LinearMatrixTransposition.lean#L150).

Verifies **14** exact specification aliases: [KKBDirectMatrixAcyclic](LinearMatrixTransposition.lean#L59), [KKBDirectMatrixPathMatrix](LinearMatrixTransposition.lean#L64), [KKBDirectMatrixEndpoints](LinearMatrixTransposition.lean#L69), [KKBGraphProgramExists](LinearMatrixTransposition.lean#L78), [KKBGraphProgramTranspose](LinearMatrixTransposition.lean#L85), [KKBGraphProgramTrace](LinearMatrixTransposition.lean#L92), [LinearMatrixProgramKKBGraph](LinearMatrixTransposition.lean#L98), [KKBGraphMinimumAttained](LinearMatrixTransposition.lean#L107), [KKBGraphMinimumEqTrace](LinearMatrixTransposition.lean#L115), [LinearMatrixTransposeMinimumLe](LinearMatrixTransposition.lean#L133), [LinearMatrixTransposeMinimum](LinearMatrixTransposition.lean#L142), [LinearMatrixMinimumDifference](LinearMatrixTransposition.lean#L150), [LinearMatrixTransposeProgram](LinearMatrixTransposition.lean#L159), [KKBGraphTransposeMinimum](LinearMatrixTransposition.lean#L123).

Direct project dependencies: [proofs/LinearTraceGraphs.lean](../../proofs/Arithmetic/LinearTraceGraphs.lean), [specs/LinearMatrixTransposition.lean](LinearMatrixTransposition.lean)

Direct dependents: [proofs/FusionAdditionMinimum.lean](../../proofs/Arithmetic/FusionAdditionMinimum.lean), [proofs.lean](../../proofs.lean)

<a id="file-67"></a>
### 67. FusionAdditionMinimum

**Purpose:** Exact unrestricted fusion output addition count.

Source: [sources/literature/FastCD2026/paper.pdf](../../sources/literature/FastCD2026/paper.pdf), Proposition 4.1, pp. 9–10. The fusion matrix has `2q` rows and `3|τ|` columns, all nonzero. Its transpose minimum is exactly `2q`. The fully proved unrestricted transposition principle therefore gives minimum `3|τ|` for the original independent-product output map. Here the minimization is over all actual linear traces, with no graph-realization hypothesis on the programs.

**Specification file:** [specs/Arithmetic/FusionAdditionMinimum.lean](FusionAdditionMinimum.lean).

Exact statement coverage: **2/2** aliases have proofs.

Statements: [FusionOutputAdditionMinimum](FusionAdditionMinimum.lean#L30), [FusionOutputProgramLowerBound](FusionAdditionMinimum.lean#L38).

Proof locations: [proofs/FusionAdditionMinimum.lean](../../proofs/Arithmetic/FusionAdditionMinimum.lean)

Direct project dependencies: [specs/FusionTransposePrograms.lean](FusionTransposePrograms.lean), [specs/LinearMatrixTransposition.lean](LinearMatrixTransposition.lean)

Direct dependents: [proofs/FusionAdditionMinimum.lean](../../proofs/Arithmetic/FusionAdditionMinimum.lean), [specs/2609.11588/NonrecursiveAdditionLowerBound.lean](../2609.11588/NonrecursiveAdditionLowerBound.lean), [specs.lean](../../specs.lean)

**Proof file:** [proofs/Arithmetic/FusionAdditionMinimum.lean](../../proofs/Arithmetic/FusionAdditionMinimum.lean).

Verifies **2** exact specification aliases: [FusionOutputAdditionMinimum](FusionAdditionMinimum.lean#L30), [FusionOutputProgramLowerBound](FusionAdditionMinimum.lean#L38).

Direct project dependencies: [proofs/FusionTransposePrograms.lean](../../proofs/Arithmetic/FusionTransposePrograms.lean), [proofs/LinearMatrixTransposition.lean](../../proofs/Arithmetic/LinearMatrixTransposition.lean), [specs/FusionAdditionMinimum.lean](FusionAdditionMinimum.lean)

Direct dependents: [proofs/2609.11588/NonrecursiveAdditionLowerBound.lean](../../proofs/2609.11588/NonrecursiveAdditionLowerBound.lean), [proofs.lean](../../proofs.lean)

## Maintaining this guide

Run `python3 scripts/review-guides` after changing modules, imports, source comments, or statements. Run `python3 scripts/review-guides --check` to check every guide without writing them. Every project Lean file must be rooted, indexed, and linked; all project imports must resolve. Run `scripts/check` for the separate Lean build and kernel-axiom audit.
