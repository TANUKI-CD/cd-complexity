# Proof guide

The [paper](../draft.pdf) uses the same ordering of the basis as the recursive
doubling used in this repository. All declarations below are in the
`CDComplexity` namespace. From the repository root run
`scripts/build-serial.sh CDComplexity` for a memory-limited build.
The [entry point](../CDComplexity.lean) checks the axiom dependencies of the
main results at build time. It rejects any axiom outside `propext`,
`Classical.choice` and `Quot.sound`. Use the following Lean commands to inspect
individual statements and dependencies.

```lean
import CDComplexity

#check CDComplexity.theoremA
#check CDComplexity.theoremB
#check CDComplexity.theoremC
#check CDComplexity.theoremD
#check CDComplexity.walsh_direct_sum
#check CDComplexity.theoremA_over_field
#check CDComplexity.parameter_lower
#check CDComplexity.linear_rank_iff
#check CDComplexity.linear_gates
#check CDComplexity.cube_arithmetic_all_pos
#check CDComplexity.cube_map_arithmetic_pos
#check CDComplexity.Triangular.walsh_cut
#check CDComplexity.omega_arithmetic_pos
#check CDComplexity.theoremB_rational
#check CDComplexity.arithmetic_theta_rational
#check CDComplexity.programs_theta
#check CDComplexity.cd_isTheta ℝ
#check CDComplexity.loop_isTheta ℝ
#check CDComplexity.walshArith_halves
#check CDComplexity.Endpoint.walshArith_iff_program
#check CDComplexity.arithmetic_vs_walsh
#check CDComplexity.sharp_iff_dyadic
#check CDComplexity.cd_arith_iff_pointwise
#check CDComplexity.loop_arith_iff_pointwise
#check CDComplexity.theoremB_height
#check CDComplexity.arithmetic_large_characteristic
#check CDComplexity.cd_arith_iff_prime
#check CDComplexity.loop_arith_iff_prime
#check CDComplexity.products_theta
#check CDComplexity.real_parameter_theta
#check CDComplexity.parameter_iff_pointwise
#print axioms CDComplexity.arithmetic_theta_rational
#print axioms CDComplexity.fourier_lower
#print axioms CDComplexity.fourier_upper
#print axioms CDComplexity.theoremA
#print axioms CDComplexity.theoremB
#print axioms CDComplexity.theoremC
#print axioms CDComplexity.theoremD
```

For a wider check, run `lake env lean scripts/Audit.lean` after the full build.
The [audit](../scripts/Audit.lean) checks the axiom dependencies of every
theorem imported from this library, the earlier proofs, Open TANUKI, OpenAI and
Alman's Walsh proof, including private and generated theorems.

## Sharp bounds

The [endpoint guide](Endpoint/README.md) explains the new results beyond
the draft. The [weighted cube](SmallPower/Columns.lean) and
[mirror pairing](SmallPower/Mirror.lean) admit every fixed positive
exponent over the rings of Theorem B. With the [rational Walsh
circuit](../vendor/alman/README.md) this yields
[matching upper and lower bounds](Endpoint/Theta.lean) on both
multiplications over nontrivial commutative ℚ-algebras. The
[asymptotic statements](Endpoint/Asymptotics.lean) use $N=2^n$ and
the natural logarithm. For the full ring class of Theorem B,
[both costs](Endpoint/SameLevel.lean) are within constant factors of the
Walsh cost over the same ring at the same level.
[Joint programs](Endpoint/Joint.lean) also
cover all nonzero real doubling parameters in Remark 3.5. See the [audit notes](Endpoint/AUDIT.md) for
the verification steps and the scope of the result.

## Main results of the draft

| Claim | Entry points | Scope |
| --- | --- | --- |
| A | [theoremA, fixed_multiplier_lower, batch_lower](TheoremA.lean), [cd_arith_lower](Arithmetic/Lower.lean) | The positive absolute constant applies to arbitrary joint circuits for J products at level n ≥ 3, including the fixed multiplier. The direct-sum Walsh estimate is proved in Lean. |
| Remarks 3.4 and 3.5 | [theoremA_over_field, parameter_lower](TheoremA.lean) | For the standard tower it suffices that 2 survives in one field receiving a map from R. For arbitrary unit doubling parameters the bound applies to J independent products when 2 is a unit. |
| B | [theoremB, cube_arithmetic](TheoremB.lean) | Unconditional for nontrivial commutative rings where 2 is a unit. [Proposition 5.4](CubeArithmetic.lean) covers all K ≥ 2^L. |
| C | [theoremC, cube_rank_bound](TheoremC.lean), [loop_rank_bound](Loops.lean) | The exact-rank bound is O(N(1 + log* n)). Multiplication uses the unit hypothesis on 2. The mirror bound and Proposition 5.5 (`cube_rank_all`) hold over every nonzero commutative ring. |
| D | [theoremD, theoremD_field](Border/Multiplication.lean), [theoremD_mirrors, theoremD_mirrors_field](Border/Mirrors.lean), [theoremD_real, theoremD_mirrors_real](TheoremD.lean) | Formal Laurent degenerations over rings, secant equations over fields, and real closure with rational approximations. No Fourier or cube hypothesis. |
| Corollary 9.1 | [Loops](Loops.lean), [lower](Arithmetic/Lower.lean), [upper](Arithmetic/Loop.lean), [loop_exponent](Consequences.lean) | Arithmetic exponent, rank and formal border bounds under the paper's ring assumptions. Also includes field and real border bounds. |
| Consequences | [cd_exponent, cd_rank_small, linear_gates](Consequences.lean), [linear_gates_of_walsh](Consequences/LinearCost.lean), [mirror_sublog, linear_rank_iff](Consequences/Rank.lean) | Includes the exponent limit, separation of arithmetic cost and rank, and equivalence of the two linear-rank questions. |

The corollary after Theorem C holds at the level of individual programs.
For every fixed B and all sufficiently large n, `linear_gates` applies
to every joint circuit with at most B · J · 2ⁿ · (1 + log* n) products of
two wires. Its additions, subtractions and scalar multiplications together
cost at least (c/2) · J · 2ⁿ · √n, with c from Theorem A. The threshold
is uniform in the ring and J. For a bilinear algorithm, use the scalar
multiplication instruction for the fixed coefficients of the linear maps.

## The binary Fourier theorem

The paper cites [Ope26] in the [bibliography](../references.bib) for the
Fourier estimates. [`walsh_direct_sum`](Fourier.lean) proves both inequalities
in Theorem 2.5 for the minimum size of a single linear circuit on J blocks.
The lower constant is independent of ε. Both constants are uniform in the
field, transform length and number of blocks.

The [upper bound](Walsh/README.md) is proved directly over ℤ[1/2]. The
[linear circuit proof](Walsh/Linear.lean) runs one program per block
and takes linear parts in the common input space. It proves that the
minimum is attained, even for fields of characteristic two. In the
same file, `walsh_ring` gives the forward and normalized transforms
over rings with 2 invertible, as in Corollary 2.6. The
[lower bound](WalshLower/README.md) uses the [vendored finite Fourier
and spectral geometry proofs](../vendor/openai-math/README.md). The
[reduction](LowerReduction.lean) can be built separately with
`lake build CDComplexity.LowerReduction`. The targets `CDComplexity.TheoremB`,
`CDComplexity.TheoremC` and `CDComplexity.TheoremD` also build independently
of the large spectral geometry dependency.

## Checking the reduction separately

Run `lake build CDComplexity.Conditional` to check the draft with the
Fourier lower estimate exposed as a hypothesis. This [entry point](Conditional.lean)
does not import the spectral plane. Theorems B, C and D and the equivalence
`linear_rank_iff` have the same statements in both builds.

For a positive constant c, [WalshLowerAt J c](LowerReduction.lean) bounds
the size of a single linear circuit computing J independent Walsh transforms
of order 2ᵏ by at least c · J · 2ᵏ · √k, over every field of characteristic
other than two. The reduction preserves J. In particular,

* `WalshLowerAt 1 c` suffices for the fixed multiplier, the arithmetic
  [lower bounds](Arithmetic/LowerTransfer.lean) for both algebras,
  their [exponent limits](Consequences/Exponent.lean) and the
  [little-o comparisons](Consequences/Separation.lean).
* `FourierLowerBound c` gives this estimate for every positive J with
  the same c, as needed for the full joint statement of Theorem A.

```lean
import CDComplexity.Conditional

#check CDComplexity.theoremA_of_fourier
#check CDComplexity.fixed_multiplier_lower_of_walsh
#check CDComplexity.parameter_lower_of_walsh
#check CDComplexity.cd_exponent_of_walsh
#check CDComplexity.loop_rank_small_of_walsh
#print axioms CDComplexity.theoremA_of_fourier
```

Both estimates are explicit arguments to the relevant theorems.
The full build supplies them from [fourier_lower](WalshLower/Lower.lean).

## Definitions and proof dependencies

* [Coordinates](Coordinates.lean) identifies the signed XOR tensor in Open TANUKI
  with the recursive product used in the earlier proofs. [Trilinear](Trilinear.lean)
  and [Ranks](Ranks.lean) relate trilinear decompositions, bilinear algorithms,
  and the two libraries' tensor ranks.
* Lemma 2.2 and Proposition 2.3 use `imaginary_product` and
  `scalar_imaginary_product` from the earlier [imaginary-part proofs](../proofs/2609.11588/Imaginary.lean).
  Lemma 2.4 is `anticommutator` in [Halving](Halving.lean).
* [Steps](Arithmetic/Steps.lean) compiles composed operations to straight-line
  programs. [Complexity](Arithmetic/Complexity.lean) defines arithmetic complexity
  as the minimum total cost of computing formal output polynomials. Constants
  cost zero and scalar multiplications cost one. [Derivative](Arithmetic/Derivative.lean)
  and [Readout](Arithmetic/Readout.lean) prove the factor-five derivative bound
  over commutative rings.
* [Restriction](Restriction.lean), [LinearPart](LinearPart.lean), and
  [WalshCircuit](WalshCircuit.lean) prove the sign formula, the Walsh restriction,
  and extraction of linear circuits from arbitrary polynomial programs.
  [Fourier](Arithmetic/Fourier.lean) transfers the upper bound from ℤ[1/2].
* [Parameters](Parameters.lean) proves the extension to arbitrary unit doubling
  parameters by using the earlier paper's [diagonal change of basis](../proofs/2609.11588/TowerScaling.lean).
  Over an algebraic closure of a residue field, choose τₖ with μₖτₖ² = −1.
  Scaling the second half at each doubling identifies the standard product
  with the parameterized product. The change of basis and its inverse act
  by scalar multiples on linear circuit rows, preserving the gate bound.
* The [binary Walsh proof](Walsh/README.md) includes spectral prediction,
  error correction, sharing across independent inputs, and the recursion
  for arbitrary lengths. All of these circuits count scalar multiplications.
* [Halving](Halving.lean), [Mirror](Mirror.lean), [Transform](Transform.lean),
  and [WalshHaar](WalshHaar.lean) prove the identities in Section 4.
  The two versions of Proposition 4.5 are `walsh_haar` and `cross_identity`.
  [Tagged](Tagged.lean) and [Recovery](Recovery.lean) prove the converse.
  [Arithmetic/Reduction](Arithmetic/Reduction.lean) and
  [RankReduction](RankReduction.lean) give the four bounds of Proposition 4.8
  with explicit costs.
* [Gray](Gray.lean), [Paths](Paths.lean), and [Cut](Cut.lean) prove the permutation
  and decomposition in Lemmas 5.1 and 5.2. [Arithmetic/Cut](Arithmetic/Cut.lean)
  counts the sign changes, additions, and calls on the subtrees.
  [Clifford](Clifford.lean) and [IntegralClifford](IntegralClifford.lean) give
  the four-term identity, including a proof using bit projections that avoids
  division by two. [Shared](Shared.lean) proves Corollary 6.2 for arbitrary
  finite free algebras.
* [Atom](Local/Atom.lean), [Table](Local/Table.lean), and [Apply](Local/Apply.lean)
  prove the local circuit bound. [Neighbors](Local/Neighbors.lean) diagonalizes
  the neighbor sum. [Code](Local/Code.lean) uses integer cubics and
  [Monomial](Local/Monomial.lean) represents monomials by multisets with a
  blank letter. [Step](Local/Step.lean) proves the alternating identity.
  [Width](Local/Width.lean) pairs equal positions, leaving at most six
  exceptions in the final step. [Alternate](Local/Alternate.lean) uses
  a+1 steps with integer degree bounds. [Batch](Local/Batch.lean),
  [Root](Local/Root.lean) and [Growth](Local/Growth.lean) handle padding
  and the asymptotic estimates. [ArithmeticRecurrence](ArithmeticRecurrence.lean)
  transfers the result to the tree and the products.
* [Directions](Cube/Directions.lean) counts short integer combinations by
  signed words. [Gaussian](Cube/Gaussian.lean), [WeightedShell](Cube/WeightedShell.lean)
  and [Configuration](Cube/Configuration.lean) construct the point sets by
  a finite Gaussian sum. [Supply](Cube/Supply.lean) bounds the number of bits
  per point separately from its squared norm.
* [Preimage](Cube/Preimage.lean), [Selection](Cube/Selection.lean),
  [Interpolation](Cube/Interpolation.lean), [Edge](Cube/Edge.lean) and
  [Assemble](Cube/Assemble.lean) give a scaled matrix identity.
  [Amplify](Cube/Amplify.lean) and [Support](Cube/Support.lean) count the
  possible weights at each vertex.
* [Midpoints](Cube/Midpoints.lean) proves the alternating determinant identity
  of Lemma 7.3. [Semilocal](Cube/Semilocal.lean) lifts choices by the Chinese
  remainder theorem. [ExactSelection](Cube/ExactSelection.lean) proves the
  invertible matrix identity and Corollary 7.4. [SharedRank](Cube/SharedRank.lean)
  gives Proposition 7.5 with its stated logarithms and no residue-field constraint.
* The descent in Section 7 has a different proof in Lean. Over a truncated
  polynomial ring, the common factor t^a shifts a+1 independent input
  coefficients into the last a+1 positions. [BatchProduct](Cube/BatchProduct.lean)
  recovers them by projection. [SecondShift](Cube/SecondShift.lean) applies the
  same construction to multiplication in that ring before using Corollary 6.2.
  [Count](Cube/Count.lean) and [CopyThreshold](Cube/CopyThreshold.lean) give
  the required number of copies. They must share the weights.
  [Cube.uniform_copies](Cube/SharedRank.lean) supplies the witness of Lemma 7.7.
  A single power of two depending only on L works over every nonzero
  commutative ring, including those with small residue fields. The recurrence
  in [RankRecurrence](RankRecurrence.lean) retains the iterated logarithm
  for exact rank.
* [Formal](Border/Formal.lean) defines formal rank, compares it with Open TANUKI
  Laurent degenerations over fields and proves the base change inequality.
  [Linear](Border/Linear.lean) proves subadditivity, monotonicity under linear
  maps and the general minor lower bounds of Section 2. The determinant
  argument also applies to a nonzero minor that vanishes in every residue field.
* [TreeForms](Border/TreeForms.lean), [TreeIdentity](Border/TreeIdentity.lean),
  [Moments](Border/Moments.lean), [FirstLimit](Border/FirstLimit.lean),
  [Poles](Border/Poles.lean),
  [PoleLimit](Border/PoleLimit.lean), and [Specialize](Border/Specialize.lean)
  derive the degeneration. [FixedFactors](Border/FixedFactors.lean) proves
  coefficientwise descent. [Polynomial](Border/Polynomial.lean) and
  [Real](Border/Real.lean) construct the polynomial and rational approximations.
  The three-product projection in [Projection](Border/Projection.lean)
  improves the nonsplit mirror upper bound to 37N−3. The split bound is 13N−1.
