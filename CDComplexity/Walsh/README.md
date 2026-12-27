# Binary Walsh upper bound

[Upper.lean](Upper.lean) proves `CDComplexity.fourier_upper` over ℤ[1/2].
For every real α > 1/2, one constant C suffices for all f to bound the
cost of the transform on 2^f coordinates by C · 2^f · (1+f)^α. The proof
specializes the prediction and repair method of Sections 4–5 of
[Ope26](../../references.bib) to radix two. It uses the repository's
[Hadamard transform](../../proofs/LoopAlgebras/Hadamard.lean).
[Arithmetic/Fourier.lean](../Arithmetic/Fourier.lean) specializes the
dyadic program to every commutative ring in which 2 is invertible.

## Where the costs are counted

* [Run](Run.lean) composes circuits in the manuscript's [Steps](../Arithmetic/Steps.lean)
  model. A matrix acts on arbitrary inputs in a commutative algebra, so the
  result applies to formal indeterminates. Reading an input or zero is free.
  A scalar multiplication or addition costs one.
* [Fast](Fast.lean) bounds the total cost by
  `(c * (walshCost f / 2^f + 1) + k) * N f` with natural-number division.
  Here N f is the number of entries in **one** array, c counts the recursive
  work of the **entire** batch, and k is independent of f. A zero c still
  allows k · N f charged gates. [Wiring](Wiring.lean) handles selections
  and permutations. [Grid](Grid.lean) applies independent transforms along
  the axes of a product.
* [Template](Template.lean) combines a spectral scheme and a routing identity.
  [Savings](Savings.lean) and [Parameters](Parameters.lean) choose a fixed
  stride s and width p with 4c ≤ p · s^α. [Padding](Padding.lean) uses the
  extra bits of the input to supply p independent transforms, rounding up
  the number of batches. [Average](Average.lean) derives the recurrence
  per output entry. [Upper](Upper.lean) proves the bound by strong induction.

## Prediction and correction

[Interpolation](Interpolation.lean), [Predictor](Predictor.lean) and
[Window](Window.lean) give a polynomial matching the parity of a shifted
mask on a central window of Hamming weights. A finite exponential average
bounds the number of exceptions at every joint sign pattern.
[Pencil](Pencil.lean) and [Cycle](Cycle.lean) evaluate this polynomial by
a power of a matrix affine in the query signs. [Potter](Potter.lean)
proves cancellation of the mixed terms by rotating words.

[Shifts](Shifts.lean) uses all shifts. [Repair](Repair.lean) combines a
Vandermonde check with a cubic that has a double zero in the prediction
error. [Roots](Roots.lean) supplies the needed phases and nodes over a
finite free extension. [Expansion](Expansion.lean) replaces the extension
by matrices over the base. [Finite](Finite.lean) bounds the number of
check rows U in terms of the input rows W and the m queries by
2m³ · |U| ≤ |W|. [Spectrum](Spectrum.lean) and [Parallel](Parallel.lean)
lift the pointwise identity to arrays. Counting all repeated terms
separately gives nine predictor applications and four check-row tables.

## Geometry of a query

[Binary](Binary.lean), [Cross](Cross.lean) and [Queries](Queries.lean)
group bits into pairs of f-bit axes. The normalized cross transform is
a swap conjugated by a transform on the first axis. The elementary
abelian group of swaps has the projections in [Action](Action.lean).
[Conversion](Conversion.lean) charges one basis change in each direction
per check row. For odd m the full mask transforms every pair, so
[Flatten](Flatten.lean) recovers an ordinary batch of binary transforms.

The labels of [Rectangles](Rectangles.lean) are words. A binomial
interpolant accounts for odd numbers of matching letters. [Letters](Letters.lean)
and [Free](Free.lean) partition the even cases by the first differing
digit. [Routing](Routing.lean) proves the exact identity on the labels,
including the two counting estimates. [Bundle](Bundle.lean),
[BundleCost](BundleCost.lean) and [Transfer](Transfer.lean) calculate the
cost of each factorization and sum the contributions.

[Arrange](Arrange.lean) puts one queried pair and all auxiliary pairs in
common coordinates. [Dual](Dual.lean), [Separate](Separate.lean) and
[Mix](Mix.lean) construct changes of basis over the binary field. On an
orthogonal rectangle they separate input and output directions into
complementary coordinate sets. [Slice](Slice.lean) factors the transform
at this cut. [Splice](Splice.lean) proves that translating a coset gives
a permutation and diagonal signs on its partial transform.
[Transit](Transit.lean) and [Sharing](Sharing.lean) use this to charge
only once per incident label, independently of m.

