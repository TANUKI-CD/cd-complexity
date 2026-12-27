# Batched Walsh lower bound

[Lower.lean](Lower.lean) proves `CDComplexity.fourier_lower`. For a field
in which 2 is nonzero, every binary linear circuit for J copies of the
Walsh matrix of order 2ᵏ has at least

    (2⁻¹⁰⁰ / 400 / 128) · J · 2ᵏ · √k

gates when k and J are positive. A single circuit can use wires from all
copies. Coefficients and final readout scalings are arbitrary field elements.

## From a product to a batch

[WalshCircuit](../WalshCircuit.lean) extracts the required rows at a cost
bounded by the original program size. [Circuit](Circuit.lean) assigns one
register to each new linear combination, keeping all scalar multiples of
an available row readable at no further cost. [Characters](Characters.lean)
identifies the signed entries in the recursive basis with the complete
character table of a product of groups of order two. [Batched](Batched.lean)
reorders rows and columns to match the block diagonal matrix in the
[finite Fourier proof](../../vendor/openai-math/README.md).

## The two ranges

* [Outputs](Outputs.lean) assigns a different gate to every output. For
  k ≥ 1 no row is supported on just one input, and two distinct rows
  cannot be proportional. The gate count J · 2ᵏ suffices when √k ≤ 1000.
* [Estimate](Estimate.lean) handles √k ≥ 1000. An exact circuit gives a
  realization with zero errors, so the robust
  [large-order theorem](../../vendor/openai-math/OAI/LinearAlgebra/FiniteFourier/BatchedLargeOrders.lean)
  applies. [Lower](Lower.lean) obtains its geometric hypotheses from
  [the spectral plane over the algebraic closure](../../vendor/openai-math/OAI/LinearAlgebra/SpectralBooks/EveryField.lean)
  and [its radial limit](../../vendor/openai-math/OAI/LinearAlgebra/FiniteFourier/RadialPlaneLaws.lean).

[LowerReduction](../LowerReduction.lean) reduces modulo a maximal ideal.
The restriction at level n uses k = n − 2. Since n ≤ 3k for n ≥ 3,
[Theorem A](../TheoremA.lean) divides the displayed coefficient by 4√3.
This gives the same positive constant for multiplication, multiplication
by the fixed vector of ones, and arbitrary independent pairs.
