# cd-complexity

Lean 4 formalizations of the papers *Quasilinear multiplication in the Cayley–Dickson tower*
([arXiv:2609.11588](https://arxiv.org/abs/2609.11588)) and *Quasilinear multiplication in
Cayley–Dickson loop algebras* ([arXiv:2611.39853](https://arxiv.org/abs/2611.39853)), built with
Lean 4.35.0 and Mathlib v4.35.0.

*Arithmetic complexity and tensor rank for Cayley–Dickson multiplication*
([draft](draft.pdf), [Lean 4 formalization](CDComplexity.lean)) establishes the arithmetic
complexity $N(\log N)^{1/2+o(1)}$ over nonzero commutative rings in which $2$ is invertible.
The lower bound uses [OpenAI’s Lean proof for finite Fourier transforms](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean).

The repository also proves bounds on tensor rank and formal border rank for multiplication in
Cayley–Dickson algebras and their loop algebras. In both columns, $N = 2^n$.

```math
\begin{array}{lcc}
\mathbf{Measure} & \mathbf{A_n(R)},\ \text{rank }N & \mathbf{R[Q_n]},\ \text{rank }2N
\\[4pt] \text{Arithmetic complexity} & N(\log N)^{1/2+o(1)} & N(\log N)^{1/2+o(1)}
\\ \text{Bilinear complexity (tensor rank)} & O(N(1+\log^{*} n)) & O(N(1+\log^{*} n))
\\ \text{Formal border rank, lower bound} & N & 2N
\\ \text{Formal border rank, upper bound} & 3N-1 & 4N-1
\end{array}
```

## Licensing

This repository uses two licenses.

- **[MIT](LICENSE)** covers the technical implementation, including the Lean definitions,
  statements, and proofs, the scripts, and the configuration.
- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers the
  original prose and mathematical content, including this README, the review guides, and the
  documentation comments in the Lean files, to the extent protected by copyright. The paper sources
  in [sources/](sources/) are the arXiv versions of the two papers, which arXiv distributes under the
  same license.
