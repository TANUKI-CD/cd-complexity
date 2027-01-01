# Sharp arithmetic bounds

For $N=2^n$, the main result is

$$
\operatorname{AC}(A_n(R))=\Theta(N\sqrt{\log N}), \qquad
\operatorname{AC}(R[Q_n])=\Theta(N\sqrt{\log N})
$$

over every nontrivial commutative $\mathbb Q$-algebra $R$. This includes
$\mathbb Q$, $\mathbb R$ and $\mathbb C$. The signed loop has $2N$ elements.
The constants are uniform in $R$. The [original manuscript](../../draft.pdf)
gives the earlier bounds over the larger class of nontrivial commutative rings
where $2$ is invertible.

A [proof note](SharpBounds.pdf) ([TeX source](SharpBounds.tex)) gives
the matrix recurrences and the copy and gate counts in detail.
The [audit](AUDIT.md) gives the commands for the serial build, axiom
check and kernel replay.

| Lean file | Result |
| --- | --- |
| [Theta](Theta.lean) | `arithmetic_theta_rational` gives positive lower and upper constants for both minimum costs for every $n\ge 3$. |
| [Programs](Programs.lean) | `programs_theta` states the lower bounds on all successful programs and existence of matching programs directly on ordinary inputs. |
| [Asymptotics](Asymptotics.lean) | `cd_isTheta` and `loop_isTheta` express the two results using Mathlib's `=Θ[atTop]` and the natural logarithm. |
| [Joint](Joint.lean) | `products_theta`, `parameter_theta` and `real_parameter_theta` give matching upper and lower bounds for joint programs. |
| [Rational](Rational.lean) | `theoremB_rational` gives the upper bound for all levels, with $\sqrt{1+n}$ in place of $\sqrt n$. |
| [Height](Height.lean) and [Characteristic](Characteristic.lean) | `theoremB_height` checks the required denominators at a single level. `arithmetic_large_characteristic` gives the two-sided estimate when the prime characteristic is sufficiently large as a function of $n$. |
| [Columns](../SmallPower/Columns.lean) | `cube_arithmetic_all_pos` covers the weighted directed cube, arbitrary $K\ge 2^L$ and any fixed positive exponent. |
| [Adjacency](../SmallPower/Adjacency.lean) | `cube_map_arithmetic_pos` computes all the weighted adjacency outputs at the same asymptotic cost. |
| [Mirror](../SmallPower/Mirror.lean) | `omega_arithmetic_pos` bounds the mirror pairing by $O_\alpha(2^n(1+n)^\alpha)$ for every $\alpha>0$. |
| [SameLevel](SameLevel.lean) | `arithmetic_vs_walsh` compares both multiplication costs to the Walsh cost over the same ring at the same level. This holds uniformly over the full class of Theorem B. |
| [Equivalence](Equivalence.lean) | `cd_sharp_iff_walsh` and `loop_sharp_iff_walsh` apply over a fixed nontrivial commutative ring with 2 invertible. `sharp_iff_dyadic` characterizes the uniform upper bound over this class in universe zero. |

The complexity model is the one in [Arithmetic/Complexity](../Arithmetic/Complexity.lean).
A single straight-line program takes two independent formal input vectors and
computes every coordinate of their product. Constants and wire selection are
free. Each addition, subtraction, multiplication by a scalar and multiplication
of two wires costs one. These are existence results for arithmetic circuits.
They give no bound on the time needed to construct a circuit or on numerical
accuracy.

[Pointwise](Pointwise.lean) proves that this minimum also describes
programs evaluated directly on all pairs of elements, with one fixed list
of output wires. This holds over every commutative $\mathbb Q$-algebra.
For the reverse implication, [Values](Values.lean) tests polynomial
identities at rational points after applying arbitrary rational linear
functionals to the coefficients. These separate the coefficients even
when the ring has zero divisors.

## Joint programs

[Joint](Joint.lean) gives matching bounds of $\Theta(JN\sqrt n)$ for
$J\ge1$ Cayley–Dickson products at level $n\ge3$. For the input
arrangements of [Theorem A](../TheoremA.lean), the left coordinates
are all independent. The right coordinates may be shared variables
outside the left inputs or the constant one. The upper bound uses one
program per product. The lower bound permits arbitrary sharing of gates.

For $J$ independent pairs the [parameterized product](../Parameters.lean)
uses $(a,b)(c,d)=(ac+\mu_k\bar d b,da+b\bar c)$ at level $k$.
The theorem `real_parameter_theta` covers all nonzero real choices of
the parameters. The constants are independent of their signs and sizes.

More generally, each parameter may be a unit that is a square up to
sign in the coefficient ring. The [rescaling](Rescale.lean) uses the
same quadratic algebra at every step, choosing $t_k^2=-\mu_k$.
The diagonal entries and their inverses are base scalars or base
scalars times a fixed square root of $-1$. Thus each application of the
[diagonal equivalence](../../proofs/2609.11588/TowerScaling.lean)
costs at most two gates per coordinate. [Transport](Transport.lean)
applies it to both inputs, multiplies, applies the inverse and descends
to the base ring at total cost at most $6J(C_{\rm CD}(n)+6N)$.
[JointValues](JointValues.lean) proves the pointwise interpretation
for each joint program in both settings.

## Two ingredients

The [forward reductions](Reduction.lean) give, with $c$ the cost of one
unnormalized Walsh transform over $R$,

$$
C_{\rm CD}(n)\le 90 C_\Omega(n)+90c+900N,\qquad
C_{\rm loop}(n)\le C_{\rm CD}(n)+3c+10N .
$$

The mirror estimate below uses only inverses of 2. The sharp estimate for $c$
comes from [Josh Alman's Theorem 1.2](https://hexagonmath.org/2612.12732v1)
and uses rational coefficients. The two ingredients are independent. In
particular the new cube algorithm uses ordinary butterflies on a short control
word. It does not invoke the sharp Walsh estimate recursively.

### The Walsh transform

The [vendored proof](../../vendor/alman/README.md) ends in
[`Sharp.hsquare_root`](../../vendor/alman/Alman/Sharp/HSharpWalsh.lean).
It charges for additions and permits freely rescaled wires.
[Compile](Compile.lean) maintains each such wire as zero or a rational
multiple of an available value. An addition needs at most two scalings and
one addition. Reading the outputs needs at most one scaling per coordinate.
Thus $s$ additions for a matrix with $N$ rows cost at most $3s+N$ gates here.

[Walsh](Walsh.lean) identifies a binary word with the subset of its true
positions. The intersection sign $(-1)^{|S\cap T|}$ is exactly the entry
of the project's Walsh matrix. We run the circuit on formal variables over
$\mathbb Q$, then substitute through $\mathbb Q\to R$. This produces the
same circuit bound for inputs in any commutative $R$-algebra used by the
reduction. [FromCircuit](FromCircuit.lean) includes the rounding of the
integer square root and the cost of reading the outputs.

### Specialization in positive characteristic

A separate argument uses the bound on rational coefficients in
[`HCircuit`](../../vendor/alman/Alman/Sharp/HPrice.lean). Write
$T_0(x)=x$ and $T_{e+1}(x)=2^{T_e(x)}$. The source theorem gives a
fixed $e$ such that every wire rescaling at level $n$ has denominator
at most $T_{e+1}(n+2)$. Suppose the integers from 1 to this bound
are units in $R$.

[Denominators](Denominators.lean) defines specialization of a rational
coefficient by a fraction with invertible denominator. Cross multiplication
proves uniqueness. [Specialize](Specialize.lean) runs the circuit on
vectors of rational coefficients and lifts each vector coordinate by
coordinate. This only needs invertibility for individual rescalings.
[FiniteWalsh](FiniteWalsh.lean) identifies the resulting output
coefficients with the Walsh signs in $R$, at the same cost of
$3s+N$ as before.

Thus the same two-sided estimates for the formal polynomial minima hold
over nonzero commutative rings of prime characteristic $p>T_{e+1}(n+2)$, for every $n\ge3$ in that
range. The threshold depends on $n$. This gives no asymptotic estimate
at a fixed positive characteristic beyond the original manuscript's bound.

[FiniteValues](FiniteValues.lean) also relates these formal minima
to programs on ordinary input pairs for $p>T_{11}(n+2)$. To obtain
both conclusions take the larger of the two thresholds.
[Comparison](Comparison.lean) bounds the direct program on $k$ coordinates
by $k^2(3k+1)$ operations, which is at most $T_{10}(n+2)$ for $k\le2N$.
[Degree](Degree.lean) bounds every wire of a program with $c$ operations
by degree $2^c$. If a pointwise competitor costs less than the formal
minimum, both it and a formal minimizer are therefore below the degree
threshold for [interpolation](Interpolation.lean). The integer grid gives
a tensor product of Vandermonde matrices with unit determinants, so
agreement there forces equality of the formal outputs. This rules out
every cheaper competitor, including over rings with zero divisors.

## The weighted cube

Let $v$ range over $\mathbb F_2^L$, let $i$ range over the $L$ directions,
and let $s$ range over a set of $K$ copies. We compute

$$
\sum_{v,i} w(v,i)\sum_s x(v,s)y(v+e_i,s)
$$

for arbitrary inputs $w,x,y$. Only the weights are shared across copies.
The proof gives cost $O_\alpha(K2^L(1+L)^\alpha)$ for any fixed $\alpha>0$
whenever $L\ge 1$ and $K\ge 2^L$. It applies to every nontrivial commutative
ring with 2 invertible.

This also gives a single program computing every entry of the operator
$M_w e_v=\sum_i w(v,i)e_{v+e_i}$ on all $K$ copies. The partial
derivative in $y(v,s)$ is

$$
(M_w x)(v,s)=\sum_i w(v+e_i,i)x(v+e_i,s).
$$

[Adjacency](../SmallPower/Adjacency.lean) applies the project's
[reverse differentiation](../Arithmetic/Readout.lean) with cost at
most five times that of the scalar form. The same program and output
wires work over every commutative $R$-algebra.

The proof of the scalar estimate has two parts.

1. A circuit for $\sum_i X_i\otimes N_i$ uses the fact that the local
   family $(N_i)$ already admits fast linear combinations. Here $X_i$
   flips bit $i$ of a vertex. This replaces the length-$L$ Walsh stage of
   [Local/Neighbors](../Local/Neighbors.lean).
2. A higher-degree version of the alternating construction from Section 6
   of the manuscript uses this circuit and accounts for the variable weights,
   intermediate widths and required numbers of copies.

### Isolating a pattern

The addressing idea is inspired by Section 6 and Appendices C and D of
[Alman's paper](https://hexagonmath.org/2612.12732v1). We need only
$O_d(L)$ auxiliary index bits for each fixed parameter $d\ge 2$.
We use a grid of $d+1$ rows with $b$ slots per row and give each direction
a distinct address $x_i$ of $d+1$ digits in $[b]$. A pattern $a$ selects one
slot in each row, with a fixed choice in row zero. This gives $b^d$ patterns.

Each slot of a word has $b$ ordinary letters, a mark and an extra letter.
A site has marks in one pattern and ordinary letters in the other slots.
We embed all sites into words, change letters independently on every slot,
apply a middle matrix and change letters back before reading the sites.
For the summand $(a,i)$ the middle word must show the ordinary digit
$x_i(r)$ at the slot selected by $a$ in each row $r$.

[Slot](../Address/Slot.lean) gives the two integer matrices. At an
unselected slot, summing over all intermediate letters transmits ordinary
letters by the identity and gives zero whenever either endpoint is marked.
At a selected slot the prescribed letter transmits a mark to a mark with
coefficient one. [Isolation](../Address/Isolation.lean) takes the product
over slots. Only equal endpoint sites with pattern $a$ survive, provided
the net effect of the intermediate permutations depends only on the
prescribed digits. The next step proves this condition.

### Permutations using a shared register

Use a control bit for each ordered triple of slots. The shift $\delta_a$
flips the bits whose three slots belong to pattern $a$. For a pattern $c$,
its *trace* consists of the control bits on its selected triples, indexed by
ordered triples of rows. A shift by $\delta_a$ complements the entire trace
for $c=a$. If $c\ne a$ there is a row $k$ where the chosen slots differ.
All triples ending in that row have unchanged trace at $c$.

For each pattern $c$, subset of rows $S$, and binary label $\lambda$ on
row triples, allocate a block of working bits $u_{c,S,\lambda}(r,j)$, one
per row and digit. A separate register $y(S,t)$, for all subsets and full
digit strings $t$, is shared across all patterns. These bits are indices of
copies. They can have arbitrary initial values.

For nonempty $S$ choose a pivot row in $S$. Valid labels vanish off
$S\times S\times D$ and at the triple of the pivot, where $D$ is the set of
rows. In a valid block a row $r\in S$ is enabled in orientation $o$ if the
trace differs from the label by the same bit $o$ at all triples
$(r,j,k)$ and $(j,r,k)$ with $j\in S$ and $k\in D$. Enabled rows in a
block agree on the orientation since they test a common triple. Exactly
one label enables all of $S$, obtained by normalizing the pivot bit.

At each end of the shift apply the following permutation. Each enabled row
with an ordinary letter $j$ in its selected slot flips its working bit
$(r,j)$. In orientation one also add to the shared register the change
in the monomial

$$
F_{S,t}(u)=\prod_{r\in S}u(r,t(r)).
$$

All of this indexing is over $\mathbb F_2$, regardless of the arithmetic
coefficient ring. [Labels](../Address/Labels.lean),
[Patterns](../Address/Patterns.lean) and
[Crossing](../Address/Crossing.lean) check both cases.

* At the selected pattern the enabled rows are the same at both ends and
  the orientation reverses. Its working bits are restored and the register
  receives one monomial difference for each block.
* At every other pattern the unchanged triples ending in row $k$ force
  one common orientation across the two ends whenever both have enabled
  rows. The differences telescope. All flips at slots outside $a$ cancel,
  so the resulting translation depends only on the prescribed digits.

Consequently, writing $u$ for all the working bits, the total action is

$$
(u,y)\longmapsto
\big(u+r_i,\ y+G(u)+G(u+r_i)+b_i(u_a)\big).
$$

The vector $r_i$ is zero on pattern $a$, and $G$ is independent of $i$.
For each nonempty $S$, the coordinate $(S,t)$ of $b_i$ has highest term
$[x_i|_S=t|_S]$ with coefficient one. The remaining terms involve
nonempty proper subsets of $S$. [Separation](../Address/Separation.lean)
proves this by expanding the differences and using the unique label that
enables all of $S$. In any linear relation among the $b_i$, induction on
$|S|$ therefore forces the relation to vanish on every such indicator.
Taking all rows separates the addresses.

The translations compose by addition, since the two middle occurrences of
$G$ cancel and $u_a$ is fixed. Independence shows that the action is free.
[Free](../Address/Free.lean) and [Wiring](../Address/Wiring.lean) use this
action to permute the joint vertex and memory indices. Under this permutation
the translations act as the desired bit flips, with the other indices
unchanged. No working register needs to start at zero.

### Paying for the middle matrix

For each middle word, [Middle](../Address/Middle.lean) sums
$X_{\delta_a}\otimes N_i$ over matching pairs $(a,i)$, where
$X_{\delta_a}$ adds $\delta_a$ on the control bits. Two Walsh transforms
on the control bits, including normalization, reduce the sum to a fixed
integer linear combination of the $N_i$ at each frequency.
[MixedCost](../Address/MixedCost.lean) uses
[`Local.Fast.run`](../Local/Apply.lean) to pay for those combinations.
[Flow](../Address/Flow.lean), [Neighbors](../Address/Neighbors.lean) and
[Route](../Address/Route.lean) identify all requested output wires and
charge the changes of letters, transforms, local programs and tables.

[Size](../Address/Size.lean) bounds the volume ratio by
$(b+2)^{(d+1)b}/b^{(d+1)b-1}\le 9^{d+1}b$.
[Capacity](../Address/Capacity.lean) counts $O_d(b^3)$ control bits.
Working bits cost $O_d(b)$ per pattern. The shared register costs
$O_d(b^{d+1})$ bits in total. Thus all copy indices together need
$O_d(b^{d+1})$ bits.

### Alternating steps and the exponent

Choose $a=(d+1)^2$ code positions, $e=(d+1)^3$, the least positive $z$
with $z^{a^2}\ge L$, and $b=z^e$. Then

$$
L\le b^{d+1}=z^{a^2}\le 2^{a^2}L.
$$

[Code](../SmallPower/Code.lean) represents each direction by a polynomial
of degree at most $d$ with coefficients in $[0,b)$. Evaluation at $a$
distinct integer arguments gives code words of alphabet size $O_d(b)$.
Two distinct words coincide in at most $d$ positions. This uses integer
arithmetic on the indices, so the characteristic of $R$ is irrelevant.

At each of $a+1$ steps the construction adds a block of monomial indices.
The main term sums over two direction indices. The required diagonal
equals this term minus the sum of the off-diagonal terms partitioned by
the set of positions where the two code words differ.
[Step](../SmallPower/Step.lean) reverses the edge and exchanges the data
arrays for each remainder. [Programs](../SmallPower/Programs.lean) and
[Alternate](../SmallPower/Alternate.lean) implement the identity. A
coefficient is either an available input or zero. The local programs
charge the arithmetic involving the coefficients, including their tables.

The monomial degrees are staggered. At positions in the previous difference
mask the contraction offsets most of the expansion in the next block.
Each mask can leave at most
$d$ positions uncovered, and the last step can lose two such sets.
[Width](../SmallPower/Width.lean) bounds the resulting width factor,
including the final step, by

$$
2^a z^{2(d+1)a}=2^a b^2.
$$

The control transforms cost $O_d(b^3)$ per entry of the enlarged grid.
Changing letters and running a local program each cost $O_d(b^2)$ there.
The volume ratio costs one more power of $b$. [Price](../SmallPower/Price.lean)
bounds the total overhead, with the width factor, by $O_d(b^6)$.
The number of stages and masks depends only on $d$.
[Fit](../SmallPower/Fit.lean) and [Choose](../SmallPower/Choose.lean)
include the copy and table requirements. [Batch](../SmallPower/Batch.lean)
pads to the required divisibility at a factor at most two.
[Long](../SmallPower/Long.lean) now gives cost

$$
O_d\big(2^{m+L} L^{6/(d+1)}\big)\quad\text{for }m\ge D_d L .
$$

Choose $d$ with $6/(d+1)\le\alpha$. To reduce the threshold $D+1$ to $D$
for $D\ge 1$, split directions into two halves and run each half on
every slice obtained by fixing the other bits. One extra zero-padded
copy bit suffices since $(D+1)\lceil L/2\rceil\le DL+1$.
[Threshold](../SmallPower/Threshold.lean) iterates this a fixed number
of times. [Columns](../SmallPower/Columns.lean) rounds arbitrary $K$ up
to a power of two, giving the asserted bound for all $K\ge 2^L$.

### A check on the mirror weights

The weighted-cube bound is independent of the special shape of the tree
weights. For those weights [Triangular](Triangular.lean) also proves the
skew triangular XOR identity. Let $H$ be the Walsh matrix and
$w_i(v)=w(v,i)$ the weight at the source of the directed edge.
Define $c(d)=2^{-L}\sum_i(Hw_i)(d)$, numbering the first Gray digit
as the **least** significant bit. This reverses the order of the digits
in the project's [word numbering](../Coordinates.lean). Then

$$
(H M_w H^{-1})_{p,q}=
\begin{cases}
 c(p\oplus q) & p<q,\\
 0 & p=q,\\
 -c(p\oplus q) & p>q.
\end{cases}
$$

Indeed, toggling digit $i$ negates $w_i$, while toggling any later digit
leaves it fixed. Pairing terms shows that $(Hw_i)(d)$ vanishes unless
$i$ is the last set bit of $d$. In row $p$, flipping digit $i$ contributes
the sign $(-1)^{p_i}$. On the support at $d=p\oplus q$, that digit
decides the comparison. The theorem `Triangular.walsh_cut` states the
identity on each column of the data as $H(M_w f)=(H M_w H^{-1})(H f)$.

## Returning to multiplication

The [mirror cut](../Arithmetic/Cut.lean) uses $L=\lfloor n/2\rfloor$,
$m=n-L$ and $2^m$ copies. The recursive part, after division by $2^n$,
has growth factor at most $(3/4)^\alpha$ relative to $(1+n)^\alpha$
for $n\ge2$. [Mirror](../SmallPower/Mirror.lean) sums the geometric
bound. For $\alpha=1/2$ the existing [recurrence](../ArithmeticRecurrence.lean)
already suffices. [Bounds](Bounds.lean) combines it with the two forward
reductions. [Squeeze](Squeeze.lean) pairs the result with the project's
[lower bounds](../Arithmetic/Lower.lean) on the same arithmetic minima.

Over any fixed nontrivial commutative ring with $2$ a unit,
[Restriction](Restriction.lean) also recovers the Walsh transform of level
$n$ from one multiplication of level $n+2$. It pays for signs and padding.
Together with the upper reduction this proves the equivalences in
[Equivalence](Equivalence.lean). In particular, the remaining hypothesis
for the full class is precisely the endpoint Walsh estimate over
$\mathbb Z[1/2]$. A rational circuit alone does not supply that estimate.

## Comparison at the same level

Write $W$ for the minimum total cost of the Walsh transform on $N$ formal
inputs over $R$. [WalshCost](WalshCost.lean) defines this minimum and
proves that on the dyadic ring it is the manuscript's `walshCost`. For any
budget, `Endpoint.walshArith_iff_program` gives the equivalent statement
with one program and one choice of output wires for every input vector in
every commutative $R$-algebra.
For either multiplication cost $C$ at level $n\ge 2$, the restriction
gives a transform of level $n-2$ for at most $C+5N/4$ gates. Four
such transforms and two butterfly stages of $N$ gates each show that
$W\le 4C+7N$.

For every $\varepsilon>0$, [SameLevel](SameLevel.lean) proves the following
bounds for all sufficiently large $n$, with a threshold independent of $R$.

$$
\frac{W}{4+\varepsilon}\le C_{\rm CD}(n)\le (90+\varepsilon)W,
\qquad
\frac{W}{4+\varepsilon}\le C_{\rm loop}(n)\le (93+\varepsilon)W,
\qquad C_\Omega(n)\le\varepsilon W .
$$

Indeed $E=90C_\Omega(n)+910N$ is $o(N\sqrt n)$ by the mirror estimate
with $\alpha=1/4$. For either cost the lower bound implies
$(93+\varepsilon)E\le\varepsilon C$ eventually. Since $C\le93W+E$,
this gives $E\le\varepsilon W$. Substituting into the two forward
inequalities and using $7N\le\varepsilon C$ gives the claims.
