# Checking the sharp bounds

The main result is
[`CDComplexity.arithmetic_theta_rational`](Theta.lean).
It quantifies over all nonzero commutative $\mathbb Q$-algebras and
all $n\ge 3$. The constants are positive and independent of $n$ and
the coefficient ring. [Asymptotics](Asymptotics.lean) uses
$N=2^n$ and the natural logarithm. The bounds apply to the two
original arithmetic minima in [Complexity](../Arithmetic/Complexity.lean).

## Reproduction

From the repository root, using the pinned Lean 4.35.0 toolchain, run
each command to completion before starting the next.

```bash
scripts/build-serial.sh
export LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 MIMALLOC_ARENA_RESERVE=64M
LEAN_STACK_SIZE_KB=16384 prlimit --as=25600000000 -- lake env lean scripts/Audit.lean
(
  export LEAN_STACK_SIZE_KB=32768
  LEAN_PATH=$(lake env printenv LEAN_PATH)
  export LEAN_PATH
  prlimit --as=28200000000 -- lean -DwarningAsError=true -DElab.async=false \
    -s 65536 --run scripts/Replay.lean
)
```

The [build script](../../scripts/build-serial.sh) serializes Lean compilers
and limits their address space to 25,000,000 KiB. The build checks the
[entry point](../../CDComplexity.lean). The [audit](../../scripts/Audit.lean)
checks the axiom dependencies of all imported theorem and axiom
declarations from this project, the earlier proofs, Open TANUKI, OpenAI
and Alman's Walsh proof. This includes generated and private theorems.

[Replay](../../scripts/Replay.lean) starts a fresh Lean kernel environment.
It follows the types and bodies of the named results through the imported
libraries, rejects unsafe or partial dependencies and checks the declarations
again. The kernel generates the quotient primitives together. The script
checks these against the imported primitives before replaying the remaining
dependencies. Both checks allow only `propext`, `Classical.choice` and
`Quot.sound`. This is a second run of Lean's kernel, using the same Lean
version as the build.

## Results of verification

The starting revision was `546a3efe163c1d154b0aee3452047cc831305f0b`.
The following checksum identifies the reviewed entry point, new proofs,
Lake configuration and verification scripts. With LF line endings the result
was `3d6dc932da02b821c7af8a586b292a4deb49834cf0629c438a84ac51445c0a84`.

```bash
(
  export LC_ALL=C
  sha256sum CDComplexity.lean CDComplexity/Address/*.lean \
    CDComplexity/SmallPower/*.lean CDComplexity/Endpoint/*.lean \
    vendor/alman/Alman/Sharp/*.lean lakefile.toml \
    scripts/build-serial.sh scripts/Audit.lean scripts/Replay.lean | sha256sum
)
```

The default serial Lake build completed all 11,540 jobs, using the
existing dependency cache. Its warnings came from Lemmata and the
vendored OpenAI library. All new proof files used
`-DwarningAsError=true -DElab.async=false`.

A second build compiled all 71 new project files, the 89 Walsh files
and the entry point in a separate output tree. It had access to the
existing prerequisites and no compiled copies of those 161 modules.
The two builds agreed on their imports and all 6,589 Lean declarations,
including the bodies of 4,814 theorems. The source and compiled-file
hashes in the Lake records matched for all 1,607 modules covered by
the audit. The 27,219 compiled file parts of the 9,073 external package
modules in the import list also matched the Lake records. The two
axiom audits both passed.

| Module prefix | Modules | Theorem and axiom declarations |
| --- | ---: | ---: |
| `CDComplexity` | 260 | 3,294 |
| `proofs` | 118 | 2,512 |
| `specs` | 116 | 214 |
| `OpenTanuki` | 18 | 311 |
| `OAI` | 1,006 | 97,743 |
| `Alman` | 89 | 4,247 |
| **Total** | **1,607** | **108,321** |

The audit above covers the named libraries. The additional replay and
export checks follow the proof dependencies of 29 results across all
libraries, including Lean and Mathlib. The fresh Lean kernel replay passed all
29 results, with 180,808 dependencies and targets in its list. The
export included 182,953 declarations. Comparing names and declaration
kinds found every entry from the replay and 2,145 additional recursors.
Lean generates those recursors as part of checking their inductive types.
Both lists included the same 132,595 theorems and exactly the three
standard axioms. The separate Nanoda check of the upper bound passed on
39,534 declarations. Its check of the full export, including the
lower bound, is still running.

Recorded memory figures are peaks of the sum of resident set sizes
sampled across the process tree. The unit is $10^9$ bytes. Shared
pages can contribute to more than one process's count. These are
measurements for this checkout, separate from the address-space limits.

| Check | Peak in GB |
| --- | ---: |
| Default serial build | 10.79 |
| Separate build of the 161 modules | 9.68 |
| Axiom audit | 10.71 |
| Guide declarations and direct examples | 10.59 |
| Fresh Lean kernel replay | 18.49 |
| Proof export | 16.81 |
| Nanoda on the upper bound | 0.48 |

The examples specialized the results to real and rational inputs,
checked the bounds with the original recursive real multiplication,
and verified the common threshold for the factors 5, 91 and 94 over
the dyadic ring. Some checks ran concurrently during development.
The sum of separate peaks for overlapping jobs stayed below 29 GB.
The first attempt to check the full export with Nanoda ran alongside
the fresh Lean replay. It exhausted its own 10.8 GB address-space
limit during an allocation. The check is running again on the same export
in isolation with a 38.6 GB address-space limit.

### Independent type checking

With `leanexport` 3.1.0 and Nanoda 0.4.19 on the executable search path,
the following commands export the same 29 targets and check their dependencies
in a separate implementation of the type checker. Use the environment variables
from the reproduction steps above. The temporary directory needs at least 3.5 GB of
free space for the export.

```bash
checkdir=$(mktemp -d)
ulimit -s 65536
LEAN_STACK_SIZE_KB=65536 prlimit --as=30600000000 -- lake env leanexport CDComplexity -- \
  CDComplexity.cube_arithmetic_pos CDComplexity.cube_arithmetic_all_pos \
  CDComplexity.cube_map_arithmetic_pos CDComplexity.omega_arithmetic_pos \
  CDComplexity.Triangular.walsh_cut CDComplexity.walshArith_halves \
  CDComplexity.Endpoint.walshArith_iff_program CDComplexity.arithmetic_vs_walsh \
  Sharp.hsquare_root \
  CDComplexity.walsh_rational CDComplexity.theoremB_rational \
  CDComplexity.theoremB_height CDComplexity.arithmetic_large_characteristic \
  CDComplexity.cd_arith_iff_prime CDComplexity.loop_arith_iff_prime \
  CDComplexity.cd_arith_iff_pointwise CDComplexity.loop_arith_iff_pointwise \
  CDComplexity.arithmetic_theta_rational CDComplexity.programs_theta \
  CDComplexity.cd_isTheta CDComplexity.loop_isTheta \
  CDComplexity.cd_sharp_iff_walsh CDComplexity.products_theta \
  CDComplexity.parameter_theta CDComplexity.real_parameter_theta \
  CDComplexity.products_iff_pointwise CDComplexity.parameter_iff_pointwise \
  CDComplexity.loop_sharp_iff_walsh CDComplexity.sharp_iff_dyadic > "$checkdir/proof.jsonl"
cat > "$checkdir/config.json" <<EOF
{
  "export_file_path": "$checkdir/proof.jsonl",
  "use_stdin": false,
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true
}
EOF
prlimit --as=38600000000 -- nanoda_bin "$checkdir/config.json"
```

## Semantic checks

[`programs_theta`](Programs.lean) states the bounds using `Program.run`,
`Costs.total`, the recursive `multiply` and the sum over ordered pairs
of signed indices. It uses the natural logarithm. For a direct check of
what a program must compute, start with this statement.

The authoring agent and a second agent independently reviewed the
specification, the cost accounting and the proof dependencies. The
following points connect the formal statements to multiplication.

* **Operands and outputs.** [Pointwise](Pointwise.lean) gives an
  equivalence for each natural number budget. The same program and
  list of output wires work for every pair of input vectors. The two
  input blocks are independent. The right side of the equivalence
  uses the recursive [product](../Coordinates.lean) on $2^n$
  coordinates, with all [doubling parameters](../../specs/2609.11588/Basic.lean)
  equal to $-1$, and the [loop product](../../specs/LoopAlgebras/Basic.lean) on
  $2\cdot 2^n$ coordinates, respectively. The latter has a separate
  basis element for each sign. [Values](Values.lean) proves the
  polynomial identity test used in the converse even for algebras
  with zero divisors.
* **Cost.** The minima count additions, subtractions, scalar
  multiplications and products of two wires. Constants are allowed
  and wires may be reused. The upper bounds supply programs at each
  level. The [lower bounds](../Arithmetic/Lower.lean) apply to
  arbitrary programs in the same model. For the standard tower the
  [restriction](../Arithmetic/LowerTransfer.lean) fixes the right operand
  to the vector with all coordinates equal to one. For the loop algebra
  it puts the left input on the positive indices, sets the right input
  to $+1$ on positive and $-1$ on negative indices, and reads the
  positive outputs. Both give the same fixed multiplication.
* **Joint products.** [Transport](Transport.lean) constructs witnesses
  of the original predicates [ComputesProducts](../WalshCircuit.lean)
  and [ComputesParameterized](../Parameters.lean). The former permits
  shared right variables. The latter has two independent input blocks
  per product. [Joint](Joint.lean) uses the original lower bounds and
  permits arbitrary joint circuits for either specification.
  [JointValues](JointValues.lean) selects the output wires before
  evaluating ordinary inputs. The rescaling for parameters $1$ through
  $n$ uses one quadratic extension and pays for both inputs, the inverse
  change on the output and descent to the original scalar ring.
* **Addressing.** The weighted directed cube allows arbitrary weights
  shared across the copies. The [free action](../Address/Free.lean)
  and [wiring](../Address/Wiring.lean) account for arbitrary initial
  values of all the copy indices. The [cost](../SmallPower/Price.lean)
  includes the width increase and the work on the control bits. The
  [batch](../SmallPower/Batch.lean) and
  [threshold](../SmallPower/Threshold.lean) proofs pay for the
  tables, divisibility padding and reduction to $K\ge 2^L$.
  [Adjacency](../SmallPower/Adjacency.lean) differentiates in the
  last array, so the weight entering each output is indexed by its
  source vertex. One list of output wires works for all the copies.
  For the tree weights, [Triangular](Triangular.lean) independently
  checks the signs of the conjugated matrix under bit reversal.
* **Walsh bound.** The [upstream files](../../vendor/alman/README.md)
  are the 89 modules needed for `Sharp.hsquare_root`. The port was
  compared with the upstream dependency closure. [Compile](Compile.lean)
  charges for rescaling each summand and reading all the outputs.
  [Walsh](Walsh.lean) identifies the matrix entries and transfers the
  rational identity to formal inputs. The ring map from $\mathbb Q$
  is essential to this step.
* **Finite levels.** [Height](Height.lean) specializes the rational
  circuit one coefficient at a time when the required denominators
  are units. [Characteristic](Characteristic.lean) makes the dependence
  of the sufficient prime bound on the level explicit. These statements
  use the formal polynomial minima. [FiniteValues](FiniteValues.lean)
  proves agreement with the pointwise minima for prime characteristic
  $p>T_{11}(n+2)$, using the tower notation in the [guide](README.md).
  This compares costs and does not identify arbitrary high-degree
  polynomials from their values on a finite field.
* **Scope.** [WalshCost](WalshCost.lean) uses formal inputs over the
  same coefficient ring and gives the original minimum over the dyadics.
  Two butterfly stages and four copies of the restricted multiplication
  restore the full transform size. [SameLevel](SameLevel.lean) supplies
  a common threshold for the constant-factor comparisons over all the
  rings of the original theorem. [Equivalence](Equivalence.lean) identifies the Walsh
  bound still needed for the uniform sharp result over rings with
  2 invertible. The weighted-cube and mirror estimates already hold
  over this larger class. The earlier [Theorem B](../TheoremB.lean)
  continues to apply there.
