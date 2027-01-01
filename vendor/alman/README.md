# Walsh upper bound over the rationals

[Josh Alman's paper](https://hexagonmath.org/2612.12732v1) gives an
optimal linear circuit for the Walsh–Hadamard transform. The source of
the Lean proof is [Big O Speedrun PR 454](https://github.com/bigospeedrun/verifier/pull/454),
commit `76cb19c486ebc5dcc5cb2686f52b2cd33b1ff16d`, merged in
[`b0a16d4`](https://github.com/bigospeedrun/verifier/tree/b0a16d49fa427cfc7384c96453fbe21d672ad418/submissions/dft/jalman-sharp).
This directory contains the transitive imports of
[`Sharp.hsquare_root`](Alman/Sharp/HSharpWalsh.lean), including its
defining module. The all-length DFT and the RAM model are outside
this dependency closure.

The [submission credits](https://github.com/bigospeedrun/verifier/blob/b0a16d49fa427cfc7384c96453fbe21d672ad418/submissions/dft/jalman-sharp/Submission.lean)
attribute the construction to Josh Alman, the formalization to work with
OpenAI Codex, and earlier contributions to Halit Ziya KARTAL
([Logception3](https://github.com/bigospeedrun/verifier/pull/450)),
Lixi Ye and others. The [original credit comments](CREDITS) are preserved
here alongside the upstream [license](LICENSE) and [notice](NOTICE).

## Changes for this project

Every module has a provenance header and uses the import prefix
`Alman.Sharp` in place of `Submission.Sharp`. The namespace `Sharp` is
unchanged. Lean 4.35 and Mathlib 4.35 also required the following edits.

* `HCap`, `ClockBoundary`, `StarCount` and `SweepBand` remove unused
  simplification rules, hypotheses or tactic alternatives.
* `LiftBank` imports `Mathlib.Order.Prod.Lex.Basic` directly, replacing a
  deprecated module that reexports it.
* `HLiftAddress` uses the subsingleton property of finite enumerations
  to identify the two enumerations of a space of functions on a subtype.

The interface to this project's arithmetic circuit model is in
[Endpoint/Compile.lean](../../CDComplexity/Endpoint/Compile.lean).
