# OpenAI finite Fourier dependencies

These Lean sources come from the [OpenAI math repository](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean)
at revision `25d68c071b4859f800ddbe07a3d51f37830104d2`. They are distributed under the
[Apache License 2.0](LICENSE). The upstream project uses Lean 4.34.1.
This repository builds its dependencies with the pinned Lean 4.35.0 and
Mathlib.

The starting point is the lower-bound argument in
[BatchedTheorem.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean).
The Cayley–Dickson proof uses only exact acyclic realizations of forward
transforms. The upper-bound imports in the upstream assembly theorem
are unnecessary here.

The proof of the large-order bound uses a two-dimensional placement of
tensors over an algebraic closure. Its construction for arbitrary fields
accounts for the dependencies outside the Fourier directory. See the
[upstream proof guide](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/379.md)
and [the manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf).

## Changes in this copy

This is a source distribution of the imports used here. It groups 7,315
upstream files into 1004 Lean modules to reduce the cost of repeatedly
loading Mathlib. In a combined file, a comment with the original path
precedes each section. Single-source files keep their paths. The imports
point to the corresponding local modules. Where an upstream proof opens
a private name from a different file, the reference now points to the
grouped module or to the local declaration in the same file.

The port qualifies names that became ambiguous after grouping, updates
proofs about fundamental groups for Mathlib 4.35 and adjusts simplification
steps and local elaboration limits. The Boolean network dependency keeps
the classical circuits and the alias for bit vectors. Its unused compilation
to quantum gates is omitted.

Several changes keep the peak memory of the first build down. The copy
omits unused specializations of the startup lemmas in
`TransmissionJointHeaderBoot`, `TransmissionChosenStartup` and
`TransmissionChosenArena`. In [PackedHistoryEvaluation](OAI/Computability/BorderVNP/PackedHistoryEvaluation.lean)
the general startup proof compares two wirings via their common program
prefix. The same comparison transports the layout in
[PackedHistoryChosenProjectedReserved](OAI/Computability/BorderVNP/PackedHistoryChosenProjectedReserved.lean)
and [DiagonalDemandFreeOwner](OAI/Computability/BorderVNP/DiagonalDemandFreeOwner.lean).
The larger proofs about signed packets and installed markers keep
several of their original module boundaries to limit peak memory. The
proof of publication under each pin is also compiled separately from
the timing and frame lemmas. The largest report proofs are split at
the original section boundaries for the same reason.
[DiagonalCalendarOriginalRunsAtNext](OAI/Computability/BorderVNP/DiagonalCalendarOriginalRunsAtNext.lean)
reads the argument types directly from the prepared runner and checks
the specialized function as a single declaration. [PackedFrozenChosenPublication](OAI/Computability/BorderVNP/PackedFrozenChosenPublication.lean)
uses projections to extract the operand bounds, so Lean can avoid repeating
the whole publication statement in nested case splits. It also names the
repeated wiring, address and site expressions once with `let` and compares
the guess widths through the common team index and pin count. In
[DiagonalDeployedFrozenPrefixWriter](OAI/Computability/BorderVNP/DiagonalDeployedFrozenPrefixWriter.lean)
only the prefix publication and its timing bound are needed. We omit
the three later specializations to individual candidates. The proof
identifies the processor fields by equality of the two wirings and
transports the profile paths along equality of the pin counts.

The calendar proofs for the measured columns, issued clocks, source runs,
registrations and funded execution share repeated expressions before
submitting the declarations to Lean's kernel through `addDecl`. See, for example,
[DiagonalCalendarMeasuredOwnedColumn](OAI/Computability/BorderVNP/DiagonalCalendarMeasuredOwnedColumn.lean)
and [DiagonalCalendarSubstantiatedSources](OAI/Computability/BorderVNP/DiagonalCalendarSubstantiatedSources.lean).
This avoids expanding the same column twice. The proofs omit intermediate
pairs of types and their inhabitants. Later clock proofs read the
statement of the corresponding theorem directly, which also avoids
elaborating separate copies of those statements. The completion in
`DiagonalCalendarSubstantiatedSources` reads the four selected inputs
from the body of the prepared runner, retaining its bound variables
and local definitions. The kernel checks the new application at
those same inputs.

[DiagonalCalendarGuardedRegisteredPacket](OAI/Computability/BorderVNP/DiagonalCalendarGuardedRegisteredPacket.lean)
checks the bank type and packet predicate while the join of the cell
tables is still a variable. It then supplies the actual join from the
selected bank. Several large calendar checks use Lean's `collectFVars`
to inspect dependencies once per shared subexpression.
[DiagonalCalendarFundedRegisteredExecution](OAI/Computability/BorderVNP/DiagonalCalendarFundedRegisteredExecution.lean)
and its [application to observed reports](OAI/Computability/BorderVNP/DiagonalCalendarAdmittedRegisteredExecution.lean)
check the full type in a separate declaration so that Lean can release
the memory used to check the signature before checking the program.

Two local helpers reduce elaboration costs. [Calendar](OAI/Porting/Calendar.lean)
defines `calendar_theorem` and `calendar_def`. Each command elaborates
a term in its section context and infers its full type. Lean's kernel
checks the type in a separate declaration before checking the proof or
function. In particular, this lets the proofs about published writers
and restored fields drop an intermediate dependent pair that stored
both the proposition and its proof. Where a later proof inspects the
statement, `calendar_theorem` can preserve its original name.

[DiagonalCalendarOriginalFieldWriter](OAI/Computability/BorderVNP/DiagonalCalendarOriginalFieldWriter.lean)
takes the table and owner arguments from the same checked calendar. It
recovers the selected site from the pin's register field. The writer and
its stage certificate reuse that site's exterior and team, so Lean can
check both applications without inferring the layout twice. The
[original argument proof](OAI/Computability/BorderVNP/DiagonalCalendarOriginalSelectionArgument.lean)
uses the same register field. The [placement proof](OAI/Computability/BorderVNP/DiagonalCalendarPhysicalLookupPlacements.lean)
and [private word proof](OAI/Computability/BorderVNP/DiagonalCalendarPhysicalLookupPrivateWords.lean)
supply their conclusions directly to the publication proof.

In [DiagonalCalendarOriginalHostVisit](OAI/Computability/BorderVNP/DiagonalCalendarOriginalHostVisit.lean)
the equality transporting the host reading already gives both types
for `Eq.mp`. Supplying them explicitly avoids an expensive inference
step. The kernel checks the full equality transport at these types.
In [DiagonalCalendarSelectedHostPublication](OAI/Computability/BorderVNP/DiagonalCalendarSelectedHostPublication.lean)
the lift uses the five implicit arguments from the original report
allocation and seed. It proves both bank equalities by reflexivity.
[DiagonalCalendarSuppliedHostSource](OAI/Computability/BorderVNP/DiagonalCalendarSuppliedHostSource.lean)
uses the transport theorem's own argument types for the registered
assignment and observation. This lets the proof retain the same
route and input across the physical and registered readings.
[DiagonalOriginalCanonicalReportReceipt](OAI/Computability/BorderVNP/DiagonalOriginalCanonicalReportReceipt.lean)
first checks the signed report on its physical frame, then specializes
the directory conversion at that same frame. The last step applies the
conversion to the checked report. This separates the two large terms
while keeping the original cell allocation.
[DiagonalCalendarHostWordsOnOriginalReports](OAI/Computability/BorderVNP/DiagonalCalendarHostWordsOnOriginalReports.lean)
supplies the physical layout and headers before applying the writer.
[DiagonalCalendarStoredOriginalReportFamily](OAI/Computability/BorderVNP/DiagonalCalendarStoredOriginalReportFamily.lean)
and [the packet extraction](OAI/Computability/BorderVNP/DiagonalCalendarSiteOnStoredOriginalReports.lean)
state the input types directly, avoiding the cost of recovering them
from the full geometry proof. The funded prefix and the sparse proposal
proofs retain separate module boundaries.

[Original emission ordinals](OAI/Computability/BorderVNP/DiagonalCalendarOriginalEmissionOrdinals.lean)
extracts the result family and the corresponding reader from the
same assigned fields. The proof checks the reader at the named result
family and uses the emitter's cell equality in its original orientation.
[The marker proof](OAI/Computability/BorderVNP/DiagonalCalendarOriginalReportFundingAtMarker.lean)
substitutes the actual report and the funded reader before closing the
theorem. This keeps the types of the two local names out of the proof.

[The scanner](OAI/Computability/BorderVNP/DiagonalCalendarLookupBeforeEmission.lean)
and [the issued rows](OAI/Computability/BorderVNP/DiagonalCalendarIssuedRowEmission.lean)
use the same twenty arguments for a returned report. The scanner names
the layout, frame, site, initial state projections and input expressions
once. The issued rows use those same definitions. The scanner's remaining
requirement is a proposition quantified over the original report and its
sparse emission. [The argument proof](OAI/Computability/BorderVNP/DiagonalCalendarLookupReportArguments.lean)
supplies the issued emitter at those arguments to discharge the requirement.

[LocalNotation](OAI/Porting/LocalNotation.lean) handles local abbreviations.
Some sections use hundreds of one-token abbreviations. The `local_atom`
command keeps a hygienic syntax tree in the current section, saving the
cost of generating and storing a new macro declaration for each token.
It resolves globals and section variables at declaration time and introduces
a fresh scope on each use. The resulting terms go through ordinary Lean
elaboration and kernel checking. Several large files also keep their
`let` bindings by setting `cleanup.letToHave` to `false`. Some modules
allow Lean to check independent proofs concurrently within a single
compiler process.

In [CellPrivateTranslateScale](OAI/Computability/BorderVNP/CellPrivateTranslateScale.lean),
`scopedGlueSpec` pairs a fixed size with the proof of its defining equation.
The pair is opaque to prevent the kernel from expanding the full serialization
when it checks the size bound.

## Building with limited memory

The [serial build script](../../scripts/build-serial.sh) runs the
toolchain's Lake and Lean executables. A Linux file lock lets only one
compiler run at a time, including when Lake schedules multiple targets.
The script sets address-space limits of 3,050,000 KiB for Lake and
25,000,000 KiB for the compiler holding the lock. These per-process
limits include memory-mapped imports. On hosts with delegated cgroups,
a cgroup can additionally bound the entire process tree.

## Attribution

Upstream files changed for grouping, import paths or Lean 4.35 compatibility carry
a notice at the top. All declarations are checked from source by Lake.
The two auxiliary libraries used in the geometry proof are pinned in
[the Lake configuration](../../lakefile.toml), with their own licenses
in [lemmata](https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c)
and [fixed-point-theorems](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c).

[WalshLower](../../CDComplexity/WalshLower/README.md) explains how
the binary bound is instantiated. Only this part of the draft needs
the imported spectral plane.
