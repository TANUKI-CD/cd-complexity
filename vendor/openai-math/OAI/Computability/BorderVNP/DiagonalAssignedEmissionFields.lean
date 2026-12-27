-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.DiagonalRegisteredHostScan
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.PackedNativeDemandIntervals
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalRetainedBankExtension.lean
section

/-! # Reading retained report bundles before and after a native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open BorderVNP.Cube.Physical.NativeAssignments CellAddresses
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ)

attribute [local instance] reportDeckEq

variable {D' C ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (net : Network D' P bits) (cell : net.Site → Fin C) (siteID : net.Site ↪ Fin ns) (programs : Site.Programs net)
    (host : Fin leaves × (Fin q → Deck (depth+2)) ↪ net.Site)
    (width : ∀ z, (programs (host z)).birth.work=copies*(W.seedSlab position code sites edges ports z.2).stride)

local_atom "size" => placedSize net programs
local notation3 (prettyPrint := false) "home" j => cell (host (origin j))
include width in
/-- Every selected operand lies inside the retained work slab in its true host's native
private bank. Appending the complete returned report preserves the whole source bundle. -/
theorem retainedBundle_host_bank_append (guessed : ∀ c, Fin (guessedSize net cell c) → Bool)
    (staged : ∀ c, Fin (siteSize net cell c (placedSize net programs)) → Bool)
    (supplied : ∀ c, Fin (suppliedSize net cell c) → Bool)
    (address : ∀ j, base j=siteBase net cell (home j) siteID size ⟨host (origin j),rfl⟩)
    (tail : Fin C → List Bool) (j : Fin N) :
    W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base
      (fun i => lookup ((CellAddresses.bank net cell (home i) (placedSize net programs)
        (guessed (home i)) (staged (home i)) (supplied (home i)))++tail (home i))) j =
    W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base
      (fun i => lookup (CellAddresses.bank net cell (home i) (placedSize net programs)
        (guessed (home i)) (staged (home i)) (supplied (home i)))) j := by
  apply W.seedUseBundle_append
  rw [address j]
  let x := host (origin j)
  have privateLength : copies*(W.seedSlab position code sites edges ports (origin j).2).stride ≤ size x := by
    rw [←width (origin j)]
    exact (programs x).retention.work_le.trans (Nat.le_add_right _ _)
  have room := siteBase_fits net cell (home j) siteID size ⟨x,rfl⟩
  let c₀ := cell x
  have bankLength : guessedSize net cell c₀+siteSize net cell c₀ size ≤
      (CellAddresses.bank net cell c₀ (placedSize net programs) (guessed c₀) (staged c₀) (supplied c₀)).length := by
    simp only [CellAddresses.bank,List.length_append,List.length_ofFn]
    omega
  exact (Nat.add_le_add_left privateLength _).trans (room.trans bankLength)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedCanonicalGuard.lean
section

/-! # The returning owned cell's full augmented guard on its global row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports Packing.BottomReports CellSparse
open scoped Classical

variable {T C w n : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (assigned : ((t : Fin T) × Fin (R.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(R.cells j.1).get j.2)
    (passes : ∀ j,(assigned j).Passing w n)
    (returns : ∀ j, ∃ ret,(assigned j).Returns w n (R.reportedWithTape tape start (R.order j)) ret)

include same passes returns in
/-- The actual returning cell has preserved its private and supplied extents.
Its complete supplemented directory sees its original observations on the full
returned bank, before the lead processor reads the tally. -/
theorem returnedCertificate (c : Fin C) :
    let j := R.order.symm c
    let s := assigned j
    let out := R.reportedWithTape tape start c
    out.privateWires=s.report.privateWires ∧ out.supplied=s.report.supplied ∧
    (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
      (lookup (s.pre++out.bits))=some s.observations := by
  obtain ⟨j,rfl⟩ := R.order.surjective c
  simp only [Equiv.symm_apply_apply]
  let s := assigned j
  let atBit := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
  have atRow : R.reportedWithTape tape start (R.order j)=s.report.withTape (tape j.1) atBit := by
    rw [same]
    exact R.reportedWithTape_at tape start j.1 j.2
  obtain ⟨ret,run⟩ := returns j
  rw [atRow] at run ⊢
  have actual := (passes j).canonical_augmented (s.report.withTape (tape j.1) atBit)
  obtain ⟨_,classify⟩ := s.native w n (passes j)
  have spelling := ((classify (tape j.1) atBit ret).mp run).1
  refine ⟨rfl,rfl,actual ?_ spelling⟩
  change ((tapeBundles (tape j.1) _ s.report.bundles).map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  rw [tapeBundles_useCount]
  exact (passes j).uses

end Cube.Physical.NativeAssignments.ReceivedRows

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical
variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local_atom "key" => (fun v => (cell v).val)
local_atom "progs" => (fun v => (state v).program)
local_atom "size" => placedSize N state
local notation3 (prettyPrint := false) "guessed" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "staged" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 (prettyPrint := false) "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)


local_atom "src" => fun j : (u : Fin T) × Fin (R.cells u).length =>
  R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
local notation3 (prettyPrint := false) "initial" c => FinalCell.directory owner N key siteID edgeID portID progs (Fin.val c)
  (R.countReports N cell state c)

/-- The actual physical cell ordinal reads its full accepted augmented guard on
the original staged assignment and the ordered bits returned to that ordinal. -/
theorem returnedCertificate_assignedAt {w order : ℕ} (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (passes : ∀ j,(src j).Passing w order)
    (returns : ∀ j, ∃ ret,(src j).Returns w order (R.reportedWithTape tape start (R.order j)) ret)
    (c : Fin C) :
    let out := R.reportedWithTape tape start c
    (appendRows (initial c) (supplements ((originalBank c).length+l.gadgets*l.countWidth) (bottom c))).guardedObservations
      (lookup ((originalBank c)++out.bits))=some (src (R.order.symm c)).observations := by
  intro out
  let i := R.order.symm c
  let s := src i
  have atCell : R.order ⟨i.1,i.2⟩=c := R.order.apply_symm_apply c
  have p : s.pre=(originalBank c) :=
    (R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2).trans
      (congrArg (fun u => originalBank u) atCell)
  have d : s.initial=(initial c) :=
    (R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2).trans
      (congrArg (fun u => initial u) atCell)
  have rows : s.bundles=bottom c := congrArg bottom atCell
  have receipt := (R.returnedCertificate tape start src (fun _ => rfl) passes returns c).2.2
  change (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
    (lookup (s.pre++out.bits)) = some s.observations at receipt
  rw [d,p,rows] at receipt
  exact receipt

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCellScalarRead.lean
section

/-! # Scalar identifiers counted on a returning assigned signed path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

variable {D ns ne np C : ℕ} {P J Param Gadget : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits')
    {H U : ℕ} (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding) (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners) (c : Fin C)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local_atom "number" => scalar.toEmbedding.trans Fin.valEmbedding
local_atom "supply" => pathSupply N cell edgeID portID owners slot ports
local_atom "size" => placedSize N state
local_atom "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local_atom "z" => extractBottom N cell siteID size owners slabs mult whereAt q raw
local_atom "g" => privateWires N cell size c (raw c)
local_atom "a" => privateStaging N cell size c (raw c)
local_atom "here" => tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
local_atom "entry" => (fun v : {v : N.Site // cell v=c} =>
  tags z v.val (localWire N cell edgeID portID owners supply q c g v) (localPort N cell edgeID portID owners supply q c v))

variable (owner : Fin ns → ℕ) (ho : ∀ v,owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v,(state v).program.RelativeBoxes)
local_atom "chunks" => fun v : {v : N.Site // cell v=c} => (here v).observations
local_atom "current" => rawPath N cell edgeID state owners q raw
local_atom "ntags" => numberTables param scalar (tags z)

include ho birthLocal schema relative in
/-- A genuine guarded return supplies both the site order of the native scalar
reports and their exact frequency at each number in the mathematical tagged table.
The private wire and both supplied endpoint words are read from this same routed path. -/
theorem scalarRows_of_guarded (reports : List (List ℕ)) (out : List (Bool × Option ℕ))
    (guarded : (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID
      (fun v => (state v).program) c.val reports).guardedObservations
      (lookup (bank N cell c size g a (supply q c))) = some out) :
    (List.ofFn (NativeLedger.cellSiteOrder cell siteID owner ho c)).flatMap chunks = out ∧
      ∀ (v : {v : N.Site // cell v=c}) (j : Fin U), ((chunks v).filterMap Prod.snd).count j.val =
        (counters (ntags v.val (pathEdges slot current v.val) (fun t => ports t.val))).2 j := by
  obtain ⟨flat,nz,_⟩ := (tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth
    owners supply number tags model q c raw owner reports ho birthLocal schema relative out).mp guarded
  refine ⟨(NativeLedger.cellSiteOrder_flatMap cell siteID owner ho c chunks).trans flat,?_⟩
  intro v j
  have freq := (here v).count (nz v) (scalar.symm j)
  have eq : number (scalar.symm j) = j.val := congrArg Fin.val (scalar.apply_symm_apply j)
  rw [eq] at freq
  have same := congrArg₂ (tags z v.val) (localWire_path N cell edgeID portID state owners slot ports q raw c v)
    (localPort_path N cell edgeID portID owners slot ports q c v)
  change _ = (counters (numberEntry param scalar (tags z v.val (pathEdges slot current v.val)
    (fun t => ports t.val)))).2 j
  rw [counters_numberEntry,Finsupp.mapDomain_equiv_apply]
  exact freq.trans (congrArg (fun u => (counters u).2 (scalar.symm j)) same)

open DiagonalTallyCellReports
variable (l : ReportLayout)

include ho birthLocal schema relative in
/-- A canonical cell return gives all three per-cell inputs to the signed
finish: the sorted scalar observations, the source count directory, and the
actual reported bits read back by the public writer. -/
theorem returned_scalar_read {w n₀ : ℕ} (src : AssignedCell l) (pass : src.Passing w n₀)
    (report : ReportCell l) (canonical : report.bits=src.spelling) (refs : Fin l.gadgets → ℕ)
    (param : Param ≃ Fin l.parameters) (gadget : Gadget ≃ Fin l.gadgets)
    (ok : ∀ witness, TagModels N edgeID portID state (tags witness) (gadget.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult witness)))
    (old : src.initial=FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID
      (fun v => (state v).program) c.val src.initial.reportedCounts)
    (initial : src.pre=bank N cell c size g a (supply q c))
    (prefixSize : report.privateWires+report.supplied=src.privateWires+src.boundary.length) :
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=c} l.gadgets,
      read.directory=src.initial ∧ read.bank=lookup (src.pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) l.gadgets l.countWidth ∧
      (∀ gid j, report.counts gid j=read.bank (report.privateWires+report.supplied+gid.val*l.countWidth+j.val)) ∧
      ∀ v j, ((read.observed v).filterMap Prod.snd).count j.val=
        (counters ((numberTables param gadget (tags z)) v.val (pathEdges slot current v.val)
          (fun t => ports t.val))).2 j := by
  let obs := fun v : {v : N.Site // cell v=c} => (tagReadAt N cell edgeID portID state host slabs mult owners supply
    (gadget.toEmbedding.trans Fin.valEmbedding) tags ok z q c g v).observations
  have guard := pass.seen []
  simp only [List.append_nil] at guard
  rw [initial] at guard
  have native := congrArg (fun dir : Directory => dir.guardedObservations (lookup (bank N cell c size g a (supply q c)))) old
  have facts := scalarRows_of_guarded N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
    param gadget tags ok q c raw owner ho birthLocal schema relative src.initial.reportedCounts src.observations
    (native.symm.trans guard)
  have parts := (NativeLedger.cellSiteOrder_flatMap cell siteID owner ho c obs).symm.trans facts.1
  let read := NativeLedger.returnedCellRead cell siteID owner ho c src pass report canonical obs parts refs
  have h := NativeLedger.returnedCellRead_fields cell siteID owner ho c src pass report canonical obs parts refs prefixSize
  exact ⟨read,rfl,rfl,h.1,h.2,facts.2⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedCellScalarRead.lean
section

/-! # The returned scalar ledger at the selected native team and cell ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D ns ne np C T : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (shape : ∀ j,(state (host j)).birth.work=mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (u : Fin T) (i : Fin (R.cells u).length)
    (param : Param ≃ Fin (layout u).parameters) (scalar : Gadget ≃ Fin (layout u).gadgets)
    (ok : ∀ z,TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult z)))
local_atom "src" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
local_atom "atCell" => R.order ⟨u,i⟩
local_atom "z₀" => extractBottom N cell siteID (placedSize N state) owners slabs mult
  (fun _ j => retainedLocation N state host slabs mult shape j) q raw
local_atom "path" => rawPath N cell edgeID state owners q raw

include ho birthLocal schema relative ok in
/-- The private source prefix and count directory are those of the visited cell
in the actual report table. Canonical counted reports thus yield a scalar readout
for its decoded full path, with the same native report offsets. -/
theorem ReceivedRows.returned_scalar_operands {w order : ℕ} (pass : (src).Passing w order)
    (report : ReportCell (layout u)) (canonical : report.bits=(src).spelling) (refs : Fin (layout u).gadgets → ℕ)
    (size : report.privateWires+report.supplied=(src).privateWires+(src).boundary.length) :
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=atCell} (layout u).gadgets,
      read.directory=(src).initial ∧ read.bank=lookup ((src).pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) (layout u).gadgets (layout u).countWidth ∧
      (∀ g k, report.counts g k=read.bank (report.privateWires+report.supplied+g.val*(layout u).countWidth+k.val)) ∧
      ∀ v g, ((read.observed v).filterMap Prod.snd).count g.val =
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun a => ports a.val))).2 g := by
  have orig := R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  apply returned_scalar_read N cell siteID edgeID portID state host slabs mult shape owners slot ports tags q atCell raw
    owner ho birthLocal schema relative (layout u) src pass report canonical refs param scalar ok _ _ size
  · rw [orig]
    rfl
  · exact R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw u i

local_atom "original" => (R.cells u).get i

/-- An individual returned private call on its actual assigned tape certifies
its own canonical spelling. This includes all zero count words and read bits. -/
theorem ReceivedRows.scalar_return_spelling {w order : ℕ} (pass : (src).Passing w order)
    (tape : ℕ → Bool) (start : ℕ) (ret : List Bool × Bool)
    (returns : (src).Returns w order ((original).withTape tape start) ret) :
    ((original).withTape tape start).bits=(src).spelling := by
  obtain ⟨_,classify⟩ := (src).native w order pass
  exact ((classify tape start ret).mp returns).1

include ho birthLocal schema relative ok in
/-- Read every scalar and all of its actual relative digit pointers on a genuine
return of the original runtime checker. The accepted tape supplies the report words. -/
theorem ReceivedRows.scalar_operands_of_return {w order : ℕ} (pass : (src).Passing w order)
    (tape : ℕ → Bool) (start : ℕ) (ret : List Bool × Bool)
    (returns : (src).Returns w order ((original).withTape tape start) ret)
    (refs : Fin (layout u).gadgets → ℕ)
    (extent : (original).privateWires+(original).supplied=(src).privateWires+(src).boundary.length) :
    let report := (original).withTape tape start
    ∃ read : NativeLedger.CellRead {v : N.Site // cell v=atCell} (layout u).gadgets,
      read.directory=(src).initial ∧ read.bank=lookup ((src).pre++report.bits) ∧
      read.directory.reportedCounts=countFields (report.privateWires+report.supplied) (layout u).gadgets (layout u).countWidth ∧
      (∀ g k, report.counts g k=read.bank (report.privateWires+report.supplied+g.val*(layout u).countWidth+k.val)) ∧
      ∀ v g, ((read.observed v).filterMap Prod.snd).count g.val=
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun a => ports a.val))).2 g := by
  intro report
  exact R.returned_scalar_operands N cell siteID edgeID portID state host slabs mult shape owners slot ports tags owner
    ho birthLocal schema relative bottom q raw u i param scalar ok pass report
    (R.scalar_return_spelling N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
      pass tape start ret returns) refs extent

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedScalarReaders.lean
section

/-! # Complete scalar readers on the decoded physical path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D ns ne np C T : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (shape : ∀ j,(state (host j)).birth.work=mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)

    (param : Param ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)
    (ok : ∀ z,TagModels N edgeID portID state (tags z) (scalar.toEmbedding.trans Fin.valEmbedding)
      (carryPred host (birthPredicate slabs mult z)))
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
local notation3 (prettyPrint := false) "src" j => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw (j).1 (j).2
local_atom "steps" => (t : Fin T) × Fin (R.cells t).length
local_atom "typed" => R.reportedWithTape tape start
local_atom "z₀" => extractBottom N cell siteID (placedSize N state) owners slabs mult
  (fun _ j => retainedLocation N state host slabs mult shape j) q raw
local_atom "path" => rawPath N cell edgeID state owners q raw

include ho birthLocal schema relative ok in
/-- At every public cell number use its actual per-team count cursor and the
scalar words checked on that same returned private path. -/
noncomputable def ReceivedRows.scalarReaders {w order : ℕ} (first : Fin T → ReportCursor)
    (pass : ∀ j : steps,(src j).Passing w order)
    (returns : ∀ j : steps,∃ ret,(src j).Returns w order (typed (R.order j)) ret)
    (size : ∀ j : steps, ((R.cells j.1).get j.2).privateWires+((R.cells j.1).get j.2).supplied =
      (src j).privateWires+(src j).boundary.length) :
    NativeLedger.ReportCellReaders slot (numberTables param scalar (tags z₀)) ports path typed := by
  classical
  let refs (c : Fin C) (g : Fin l.gadgets) :=
    let j := R.order.symm c
    let cs := tapeCells (tape j.1) (start j.1) (R.cells j.1)
    let prior := (cs.take j.2.val).foldl (fun q r => r.after q) (first j.1)
    prior.refs+g.val*l.countWidth
  have rests (c : Fin C) : ∃ read : NativeLedger.CellRead {v : N.Site // cell v=c} l.gadgets,
      read.directory.reportedCounts = countFields ((typed c).privateWires+(typed c).supplied) l.gadgets l.countWidth ∧
      (∀ g j,(typed c).counts g j=read.bank ((typed c).privateWires+(typed c).supplied+g.val*l.countWidth+j.val)) ∧
      ∀ v g,((read.observed v).filterMap Prod.snd).count g.val =
        (counters (numberTables param scalar (tags z₀) v.val (pathEdges slot path v.val) (fun i => ports i.val))).2 g := by
    obtain ⟨j,rfl⟩ := R.order.surjective c
    obtain ⟨ret,run⟩ := returns j
    let offset := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
    have eq : typed (R.order j)=((R.cells j.1).get j.2).withTape (tape j.1) offset :=
      R.reportedWithTape_at tape start j.1 j.2
    rw [eq] at run ⊢
    obtain ⟨read,_,_,fields,digits,observed⟩ := R.scalar_operands_of_return N cell siteID edgeID portID state host
      slabs mult shape owners slot ports tags owner ho birthLocal schema relative bottom q raw j.1 j.2
      param scalar ok (pass j) (tape j.1) offset ret run (refs (R.order j)) (size j)
    exact ⟨read,fields,digits,observed⟩
  exact ⟨fun c => (rests c).choose,fun c => (rests c).choose_spec.2.2,fun c => (rests c).choose_spec.1,
    fun c => (rests c).choose_spec.2.1⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSewnSeedPowerRead.lean
section

/-! # One original wired grammar power occurrence on the returned cube path

The sewn endpoint reader is pulled back through the full enriched history,
to its original row-major bundle and its selected copy. At a passing tile the
bit is the named fine grammar power evaluated on its own site-local assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativePowerTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (network p fit position free count M bottom installed q).Site → Cell}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    (w0 : PowerSlot (Port (EnrichedOuter.fan S) (Fin copies × Unit) T) (PairedParameters k s) (Nat.clog 2 (r*(2*k+1)+1)))

/-- Reconstructed input to the original grouped public grid for this chosen
occurrence, including the actual saved cable order and exterior endpoint. -/
noncomputable def pathBundleInput : PowerInput ((wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
    (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies) :=
  let src := base (Gadget := Gadget) p fit W position bottom installed
  let terminal := EnrichedOuterReplay.terminal M y hy pos bottom src q z
  let old := enrichedPathPowerInput (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    hg q slot path bank (terminal.words.site w0)
  Eq.mpr (congrArg PowerInput installed.symm)
    (EnrichedOuterReplay.historyPowerInput y hy pos M bottom src T le_rfl z q w0 old)

/-- The individual fine verifier's recovered cable and exterior words for each
copy of the original bundle at the chosen path host. -/
noncomputable def pathSeedInput (i : Fin copies) : PowerInput (W.seedGrid position) :=
  W.seedCopyInput position (pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0) i

variable (alive :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    ∀ i : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z idx.1 i))
      (seed i).edges (seed i).ports ((W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site (idx.2.2,w0.2)) ≠ 0)

include alive in
/-- Every true or false bit read on the sewn path is its specific fine grammar
slot's value on the original hidden assignment and recovered input of the selected
copy, provided the constituent copy tags at this site pass. -/
theorem path_localUse_seed :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    (tags p fit W position free count M bottom installed y hy pos hg q z).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      let w := W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)
      (W.seedGrid position).read w.selected (seed idx.2.1).edges (seed idx.2.1).ports
        (w.site (idx.2.2,w0.2)) (idx.2.2,w0.2) := by
  intro idx seed
  let src := base (Gadget := Gadget) p fit W position bottom installed
  let terminal := EnrichedOuterReplay.terminal M y hy pos bottom src q z
  let old := enrichedPathPowerInput (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    hg q slot path bank (terminal.words.site w0)
  let before := EnrichedOuterReplay.historyPowerInput y hy pos M bottom src T le_rfl z q w0 old
  let start := W.bundle (Gadget := Gadget) position copies (z idx.1)
  have sewn := enrichedSewn_localUse (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos src hg q z slot path bank w0
  have history := EnrichedOuterReplay.terminal_power_read y hy pos M bottom src q z w0 old
  have original := Tracked.castLayout_power_read installed.symm start (idx.2,w0.2) before
  exact sewn.trans (history.trans (original.trans
    (W.bundle_power_read position (z idx.1) (idx.2,w0.2)
      (pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0) alive)))

include alive in
/-- The same selected power is the chronological report's site-dependent
`retainedPowerAt`. Only incident lanes of this one original occurrence are
compared, so unrelated physical endpoint extensions may differ. -/
theorem path_localUse_retainedPowerAt
    (inputs : Fin ((EnrichedOuter.fan S)^T) → (W.seedGrid position).Site → Fin copies → PowerInput (W.seedGrid position))
    (edgeAt :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    let c := (W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site ((),w0.2)
      ∀ e : Incident (W.seedGrid position) c, (seed idx.2.1).edges e.val = (inputs idx.1 c idx.2.1).edges e.val)
    (portAt :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
    let c := (W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)).site ((),w0.2)
      ∀ f : Attached (W.seedGrid position) c, (seed idx.2.1).ports f.val = (inputs idx.1 c idx.2.1).ports f.val) :
    let idx := portEquiv (EnrichedOuter.fan S) (Fin copies × Unit) T w0.1
    (tags p fit W position free count M bottom installed y hy pos hg q z).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      W.retainedPowerAt (Gadget := Gadget) position z (fun l c i => (inputs l c i).edges)
        (fun l c i => (inputs l c i).ports) idx.2.1 (idx.1,w0.2) := by
  intro idx
  let seed := pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank w0
  let words := W.seedWords (Gadget := Gadget) position (z idx.1 idx.2.1)
  let c := words.site ((),w0.2)
  have he : (fun e : Incident (W.seedGrid position) c => (seed idx.2.1).edges e.val) =
      (fun e : Incident (W.seedGrid position) c => (inputs idx.1 c idx.2.1).edges e.val) := funext edgeAt
  have hf : (fun f : Attached (W.seedGrid position) c => (seed idx.2.1).ports f.val) =
      (fun f : Attached (W.seedGrid position) c => (inputs idx.1 c idx.2.1).ports f.val) := funext portAt
  exact (path_localUse_seed p fit W position free count M bottom installed y hy pos hg q z slot path bank w0 alive).trans
    (congrFun (congrArg₂ (words.selected c) he hf) ((),w0.2))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSeedPathUse.lean
section

/-! # The power slot read by a chronological operand of the native cube evaluator

The stable owner-cell directory identifies each occurrence with a particular
leaf, copy, grammar parameter and bit. Its physical site can therefore use
the incident words reconstructed specifically for that slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance reportPowerTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (network p fit position free count M bottom installed q).Site → Cell}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))

variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (code : PairedParameters k s ↪ ℕ)
    {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)

attribute [local instance] WiredWitness.reportDeckEq

local_atom "fan₀" => EnrichedOuter.fan S
local_atom "Weight" => WeightSites (k+1) _ r (Fin.last k)
local_atom "start₀" => W.retainedReportStart position origin
local_atom "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical
local_atom "mark₀" => W.reportMark position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
local_atom "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local_atom "seed₀" => pathSeedInput p fit W position free count M bottom installed y hy pos hg q z slot path bank

/-- The nested team coordinate for a reported copy uses its original row-major
leaf and batch. The current processing team can own a different group of sites. -/
def reportPathSlot (fan depth : ℕ) {copies exp : ℕ} {Param : Type} (leaf : Fin (fan^depth))
    (i : Fin copies) (j : Param × Fin exp) : PowerSlot (Port fan (Fin copies × Unit) depth) Param exp :=
  ((portEquiv fan (Fin copies × Unit) depth).symm (leaf,i,()),j)

private theorem source_pathUse (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
    let u := W.sidecarEquiv position code sites edges ports (origin j).2 (start₀ j) h
    let w0 := reportPathSlot fan₀ T (origin j).1 i u.val
    let seed := seed₀ w0
    (∀ t : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z (origin j).1 t))
      (seed t).edges (seed t).ports (origin j).2 ≠ 0) →
    (∀ lane, physical j (offset j+i.val*(W.seedUseHeader position (origin j).2 (boxSlot j) (offset j) copies).stride+lane.val) =
      physicalBits (GridPlacement.cell position W.route) position (z (origin j).1 i)
        (routedPacking position W.route (fun _ => le_rfl)) edges ports (origin j).2
        (fun e => (seed i).edges e.val) (fun f => (seed i).ports f.val) lane) →
    (bundle₀ j).uses (finProdFinEquiv (h,i)) =
      (tag₀).words.localUse (pathEdges slot path) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 := by
  intro u w0 seed alive physicalBitsAt
  let ix := portEquiv fan₀ (Fin copies × Unit) T
  have idx : ix w0.1 = ((origin j).1,i,()) := ix.apply_symm_apply _
  have ownerAt : (W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).site ((),u.val) = (origin j).2 := u.property
  have aliveAt : ∀ t : Fin copies, (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z (ix w0.1).1 t))
      (seed t).edges (seed t).ports ((W.seedWords (Gadget := Gadget) position (z (ix w0.1).1 (ix w0.1).2.1)).site
        ((ix w0.1).2.2,w0.2)) ≠ 0 := by
    rw [idx]
    exact fun t => (congrArg (fun c => (W.seedGrid position).read
      (W.seedTags (Gadget := Gadget) position (z (origin j).1 t)) (seed t).edges (seed t).ports c) ownerAt).trans_ne (alive t)
  have selected := W.seedUseBundle_selected position code sites edges ports channels groups (origin j).2 (boxSlot j) (offset j)
    copies (z (origin j).1 i) (fun e => (seed i).edges e.val) (fun f => (seed i).ports f.val) (physical j) i h physicalBitsAt (alive i)
  have seen := path_localUse_seed p fit W position free count M bottom installed y hy pos hg q z slot path bank w0 aliveAt
  change _ = (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z (ix w0.1).1 (ix w0.1).2.1)).selected
    (seed (ix w0.1).2.1).edges (seed (ix w0.1).2.1).ports ((W.seedWords (Gadget := Gadget) position
      (z (ix w0.1).1 (ix w0.1).2.1)).site ((ix w0.1).2.2,w0.2)) ((ix w0.1).2.2,w0.2) at seen
  rw [idx] at seen
  change _ = (W.seedGrid position).read (W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).selected
    (seed i).edges (seed i).ports ((W.seedWords (Gadget := Gadget) position (z (origin j).1 i)).site ((),u.val)) ((),u.val) at seen
  rw [ownerAt] at seen
  exact selected.trans seen.symm

variable {C : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (reports : List (ReportCell l)) (cells : Fin reports.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin reports.length, reports[i].bundles =
      (BundleDirectory.sourceRows owner (cells i).val.val).map
        (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical))
local_atom "wide₀" => BottomRepeat.wide (W.seedGrouped position) copies
local_atom "bundleInput₀" => pathBundleInput p fit W position free count M bottom installed y hy pos hg q z slot path bank
local_atom "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
  owner team current reports cells grouped (fun _ => rfl)

/-- A native source's incidence suffix agrees on every lane with the input
recovered for this occurrence at its retained physical site. -/
def SourceBirthSuffix (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies)
    (source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l) : Prop :=
  let c := (origin j).2
  let u := W.sidecarEquiv position code sites edges ports c (start₀ j) h
  let a := bundleInput₀ (reportPathSlot fan₀ T (origin j).1 i u.val)
  let slab := W.seedSlab position code sites edges ports c
  ∀ f : Fin (incoming wide₀ c), source.birthBank (copies*slab.stride+f.val) =
    inputWords wide₀ channels groups c (fun e => a.edges e.val) (fun t => a.ports t.val) f

include grouped in
set_option maxHeartbeats 2200000 in
/-- The chronological ledger operand at a passing routed site records precisely
the parameter and binary weight read by the sewn cube path at its original slot.
The incidence suffix may be reconstructed separately for every occurrence. -/
theorem occurrencePair_pathUse (observed : ∀ (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies),
    ∃ source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count M bottom installed y hy pos hg q z slot path bank
        origin code sites edges ports channels groups boxSlot offset physical j h i source)
    (u : UseOccurrence reports) :
    let a := source₀ u
    let w0 := reportPathSlot fan₀ T a.2.val.1 a.1 a.2.val.2
    occurrencePair reports u = (code a.2.val.2.1, if (tag₀).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 then 2^a.2.val.2.2.val else 0) := by
  let value (i : Fin copies) (v : Fin (fan₀^T) × (PairedParameters k s × Fin (Nat.clog 2 (r*(2*k+1)+1)))) :=
    let w0 := reportPathSlot fan₀ T v.1 i v.2
    (tag₀).words.localUse (pathEdges slot path) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2
  have each (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
      (bundle₀ j).uses (finProdFinEquiv (h,i)) = value i (mark₀ j h).val := by
    let c := (origin j).2
    let source := W.sidecarEquiv position code sites edges ports c (start₀ j) h
    let w0 := reportPathSlot fan₀ T (origin j).1 i source.val
    let a := bundleInput₀ w0
    obtain ⟨checked,hs⟩ := observed j h i
    have passed := W.seedPassingCopy (Gadget := Gadget) position code sites edges ports channels groups c a
      (physical j) (boxSlot j) (offset j) (z (origin j).1) checked hs
    exact source_pathUse p fit W position free count M bottom installed y hy pos hg q z slot path bank origin code sites
      edges ports channels groups boxSlot offset physical j h i (fun t => (passed t).2) (passed i).1
  have chosen := ownedUse_bit reports owner team current cells bundle₀ grouped (W.weightRow position origin) (fun _ => rfl)
    mark₀ value each u
  have fields := W.reportUse_fields position origin code sites edges ports start₀ bundle₀ (fun _ => rfl) owner team current
    reports cells grouped (fun _ => rfl) u
  intro a w0
  change occurrencePair reports u = (code a.2.val.2.1, if value a.1 a.2.val then 2^a.2.val.2.2.val else 0)
  exact congrArg₂ Prod.mk fields.1
    (congrArg₂ (fun (b : Bool) (j : ℕ) => if b then 2^j else 0) chosen fields.2)

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNumberedSeedReports.lean
section

/-! # Numbered native operand reports on the exterior-sewn public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance numberedSeedReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local_atom "fan₀" => EnrichedOuter.fan S
local_atom "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local_atom "batch₀" => SewnTape.teamNumber fan₀ T copies R count

open NativeLedger

set_option quotPrecheck false
attribute [local instance] WiredWitness.reportDeckEq

local_atom "ntags" => numberTables param scalar (tag₀).tags
local_atom "nwords" => (tag₀).words.number batch₀ param scalar
local_atom "powner" => pathCellOwner label owners path
local_atom "host" => originalReportCell (cell := cell) p fit position free count M bottom installed q origin
local_atom "weightOwner" => fun u => powner (host (W.weightRow position origin u))
local_atom "readOwner" => routedPowerOwner ntags nwords label owners path
local_atom "code" => param.toEmbedding.trans Fin.valEmbedding
local_atom "Weight" => WeightSites (k+1) _ r (Fin.last k)

variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
local_atom "start₀" => W.retainedReportStart position origin
local_atom "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical
variable (current : Fin (R+1)) (o : Orders
      (numberTables param scalar (tags p fit W position free count M bottom installed y hy pos hg q z).tags)
      ((tags p fit W position free count M bottom installed y hy pos hg q z).words.number
        (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) param scalar) label owners path current) (reports : Fin C → ReportCell l)
    (grouped : ∀ c,(reports c).bundles=(BundleDirectory.sourceRows
      (originalReportCell (cell := cell) p fit position free count M bottom installed q origin) c.val).map
      (W.retainedBundle (copies := copies) position origin (param.toEmbedding.trans Fin.valEmbedding)
        sites edges ports channels groups boxSlot offset physical))
local_atom "cs₀" => teamReports ntags nwords label owners path current o reports

/-- The native cell writer uses natural processor identifiers. Every owned cell
has the same ordinal as in the finite ordering of the physical path. -/
private noncomputable def enumeratedCells {T n : ℕ} {Cell : Type} (owner : Cell → Fin T) (t : Fin T)
    (order : Fin n ≃ {c // owner c=t}) (row : Cell → ReportCell l) :
    Fin (List.ofFn fun j => row (order j).val).length ≃ {c // (owner c).val=t.val} :=
  ((finCongr List.length_ofFn).trans order).trans (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)

local_atom "enum₀" => enumeratedCells powner current o.cells reports

include grouped in
private theorem groupedRows (i : Fin (cs₀).length) :
    cs₀[i].bundles=(BundleDirectory.sourceRows host (enum₀ i).val.val).map bundle₀ := by
  change (List.ofFn fun j => reports (o.cells j).val)[i.val].bundles=_
  rw [List.getElem_ofFn]
  exact grouped _

local_atom "groups₀" => groupedRows p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical current o reports grouped
local_atom "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bundle₀ (fun _ => rfl)
  host (fun c => (powner c).val) current.val cs₀ enum₀ groups₀ (fun _ => rfl)
local_atom "owned₀" => (source₀).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ => Fin.val_inj))
local_atom "same₀" => numbered_report_owner p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar

/-- Every use in this team's actual ordered report cells corresponds to exactly
one numbered parameter-place slot processed by this team on this path. -/
noncomputable def numberedSeedReportSource :
    UseOccurrence cs₀ ≃ {i // readOwner i=current} :=
  numberedReportSource count param cs₀ weightOwner current readOwner owned₀ same₀

local_atom "reportSource" => numberedSeedReportSource p fit W position free count M bottom installed y hy pos hg q z
  (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical current o reports grouped

/-- The assignment in a passing original birth interval recovers the exact
ordered input lanes for this occurrence. -/
abbrev SeedReportObserved : Prop :=
  ∀ (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies),
    ∃ source : W.PassingSeedSource position code sites edges ports channels groups (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count M bottom installed y hy pos hg q z slot path bank
        origin code sites edges ports channels groups boxSlot offset physical j h i source
local_atom "observed₀" => SeedReportObserved p fit W position free count M bottom installed y hy pos hg q z slot path bank
  origin param sites edges ports channels groups boxSlot offset physical
local_atom "selected" => fun i => (nwords).localUse (pathEdges slot path) (fun _ f => bank f.val) i.1 i.2.1 i.2.2

/-- The actual emitted parameter and increment in numbered coordinates, on the
same exterior-sewn path and bank as the mathematical exponent. -/
theorem numberedSeedReport_pair (observed : observed₀) (u : UseOccurrence cs₀) :
    let i := (reportSource u).val
    occurrencePair cs₀ u=(i.2.1.val,if selected i then 2^i.2.2.val else 0) := by
  refine numberedReportSource_pair count param scalar (tag₀).words (pathEdges slot path) (fun _ f => bank f.val)
    cs₀ weightOwner current readOwner owned₀ same₀ ?_ u
  intro v
  exact occurrencePair_pathUse p fit W position free count M bottom installed y hy pos hg q z slot path bank origin
    code sites edges ports channels groups boxSlot offset physical host (fun c => (powner c).val) current.val cs₀ enum₀
    groups₀ observed v

variable (orders : ∀ t : Fin (R+1), Orders
    (numberTables param scalar (tags p fit W position free count M bottom installed y hy pos hg q z).tags)
    ((tags p fit W position free count M bottom installed y hy pos hg q z).words.number
      (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) param scalar) label owners path t)
    (cursor : Fin (R+1) → ReportCursor)

local_atom "allReports" => fun t => teamReports ntags nwords label owners path t (orders t) reports
local_atom "allSources" => fun t => numberedSeedReportSource p fit W position free count M bottom
  installed y hy pos hg q z (cell := cell) path origin label owners param scalar sites edges ports channels groups
  boxSlot offset physical t (orders t) reports grouped

/-- The four source addresses of every numbered power slot, taken from its
actual occurrence in the current owner's chronological report. -/
noncomputable def numberedPathUseRead := ownedOccurrenceRead readOwner allReports cursor allSources

local_atom "allReads" => numberedPathUseRead p fit W position free count M bottom installed
  y hy pos hg q z (cell := cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset
  physical reports grouped orders cursor

/-- Reading from these native operand addresses gives each individual selected
use bit, including zero bits, on this numbered path. -/
theorem numberedPathUseRead_bit (observed : observed₀) (i : PowerSlot (Fin (R+1)) (Fin l.parameters) (Nat.clog 2 (r*(2*k+1)+1))) :
    (allReads i).bit = selected i := by
  apply ownedOccurrenceRead_bit readOwner allReports cursor allSources (fun j => j.2.1.val) (fun j => j.2.2.val)
    (fun j => selected j) _ i
  intro t u
  exact numberedSeedReport_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (orders t) reports grouped observed u

/-- Every operand produced by the current team uses the very bit obtained by
decoding its row in the owner's actual report cursor. -/
theorem numberedPathUseRead_pair (observed : observed₀) (t : Fin (R+1)) (u : UseOccurrence (allReports t)) :
    let i := (allSources t u).val
    occurrencePair (allReports t) u = (i.2.1.val, if (allReads i).bit then 2^i.2.2.val else 0) := by
  intro i
  rw [numberedPathUseRead_bit p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped orders cursor observed i]
  exact numberedSeedReport_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank
    origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (orders t) reports grouped observed u

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedReturnedReaders.lean
section

/-! # Signed operand readers for the actual exterior-sewn source history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance returnedReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local_atom "fan₀" => EnrichedOuter.fan S
local_atom "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local_atom "batch₀" => SewnTape.teamNumber fan₀ T copies R count

open NativeLedger

set_option quotPrecheck false
attribute [local instance] WiredWitness.reportDeckEq

local_atom "ntags" => numberTables param scalar (tag₀).tags
local_atom "nwords" => (tag₀).words.number batch₀ param scalar
local_atom "powner" => pathCellOwner label owners path
local_atom "host" => originalReportCell (cell := cell) p fit position free count M bottom installed q origin
local_atom "weightOwner" => fun u => powner (host (W.weightRow position origin u))
local_atom "readOwner" => routedPowerOwner ntags nwords label owners path
local_atom "code" => param.toEmbedding.trans Fin.valEmbedding
local_atom "Weight" => WeightSites (k+1) _ r (Fin.last k)

variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
local_atom "start₀" => W.retainedReportStart position origin
local_atom "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical

open NativeAssignments
variable (rc : ReceivedRows (fun _ : Fin (R+1) => l) C) (tape : Fin (R+1) → ℕ → Bool)
    (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local_atom "reports" => rc.reportedWithTape tape start
local_atom "observed" => SeedReportObserved p fit W position free count M bottom installed y hy pos hg q z
  slot path bank origin param sites edges ports channels groups boxSlot offset physical
local_atom "readReport" => ReportCellReaders slot ntags bank path reports

/-- Construct all six operand conditions of the native finish from the accepted
cell readouts and the original named verifier's actual chronological source list. -/
noncomputable def numberedReportReaders
    (hosts : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length,powner (rc.order j)=j.1)
    (grouped : ∀ c,(reports c).bundles=(BundleDirectory.sourceRows host c.val).map bundle₀)
    (seen : observed) (counts : readReport) (t : Fin (R+1)) :
    let o := rc.ledgerOrder ntags nwords label owners path hosts t
    ReportReaders slot ntags bank nwords label owners path t (Orders.withNativeVertices ntags nwords label owners path t o) reports := by
  let chosen (u : Fin (R+1)) := Orders.withNativeVertices ntags nwords label owners path u
    (rc.ledgerOrder ntags nwords label owners path hosts u)
  let bits := numberedPathUseRead p fit W position free count M bottom installed y hy pos hg q z
    (cell:=cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor
  let source := numberedSeedReportSource p fit W position free count M bottom installed y hy pos hg q z
    (cell:=cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (chosen t) reports grouped
  exact ⟨bits,counts.cells,source,numberedPathUseRead_bit p fit W position free count M bottom installed y hy pos hg q z
      slot path bank origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor seen,
    numberedPathUseRead_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank origin
      label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor seen t,
    counts.siteID,counts.fields,counts.digits⟩

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRecoveredTermReaders.lean
section

/-! # The complete operand ledger on a decoded, supported physical core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance recoveredReadTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000


open NativeLedger NativeAssignments
variable (hist : (packHistory bottom M.epoch T).Index) {cn cd blocks cb ch ck symbols : ℕ}
    (B : CoreDirectory (network p fit position free count M bottom installed hist) cn cd blocks cb ch ck R)
    (label : Fin B.cells → Label (cn+1) cd)
    (route : B.Route symbols) (work : B.Bank)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    {l : ReportLayout} (rc : ReceivedRows (fun _ : Fin (R+1) => l) B.cells)
    (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)
    {nn : ℕ} (origin : Fin nn ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns)
    (edges : (W.routedFine position).Edge ↪ Fin ne) (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe) (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin nn → ℕ) (prior : Fin nn → ℕ → Bool)
local_atom "net" => network p fit position free count M bottom installed hist
local_atom "code" => param.toEmbedding.trans Fin.valEmbedding
local_atom "slab" => fun j : Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)) =>
  W.seedSlab position code sites edges ports j.2
local_atom "copiesAt" => fun _ : Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)) => copies
local_atom "hidden" => W.bottomChoicesEquiv position edges slab (fun _ => rfl)
local_atom "home" => originalReportCell (cell:=B.cell) p fit position free count M bottom installed hist origin
local_atom "coreBundle" => fun j => W.seedCoreBundle position code sites edges ports (origin j).2
  (boxSlot j) (offset j) copies
local_atom "sources" => fun c : Fin B.cells => (BundleDirectory.sourceRows home c.val).map coreBundle
local_atom "wire" => rawPath net B.cell B.edgeID B.programs B.owners route.val work
local_atom "team" => B.owners route.val.1
local_atom "teamNumber" => SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count
local notation3 (prettyPrint := false) "entry" z => tags p fit W position free count M bottom installed y hy pos hg hist (hidden z)

variable (anchor : (Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2))) ↪
      (network p fit position free count M bottom installed hist).Site)
    (wide : ∀ j,(B.programs (anchor j)).birth.work = copies * (W.seedSlab position
      (param.toEmbedding.trans Fin.valEmbedding) sites edges ports j.2).stride)
    (birthLocal : ∀ v,(B.programs v).birth.Local) (schema : ∀ v,(B.programs v).program.Schema)
    (relative : ∀ v,(B.programs v).program.RelativeBoxes)
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local_atom "z₀" => extractBottom net B.cell B.siteID (placedSize net B.programs) B.owners slab copiesAt
  (fun _ j => retainedLocation net B.programs anchor slab copiesAt wide j) route.val work
local_atom "tagtable" => numberTables param scalar (entry z₀).tags
local_atom "useWords" => (entry z₀).words.number teamNumber param scalar
local_atom "visits" => (t : Fin (R+1)) × Fin (rc.cells t).length
local_atom "src" => fun j : visits => rc.assignedAt net B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot bank B.owner sources route.val work j.1 j.2
local_atom "rawBank" => rc.reportSourceBank src home
local_atom "rows" => rc.reportedWithTape tape start

include birthLocal schema relative in
/-- Every read of the actual assigned report is identified at once: the
ordered named unary source, each independently checked site ID count, and
the report writer's relative bit addresses on the same decoded full path. -/
noncomputable def recoveredTermReaders {w₀ order₀ : ℕ}
    (model : ∀ z,Site.Programs.TagModels net B.edgeID B.portID B.programs (entry z).tags
      (scalar.toEmbedding.trans Fin.valEmbedding) (Site.Programs.carryPred anchor (birthPredicate slab copiesAt z)))
    (passed : ∀ j : visits,(src j).Passing w₀ order₀)
    (ret : ∀ j : visits,∃ t,(src j).Returns w₀ order₀ (rows (rc.order j)) t)
    (extent : ∀ j : visits,((rc.cells j.1).get j.2).privateWires+((rc.cells j.1).get j.2).supplied =
      (src j).privateWires+(src j).boundary.length)
    (stored : ∀ j : visits, ((rc.cells j.1).get j.2).bundles = (BundleDirectory.sourceRows home (rc.order j).val).map
      (W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups boxSlot offset prior))
    (hosted : ∀ j : visits, pathCellOwner label team wire (rc.order j)=j.1)
    (readBank : Fin nn → ℕ → Bool)
    (sameReport : ∀ j : Fin nn, W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups
      boxSlot offset readBank j = W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups
      boxSlot offset rawBank j)
    (observed : SeedReportObserved p fit W position free count M bottom installed y hy pos hg hist (hidden z₀)
      B.slot wire bank origin param sites edges ports channels groups boxSlot offset readBank) (t : Fin (R+1)) :
    rc.pathReportReaders (N := net) (cell := B.cell) (B := Nat.clog 2 (r*(2*k+1)+1))
      B.slot tagtable bank useWords label team wire hosted tape start t := by
  have grouped := W.returned_seed_rows position origin code sites edges ports channels groups boxSlot offset rc tape start
    src (fun _ => rfl) passed ret home prior (fun _ => rfl) stored
  have aligned (c : Fin B.cells) := (grouped c).trans (List.map_congr_left fun j _ => (sameReport j).symm)
  have scalarInput := rc.scalarReaders net B.cell B.siteID B.edgeID B.portID B.programs anchor slab copiesAt wide
    B.owners B.slot bank (fun z => (entry z).tags) B.owner B.owner_site birthLocal schema relative sources route.val work
    param scalar model tape start cursor passed ret extent
  exact numberedReportReaders p fit W position free count M bottom installed y hy pos hg hist (hidden z₀)
    B.slot wire bank origin label team param scalar sites edges ports channels groups boxSlot offset readBank
    rc tape start cursor hosted aligned observed scalarInput t

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedSeedRoster.lean
section

/-! # Original power positions on an unverified local report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Changing the bits of an occurrence preserves both its bundle ordinal
and its position inside that bundle when its occurrence widths agree. -/
def usePositionsOfCounts (xs ys : List ReportBundle) (equal : xs.map ReportBundle.useCount = ys.map ReportBundle.useCount) :
    UsePositions xs ≃ UsePositions ys := by
  let len : xs.length=ys.length := by simpa using congrArg List.length equal
  refine Equiv.sigmaCongr (finCongr len) (fun i => finCongr ?_)
  have atIndex := congrArg (fun us : List ℕ => us[i.val]?) equal
  have left : i.val<(xs.map ReportBundle.useCount).length := by simp
  have right : i.val<(ys.map ReportBundle.useCount).length := by simp [←len]
  rw [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right] at atIndex
  simpa only [List.getElem_map,finCongr_apply_coe] using Option.some.inj atIndex

end DiagonalTallyCellReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies C T H : ℕ} (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)
    (home : Fin N → Fin C) (owner : Fin C → ℕ) (team : ℕ)
    (teams : Fin leaves × Fin copies ↪ Fin T) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)
    {l : ReportLayout} (rs : Fin C → ReportCell l)
local_atom "source" => W.retainedBundle (copies := copies) position origin code sites edges ports
  channels groups slot base bank
local notation3 (prettyPrint := false) "staticRows" c => (BundleDirectory.sourceRows home (Fin.val c)).map source
local_atom "Owned" => {c : Fin C // owner c=team}

/-- Each unary digit charged by this team corresponds to its own hidden
copy, true grammar parameter and binary place. Only the immutable source
roster and owner directory enter the proof. In particular, this works for
all assignments of the report bits, before the global subtotal check. -/
noncomputable def retainedOwnedPowerSlots
    (shape : ∀ c : {c : Fin C // owner c=team},
      (rs c.val).bundles.map ReportBundle.useCount = (staticRows c.val).map ReportBundle.useCount) :
    ((c : {c : Fin C // owner c=team}) × UsePositions (rs c.val).bundles) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  classical
  let pick := (Fintype.equivFin Owned).symm
  let static (c : Fin C) := {rs c with bundles := staticRows c}
  let data := List.ofFn fun i => static (pick i).val
  let loc : Fin data.length ≃ Owned := (finCongr List.length_ofFn).trans pick
  have retained (i : Fin data.length) : data[i].bundles=staticRows (loc i).val := by
    simp [data,static,loc]
    rfl
  let slots := W.ownedPowerEmbedding position origin code sites edges ports (W.retainedReportStart position origin)
    source (fun _ => rfl) home owner team data loc retained (fun _ => rfl) teams params
    (fun c => staticRows c) retained
  exact (Equiv.sigmaCongrRight fun c : Owned => usePositionsOfCounts _ _ (shape c)).toEmbedding.trans slots

/-- Use the single team's stable source directory and its own live report
tape. Each stream offset can be taken directly from its compact scan. -/
noncomputable def localSourcePowerSlots (buffer supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (tape : ℕ → ℕ → Bool) (cursor : ℕ → ℕ) :
    let atCell := ReportDirectory.sourceCell l home source buffer supply privateWidth digits
    ((c : {c : Fin C // owner c=team}) × UsePositions ((atCell c.val.val).withTape
      (tape c.val.val) (cursor c.val.val)).bundles) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  intro atCell
  apply W.retainedOwnedPowerSlots position origin code sites edges ports channels groups slot base bank
    home owner team teams params (fun c => (atCell c.val).withTape (tape c.val) (cursor c.val))
  intro c
  rw [ReportCell.withTape,tapeBundles_useCount]
  rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAssignedEmissionFields.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original sparse cell values and their report ordinals -/

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM DiagonalTallyCellReports Cube.Physical.NativeAssignments Evaluator TypedTaskBuilder

variable {w T : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cc : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cc)
    {charts : Fin T → ReportLayout} (R : ReceivedRows charts a.cube.cells) (u : Fin T)
    (payload : ReportAssignments (R.cells u)) (frame offsets ctl live ports : ℕ)
    (data : ℕ → ℕ → Bool) (width : ℕ → ℕ) (inputs : Fin a.cube.cells → List Bool)
local_atom "scan" => a.controlRows u.val frame offsets ctl live ports
local_atom "out" => readings e.output
local_atom "number" => (scan).before out (scan).cells
local notation3 (prettyPrint := false) "globals" r => e.globalCells (a:=a) (team:=u.val) (frame:=frame)
  (offsets:=offsets) (ctl:=ctl) («live»:=live) (ports:=ports) r

/-- Every physical compact cell refers to the right original row, beginning with its true
incoming bits and continuing with its chronological count and use choices. -/
def SparseEmission.AssignedFields : Prop :=
  ∃ size : number=(R.cells u).length, ∃ rows : (i : Fin number) → SparseCell a f m data i.val,
    (∀ j, (rows j).number.val=globalCell (scan).toLayout out j.val) ∧
    (∀ j, (rows j).number=R.order ⟨u,Fin.cast size j⟩ ∧
      (rows j).tail=(payload.val.get (Fin.cast payload.length.symm (Fin.cast size j))).bits) ∧
    (∀ j, (readings m) (f.supplied+(rows j).number.val)=width (rows j).number.val) ∧
    ∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩
      (((globals rows) c.val).field).values=inputs c++(payload.val.get (Fin.cast payload.length.symm i)).bits

variable {e R u payload frame offsets ctl live ports data width inputs}

/-- Expose the data of the emitted report and its original row number from the same witnesses. -/
theorem SparseEmission.AssignedFields.withOrdinals
    (h : e.AssignedFields R u payload frame offsets ctl live ports data width inputs) :
    ∃ size : number=(R.cells u).length, ∃ bytes : ℕ → ℕ → Bool,
      ∃ rows : (i : Fin number) → SparseCell a f m bytes i.val,
      (∀ j, (rows j).number.val=globalCell (scan).toLayout out j.val) ∧
      (∀ j, (rows j).number=R.order ⟨u,Fin.cast size j⟩ ∧
        (rows j).tail=(payload.val.get (Fin.cast payload.length.symm (Fin.cast size j))).bits) ∧
      (∀ j, (readings m) (f.supplied+(rows j).number.val)=width (rows j).number.val) ∧
      (∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩
        (((globals rows) c.val).field).values=inputs c++(payload.val.get (Fin.cast payload.length.symm i)).bits) ∧
      ∀ i : Fin (R.cells u).length, (R.cells u)[i].number=globalCell (scan).toLayout out i.val := by
  obtain ⟨size,rows,ord,ids,wires,field⟩ := h
  exact ⟨size,data,rows,ord,ids,wires,field,R.emittedNumber u size (fun j => (rows j).number)
    (globalCell (scan).toLayout out) ord (fun j => (ids j).1)⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
