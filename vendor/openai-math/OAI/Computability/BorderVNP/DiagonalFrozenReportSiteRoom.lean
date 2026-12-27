-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedNativeDemandIntervals
import OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.PackedBottomScalarWiring
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedInheritedWorkSave
import OAI.Computability.BorderVNP.PackedSewnWireRoute
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.PackedSewnTileImage
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.PackedSewnTileFragments
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.PackedBottomSelectedReports

-- OAI/Computability/BorderVNP/PackedSeedBirthTagModels.lean
section

/-! # The physical original-digit predicate on the actual initial seed state

The slot/copy/tile choices extracted from raw physical banks are the very
same independent digits that the original tagged seed reads. After the
private choices are transposed into leaf tuples the predicate has no extra
passing, staging or global wire consistency hypothesis.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open Diagonal.CellEntries Inherited.Site.Programs
open scoped Classical
set_option maxHeartbeats 2200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the deck-site equality of the routed fine assignments. -/
noncomputable local instance birthChoicesDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))

variable {Gadget : Type} (number : Gadget ↪ ℕ)

open BorderVNP.Cube.Physical.NativeAssignments
open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {leaves : ℕ}
local notation3 "slabs" => fun j : Fin leaves × (Fin axes → Deck (d+2)) =>
  W.seedSlab position tag siteID edgeID portID j.2
local notation3 "hidden" z => W.bottomChoicesEquiv position edgeID slabs (fun _ => rfl) z

omit [NeZero D] in
/-- At each original host the named fine-wire predicate equals the physical
offset-zero work predicate extracted before any row or guard was evaluated. -/
theorem seedBirthPredicate_bottomChoices (z : BottomChoices slabs (fun _ => copies))
    (leaf : Fin leaves) (c : Fin axes → Deck (d+2)) (work : ℕ → Bool) :
    W.seedBirthPredicate position tag siteID edgeID portID c ((hidden z) leaf) work ↔
      birthPredicate slabs (fun _ => copies) z (leaf,c) work := by
  unfold DeckGrid.WiredWitness.seedBirthPredicate birthPredicate
  apply forall_congr' fun i => forall_congr' fun k => ?_
  rw [W.bottomChoicesEquiv_read position edgeID slabs (fun _ => rfl) z leaf i c, Equiv.symm_apply_apply]
  rfl

variable (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool)

local notation3 (prettyPrint := false) "a₀" => seedState S G d order position copies table words

/-- On the actual measured initial program and the true returned incidence
directory, every original leaf models its genuine extracted work choices. -/
theorem seedBirthPrograms_tagModels (z : BottomChoices slabs (fun _ => copies)) (leaf : Fin leaves) :
    TagModels (a₀).pack.layout (a₀).rows.edge groups
      (seedBirthPrograms S order position W tag siteID edgeID portID table words)
      ((W.bundle (Gadget := Gadget) position copies ((hidden z) leaf)).tags) number
      (fun c work => birthPredicate slabs (fun _ => copies) z (leaf,c) work) := by
  have model := wiredSeedStatePrograms_tagModels S W position tag siteID edgeID portID copies number
    ((hidden z) leaf) table words
  have pred : (fun c => W.seedBirthPredicate position tag siteID edgeID portID c ((hidden z) leaf)) =
      fun c work => birthPredicate slabs (fun _ => copies) z (leaf,c) work := by
    funext c work
    exact propext (seedBirthPredicate_bottomChoices W position tag siteID edgeID portID copies z leaf c work)
  exact pred ▸ model

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSeedUseBankPrefix.lean
section

/-! # An original unary operand only addresses the retained private prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
set_option maxHeartbeats 1100000
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
/-- Equality on the real deck cells used in the hidden grid assignment. -/
noncomputable local instance appendSourceDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "S₀" => seedSiteCapacity n r q depth
local notation "orig₀" => 3*S₀+incoming (W.seedGrouped position) c
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID c
local notation "body₀" => W.seedStored position code siteID edgeID portID channelID groupID c
local notation "rules₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)


/-- The selected wire of every original unary descriptor belongs to the
actual one-copy private grid slice. -/
theorem seedSelectedWire_lt (next : ℕ) (r₀ : Fin (sidecar next rows₀).length) :
    (selectedWires rows₀)[r₀.val]'(by simpa using r₀.isLt) <
      GridBoxes.stride (W.routedFine position) (cell position W.route) c := by
  let fs := rows₀
  let a := (selectedWires fs)[r₀.val]'(by simpa [fs] using r₀.isLt)
  obtain ⟨u,_,hu⟩ := List.mem_map.mp (selected_entry next fs r₀)
  change ruleFactor (W.routedFine position) (cell position W.route) c edgeID portID u (Fintype.equivFin _)
    (rules₀ u.val) = .unary a _ at hu
  cases hr : rules₀ u.val with
  | truth f => simp only [hr,ruleFactor,reduceCtorEq] at hu
  | unary lane tag =>
    simp only [hr,ruleFactor,Factor.unary.injEq] at hu
    change a < _
    rw [←hu.1]
    exact Fin.isLt _

/-- Appending all count and use bits of this same cell preserves the values
of every marked source. In particular the report read from a pre-call bank
is equal as a full report bundle to the report read from the passing bank. -/
theorem seedUseBundle_append (slot base copies : ℕ) (pre tail : List Bool)
    (extent : base+copies*(W.seedSlab position code siteID edgeID portID c).stride ≤ pre.length) :
    W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup (pre++tail)) =
      W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup pre) := by
  let H := W.seedUseHeader position c slot base copies
  let f := W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies
  have same : (f (lookup (pre++tail))).uses=(f (lookup pre)).uses := by
    funext j
    obtain ⟨⟨r₀,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    change (physicalBundle H body₀ rows₀ (lookup (pre++tail))).uses (finProdFinEquiv (r₀,i)) =
      (physicalBundle H body₀ rows₀ (lookup pre)).uses _
    refine (physicalBundle_use H body₀ rows₀ (lookup (pre++tail)) r₀ i).trans (Eq.trans ?_
      (physicalBundle_use H body₀ rows₀ (lookup pre) r₀ i).symm)
    have hr : r₀.val < (positions H.orig rows₀).length := r₀.isLt
    rw [positions_length] at hr
    let k := (selectedWires rows₀)[r₀.val]'(by simpa only [selectedWires_length] using hr)
    have fit := W.seedSelectedWire_lt position code siteID edgeID portID c H.orig ⟨r₀.val,by simpa using hr⟩
    have room := (W.seedSlab position code siteID edgeID portID c).fine_room ⟨k,fit⟩
    have first : H.boxBase+i.val*H.stride+k<pre.length := by
      change k < H.stride at room
      calc
        H.boxBase+i.val*H.stride+k = H.boxBase+(i.val*H.stride+k) := Nat.add_assoc ..
        _ < H.boxBase+(i.val*H.stride+H.stride) := Nat.add_lt_add_left (Nat.add_lt_add_left room _) _
        _ = H.boxBase+(i.val+1)*H.stride := by rw [Nat.succ_mul]
        _ ≤ H.boxBase+H.copies*H.stride := Nat.add_le_add_left (Nat.mul_le_mul_right H.stride i.isLt) _
        _ ≤ pre.length := extent
    change lookup (pre++tail) (H.boxBase+i.val*H.stride+k) = lookup pre (H.boxBase+i.val*H.stride+k)
    simp only [lookup,List.head?_drop,List.getElem?_append_left first]
  exact congrArg (ReportBundle.mk H body₀ (positions H.orig rows₀)) same

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPassingSeedSource.lean
section

/-! # The reported suffix after an original birth bank

An original site's private work and incidence words occupy its full intrinsic
extent. The operand scan reads the separately emitted report suffix after that
extent. Appending those report reads preserves the original site's observations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

/-- Read the original private and incidence words up to the site's intrinsic
extent, then read the physical report tape starting at its actual address. -/
def birthReportBank (extent report : ℕ) (original physical : ℕ → Bool) (k : ℕ) : Bool :=
  if k < extent then original k else physical (report+(k-extent))

/-- Every real original work and incidence position is kept verbatim. -/
theorem birthReportBank_before {extent k : ℕ} (report : ℕ) (original physical : ℕ → Bool) (hk : k<extent) :
    birthReportBank extent report original physical k = original k := ite_eq_left hk

/-- Every true supplemental position reads its offset in the final physical report. -/
theorem birthReportBank_after (extent report : ℕ) (original physical : ℕ → Bool) (k : ℕ) :
    birthReportBank extent report original physical (extent+k) = physical (report+k) := by
  simp only [birthReportBank,not_lt_of_ge (Nat.le_add_right extent k),ite_false,Nat.add_sub_cancel_left]

end Packing.DeckGrid.WiredWitness

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- The native bottom grid uses decidable equality of its physical deck vertices. -/
noncomputable local instance overlaySeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ}
    (physicalBank : ℕ → Bool) (slot base : ℕ) (z : Fin copies → W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "fs" => W.nativeFactors position code sites edges ports c
local notation "pr" => W.seedBorn position code sites edges ports channels groups c
local notation "cap₀" => seedSiteCapacity n r q depth


variable {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (boxes : List (List Factor)) (original : ℕ → Bool)

private abbrev realCursor {l : ReportLayout} (out : ReportCell l) (before : List ReportBundle) :=
  out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum

/-- Construct the complete reported seed source from its actual original local
bank and the physical cell tape. The native birth test runs before the report
region and the report offsets are supplied by the cell's preceding bundles. -/
noncomputable def PassingSeedSource.ofBirth
    (sequence : out.bundles = before ++ W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank :: after)
    (tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false)
    (window : ∀ (i : Fin copies) (j : Fin (slab).stride), physicalBank (base+i.val*(slab).stride+j.val) = original (i.val*(slab).stride+j.val))
    (guesses : ∀ (i : Fin copies) (j : Fin (slab).guessed), original (i.val*(slab).stride+j.val) =
      ((guessedWords net₀ owner₀ c edges).symm (z i c)) j)
    (seen : ((pr copies).observe original).isSome = true)
    (valid : ∀ row ∈ reportRows base (slab).orig cap₀ copies (realCursor out before) fs, row.Valid boxes physicalBank) :
    W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l := by
  let site := pr copies
  let report := realCursor out before
  let bank := birthReportBank site.size report original physicalBank
  have localSite : site.Local := BottomGridBank.born_local net₀ owner₀ position packing₀ width₀ order lane₀
    (W.seedLane_aligned position) sites edges ports channels groups c
    (fun v => W.routedRules position (sidecarReport code) v.val) (3*cap₀) cap₀ copies
    (W.seed_stride_le position c) ((slab).reportFits)
  have hw : site.work = copies*(slab).stride := rfl
  have workBound (i : Fin copies) (j : Fin (slab).stride) : i.val*(slab).stride+j.val < site.size := by
    have h := Nat.add_lt_add_left j.isLt (i.val*(slab).stride)
    have next := Nat.mul_le_mul_right (slab).stride i.isLt
    rw [Nat.succ_mul] at next
    exact (h.trans_le (next.trans hw.symm.le)).trans_le (Nat.le_add_right site.work site.incoming)
  refine ⟨bank,site.size,boxes,out,before,after,sequence,tape,?_,?_,?_,?_,valid⟩
  · intro i j
    exact (window i j).trans (birthReportBank_before report original physicalBank (workBound i j)).symm
  · intro i j
    change birthReportBank site.size report original physicalBank (site.size+j.val*copies+i.val) =
      physicalBank (report+j.val*copies+i.val)
    simpa only [Nat.add_assoc] using birthReportBank_after site.size report original physicalBank (j.val*copies+i.val)
  · intro i j
    have within : j.val < (slab).stride := by
      have fit := (slab).fineFits
      have bound := j.isLt
      simp only [Slab.stride,Slab.orig,bottomStride]
      omega
    exact (birthReportBank_before report original physicalBank (workBound i ⟨j.val,within⟩)).trans (guesses i j)
  · have same : site.observe bank = site.observe original :=
      localSite _ _ fun j hj => birthReportBank_before report original physicalBank hj
    exact (congrArg Option.isSome same).trans seen

/-- Each original incidence suffix position in the spliced bank still gives the
true original read, even when the adjacent report has arbitrary Boolean values. -/
theorem birthReportBank_input (report : ℕ) (original physical : ℕ → Bool)
    (j : Fin (incoming wide₀ c)) :
    birthReportBank (pr copies).size report original physical (copies*(slab).stride+j.val) =
      original (copies*(slab).stride+j.val) :=
  birthReportBank_before report original physical (Nat.add_lt_add_left j.isLt _)

/-- Passing observations and row checks on the original local bank, before the
physical cell's report suffix is attached. -/
structure SeedBirthReceipt (copies base : ℕ) (layout : Slab) (birth : Site) (factors : List Factor)
    (bundle : ReportBundle) (physicalBank : ℕ → Bool) (guess : Fin copies → Fin layout.guessed → Bool)
    (l : ReportLayout) (original : ℕ → Bool) where
  /-- Actual local box rows on which the supplemental validity check runs. -/
  boxes : List (List Factor)
  /-- Physical cell report containing this original bundle. -/
  out : ReportCell l
  /-- Other bundles preceding this original bundle in the actual cell. -/
  before : List ReportBundle
  /-- Other bundles following this original bundle in the actual cell. -/
  after : List ReportBundle
  /-- The reported cell carries the exact source and both chronological neighbors. -/
  sequence : out.bundles = before ++ bundle :: after
  /-- All physically emitted suffix bits occupy their reported address. -/
  tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false
  /-- The source's actual work window is the offset-zero birth region for each copy. -/
  window : ∀ (i : Fin copies) (j : Fin layout.stride), physicalBank (base+i.val*layout.stride+j.val) = original (i.val*layout.stride+j.val)
  /-- The original guessed words encode the chosen hidden assignment. -/
  guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), original (i.val*layout.stride+j.val) =
    guess i j
  /-- The actual original birth observations pass. -/
  seen : (birth.observe original).isSome = true
  /-- All rebased marked operand rows agree with their checked physical box entries. -/
  rows : ∀ row ∈ reportRows base layout.orig layout.capReport copies
    (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum) factors,
    row.Valid boxes physicalBank

/-- The concrete physical checks for this named wired site, indexed by its
actual original work and incidence bank. -/
noncomputable abbrev CheckedBirthData (l : ReportLayout) (original : ℕ → Bool) :=
  SeedBirthReceipt copies base (slab) (pr copies) fs
    (W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank)
    physicalBank (fun i => (guessedWords net₀ owner₀ c edges).symm (z i c)) l original

namespace CheckedBirthData

variable {W position code sites edges ports channels groups c physicalBank slot base z original}
variable (data : W.CheckedBirthData position code sites edges ports channels groups c physicalBank slot base z l original)

/-- Append the actual physical report words to these already checked original
birth inputs and retain the observed physical row sequence. -/
noncomputable def passingSource : W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l :=
  PassingSeedSource.ofBirth W position code sites edges ports channels groups c physicalBank slot base z
    data.out data.before data.after data.boxes original data.sequence data.tape data.window data.guesses data.seen data.rows

/-- The source produced from the physical receipt preserves every original
typed incidence coordinate. -/
theorem passingSource_input (j : Fin (incoming wide₀ c)) :
    data.passingSource.birthBank (copies*(slab).stride+j.val) = original (copies*(slab).stride+j.val) :=
  birthReportBank_input W position code sites edges ports channels groups c (realCursor data.out data.before) original physicalBank j

end CheckedBirthData

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedSewnTagModels.lean
section

/-! # The actual signed private programs at the exterior-sewn grid

The old edge names occupy the first directory segment. Each new partner
interval uses its four-slot ordinal, and each grouped literal or pin lane
uses the team-major free-port order. The complete signed tags at each
retained host are read from its birth program on the restored old input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth
local notation "params" => fieldSewParams G axes gridDepth
local notation "state" q => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" q => Pack.layout (flattenPack T (EnrichedOuter.State.pack (state q)))
local notation "hosts" q => enrichedBlockHosts G axes gridDepth order position count M bottom installed q
local notation "sewn" q => enrichedSewnLayout G axes gridDepth order position count M bottom installed q

variable {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
variable (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)
variable (progs : Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout)

/-- The retained program on each actual sewn host. Its last stage uses the
native old-edge, new-wire and grouped free-port directories. -/
noncomputable def enrichedSewnPrograms : Site.Programs (sewn q) :=
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  SewnField.sewnPrograms (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    (FieldExport.mergedEdges params hp (state q).rows.edge) finProdFinEquiv.toEmbedding progs

variable {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance teamFinite {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

/-- For every local assignment of a sewn site, including assignments on cut
cables, the tagged entry has its true ordered observation fiber and scalar
counts at that site's unchanged birth predicate. -/
theorem enrichedSewnTagModels (z : Fin ((fan S)^T) → Hidden) (number : Gadget ↪ ℕ)
    (pred : (network q).Site → (ℕ → Bool) → Prop)
    (model : Site.Programs.TagModels (network q) (state q).rows.edge oldPort progs
      (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat.tags number pred) :
    Site.Programs.TagModels (sewn q) (FieldExport.mergedEdges params hp (state q).rows.edge)
      finProdFinEquiv.toEmbedding
      (enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q progs)
      (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z).tags
      number pred := by
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  exact SewnField.sewnTagModels (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    (FieldExport.mergedEdges params hp (state q).rows.edge) finProdFinEquiv.toEmbedding progs _ number pred model

/-- Each unary power position keeps its owner. At every independent local
assignment the old and sewn host read the same full entry and the same
selected powers, on the incidence vector reconstructed in native row order. -/
theorem enrichedSewn_hostReads (z : Fin ((fan S)^T) → Hidden) :
    let old := (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat
    let final := enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z
    let h := hosts q
    let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
    let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let edge := FieldExport.mergedEdges params hp (state q).rows.edge
    let read := SewnField.sewnRead (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
      (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
      edge finProdFinEquiv.toEmbedding
    final.words.site = old.words.site ∧ ∀ v wire port, ∃ oldWire oldInput,
      (∀ k, (read v k).elim false (inputWords (sewn q) edge finProdFinEquiv.toEmbedding v wire port) =
        inputWords (network q) (state q).rows.edge oldPort v oldWire oldInput k) ∧
      final.tags v wire port = old.tags v oldWire oldInput ∧
      final.words.selected v wire port = old.words.selected v oldWire oldInput := by
  intro old final h room lane edge read
  refine ⟨rfl,fun v wire port => ?_⟩
  obtain ⟨inputs,tags⟩ := SewnField.sewnRead_table (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    edge finProdFinEquiv.toEmbedding old.tags v wire port
  exact ⟨_,_,inputs,tags,rfl⟩

attribute [-instance] teamFinite
attribute [local instance] BorderVNP.Epoch.Round.portFintype

/-- From the birth programs on the original grid, the entire attained
history and the exterior sewing preserve their independently chosen work
at the real physical host of each leaf. -/
theorem terminalSewnTagModels (rows : ∀ j hj, (M j hj).F.SiteRows) {capacity : ℕ → ℕ}
    (ports : ∀ j, Port (fan S) (Fin tiles) j ↪ Fin (capacity j))
    (layout : ∀ j hj, (M j hj).FieldRows (rows j hj) (ports j) (ports (j+1)))
    (number : Gadget ↪ ℕ) (seedPrograms : Site.Programs bottom.val.pack.layout)
    (condition : Hidden → bottom.val.pack.layout.Site → (ℕ → Bool) → Prop)
    (seed : ∀ h, Site.Programs.TagModels bottom.val.pack.layout bottom.val.rows.edge (ports 0)
      seedPrograms (base h).tags number (condition h)) (z : Fin ((fan S)^T) → Hidden) :
    Site.Programs.TagModels (sewn q) (FieldExport.mergedEdges params hp (state q).rows.edge)
      finProdFinEquiv.toEmbedding
      (enrichedSewnPrograms G axes gridDepth order position count M bottom installed (Flat.portRows T (ports T)) hp q
        (M.terminalPrivatePrograms rows (number ∘ pos) bottom seedPrograms q))
      (@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _
        (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z))
      number (Site.Programs.carryPred (enrichedOuterHosts M bottom q).site (fun v => condition (z v.1) v.2)) := by
  apply enrichedSewnTagModels
  exact M.terminalPrivatePrograms_tagModels rows ports layout y hy pos number bottom seedPrograms base condition seed q z

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSignedModels.lean
section

/-! # The signed private program on the same frozen grid as the public compiler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Boundary.Good budget 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "M" => C.machine
local notation "rows" => C.privateSiteRows key seeds
local notation "oldPorts" => privatePorts S key
local notation "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => C.machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

/-- Every original verifier's private work range is present at its physical
host, with exactly the copy multiplicity and stride used to extract it. -/
theorem frozenSigned_birthWidth (j : Fin ((fan S)^T) × (Fin axes → Deck (d+2))) :
    (programs (host j)).birth.work = copies*(slabs j).stride := by
  exact congrArg Site.work (C.machine.terminalPrivatePrograms_birth rows (num ∘ pos) leaf baseProg q j.1 j.2)

/-- The private programs produced from this frozen public initializer model
the exact signed tag at every sewn site and every local input. The predicate
on the retained work bank is the tuple of original verifier choices decoded
from its own physical copy slots. -/
theorem frozenSigned_tagModels (z : BottomChoices slabs (fun _ => copies)) :
    Site.Programs.TagModels net (FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge)
      finProdFinEquiv.toEmbedding programs
      (@Tracked.tags _ _ _ (Port (fan S) (Fin copies × Unit) T) (PairedParameters k s) Gadget
        (Replay.batchFinite (fan S) (Fin copies × Unit) T) inferInstance _ _ (EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden z)))
      num (Site.Programs.carryPred host (birthPredicate slabs (fun _ => copies) z)) := by
  let cond := fun (h : Fin copies → W.Hidden position) c => W.seedBirthPredicate position code sites edges ports c h
  have seed (h : Fin copies → W.Hidden position) :
      Site.Programs.TagModels (leaf).val.pack.layout (leaf).val.rows.edge (oldPorts 0) baseProg (source h).tags num (cond h) := by
    let original := (Equiv.refl (Fin tiles)).toEmbedding
    have model := Boundary.wiredSeedStatePrograms_tagModels S W position code sites edges ports copies num h table words
    let outer := portFintype (k := fan S) (P := Fin tiles) (b := 0)
    exact @Site.Programs.TagModels.renumber _ _ _ _ outer _ _ _ (leaf).val.pack.layout
      (leaf).val.rows.edge original baseProg (source h).tags num (cond h) _ _ model _ (oldPorts 0) rfl
      (seedPortCount (D := D) d).symm (fun _ => rfl) (fun _ => rfl)
  have model := terminalSewnTagModels G₁ axes d order position count M leaf rfl hp q y hy pos source rows oldPorts
    (C.privateFieldRows key seeds) num baseProg cond seed (hidden z)
  intro v
  apply (model v).congrPred
  intro g
  constructor
  · intro h j hj
    exact (Boundary.seedBirthPredicate_bottomChoices W position code sites edges ports copies z j.1 j.2 _).mp
      (h ⟨j.1,j.2⟩ hj)
  · intro h j hj
    exact (Boundary.seedBirthPredicate_bottomChoices W position code sites edges ports copies z j.1 j.2 _).mpr
      (h (j.1,j.2) hj)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSewnGuards.lean
section

/-! # Private guard invariants on the physically initialized signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the routed grid's equality instance in the signed seed incidence directory. -/
noncomputable local instance guardFieldDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "degree" => Fintype.card (Direction axes)
local notation "K₀" => seedBoxCapacity n r axes d degree
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies table words

/-- The actual private verifier banks meet the guard hypotheses at every bottom
site in the selected machine's finite enumeration. -/
theorem wiredSeedStatePrograms_guards (U : ℕ) (v : (state₀).pack.layout.Site) :
    let src := wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words v
    src.birth.Local ∧ src.birth.RelativeBoxes ∧
      src.program.CompilerFields e (max (tableLimit e) (max 8 K₀)) U ∧ src.program.SignFree := by
  intro src
  have bottom := W.seedBorn_guard position tag siteID edgeID portID channels groups v copies
  exact ⟨bottom.1,bottom.2,
    W.seedBorn_compilerFields position tag siteID edgeID portID channels groups v e copies _ U
      ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)),
    W.seedBorn_signFree position tag siteID edgeID portID channels groups v copies⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

/-- Every field of the true stored-program compiler has its original relative
address and global scalar bounds after exterior sewing. The same scalar bound
can be used for all teams and all vertices of the public execution. -/
theorem signedSewn_compilerFields (U : ℕ) (fits : ∀ z, number z ≤ U)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index) (v : (enrichedSewnLayout real axes d order pos count C.machine leaf placed q).Site) :
    let L := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    L.program.CompilerFields e
      (max (tableLimit e) (max 8 (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))) U := by
  have initial := wiredSeedStatePrograms_guards S W pos tag sites edges ports copies table words U
  have bound := C.machine.historyPrivatePrograms_compilerFields dir number leaf src (le_max_left ..) fits
    (fun u => (initial u).2.2.1) T le_rfl q v
  exact SewnField.stage_compilerFields e _ _ _ _ _ bound

/-- At each genuine sewn vertex the native guard reads its finite bank with
the original relative box addresses. Copy/zero wiring preserves the positive
sign and the stored private width and row format. -/
theorem signedSewn_wellFormed (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    (v : (enrichedSewnLayout real axes d order pos count C.machine leaf placed q).Site) :
    let L := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    L.birth.Local ∧ L.program.Schema ∧ L.program.RelativeBoxes ∧ L.program.SignFree := by
  let U := Finset.univ.sup number
  have fits (z) : number z ≤ U := Finset.le_sup (Finset.mem_univ z)
  let site := C.machine.terminal_sewn_guard dir number leaf src q (le_max_left ..) fits
    (wiredSeedStatePrograms_guards S W pos tag sites edges ports copies table words U) v
  exact site _ _

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSewnMarkedWords.lean
section

/-! # Marked numeric operands in the signed private program arriving at each cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- Old numeric operands keep their values. Each added interval refers to
an address bounded by the new physical site's extent. -/
theorem sewnPrograms_marked (v : N.Site) (bound : ℕ) (old : (progs v).program.ScalarBound bound) :
    let pr := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
    pr.program.ScalarBound (max bound (max 1 pr.program.size)) := by
  let read := read₀ v ∘ Fin.cast (progs v).size
  exact stage_scalarBound (progs v).program old (intervals read) read (intervals_cover read)

end Packing.SewnField

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

/-- The marked coordinates of every actual staged descriptor are bounded by the
propagated bank mass and the local sewn extent. The original fields are those
of the same physical seed replayed by the fixed selected machine. -/
theorem signedSewn_markedWords (hm : 0 < m) (mass : ℕ) (seed : SiteCap (seedState S G d order pos copies table words).route (wiredSeedStatePrograms S W pos tag sites edges ports copies table words).bankFields true mass)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index) (v : ((packHistory leaf C.machine.epoch T).term q).val.pack.layout.Site) :
    let degree := Fintype.card (Direction axes)
    let cap₀ := seedBoxCapacity n r axes d degree
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let bound := max (max 2 (max copies cap₀)) (coeff*(S.publicProgramFactor^T*mass+1))
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    pr.program.ScalarBound (max bound (max 1 pr.program.size)) := by
  intro degree cap₀ coeff bound pr
  have start := (wiredSeedStatePrograms_bounds S W pos tag sites edges ports copies table words 0).2.2
  have old := C.terminalPrivatePrograms_localScalars_of_extent ids seeds number leaf src hm mass (max 2 (max copies cap₀))
    seed start q v
  let state := ((packHistory leaf C.machine.epoch T).term q).val
  let network := (flattenPack T state.pack).layout
  let h := enrichedBlockHosts real axes d order pos count C.machine leaf placed q
  let tiles := tileCount axes d
  let block := inputBlockWidth r n axes d
  let room := gridRoom real (show 0<tiles from Fintype.card_pos)
  let lane := groupedLane real tiles Fintype.card_pos ((fan S)^T) copies count
  exact SewnField.sewnPrograms_marked network lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) state.rows.edge lastPorts
    (FieldExport.mergedEdges (fieldSewParams real axes d) hp state.rows.edge) finProdFinEquiv.toEmbedding
    (C.machine.terminalPrivatePrograms dir number leaf src q) v bound old

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSewnRetainedBirths.lean
section

/-! # The original wired seed births retained by the selected sewn report program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open Packing.BottomReports Packing.CellAddresses Diagonal.ExternalSew.RowTrace

variable (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "net" => enrichedSewnLayout real axes d order pos count C.machine leaf placed q
local notation3 (prettyPrint := false) "st" => enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
  (C.machine.terminalPrivatePrograms dir number leaf src q)
local notation3 (prettyPrint := false) "chan" => (groupedGridRows G axes d order pos copies).edge
local notation3 (prettyPrint := false) "grp" => (Equiv.refl (Fin (tileCount axes d))).toEmbedding
local notation3 (prettyPrint := false) "original" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts C.machine leaf q).site)
variable {J : Type} (index : J ↪ Fin ((fan S)^T) × (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (cell : ((packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).term q).val.pack.layout.Site → ℕ)
    {ns₁ : ℕ} (siteID : ((packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).term q).val.pack.layout.Site ↪ Fin ns₁)
    (slot base : J → ℕ)
local notation3 (prettyPrint := false) "roster" => index.trans original
local notation3 (prettyPrint := false) "bodies" => fun j =>
  W.seedCoreBundle pos tag sites edges ports (index j).2 (slot j) (base j) copies

/-- Each row in the source roster is the retained actual verifier birth at
its selected sewn host. The supplied offset is its public site-base read
from the very same program bank. -/
theorem signedSewn_retainedBirths
    (address : ∀ j, base j=siteBase net cell (cell (roster j)) siteID (fun v => (st v).program.size) ⟨roster j,rfl⟩) :
    RetainedBirths net cell (fun v => (st v).program) siteID roster bodies := by
  intro j
  let target := st (roster j)
  let tile := (index j).2
  have saved : target.birth = (src tile).birth :=
    C.machine.terminalPrivatePrograms_birth dir number leaf src q (index j).1 tile
  let born := W.seedBorn pos tag sites edges ports chan grp tile copies
  have start : (src tile).birth = born := rfl
  have trueBirth := DeckGrid.WiredWitness.seedCoreBundle_birth (R:=R) (r:=r) (t:=t) (pins:=pins) (link:=link) (inner:=inner)
    (n:=n) (g:=g) (Edge:=Edge) (G:=G) (d:=len) (D:=D) (q:=axes) (depth:=d) (order:=order) (state:=key)
    W pos tag sites edges ports chan grp tile (slot j) (base j) copies
  refine ⟨address j,born,trueBirth,?_⟩
  exact ⟨(saved.trans start) ▸ target.retention⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkSignedSewnRoom.lean
section

/-! # Final address space of the signed sewn site programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited Inherited.WorkWords PhysicalEpochs CellAddresses
open BorderVNP.Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)

local notation "state" => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" => Pack.layout (flattenPack T (EnrichedOuter.State.pack state))
local notation "sewn" => enrichedSewnLayout G axes gridDepth order position count M bottom installed q
local notation "adapt" => enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q

/-- The signed adaptation stages the whole old program before the new cable and port bits. -/
theorem enrichedSewn_bank_size (old : Site.Programs network) (v : (sewn).Site) :
    (adapt old v).program.size = (old v).program.size + incoming sewn v := rfl

/-- The canonical wires, staged programs and supplied port bits in any region are
bounded by fifteen copies of the expanded records in the same pre-sewing region. -/
theorem enrichedSewn_region_capacity {C : Type} (old : Site.Programs network) (cell : (network).Site → C) (c : C) :
    guessedSize sewn cell c + siteSize sewn cell c (fun v => (adapt old v).program.size) + suppliedSize sewn cell c ≤
      15 * localRecords network true old.bankFields.prior old.bankFields.payload (fun v => cell v = c) := by
  let data : RecordData (state).pack.layout := ⟨old.bankFields.prior, old.bankFields.payload⟩
  let test := fun v => cell v = c
  have stage := staged_sewn_le sewn data.prior data.payload cell c (fun v => (old v).program.size)
  have retained := program_sizes_le network old test
  have grouped := enrichedSewn_records G axes gridDepth order position count M bottom installed hp.block hp.small q true data test
  change localRecords sewn true data.prior data.payload test ≤ 7 * localRecords network true data.prior data.payload test at grouped
  change testedWidth (fun v => (old v).program.size) test ≤ localRecords network true data.prior data.payload test at retained
  exact stage.trans ((Nat.add_le_add retained (Nat.mul_le_mul_left 2 grouped)).trans_eq (by ring))

variable (rows : ∀ j hj, (M j hj).F.SiteRows) (number : e.Entry → ℕ) (base : Site.Programs bottom.val.pack.layout)
local notation3 (prettyPrint := false) "prior" => M.terminalPrivatePrograms rows number bottom base q
local notation3 (prettyPrint := false) "result" => adapt prior

/-- Every coded terminal tile holds at most fifteen times the propagated bottom
budget, and this also bounds each adapted signed site's complete extent. -/
theorem enrichedSewn_address_capacity {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (B : ℕ) (baseCap : SiteCap bottom.val.route base.bankFields true B) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    let cap := 15 * (S.publicProgramFactor^T * B)
    (∀ c, guessedSize sewn cell c + siteSize sewn cell c (fun v => (result v).program.size) +
      suppliedSize sewn cell c ≤ cap) ∧ ∀ v, (result v).program.size ≤ cap := by
  intro cell cap
  have raw := M.terminalPrivatePrograms_bankCap rows number bottom base true B baseCap q
  have cellCap (c : C) : localRecords network true (prior).bankFields.prior (prior).bankFields.payload
      (fun v => cell v = c) ≤ S.publicProgramFactor^T * B := by
    have eq : (fun v : (network).Site => cell v = c) =
        (fun v => reduceMove (depth S start T) ((state).route.origin v) = code.symm c) := by
      funext v
      exact propext code.eq_symm_apply.symm
    have charge := congrArg (localRecords network true (prior).bankFields.prior (prior).bankFields.payload) eq
    exact charge.le.trans ((Nat.le_add_left _ 1).trans (raw (code.symm c)))
  have cells (c : C) := (enrichedSewn_region_capacity G axes gridDepth order position count M bottom installed oldPort hp q
    (prior) cell c).trans (Nat.mul_le_mul_left 15 (cellCap c))
  exact ⟨cells, fun v => (size_le_owner sewn cell (fun u => (result u).program.size) v).trans (cells (cell v))⟩

/-- At a word width accommodating the propagated bound, every signed bank and
every individual staging extent has a representable address. -/
theorem enrichedSewn_address_room {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (B w₀ : ℕ) (baseCap : SiteCap bottom.val.route base.bankFields true B)
    (fits : 15 * (S.publicProgramFactor^T * B) < 2^w₀) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    (∀ c, guessedSize sewn cell c + siteSize sewn cell c (fun v => (result v).program.size) +
      suppliedSize sewn cell c < 2^w₀) ∧ ∀ v, (result v).program.size < 2^w₀ := by
  intro cell
  have cap := enrichedSewn_address_capacity G axes gridDepth order position count M bottom installed oldPort hp q
    rows number base code B baseCap
  exact ⟨fun c => (cap.1 c).trans_lt fits, fun v => (cap.2 v).trans_lt fits⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSewnProgramLoad.lean
section

/-! # The private sorted cell load on the selected signed exterior wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited Inherited.WorkWords PhysicalEpochs CellAddresses
open BorderVNP.Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)

local notation "state" => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" => Pack.layout (flattenPack T (EnrichedOuter.State.pack state))
local notation "sewn" => enrichedSewnLayout G axes gridDepth order position count M bottom installed q
local notation "adapt" => enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q

local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth

/-- All immutable row words, guard nodes, factor visits, private work and the
new sewn incidences in this region fit in a fixed multiple of the original
pre-sew region. The fixed multiple includes the new interval guards. -/
theorem enrichedSewn_programLoad (short : block ≤ link) (old : Site.Programs network)
    (test : (network).Site → Prop) :
    let pr := adapt old
    localRecords sewn true pr.fullFields.prior pr.fullFields.payload test ≤
      1042*localRecords network true old.fullFields.prior old.fullFields.payload test := by
  intro pr
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  let data : RecordData (state).pack.layout := ⟨old.fullFields.prior,old.fullFields.payload⟩
  have stage := SewnField.sewnPrograms_region network lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state).rows.edge oldPort
    (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp (state).rows.edge) finProdFinEquiv.toEmbedding old test
  have geom := enrichedSewn_records G axes gridDepth order position count M bottom installed hp.block short q true data test
  have inc := region_amount_le network old.fullFields.prior old.fullFields.payload (incoming network)
    (fun v => wireCapacity_le network id v _ _) test
  change localRecords sewn true pr.fullFields.prior pr.fullFields.payload test ≤
    localRecords sewn true old.fullFields.prior old.fullFields.payload test+1035*testedWidth (incoming network) test at stage
  change localRecords sewn true old.fullFields.prior old.fullFields.payload test ≤
    7*localRecords network true old.fullFields.prior old.fullFields.payload test at geom
  exact stage.trans ((Nat.add_le_add geom (Nat.mul_le_mul_left 1035 inc)).trans_eq (by ring))

/-- Both pre- and post-expansion local quantities of the selected cell are
charged against the same propagated mass as the actual signed seed. -/
theorem enrichedSewn_programTile {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ) (base : Site.Programs bottom.val.pack.layout)
    (B : ℕ) (cap : SiteCap bottom.val.route base.fullFields true B) (short : block ≤ link)
    (c : C) (ex : Bool) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    let pr := adapt (M.terminalPrivatePrograms rows number bottom base q)
    localRecords sewn ex pr.fullFields.prior pr.fullFields.payload (fun v => cell v=c) ≤
      1042*(S.publicProgramFactor^T*B) := by
  intro cell pr
  let old := M.terminalPrivatePrograms rows number bottom base q
  have before := M.terminalPrivatePrograms_fullCap rows number bottom base true B cap q
  have tile : localRecords network true old.fullFields.prior old.fullFields.payload (fun v => cell v=c) ≤
      S.publicProgramFactor^T*B := by
    have eq : (fun v : (network).Site => cell v=c) = fun v => reduceMove (depth S start T) ((state).route.origin v)=code.symm c := by
      funext v
      exact propext code.eq_symm_apply.symm
    rw [eq]
    exact (Nat.le_add_left _ 1).trans (before (code.symm c))
  exact (localRecords_le_true sewn ex pr.fullFields.prior pr.fullFields.payload _).trans
    ((enrichedSewn_programLoad G axes gridDepth order position count M bottom installed oldPort hp q short old _).trans
      (Nat.mul_le_mul_left 1042 tile))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSewnSourceNumbers.lean
section

/-! # Compiled signed cell loads and marked operand bounds on one concrete seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open InheritedBank

/-- Use the original verifier's own two site accounts. The same installed
program supplies both load bounds, and one global numeric limit bounds every
marked operand without charging an unoccupied private interval. -/
theorem signedSewn_sourceNumbers (hm : 0 < m) (dB : ℕ) (q : (packHistory
    (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    {Cells : Type} (cellID : (Cube D → Deck (depth S (d+1) T+1)) ≃ Cells)
    (short : inputBlockWidth r n axes d ≤ link) :
    let degree := Fintype.card (Direction axes)
    let cap₀ := seedBoxCapacity n r axes d degree
    let mass := baseMass degree cap₀ (seedChannelWidth n r axes d) copies dB
    let L := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := max (max 2 (max copies cap₀)) (max (coeff*(L+1)) (max 1 (15*L)))
    let state := ((packHistory leaf C.machine.epoch T).term q).val
    let cell := fun v => cellID (reduceMove (depth S (d+1) T) (state.route.origin v))
    let N := enrichedSewnLayout real axes d order pos count C.machine leaf placed q
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q)
    (∀ c ex, localRecords N ex pr.fullFields.prior pr.fullFields.payload (fun v => cell v=c) ≤ 1042*L) ∧
      (∀ v, (pr v).program.ScalarBound Z) := by
  intro degree cap₀ mass L coeff Z state cell N pr
  have full := (wiredSeedStatePrograms_bounds S W pos tag sites edges ports copies table words dB).2.1
  have bank : SiteCap (leaf).val.route (src).bankFields true mass := by
    intro tile
    have cap' := bankRecords_le (leaf).val.pack.layout src (src).fullFields true
      (fun v => ⟨(src v).program.publicNodes_le_staticNodes,le_rfl⟩)
      (fun v => reduceMove (depth S (d+1) 0) ((leaf).val.route.origin v) = tile)
    exact (Nat.add_le_add_left cap' 1).trans (full tile)
  constructor
  · exact enrichedSewn_programTile real axes d order pos count C.machine leaf placed lastPorts hp q cellID
      dir number src mass full short
  · have sizes := enrichedSewn_address_capacity real axes d order pos count C.machine leaf placed lastPorts hp q
      dir number src cellID mass bank
    intro v tagWord inSet
    have num := signedSewn_markedWords W pos tag sites edges ports table C words good seeds ids number real count hp placed
      hm mass bank q v tagWord inSet
    have size : (pr v).program.size ≤ 15*L := sizes.2 v
    change tagWord.2 ≤ max (max (max 2 (max copies cap₀)) (coeff*(L+1))) (max 1 (pr v).program.size) at num
    change tagWord.2 ≤ max (max 2 (max copies cap₀)) (max (coeff*(L+1)) (max 1 (15*L)))
    omega

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReportSiteRoom.lean
section

/-! # Absolute word range for the original report on a selected signed terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Boundary.Good budget 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "M" => C.machine
local notation "rows" => C.privateSiteRows key seeds
local notation "oldPorts" => privatePorts S key
local notation "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => C.machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open CellAddresses BottomReports DiagonalTallyCellReports

local notation "innerCap₀" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap₀" => BottomGridBank.bodyBudget innerCap₀
local notation "groups₀" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "chan₀" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "sizes" => fun v : (net).Site => (programs v).program.size

set_option maxHeartbeats 2400000 in
/-- At the actual terminal host the private report fits even after translation
to its final word address. The one-copy slab is paid by this host's real
retained program, and the physical site allocation pays its absolute end. -/
theorem frozenSigned_reportSiteRoom {cells hw factor : ℕ} (cell : (net).Site → Fin cells)
    (addressFit : ∀ c, guessedSize net cell c+siteSize net cell c sizes+suppliedSize net cell c < 2^hw)
    (copyPos : 0<copies) (rep : (k+1+s+2)^24 ≤ r) (headerFactor : 8 ≤ factor) (small : innerCap₀ ≤ k+1)
    (bounded : ∀ z, code z < Fintype.card (PairedParameters k s))
    (j : Fin ((fan S)^T*tiles)) (slot : ℕ) (bank : ℕ → Bool) (layout : ReportLayout)
    (headerWidth : layout.fieldWidth=factor*logWidth r (k+1)) (bodyWidth : layout.bodyCap=bodyCap₀) :
    let idx := finProdFinEquiv.symm j
    let c := order idx.2
    let v := host (idx.1,c)
    let base := siteBase net cell (cell v) (lastState).rows.site sizes ⟨v,rfl⟩
    (W.seedUseBundle position code sites edges ports chan₀ groups₀ c slot base copies bank).SiteRoom layout hw
      (seedDescriptionWidth (k+1) r axes d (factor*logWidth r (k+1)) bodyCap₀) := by
  intro idx c v base
  let b := W.seedUseBundle position code sites edges ports chan₀ groups₀ c slot base copies bank
  have hr : 1 ≤ r := (Nat.one_le_pow 24 _ (by omega)).trans rep
  have hcard := seed_states_le (k+1) s r rep
  have hg : Fintype.card (Fin (k+1) × Bool)+s+1 ≤ r := by
    simpa only [ParseTable.State,Fintype.card_fin] using hcard
  refine W.seedLiteralReport_siteRoom position code sites edges ports copies j b layout hr hg headerFactor small
    bounded headerWidth bodyWidth rfl rfl le_rfl rfl ?_
  have hw₀ := frozenSigned_birthWidth p fit W position code sites edges ports table C words good seeds free count
    pos num hp q (idx.1,c)
  let slab := W.seedSlab position code sites edges ports c
  have bankSize : copies*slab.stride ≤ sizes v := by
    change copies*slab.stride ≤ (programs v).program.size
    exact hw₀.ge.trans ((programs v).retention.work_le.trans (Nat.le_add_right _ _))
  have span : slab.stride ≤ sizes v := (Nat.le_mul_of_pos_left _ copyPos).trans bankSize
  have endAddr := siteBase_fits net cell (cell v) (lastState).rows.site sizes ⟨v,rfl⟩
  have limit := addressFit (cell v)
  change base+slab.stride < 2^hw
  exact ((Nat.add_le_add_left span base).trans endAddr).trans_lt ((Nat.le_add_right _ _).trans_lt limit)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
