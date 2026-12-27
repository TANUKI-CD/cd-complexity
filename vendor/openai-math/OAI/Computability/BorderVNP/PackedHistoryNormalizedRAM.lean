-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.ShortenPublicEndpointDense
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedGridWidthBudget
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint

-- OAI/Computability/BorderVNP/DiagonalExternalSewEnrichedLayout.lean
section

/-! # Exterior cable layout on the histories returned by the enriched site machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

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

/-- The original grid block hosts on the actual routed terminal of this
enriched histogram, before connecting the shared exterior wires. -/
noncomputable def enrichedBlockHosts (q : (packHistory bottom M.epoch T).Index) :=
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  GridHosts.blockHosts G axes gridDepth order position ((fan S)^T) copies count L retained

/-- The sewn physical layout with one grouped word per team and initial tile,
and one cable for each paired interval of its original partner fields. -/
noncomputable abbrev enrichedSewnLayout (q : (packHistory bottom M.epoch T).Index) :
    Network D (FreeBlock R (GridHosts.tileCount axes gridDepth)) (fun _ => GridHosts.inputBlockWidth r n axes gridDepth) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  h.bundle.freeGroups h.groupOwner

/-- The grouped literal and pin word for a team is delivered to the
final routed tile of the corresponding original grid host. -/
theorem enrichedSewn_freeTile (q : (packHistory bottom M.epoch T).Index)
    (a : FreeBlock R (GridHosts.tileCount axes gridDepth)) :
    let state := ((packHistory bottom M.epoch T).term q).val
    reduceMove (depth S start T) (state.route.origin
      ((enrichedSewnLayout G axes gridDepth order position count M bottom installed q).attach a)) =
      enrichedOriginTile M bottom q (GridHosts.teamBlocks ((fan S)^T) copies count a.1).1
        (bottom.val.pack.layout.attach a.2) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  let L := (flattenPack T state.pack).layout
  have owner := GridHosts.groupOwner_eq G axes gridDepth order position ((fan S)^T) copies count L retained a
  exact (congrArg (fun v => reduceMove (depth S start T) (state.route.origin v)) owner).trans
    (enrichedOriginTile_attach M bottom q _ a.2).symm

/-- The additional cable width across any terminal cell partition is paid
for by the original exterior incidence budget. -/
theorem enrichedSewn_intercell {Cell : Type*} (q : (packHistory bottom M.epoch T).Index)
    (cell : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    intercellWidth (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ≤
      intercellWidth (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout cell + (R+1)*X₀ := by
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  exact GridHosts.grouped_intercell_increment G axes gridDepth order position ((fan S)^T) copies count _ retained
    cell X₀ exterior

/-- Record counts on the actual final hosts pay for all the new physical
exterior endpoints and grouped free words in either counting mode. -/
theorem enrichedSewn_records (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link)
    (q : (packHistory bottom M.epoch T).Index) (expanded : Bool)
    (fields : Epoch.Round.RecordData ((packHistory bottom M.epoch T).term q).val.pack.layout)
    (test : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → Prop) :
    localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed q)
      expanded fields.prior fields.payload test ≤
      (if expanded then 7 else 5*copies) *
        localRecords (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
          expanded fields.prior fields.payload test := by
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  exact GridHosts.grouped_records G axes gridDepth order position ((fan S)^T) copies count _ retained
    hg small expanded fields.prior fields.payload test

/-- Every final routed tile pays for its actual post-sew records from the
initial cap, with the measured schedule factor at each complete epoch. -/
theorem enrichedSewn_historyRecords (base : RecordData bottom.val.pack.layout) (expanded : Bool) (B : ℕ)
    (hbase : SiteCap bottom.val.route base expanded B) (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link) (q : (packHistory bottom M.epoch T).Index)
    (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let fields := M.historyFields bottom base T q
    localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed q)
      expanded fields.prior fields.payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile) ≤
        (if expanded then 7 else 5*copies)*(S.recordFactor^T*B) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let fields := M.historyFields bottom base T q
  let test (v : state.pack.layout.Site) := reduceMove (depth S start T) (state.route.origin v) = tile
  have sew := enrichedSewn_records G axes gridDepth order position count M bottom installed hg small q expanded fields test
  have flat := SiteRoutes.flatten_records state.pack expanded fields.prior fields.payload test
  have cap := M.historyFields_bound bottom base expanded B hbase T q tile
  change 1+localRecords state.pack.layout expanded fields.prior fields.payload test ≤ S.recordFactor^T*B at cap
  exact sew.trans (Nat.mul_le_mul_left _ (flat.le.trans ((Nat.le_add_left _ 1).trans cap)))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewEnrichedSum.lean
section

/-! # Exterior sewing on the histories returned by the enriched site machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical BorderVNP.Epoch.Cube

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
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

/-- The actual tagged terminal after pairing the partner-field intervals at
their retained hosts and grouping the free literal and pin fields. -/
noncomputable def enrichedSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :=
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos)
    (FineView.tracked L lane (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat)

omit [Fintype Hidden] in
/-- The partner-wire intervals and grouped free words feed the original
local table at the same retained vertex. Its scalar occurrences therefore
use the payload already charged to that vertex before sewing. -/
theorem enrichedSewn_payloadBound (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden)
    (payload : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site → ℕ)
    (bound : PayloadBound (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat.tags payload) :
    PayloadBound (enrichedSewnTerm G axes gridDepth order position count M bottom installed
      y hy pos base hg q z).tags payload := by
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  have preserve (tag : Tracked (Port (fan S) Team T) Param Gadget exp L)
      (ht : PayloadBound tag.tags payload) :
      PayloadBound (h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane tag)).tags payload :=
    fun v _ _ g => ht v _ _ g
  exact preserve _ bound

/-- Literal, pin and shared wire bits at the actual original grid lanes. -/
noncomputable def enrichedGridInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- An original processor sees its own ordered public bits at its copy's
actual lane in the bottom grouped word. -/
theorem enrichedGridInputs_read (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (i : Fin ((fan S)^T)) (c : Fin copies) (v : Fin r × Fin (Prewire.publicWidth G)) :
    let N := GridHosts.tileCount axes gridDepth
    let g := GridHosts.inputBlockWidth r n axes gridDepth
    let lane := Network.repeatLane (fun _ : Fin N => g) (GridHosts.wiredLane G N Fintype.card_pos) copies (c,v)
    enrichedGridInputs G axes gridDepth count pin ext (i,lane.1) lane.2 =
      Prewire.publicBits G ((GridHosts.teamBlocks ((fan S)^T) copies count).symm (i,c)) pin ext v :=
  GridHosts.grouped_publicBits G Fintype.card_pos ((fan S)^T) copies count pin ext i c v

set_option maxHeartbeats 2000000 in
/-- Summing the post-sew terms of the complete enriched program computes
the common exterior-wire sum, retaining its actual public branch enumeration
and independent private choices on all original copies. -/
theorem sum_enriched_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((fan S)^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => enrichedGridInputs G axes gridDepth count pin ext (i,p))) =
      ∑ q : (packHistory bottom M.epoch T).Index, ∑ z : Fin ((fan S)^T) → Hidden,
        ((enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).valued values).tensor bank := by
  let H := packHistory bottom M.epoch T
  let input := enrichedGridInputs G axes gridDepth count pin
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base
  let term (q : H.Index) (z : Fin ((fan S)^T) → Hidden) (ext : Exterior R r link → Bool) :=
    ((tag q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z, term q z ext :=
      Finset.sum_congr rfl fun ext _ => EnrichedOuterReplay.terminal_sum M y hy pos bottom base values lookup (input ext)
    _ = ∑ q : H.Index, ∑ z, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
      let L := (flattenPack T (H.term q).val.pack).layout
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L _ (tag q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedTape.lean
section

/-! # The wired polynomial row on the histories of the physical bit-frame machine -/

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
noncomputable local instance batchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

/-- Original routed box table on the actual initial state, chosen before
the input program's private literal values are installed. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.val.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The physical sewn layout on this particular public computation history.
It retains the actual cable-row ordering and saved frame data. -/
noncomputable abbrev network (q : (packHistory bottom M.epoch T).Index) :=
  enrichedSewnLayout (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed q

/-- All true private parameters, unary uses and gadget positions read on
the public state's actual sewn network. -/
noncomputable def tags (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    Tracked (Port (EnrichedOuter.fan S) (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network p fit position free count M bottom installed q) :=
  enrichedSewnTerm (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos (base p fit W position bottom installed) hg q z

/-- The full sum over the compiler's enriched histories, including every
field assignment and both copies of the original private cable coordinates. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) pin z) :
    substituted E k s (SewnTape.wiring p fit free pins).slot pin = ∑ q : (packHistory bottom M.epoch T).Index,
      ∑ z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position,
        ((tags p fit W position free count M bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_groups count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_enriched_sewn (SewnTape.wiring p fit free pins)
    axes gridDepth order position count M bottom installed y hy pos (base p fit W position bottom installed)
    values lookup hg pin bank delivered))
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro ext _
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNumberedEnrichedTape.lean
section

/-! # Numbered formal row on the actual public bit-frame execution -/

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
noncomputable local instance numberedBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The public rows retain their actual per-branch sparse names and saved bits. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (SewnTape.teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (SewnTape.wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (SewnTape.teamNumber _ T copies R count) (SewnTape.wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq p fit W position free count M bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedAssignedBounds.lean
section

/-! # Real parameter and scalar counts on the public program's own assigned paths -/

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
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance payloadBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- On the original wired parse network every hidden fine assignment has zero
scalar occurrences. Subdivision, the selected sorted stages, their saved
public records and exterior sewing preserve the true expanded payload bound. -/
theorem tags_payload (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    PayloadBound (tags p fit W position free count M bottom installed y hy pos hg q z).tags
      (M.historyFields bottom fields T q).payload := by
  let seed := base (Gadget := Gadget) p fit W position bottom installed
  have leaf : ∀ z, PayloadBound (seed z).tags fields.payload := by
    intro leaf v zz x g
    have hz := Tracked.cast_no_gadgets (W.bundle (Gadget := Gadget) position copies leaf) installed.symm
      (W.bundle_no_gadgets (Gadget := Gadget) position leaf) v zz x
    change (counters (((W.bundle (Gadget := Gadget) position copies leaf).castLayout installed.symm).tags v zz x)).2 g ≤ _
    rw [hz]
    exact Nat.zero_le _
  exact enrichedSewn_payloadBound (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom
    installed y hy pos seed hg q z (M.historyFields bottom fields T q).payload
    (EnrichedOuterReplay.terminal_payloadBound M y hy pos bottom seed fields leaf q z)

/-- Exact numerical certificate for the scalar coordinates of a numbered
path in (11.2), on the evaluator's own physical profile and packed cube. -/
theorem assigned_counts_bound (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (g : Gadget) :
    (∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u).counts t g) ≤
      (∑ v, (M.historyFields bottom fields T u.1).payload v) +
        Fintype.card (Packet cn cd (packet u.1).blocks × Vertex (cn+1)) :=
  Assigned.numbered_counts_le (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) (fun q => (M.historyFields bottom fields T q).payload)
    (tags_payload p fit W position free count M bottom installed y hy pos hg fields) i u g

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedPacketGeometry.lean
section

/-! # The sewn packet geometry precedes the literal tails of its actual wiring -/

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

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 6000 in
/-- The packet placement and all retained row coordinates depend only on the
fixed tape dimensions. Every later literal array uses that same sewn network. -/
theorem network_prewired (q : (packHistory bottom M.epoch T).Index) :
    network (pins:=pins) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width)
      (axes:=axes) (gridDepth:=gridDepth) p fit position free count M bottom installed q =
      enrichedSewnLayout (tapeTemplate (R:=R) (r:=r) (regs:=regs) (w:=rw) (e:=ec) (width:=width)
        (k:=k) (a:=a) (link:=link) p fit pins) axes gridDepth order position count M bottom installed q := rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedNativeRows.lean
section

/-! # True native subtotal columns of each fully assigned enriched history -/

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
noncomputable local instance nativeRowBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))


open BorderVNP.Cube.Physical ParseTable
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

variable {U : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U) (i : Pin)
    (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)

/-- Subtotals emitted by the current owner of each packed site and packet
vertex, with the grammar and dense scalar IDs used by the actual reader. -/
noncomputable def nativeRow :=
  Assigned.nativeRow (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Original batch-indexed term, with its scalar columns numbered by the
same dense table directory the packet lookup uses. -/
noncomputable abbrev nativeTally :=
  (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).numberScalars scalar

/-- Exact identity on the original use bits and true lookup multiplicities. -/
theorem nativePathTally_eq :
    Assigned.nativePathTally (network p fit position free count M bottom installed) packet
      (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
      (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v =
    nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v :=
  Assigned.nativeTally_eq (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Summing all current physical owners recovers the numbered columns of
the true fully assigned term (11.2). -/
theorem sum_nativeRow (j : Fin (Branch.pairedTableParameters (k+1) s + U)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v) t j :=
  Assigned.nativeRow_sum (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v j

/-- The present physical owners' contributions to an original grammar
parameter sum to that parameter's true formal exponent. -/
theorem sum_native_parameter (j : Fin (Branch.pairedTableParameters (k+1) s)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t
      (Fin.castAdd U j)) =
    (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents j :=
  (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v
    (Fin.castAdd U j)).trans (DiagonalTallyRAM.tallyRow_parameter _ j)

/-- The scalar's total count includes every genuine use in a cell or a cube
packet, in the dense native position of the original scalar. -/
theorem sum_native_scalar (g : Gadget) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t
      (Fin.natAdd (Branch.pairedTableParameters (k+1) s) (scalar g))) =
    ∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).counts t g := by
  refine (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v _).trans
    ((DiagonalTallyRAM.tallyRow_gadget _ (scalar g)).trans ?_)
  simp only [nativeTally,Tally.numberScalars,Equiv.symm_apply_apply]

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedSiteWiring.lean
section

/-! # The true processor literal used by the enriched parse network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP

variable {pc reg operands routines R r w a : ℕ}

/-- The original literal field after the two compact cut lengths. It contains
the startup row's actual address, sorter block size, program-specific registers,
public operands, packet advice and all remaining literal bits. -/
def SiteData.enrichedFree (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (n ec link : ℕ) :
    Fin (R+1) → Fin r → Fin (setupWidth (w+1) n+(prefixCapacity r operands reg w n+1+a)) → Bool :=
  fun u j => entryTail (w+1) n
    (j.val*entryStride physical (w+1) n (prefixCapacity r operands reg w n+1+a) R link)
    (2^ec) (data.siteBits P n ec u j)

/-- The native RAM's sorter and the enriched private verifier use identical
wiring with these tails, for every packet placement and every later pin. -/
theorem wiringWith_enriched (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (k pins link ec : ℕ)
    (fit : fitsWith physical reg operands r w a R link (k+1) ec) :
    wiringWith physical P data pins link (k+1) ec fit =
      Diagonal.CellEntries.SewnTape.wiring (regs := reg) (w := w) (ec := ec) (width := w+1)
        physical fit (data.enrichedFree physical P (k+1) ec link) pins := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTimedSiteColumns.lean
section

/-! # All live reader columns on the single sewn startup and its real clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {common : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch common} [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
variable {R r mult tally w pins e m g : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (reader : ChosenReader chart (R+1) r mult tally w pins)
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pins
local notation "l" => link ξ (R+1) (k+1)
local notation "a" => freeWidth physical α 32 64 r w (k+1)
local notation "off" => adviceOffsetWith physical r 32 64 w (k+1)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r (k+1) R w e)
variable (L : Routing.WireLayout (R+1) r (link ξ (R+1) (k+1)))
local notation "arena" => reader.startupArenaWith (n:=(k+1)) (reg:=64) physical a l L.header
variable (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)


open CellEntries ResiduePins ResidueIndex ResidueBox

local notation "pdim" => pairedTableParameters (k+1) s
local notation3 (prettyPrint := false) "live" j => (boxPinCodec pdim reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros lib ((k+1)^25+1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- Split every reader column into its unit and positive branches on the very
same installed field packet. The real boot fits its native cutoffs, and every
exterior rejected by a team header check has zero joint positive contribution.
The remaining-index expression uses exactly the sewn parse tape. -/
theorem ChosenReader.jointSiteColumns (modes : AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack)
    (ready : AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack)
    (rejects : AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := SewnTape.wiring (k:=k) (regs:=64) (w:=w) (ec:=e) (width:=w+1) physical geo.fits
      (T.enrichedFree physical P (k+1) e l) indexWidth
    let args := fun u => (arena).unitAddresses off (pack u)
    (∀ u, let ad := args u
      ad.Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget ad.advice.count w (G.transferFrame u ad.header ad.dst)
        (G.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r),
      signedContraction G.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior G args (live j) w ext →
        (∏ u, positiveMaskedNativeValue G eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  intro S T G args
  have ok := reader.sewn_startup_checks eval lib mark geo L valuation entry totals extension D boot geom bootBits
    geomBits strings ready rejects extra regs advice free
  refine ⟨ok.1,fun j => ⟨?_,ok.2 (live j)⟩⟩
  exact reader.sewn_startup_modes eval lib mark geo L valuation entry totals extension D boot geom bootBits geomBits
    strings modes extra regs advice free (live j)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedScheduleRanges.lean
section

/-! # Public ranges for the actual selected combining stages

The starting rectangle belongs to the repeated bottom grid, whose repetition
increases widths. Every subdivision and all copies at each combining node
then determine the successor rectangle. The fixed source path gives the
literal number of seeds at every stage, including both the absolute tile
address and the relative bin. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Largest number of relative bins in the fixed source path. -/
noncomputable def bins := Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin

/-- Subdivision capacity for a route at the site's prescribed move budget. -/
noncomputable def interiors := ⌈S.budget/S.radius⌉₊

/-- The depth on the scheduled path just before stage number j. -/
noncomputable def stageLevel (start t j : ℕ) :=
  let word := fun i => (S.source.pattern i).word
  Adaptive.Levels.level word (terminalDepth word S.last start t) S.last j

/-- Number of rows in the full seed-by-bin directory at a combining stage. -/
noncomputable def seedCount (start t j : ℕ) : ℕ :=
  if h : j<S.rounds then Fintype.card (Cube D → Deck (stageLevel S start t (j+1)+1)) *
    Fintype.card (S.source.pattern ⟨j,h⟩).bins.Bin else 0

/-- Initial reserved sites and cables of the repeated public grid. -/
noncomputable def bottom (start : ℕ) := gridShape (CoverScale.sites (Cube D) start)
  (Fintype.card (DeckGrid.Direction (Fintype.card (Cube D))))

/-- The exact geometry rectangle of one child at a public combining node. -/
noncomputable def before (start t j : ℕ) :=
  let seeds := seedCount S start
  let incoming := epochRows e S.fanIn S.rounds (interiors S) seeds (bottom (D := D) start) t
  combineRows e S.fanIn (seeds t) (incoming.subdivide (interiors S)) j

/-- The next public rectangle follows the literal template allocation. -/
theorem before_next (start t j : ℕ) : before S start t (j+1) =
    ((before S start t j).parallel S.fanIn).sew e (seedCount S start t j) := rfl

/-- The actual relative bin cardinal at every tile fits the fixed source maximum. -/
theorem seeds_le (start : ℕ) (levels : ∀ (t : ℕ) (j : Fin S.rounds), stageLevel S start t (j.val+1)+1 ≤ start+1)
    (t j : ℕ) : seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S := by
  by_cases h : j<S.rounds
  · simp only [seedCount,dite_eq_left h]
    exact Nat.mul_le_mul (tiles_mono (Cube D) (levels t ⟨j,h⟩)) (Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ (⟨j,h⟩ : Fin S.rounds)))
  · simp [seedCount,h]

/-- All padded identifiers and words needed by a selected kernel at its
actual scheduled rectangle, with one processor word for both pointers and scores. -/
structure Ranges (r n start t : ℕ) (j : Fin S.rounds) (den cut : ℕ) : Prop where
  /-- Admissible auxiliary depth and selector cutoff. -/
  depth : ∃ d : ℕ, 1≤d ∧ stageLevel S start t (j.val+1)+1 = d+2*(S.source.pattern j).word ∧
    (S.source.pattern j).floor ≤ stageLevel S start t (j.val+1) ∧ cut ≤ stageLevel S start t j.val+1
  /-- The incoming level is exactly two prepared word lengths above the output level. -/
  step : stageLevel S start t j.val = stageLevel S start t (j.val+1)+2*(S.source.pattern j).word
  /-- Score denominators, counts, site rows, seed rows and the two successor name spaces fit. -/
  words :
    let vol := CoverScale.sites (Cube D) (stageLevel S start t (j.val+1))
    let sub := (before S start t j).parallel S.fanIn
    let next := before S start t (j.val+1)
    let W := (2*n*r)^2
    let w := 60*logWidth r n
    let T := 2^w
    den<T ∧ S.fanIn*W<T ∧ packRunWidth vol den S.fanIn W ≤ w ∧
      sub.sites ≤ T ∧ sub.edges ≤ T ∧ seedCount S start t j ≤ T ∧ next.sites ≤ T ∧ next.edges ≤ T ∧
      Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(S.fanIn*W)+1) ≤ w ∧
      w ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ 63*logWidth r n
  /-- The tile rectangle at this stage is a quotient of the original one. -/
  tiles : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ CoverScale.sites (Cube D) start

/-- The complete selector range holds at every internal node of every epoch
for all sufficiently large lengths, uniformly over the processor count. -/
theorem eventually_ranges {a x : ℕ} (s : EpochScales S a x) (den cut : Fin S.rounds → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      (∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S) ∧
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds, Ranges S r n start t j (den j) (cut j) := by
  let word := fun i => (S.source.pattern i).word
  let lim := Finset.univ.sup fun i => cut i + (S.source.pattern i).floor + 2*word i + 2
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cover := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have cover' : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cover
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have stages := eventually_schedule_levels word S.last (Cube D) lim ht.le cover' small
  have rowRate := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  let A : ℝ := dirs+3
  have rowNames := eventually_row_names e S.positiveFanIn S.rounds (interiors S) (bins S)
    s.alpha_small ht.le rowRate A
  have large := ((tendsto_rpow_atTop (show 0 < (9/10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites (Cube D) 1 : ℝ)
  filter_upwards [stages,rowNames,large,eventually_ge_atTop 1,
    eventually_ge_atTop (Finset.univ.sup den),eventually_ge_atTop (bins S),
    eventually_ge_atTop (DirectoryCircuit.widthMultiplier e),eventually_ge_atTop S.fanIn,
    eventually_ge_atTop (sewFactor e (bins S))] with n stage rows base hn hden hbins hmul hk hsew
  intro r hr start
  let V := CoverScale.sites (Cube D) start
  obtain ⟨shallow,depth⟩ := stage r hr
  have tile (t : ℕ) (j : Fin S.rounds) : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ V :=
    tiles_mono (Cube D) (shallow t j)
  have hs := seeds_le S start shallow
  refine ⟨hs,fun t ht' j => ?_⟩
  let lev := stageLevel S start t (j.val+1)
  let sub := (before S start t j).parallel S.fanIn
  let U := 2*n*r
  let L := logWidth r n
  have hu : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 hu)
  have hnR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change (CoverScale.sites (Cube D) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at base
  have scale := (CoverScale.initial_sites (Cube D) (r := r) (n := n)
    (base.trans (le_mul_of_one_le_left (by positivity) hnR))).2
  have initCap : ((bottom (D := D) start).volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    have ini : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact ini.trans (mul_le_mul_of_nonneg_left scale (by positivity))
  have rc : sub.volume V ≤ r*n := rows r V (seedCount S start) (bottom (D := D) start) hs initCap t ht' j.val j.isLt
  have rU : r*n ≤ U := by dsimp [U]; nlinarith
  have oldCap : sub.sites+sub.edges+V+1 ≤ U := (show sub.volume V ≤ U from rc.trans rU)
  have dcap := (Finset.le_sup (f := den) (Finset.mem_univ j)).trans (hden.trans hnu)
  let vol := CoverScale.sites (Cube D) lev
  have vcap := tile t j
  change vol ≤ V at vcap
  obtain ⟨dfit,_,run,edge,site,pad,log⟩ := selector_word_ranges n r vol (den j) S.fanIn (U^2)
    sub.edges sub.sites hn hr (by omega) dcap (hk.trans hnu) le_rfl (by omega) (by omega)
  have uPow : U ≤ 2^L := by rw [show L = Nat.clog 2 U from public_logWidth n r]; exact Nat.le_pow_clog (by decide) _
  have big : U^5 ≤ 2^(60*L) := by
    calc
      _ ≤ (2^L)^5 := Nat.pow_le_pow_left uPow _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have score : DirectoryCircuit.widthMultiplier e * (S.fanIn*U^2)+1 ≤ 2^(60*L) := by
    have u4 : DirectoryCircuit.widthMultiplier e*(S.fanIn*U^2) ≤ U*(U*U^2) :=
      Nat.mul_le_mul (hmul.trans hnu) (Nat.mul_le_mul_right _ (hk.trans hnu))
    have inc : U^4+1 ≤ U^5 := by
      rw [show U^5=U^4*U by ring]
      have z := Nat.mul_le_mul_left (U^4) hu
      have p := Nat.one_le_pow 4 U (by omega)
      omega
    exact (Nat.succ_le_succ (u4.trans_eq (by ring))).trans (inc.trans big)
  have μ : 1 ≤ DirectoryCircuit.widthMultiplier e := by unfold DirectoryCircuit.widthMultiplier; omega
  have packed : S.fanIn*U^2 < 2^(60*L) := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ μ)) score
  have successor := successorPointers_fit e sub V (seedCount S start t j) (bins S) r n hn hr rc (hs t j) hsew
  have lift : 2^(3*L) ≤ 2^(60*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have square : U*U ≤ U^5 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2≤5)
  have seedFit : seedCount S start t j ≤ 2^(60*L) := (hs t j).trans
    ((Nat.mul_le_mul (by omega : V ≤ U) (hbins.trans hnu)).trans (square.trans big))
  change Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 60*L+3 at log
  have log63 := log.trans (by omega : 60*L+3 ≤ 63*L)
  have link := Adaptive.Levels.step word (terminalDepth word S.last start t) S.last j
  change stageLevel S start t j.val + 1 = lev+1+2*word j at link
  have step : stageLevel S start t j.val = lev+2*word j := by omega
  obtain ⟨d,hd,dl,hcut,_⟩ := depth t ht' j
  change d+2*word j = lev+1 at dl
  have floor := Finset.le_sup (f := fun i => cut i+(S.source.pattern i).floor+2*word i+2) (Finset.mem_univ j)
  change lim ≤ d+2*word j+2*word j at hcut
  change cut j+(S.source.pattern j).floor+2*word j+2 ≤ lim at floor
  exact ⟨⟨d,hd,dl.symm,by omega,by omega⟩,step,⟨dfit,packed,run,site,edge,seedFit,
    successor.1.trans lift,successor.2.trans lift,Nat.clog_le_of_le_pow score,pad,log63⟩,vcap⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedEpochOffset.lean
section

/-! # The level of each selected public node in its enclosing enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The scheduled kernel operates at the same depth as its physical
enriched program, at every inner stage including the terminal boundary. -/
theorem level_offset {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (j : ℕ) :
    S.level (EnrichedOuter.offset S start t) j = stageLevel S start t j := by
  let word := fun i => (S.source.pattern i).word
  change Adaptive.Levels.level word (S.high (EnrichedOuter.offset S start t)-S.drop) S.last j =
    Adaptive.Levels.level word (start-S.drop*(t+1)) S.last j
  rw [SiteSchedule.high,Nat.add_sub_cancel]
  exact congrArg (fun d => Adaptive.Levels.level word d S.last j) (EnrichedOuter.levels S deep ht).2.1

/-- The actual rounded initial depth permits all outer enriched epochs and
bounds the bottom grid volume uniformly in r. -/
theorem eventually_offsets {a x : ℕ} (s : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      S.floor+1+S.drop*epochs s.τ n ≤ start ∧
        (CoverScale.sites (Cube D) start:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by
  have τ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have rate : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  filter_upwards [CoverScale.eventually_depths (Cube D) S.drop S.floor τ rate (by linarith [s.alpha_small])]
    with n room
  intro r hr start
  obtain ⟨floor,eq,_,vol,_⟩ := room r hr
  exact ⟨(Nat.add_le_add_right floor _).trans_eq eq,vol⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedTreeWork.lean
section

/-! # Summing the measured public combining work over the true copy tree

All possible count words at each node are charged together with that node's
Boolean gates. The number of nodes at a height cancels the child factors
already included in the occupied and padded rows at that height.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening PublicCapacity Packing Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The common geometric factor used by the inner clause of the history compiler. -/
def receiptFactor (fan bins A p : ℕ) := (fan+bins+3)*A*63^p

/-- Convert the literal selected-node resource estimate to the physical
rectangle and processor address length of that same public stage. -/
theorem receipt_rowWork {r n start t : ℕ} {j : Fin S.rounds} {den cut : ℕ}
    (ranges : Ranges S r n start t j den cut) (A p cost : ℕ) :
    let shape := before S start t j
    let k := S.fanIn
    let vol := CoverScale.sites (Cube D) (stageLevel S start t (j.val+1))
    let V := CoverScale.sites (Cube D) start
    let L := logWidth r n
    let seeds := seedCount S start t j
    cost ≤ (k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1)*A*
      (Nat.clog 2 (2^(60*L)+vol+2)+1)^p →
    cost ≤ rowWork (receiptFactor k (bins S) A p) V L p (shape.parallel k) := by
  intro shape k vol V L seeds hc
  have ht : vol ≤ V := ranges.tiles
  have hs : seeds ≤ V*bins S := by
    have hb := Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ j)
    change Fintype.card (S.source.pattern j).bins.Bin ≤ bins S at hb
    simpa only [seeds,seedCount,dite_eq_left j.isLt,CoverScale.sites,vol] using Nat.mul_le_mul ht hb
  let rows := (shape.parallel k).volume V
  have hrow : k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1 ≤ (k+bins S+3)*rows := by
    change k*shape.sites+2*(k*shape.edges)+k*(vol+1)+seeds+1 ≤ (k+bins S+3)*(k*shape.sites+k*shape.edges+V+1)
    have hvol := Nat.mul_le_mul_left k (Nat.succ_le_succ ht)
    nlinarith only [hs,hvol,Nat.zero_le (k*(k*shape.sites+k*shape.edges)),Nat.zero_le (bins S*(k*shape.sites+k*shape.edges+1))]
  have log : Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 63*L := ranges.words.2.2.2.2.2.2.2.2.2.2
  calc
    cost ≤ _ := hc
    _ ≤ ((k+bins S+3)*rows)*A*(63*L)^p :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hrow) (Nat.pow_le_pow_left log _)
    _ = _ := by dsimp only [rowWork,receiptFactor,rows]; rw [mul_pow]; ring

/-- Number of selected nodes at each static level times their actual
resource counts, summed over the entire rooted physical history. -/
def treeWork (fan rounds T : ℕ) (cost : Fin T → Fin rounds → ℕ) :=
  ∑ tj : Fin T × Fin rounds, fan^(rounds*T-(rounds*tj.1.val+tj.2.val+1))*cost tj.1 tj.2

/-- The true number of visited copies multiplies the attained row rectangle.
Its fan-in powers cancel exactly against the powers in that rectangle. -/
theorem treeWork_le (start T C L p : ℕ)
    (seeds : ∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start*bins S)
    (cost : Fin T → Fin S.rounds → ℕ)
    (measured : ∀ t j, cost t j ≤ rowWork C (CoverScale.sites (Cube D) start) L p
      ((before S start t j).parallel S.fanIn)) :
    treeWork S.fanIn S.rounds T cost ≤
      (T*S.rounds*((epochRowFactor S)^T*(bottom (D := D) start).volume (CoverScale.sites (Cube D) start)))*(C*L^p) := by
  let V := CoverScale.sites (Cube D) start
  let mult (tj : Fin T × Fin S.rounds) := S.fanIn^(S.rounds*T-(S.rounds*tj.1.val+tj.2.val+1))
  let rows (tj : Fin T × Fin S.rounds) := ((before S start tj.1 tj.2).parallel S.fanIn).volume V
  have hrow := tree_volume e S.positiveFanIn S.rounds (interiors S) V (bins S) (seedCount S start)
    seeds (bottom (D := D) start) T
  change (∑ tj : Fin T × Fin S.rounds, mult tj * rows tj) ≤
    T*S.rounds*((epochRowFactor S)^T*(bottom (D := D) start).volume V) at hrow
  change (∑ tj : Fin T × Fin S.rounds, mult tj*cost tj.1 tj.2) ≤ _
  calc
    _ ≤ ∑ tj : Fin T × Fin S.rounds, mult tj * rows tj * (C*L^p) :=
      Finset.sum_le_sum fun tj _ => (Nat.mul_le_mul_left _ (measured tj.1 tj.2)).trans_eq (by unfold rowWork; dsimp only [rows]; ring)
    _ = (∑ tj : Fin T × Fin S.rounds, mult tj * rows tj) * (C*L^p) := by rw [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hrow

/-- All measured selected combining gates, child guards and guessed bits
together fit below the exponent 0.915, uniformly in the number of processors. -/
theorem eventually_treeWork {a x : ℕ} (s : EpochScales S a x) (C p : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      (∀ t j, seedCount S start t j ≤ V*bins S) →
      ∀ cost : Fin T → Fin S.rounds → ℕ,
        (∀ t j, cost t j ≤ rowWork C V (logWidth r n) p ((before S start t j).parallel S.fanIn)) →
        (treeWork S.fanIn S.rounds T cost:ℝ) < r*(n:ℝ)^(915/1000:ℝ) := by
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  let G := epochRowFactor S
  have hG : 1 ≤ G := epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S)
  have τ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have α : 0 ≤ (s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have hteams := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  have hrow := s.rate hG (epochGrowth_bounds S x).2.2.2.2.1
  obtain ⟨ω,hω,work⟩ := eventually_sparse_resources_below s.alpha_small τ s.tau_small (epochCopies_pos S)
    (hteams.trans (by linarith)) (by exact_mod_cast hG : 1 ≤ (G:ℝ)) hrow p (915/1000:ℝ)
    (by linarith [s.alpha_small,s.tau_small])
  let A : ℝ := S.rounds*(dirs+3)*C
  refine ⟨ω,hω,?_⟩
  filter_upwards [work 1 (by norm_num),work A (by dsimp [A]; positivity),eventually_offsets S s,eventually_ge_atTop 1]
    with n growth charge offset hn
  intro r hr hrmax T start V seeds cost measured
  have htree := treeWork_le S start T C (logWidth r n) p seeds cost measured
  have ht : (treeWork S.fanIn S.rounds T cost:ℝ) ≤
      ((T:ℝ)*S.rounds*((G:ℝ)^T*((bottom (D := D) start).volume V:ℝ)))*(C*(logWidth r n:ℝ)^p) := by
    exact_mod_cast htree
  have hw : 1 ≤ width n (s.α:ℝ) := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) α)
  have g : (G:ℝ)^T ≤ (n:ℝ)^(1/100:ℝ) := by
    have gh := (growth r hr hrmax).2.1
    have hwidth : 1 ≤ (width n (s.α:ℝ):ℝ) := by exact_mod_cast hw
    calc
      _ ≤ (G:ℝ)^T*(width n (s.α:ℝ):ℝ) := le_mul_of_one_le_right (by positivity) hwidth
      _ ≤ (TeamScales.width n (1/100):ℝ) := by simpa only [one_mul] using gh
      _ ≤ _ := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have team : 1 ≤ (teams s.α s.τ (epochCopies S) n:ℝ) := by
    have tpos : 1 ≤ teams s.α s.τ (epochCopies S) n := Nat.mul_pos hw (Nat.one_le_pow T _ (epochCopies_pos S))
    exact_mod_cast tpos
  have init : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*(r*(n:ℝ)^(9/10:ℝ)) := by
    have size : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact size.trans (mul_le_mul_of_nonneg_left (offset r hr).2 (by positivity))
  calc
    _ ≤ _ := ht
    _ ≤ (T:ℝ)*S.rounds*((n:ℝ)^(1/100:ℝ)*((dirs+3)*(r*(n:ℝ)^(9/10:ℝ))))*(C*(logWidth r n:ℝ)^p) := by gcongr
    _ ≤ A*T*(teams s.α s.τ (epochCopies S) n:ℝ)*(r*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^(1/100:ℝ)*(logWidth r n:ℝ)^p := by
      dsimp only [A]
      calc
        _ = ((S.rounds:ℝ)*(dirs+3)*C*T*1)*(r*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^(1/100:ℝ)*(logWidth r n:ℝ)^p := by ring
        _ ≤ _ := by gcongr
    _ < _ := (charge r hr hrmax).2.2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedProfile.lean
section

/-! # Native profile codes for the calibrated enriched pack-history machine

The actual machine already stores the admissibility proof in every boundary state. Its
concrete chronological choice codes give the native validator all original dependent
histories and all terminal words, including zero-width rows and integral route choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem transfer_correct {k t : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    {s p : System k t A} (h : s = p) (codec : Codec s G) (rep : Represents A W) (steps : Steps k t W G)
    (proof : LocalCorrect codec rep steps) : LocalCorrect (h ▸ codec) rep steps := by cases h; exact proof

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)

/-- Every state of the calibrated machine already carries its boundary certificate. -/
theorem closed : Capacity.Closed (outerSystem T M.epoch) (fun _ _ => True) := fun _ _ _ _ _ => trivial

/-- The machine's local count-word table in the repeated-pack presentation. -/
noncomputable def outerCodec : Codec (outerSystem T M.epoch) (Guess S start w) := M.system_eq ▸ M.codec

/-- Restriction to the certified native states keeps the original histogram index and its word. -/
noncomputable def profileCodec : Codec (Capacity.restrict (outerSystem T M.epoch) (fun _ _ => True) M.closed)
    (Guess S start w) where
  word j hj c := M.outerCodec.word j hj (fun i => (c i).val)
  injective j hj c := M.outerCodec.injective j hj (fun i => (c i).val)

/-- Each compiled local guard and all output bits have their actual machine semantics.
This discharges the verifier premise of the signed and finite physical profile entry points. -/
theorem profileCorrect : LocalCorrect M.profileCodec (fun j z a => represents (good := good) j z a.val) M.steps := by
  have h := transfer_correct M.system_eq M.codec (represents (good := good)) M.steps M.correct
  constructor
  · exact fun j hj c y g hy => h.valid j hj (fun i => (c i).val) y g hy
  · exact fun j hj c y g q hy eq => h.next j hj (fun i => (c i).val) y g q hy eq

variable {X : Type*} [Fintype X] {reserve o b rw : ℕ}
variable (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
variable (initial : bottom.eval x = leaf.val.words)
variable (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
variable (fits : broadcastWidth (fan S) widths T ≤ reserve)

/-- The forward map writes the actual chronological bits. The bounded verifier
gives the cardinality of its accepted bank, so injectivity of those concrete
words makes the encoding onto as well. -/
private noncomputable def checkedBits : (packHistory leaf M.epoch T).Index ≃
    {g : Slot (fan S) (Guess S start w) T → Bool //
      flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true} := by
  let write := fun q : (packHistory leaf M.epoch T).Index =>
    (⟨M.packBits leaf T le_rfl q, (M.packBits_correct leaf bottom x initial T le_rfl q).1⟩ :
      {g // flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true})
  apply Equiv.ofBijective write
  exact (Fintype.bijective_iff_injective_and_card write).mpr
    ⟨fun _ _ eq => M.packBits_injective leaf T le_rfl (congrArg Subtype.val eq),
      Fintype.card_congr (acceptedOuterBounded M.epoch (fun _ _ => True) M.closed ⟨leaf,trivial⟩
        M.profileCodec (represents (good := good)) M.steps M.profileCorrect bottom x initial)⟩

/-- The finite reserved profile word of each original history of the actual calibrated epochs. -/
noncomputable def nativeCode : (packHistory leaf M.epoch T).Index ≃
    {profile : Fin reserve → Bool // validProfile (broadcastOrder (fan S) widths order T) fits
      (fun q => (compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)).eval (Sum.elim x q) (.inr ()) = true) profile} :=
  acceptedBroadcastOfEquiv _ fits _ (M.checkedBits leaf bottom x initial)

/-- Reading the active positions restores every child transcript and local
histogram of the original history, in their circuit slot order. -/
theorem nativeCode_readProfile (q : (packHistory leaf M.epoch T).Index) :
    readProfile (broadcastOrder (fan S) widths order T) fits
      (M.nativeCode leaf bottom x initial widths order fits q).val = M.packBits leaf T le_rfl q :=
  readProfile_of_broadcast _ fits _ (M.checkedBits leaf bottom x initial) q

/-- Decoding the broadcast for this actual pack history yields all of its
stored terminal words, including the physical row and route arrays. -/
theorem nativeCode_state (q : (packHistory leaf M.epoch T).Index) :
    output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x
      (readProfile (broadcastOrder (fan S) widths order T) fits
        (M.nativeCode leaf bottom x initial widths order fits q).val) =
      ((packHistory leaf M.epoch T).term q).val.words := by
  rw [M.nativeCode_readProfile]
  exact (M.packBits_correct leaf bottom x initial T le_rfl q).2

/-- A word is valid precisely when one native history writes it. -/
theorem nativeCode_valid (profile : Fin reserve → Bool) :
    validProfile (broadcastOrder (fan S) widths order T) fits
      (fun g => flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true) profile ↔
      ∃! q, (M.nativeCode leaf bottom x initial widths order fits q).val = profile := by
  let code := M.nativeCode leaf bottom x initial widths order fits
  constructor
  · intro h
    have eq := congrArg Subtype.val (code.apply_symm_apply ⟨profile,h⟩)
    exact ⟨code.symm ⟨profile,h⟩,eq,fun p hp => code.injective (Subtype.ext (hp.trans eq.symm))⟩
  · rintro ⟨q,h,_⟩
    exact h ▸ (code q).property

/-- The physical geometry frame on a history's word reads its exact terminal
state, with the full reserved word retained on the public pins. -/
theorem nativeCode_emittedWords (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    {q : (packHistory leaf M.epoch T).Index} {profile : Fin reserve → Bool}
    (eq : (M.nativeCode leaf bottom x initial widths order fits q).val = profile) (i : Fin o) :
    emittedWords (compile M.steps T le_rfl (repeatLeaf (fan S) bottom T))
      (broadcastOrder (fan S) widths order T) fits emit x profile i =
    ParseBatchSort.value (fun j => emit.eval
      (Sum.elim (Sum.elim x profile) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  subst profile
  change ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x _)
    (output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile _ fits _))) (i,j)) = _
  rw [M.nativeCode_state]

/-- The true calibrated machine, as seen by the returning signed or field profile prefix.
All row words are computed on the original history's exact terminal assignment. -/
theorem native_profile_outputs (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    (profile : Fin reserve → Bool) (body : Code) (guesses : ℕ) (pub : Arg → Word rw) (mac : TeamOpcode.Macros rw 8)
    (bank : Bank rw) (mem : Memory rw) (time dest : ℕ) {resident : (Fin guesses → Bool) → Memory rw → Prop} :
    let history := compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)
    let ord := broadcastOrder (fan S) widths order T
    let ok := validProfile ord fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) profile
    let code := M.nativeCode leaf bottom x initial widths order fits
    ProfilePaths body guesses pub mac bank mem ok time dest (emittedWords history ord fits emit x profile) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (code q).val = profile) ∧
    ∀ q, (code q).val = profile → ∃ E : (Fin guesses → Bool) ≃ Returns body pub mac bank mem, ∀ g,
      (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
      signedWeight (E g).val.1 = 1 ∧ resident g (E g).val.2.2 ∧ ∀ i,
      readings (E g).val.2.2 (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x profile) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  intro history ord ok code paths
  refine ⟨paths.passes.trans (M.nativeCode_valid leaf bottom x initial widths order fits profile),fun q eq => ?_⟩
  have passed : ok := by dsimp only [ok]; rw [← eq]; exact (code q).property
  obtain ⟨E,eff⟩ := paths.outputs passed
  exact ⟨E,fun g => ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,paths.memory (E g) g (eff g).1,fun i =>
    ((eff g).2.2.2 i).trans (M.nativeCode_emittedWords leaf bottom x initial widths order fits emit eq i)⟩⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryNormalizedRAM.lean
section

/-! # Exact enriched pack histories in the copied physical common header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity TeamContraction JointHeader
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)
    {X : Type*} [Fintype X] {reserve rw : ℕ}
    (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
    (initial : bottom.eval x = leaf.val.words)
    (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
    (fits : broadcastWidth (fan S) widths T ≤ reserve)

local notation "code" => M.nativeCode leaf bottom x initial widths order fits
local notation "ord" => broadcastOrder (fan S) widths order T
local notation "hist" => compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)
local notation "valid" => validProfile ord fits (fun q => VerifierNetwork.Frame.eval hist (Sum.elim x q) (Sum.inr ()) = true)

/-- The sole original pack history matching a returning physical header, and
the exact complete terminal words reconstructed from its RAM addresses. -/
theorem decode_profile_RAM (mem : Memory rw) (base : ℕ) (passed : valid (profileRAM mem base)) :
    let q := (code).symm ⟨profileRAM mem base,passed⟩
    (∃! i, (code i).val = profileRAM mem base) ∧
      output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (profileRAM mem base)) =
        ((packHistory leaf M.epoch T).term q).val.words := by
  intro q
  have eqv : code q = ⟨profileRAM mem base,passed⟩ := (code).apply_symm_apply _
  refine ⟨⟨q,congrArg Subtype.val eqv,fun i hi => (code).injective (Subtype.ext (hi.trans (congrArg Subtype.val eqv).symm))⟩,?_⟩
  have state := M.nativeCode_state leaf bottom x initial widths order fits q
  change output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (code q).val) = _ at state
  rwa [eqv] at state

/-- A canonical transmitted history is decoded back to itself after the real
positive-width header copy. The arbitrary declaration, claim and padding fields
are all outside the occupied profile addresses. -/
theorem copied_profile_RAM {R d base tallyBits extra : ℕ} {mem : Memory rw} (hw : 0<rw)
    (q : (packHistory leaf M.epoch T).Index) (decl : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt mem base (padded (evaluation (List.ofFn (code q).val ++ decl) tallyBits claims) extra)) :
    (∃ passed : valid (profileRAM mem base), (code).symm ⟨profileRAM mem base,passed⟩ = q) ∧
      output M.steps T le_rfl (repeatLeaf (fan S) bottom T) x (readProfile ord fits (profileRAM mem base)) =
        ((packHistory leaf M.epoch T).term q).val.words := by
  have h := profileRAM_eq_of_copy hw (code q).val decl claims copy
  have pass : valid (profileRAM mem base) := h ▸ (code q).property
  have back : (code).symm ⟨profileRAM mem base,pass⟩ = q :=
    (code).injective (((code).apply_symm_apply _).trans (Subtype.ext h))
  exact ⟨⟨pass,back⟩,back ▸ (M.decode_profile_RAM leaf bottom x initial widths order fits mem base pass).2⟩

/-- Every exported sparse geometry word uses the true terminal pin assignment
for the same decoded original history. The surrounding public pins are the
actual copied header, including its forced zero padding. -/
theorem emitted_profile_RAM {o b : ℕ} (mem : Memory rw) (base : ℕ)
    (passed : valid (profileRAM mem base)) (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b)) :
    let q := (code).symm ⟨profileRAM mem base,passed⟩
    ∀ i, emittedWords hist ord fits emit x (profileRAM mem base) i =
      ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x (profileRAM mem base)) ((packHistory leaf M.epoch T).term q).val.words) (i,j)) := by
  intro q i
  exact M.nativeCode_emittedWords leaf bottom x initial widths order fits emit
    (congrArg Subtype.val ((code).apply_symm_apply ⟨profileRAM mem base,passed⟩)) i

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end
