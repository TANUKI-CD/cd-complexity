-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.PackedInheritedWorkSave
import OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom
import OAI.Computability.BorderVNP.PackedNativeDemandIntervals
import OAI.Computability.BorderVNP.DiagonalTallyControlWordRoom
import OAI.Computability.BorderVNP.DiagonalAssignedEmissionFields
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.DiagonalRegisteredHostScan
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalCanonicalIndividualReturns
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalSignedCorePacketOwners
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSewnBirthInputs.lean
section

/-! # The old native checker input on one exterior-sewn routed host

The last private stage forces every old incidence lane to its new cable or
free position, or to zero. Its ordered physical birth vector agrees with
the same reconstructed terminal input used to evaluate the original power slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing Inherited Diagonal.CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
open private extendWires from OAI.Computability.BorderVNP.PackedSewnTileColumnReads
open scoped Classical

variable {D n d blocks b h K s : ℕ} {A Cell : Type} [DecidableEq Cell] {bits : A → ℕ}
    (N : Network D A bits) {cell : N.Site → Cell} (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (a : Physical.Path N cell n d blocks b h K s) (bank : Ports bits) (v : N.Site)

/-- Keep this site's actual routed cable endpoints and the complete supplied
free bank. All extensions away from the site are immaterial to its checker. -/
noncomputable def atPathHost : PowerInput N :=
  ⟨extendWires N v (pathEdges slot a v),bank⟩

/-- Restricting the path-host input to its incidence cables recovers each original
path half-edge bit, including at loops. -/
theorem atPathHost_edges (e : Incident N v) :
    (atPathHost N slot a bank v).edges e.val = pathEdges slot a v e := by
  funext j
  simp only [atPathHost,extendWires,dite_eq_left e.property]

end Diagonal.ExternalSew

namespace Packing.SewnField

open Crossing Inherited Inherited.Site.Lineage Inherited.Site.Programs
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical
set_option maxHeartbeats 1800000

variable {D ae ap be bp n d blocks b h K s : ℕ} {A P U Free Cable Cell : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable] [DecidableEq Cell]
    {bits : A → ℕ} (N : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)
    {cell : N.Site → Cell}

local_atom "out" => Network.packExternal (Bundle.layout B) gw owner

/-- The actual zero/copy interval stage restores the original native birth
word, even on a cube path whose two halves of a cut cable disagree. -/
theorem sewnPath_birthInput (slot : LiveBit out cell ↪ Slot n d blocks (h*b))
    (a : Physical.Path out cell n d blocks b h K s) (bank : Ports gw) (v : N.Site) :
    birthInput out edge port v (sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v)
      (atPathHost out slot a bank v) =
      birthInput N oldEdge oldPort v (progs v) (sewnPathPowerInput N lane B gw freeLane owner slot a bank v) := by
  let w := atPathHost out slot a bank v
  let field : N.Tables (ℕ → Bool) := fun u z x =>
    extendWork ((progs u).retention.readInput (inputWords N oldEdge oldPort u z x ∘ Fin.cast (progs u).size))
  obtain ⟨physical,table⟩ := sewnRead_table N lane B gw freeLane owner aligned oldEdge oldPort edge port field v
    (fun i => w.edges i.val) (fun p => bank p.val)
  have old := B.read (FineView.tables N lane field) w.edges (Network.readExternal gw freeLane bank) v
  exact (congrArg (fun bits => extendWork ((progs v).retention.readInput bits))
    (funext fun j => physical (Fin.cast (progs v).size j))).trans (table.symm.trans old)

end Packing.SewnField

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


open BorderVNP.Cube BorderVNP.Cube.Physical Inherited.Site.Lineage Epoch.Round
attribute [local instance] portFintype

variable (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (seed : Site.Programs bottom.val.pack.layout) {np : ℕ}
    (ports : Port (fan S) (Fin (GridHosts.tileCount axes gridDepth)) T ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (enrichedSewnLayout G axes gridDepth order position count M bottom installed q).Site → Cell}
    (slot : LiveBit (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (a : Physical.Path (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))

/-- The actual sewn private program reads the same original birth input as the
chosen enriched history on its reconstructed terminal words, in the same ordered
edge and port rows used to evaluate the terminal power slot. -/
theorem enrichedSewn_path_birthInput (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let sewn := enrichedSewnLayout G axes gridDepth order position count M bottom installed q
    let last := M.terminalPrivatePrograms rows number bottom seed q
    let progs := enrichedSewnPrograms G axes gridDepth order position count M bottom installed (Flat.portRows T ports) hp q last
    birthInput sewn (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp state.rows.edge) finProdFinEquiv.toEmbedding
      v (progs v) (atPathHost sewn slot a bank v) =
      birthInput state.pack.layout state.rows.edge ports v (M.historyPrivatePrograms rows number bottom seed T le_rfl q v)
        (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hp.block q slot a bank v) := by
  intro state sewn last progs
  let L := (flattenPack T state.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  have direct := SewnField.sewnPath_birthInput L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room)
    state.rows.edge (Flat.portRows T ports) (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp state.rows.edge)
    finProdFinEquiv.toEmbedding last slot a bank v
  exact direct.trans (birthInput_flat T state.pack state.rows.edge ports v
    (M.historyPrivatePrograms rows number bottom seed T le_rfl q v) _)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSeedBirthSuffix.lean
section

/-! # The immutable seed-checker suffix on the actual sewn computation path

The same selected machine supplies every intermediate sparse row. At a chosen
tracked power occurrence, the input part of its immutable birth bank contains
precisely the original grouped grid words reconstructed from that path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries

/-- The stored birth input sees the occupied numerical port ordinals of
the native cover even when its capacity is stated as the original tile count. -/
theorem birthInput_portRows {D ne np nq : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (old : P ↪ Fin np)
    (next : P ↪ Fin nq) (cap : nq=np) (same : ∀ i,(next i).val=(old i).val)
    (v : N.Site) (pr : Lineage (Inherited.incoming N v)) (a : PowerInput N) :
    birthInput N edge next v pr a=birthInput N edge old v pr a := by
  subst nq
  obtain rfl : next=old := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.Inherited.Site.Lineage

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Site.Lineage
open Diagonal.ExternalSew.RowTrace
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d copies w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => tileCount (Fintype.card (Cube D)) d
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local_atom "state₀" => seedState S G d order position copies table words
local_atom "grid₀" => seedBundle G (Fintype.card (Cube D)) d order position copies
local_atom "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local_atom "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G (Fintype.card (Cube D)) d order position copies)
local_atom "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words

/-- Put the verified initialized grid state into the selected machine's state
type at level zero. -/
noncomputable abbrev seedMember {budget : ℕ → ℕ} (good : Good budget 0 (state₀)) :
    Admissible (Good (S := S) (start := d+1) (P := Fin tiles) (bits := fun _ => copies*inputBlockWidth r n axes d)
      (shape := SelectedSchedule.boundary S (d+1)) (w := w) budget) 0 :=
  ⟨state₀,good⟩

/-- At the selected seed the native birth input is the physical grouped-grid
incidence vector, including the true sparse cable numbering. -/
theorem wiredSeedState_birthInput (c : (grid₀).Site) (x : PowerInput grid₀) (j : Fin (incoming grid₀ c)) :
    birthInput (state₀).pack.layout (state₀).rows.edge group₀ c (prog₀ c) x j.val =
      inputWords grid₀ chan₀ group₀ c (fun u => x.edges u.val) (fun u => x.ports u.val) j := by
  let outer := portFintype (k := fan S) (P := Fin tiles) (b := 0)
  let old := wiredSeedPrograms W position code siteID edgeID portID copies
  have changed := birthInput_instance (Fin.fintype tiles) outer grid₀ chan₀ group₀ old c x
  have sparse := birthInput_numbered (state₀).pack.layout chan₀ group₀ c (prog₀ c)
    (state₀).rows.edge (congrArg Shortening.PublicCapacity.Shape.edges (gridShape_zero S d))
    (seedState_rows S G d order position copies table words).2 x
  exact (congrFun (sparse.trans changed) j.val).trans (dite_eq_left j.isLt)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP Site.Lineage
open Diagonal.ExternalSew.RowTrace EnrichedOuter EnrichedOuter.Boundary BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
local_atom "ok₀" => EnrichedOuter.Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*inputBlockWidth r (k+1) axes d) (shape := boundary S (d+1)) (w := w) budget
local_atom "leaf₀" => seedMember (G := G₀) (order := order) (copies := copies) (budget := budget) S position table words good
local_atom "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local_atom "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local_atom "grid₀" => seedBundle G₀ axes d order position copies
local_atom "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words
local_atom "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D := D) d))
local_atom "dir₀" => C.privateSiteRows key₀ seeds
local_atom "port₀" => privatePorts S key₀
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "src₀" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf₀ rfl
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (seedState S (tapeTemplate p fit pins) d order position copies table words) good) C.machine.epoch T).Index) (z : Fin ((fan S)^T) → Fin copies → W.Hidden position)
local_atom "state₀" => ((packHistory (Pack := Admissible ok₀) (K := fan S) leaf₀ C.machine.epoch T).term q).val
local_atom "last₀" => C.machine.terminalPrivatePrograms dir₀ number leaf₀ prog₀ q
local_atom "net₀" => EnrichedTape.network p fit position free count C.machine leaf₀ rfl q
local_atom "prog₁" => enrichedSewnPrograms G₁ axes d order position count C.machine leaf₀ rfl
  (Flat.portRows T (port₀ T)) hp q last₀
/-- Use the row-major nested team enumeration of the terminal tagged replay. -/
noncomputable local instance seedPowerTeams {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

local_atom "terminal₀" => EnrichedOuterReplay.terminal C.machine y hy pos leaf₀ src₀ q z
local_atom "edges₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (state₀).rows.edge
local_atom "ports₁" => finProdFinEquiv.toEmbedding

variable {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell] {cell : (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q).Site → Cell}
    (slot : LiveBit (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell ↪ BorderVNP.Cube.Physical.Slot cn cd blocks (ch*cb))
    (path : Physical.Path (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))
    (w0 : PowerSlot (Port (fan S) (Fin copies × Unit) T) (PairedParameters k s) (Nat.clog 2 (r*(2*k+1)+1)))

/-- The immutable work length and input extent at the attained tracked owner
are the full repeated work and incidence widths of its original grid tile. -/
theorem Compiled.wiredSeed_path_birthShape :
    let idx := portEquiv (fan S) (Fin copies × Unit) T w0.1
    let c := (src₀ (z idx.1)).words.site (idx.2,w0.2)
    let pr := prog₁ ((terminal₀).words.site w0)
    pr.birth.work = copies*(W.seedSlab position code siteID edgeID portID c).stride ∧
      pr.birth.incoming = incoming grid₀ c := by
  intro idx c pr
  have host := EnrichedOuterReplay.terminal_power_site y hy pos C.machine leaf₀ src₀ q z w0
  have saved : pr.birth = (prog₀ c).birth := (congrArg (fun u => (last₀ u).birth) host).trans
    (C.machine.terminalPrivatePrograms_birth dir₀ number leaf₀ prog₀ q idx.1 c)
  have hw : pr.birth.work = copies*(W.seedSlab position code siteID edgeID portID c).stride :=
    congrArg Site.work saved
  have hi : pr.birth.incoming = incoming grid₀ c := congrArg Site.incoming saved
  exact ⟨hw,hi⟩

/-- Every suffix lane of the authentic retained seed checker reads the original
grouped input of this selected power occurrence on the very same sewn path. -/
theorem Compiled.wiredSeed_path_birthSuffix :
    let idx := portEquiv (fan S) (Fin copies × Unit) T w0.1
    let c := (src₀ (z idx.1)).words.site (idx.2,w0.2)
    let v := (terminal₀).words.site w0
    let pr := prog₁ v
    let x := atPathHost net₀ slot path bank v
    let current := inputWords net₀ edges₁ ports₁ v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast pr.size
    let original := EnrichedTape.pathBundleInput p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank w0
    ∀ (work : Fin pr.birth.work → Bool) (birthBank : ℕ → Bool),
      (∀ u : Fin pr.birth.incoming, birthBank (pr.birth.work+u.val) =
        bits work (pr.retention.readInput current) (pr.birth.work+u.val)) →
      ∀ j : Fin (incoming grid₀ c), birthBank (copies*(W.seedSlab position code siteID edgeID portID c).stride+j.val) =
      inputWords grid₀ chan₀ group₀ c (fun u => original.edges u.val) (fun u => original.ports u.val) j := by
  intro idx c v pr x current original work birthBank authentic j
  let terminalInput := enrichedPathPowerInput G₁ axes d order position count C.machine leaf₀ rfl hp.block q slot path bank v
  have first := enrichedSewn_path_birthInput G₁ axes d order position count C.machine leaf₀ rfl dir₀ number prog₀
    (port₀ T) hp q slot path bank v
  have later := C.machine.historyPrivatePrograms_birthInput y hy pos dir₀ port₀ (C.privateFieldRows key₀ seeds)
    number leaf₀ prog₀ src₀ T le_rfl z q w0 terminalInput
  have old := wiredSeedState_birthInput S W position code siteID edgeID portID table words c original j
  have numeric := birthInput_portRows (leaf₀).val.pack.layout (leaf₀).val.rows.edge group₀ key₀
    (seedPortCount (D := D) d).symm (fun _ => rfl) c (prog₀ c) original
  obtain ⟨hw,hi⟩ := C.wiredSeed_path_birthShape p fit W position code siteID edgeID portID table words good
    seeds number free count y hy pos hp q z w0
  have read := birthBank_input net₀ edges₁ ports₁ v pr x work (Fin.cast hi.symm j)
  rw [←hw]
  exact (authentic (Fin.cast hi.symm j)).trans (read.trans ((congrFun (first.trans (later.trans numeric)) j.val).trans old))

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCompiledSeedPathUse.lean
section

/-! # Chronological operand values of the compiled, exterior-sewn verifier

A passing original site's recorded operand is evaluated on its own cube-path
endpoint. Its authentic birth-bank interval supplies the ordered incidence lanes
at the original grouped grid, including the same row-major leaf and copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP Site.Lineage
open Diagonal.ExternalSew.RowTrace EnrichedOuter EnrichedOuter.Boundary BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
local_atom "ok₀" => EnrichedOuter.Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*inputBlockWidth r (k+1) axes d) (shape := boundary S (d+1)) (w := w) budget
local_atom "leaf₀" => seedMember (G := G₀) (order := order) (copies := copies) (budget := budget) S position table words good
local_atom "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local_atom "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local_atom "grid₀" => seedBundle G₀ axes d order position copies
local_atom "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words
local_atom "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D := D) d))
local_atom "dir₀" => C.privateSiteRows key₀ seeds
local_atom "port₀" => privatePorts S key₀
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "src₀" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf₀ rfl
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (seedState S (tapeTemplate p fit pins) d order position copies table words) good) C.machine.epoch T).Index) (z : Fin ((fan S)^T) → Fin copies → W.Hidden position)
local_atom "state₀" => ((packHistory (Pack := Admissible ok₀) (K := fan S) leaf₀ C.machine.epoch T).term q).val
local_atom "last₀" => C.machine.terminalPrivatePrograms dir₀ number leaf₀ prog₀ q
local_atom "net₀" => EnrichedTape.network p fit position free count C.machine leaf₀ rfl q
local_atom "prog₁" => enrichedSewnPrograms G₁ axes d order position count C.machine leaf₀ rfl
  (Flat.portRows T (port₀ T)) hp q last₀
/-- Use the row-major nested team enumeration of the terminal tagged replay. -/
noncomputable local instance compiledSeedPowerTeams {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

local_atom "terminal₀" => EnrichedOuterReplay.terminal C.machine y hy pos leaf₀ src₀ q z
local_atom "edges₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (state₀).rows.edge
local_atom "ports₁" => finProdFinEquiv.toEmbedding

variable {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell] {cell : (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q).Site → Cell}
    (slot : LiveBit (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell ↪ BorderVNP.Cube.Physical.Slot cn cd blocks (ch*cb))
    (path : Physical.Path (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))

open EnrichedTape DiagonalTallyCellReports Site.Programs
attribute [local instance] WiredWitness.reportDeckEq

variable {N : ℕ} (origin : Fin N ≃ Fin ((fan S)^T) × (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
    {cellsN : ℕ} (owner : Fin N → Fin cellsN) (team : Fin cellsN → ℕ) (current : ℕ)
    {l : ReportLayout} (reports : List (ReportCell l)) (cells : Fin reports.length ≃ {c : Fin cellsN // team c = current})
local_atom "start₀" => W.retainedReportStart position origin
local_atom "bundle₀" => W.retainedBundle (copies := copies) position origin code siteID edgeID portID chan₀ group₀ boxSlot offset physical
variable (grouped : ∀ i : Fin reports.length, reports[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
  (W.retainedBundle (copies := copies) position origin code siteID edgeID portID
    (groupedGridRows (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).edge
    (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d))).toEmbedding boxSlot offset physical))
local_atom "source₀" => W.reportUseEquiv position origin code siteID edgeID portID start₀ bundle₀ (fun _ => rfl)
  owner team current reports cells grouped (fun _ => rfl)
local_atom "tag₀" => tags p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z

private theorem cast_power_owner {D exp : ℕ} {P Team Param Gadget : Type}
    [Fintype Team] [Fintype Param] {pb : P → ℕ} {N M : Network D P pb} (he : N=M)
    (t : Tracked Team Param Gadget exp N) (w0 : PowerSlot Team Param exp) :
    (t.castLayout he).words.site w0 = Eq.mp (congrArg Network.Site he) (t.words.site w0) := by
  subst M
  rfl

/-- The private receipt at a particular live vertex, in the native
directory's original sparse edge and grouped-port numbering. -/
def Compiled.sourceRecordAt (l : ReportLayout) (j : Fin N) (v : (net₀).Site) : Prop :=
  let pr := prog₁ v
  let x := atPathHost net₀ slot path bank v
  let seen := inputWords net₀ edges₁ ports₁ v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast pr.size
  ∃ work : Fin pr.birth.work → Bool, Nonempty (W.CheckedBirthData position code siteID edgeID portID chan₀ group₀
    (origin j).2 (physical j) (boxSlot j) (offset j) (z (origin j).1) l (bits work (pr.retention.readInput seen)))

local_atom "record₀" => C.sourceRecordAt p fit W position code siteID edgeID portID table
  words good seeds number free count hp q z slot path bank origin boxSlot offset physical

/-- The chronological source carries real guard and report observations on the
original checker work followed by the input restored at its actual compiled host. -/
def Compiled.PassingSeedAt (l : ReportLayout) (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies) : Prop :=
  let mark := W.sidecarEquiv position code siteID edgeID portID (origin j).2 (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let v := (terminal₀).words.site w0
  record₀ l j v

/-- A single observed original vertex suffices for every one of its marked
copies. The selected history preserves the mark's original owner. -/
theorem Compiled.passingSeedAt_of_source (j : Fin N) (atHost : record₀ l j ((enrichedOuterHosts C.machine leaf₀ q).site ⟨(origin j).1,(origin j).2⟩))
    (h : Fin (bundle₀ j).positions.length) (i : Fin copies) :
    C.PassingSeedAt p fit W position code siteID edgeID portID table words good seeds number free count
      y hy pos hp q z slot path bank origin boxSlot offset physical l j h i := by
  let mark := W.sidecarEquiv position code siteID edgeID portID (origin j).2 (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let idx := portEquiv (fan S) (Fin copies × Unit) T
  have hi : idx w0.1 = ((origin j).1,i,()) := idx.apply_symm_apply _
  let seed : Tracked Unit (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) (W.seedGrid position) :=
    ⟨W.seedTags position (z (origin j).1 i),W.seedWords position (z (origin j).1 i)⟩
  have hc : (src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2) = (origin j).2 := by
    rw [hi]
    exact (cast_power_owner (W.seedGrid_eq position) seed ((),mark.val)).trans mark.property
  have dest := EnrichedOuterReplay.terminal_power_site y hy pos C.machine leaf₀ src₀ q z w0
  change (terminal₀).words.site w0 = (enrichedOuterHosts C.machine leaf₀ q).site
    ⟨(idx w0.1).1,(src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2)⟩ at dest
  rw [hc,hi] at dest
  exact (congrArg (record₀ l j) dest).mpr atHost

private theorem read_same_address {actual expected : ℕ → Bool} {a b : ℕ} (same : a=b) (j : ℕ)
    (read : actual (b+j)=expected (b+j)) : actual (a+j)=expected (a+j) := same.symm ▸ read

/-- The observed physical birth record at this current copy supplies all the
original incidence lanes on precisely the selected cube endpoint. -/
theorem Compiled.wiredSeed_sourceObserved (j : Fin N) (h : Fin (bundle₀ j).positions.length) (i : Fin copies)
    (passing : C.PassingSeedAt p fit W position code siteID edgeID portID table words good seeds number free count
      y hy pos hp q z slot path bank origin boxSlot offset physical l j h i) :
    ∃ source : W.PassingSeedSource position code siteID edgeID portID chan₀ group₀ (origin j).2
      (physical j) (boxSlot j) (offset j) (z (origin j).1) l,
      SourceBirthSuffix p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank
        origin code siteID edgeID portID chan₀ group₀ boxSlot offset physical j h i source := by
  let tile := (origin j).2
  let mark := W.sidecarEquiv position code siteID edgeID portID tile (start₀ j) h
  let w0 := reportPathSlot (fan S) T (origin j).1 i mark.val
  let idx := portEquiv (fan S) (Fin copies × Unit) T
  have hi : idx w0.1 = ((origin j).1,i,()) := idx.apply_symm_apply _
  let seed : Tracked Unit (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) (W.seedGrid position) :=
    ⟨W.seedTags position (z (origin j).1 i),W.seedWords position (z (origin j).1 i)⟩
  have hc : (src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2) = tile := by
    rw [hi]
    exact (cast_power_owner (W.seedGrid_eq position) seed ((),mark.val)).trans mark.property
  obtain ⟨work,⟨data⟩⟩ := passing
  refine ⟨data.passingSource,?_⟩
  have shape := C.wiredSeed_path_birthShape p fit W position code siteID edgeID portID table words good seeds number free
    count y hy pos hp q z w0
  have hw := shape.1.trans (congrArg (fun c => copies*(W.seedSlab position code siteID edgeID portID c).stride) hc)
  have hi' := shape.2.trans (congrArg (incoming grid₀) hc)
  have actual := C.wiredSeed_path_birthSuffix p fit W position code siteID edgeID portID table words good seeds number free
    count y hy pos hp q z slot path bank w0 work data.passingSource.birthBank
    (fun f => read_same_address hw f.val (data.passingSource_input (Fin.cast hi' f)))
  change ∀ f : Fin (incoming grid₀ ((src₀ (z (idx w0.1).1)).words.site ((idx w0.1).2,w0.2))), _ at actual
  rw [hc] at actual
  exact actual

include grouped in
/-- On genuine passing original sites, the emitted numerical operand uses
the exact parameter, place, and power bit of the terminal compiled cube path.
The real birth checks and cell report windows supply all input-lane equalities. -/
theorem Compiled.wiredSeed_occurrencePair (passing : ∀ j h i, C.PassingSeedAt p fit W position code siteID edgeID portID
    table words good seeds number free count y hy pos hp q z slot path bank origin boxSlot offset physical l j h i)
    (u : UseOccurrence reports) :
    let a := source₀ u
    let w0 := reportPathSlot (fan S) T a.2.val.1 a.1 a.2.val.2
    occurrencePair reports u = (code a.2.val.2.1, if (tag₀).words.localUse (pathEdges slot path)
      (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 then 2^a.2.val.2.2.val else 0) := by
  refine occurrencePair_pathUse p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank origin code
    siteID edgeID portID chan₀ group₀ boxSlot offset physical owner team current reports cells grouped ?_ u
  intro j h i
  exact C.wiredSeed_sourceObserved p fit W position code siteID edgeID portID table words good seeds number
    free count y hy pos hp q z slot path bank origin boxSlot offset physical j h i (passing j h i)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenNumberedSeedObserved.lean
section

/-! # All copied parameter observations on one frozen numbered history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP Site.Lineage
open Diagonal.ExternalSew.RowTrace EnrichedOuter EnrichedOuter.Boundary BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
local_atom "ok₀" => EnrichedOuter.Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*inputBlockWidth r (k+1) axes d) (shape := boundary S (d+1)) (w := w) budget
local_atom "leaf₀" => seedMember (G := G₀) (order := order) (copies := copies) (budget := budget) S position table words good
local_atom "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local_atom "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local_atom "grid₀" => seedBundle G₀ axes d order position copies
local_atom "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words
local_atom "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D := D) d))
local_atom "dir₀" => C.privateSiteRows key₀ seeds
local_atom "port₀" => privatePorts S key₀
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "src₀" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf₀ rfl
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (seedState S (tapeTemplate p fit pins) d order position copies table words) good) C.machine.epoch T).Index) (z : Fin ((fan S)^T) → Fin copies → W.Hidden position)
local_atom "state₀" => ((packHistory (Pack := Admissible ok₀) (K := fan S) leaf₀ C.machine.epoch T).term q).val
local_atom "last₀" => C.machine.terminalPrivatePrograms dir₀ number leaf₀ prog₀ q
local_atom "net₀" => EnrichedTape.network p fit position free count C.machine leaf₀ rfl q
local_atom "prog₁" => enrichedSewnPrograms G₁ axes d order position count C.machine leaf₀ rfl
  (Flat.portRows T (port₀ T)) hp q last₀
/-- Use the row-major nested team enumeration of the terminal tagged replay. -/
noncomputable local instance frozenNumberedPowerTeams {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

local_atom "terminal₀" => EnrichedOuterReplay.terminal C.machine y hy pos leaf₀ src₀ q z
local_atom "edges₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (state₀).rows.edge
local_atom "ports₁" => finProdFinEquiv.toEmbedding

variable {cn cd blocks cb ch ck cs cells : ℕ} {cell : (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q).Site → Fin cells}
    (slot : LiveBit (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell ↪ BorderVNP.Cube.Physical.Slot cn cd blocks (ch*cb))
    (path : Physical.Path (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))


open EnrichedTape DiagonalTallyCellReports
attribute [local instance] WiredWitness.reportDeckEq

/-- The actual report record at each original retained host certifies all
parameter-place observations of the numbered ledger on this same path. -/
theorem Compiled.frozenNumberedSeedObserved {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters)
    {N : ℕ} (origin : Fin N ≃ Fin ((fan S)^T) × (Fin axes → Deck (d+2))) (boxSlot offset : Fin N → ℕ)
    (physical : Fin N → ℕ → Bool)
    (received : ∀ j,C.sourceRecordAt p fit W position (param.toEmbedding.trans Fin.valEmbedding) siteID edgeID portID
      table words good seeds number free count hp q z slot path bank origin boxSlot offset physical l j
      ((enrichedOuterHosts C.machine leaf₀ q).site ⟨(origin j).1,(origin j).2⟩)) :
    EnrichedTape.SeedReportObserved (l := l) p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z
      slot path bank origin param siteID edgeID portID chan₀ group₀ boxSlot offset physical := by
  intro j h i
  let code := param.toEmbedding.trans Fin.valEmbedding
  have passed := C.passingSeedAt_of_source p fit W position code siteID edgeID portID table words good seeds number
    free count y hy pos hp q z slot path bank origin boxSlot offset physical j (received j) h i
  exact C.wiredSeed_sourceObserved p fit W position code siteID edgeID portID table words good seeds number
    free count y hy pos hp q z slot path bank origin boxSlot offset physical j h i passed

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCheckedBirthWindow.lean
section

/-! # Original work and observations inside a passing physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing CellAddresses BottomReports Inherited Site.Programs Diagonal.CellEntries CellSparse
open DiagonalTallyCellReports DeckGrid.WiredWitness
open scoped Classical
open private bits_left from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
open private read_prefix off_fits from OAI.Computability.BorderVNP.PackedCompleteInnerHistory

variable {D N₀ ns ne np n d blocks b h K s : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {widths : P → ℕ} (N : Network D P widths) (cell : N.Site → Fin N₀)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports widths)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin N₀) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (ok : CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model q raw)

local_atom "size" => placedSize N state
local_atom "supply" => pathSupply N cell edgeID portID owners slot ports
local_atom "z₀" => extractBottom N cell siteID size owners slabs mult
  (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j) q raw
local notation3 (prettyPrint := false) "g₀" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "u₀" c => privateStaging N cell size c (raw c)
local_atom "path₀" => rawPath N cell edgeID state owners q raw

include ok in
/-- Read the successful original observation on this precise recovered routed
path, using the original work in the raw physical cell before picking its report. -/
theorem CorePassed.raw_birth_observed (v : N.Site) :
    let L := state v
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast L.size
    let work := rawBirth N cell siteID state raw v
    (L.birth.observe (bits work (L.retention.readInput input))).isSome = true := by
  intro L input work
  let c := cell v
  let u : {v : N.Site // cell v=c} := ⟨v,rfl⟩
  let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z₀ q c (g₀ c) u
  let localInput := Placement.canonical N cell c edgeID portID u (g₀ c) (supply q c) ∘ Fin.cast L.size
  obtain ⟨alive,placed⟩ := ok.2 c u
  have same : work = read.work :=
    (congrArg L.originalWord placed).trans (L.originalWord_complete localInput read.work)
  have observed := (read.read read.work read.observations read.chosen).mpr ⟨alive,rfl,rfl⟩
  have localWords : localInput = input := by
    change (inputWords N edgeID portID v (localWire N cell edgeID portID owners supply q c (g₀ c) u)
      (localPort N cell edgeID portID owners supply q c u)) ∘ Fin.cast L.size = _
    rw [localWire_path,localPort_path]
  rw [same,←localWords,observed]
  rfl

/-- Every original work bit is read from its physical site interval in the
whole cell bank, including when the validator has appended the report tape. -/
theorem raw_birth_lookup (v : N.Site) (supplyBits : Fin (suppliedSize N cell (cell v)) → Bool)
    (tail : List Bool) (k : Fin (state v).birth.work) :
    let c := cell v
    let physical := bank N cell c size (g₀ c) (u₀ c) supplyBits ++ tail
    lookup physical (siteBase N cell c siteID size ⟨v,rfl⟩ + k.val) =
      rawBirth N cell siteID state raw v k := by
  intro c physical
  let u : {j : N.Site // cell j=c} := ⟨v,rfl⟩
  let L := state v
  let i := (k.castLE L.retention.work_le).castAdd L.program.incoming
  have bound := (Nat.add_lt_add_left i.isLt (siteBase N cell c siteID size u)).trans_le
    (off_fits N cell c siteID (fun j => (state j).program) u)
  exact (read_prefix N cell c (fun j => (state j).program) (g₀ c) (u₀ c) supplyBits tail _ bound).trans
    (site_at N cell c size siteID (g₀ c) (u₀ c) supplyBits u i)

include birthWidth in
/-- Each retained original verifier copy reads its actual physical private
region, including all staged uses, and its independent bottom digits. The
extra tape and the pulled-back incidence inputs may be arbitrary here. -/
theorem raw_birth_copy_window (j : J) (tail : List Bool)
    (input : Fin (state (host j)).birth.incoming → Bool) :
    let v := host j
    let c := cell v
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let physical := lookup (bank N cell c size (g₀ c) (u₀ c) (supply q c) ++ tail)
    let original := bits (rawBirth N cell siteID state raw v) input
    (∀ (i : Fin (mult j)) (k : Fin (slabs j).stride),
      physical (base+i.val*(slabs j).stride+k.val) = original (i.val*(slabs j).stride+k.val)) ∧
    (∀ (i : Fin (mult j)) (k : Fin (slabs j).guessed),
      original (i.val*(slabs j).stride+k.val)=z₀ j i k) := by
  intro v c base physical original
  have digit {k : ℕ} (hk : k < (slabs j).stride) (i : Fin (mult j)) :
      i.val*(slabs j).stride+k < (state v).birth.work := by
    rw [birthWidth]
    exact (Nat.add_lt_add_left hk _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt)
  constructor
  · intro i k
    let a : Fin (state v).birth.work := ⟨_,digit k.isLt i⟩
    rw [Nat.add_assoc]
    exact (raw_birth_lookup N cell siteID state raw v (supply q c) tail a).trans
      (bits_left (rawBirth N cell siteID state raw v) input a).symm
  · intro i k
    have hs : k.val < (slabs j).stride := by
      have fit := (slabs j).fineFits
      have hk := k.isLt
      simp only [Slab.stride,Slab.orig,bottomStride]
      omega
    let a : Fin (state v).birth.work := ⟨_,digit hs i⟩
    have eq := extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw v j rfl i k
    rw [extendWork,dite_eq_left a.isLt] at eq
    exact (bits_left (rawBirth N cell siteID state raw v) input a).trans eq

include ok in
/-- A full returning private core and a physically passing checked report
supply the immutable observation and every rebased report row of this original
host on the decoded path. The original work is read from the actual raw bits. -/
noncomputable def CorePassed.retainedReport (j : J) (D₀ : Directory) (b₀ : Bundle)
    {l : ReportLayout} (out : ReportCell l) (preRows postRows : List Bundle)
    (record : ReportBundle) (before after : List ReportBundle) (parts : out.bundles=before++record::after)
    (prefixCount : (preRows.map Bundle.useBits).sum=(before.map ReportBundle.useCount).sum) :
    let v := host j
    let c := cell v
    let pre := bank N cell c size (g₀ c) (u₀ c) (supply q c)
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast (state v).size
    let original := bits (rawBirth N cell siteID state raw v) ((state v).retention.readInput input)
    pre.length=out.privateWires+out.supplied →
    b₀.header.boxBase=base ∧ b₀.header.orig=(slabs j).orig ∧ b₀.header.cap=(slabs j).capReport ∧
      b₀.header.copies=mult j →
    ∀ obs, (appendRows D₀ (supplements (pre.length+l.gadgets*l.countWidth) (preRows++b₀::postRows))).guardedObservations
      (lookup (pre++out.bits))=some obs →
    SeedBirthReceipt (mult j) base (slabs j) (state v).birth b₀.factors record (lookup (pre++out.bits)) (z₀ j) l original := by
  intro v c pre base input original extent header obs accepted
  obtain ⟨window,digits⟩ := raw_birth_copy_window N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
    q raw j out.bits ((state v).retention.readInput input)
  exact SeedBirthReceipt.ofDirectory record out before after parts pre extent D₀ preRows postRows b₀ header rfl prefixCount
    accepted (z₀ j) original window digits
    (CorePassed.raw_birth_observed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports
      number tags model q raw ok v)

include ok in
/-- Obtain the receipt at any original row of the decoded stable global
directory. Its chronological neighbors and cursor follow from the original
row enumeration, also when two bundles have identical contents. -/
theorem CorePassed.groupedSeedReport {M₀ : ℕ} (origin : Fin M₀ → J) (j : Fin M₀)
    (D₀ : Directory) (source : Fin M₀ → Bundle) (record : Fin M₀ → ReportBundle)
    {l : ReportLayout} (out : ReportCell l) (width : ∀ a,(record a).useCount=(source a).useBits) :
    let v := host (origin j)
    let c := cell v
    let pre := bank N cell c size (g₀ c) (u₀ c) (supply q c)
    let base := siteBase N cell c siteID size ⟨v,rfl⟩
    let sourceRows := BundleDirectory.sourceRows (fun a => cell (host (origin a))) c.val
    let input := inputWords N edgeID portID v (pathEdges slot path₀ v) (fun f => ports f.val) ∘ Fin.cast (state v).size
    let original := bits (rawBirth N cell siteID state raw v) ((state v).retention.readInput input)
    out.bundles=sourceRows.map record → pre.length=out.privateWires+out.supplied →
    (source j).header.boxBase=base ∧ (source j).header.orig=(slabs (origin j)).orig ∧
      (source j).header.cap=(slabs (origin j)).capReport ∧ (source j).header.copies=mult (origin j) →
    ∀ obs, (appendRows D₀ (supplements (pre.length+l.gadgets*l.countWidth) (sourceRows.map source))).guardedObservations
      (lookup (pre++out.bits))=some obs →
    Nonempty (SeedBirthReceipt (mult (origin j)) base (slabs (origin j)) (state v).birth (source j).factors (record j)
      (lookup (pre++out.bits)) (z₀ (origin j)) l original) := by
  intro v c pre base order input original grouped extent header obs accepted
  have member : j ∈ order := BundleDirectory.mem_sourceRows.mpr rfl
  obtain ⟨prior,later,split⟩ := List.append_of_mem member
  have parts : out.bundles=prior.map record++record j::later.map record := by
    rw [grouped,split,List.map_append,List.map_cons]
  have sizes : ((prior.map source).map Bundle.useBits).sum=((prior.map record).map ReportBundle.useCount).sum := by
    simp only [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun _ _ => (width _).symm)
  refine ⟨CorePassed.retainedReport N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number
    tags model q raw ok (origin j) D₀ (source j) out (prior.map source) (later.map source) (record j)
    (prior.map record) (later.map record) parts sizes extent header obs ?_⟩
  simpa only [split,List.map_append,List.map_cons] using accepted

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSeedReportSource.lean
section

/-! # The source record of each original verifier on a genuine routed core -/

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
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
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
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := w) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local_atom "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => C.machine
local_atom "rows" => C.privateSiteRows key seeds
local_atom "oldPorts" => privatePorts S key
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      C.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network p fit position free count M leaf rfl q
local_atom "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local_atom "lastProgs" => C.machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local_atom "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local_atom "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local_atom "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)


open BorderVNP.Cube.Physical BorderVNP.Cube GridHosts CellAddresses BottomReports DiagonalTallyCellReports CellSparse
open Packing.Inherited.Site.Programs

local_atom "edge₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port₁" => finProdFinEquiv.toEmbedding
local_atom "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local_atom "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (GridHosts.tileCount (Fintype.card (Cube D)) d)))
local_atom "birthWidth₀" => frozenSigned_birthWidth p fit W position code sites edges ports table
  C words good seeds free count pos num hp q
local_atom "model₀" => frozenSigned_tagModels p fit W position code sites edges ports table
  C words good seeds free count y hy pos num hp q
local_atom "tags₀" => fun c =>
  @Tracked.tags _ _ _ (Port (fan S) (Fin copies × Unit) T) _ _
    (Replay.batchFinite (fan S) (Fin copies × Unit) T) inferInstance _ _
    (EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden c))
local_atom "size" => placedSize net programs

/-- A routed core and the physically ordered returning reports yield the actual
source record for every original seed. It suffices to read each bundle's true
offset, actual pre-call bank size and augmented guard on its receiving cell. -/
theorem frozenSigned_reportSource {countCells numSites cn cd blocks cb ch ck cs nrows : ℕ} {Team : Type}
    (cell : (net).Site → Fin countCells) (siteID : (net).Site ↪ Fin numSites)
    (owners : (Packet cn cd blocks → Selector cn ck ch) → Fin cd → Team)
    (slot : LiveBit net cell ↪ Physical.Slot cn cd blocks (ch*cb))
    (bank : Ports (fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d))
    (routed : Routed (b:=cb) (s:=cs) owners) (raw : (c : Fin countCells) → Fin (externalBase net cell c size) → Bool)
    (origin : Fin nrows ≃ Fin ((fan S)^T) × (Fin axes → Deck (d+2))) (boxSlot offset : Fin nrows → ℕ)
    {l : ReportLayout} (out : Fin countCells → ReportCell l) (D₀ : Fin countCells → CellSparse.Directory) :
    let supply := pathSupply net cell edge₁ port₁ owners slot bank
    let home := fun j => cell (host (origin j))
    let pre := fun c => CellAddresses.bank net cell c size (privateWires net cell size c (raw c))
      (privateStaging net cell size c (raw c)) (supply routed c)
    let physical := fun j => lookup (pre (home j) ++ (out (home j)).bits)
    let originalRow := fun j => W.seedUseBundle position code sites edges ports chan₀ group₀ (origin j).2
      (boxSlot j) (offset j) copies (lookup (pre (home j)))
    let bundle := fun j => W.seedCoreBundle position code sites edges ports (origin j).2 (boxSlot j) (offset j) copies
    let z := extractBottom net cell siteID size owners slabs (fun _ => copies)
      (fun _ j => retainedLocation net programs host slabs (fun _ => copies) birthWidth₀ j) routed raw
    let a := rawPath net cell edge₁ programs owners routed raw
    CorePassed net cell siteID edge₁ port₁ programs host slabs (fun _ => copies) birthWidth₀ owners slot bank num tags₀ model₀ routed raw →
    (∀ c,(out c).bundles=(BundleDirectory.sourceRows home c.val).map originalRow) →
    (∀ c,(pre c).length=(out c).privateWires+(out c).supplied) →
    (∀ j,offset j=siteBase net cell (home j) siteID size ⟨host (origin j),rfl⟩) →
    (∀ c, ∃ os,(appendRows (D₀ c) (supplements ((pre c).length+l.gadgets*l.countWidth)
      ((BundleDirectory.sourceRows home c.val).map bundle))).guardedObservations (lookup (pre c++(out c).bits))=some os) →
    ∀ j,C.sourceRecordAt p fit W position code sites edges ports table words good seeds (num ∘ pos) free count
      hp q (hidden z) slot a bank origin boxSlot offset physical l j (host (origin j)) := by
  intro supply home pre physical originalRow bundle z a core grouped extent base accepted j
  let row := fun j : Fin nrows => W.seedUseBundle position code sites edges ports chan₀ group₀ (origin j).2
      (boxSlot j) (offset j) copies (physical j)
  let v := host (origin j)
  let c := home j
  let fine := W.seedSlab position code sites edges ports (origin j).2
  have sizes (i : Fin nrows) : (row i).useCount=(bundle i).useBits :=
    W.seedUseBundle_count position code sites edges ports chan₀ group₀ (origin i).2
      (boxSlot i) (offset i) copies (physical i)
  have sameRows : row=originalRow := by
    funext t
    let vt := host (origin t)
    let ct := cell vt
    let L := programs vt
    have width : copies*(W.seedSlab position code sites edges ports (origin t).2).stride ≤ size vt :=
      (Eq.mp (congrArg (fun n => n ≤ size vt) (birthWidth₀ (origin t)))
        (L.retention.work_le.trans (Nat.le_add_right _ _)))
    have site := siteBase_fits net cell ct siteID size ⟨vt,rfl⟩
    have cap : externalBase net cell ct size ≤ (pre ct).length := by
      simp only [pre,CellAddresses.bank,List.length_append,List.length_ofFn,externalBase]
      omega
    apply W.seedUseBundle_append
    rw [base t]
    exact (Nat.add_le_add_left width _).trans (site.trans cap)
  have typedRows : (out c).bundles=(BundleDirectory.sourceRows home c.val).map row := by
    rw [sameRows]
    exact grouped c
  obtain ⟨os,returned⟩ := accepted c
  have result := CorePassed.groupedSeedReport net cell siteID edge₁ port₁ programs host slabs
    (fun _ => copies) birthWidth₀ owners slot bank num tags₀ model₀ routed raw core origin j (D₀ c) bundle row (out c)
    sizes typedRows (extent c) ⟨base j,rfl,rfl,rfl⟩ os returned
  let input := inputWords net edge₁ port₁ v (pathEdges slot a v) (fun f => bank f.val) ∘ Fin.cast (programs v).size
  let work := rawBirth net cell siteID programs raw v
  let original := Inherited.bits work ((programs v).retention.readInput input)
  have sameBirth : (programs v).birth=(baseProg (origin j).2).birth :=
    (M).terminalPrivatePrograms_birth rows (num ∘ pos) leaf baseProg q (origin j).1 (origin j).2
  have actual : (programs v).birth=W.seedBorn position code sites edges ports chan₀ group₀ (origin j).2 copies := sameBirth
  have guesses (i : Fin copies) : ((guessedWords (W.routedFine position) (GridPlacement.cell position W.route)
      (origin j).2 edges).symm (hidden z (origin j).1 i (origin j).2)) = z (origin j) i := by
    rw [W.bottomChoicesEquiv_read position edges slabs (fun _ => rfl),Equiv.symm_apply_apply]
    rfl
  have chosen : (fun i => (guessedWords (W.routedFine position) (GridPlacement.cell position W.route)
      (origin j).2 edges).symm (hidden z (origin j).1 i (origin j).2)) = z (origin j) := funext guesses
  refine ⟨work,?_⟩
  let x := atPathHost net slot a bank v
  have sameInput : (inputWords net edge₁ port₁ v (fun u => x.edges u.val) (fun u => x.ports u.val)
      ∘ Fin.cast (programs v).size) = input := by
    have wires : (fun u : Incident net v => x.edges u.val) = pathEdges slot a v := funext (atPathHost_edges net slot a bank v)
    rw [wires]
    rfl
  change Nonempty (W.CheckedBirthData position code sites edges ports chan₀ group₀ (origin j).2
    (physical j) (boxSlot j) (offset j) (hidden z (origin j).1) l
    (Inherited.bits work ((programs v).retention.readInput _)))
  rw [sameInput]
  unfold WiredWitness.CheckedBirthData
  rw [chosen,←actual]
  let family (atBase : ℕ) := Nonempty (WiredWitness.SeedBirthReceipt copies atBase fine
    (programs v).birth (bundle j).factors (row j) (physical j) (z (origin j)) l original)
  exact (congrArg family (base j)).mpr result

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReportReaders.lean
section

/-! # The signed report readers of the selected geometric history -/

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
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (parameters : RoutingISA.SignedTaskArena.Parameters)
    (param : PairedParameters k s ≃ Fin parameters.parameters)
    (scalar : Gadget ≃ Fin parameters.report.gadgets)
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "code" => param.toEmbedding.trans Fin.valEmbedding
local_atom "num" => scalar.toEmbedding.trans Fin.valEmbedding
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local_atom "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local_atom "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local_atom "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q

local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : ℕ)
local_atom "chart" =>
  reportLayout (task).before (task).after frame
    (RoutingOutputs.controlsBase origin (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" =>
  (descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order).trans
    (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding


open BorderVNP.Cube.Physical.NativeLedger EnrichedTape
attribute [local instance] WiredWitness.reportDeckEq

/-- The nested row-major team indices of this same signed execution. -/
noncomputable local instance frozenLedgerTeams {q₀ m₀ t₀ : ℕ} : Fintype (Port q₀ (Fin m₀ × Unit) t₀) :=
  Replay.batchFinite q₀ (Fin m₀ × Unit) t₀

local_atom "coreRows" => fun c : Fin (B).cells =>
  (BundleDirectory.sourceRows home c.val).map (fun j => W.seedCoreBundle position code sites edges ports
    (bundleIdx j).2 (sourceSlot j) (boxStart j) copies)
local notation3 (prettyPrint := false) "rr(" v ")" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame)
  (fun _ => origin) (v).val
variable (pin : Ports (fun _ : FreeBlock R (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
    GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "sourceCell(" v "," raw "," j ")" => (rr(v)).assignedAt net (B).cell (B).siteID
  (B).edgeID (B).portID (B).programs (B).owners (B).slot pin (B).owner coreRows (v).val raw (j).1 (j).2
local notation3 (prettyPrint := false) "atReport(" v "," v0 ")" => (rr(v)).reportedWithTape tape start v0
local notation3 (prettyPrint := false) "stages(" v "," raw "," c ")" => CellAddresses.bank net (B).cell c charges
  (privateWires net (B).cell charges c ((raw) c)) (privateStaging net (B).cell charges c ((raw) c))
  (pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin (v).val c)
local notation3 (prettyPrint := false) "currentPath(" v "," raw ")" => rawPath net (B).cell (B).edgeID (B).programs (B).owners (v).val raw
local_atom "stageWidth" => plan.signedCore_widths p fit W position code sites edges ports
  table words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "assignment(" v "," raw ")" => extractBottom net (B).cell (B).siteID charges (B).owners
  slabs (fun _ => copies) (fun _ j => retainedLocation net (B).programs host slabs (fun _ => copies) stageWidth j) (v).val raw
local notation3 (prettyPrint := false) "traced(" v "," raw ")" =>
  EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden (assignment(v,raw)))
local notation3 (prettyPrint := false) "numTags(" v "," raw ")" => numberTables param scalar (traced(v,raw)).tags
local notation3 (prettyPrint := false) "numWords(" v "," raw ")" => (traced(v,raw)).words.number
  (SewnTape.teamNumber (fan S) T copies R count) param scalar
local notation3 (prettyPrint := false) "members(" v ")" => (t : Fin (R+1)) × Fin ((rr(v)).cells t).length

/-- Every published report cell was visited by the actual owner on this returned path. -/
theorem signedReportVisitOwner (v : (B).Route cube.width) (raw : (B).Bank) (j : members(v)) :
    pathCellOwner (packed).label ((B).owners v.val.1) (currentPath(v,raw)) ((rr(v)).order j)=j.1 :=
  plan.signedReceivedRows_owner p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame) (fun _ => origin) v.val j.1 j.2

local notation3 (prettyPrint := false) "visitOwner(" v "," raw ")" => plan.signedReportVisitOwner p fit W position
  parameters param scalar sites edges ports table words good seeds free count pos hp q cube α ξ calibrated lit hd number
  arenaBase profileBits frame origin v raw
/-- The complete operand readers on the actual frozen packet, at its real returned team and cell order. -/
noncomputable abbrev signedReportReaderAt (v : (B).Route cube.width) (raw : (B).Bank) (t : Fin (R+1)) :=
  (rr(v)).pathReportReaders (N := net) («cell» := (B).cell) (l := chart) («B» := Nat.clog 2 (r*(2*k+1)+1))
    (B).slot (numTags(v,raw)) pin (numWords(v,raw)) (packed).label ((B).owners v.val.1) (currentPath(v,raw))
    (visitOwner(v,raw)) tape start t

local_atom "growth" => plan.signedCore_wellFormed p fit W position code sites edges ports
  table words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local_atom "tagAgreement" => plan.signedCore_model p fit W position code sites edges ports
  table words good seeds free count y hy pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "recordsAt(" v "," raw ")" => fun j : Fin (deliveries).entries =>
  CellSparse.lookup (stages(v,raw,home j) ++ (atReport(v,home j)).bits)

local notation3 (prettyPrint := false) "assignedSources(" v "," raw ")" => fun j : members(v) => sourceCell(v,raw,j)
local notation3 (prettyPrint := false) "frozenBase(" v "," raw ")" => (rr(v)).reportSourceBank
  (assignedSources(v,raw)) home
local notation3 (prettyPrint := false) "retained(" banks ")" => W.retainedBundle (copies:=copies) position bundleIdx
  code sites edges ports ch gp sourceSlot boxStart banks

/-- Appending the reported tally preserves the chosen parameter digit from each original work slab. -/
private theorem signedLedgerBank (v : (B).Route cube.width) (raw : (B).Bank) (j : Fin (deliveries).entries) :
    retained(recordsAt(v,raw)) j = retained(frozenBase(v,raw)) j := by
  let dir := B
  let rc := rr(v)
  let src := fun j : members(v) => sourceCell(v,raw,j)
  let cores := coreRows
  let out := rc.reportedWithTape tape start
  let pre := fun c : Fin dir.cells => stages(v,raw,c)
  let primal := fun j : Fin (deliveries).entries => CellSparse.lookup (pre (home j))
  let actual := recordsAt(v,raw)
  have bankEq : rc.reportSourceBank src home = primal :=
    funext (rc.sourceBank_assignedAt net dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners dir.slot
      pin dir.owner cores v.val raw home)
  change retained(actual) j = retained(rc.reportSourceBank src home) j
  rw [bankEq]
  exact W.retainedBundle_host_bank_append position bundleIdx code sites edges ports ch gp sourceSlot boxStart
      net dir.cell dir.siteID dir.programs host stageWidth (fun c => privateWires net dir.cell charges c (raw c))
      (fun c => privateStaging net dir.cell charges c (raw c))
      (pathSupply net dir.cell dir.edgeID dir.portID dir.owners dir.slot pin v.val) (fun _ => rfl)
      (fun c => (out c).bits) j

/-- The physical size fields span the private word and supplied boundary of exactly this staged cell. -/
private theorem signedLedgerExtent (v : (B).Route cube.width) (raw : (B).Bank) (j : members(v)) :
    (((rr(v)).cells j.1).get j.2).privateWires+(((rr(v)).cells j.1).get j.2).supplied =
      (sourceCell(v,raw,j)).privateWires+(sourceCell(v,raw,j)).boundary.length :=
  (B).received_extent (rr(v)) pin coreRows (v,raw) j.1 j.2
    (plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free
      count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame)
      (fun _ => origin) v.val j.1 j.2)

local notation3 (prettyPrint := false) "lengthsAt(" v "," raw ")" => signedLedgerExtent plan p fit W position
  parameters param scalar sites edges ports table words good seeds free count pos hp q cube α ξ calibrated lit hd number
  arenaBase profileBits frame origin pin v raw
local notation3 (prettyPrint := false) "sameAt(" v "," raw ")" => signedLedgerBank plan p fit W position
  parameters param scalar sites edges ports table words good seeds free count pos hp q cube α ξ calibrated lit hd number
  arenaBase profileBits frame origin pin tape start v raw

/-- Reconstruct each original birth receipt on its actual augmented bank, then carry the observed digits
through the compiled path to the numbered power occurrences. -/
private theorem signedObservedPowers {w₀ order₀ : ℕ} (v : (B).Route cube.width) (raw : (B).Bank)
    (pass : ∀ j : members(v), (sourceCell(v,raw,j)).Passing w₀ order₀)
    (ret : ∀ j : members(v), ∃ time, (sourceCell(v,raw,j)).Returns w₀ order₀ (atReport(v,(rr(v)).order j)) time)
    : EnrichedTape.SeedReportObserved (l:=chart) p fit W position free count M leaf rfl y hy pos hp.block q
      (hidden (assignment(v,raw))) (B).slot (currentPath(v,raw)) pin bundleIdx param sites edges ports ch gp
      sourceSlot boxStart (recordsAt(v,raw)) := by
  let dir := B
  let rc := rr(v)
  let src := fun j : members(v) => sourceCell(v,raw,j)
  let cores := coreRows
  let out := rc.reportedWithTape tape start
  let pre := fun c : Fin dir.cells => stages(v,raw,c)
  let primal := fun j : Fin (deliveries).entries => CellSparse.lookup (pre (home j))
  let actual := recordsAt(v,raw)
  let stored := plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame) (fun _ => origin) v.val
  have bankEq : rc.reportSourceBank src home = primal :=
    funext (rc.sourceBank_assignedAt net dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners dir.slot
      pin dir.owner cores v.val raw home)
  have grouped := W.returned_seed_rows position bundleIdx code sites edges ports ch gp sourceSlot boxStart rc tape start
    src (fun _ => rfl) pass ret home (fun _ _ => false) (fun _ => rfl) (fun j => stored j.1 j.2)
  rw [bankEq] at grouped
  let baseDir := fun c : Fin dir.cells => FinalCell.directory dir.owner net (fun x => (dir.cell x).val)
    dir.siteID dir.edgeID dir.portID (fun x => (dir.programs x).program) c.val (rc.countReports net dir.cell dir.programs c)
  have checked (c : Fin dir.cells) := rc.returnedCertificate_assignedAt net dir.cell dir.siteID dir.edgeID dir.portID
    dir.programs dir.owners dir.slot pin dir.owner cores v.val raw tape start pass ret c
  have originalCore := dir.corePassed_of_received rc pin cores (v,raw) host slabs (fun _ => copies) stageWidth num
    (fun z => (EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden z)).tags)
    tagAgreement (fun x => (growth x).1) (fun x => (growth x).2.1) (fun x => (growth x).2.2.1) pass
  have observations := frozenSigned_reportSource p fit W position code sites edges ports table C words good seeds
    free count y hy pos num hp q dir.cell dir.siteID dir.owners dir.slot pin v.val raw bundleIdx sourceSlot boxStart out
    baseDir originalCore grouped (dir.returnedBank_extent rc pin cores (v,raw) tape start (lengthsAt(v,raw)))
    (fun _ => rfl) (fun c => ⟨_,checked c⟩)
  exact (C).frozenNumberedSeedObserved (l:=chart) p fit W position sites edges ports table
    words good seeds (num ∘ pos) free count y hy pos hp q (hidden (assignment(v,raw))) dir.slot (currentPath(v,raw))
    pin param bundleIdx sourceSlot boxStart actual observations

include cursor in
/-- The augmented private checker, the ordered report writer, and the
selected owner's tally supply these readers on one and the same native path. -/
noncomputable def signedReportReaders {w₀ order₀ : ℕ} (v : (B).Route cube.width) (raw : (B).Bank)
    (pass : ∀ j : members(v), (sourceCell(v,raw,j)).Passing w₀ order₀)
    (ret : ∀ j : members(v), ∃ time, (sourceCell(v,raw,j)).Returns w₀ order₀ (atReport(v,(rr(v)).order j)) time)
    (t : Fin (R+1)) :
    plan.signedReportReaderAt p fit W position parameters param scalar sites edges ports table words good seeds
      free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin pin tape start v raw t := by
  let rc := rr(v)
  exact EnrichedTape.recoveredTermReaders (l:=chart) p fit W position free count M leaf rfl y hy pos hp.block q
    B (packed).label v raw pin rc param scalar bundleIdx sites edges ports ch gp sourceSlot boxStart
    (fun _ _ => false) host stageWidth (fun x => (growth x).1) (fun x => (growth x).2.1)
    (fun x => (growth x).2.2.1) tape start cursor tagAgreement pass ret (lengthsAt(v,raw))
    (fun j => plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free
      count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits
      (fun _ => frame) (fun _ => origin) v.val j.1 j.2) (visitOwner(v,raw)) (recordsAt(v,raw)) (sameAt(v,raw))
    (signedObservedPowers plan p fit W position parameters param scalar sites edges ports table words good seeds
      free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin pin tape start
      v raw pass ret) t

local notation3 (prettyPrint := false) "batchCells(" v "," raw ")" =>
  (rr(v)).assigned net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot pin (B).owner
    coreRows (v).val raw
local notation3 (prettyPrint := false) "returnedProposal(" v "," raw "," pass ")" =>
  ((rr(v)).physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot pin
    (B).owner coreRows (v).val raw (rr(v)).cells (fun _ => rfl)).symm
    (DiagonalTallyCellReports.canonicalReports (batchCells(v,raw)) pass)

include cursor in
/-- On the canonical inverse, the only hypothesis is that the decoded batch
passed. Its actual native report tape supplies each individual returning cell. -/
noncomputable def signedCanonicalReportReaders {w₀ order₀ : ℕ} (v : (B).Route cube.width) (raw : (B).Bank)
    (pass : ∀ u c, c ∈ batchCells(v,raw) u → c.Passing w₀ order₀) (t : Fin (R+1)) :
    plan.signedReportReaderAt p fit W position parameters param scalar sites edges ports table words good seeds
      free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin pin
      ((rr(v)).sourceReportStream (returnedProposal(v,raw,pass))) (fun _ => 0) v raw t := by
  let rc := rr(v)
  have passes := rc.assignedAt_passing net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot
    pin (B).owner coreRows v.val raw pass
  have returns := rc.canonical_individual_returns net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners
    (B).slot pin (B).owner coreRows v.val raw pass
  exact plan.signedReportReaders p fit W position parameters param scalar sites edges ports table words good seeds
    free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin pin
    (rc.sourceReportStream (returnedProposal(v,raw,pass))) (fun _ => 0) cursor v raw passes returns t

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedRetainedPacket.lean
section

/-! # Original packet readback across the entire signed routing and report prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Packing Packing.RoutingOutputs PackedHistoryCircuit FiniteEvaluator DiagonalTallyAllocation
open DiagonalTallyCellReports CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry.History.Native

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {origin cables cells entries desc gap next rect team offsets live ports bundles b : ℕ}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {before placed : Memory w} (rows : List Directory.Row) (V : SignedPrep.Visits id pub mac s m)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
local_atom "frame₀" => readings pub 0
local_atom "ctl₀" => controlsBase origin cables cells entries rect
local_atom "H" => a.openInputs team frame₀ offsets ctl₀ live ports bundles b owner header
local_atom "initial" => readings (Directory.ISA.publish placed frame₀ next rows)
variable (slots : (privateLayout (readings pub 0) origin cables cells entries desc gap).Image
      (readings before) entries (readings placed))
    (lower : readings pub 0+112≤next) (space : next+7*rows.length≤origin)
    {written : ℕ → ℕ} (retained : CubeAllocation.HostRetention a.cube (readings pub 0)
      (readings (Directory.ISA.publish placed (readings pub 0) next rows)) written (readings V.owned.val.2.2))
    (position : OpenSuffix.Placement (a.openInputs team (readings pub 0) offsets (controlsBase origin cables cells entries rect) live ports bundles b owner header) a.cube a.before (readings pub 0) (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team (readings pub 0) offsets (controlsBase origin cables cells entries rect) live ports bundles b owner header) (readings pub 0) (readings V.owned.val.2.2) w)

include slots lower space retained position ready in
/-- Every word from the signed public packet survives the private-slot writer,
seven-word demand compaction, checked schedule/ownership and all four control
passes. The address is compared to the original geometry result, before all
route and private assignments. -/
theorem signed_geometry_word_on_visits (z : ℕ) (lo : ctl₀+37≤z) (hi : z<a.cube.header.header) :
    V.controls.val.2.2 z=before z := by
  have start : origin ≤ ctl₀ := by dsimp only [controlsBase,bases]; omega
  have control : ctl₀+(z-ctl₀)=z := by omega
  have raw := directoryPublished_control (live:=rect) rows slots lower space (z-ctl₀)
  change Directory.ISA.publish placed frame₀ next rows (ctl₀+(z-ctl₀)) = before (ctl₀+(z-ctl₀)) at raw
  rw [control] at raw
  have h := congrFun ((OpenSuffix.run (H) ready).sound V.controls.property).2 z
  change readings V.controls.val.2.2 z=(H).image frame₀ (readings V.owned.val.2.2) z at h
  have frame : frame₀+112≤z := by omega
  have openWord := a.open_image_low owner header position z (hi.trans_le a.open_table_order.1) (by omega)
  apply Fin.ext
  exact (h.trans openWord).trans ((retained.lower z hi (by omega) (by omega)).trans (congrArg Fin.val raw))

include slots lower space retained position ready in
/-- At the actual report return, each original descriptor, public geometry
block and reserved triple still equals the data emitted by the geometry DAG.
The reported counts and use digits can be arbitrary. -/
theorem signed_report_packet_on_visits {O : Type} {P : Placed O} {g last description : ℕ}
    {l : ReportLayout} {reports : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    (source : CellMemory P g last (readings before))
    (allocated : ReportAllocation a.before a.after banks l reports q)
    (seed : PreparedReportInput pub V.controls.val.2.2 reports q description)
    (bank : a.cube.header.header ≤ banks.bankStart)
    (descriptors : ctl₀+37≤P.descriptorBase ∧ last≤a.cube.header.header)
    (publicRange : ctl₀+37≤P.publicBase ∧ P.publicBase+((Supplement.prefixParts P).flatMap Part.publicBuffer).length≤a.cube.header.header)
    (geom : ctl₀+37≤g ∧ g+(fieldList record P.rows++fieldList vector P.reports).length≤a.cube.header.header) :
    CellMemory P g last (readings V.reports.val.2.2) := by
  have sourceAt : CellMemory P g last (readings V.controls.val.2.2) :=
    source.at_checkpoint descriptors publicRange geom (fun z lo hi =>
      congrArg Fin.val (signed_geometry_word_on_visits rows V owner header slots lower space retained position ready z lo hi))
  have start : origin ≤ ctl₀ := by dsimp only [controlsBase,bases]; omega
  have same : frame₀=l.frame := seed.framePointer
  exact sourceAt.report_return allocated seed V.reports ⟨by rw [←same]; omega,bank⟩ descriptors publicRange geom

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
