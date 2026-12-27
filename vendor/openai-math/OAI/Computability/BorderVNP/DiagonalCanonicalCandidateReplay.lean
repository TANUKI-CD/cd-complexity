-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
import OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
import OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalCandidateReturnedScan
import OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalRoutedReceivingOwner.lean
section

/-! # The signed packet's chosen receiver at the native group RAM

For every true selector tuple, the published cable and delivery table drives
the actual conditional-mean label pass. The selected coordinate and all stored
row lengths are taken from the same broadcast. The numeric team at a cell is
then exactly the owner used by its routed signed report, including empty rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open private loads_congr from OAI.Computability.BorderVNP.CubeScatterPaddingLayout
open private canonicalRead from OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
open private actualMinimum from OAI.Computability.BorderVNP.CubeRouteCalibratedTable
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (ar : CubeArena.Layout) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell controls : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast ar.n ar.header.d ar.header.cap)
local_atom "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local_atom "frame" => (pub 0).val
local_atom "dir" => LabelIndex.layout frame (readings mem)
variable (room : PinnedRawInput (ar := ar) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell controls G claims pad raw R X)
local_atom "number" => finCongr room.cells.symm
local_atom "labels" =>
  meanPackedLabel N cell recv size ((List.finRange (dir).cells).map (number).symm) ar.n ar.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local_atom "owns" => greedyOwner R ar.b ar.s labels recv size

set_option maxHeartbeats 900000 in
/-- Every receiving cell's physical least-loaded team agrees with the exact signed
source report for the same true routed assignment. The label directory need only
give a placement of the genuine network rows, so unused slots are permitted. -/
theorem pinned_routed_owner_word
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owns)
    (spells : (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
      rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s q.1) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)
    let input := powerHeaderImage ar f.dst (readings z.val.2.2)
    ∀ c : Fin ar.cells, (ar.receivingOwner frame axis R input c.val).val =
      routedOwnerWord ar owns labels q c.val := by
  intro axis input c
  have pos : 0 < ar.header.d := (by decide : 0 < 2).trans_le room.alphabet
  have cap : ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s := by rw [room.geometry]; rfl
  have valid := (actualMinimum q.1 raw cap spells).1
  obtain ⟨ix,counts⟩ := canonicalRead q.1 raw cap spells
  have axisEq : axis = chosen ar.b ar.s q.1 := by
    apply Fin.ext
    exact (Nat.mod_eq_of_lt valid.1).trans ix
  obtain ⟨_,_,out,first,_,_,_,decoded⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell
    mac reg mem G claims pad raw room.boot room.geometry room.frameSpace room.copied pos room.blocks
    room.bank room.arena room.labels
  obtain rfl : out=z.val.2.2 := (first.unique_of_deterministic (by decide) z.property).2.2
  obtain ⟨_,endRegs,endMem,_,_,read⟩ := decoded.complete valid
  have alphabetFit : ar.alphabet < 2^w := by
    have big : ar.alphabet ≤ ar.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos pos _)
    have h := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
    omega
  let wl := weightLayout ar frame axis.val
  have image := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg mem room.boot
    z.property room.labels room.arena alphabetFit room.cells pos axis raw (.ofWords endRegs endMem) read
  let decl : LengthDeclaration ar.n ar.header.d := (axis,fun p j => readCode (ar.header.cap+1) (raw.2 p j))
  have weights (j : Fin ar.header.d) :
      wl.weight input j.val = declarationWeight ar.header.blocks ar.b ar.K ar.h decl labels recv size j.val := by
    rw [image.weight_eq j]
    simp only [declarationWeight,dite_eq_left j.isLt,Fin.eta]
    apply congrArg (fun v => TeamNative.scaledWeight (incidentWidth ar.header.blocks ar.K ar.h decl j) v
      (groupRaw (ar.header.blocks*(ar.h*ar.b)) axis j))
    exact directory_incoming_eq N cell recv size number traffic (l := wl) room.cells.symm pos axis j
  have lab : directoryLabel (l := wl) («dir» := dir) (before := readings mem) room.cells.symm pos
      room.labels.endpoints ar.n c = labels c := by
    exact decoded_tableCodes N cell recv size dir (readings mem) room.labels.endpoints number traffic ar.n ar.header.d pos c
  have symbol : wl.symbol input c.val = (labels c axis).val :=
    (image.symbol_eq c).trans (congrArg (fun a : Label (ar.n+1) ar.header.d => (a axis).val) lab)
  have eqDecl : decl = Scatter.Assignment.Routed.trueDeclaration ar.b ar.s q.1 := Prod.ext axisEq counts
  rw [routedOwnerWord_at]
  change (TeamNative.owner R (wl.weight input) (wl.symbol input c.val)).val = _
  rw [symbol,show (labels c axis).val = (labels c (chosen ar.b ar.s q.1)).val by rw [axisEq]]
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  exact (weights ⟨j,hj.trans (labels c (chosen ar.b ar.s q.1)).isLt⟩).trans
    (congrArg (fun z => declarationWeight ar.header.blocks ar.b ar.K ar.h z labels recv size j) eqDecl)

/-- The caller can choose the label and the routed selector before any processor
returns. Its cell ordering is the fixed canonical enumeration of the original
network's cells. Only the physical row placement depends on the returned RAM. -/
theorem pinned_static_owner_word
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (positive : 0 < ar.header.d) :
    let label := meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d positive
    let owner := greedyOwner (blocks := ar.header.blocks) (K := ar.K) (h := ar.h) R ar.b ar.s label recv size
    ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owner,
      (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
        rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s q.1 →
      let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)
      let input := powerHeaderImage ar f.dst (readings z.val.2.2)
      ∀ c : Fin ar.cells, (ar.receivingOwner frame axis R input c.val).val = routedOwnerWord ar owner label q c.val := by
  have asc {v w : ℕ} (h : v=w) : (List.finRange w).map (finCongr h).symm = List.finRange v := by
    subst w
    simp
  have certified := pinned_routed_owner_word N ar cell recv size f old fresh gates outputs width off ell controls
    mac reg G claims pad X raw room edgeOrd dataOrd traffic z
  have ordering : (List.finRange (dir).cells).map (number).symm = List.finRange ar.cells := asc room.cells.symm
  let result (lab : Fin ar.cells → Label (ar.n+1) ar.header.d) : Prop :=
    ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) (greedyOwner R ar.b ar.s lab recv size),
      (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by rw [room.geometry]; rfl) ▸
        raw = broadcast ar.b ar.s q.1 → ∀ c : Fin ar.cells,
      (ar.receivingOwner frame (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1)) R
        (powerHeaderImage ar f.dst (readings z.val.2.2)) c.val).val =
        routedOwnerWord ar (greedyOwner R ar.b ar.s lab recv size) lab q c.val
  have same : labels = meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d positive :=
    congrArg (fun cs => meanPackedLabel N cell recv size cs ar.n ar.header.d positive) ordering
  exact (congrArg result same).mp certified

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedSignedReportSource.lean
section

/-! # Physical selected-row source agreement on the actual pinned signed route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) {origin : ℕ} (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local_atom "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local_atom "frame" => (pub 0).val
local_atom "dir" => LabelIndex.layout frame (readings mem)
local_atom "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local_atom "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (room : PinnedRawInput (ar := t.cube) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell
      (controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)) G claims pad raw R X)
local_atom "number" => finCongr room.cells.symm
local_atom "labels" =>
  meanPackedLabel N cell recv size ((List.finRange (dir).cells).map (number).symm) t.cube.n t.cube.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s labels recv size


variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype P] [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ} {profile : Memory w}
local_atom "aux" => (fun v => Site.size (state v))
local_atom "key" => (fun v => Fin.val (cell v))
local_atom "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "bd" => t.bundleLayout frame ctl D₀.entries
local_atom "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

set_option maxHeartbeats 1500000 in
/-- For the same routed selector and original signed profile, the report
scanner's directory is the source list ordered by the actual greedy owner,
with the true network widths at every occupied row. -/
theorem pinned_signed_report_source
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    (written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R
      (powerHeaderImage t.cube f.dst (readings z.val.2.2)) (readings mem) written)
    (keep : CubeAllocation.HostRetention t.cube frame (readings mem) written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries bankBits host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings profile) D₀.entries (readings slotted))
    (low : frame+112 ≤ base) (reserve : base+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells bd rows report host (payload src)
      (grouped bd host (payload src) (OpenSuffix.hostImage frame returned)) digits)
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) := by
  have chosen := pinned_routed_owner_word N t.cube cell recv size f old fresh gates outputs width off ell ctl mac reg G claims
    pad X raw room edgeOrd dataOrd traffic z q (spells _)
  exact t.signedProfile_reportSource N cell state siteID edgeID portID F D₀ original live pp lp team _ host header body
    factors src _ written returned entry keep place space _ chosen image net codes fit privatePlace low reserve rest wf words digits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenOwnedReportData.lean
section

/-! # Private reports on one genuine returned owned tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) {origin : ℕ} (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local_atom "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local_atom "frame" => (pub 0).val
local_atom "dir" => LabelIndex.layout frame (readings mem)
local_atom "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local_atom "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (room : PinnedRawInput (ar := t.cube) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell
      (controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)) G claims pad raw R X)
local_atom "number" => finCongr room.cells.symm
local_atom "labels" =>
  meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s labels recv size


variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype P] [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ} {profile : Memory w}
local_atom "aux" => (fun v => Site.size (state v))
local_atom "key" => (fun v => Fin.val (cell v))
local_atom "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "bd" => t.bundleLayout frame ctl D₀.entries
local_atom "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

local_atom "reported" => fun j : Fin D₀.entries => physicalBundle (header j) (body j) (factors j) (src j)
local notation3 (prettyPrint := false) "bundlesAt" c => (Packing.BundleDirectory.sourceRows host c).map reported

set_option maxHeartbeats 1800000 in
/-- On the same owned memory that supplied the successful control scan, take
the actual frozen report directory and its physical sparse continuations.
The sampling program reads exactly the selected source rows in ordinal order. -/
theorem owned_local_report_source
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    (written : ℕ → ℕ) {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8}
    {ownedReg : Bank w} {out : Memory w}
    (entry : NativeEntry t.cube frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R
      (powerHeaderImage t.cube f.dst (readings z.val.2.2)) (readings mem) written)
    (control : FrozenControlEntry t
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
        D₀.entries bankBits host header) frame (ownedPub 0).val ctl (Bases.ends table) w
        (fun c => suppliedSize N cell c) written (readings out))
    (pointers : written (frame+44)=t.after.descriptors ∧ written (frame+81)=t.cube.stop ∧
      written (frame+95)=t.p.parameters)
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings profile) D₀.entries (readings slotted))
    (low : frame+112 ≤ base) (reserve : base+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    let ret := OpenSuffix.hostImage frame (readings out)
    let cs := directoryCells bd rows report host reported (grouped bd host reported ret) digits
    SameReportCells cs
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) ∧
    ((∀ c : Fin t.cube.cells, suppliedSize N cell c+gap≤t.cube.cellStride) →
    (∀ c : Fin t.cube.cells, t.p.report.gadgets*t.p.report.countWidth+weightedCopies (bundlesAt c.val)≤gap) →
    (∀ c : Fin t.cube.cells, supplementWords (bundlesAt c.val)≤t.p.report.supplementStride) →
    (∀ j : Fin D₀.entries,(reported j).positions.length≤t.p.report.marked) →
    (∑ j,(reported j).useCount)≤t.p.report.uses →
    (∀ j,(∃ c∈cs,(host j).val=c.number) → (reported j).delivered report D₀.description ret ∧
      (reported j).SiteRoom report w D₀.description) →
    SiteIntervals cs D₀.description t.cube.cellStride →
    (∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w) →
    t.p.siteWidth≤w → t.p.siteWidth+t.p.bodyCap<2^w →
    ∀ {a b c : ℕ}, t.endAddress w a b c<2^w →
    (∀ (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
      (reportRun : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2),
      PreparedReportInput ownedPub advance.val.2.2 cs t.after.reportCursor D₀.description →
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
        report cs t.after.reportCursor →
      Nonempty (ArgumentInput ownedPub ownedMac reportRun.val.2.1 reportRun.val.2.2)) →
    ∃ candidate : LocalReportData ownedPub ownedMac ownedReg out,
      SameReportCells candidate.cells
        ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
          (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team)) := by
  intro ret cs
  have keep : CubeAllocation.HostRetention t.cube frame (readings mem) written (readings out) :=
    ⟨control.retained.primary,fun i hi sep₁ sep₂ => (control.retained.lower i hi sep₁ sep₂).trans (entry.low i hi),
      control.retained.tables⟩
  have normalize {a b : ℕ} (eqn : b=a) : (List.finRange a).map (finCongr eqn).symm=List.finRange b := by
    subst b
    simp
  have sourceRows := pinned_signed_report_source (o:=o) (x:=x) (bankBits:=bankBits) (gap:=gap) (profile:=profile) N t cell recv size f old fresh gates outputs width off ell mac reg G
    claims pad X raw room state siteID edgeID portID F original live team host header body factors src edgeOrd dataOrd traffic z
  have roster : (List.finRange (dir).cells).map (number).symm=List.finRange t.cube.cells := normalize room.cells.symm
  rw [roster] at sourceRows
  have cells := sourceRows q spells slot written (readings out) entry keep control.placement space image net codes fit
    privatePlace low reserve rest wf words digits
  refine ⟨cells,?_⟩
  intro allocation charges supplement marked expanded delivered intervals privateFits siteWidth fieldsWidth a b c limit args
  have receive (j : Fin t.cube.cells) :
      readings out ((Bases.ends table)+2*t.cube.cables+j.val)+
        (t.p.report.gadgets*t.p.report.countWidth+weightedCopies (bundlesAt j.val))≤t.cube.cellStride := by
    rw [control.receive]
    exact (Nat.add_le_add_left (charges j) _).trans (allocation j)
  have preparation := t.signedReportPreparation (mac:=ownedMac) (s:=ownedReg) host reported digits
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) D₀.description control.ready control.placement space control.frame
    control.controlWord (control.report_inputs pointers) control.controls control.frameEnd receive supplement marked expanded
    delivered intervals privateFits siteWidth fieldsWidth limit
  let data := t.signedLocalReportData host reported digits
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) D₀.description control.ready control.placement space control.frame
    control.controlWord (control.report_inputs pointers) control.controls control.frameEnd receive supplement marked expanded
    delivered intervals privateFits siteWidth fieldsWidth limit
    (fun ret reportRun => args ret reportRun (preparation.2 ret) preparation.1)
  exact ⟨data,cells⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedCandidateOwnedReports.lean
section

/-! # Physical report ownership on the candidate's actual publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local_atom "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local_atom "frame" => (pub 0).val
local_atom "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local_atom "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
local_atom "labels" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le site.input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s labels recv size
variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ}
local_atom "aux" => (fun v => Site.size (state v))
local_atom "key" => (fun v => Fin.val (cell v))
local_atom "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "bd" => t.bundleLayout frame ctl D₀.entries
local_atom "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

local_atom "reported" => fun j : Fin D₀.entries => physicalBundle (header j) (body j) (factors j) (src j)
local notation3 (prettyPrint := false) "bundlesAt" c => (Packing.BundleDirectory.sourceRows host c).map reported

set_option maxHeartbeats 2200000 in
/-- The original signed geometry, the actual directory scan and the report
registers all belong to this particular candidate site. Its own writer
provides the schedule, label rows and the three report pointers. -/
theorem CandidateSite.owned_local_reports
    (old : Fin 81 → Word w) (pinned subtotal : ℕ)
    (previous : site.old=PackedHistoryCircuit.routingExtension (t.extension pinned f.team subtotal old)
      D₀ origin t.cube.cables t.cube.cells) (address : site.control=ctl)
    (descriptorFit : t.after.descriptors<2^w) (paramFit : t.p.parameters<2^w)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
    (control : FrozenControlEntry t
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
        D₀.entries bankBits host header) frame (ownedPub 0).val ctl (Bases.ends table) w
        (fun c => suppliedSize N cell c) (readings site.receipt.history.dataInput) (readings out))
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (low : frame+112 ≤ receivingBase) (reserve : receivingBase+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      site.geometry (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    let ret := OpenSuffix.hostImage frame (readings out)
    let cs := directoryCells bd rows report host reported (grouped bd host reported ret) digits
    SameReportCells cs
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) ∧
    ((∀ c : Fin t.cube.cells, suppliedSize N cell c+gap≤t.cube.cellStride) →
    (∀ c : Fin t.cube.cells, t.p.report.gadgets*t.p.report.countWidth+weightedCopies (bundlesAt c.val)≤gap) →
    (∀ c : Fin t.cube.cells, supplementWords (bundlesAt c.val)≤t.p.report.supplementStride) →
    (∀ j : Fin D₀.entries,(reported j).positions.length≤t.p.report.marked) →
    (∑ j,(reported j).useCount)≤t.p.report.uses →
    (∀ j,(∃ c∈cs,(host j).val=c.number) → (reported j).delivered report D₀.description ret ∧
      (reported j).SiteRoom report w D₀.description) →
    SiteIntervals cs D₀.description t.cube.cellStride →
    (∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w) →
    t.p.siteWidth≤w → t.p.siteWidth+t.p.bodyCap<2^w →
    ∀ {a b c : ℕ}, t.endAddress w a b c<2^w →
    (∀ (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
      (reportRun : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2),
      PreparedReportInput ownedPub advance.val.2.2 cs t.after.reportCursor D₀.description →
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
        report cs t.after.reportCursor →
      Nonempty (ArgumentInput ownedPub ownedMac reportRun.val.2.1 reportRun.val.2.2)) →
    ∃ candidate : LocalReportData ownedPub ownedMac ownedReg out,
      SameReportCells candidate.cells
        ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
          (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team)) := by
  let actual := Packing.Directory.ISA.publish site.middle (pub 0).val receivingBase (D₀.directory pp lp)
  have signed := site.input
  rw [previous] at signed
  have native := site.receipt.native_entry t site.placement f old origin t.cube.cables t.cube.cells pinned subtotal
    site.fresh site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw
    site.actual signed
  have operands := site.receipt.report_input_words t f old origin t.cube.cables t.cube.cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual signed
    descriptorFit paramFit
  have rawInput := site.input
  rw [address] at rawInput native
  have nativeAt : NativeEntry t.cube frame ctl dec.1 R
      (powerHeaderImage t.cube f.dst (readings site.receipt.labeling.val.2.2))
      (readings actual) (readings site.receipt.history.dataInput) :=
    Eq.mp (congrArg (fun m : Memory w => NativeEntry t.cube frame ctl dec.1 R
      (powerHeaderImage t.cube f.dst (readings site.receipt.labeling.val.2.2))
      (readings m) (readings site.receipt.history.dataInput)) site.actual) native
  let scan : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac site.published.val.2.1 actual :=
    ⟨site.receipt.labeling.val,Eq.mp (congrArg (fun m : Memory w =>
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) site.published.val.2.1 m
        site.receipt.labeling.val.1 site.receipt.labeling.val.2.1 site.receipt.labeling.val.2.2) site.actual)
          site.receipt.labeling.property⟩
  have actualRows := site.rows
  rw [site.actual] at actualRows
  obtain ⟨_,_,cables,delivery,placed⟩ := actualRows
  exact owned_local_report_source N t cell recv size f site.old site.fresh site.gates site.outputs site.width site.off site.ell
    mac site.published.val.2.1 site.profile site.claims site.pad X raw rawInput state siteID edgeID portID F original live team
    host header body factors src cables delivery.toEmbedding placed scan q spells slot _ nativeAt control operands space image net codes
    fit privatePlace low reserve rest wf words digits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateReportFamily.lean
section

/-! # The joint private reports of a returned candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local_atom "key" => fun v : N.Site => (cell v).val
local_atom "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

/-- The public packet, its per-team starting states, and the resources for the
private continuation at one owned return. These fields identify actual input
words before any successful reports have been chosen. -/
structure ReturnedCandidateReports (q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns) where
  /-- The 81 words underlying the literal signed task extension at each site. -/
  old : Fin (R+1) → Fin 81 → Word w
  /-- The original raw pin register stored in the task extension. -/
  pin : ℕ
  /-- The width of each signed subtotal claim. -/
  subtotal : ℕ
  literal : ∀ u,(site u).old=routingExtension (t.extension pin (f u).team subtotal (old u)) d (origin u) t.cube.cables t.cube.cells
  address : ∀ u,(site u).control=ctl(u)
  descFit : t.after.descriptors<2^w
  paramFit : t.p.parameters<2^w
  range : declarationInRange raw
  declared : (Scatter.Assignment.Routed.encode owns q).declaration=
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
  opened : OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out ((source).pins q) ∧
      ∀ u, FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w
        (fun c => suppliedSize N cell c) (readings (site u).receipt.history.dataInput) (readings (out u))
  space : ∀ u,t.OpenRoom (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries (2^b) w
  image : ∀ u, Image F (siteID ∘ original) (portID ∘ live) (x u) (origin u) (readings (site u).geometry)
  net : ∀ u,Represents N cell aux siteID edgeID portID F (x u)
  codes : ∀ c,(F.cells c).val=c.val
  widths : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord
  place : ∀ u,(privateLayout (base(u)) (origin u) t.cube.cables t.cube.cells d.entries d.description gap).Image
      (readings (site u).geometry) d.entries (readings (site u).middle)
  low : ∀ u,base(u)+112≤receiving
  reserve : ∀ u,receiving+7*d.candidates≤origin u
  /-- The remaining geometry output after the private layout views. -/
  rest : Fin (R+1) → Frame σ (Outputs outputs polyWord)
  fit : polyWord≤w
  words : ∀ u (i : Fin ((t.cube.cells+(d.entries+t.cube.cells))+outputs)),
      (site u).geometry (origin u+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries
         (d.teams*d.sites)+i.val)=word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) (rest u)).eval (x u) (.inl (i,j)))
  allocation : ∀ c : Fin t.cube.cells,suppliedSize N cell c+gap≤t.cube.cellStride
  charge : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),t.p.report.gadgets*t.p.report.countWidth+weightedCopies (roster(u,c))≤gap
  supp : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),supplementWords (roster(u,c))≤t.p.report.supplementStride
  marked : ∀ (u : Fin (R+1)) (j : Fin d.entries),(bodyAt(u) j).positions.length≤t.p.report.marked
  uses : ∀ u : Fin (R+1),(∑ j,(bodyAt(u) j).useCount)≤t.p.report.uses
  siteWidth : t.p.siteWidth≤w
  bodyFit : t.p.siteWidth+t.p.bodyCap<2^w
  /-- The number of input operands in the entry-reader allocation. -/
  a : ℕ
  /-- The number of gates in the entry-reader allocation. -/
  k : ℕ
  /-- The number of gates reserved for the private reader. -/
  l : ℕ
  endFit : t.endAddress w a k l<2^w
  sourceRoom : ∀ u : Fin (R+1), SiteIntervals ((source).cells q u) d.description t.cube.cellStride ∧
      ∀ c∈(source).cells q u,c.privateWires+c.supplied+c.tailWidth<2^w
  returned : (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
      (∀ j, (∃ c∈cs(u),(host j).val=c.number) → (bodyAt(u) j).delivered (report(u)) d.description (ret(u)) ∧
        (bodyAt(u) j).SiteRoom (report(u)) w d.description) ∧
      (∀ (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
        (run : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2),
        PreparedReportInput (ep u) advance.val.2.2 (cs(u)) t.after.reportCursor d.description →
        ReportAllocation t.before t.after (t.cube.cellWriter (base(u)) (ctl(u)) (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
          (report(u)) (cs(u)) t.after.reportCursor →
        Nonempty (ArgumentInput (ep u) (em u) run.val.2.1 run.val.2.2))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- Realize all the report paths of a single matching owned assignment. The
directory agreement is available before choosing reports and identifies the
originals actually delivered to each receiving team. -/
theorem candidate_report_family
    (q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns)
    (old : Fin (R+1) → Fin 81 → Word w) (pin subtotal : ℕ)
    (literal : ∀ u,(site u).old=routingExtension (t.extension pin (f u).team subtotal (old u)) d (origin u) t.cube.cables t.cube.cells)
    (address : ∀ u,(site u).control=ctl(u))
    (descFit : t.after.descriptors<2^w) (paramFit : t.p.parameters<2^w)
    (range : declarationInRange raw)
    (declared : (Scatter.Assignment.Routed.encode owns q).declaration=
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j)))
    (opened : OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out ((source).pins q) ∧
      ∀ u, FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w
        (fun c => suppliedSize N cell c) (readings (site u).receipt.history.dataInput) (readings (out u)))
    (space : ∀ u,t.OpenRoom (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries (2^b) w)
    (image : ∀ u, Image F (siteID ∘ original) (portID ∘ live) (x u) (origin u) (readings (site u).geometry))
    (net : ∀ u,Represents N cell aux siteID edgeID portID F (x u)) (codes : ∀ c,(F.cells c).val=c.val)
    (widths : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (place : ∀ u,(privateLayout (base(u)) (origin u) t.cube.cables t.cube.cells d.entries d.description gap).Image
      (readings (site u).geometry) d.entries (readings (site u).middle))
    (low : ∀ u,base(u)+112≤receiving) (reserve : ∀ u,receiving+7*d.candidates≤origin u)
    (rest : Fin (R+1) → Frame σ (Outputs outputs polyWord)) (fit : polyWord≤w)
    (words : ∀ u (i : Fin ((t.cube.cells+(d.entries+t.cube.cells))+outputs)),
      (site u).geometry (origin u+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries
         (d.teams*d.sites)+i.val)=word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) (rest u)).eval (x u) (.inl (i,j))))
    (allocation : ∀ c : Fin t.cube.cells,suppliedSize N cell c+gap≤t.cube.cellStride)
    (charge : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),t.p.report.gadgets*t.p.report.countWidth+weightedCopies (roster(u,c))≤gap)
    (supp : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),supplementWords (roster(u,c))≤t.p.report.supplementStride)
    (marked : ∀ (u : Fin (R+1)) (j : Fin d.entries),(bodyAt(u) j).positions.length≤t.p.report.marked)
    (uses : ∀ u : Fin (R+1),(∑ j,(bodyAt(u) j).useCount)≤t.p.report.uses)
    (siteWidth : t.p.siteWidth≤w) (bodyFit : t.p.siteWidth+t.p.bodyCap<2^w) {a k l : ℕ} (endFit : t.endAddress w a k l<2^w)
    (sourceRoom : ∀ u : Fin (R+1), SiteIntervals ((source).cells q u) d.description t.cube.cellStride ∧
      ∀ c∈(source).cells q u,c.privateWires+c.supplied+c.tailWidth<2^w)
    (returned : (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
      (∀ j, (∃ c∈cs(u),(host j).val=c.number) → (bodyAt(u) j).delivered (report(u)) d.description (ret(u)) ∧
        (bodyAt(u) j).SiteRoom (report(u)) w d.description) ∧
      (∀ (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
        (run : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2),
        PreparedReportInput (ep u) advance.val.2.2 (cs(u)) t.after.reportCursor d.description →
        ReportAllocation t.before t.after (t.cube.cellWriter (base(u)) (ctl(u)) (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
          (report(u)) (cs(u)) t.after.reportCursor →
        Nonempty (ArgumentInput (ep u) (em u) run.val.2.1 run.val.2.2))) :
    ∃ program : Fin (R+1) → OpenSuffix.Inputs,
      OpenSuffix.ControlFamily program ep em er out ((source).pins q) ∧
      ((source).pins q → ∀ u, ∃ data : LocalReportData (ep u) (em u) (er u) (out u),
        SameReportCells data.cells ((source).cells q u)) := by
  refine ⟨_,opened.1,?_⟩
  intro valid u
  have same {cap : ℕ} (h : cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s)
      (word : Broadcast t.cube.n t.cube.header.d cap) (validWord : declarationInRange word)
      (decoded : (Scatter.Assignment.Routed.encode owns q).declaration=
        (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) word.1),fun p j => readCode (cap+1) (word.2 p j))) :
      h ▸ word=broadcast t.cube.b t.cube.s q.1 := by
    subst cap
    exact congrArg Subtype.val ((declared_iff_routeBroadcast t.cube owns ⟨word,validWord⟩ q).mp decoded)
  have spells (h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s) :=
    same h raw range declared
  have fixed := (site u).owned_local_reports N t cell recv size raw (origin:=origin u) (ownedPub:=ep u) (ownedMac:=em u) (ownedReg:=er u) (out:=out u) state siteID edgeID portID F
    original live u host hdr body factors (bank u) (old u) pin subtotal (literal u) (address u) descFit paramFit q
    spells slot (opened.2 u) (space u) (image u) (net u) codes widths (place u) (low u) (reserve u) (rest u) fit (words u) (counts u)
  obtain ⟨delivered,args⟩ := returned valid u fixed.1
  obtain ⟨intervals,privateFit⟩ := fixed.1.physicalRoom (sourceRoom u).1 (sourceRoom u).2
  exact fixed.2 allocation (charge u) (supp u) (marked u) (uses u) delivered intervals privateFit siteWidth bodyFit endFit args

/-- Apply the accepted chronological report programs to the frozen words of
one returned family. An arbitrary subtotal claim may be read by the sparse
continuation of each successfully reported row. -/
theorem ReturnedCandidateReports.paths {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) :
    ∃ program : Fin (R+1) → OpenSuffix.Inputs,
      OpenSuffix.ControlFamily program ep em er out ((source).pins q) ∧
      ((source).pins q → ∀ u, ∃ data : LocalReportData (ep u) (em u) (er u) (out u),
        SameReportCells data.cells ((source).cells q u)) :=
  candidate_report_family N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body
    factors bank slot counts q actual.old actual.pin actual.subtotal actual.literal actual.address actual.descFit
    actual.paramFit actual.range actual.declared actual.opened actual.space actual.image actual.net actual.codes actual.widths
    actual.place actual.low actual.reserve actual.rest actual.fit actual.words actual.allocation actual.charge actual.supp
    actual.marked actual.uses actual.siteWidth actual.bodyFit actual.endFit actual.sourceRoom actual.returned

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateOwnedScalars.lean
section

/-! # Native frame scalars at a returned candidate's owned output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local_atom "key" => fun v : N.Site => (cell v).val
local_atom "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- The owned output's three fragment lengths come from the candidate's
published directory and the actual retained writer. This holds before a
report tape or any private cell report has been accepted. -/
theorem ReturnedCandidateReports.ownedFrameCounts {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) (u : Fin (R+1)) (cap : d.candidates ≤ t.cube.maxRows) :
    let m := readings (out u)
    m (base(u)+7)=t.cube.cables ∧ m (base(u)+9)≤t.cube.maxRows ∧ m (base(u)+11)=t.cube.cells := by
  intro m
  have loaded := (site u).input
  rw [actual.literal u] at loaded
  have native := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims
    (site u).pad raw (site u).actual loaded
  have kept := (actual.opened.2 u).retained
  have low := kept.primary
  have read (i : ℕ) (hi : i<112) (a : i≠13) (b : i≠46) :
      m (base(u)+i) = readings (site u).published.val.2.2 (base(u)+i) :=
    (kept.lower _ (by omega) (by omega) (by omega)).trans (native.low _ (by omega))
  have dims := (site u).dimensions
  have relocate (i : ℕ) := congrArg (fun base => readings (site u).published.val.2.2 (base+i)) (site u).origin
  exact ⟨(read 7 (by decide) (by decide) (by decide)).trans ((relocate 7).trans dims.2.1),
    (read 9 (by decide) (by decide) (by decide)).le.trans
      ((relocate 9).le.trans (dims.2.2.1.le.trans ((d.directory_length_le pp lp).trans cap))),
    (read 11 (by decide) (by decide) (by decide)).trans ((relocate 11).trans dims.1)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateAfterOwned.lean
section

/-! # Private continuations of the selected header frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (count : ℕ) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local_atom "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))
local_atom "total" => count+t.cube.header.d.choose 2

/-- All original report data issued by every physical replay and its actual
ownership scan. This is the input to both the report-path builder and the
per-source finish on the selected frame. -/
abbrev PreparationFrame.CandidateReportsOnReplay : Prop :=
  ∀ operands : SharedWords t.cube decl, let z := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
        ∀ (q : Matching t.cube owns decl (delivery.receivedRows F.rows F.group))
          (endRows : TeamRows.Returns (Fin (R+1)) t.cube w),
          OwnedHandoff delivery F.rows (F.source z.1) t.cube decl F.group template t.id total endRows →
          ObservedOwned t.cube decl F.group endRows owns (delivery.receivedRows F.rows F.group) q.val →
          ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
          ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
            Nonempty (ReturnedCandidateReports N t cell recv size raw (site z.1) origin state siteID edgeID portID geom
              original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=endRows.pub) (em:=endRows.macros)
              (er:=endRows.finalRegs) (out:=endRows.output) digits (outputs:=outputs) (x:=input z.1) q.val)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
/-- For the very frame recovered from every real exterior, consume the
geometry and checked candidate report inputs on the observed owned state.
This supplies the continuation required by the fixed-broadcast builder. -/
theorem PreparationFrame.afterOwnedFromSites
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template count origin
      state siteID edgeID portID geom input original live host hdr body factors slot) :
    F.AfterOwned t fixed label recv size template count source := by
  intro operands z H delivery table row writers actual guesses data q endRows handoff seen
  obtain ⟨bank,digits,⟨available⟩⟩ := reached operands H delivery table row writers actual guesses data q endRows handoff seen
  let anchor := (F.replay fixed operands).1
  have run := available.paths N t cell recv size raw (site anchor) origin state siteID edgeID portID geom original live
    host hdr body factors bank slot digits
  have chart : (fun u : Fin (R+1) => report((pub anchor u 0).val,u))=fun u : Fin (R+1) => report(initialBase,u) := by
    funext u
    rw [(site anchor u).origin]
  rw [chart] at run
  exact run

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReplayReportStages.lean
section

/-! # Assemble the report continuation from the issued site and its later owned return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local_atom "key" => fun v : N.Site => (cell v).val
local_atom "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

/-- Facts about the installed candidate and its emitted geometry, before the
choice of an assigned routed packet or the return of the owned scanner. -/
structure CandidateReportPublication where
  /-- The 81 original extension words at each selected processor. -/
  old : Fin (R+1) → Fin 81 → Word w
  /-- The public operand address of the declared coordinate. -/
  pin : ℕ
  /-- The bit width of each signed subtotal claim. -/
  subtotal : ℕ
  literal : ∀ u,(site u).old=routingExtension (t.extension pin (f u).team subtotal (old u)) d (origin u) t.cube.cables t.cube.cells
  address : ∀ u,(site u).control=ctl(u)
  space : ∀ u,t.OpenRoom (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries (2^b) w
  image : ∀ u, Image F (siteID ∘ original) (portID ∘ live) (x u) (origin u) (readings (site u).geometry)
  place : ∀ u,(privateLayout (base(u)) (origin u) t.cube.cables t.cube.cells d.entries d.description gap).Image
      (readings (site u).geometry) d.entries (readings (site u).middle)
  low : ∀ u,base(u)+112≤receiving
  reserve : ∀ u,receiving+7*d.candidates≤origin u
  /-- The geometry output following the private fields. -/
  rest : Fin (R+1) → Frame σ (Outputs outputs polyWord)
  words : ∀ u (i : Fin ((t.cube.cells+(d.entries+t.cube.cells))+outputs)),
      (site u).geometry (origin u+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries
         (d.teams*d.sites)+i.val)=word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) (rest u)).eval (x u) (.inl (i,j)))

/-- Common numerical and layout bounds. In particular the private word bounds
are uniform in the future matching routed assignment. -/
structure CandidateReportCapacity where
  descFit : t.after.descriptors<2^w
  paramFit : t.p.parameters<2^w
  range : declarationInRange raw
  net : ∀ u,Represents N cell aux siteID edgeID portID F (x u)
  codes : ∀ c,(F.cells c).val=c.val
  widths : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord
  fit : polyWord≤w
  allocation : ∀ c : Fin t.cube.cells,suppliedSize N cell c+gap≤t.cube.cellStride
  charge : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),t.p.report.gadgets*t.p.report.countWidth+weightedCopies (roster(u,c))≤gap
  supp : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),supplementWords (roster(u,c))≤t.p.report.supplementStride
  marked : ∀ (u : Fin (R+1)) (j : Fin d.entries),(bodyAt(u) j).positions.length≤t.p.report.marked
  uses : ∀ u : Fin (R+1),(∑ j,(bodyAt(u) j).useCount)≤t.p.report.uses
  siteWidth : t.p.siteWidth≤w
  bodyFit : t.p.siteWidth+t.p.bodyCap<2^w
  /-- The number of query words supplied to the entry reader. -/
  a : ℕ
  /-- The number of guessed words supplied to the entry reader. -/
  k : ℕ
  /-- The number of gates in the entry reader. -/
  l : ℕ
  endFit : t.endAddress w a k l<2^w
  sourceRoom : ∀ (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) (u : Fin (R+1)), SiteIntervals ((source).cells q u) d.description t.cube.cellStride ∧
      ∀ c∈(source).cells q u,c.privateWires+c.supplied+c.tailWidth<2^w


/-- The native opener tests and its retained incoming words. -/
abbrev CandidateReportOpening (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) : Prop :=
OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out ((source).pins q) ∧
      ∀ u, FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w
        (fun c => suppliedSize N cell c) (readings (site u).receipt.history.dataInput) (readings (out u))

/-- The original bundle traffic on this owned return, for the row layout
seen by the later report, before the program chooses its report assignment. -/
abbrev CandidateBundleDelivery (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) : Prop :=
  (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
  ∀ j, (∃ c∈cs(u),(host j).val=c.number) → (bodyAt(u) j).delivered (report(u)) d.description (ret(u)) ∧
    (bodyAt(u) j).SiteRoom (report(u)) w d.description

/-- Actual private-argument initialization after arbitrary controls and a
returned report, with the sampled report's own preparation and allocation. -/
abbrev CandidateReportArguments (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) : Prop :=
  (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
  ∀ (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
    (run : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2),
    PreparedReportInput (ep u) advance.val.2.2 (cs(u)) t.after.reportCursor d.description →
    ReportAllocation t.before t.after (t.cube.cellWriter (base(u)) (ctl(u)) (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
      (report(u)) (cs(u)) t.after.reportCursor →
    Nonempty (ArgumentInput (ep u) (em u) run.val.2.1 run.val.2.2)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReplayReportAssembly.lean
section

/-! # The issued report data on a measured return of the owned scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (count : ℕ) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local_atom "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))
local_atom "total" => count+t.cube.header.d.choose 2

local notation3 (prettyPrint := false) "opening(" z "," q "," rows ")" =>
  CandidateReportOpening N t cell recv size raw (site z) origin state host hdr body factors slot q
    (b:=b) (ep:=(rows).pub) (em:=(rows).macros) (er:=(rows).finalRegs) (out:=(rows).output)
local notation3 (prettyPrint := false) "delivered(" z "," q "," rows ")" =>
  CandidateBundleDelivery N t cell recv size raw (site z) origin state host hdr body factors (fun _ _ _ => false)
    slot (fun _ _ _ _ => false) q (out:=(rows).output)
local notation3 (prettyPrint := false) "arguments(" z "," q "," rows ")" =>
  CandidateReportArguments N t cell recv size raw (site z) origin state host hdr body factors (fun _ _ _ => false)
    slot (fun _ _ _ _ => false) q (ep:=(rows).pub) (em:=(rows).macros) (er:=(rows).finalRegs) (out:=(rows).output)

/-- The three operational facts following the replay of the common packet.
The original bundle traffic and the launch of the private argument are
tested against the same owned scan and its actual output memory. -/
abbrev PreparationFrame.OwnedReportCuts : Prop :=
  ∀ operands : SharedWords t.cube decl, let z := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
        ∀ (q : Matching t.cube owns decl (delivery.receivedRows F.rows F.group))
          (endRows : TeamRows.Returns (Fin (R+1)) t.cube w),
          OwnedHandoff delivery F.rows (F.source z.1) t.cube decl F.group template t.id total endRows →
          ObservedOwned t.cube decl F.group endRows owns (delivery.receivedRows F.rows F.group) q.val →
          opening(z.1,q.val,endRows) ∧ delivered(z.1,q.val,endRows) ∧ arguments(z.1,q.val,endRows)

/-- The earlier data and the three later observations needed to run the
report processor, ordered by the program that supplies each observation. -/
inductive CandidateReportStage where
  | publication
  | capacity
  | opening
  | delivery
  | arguments

/-- One report observation on the actual shared packet, emitted route and
owned scan. The publication and capacity cases concern the earlier installed
site and are independent of returned report assignments. -/
abbrev PreparationFrame.ReportTest (stage : CandidateReportStage) : Prop :=
  let observed (property : HeaderExterior L header →
      NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
        (b:=t.cube.b) (s:=t.cube.s) owns → TeamRows.Returns (Fin (R+1)) t.cube w → Prop) :=
    ∀ operands : SharedWords t.cube decl, let z := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
        ∀ (q : Matching t.cube owns decl (delivery.receivedRows F.rows F.group))
          (endRows : TeamRows.Returns (Fin (R+1)) t.cube w),
          OwnedHandoff delivery F.rows (F.source z.1) t.cube decl F.group template t.id total endRows →
          ObservedOwned t.cube decl F.group endRows owns (delivery.receivedRows F.rows F.group) q.val →
          property z.1 q.val endRows
  match stage with
  | .publication => ∀ z, Nonempty (CandidateReportPublication N t cell recv size raw (site z) origin
      siteID portID geom original live (outputs:=outputs) (x:=input z) (b:=b) (gap:=gap))
  | .capacity => ∀ z, NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K)
      (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns → Nonempty (CandidateReportCapacity
      N t cell recv size raw (site z) origin state siteID edgeID portID geom host hdr body factors
      (fun _ _ _ => false) slot (x:=input z) (gap:=gap))
  | .opening => observed fun z q rows => opening(z,q,rows)
  | .delivery => observed fun z q rows => delivered(z,q,rows)
  | .arguments => observed fun z q rows => arguments(z,q,rows)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- A successful owned scan selects its own routed declaration. Combine its
opening, original readback and private launch with the earlier issued output.
The initial report templates have zero private banks. The report guesses
range over every successful return of the actual preparation. -/
theorem PreparationFrame.candidateReportsOnReplay_ofOwnedCuts
    (publication : ∀ z, CandidateReportPublication N t cell recv size raw (site z) origin
      siteID portID geom original live (outputs:=outputs) (x:=input z) (b:=b) (gap:=gap))
    (capacity : ∀ z, NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K)
      (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns → CandidateReportCapacity N t cell recv size raw (site z) origin state siteID edgeID portID geom host
      hdr body factors (fun _ _ _ => false) slot (x:=input z) (gap:=gap))
    (cuts : F.OwnedReportCuts (b:=b) fixed t N cell recv size raw positive site template count origin state
      host hdr body factors slot) :
    F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site
      template count origin state siteID edgeID portID geom input original live host hdr body factors slot := by
  intro operands anchor H delivery table row writers actual guesses received q endRows handoff seen
  obtain ⟨opened, originalReads, privateRun⟩ :=
    cuts operands H delivery table row writers actual guesses received q endRows handoff seen
  let installed := publication anchor.1
  let bounds := capacity anchor.1 q.val
  refine ⟨fun _ _ _ => false, fun _ _ _ _ => false, ⟨{
    old := installed.old
    pin := installed.pin
    subtotal := installed.subtotal
    literal := installed.literal
    address := installed.address
    space := installed.space
    image := installed.image
    place := installed.place
    low := installed.low
    reserve := installed.reserve
    rest := installed.rest
    words := installed.words
    descFit := bounds.descFit
    paramFit := bounds.paramFit
    range := bounds.range
    net := bounds.net
    codes := bounds.codes
    widths := bounds.widths
    fit := bounds.fit
    allocation := bounds.allocation
    charge := bounds.charge
    supp := bounds.supp
    marked := bounds.marked
    uses := bounds.uses
    siteWidth := bounds.siteWidth
    bodyFit := bounds.bodyFit
    a := bounds.a
    k := bounds.k
    l := bounds.l
    endFit := bounds.endFit
    sourceRoom := bounds.sourceRoom q.val
    declared := q.property.1
    opened := opened
    returned := fun pinRun u layout =>
      ⟨originalReads pinRun u layout, privateRun pinRun u layout⟩ }⟩⟩

local notation3 (prettyPrint := false) "test(" side ")" =>
  F.ReportTest (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template count origin
    state siteID edgeID portID geom input original live host hdr body factors slot side

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Install the earlier geometry and capacity witnesses and use all three
later tests on the identical measured return. -/
theorem PreparationFrame.candidateReportsOnReplay_ofTests
    (publication : test(CandidateReportStage.publication)) (capacity : test(CandidateReportStage.capacity))
    (openingProof : test(CandidateReportStage.opening)) (originalRead : test(CandidateReportStage.delivery))
    (privateInput : test(CandidateReportStage.arguments)) :
    F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site
      template count origin state siteID edgeID portID geom input original live host hdr body factors slot := by
  apply F.candidateReportsOnReplay_ofOwnedCuts (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site
    template count origin state siteID edgeID portID geom input original live host hdr body factors slot
    (fun z => Classical.choice (publication z)) (fun z v => Classical.choice (capacity z v))
  intro operands anchor H delivery table row writers actual guesses received q endRows handoff seen
  exact ⟨openingProof operands H delivery table row writers actual guesses received q endRows handoff seen,
    originalRead operands H delivery table row writers actual guesses received q endRows handoff seen,
    privateInput operands H delivery table row writers actual guesses received q endRows handoff seen⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCanonicalCandidateReplay.lean
section

/-! # The report opening and full report family at the selected physical writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (count : ℕ) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local_atom "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local notation3 (prettyPrint := false) "opening(" z "," q "," rows ")" =>
  CandidateReportOpening N t cell recv size raw (site z) origin state host hdr body factors slot q
    (b:=b) (ep:=(rows).pub) (em:=(rows).macros) (er:=(rows).finalRegs) (out:=(rows).output)
local notation3 (prettyPrint := false) "test(" side ")" =>
  F.ReportTest (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template count origin
    state siteID edgeID portID geom input original live host hdr body factors slot side
local_atom "total" => count+t.cube.header.d.choose 2
local notation3 (prettyPrint := false) "assembled(" z "," q "," run ")" =>
  (∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
   ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
     Nonempty (ReturnedCandidateReports N t cell recv size raw (site z) origin state siteID edgeID portID geom
       original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=(run).pub) (em:=(run).macros)
       (er:=(run).finalRegs) (out:=(run).output) digits (outputs:=outputs) (x:=input z) q))

variable {nativeFrame : ℕ} {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior L header → Fin (R+1) → Bank w} {out : HeaderExterior L header → Fin (R+1) → Memory w}
    {events : HeaderExterior L header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory t.cube.n (selectorWidth t.cube.n t.cube.K t.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    (picked : PreparationFrame.WriterProjection G L t.cube d pp lp representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun pair j => readCode (t.cube.header.cap+1) (raw.2 pair j))
      group nativeFrame header
      pin guess dst ib hb sb pub mac reg mem epoch published endReg out events W F)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
/-- The opening test can read the canonical wiring and writer on the very
owned return under examination. -/
theorem PreparationFrame.ReportTest.opening_ofCanonical
    (handle : picked.CanonicalReportReplay fixed owns template t.id total (fun z q run => opening(z,q,run))) :
    test(.opening) := by
  exact picked.observeReportReplay fixed owns template t.id total (fun z q run => opening(z,q,run)) handle

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
/-- Reassemble the full report family at its original output registers and
memory using a handler on the chosen physical native writer. -/
theorem PreparationFrame.CandidateReportsOnReplay.ofCanonical
    (handle : picked.CanonicalReportReplay fixed owns template t.id total (fun z q run => assembled(z,q,run))) :
    F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site
      template count origin state siteID edgeID portID geom input original live host hdr body factors slot := by
  exact picked.observeReportReplay fixed owns template t.id total (fun z q run => assembled(z,q,run)) handle

end TeamContraction

end BorderVNP
end Computability
end OAI

end
