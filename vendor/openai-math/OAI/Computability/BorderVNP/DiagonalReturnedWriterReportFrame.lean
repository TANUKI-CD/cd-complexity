-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.CubeRouteAllTaskControls
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.PackedNativeDemandIntervals
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenBoot.lean
section

/-! # The signed profile and the native private placement supply the open-suffix frame

The primary team and cell counts are ordinary packet operands. The actual
reference extension supplies the live, bundle, control and cell-bank fields.
The native demand publication preserves these words and the two physical sort
banks while populating its own seven-word directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA Evaluator Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM
open TeamContraction ProcessorSlots

variable {w d : ℕ}

/-- Recover every frame operand of the two directory writers from a genuine
selected-profile boot return with the pinned scalar bank and signed reference. -/
theorem BootResidence.open_fields (t : SignedTaskArena.Layout) (a : StartupArena) (team : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d) (D : Directory.Layout) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw subtotal fresh profile gates outputs width off ell : ℕ)
    (teams : D.teams=a.teams)
    (selected : p.extension = signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val
      subtotal fresh profile gates outputs width off ell) {f : BroadcastFrame} {A : AdviceLayout}
    {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w} {initial after : Memory w}
    {k b : ℕ} {g : Fin k → Bool} :
    let B := a.operands team slot p
    let args := core (withDemandBase (t.routeBank a.frame other) a.next) origin t.cube.cables t.cube.cells
    let pub := B.bank args
    let table := bases origin t.cube.cables t.cube.cells D.entries
    let control := controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F:=F) a team slot p f A pub mac bits initial bank g after →
      t.OpenRoom a.frame table.ends control table.livePairs (D.teams*D.sites) D.entries (2^b) w →
      t.OpenFields team.val a.frame table.ends control table.livePairs (D.teams*D.sites) D.entries (readings after) := by
  intro B args pub table control fits F path room
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  have fp : (pub 0).val=a.frame := B.frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames a team slot p (Pins.extendGuess g) fp boot resident
  rw [fp] at ordinary extended
  have val (i : Fin 31) : readings after (a.frame+i.val)=(pub (Fin.ofNat 32 (i.val+1))).val :=
    congrArg Fin.val (ordinary i)
  have ext (i : Fin 81) : readings after (a.frame+(31+i.val)) =
      (signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val subtotal fresh profile
        gates outputs width off ell i).val := by
    rw [←Nat.add_assoc,readings,extended,selected]
  have teamFit : a.teams < 2^w := fits B.layout.teams (by simp [PacketOperands.values])
  have teamBound := team.isLt.trans teamFit
  have ⟨_,host,pre⟩ := t.open_table_order
  have controlFit := room.bundle_fit.controlEnd
  change control+21 < 2^w at controlFit
  have top := room.top
  have post : t.before.start ≤ t.before.limit := by rw [DiagonalTallyAllocation.BeforeTasks.footprint]; omega
  have hdir : t.cube.hostDirectory < 2^w := by omega
  have cells : t.cube.cells < 2^w := by omega
  have sizes := room.markers
  have endSort := room.bundle_fit.rankEnd
  have entries : D.entries < 2^w := by omega
  have offBound : table.ends < 2^w := by dsimp [table,control,controlsBase,bases] at controlFit ⊢; omega
  have liveBound : table.livePairs < 2^w := by dsimp [table,control,controlsBase,bases] at controlFit ⊢; omega
  have liveFit : D.teams*D.sites ≤ control := by dsimp [control,controlsBase,bases]; omega
  have positive : 1 ≤ D.teams := by rw [teams]; have := team.isLt; omega
  have sites : D.sites < 2^w := by
    have h := Nat.mul_le_mul_right D.sites positive
    rw [Nat.one_mul] at h; omega
  have cables : t.cube.cables < 2^w := by dsimp [control,controlsBase,bases] at controlFit; omega
  have proc : readings after a.frame=team.val := by
    have e := val 0
    exact e.trans (Nat.mod_eq_of_lt teamBound)
  have nr : readings after (a.frame+1)=D.teams :=
    (val 1).trans ((Nat.mod_eq_of_lt teamFit).trans teams.symm)
  have c72 := ext 41
  rw [signedProfileExtension_taskWord t old D origin t.cube.cables t.cube.cells raw team.val subtotal fresh profile gates outputs width off ell 41 (by decide)] at c72
  refine ⟨proc,(val 15).trans (Nat.mod_eq_of_lt cells),(ext 35).trans (Nat.mod_eq_of_lt entries),
    c72.trans (signed_hostWord t old raw team.val subtotal hdir),
    (ext 56).trans (Nat.mod_eq_of_lt offBound),(val 7).trans (Nat.mod_eq_of_lt cables),
    (ext 34).trans (Nat.mod_eq_of_lt liveBound),?_,(ext 61).trans (Nat.mod_eq_of_lt (by omega : control < 2^w))⟩
  rw [nr,show readings after (a.frame+67)=D.sites from (ext 36).trans (Nat.mod_eq_of_lt sites)]

/-- Both parts of the emitted literal control vector are read from the same
geometry return, before the private placement and directory stores. -/
theorem profile_open_controlWords {S Z : Type*} [Fintype S] [Fintype Z]
    {s edges n cells e k b J ports o origin : ℕ} (t : SignedTaskArena.Layout)
    (fits : ∀ i : Fin 37, t.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells e k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin J → Fin s) (live : Fin ports → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (GeometryFrameEncoding.Outputs o b))
    (source : VerifierNetwork.Frame Z S) (input : Z → Bool) (width : b ≤ w) (profile : Memory w) :
    let vector := allTaskControls t b fits
    let head := fun i : Fin 28 => vector (i.castAdd 9)
    let tail := fun i : Fin 9 => vector (Fin.natAdd 28 i)
    (∀ i, readings profile (origin+i.val)=ParseBatchSort.value (fun j =>
      (controlEmitter F hk old live (withControls tail rest) source head).eval input (i,j))) →
    ∀ i : Fin 37, readings profile (controlsBase origin edges cells J ports+i.val)=t.controls i.val := by
  intro vector head tail output
  obtain ⟨primary,extra,_⟩ := sparse_argument_controls F hk old live rest source head tail input origin profile width output
  refine Fin.addCases (m:=28) (n:=9) (fun i => primary i) (fun j => ?_)
  have h : readings profile (controlsBase origin edges cells J ports+28+j.val)=t.controls (28+j.val) := extra j
  simpa only [Fin.val_natAdd,Nat.add_assoc] using h

/-- The stable marker certificate and signed directory fields survive the real
private-prefix stores and publication of the demand records before the geometry. -/
theorem open_directory_published {t : SignedTaskArena.Layout} {D : Directory.Layout} {frame origin next gap team b : ℕ}
    {m placed : Memory w} (pp lp : ℕ → ℕ × ℕ)
    (owner : Fin D.entries → Fin t.cube.cells) (header : Fin D.entries → BottomReports.BundleHeader)
    (rect : t.cube.cells+6*D.entries+t.cube.cells ≤ 2^b)
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings m) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) :
    let control := controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
    let table := bases origin t.cube.cables t.cube.cells D.entries
    let fields := t.OpenFields team frame table.ends control table.livePairs (D.teams*D.sites) D.entries
    let published := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    fields (readings m) → (∀ i : Fin 37, readings m (control+i.val)=t.controls i.val) →
      BottomReports.BundleSort.SectionSpec rect owner header (readings m) t.p.bundlePayload → control ≤ t.p.bundlePayload →
      fields published ∧ (∀ i : Fin 37, published (control+i.val)=t.controls i.val) ∧
      BottomReports.BundleSort.SectionSpec rect owner header published t.p.bundlePayload := by
  intro control table fields published frameOk controls sort payload
  have row := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have geometry (addr : ℕ) (hi : control ≤ addr) : published addr=readings m addr := by
    have eq : addr=control+(addr-control) := by omega
    rw [eq]
    exact congrArg Fin.val (directoryPublished_control (live:=D.teams*D.sites) (D.directory pp lp)
      place low (by omega) (addr-control))
  refine ⟨frameOk.transfer t (fun i hi => ?_),fun i => (geometry _ (Nat.le_add_right ..)).trans (controls i),
    sort.transfer (fun addr lo _ => geometry _ (payload.trans lo))⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  exact congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega) _ (by omega) (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenPlacement.lean
section

/-! # Original bundle slots at the actual pre-writer native directory return

The grouped allocator's scheduled input and physical cell directory recover
the same six bundle words as the real RAM returned after both native directory
programs. Private placement pairs live below the secondary header and survive
the positive-width demand publication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Packing BottomReports RoutingOutputs DiagonalTallyAllocation

variable {ar : CubeArena.Layout} {W frame origin next gap R : ℕ} {D : Directory.Layout}
variable (axis : Fin (ar.n+1)) (pp lp : ℕ → ℕ × ℕ)
variable {profile placed : Memory W} {entry input : ℕ → ℕ}

local_atom "ctrl" => controlsBase origin ar.cables ar.cells D.entries (D.teams*D.sites)
local_atom "l" => privateLayout frame origin ar.cables ar.cells D.entries D.description gap
local_atom "banks" => ar.cellWriter frame ctrl axis
local_atom "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The actual checked schedule supplies the two private words consulted by
each source header and the installed bank pointer of its true owner. The
result identifies every six-word header with the final physical memory. -/
theorem NativeEntry.open_placement {bits : ℕ} (native : NativeEntry ar frame ctrl axis R input pubMem entry)
    (place : (l).Image (readings profile) D.entries (readings placed))
    (fit : (l).Fits bits (readings profile)) (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (controlEnd : ctrl+37 ≤ ar.header.header) :
    (l).raw+2*D.entries ≤ (banks).dest ∧
    ∃ scheduled, (∀ i : Fin D.entries, scheduled ((l).raw+2*i.val)=readings placed ((l).raw+2*i.val) ∧
      scheduled ((l).raw+2*i.val+1)=readings placed ((l).raw+2*i.val+1)) ∧
      ∀ i : Fin D.entries, ∀ copies base fine incoming cap,
        rawHeader ((banks).written scheduled ar.cells) (l).raw ar.hostDirectory i.val copies base fine incoming cap =
          rawHeader entry (l).raw ar.hostDirectory i.val copies base fine incoming cap := by
  obtain ⟨scheduled,_,img⟩ := native.image
  have head := ar.writer_order
  have group := ar.group_order
  have before : (l).raw+2*D.entries ≤ ctrl := by dsimp only [privateLayout,controlsBase,bases]; omega
  have start : origin ≤ (l).raw := by dsimp only [privateLayout,bases]; omega
  have hdr : ar.header.header ≤ (banks).dest := by
    change ar.header.header ≤ ar.hostDirectory
    omega
  have cap := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have atPlaced (a : ℕ) (lo : origin ≤ a) (hi : a<ar.header.header) : entry a=readings placed a :=
    (native.low a hi).trans (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
      (by omega) (.inr (by omega))))
  have clear (i : Fin D.entries) (j : ℕ) (hj : j<2) :
      scheduled ((l).raw+2*i.val+j) = readings placed ((l).raw+2*i.val+j) := by
    have h := i.isLt
    have bounds : (l).raw+2*i.val+j < ar.header.header := by omega
    exact (img.beforeHeader _ bounds).symm.trans (atPlaced _ (by omega) bounds)
  refine ⟨before.trans ((by omega : ctrl ≤ ar.header.header).trans hdr),scheduled,
    fun i => ⟨clear i 0 (by decide),clear i 1 (by decide)⟩,?_⟩
  intro i copies base fine incoming capWords
  let c := (l).owner (readings profile) i.val
  have owner := place.owner_eq fit i.isLt
  have count : c<ar.cells := fit.owners i.val i.isLt
  let actual := (banks).written scheduled ar.cells
  have same (j : ℕ) (hj : j<2) : actual ((l).raw+2*i.val+j)=entry ((l).raw+2*i.val+j) := by
    have h := i.isLt
    have e : (l).raw+2*i.val+j<ar.header.header := by omega
    exact ((banks).written_outside scheduled ar.cells _ (.inl (e.trans_le hdr))).trans (img.beforeHeader _ e).symm
  have raw : entry ((l).raw+2*i.val) = c :=
    (atPlaced _ (by omega) (by have := i.isLt; omega)).trans owner
  have ptr : actual (ar.hostDirectory+2*c+1)=entry (ar.hostDirectory+2*c+1) := by
    have cell := ((banks).written_at scheduled count).2
    apply cell.trans
    rw [Nat.mul_comm 2 c]
    exact (img.hostRows c count).2.symm
  change rawHeader actual _ _ _ _ _ _ _ _ = _
  have first : actual ((l).raw+2*i.val)=entry ((l).raw+2*i.val) := same 0 (by decide)
  simp only [rawHeader,first,same 1 (by decide),raw,ptr]

/-- Signed geometry words encode the absolute receiving base and bundle site.
The fit of control 11 alone bounds the complete cube reservation, including
the bank end, in the geometry output width. -/
theorem signed_cellWriter_fit (t : SignedTaskArena.Layout) (axis : Fin (t.cube.n+1)) {bits frame control : ℕ}
    (positive : 0 < t.cube.header.d) (low : frame+112 ≤ t.cube.header.header)
    (ctl : control+37 ≤ t.cube.header.header) (fit : t.controls 11 < 2^bits) :
    (t.cube.cellWriter frame control axis).Fits bits := by
  have deck : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have after := t.constants_le_before
  have four : t.before.start ≤ t.before.four := by
    dsimp only [BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  change t.before.four < 2^bits at fit
  exact t.cube.cellWriter_fits frame control axis positive low (by omega) (deck.trans (after.trans four) |>.trans_lt fit)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenProfile.lean
section

/-! # Original signed bundle headers and controls at the native data-writer entry

The signed geometry output gives both marked sort banks. The physical placement
of the private originals and the native receiving-bank writer give the actual
six fields of each header at data-writer entry. The emitter's controls, sort
and required frame fields all survive into that same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM VerifierNetwork GeometryFrameEncoding ParseBatchSort Packing PackedHistoryCircuit
open BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z] {W r s n d k bits b q o frame origin next gap team R : ℕ}
variable {P : Type} [Fintype P] {len : P → ℕ} {N M : Network r P len}
variable (t : SignedTaskArena.Layout) (D : Directory.Layout) (axis : Fin (t.cube.n+1))
variable (pp lp : ℕ → ℕ × ℕ) (retain : Retains N M) (cell : M.Site → Fin t.cube.cells)
variable (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin n)
variable (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (F : Fields s t.cube.cables n t.cube.cells d k bits (S ⊕ Bool)) (hk : k ≤ bits)
variable (shape : Fin D.entries → Shape) (valid : Frame (S ⊕ Bool) Unit)
variable (first : Frame (S ⊕ Bool) (Fin q × Fin bits)) (rest : Frame (S ⊕ Bool) (Outputs o bits))
variable (sewn : Frame Z S) (input : Z → Bool) (profile placed : Memory W) (entry : ℕ → ℕ)

local_atom "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local_atom "tables" => bases origin t.cube.cables t.cube.cells D.entries
local_atom "l" => privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap
local_atom "banks" => t.cube.cellWriter frame ctrl axis
local_atom "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- All three pre-writer sources on the genuine checked-group return, with
the absolute bundle fields read from the returned physical RAM. The global
signed frame can be supplied by the chosen-profile boot and the output bounds
by the signed arena's length ceiling. -/
theorem NativeEntry.open_sources_of_profile {inputMem : ℕ → ℕ}
    (native : NativeEntry t.cube frame ctrl axis R inputMem pubMem entry)
    (room : t.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^b) W)
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (payload : t.p.bundlePayload=ctrl+37+q) (rank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (fitControls : ∀ i : Fin 37, t.controls i.val < 2^bits)
    (frameWords : t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings profile))
    (place : (l).Image (readings profile) D.entries (readings placed))
    (positive : 0<t.cube.header.d) (word : bits ≤ W) (keysFit : t.cube.cells < 2^k)
    (descFit : D.description < 2^bits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^bits)
    (copies : ∀ i, (shape i).copies < 2^bits)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^bits)
    (codes : ∀ c, (F.cells c).val=c.val)
    (cellFit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^bits)
    (capacity : ∀ c, suppliedSize M cell c+gap+Directory.DataSlabs.size (cell ∘ retain.site ∘ original)
      (fun _ => D.description) c ≤ t.cube.cellStride) :
    let x := (withSewnFields sewn).eval input
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let header := fun i => geometryHeader retain siteID F (x:=x) (l) entry t.cube.hostDirectory original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let vector := allTaskControls t bits fitControls
    let head := fun i : Fin 28 => vector (i.castAdd 9)
    let tail := fun i : Fin 9 => vector (Fin.natAdd 28 i)
    let headers := withHeaderBanks (banks) F b old D.description gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old (portID ∘ live) (withControls tail suffix) sewn head
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries entry ∧ (∀ i : Fin 37, entry (ctrl+i.val)=t.controls i.val) ∧
        SectionSpec room.markers (cell ∘ host) header entry t.p.bundlePayload := by
  intro x host old header vector head tail headers suffix emit net words
  have bound := room.controlEnd
  have start : origin ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have firstWord : frame+112 ≤ t.cube.header.header := by omega
  have fitBanks := signed_cellWriter_fit t axis positive firstWord bound (fitControls 11)
  have fitWord : t.before.four < 2^bits := fitControls 11
  have before : t.before.start ≤ t.before.four := by
    dsimp only [DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
      DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
      DiagonalTallyAllocation.BeforeTasks.tailWidths]; omega
  have headerFit := (t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt fitWord
  have liveEnd : (tables).livePairs ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have geo := (profile_headerBanks (banks) F hk old (portID ∘ live) D.description gap shape valid first rest sewn
    head tail input origin profile word words).1
  have loc := frameWords.controlWord
  have layoutFit := geo.privateFit_of_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap (by omega) (by rw [loc]; omega) (by omega) (fitControls 10) capacity
  obtain ⟨separate,scheduled,keep,same⟩ := native.open_placement axis pp lp place layoutFit low reserve bound
  have positioned : 2^b ≤ 2^bits := by have := room.payloadEnd; omega
  have fitsCell c := (geo.private_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap c).trans_le (capacity c)
  have h := profile_header_sections (banks) F hk D.description gap shape valid first rest sewn head tail input
    origin profile word retain cell aux siteID edgeID portID original live frame (readings placed) scheduled
    room.markers keysFit positioned fitBanks descFit scanFit copies stride codes cellFit net place layoutFit
    keep (.inl separate) fitsCell words
  have originalSort : SectionSpec room.markers (cell ∘ host) header (readings profile) t.p.bundlePayload := by
    rw [payload]
    apply Eq.mp _ h
    congr 1
    funext i
    exact same i _ _ _ _ _
  have ctl := profile_open_controlWords t fitControls F hk old (portID ∘ live) suffix sewn input word profile words
  obtain ⟨f,actual,sort⟩ := open_directory_published pp lp (cell ∘ host) header room.markers place low reserve
    frameWords ctl originalSort (by omega)
  refine ⟨f.transfer t (fun i hi => native.low _ (by simp at hi; omega)),fun i => ?_,
    sort.transfer (fun a _ hi => native.low a (by have := room.rankEnd; omega))⟩
  · exact (native.low _ (by have := i.isLt; omega)).trans (actual i)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorReportPublishedWidths.lean
section

/-! # Physical canonical widths after private placement and demand publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA Crossing CellAddresses CellAddressCircuit CellAddressPhysical

variable {dim sites cables ports cells cellBits lenBits bits w frame origin next gap : ℕ}
variable {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
variable (cell : N.Site → Fin cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin cables) (portID : P ↪ Fin ports)
variable (F : Fields sites cables ports cells cellBits lenBits bits σ) {x : σ → Bool}
variable (D : Directory.Layout) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
local_atom "tables" => bases origin cables cells D.entries
local_atom "plan" => privateLayout frame origin cables cells D.entries D.description gap

/-- Private placement and demand publication preserve the entire cable
geometry and canonical-width prefix, including every occupied and unused row. -/
theorem published_geometry {D : Directory.Layout} {frame origin cables cells next gap : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (a : ℕ) (start : origin ≤ a) (stop : a < (bases origin cables cells D.entries).counters) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  have packed := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  dsimp only [bases] at stop
  have old := place.outside a (fun j _ => by dsimp only [privateLayout,bases]; omega)
    (Or.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
    (by omega) (.inr (by omega)))).trans old

/-- Publishing the sparse demand directory preserves the native canonical
supplied widths. Each width is the original network's true sum of supplied
bits at this cell, also for a cell with no incoming data. -/
theorem Image.published_supplied
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (plan).Image (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) (c : Fin cells) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp))
      ((tables).ends+2*cables+c.val)=suppliedSize N cell c := by
  have orig := (image.placed N cell aux siteID edgeID portID F net codes fits original live origin (readings profile)).2.1 c
  let a := (tables).ends+2*cables+c.val
  have hi := c.isLt
  have addr : a=(tables).supplied+c.val := by dsimp only [a,bases]; rw [Nat.mul_comm cables 2]
  exact (published_geometry pp lp place low reserve a (by dsimp only [a,bases]; omega)
    (by dsimp only [a,bases]; omega)).trans (addr ▸ orig)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenControlSources.lean
section

/-! # Reading the physical control and sort operands appended to the frozen terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM VerifierNetwork GeometryFrameEncoding ParseBatchSort Packing PackedHistoryCircuit
open CellPacketGeometry BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {Z : Type*} [Fintype Z] {W r s n d k bits b frame origin next gap team R : ℕ}
variable {P : Type} [Fintype P] {len : P → ℕ} {N M : Network r P len}
variable (t : SignedTaskArena.Layout) (D : Directory.Layout) (axis : Fin (t.cube.n+1))
variable (pp lp : ℕ → ℕ × ℕ) (retain : Retains N M) (cell : M.Site → Fin t.cube.cells)
variable (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin n)
variable (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (F : Fields s t.cube.cables n t.cube.cells d k bits Z) (x : Z → Bool)
variable (shape : Fin D.entries → Shape) (valid : Frame Z Unit)
variable (profile placed : Memory W) (entry : ℕ → ℕ)

local_atom "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local_atom "tables" => bases origin t.cube.cables t.cube.cells D.entries
local_atom "l" => privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap
local_atom "banks" => t.cube.cellWriter frame ctrl axis
local_atom "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The signed geometry producer may append its two pre-sorted bundle banks
after the complete cell packet. Their actual emitted words, together with the
routing image and the 37 controls on that same profile run, determine all
original absolute slot and incidence fields in the post-directory RAM. -/
theorem NativeEntry.open_sources_of_frozen_words {inputMem : ℕ → ℕ}
    (native : NativeEntry t.cube frame ctrl axis R inputMem pubMem entry)
    (room : t.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^b) W)
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (payload : ctrl ≤ t.p.bundlePayload) (rank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (fitControls : ∀ i : Fin 37, t.controls i.val < 2^bits)
    (frameWords : t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings profile))
    (place : (l).Image (readings profile) D.entries (readings placed))
    (positive : 0<t.cube.header.d) (keysFit : t.cube.cells < 2^k)
    (descFit : D.description < 2^bits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^bits)
    (copies : ∀ i, (shape i).copies < 2^bits)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^bits)
    (codes : ∀ c, (F.cells c).val=c.val)
    (cellFit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^bits)
    (capacity : ∀ c, suppliedSize M cell c+gap+Directory.DataSlabs.size (cell ∘ retain.site ∘ original)
      (fun _ => D.description) c ≤ t.cube.cellStride) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let header := fun i => geometryHeader retain siteID F (x:=x) (l) entry t.cube.hostDirectory original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old D.description (bankConfig (banks) gap valid) shape
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    Image F old (portID ∘ live) x origin (readings profile) →
    (∀ j : Fin 37, readings profile (ctrl+j.val)=t.controls j.val) →
    (∀ j : Fin (2^b+2^b), readings profile (t.p.bundlePayload+j.val) =
      value (fun h => (geometry (source t.cube.cells b up)).eval x (.inl (j,h)))) →
      t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries entry ∧ (∀ i : Fin 37, entry (ctrl+i.val)=t.controls i.val) ∧
        SectionSpec room.markers (cell ∘ host) header entry t.p.bundlePayload := by
  intro host old header up net geo ctl sorted
  have bound := room.controlEnd
  have start : origin ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have firstWord : frame+112 ≤ t.cube.header.header := by omega
  have fitBanks := signed_cellWriter_fit t axis positive firstWord bound (fitControls 11)
  have fitWord : t.before.four < 2^bits := fitControls 11
  have before : t.before.start ≤ t.before.four := by
    dsimp only [DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
      DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
      DiagonalTallyAllocation.BeforeTasks.tailWidths]; omega
  have headerFit := (t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt fitWord
  have liveEnd : (tables).livePairs ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have loc := frameWords.controlWord
  have layoutFit := geo.privateFit_of_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap (by omega) (by rw [loc]; omega) (by omega) (fitControls 10) capacity
  obtain ⟨separate,scheduled,keep,same⟩ := native.open_placement axis pp lp place layoutFit low reserve bound
  have positioned : 2^b ≤ 2^bits := by have := room.payloadEnd; omega
  have fitsCell c := (geo.private_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap c).trans_le (capacity c)
  let after := (banks).written scheduled t.cube.cells
  let publishedHeader := fun i => geometryHeader retain siteID F (x:=x) (l) after (banks).dest original i
    (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
  have placedSort : SectionSpec room.markers (cell ∘ host) publishedHeader (readings profile) t.p.bundlePayload := by
    refine SectionSpec.of_cellBanks retain (banks) cell aux siteID edgeID portID F net codes cellFit frame origin
      D.description gap original live valid shape (readings profile) (readings placed) scheduled (readings profile)
      t.p.bundlePayload room.markers keysFit positioned
      (fun c => bankConfig_fits (banks) fitBanks gap (by change gap ≤ t.cube.cellStride; have h := capacity c; omega) c)
      descFit scanFit copies stride geo place layoutFit keep (.inl separate) ?_ sorted
    intro i
    exact bankHeader_fits (banks) (l) fitBanks (readings profile) (readings placed) scheduled layoutFit rfl place
      keep (.inl separate) fitsCell i _ _ _ _ _
  have originalSort : SectionSpec room.markers (cell ∘ host) header (readings profile) t.p.bundlePayload := by
    apply Eq.mp _ placedSort
    congr 1
    funext i
    exact same i _ _ _ _ _
  obtain ⟨f,actual,sort⟩ := open_directory_published pp lp (cell ∘ host) header room.markers place low reserve
    frameWords ctl originalSort (by omega)
  refine ⟨f.transfer t (fun i hi => native.low _ (by simp at hi; omega)),fun i => ?_,
    sort.transfer (fun a _ hi => native.low a (by have := room.rankEnd; omega))⟩
  · exact (native.low _ (by have := i.isLt; omega)).trans (actual i)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportPublishedExtent.lean
section

/-! # The two report widths after private placement and demand publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The complete tail after the private placement pairs survives the two
native writers. This includes every live pair, every private cell extent and
the word that points to the original site inside that cell. -/
theorem published_after_private_pairs {D : Directory.Layout} {frame origin cables cells next gap w : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (a : ℕ) (above : (bases origin cables cells D.entries).livePairs ≤ a) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  dsimp only [bases] at above
  have packed := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have h := place.outside a (fun j hj => by dsimp only [privateLayout,bases]; omega)
    (.inr (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
    (by omega) (.inr (by omega)))).trans h

/-- The first appended column at a cell retains its entire private extent. -/
theorem published_private_extent {D : Directory.Layout} {frame origin cables cells next gap w ports : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) (c : Fin cells) :
    let a := (bases origin cables cells D.entries).livePairs+2*ports+c.val
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  intro a
  exact published_after_private_pairs pp lp place low reserve a (by dsimp only [a]; omega)

variable {dim sites cables ports cells cb lb bits w frame origin next gap o : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
    (cell : N.Site → Fin cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites)
    (edgeID : N.Edge ↪ Fin cables) (portID : P ↪ Fin ports) (F : Fields sites cables ports cells cb lb bits σ)
    {x : σ → Bool} (D : Directory.Layout) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
local_atom "table" => bases origin cables cells D.entries
local_atom "published" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The columns used by the report preparation are the supplied size and
the sum of the guessed wires and the private program sizes on this exact
network, including empty cells. -/
theorem Image.published_reportWidths
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((cells+(D.entries+cells))+o),
      profile (origin+cables*3+count cables cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (c : Fin cells) :
    published ((table).ends+2*cables+c.val)=suppliedSize N cell c ∧
      published ((table).livePairs+2*(D.teams*D.sites)+c.val)=guessedSize N cell c+siteSize N cell c aux := by
  refine ⟨image.published_supplied N cell aux siteID edgeID portID F D original live pp lp net codes fit place low reserve c,
    (published_private_extent pp lp place low reserve c).trans ?_⟩
  exact (owned_words N cell aux siteID edgeID portID F net fit original rest origin profile width words).1 c

/-- At each originally present site ordinal, the published pointer is the
actual start of that site's private program bank in its receiving cell. -/
theorem published_original_siteBase
    (net : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((cells+(D.entries+cells))+o),
      profile (origin+cables*3+count cables cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (i : Fin D.entries) :
    published ((table).livePairs+2*(D.teams*D.sites)+cells+i.val)=
      siteBase N cell (cell (original i)) siteID aux ⟨original i,rfl⟩ := by
  exact (published_after_private_pairs pp lp place low reserve _ (by omega)).trans
    ((owned_words N cell aux siteID edgeID portID F net fit original rest origin profile width words).2.1 i)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedHostCables.lean
section

/-! # The host's cable rows after the actual placement, publication, and owned pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM Crossing

variable {dir : Directory.Layout} {frame origin cables cells base gap w : ℕ}
    {profile placed : Memory w} (pp lp : ℕ → ℕ × ℕ)

local_atom "pr" => privateLayout frame origin cables cells dir.entries dir.description gap
local_atom "pubMem" => readings (Directory.ISA.publish placed frame base (dir.directory pp lp))

/-- The cable triples and endpoint pointers precede every private-placement write,
and follow the actual sparse demand directory. -/
theorem published_cable_words (place : (pr).Image (readings profile) dir.entries (readings placed))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin) :
    ∀ a, origin ≤ a → a < origin+5*cables → pubMem a=readings profile a := by
  intro a lo hi
  have plen := Nat.mul_le_mul_left 7 (dir.directory_length_le pp lp)
  have p := place.outside a (fun j hj => by dsimp only [privateLayout,bases]; omega)
    (.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame base (dir.directory pp lp) a
    (by omega) (.inr (by omega)))).trans p

/-- Publication rewrites one header entry. All six routing header fields of the
actual emitted geometry survive both private placement and directory publication. -/
theorem published_routing_header (place : (pr).Image (readings profile) dir.entries (readings placed))
    (hdr : Header frame origin cables cells dir.entries (readings profile))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin) :
    Header frame origin cables cells dir.entries pubMem := by
  have keep (i : ℕ) (lt : i<112) (ne : i≠9) : pubMem (frame+i)=readings profile (frame+i) := by
    have p := place.outside (frame+i) (fun j hj => by dsimp only [privateLayout,bases]; omega)
      (.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
    exact (congrArg Fin.val (CableTriples.published_outside placed frame base (dir.directory pp lp) (frame+i)
      (by omega) (.inl (by omega)))).trans p
  exact ⟨(keep 6 (by decide) (by decide)).trans hdr.cables,
    (keep 7 (by decide) (by decide)).trans hdr.edges,
    (keep 11 (by decide) (by decide)).trans hdr.cells,
    (keep 64 (by decide) (by decide)).trans hdr.privatePairs,
    (keep 65 (by decide) (by decide)).trans hdr.livePairs,
    (keep 87 (by decide) (by decide)).trans hdr.ends⟩

end Packing.RoutingOutputs

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube RoutingISA ParseBatchSort VPVNP.BurstRAM FiniteEvaluator
open scoped Classical

variable {D sz n d k b w frame origin base gap : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} {ar : CubeArena.Layout} {dir : Directory.Layout}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin n)
    (F : Fields sz ar.cables n ar.cells d k b σ) {x : σ → Bool} {A : ℕ}
    {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    {profile placed : Memory w} {written out : ℕ → ℕ}
local_atom "pr" => privateLayout frame origin ar.cables ar.cells dir.entries dir.description gap

/-- The two cable passes at the owned return see the true cable and endpoint addresses
from the emitted geometry, including vacant ordinals and zero-width edges. -/
theorem CableRows.ofPublished (rep : Represents N cell aux siteID edgeID portID F x)
    (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : Image F old ports x origin (readings profile))
    (pp lp : ℕ → ℕ × ℕ)
    (place : (pr).Image (readings profile) dir.entries (readings placed))
    (hdr : Header frame origin ar.cables ar.cells dir.entries (readings profile))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin)
    (endGeo : origin+5*ar.cables ≤ ar.header.header)
    (retention : CubeAllocation.HostRetention ar frame
      (readings (Directory.ISA.publish placed frame base (dir.directory pp lp))) written out) :
    CableRows N cell edgeID portID (HostScatter.Layout.fromFrame frame out) out := by
  have pointers := retention.header (published_routing_header pp lp place hdr first reserve)
  apply CableRows.ofImage N cell edgeID portID _ _ aux siteID F rep ids fieldRoom img
    pointers.cables pointers.ends pointers.edges
  intro a lo hi
  exact (retention.geometry (by omega) a lo (hi.trans_le endGeo)).trans
    (published_cable_words pp lp place first reserve a lo hi)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorReportedFragmentInput.lean
section

/-! # The actual fragment directory on a finite report matrix return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator ScheduleClock BorderVNP.Cube Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice

variable {W w s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (pub : Arg → Word W) (reported : Memory W) (a : Layout)
    (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width tail : ℕ)

local_atom "head" => readings pub 0
local_atom "rows" => (dir.directory pp lp)
local_atom "firstFree" => (raw+7*dir.candidates)
local_atom "origin" => (Allocation.dest firstFree profile gates words width)
local_atom "tables" => (bases origin a.cube.cables a.cube.cells dir.entries)
local_atom "ctl" => (controlsBase origin a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites))

set_option maxHeartbeats 500000 in
/-- The fragment input on a real report exit, using the original physical
geometry, the private placement, and the retained directory of the native
writer. In particular all thirty-seven controls still read their emitted
values, and the fragment width field addresses the genuine cable table. -/
theorem ReportWords.fragment_input {signed : Bool} {geom placed : Memory W} {written input : ℕ → ℕ} {teams gap : ℕ}
    {original : Fin dir.entries → N.Site} {live : Fin (dir.teams*dir.sites) → P}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings geom))
    (place : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings geom) dir.entries (readings placed))
    {readerIn readerGuess readerGates : ℕ} (high : a.endAddress W readerIn readerGuess readerGates < 2^W)
    (cube : a.cube.header.header=Allocation.stop firstFree profile gates words width W)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)+
      ((a.cube.cells+(dir.entries+a.cube.cells))+(37+tail))) ≤ words)
    (base : head+112 ≤ raw) (rawAt : readings placed (head+8)=raw)
    (capacity : (rows).length+a.cube.header.d.choose 2 ≤ a.cube.maxRows)
    (controlWords : ∀ i : Fin 37, written (ctl+i.val)=a.controls i.val)
    (axis : Fin (a.cube.n+1)) :
    let initial := readings (Directory.ISA.publish placed head raw rows)
    Header head origin a.cube.cables a.cube.cells dir.entries initial →
    initial (head+92)=ctl → initial (head+72)=a.cube.hostDirectory →
    LabelIndex.Endpoints (LabelIndex.layout head initial) initial →
    NativeEntry a.cube head ctl axis teams input initial written →
    ReportWords a head initial written (readings reported) signed →
    ∃ fr : FragmentDirectoryInput pub reported,
      fr.bucket=a.fragments.bucket (fr.layout.stream (readings reported)).length ∧
      a.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=a.cube.cables ∧ fr.layout.count≤a.cube.maxRows ∧
      fr.control=ctl ∧ (∀ i : Fin 37, readings reported (ctl+i.val)=a.controls i.val) ∧
      FragmentRows.SparseGeometry a fr.layout (tables).ends ctl := by
  intro initial header control bank endpoints entry retained
  have rawBound := dir.directory_length_le pp lp
  have start : firstFree ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have before : ctl+37 ≤ a.cube.header.header :=
    cube ▸ FragmentRows.controls_before_header (fresh:=firstFree) (u:=profile) (k:=gates) (b:=width) (w:=W) complete
  have offsets : origin+5*a.cube.cables+a.cube.cells ≤ ctl ∧
      (tables).ends+2*a.cube.cables+a.cube.cells ≤ ctl := by
    dsimp only [controlsBase,bases]
    omega
  obtain ⟨startLimit,_,_,lastQuad⟩ := FragmentRows.arena_order a
  have limit := (FragmentRows.fragment_limit_le a W readerIn readerGuess readerGates).trans_lt high
  have countFits : (rows).length < 2^W := by omega
  have countAt : initial (head+9)=(rows).length := by
    change (Directory.ISA.publish placed head raw rows (head+9)).val=_
    rw [Directory.ISA.publish,Function.update_self]
    exact Nat.mod_eq_of_lt countFits
  have originalAt : initial (head+8)=raw :=
    (congrArg Fin.val (CableTriples.published_outside placed head raw rows (head+8) (by omega) (.inl (by omega)))).trans rawAt
  have saved (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) (n90 : j≠90) (n35 : j≠35) :=
    retained.frame_word j hj n13 n46 n90 (fun _ => n35)
  have header' : Header head origin a.cube.cables a.cube.cells dir.entries (readings reported) :=
    ⟨(saved 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.cables,
     (saved 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.edges,
     (saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.cells,
     (saved 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.privatePairs,
     (saved 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.livePairs,
     (saved 87 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.ends⟩
  have ctrl := (saved 92 (by decide) (by decide) (by decide) (by decide) (by decide)).trans control
  have host := (saved 72 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bank
  have rawPtr := (saved 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans originalAt
  have rowCount := (saved 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans countAt
  have wordsKept (i : Fin 37) : readings reported (ctl+i.val)=a.controls i.val := by
    have hi := i.isLt
    exact (retained.geometry _ (by omega) (by omega)).trans
      ((entry.low _ (by omega)).symm.trans (controlWords i))
  have geomKept (z : ℕ) (lo : origin ≤ z) (hi : z<origin+5*a.cube.cables+a.cube.cells) :
      readings reported z=readings geom z :=
    (retained.geometry z (by omega) (by omega)).trans
      (published_geometry pp lp place base start z lo (by dsimp only [bases]; omega))
  have ep := retained.endpoints endpoints header.cables header.edges originalAt countAt
    (by omega) (by omega) base (by omega)
  obtain ⟨scheduled,_,assigned⟩ := entry.image
  let fr := FragmentDirectoryInput.ofPublication pub reported a N cell aux siteID edgeID portID F rep codes fits stride
    dir pp lp raw profile gates words width tail high cube complete header' ctrl wordsKept base rawPtr rowCount
    (by omega) host image geomKept axis assigned retained.banks ep
  have e : fr.layout.host.count=a.cube.cables := header'.edges
  have n : fr.layout.count≤a.cube.maxRows := rowCount.trans_le (by omega)
  have sup : fr.layout.supplied=(tables).ends+2*a.cube.cables := by
    change readings reported (head+87)+2*readings reported (head+7)=_
    rw [header'.ends,header'.edges]
  exact ⟨fr,rfl,header'.cells.symm,e,n,rfl,wordsKept,ctrl,before,host,sup,sup ▸ offsets.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedFragmentPublication.lean
section

/-! # Retained fragment tables on the signed report return

The assigned cell reports can change primary word 35. The host pointers and
all the fields used by the fragment emitter survive every report choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube FiniteEvaluator Evaluator Evaluator.ScheduleClock
open DiagonalTallyAllocation DiagonalTallyCellReports

variable {w team offsets ctl live ports bundles b description : ℕ} (a : Layout)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {initial written : ℕ → ℕ}
local_atom "frame" => (pub 0).val
local_atom "H" => a.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- The signed reporter preserves the four read tables and physical host-bank
pointers of the fragment program even when every sampled report bit is arbitrary. -/
theorem Layout.signed_report_words {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {banks : CellBanks.Layout} (opened : Returns Evaluator.SignedPrep.controls pub mac bank entry)
    (reported : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (seed : PreparedReportInput pub opened.val.2.2 cs q description)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (position : OpenSuffix.Placement H a.cube a.before frame (readings entry))
    (allocation : ReportAllocation a.before a.after banks l cs q) (start : banks.bankStart=a.cube.cellBank) :
    ReportWords a frame initial written (readings reported.val.2.2) true := by
  have openedImage := ((OpenSuffix.run H ready).sound opened.property).2
  have low (x : ℕ) (before : x<a.cube.cellBank) (n35 : x≠frame+35) (n90 : x≠frame+90) :
      readings reported.val.2.2 x=readings entry x := by
    have stayed := report_return_before_cells seed allocation reported (x:=x) (start ▸ before)
      (seed.framePointer ▸ n35)
    exact (congrArg Fin.val stayed).trans ((congrFun openedImage x).trans (a.open_image_low owner header position x before n90))
  refine ⟨keep.primary,?_,?_⟩
  · intro x hx n13 n46 n90 n35
    exact (low x (hx.trans_le a.open_table_order.1) (n35 rfl) n90).trans (keep.lower x hx n13 n46)
  · intro c hc
    obtain ⟨first,pubEnd,link,ownerEnd,pairEnd,hostEnd,_,_⟩ := a.cube.writer_order
    have below := a.open_table_order
    have primary := keep.primary
    have whole : a.cube.publicBase ≤ a.cube.hostDirectory+c*2+1 ∧ a.cube.hostDirectory+c*2+1 < a.cube.records := by omega
    exact (low _ (by omega) (by omega) (by omega)).trans (keep.tables _ whole.1 whole.2)

/-- The emitter's raw row count is the length of the compacted public
directory, including on a signed report that overwrites primary word 35. -/
theorem ReportWords.compacted_count {a : Layout} {wordBase raw : ℕ} {placed : Memory w}
    {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {result written : ℕ → ℕ} {signed : Bool}
    (h : ReportWords a wordBase (readings (Packing.Directory.ISA.publish placed wordBase raw (dir.directory pp lp))) written result signed)
    (fit : (dir.directory pp lp).length < 2^w) :
    (FragmentRows.Layout.fromFrame wordBase result).count=(dir.directory pp lp).length := by
  change result (wordBase+9)=_
  rw [h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)]
  change (Packing.Directory.ISA.publish placed wordBase raw (dir.directory pp lp) (wordBase+9)).val=_
  rw [Packing.Directory.ISA.publish,Function.update_self]
  exact Nat.mod_eq_of_lt fit

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedBareFragmentRoom.lean
section

/-! # The fragment input before a signed argument return exists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube FiniteEvaluator CellMacro.Generator DiagonalTallyAllocation DiagonalTallyCellReports
open Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice
open DiagonalTallyPacketEmit

variable {R w n s np bits lenBits cellBits dim : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ}
    (a : SignedTaskArena.Layout)
    (pub : Arg → Word w) {mac : TeamOpcode.Macros w 8} {bank : Bank w} {before : Memory w} (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls pub mac bank before)
    (reported : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (N : Network dim P sizes) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin np)
    (F : Fields s a.cube.cables np a.cube.cells cellBits lenBits bits σ) {x : σ → Bool}
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (start prof gates words width tail : ℕ)
local_atom "head" => readings pub 0
local_atom "rows" => dir.directory pp lp
local_atom "first" => start+7*dir.candidates
local_atom "origin" => Allocation.dest (start+7*dir.candidates) prof gates words width
local_atom "tables" => bases origin a.cube.cables a.cube.cells dir.entries
local_atom "ctl" => controlsBase origin a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)
local_atom "out" => readings reported.val.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Starting with the published geometry and the actual opened control
directory, every returned signed report fits the fragment RAM. The number
of raw deliveries is exactly the length of the compacted public directory. -/
theorem Layout.signed_fragment_room {geom placed : Memory w} {written input : ℕ → ℕ} {gap : ℕ}
    {original : Fin dir.entries → N.Site} {live : Fin (dir.teams*dir.sites) → P}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description bankBits : ℕ} (owner : Fin dir.entries → Fin a.cube.cells)
    (hdr : Fin dir.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings geom))
    (place : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings geom) dir.entries (readings placed))
    {readerIn readerGuess readerGates : ℕ} (high : a.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : a.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)+
      ((a.cube.cells+(dir.entries+a.cube.cells))+(37+tail))) ≤ words)
    (base : head+112 ≤ start) (rawAt : readings placed (head+8)=start)
    (capacity : (rows).length+a.cube.header.d.choose 2 ≤ a.cube.maxRows)
    (wordsAt : ∀ i : Fin 37, written (ctl+i.val)=a.controls i.val)
    (axis : Fin (a.cube.n+1)) :
    let initial := readings (Directory.ISA.publish placed head start rows)
    let opens := a.openInputs u.val head (tables).ends ctl (tables).livePairs (dir.teams*dir.sites) dir.entries bankBits owner hdr
    Header head origin a.cube.cables a.cube.cells dir.entries initial →
    initial (head+92)=ctl → initial (head+72)=a.cube.hostDirectory →
    LabelIndex.Endpoints (LabelIndex.layout head initial) initial →
    NativeEntry a.cube head ctl axis R input initial written →
    CubeAllocation.HostRetention a.cube head initial written (readings before) →
    OpenSuffix.Ready opens head (readings before) w →
    OpenSuffix.Placement opens a.cube a.before head (readings before) →
    PreparedReportInput pub opened.val.2.2 cs q description →
    ReportAllocation a.before a.after banks l cs q → banks.bankStart=a.cube.cellBank →
    ∃ fr : FragmentDirectoryInput pub reported.val.2.2,
      (FragmentRows.Layout.fromFrame head out).Fits w out ∧ fr.layout.count=(rows).length ∧
      fr.bucket=a.fragments.bucket (fr.layout.stream out).length ∧ a.fragments.cells=fr.layout.cells ∧
      fr.layout.host.count=a.cube.cables ∧ fr.control=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=a.controls i.val) ∧
      FragmentRows.SparseGeometry a fr.layout (tables).ends ctl := by
  intro initial opens header control host endpoints entry keep ready position seed alloc bank
  have retained := a.signed_report_words owner hdr opened reported seed keep ready position alloc bank
  obtain ⟨fr,bucket,cells,cables,_,pointer,controls,geometry⟩ := retained.fragment_input
    pub reported.val.2.2 a N cell aux siteID edgeID portID F dir pp lp start prof gates words width tail
    rep codes fieldFit stride image place high reserve complete base rawAt capacity wordsAt axis header control host endpoints entry
  have limit := (FragmentRows.fragment_limit_le a w readerIn readerGuess readerGates).trans_lt high
  have last := (FragmentRows.arena_order a).2.2.2
  exact ⟨fr,fr.loaded ▸ fr.fit,(show fr.layout.count=(rows).length by rw [fr.loaded]; exact retained.compacted_count (by omega)),bucket,cells,cables,pointer,controls,geometry⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedFragmentGeometry.lean
section

/-! # Cable, supply and bank addresses in the returned signed report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open FiniteEvaluator Diagonal.ExternalSew.Fragments

variable {dim sites np cb lb b w frame origin raw gap : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : Layout) (N : Network dim P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin np)
    (F : Fields sites a.cube.cables np a.cube.cells cb lb b σ) {x : σ → Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) {geom placed : Memory w} {out written : ℕ → ℕ}
    {old : Fin D.entries → Fin sites} {ports : Fin (D.teams*D.sites) → Fin np} {signed : Bool}
local_atom "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local_atom "tables" => bases origin a.cube.cables a.cube.cells D.entries
local_atom "fields" => FragmentRows.Layout.fromFrame frame out

/-- The compacted publication survives the native signed report: both
cable passes use the original edge offsets, each cell's supply count
is the true network size, and every host pointer is the assigned bank. -/
theorem ReportWords.returnedGeometry (h : ReportWords a frame initial written out signed)
    (rep : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (image : Image F old ports x origin (readings geom))
    (placedAt : (privateLayout frame origin a.cube.cables a.cube.cells D.entries D.description gap).Image
      (readings geom) D.entries (readings placed))
    (first : frame+112 ≤ raw) (space : raw+7*D.candidates ≤ origin)
    (stop : origin+5*a.cube.cables+a.cube.cells ≤ a.cube.header.header)
    (header : Header frame origin a.cube.cables a.cube.cells D.entries initial)
    (host : initial (frame+72)=a.cube.hostDirectory)
    {ctl teams : ℕ} {chosen : Fin (a.cube.n+1)} {input scheduled : ℕ → ℕ}
    (assigned : CubeArena.DirectoryImage a.cube frame ctl chosen teams input scheduled written) :
    CableRows N cell edgeID portID (fields).host out ∧
    (∀ c : Fin a.cube.cells, out ((fields).supplied+c.val)=suppliedSize N cell c) ∧
    ∀ c : Fin a.cube.cells, out ((fields).host.cells+2*c.val+1)=a.cube.cellBank+c.val*a.cube.cellStride := by
  have kept (z : ℕ) (lo : origin≤z) (hi : z<origin+5*a.cube.cables+a.cube.cells) :
      out z=readings geom z := (h.geometry z (by omega) (by omega)).trans
        (published_geometry pp lp placedAt first space z lo (by dsimp only [bases]; omega))
  have edges : out (frame+7)=a.cube.cables :=
    (h.frame_word 7 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.edges
  have ends : out (frame+87)=(tables).ends :=
    (h.frame_word 87 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.ends
  have start : out (frame+6)=origin :=
    (h.frame_word 6 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.cables
  refine ⟨CableRows.ofImage N cell edgeID portID _ _ aux siteID F rep ids fit image start ends edges
    (fun z lo hi => kept z lo (by omega)),?_,?_⟩
  · intro c
    change out (out (frame+87)+2*out (frame+7)+c.val)=_
    rw [ends,edges]
    have addr : (tables).ends+2*a.cube.cables+c.val=(tables).supplied+c.val := by dsimp only [bases]; omega
    rw [addr,kept _ (by dsimp only [bases]; omega) (by have := c.isLt; dsimp only [bases]; omega)]
    exact (image.suppliedAt c).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F rep fit c)
  · intro c
    change out (out (frame+72)+2*c.val+1)=_
    rw [(h.frame_word 72 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans host,
      Nat.mul_comm 2 c.val,h.banks c.val c.isLt]
    exact (assigned.hostRows c.val c.isLt).2

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedFragmentRawRows.lean
section

/-! # The compacted delivery list in the returned signed fragment memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing

variable {w frame raw : ℕ} {a : Layout} {placed : Memory w} {written out : ℕ → ℕ} {signed : Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
local_atom "rs" => D.directory pp lp
local_atom "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local_atom "layout" => FragmentRows.Layout.fromFrame frame out

/-- The fragment scanner on the actual report memory reads the published list
in its entirety and decodes each seven-word row at its original compacted index. -/
theorem ReportWords.returnedRows (h : ReportWords a frame initial written out signed)
    (address : readings placed (frame+8)=raw) (first : frame+112≤raw)
    (stop : raw+7*(rs).length ≤ a.cube.header.header) (count : (rs).length<2^w)
    (fit : ∀ i : Fin (rs).length, ∀ x ∈ (rs)[i.val].words, x<2^w) :
    (List.range (layout).count).map ((layout).row out)=rs ∧
      ∀ i : Fin (rs).length, (layout).row out i.val=(rs)[i.val] := by
  have all := FragmentRows.rows_from_published placed frame raw D pp lp out address (by omega) count fit
    (h.frame_word 8 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide))
    (h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide))
    (fun x lx hx => h.geometry x (by omega) (hx.trans_le stop))
  refine ⟨all,fun i => ?_⟩
  have counted : (layout).count=(rs).length := h.compacted_count count
  have inRange : i.val<(List.range (layout).count).length := by simpa only [List.length_range,counted] using i.isLt
  have eq := congrArg (fun ys => ys[i.val]?) all
  simpa only [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem_range,Option.map_some,
    List.getElem?_eq_getElem i.isLt,Option.some.injEq] using eq

/-- The actual slotted writer certifies the raw pointer, all seven columns
and the full directory allocation consumed by the reached fragment scan. -/
theorem ReportWords.returnedSlottedRows (h : ReportWords a frame initial written out signed)
    {I : Type*} [Fintype I] {cell : I → Fin a.cube.cells} {id : I ↪ ℕ} {width : I → ℕ}
    {pub : Arg → Word w} {pins : Pins.Layout}
    (P : Evaluator.SlottedWriter a.cube D pp lp pins pub placed raw cell id width)
    (frameAt : (pub 0).val=frame) (arenaFit : a.cube.stop<2^w) :
    (List.range (layout).count).map ((layout).row out)=rs ∧
      ∀ i : Fin (rs).length, (layout).row out i.val=(rs)[i.val] := by
  subst frame
  have stop : raw+7*(rs).length ≤ a.cube.header.header := by simpa only [Nat.mul_comm 7] using P.rawEnd
  obtain ⟨hh,lab,grp,own,pair,host,rec,limit⟩ := a.cube.writer_order
  exact h.returnedRows D pp lp P.pointers.1 P.rawStart stop (by omega) (P.source_words arenaFit)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportSlottedPublication.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Raw retained directory words used by a proposed report before its typed argument call -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing

variable {w frame raw : ℕ} {a : Layout} {placed : Memory w} {written out : ℕ → ℕ} {signed : Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
local_atom "rs" => D.directory pp lp
local_atom "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local_atom "layout" => FragmentRows.Layout.fromFrame frame out

/-- The native slotted writer and the report's actual frame preserve the
directory pointer, count and every occupied word of the original raw table. -/
theorem ReportWords.slottedPublication (h : ReportWords a frame initial written out signed)
    {I : Type*} [Fintype I] {cell : I → Fin a.cube.cells} {id : I ↪ ℕ} {width : I → ℕ}
    {pub : Arg → Word w} {pins : Pins.Layout}
    (P : Evaluator.SlottedWriter a.cube D pp lp pins pub placed raw cell id width)
    (frameAt : (pub 0).val=frame) (arenaFit : a.cube.stop<2^w) :
    readings placed (frame+8)=raw ∧ frame+9<raw ∧ (rs).length<2^w ∧
      (∀ i : Fin (rs).length, ∀ x∈(rs)[i.val].words, x<2^w) ∧
      out (frame+8)=initial (frame+8) ∧ out (frame+9)=initial (frame+9) ∧
      ∀ x, raw≤x → x<raw+7*(rs).length → out x=initial x := by
  subst frame
  have lo := P.rawStart
  have hi : raw+7*(rs).length ≤ a.cube.header.header := by simpa only [Nat.mul_comm 7] using P.rawEnd
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,limit⟩ := a.cube.writer_order
  refine ⟨P.pointers.1,by omega,by omega,P.source_words arenaFit,?_,?_,?_⟩
  · exact h.frame_word 8 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  · exact h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  · intro x xl xh
    exact h.geometry x (by omega) (xh.trans_le hi)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedHostTables.lean
section

/-! # Authentic host tables on the signed receiving memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube Cube.Physical Cube.NativeIntervals Cube.HostScatter
open RoutingISA RoutingISA.Evaluator FiniteEvaluator ParseBatchSort PackedHistoryCircuit
open scoped Classical
set_option maxHeartbeats 1000000

variable {D R sz n d k b w geo base gap A : ℕ} {P σ : Type} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)

variable (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields sz task.cube.cables n task.cube.cells d k b σ) {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    (pub : Fin (R+1) → Arg → Word w) (profile mid out : Fin (R+1) → Memory w)
    (pp lp : Fin (R+1) → ℕ → ℕ × ℕ) (x : Fin (R+1) → σ → Bool)
    (B : Fin (R+1) → BroadcastFrame) {pin : Fin (R+1) → Pins.Layout}
    (fields : ∀ u, Pins.ProcessorFields (pin u)) {guess : Fin (R+1) → ℕ → Bool}
    {input written : Fin (R+1) → ℕ → ℕ} {controls : Fin (R+1) → ℕ}

local notation3 (prettyPrint := false) "frame(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "published(" u ")" => Directory.ISA.publish (mid u) (frame(u)) base (dir.directory (pp u) (lp u))
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (frame(u)) geo task.cube.cables task.cube.cells dir.entries dir.description gap

variable (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
    (owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
set_option quotPrecheck false in
local_atom "axis" => chosen task.cube.b task.cube.s q.1
local_atom "Cables" => Fintype.card (N.CrossingEdge cell)

/-- Use the actual geometry, returned private slots, published packet, chosen cable rows
and retained host directory. Each team's chooser may return its own enumeration;
strict sparse address order forces the same history-only enumeration on all teams. -/
theorem HostTables.ofPublications
    (rep : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : ∀ u, Image F old ports (x u) geo (readings (profile u)))
    (place : ∀ u, (pr(u)).Image (readings (profile u)) dir.entries (readings (mid u)))
    (hdr : ∀ u, Header (frame(u)) geo task.cube.cables task.cube.cells dir.entries (readings (profile u)))
    (first : ∀ u, frame(u)+112 ≤ base) (reserve : base+7*dir.candidates ≤ geo)
    (endGeo : geo+5*task.cube.cables ≤ task.cube.header.header)
    (keep : ∀ u, CubeAllocation.HostRetention task.cube (frame(u)) (readings (published(u))) (written u) (readings (out u)))
    (entry : ∀ u, NativeEntry task.cube (frame(u)) (controls u) axis R (input u) (readings (published(u))) (written u))
    (source : ∀ u, ProfileRouteInputs (fields u) (B u) (pub u) (guess u) (published(u)))
    (team : ∀ u,(B u).team=u.val)
    (selected : ∀ u (c : Fin task.cube.cells), (task.cube.receivingOwner (frame(u)) axis R (input u) c.val).val =
      SignedPrep.routedOwnerWord task.cube owners label q c.val)
    (pointer : ∀ u, readings (published(u)) ((frame(u))+72)=task.cube.hostDirectory)
    {original : Fin dir.entries → N.Site}
    (capacity : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (il : NativeIntervals.Layout) (count : il.count=task.cube.cables) (hz : task.cube.header.d^(task.cube.n+1)=il.alphabet)
    (scan : Fin (R+1) → ℕ → ℕ)
    (chooser : ∀ u, ∃ (before : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin Cables) (row : Fin Cables ↪o Fin il.count),
      (∀ e, (row (ord e)).val = (edgeID e.val).val) ∧
      PhysicalRows N cell il before ord row Fin.valEmbedding label (productCode task.cube.n task.cube.header.d il.alphabet hz) ∧
      il.Image before il.count (scan u) ∧
      ResidentRows (hostLayout pub out u) il before (scan u) (readings (out u)) task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.K task.cube.s) :
    ∃ (before : Fin (R+1) → ℕ → ℕ) (row : Fin Cables ↪o Fin il.count),
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID il (NativeDemands.cableOrder N cell edgeID) row label axis (owners q.1) Fin.valEmbedding
        pub out task.cube.cellBank task.cube.cellStride before scan hz := by
  classical
  choose before ord row aligned physical interval resident using chooser
  have order (u : Fin (R+1)) : ord u = NativeDemands.cableOrder N cell edgeID :=
    NativeDemands.cableOrder_eq_of_aligned N cell edgeID (ord u)
      ((row u).trans (Fin.castOrderIso count).toOrderEmbedding) (fun e => Fin.ext (aligned u e))
  have rows (u : Fin (R+1)) : row u=row 0 := by
    ext i
    obtain ⟨e,rfl⟩ := (ord u).surjective i
    have h : ord u e=ord 0 e := congrFun (congrArg DFunLike.coe ((order u).trans (order 0).symm)) e
    exact (aligned u e).trans (by rw [h]; exact (aligned 0 e).symm)
  have host (u : Fin (R+1)) : readings (out u) ((frame(u))+72)=task.cube.hostDirectory :=
    ((keep u).open_frame 72 (by decide)).trans (pointer u)
  refine ⟨before,row 0,resident,fun u => ?_,interval,fun u => ?_,fun u c => ?_,fun u => ?_,fun e => ?_,fun u c => ?_,fun c => ?_⟩
  · simpa only [order u,rows u] using physical u
  · have h := (source u).broadcast.1
    have same := (keep u).open_frame 0 (by decide)
    change readings (out u) (frame(u))=u.val
    exact (by simpa only [Nat.add_zero] using same : readings (out u) (frame(u))=readings (published(u)) (frame(u))).trans
      ((by simpa only [frameField,readings,Nat.add_zero] using h : readings (published(u)) (frame(u))=(B u).team).trans (team u))
  · change readings (out u) (readings (out u) ((frame(u))+72)+2*c.val) = _
    obtain ⟨_,_,directory⟩ := (entry u).image
    obtain ⟨_,labels,weights,ownersBefore,pair,hostBefore,_,_⟩ := task.cube.writer_order
    have bound := c.isLt
    have saved := (keep u).tables (task.cube.hostDirectory+2*c.val) (by omega) (by omega)
    have owner := (directory.hostRows c.val bound).1
    rw [host u,saved,Nat.mul_comm 2 c.val,owner,selected u c]
    simp only [SignedPrep.routedOwnerWord,dite_eq_left c.isLt,Fin.valEmbedding_apply]
  · exact CableRows.ofPublished N cell aux siteID edgeID portID F (rep u) ids fieldRoom (img u)
      (pp u) (lp u) (place u) (hdr u) (first u) reserve endGeo (keep u)
  · rw [← order 0]
    exact aligned 0 e
  · change readings (out u) (readings (out u) ((frame(u))+72)+2*c.val+1)=_
    obtain ⟨_,_,directory⟩ := (entry u).image
    obtain ⟨_,labels,weights,ownersBefore,pair,hostBefore,_,_⟩ := task.cube.writer_order
    have bound := c.isLt
    have saved := (keep u).tables (task.cube.hostDirectory+2*c.val+1) (by omega) (by omega)
    rw [host u,saved,Nat.mul_comm 2 c.val,(directory.hostRows c.val bound).2]
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (capacity c))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedHostTables.lean
section

/-! # Attained chooser and writer receipts for the recovered signed host tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open Crossing Packing.RoutingOutputs BorderVNP.Cube.NativeIntervals Cube.HostScatter
open Diagonal.ExternalSew.Fragments
open scoped Classical

/-- Transport the actual selected chooser intervals through the same descriptor writer
and owned return. The axis and owners in the returned receipts come from the
recovered assignment on those very native runs. -/
theorem SharedWriters.published_host_rows (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last endMem : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    {D : ℕ} {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (edgeID : N.Edge ↪ Fin ar.cables)
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (il : NativeIntervals.Layout) (hz : ar.header.d^(ar.n+1)=il.alphabet)
    (atFrame : il.frame=readings (H u).pub 0) (widths : il.widths=ar.widthBase)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast (readings endMem))
      (readings initial) (readings W.dataInput))
    (pair : readings initial (il.frame+91)=ar.pairDirectory)
    (packetWidth : readings initial (il.frame+93)=Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (selectorWidth : readings initial (il.frame+94)=Tally.selectorWidth ar.n ar.K ar.h)
    (chooser : ∃ mem : Memory w,
      il.Image (readings mem) il.count (readings endMem) ∧ il.Fits w (readings mem) ∧ il.Fields (readings mem) ∧
      CableColumns ar il.frame il (readings mem) ∧ (∀ x < ar.publicBase, readings endMem x=readings initial x) ∧
      ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count,
        (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
        PhysicalRows N cell il (readings mem) (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding label
          (productCode ar.n ar.header.d il.alphabet hz)) :
    let frame := readings (F.pub u) 0
    CubeAllocation.HostRetention ar frame (readings initial) (readings W.dataInput) (readings (F.output u)) ∧
    NativeEntry ar frame controls (chosen ar.b ar.s q.1) R (LocalRow.powerHeaderImage ar broadcast (readings endMem))
      (readings initial) (readings W.dataInput) ∧
    ∃ before : ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count,
      (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
      PhysicalRows N cell il before (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding label
        (productCode ar.n ar.header.d il.alphabet hz) ∧ il.Image before il.count (readings endMem) ∧
      ResidentRows (hostLayout F.pub F.output u) il before (readings endMem) (readings (F.output u))
        ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  intro frame
  have hf : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have actualAxis : chosen ar.b ar.s q.1=decl.1 := congrArg Prod.fst receipt.observed.1
  obtain ⟨mem,interval,fit,fields,cables,low,row,aligned,geometry⟩ := chooser
  refine ⟨writer.owned_host_retention symbols handoff receipt u W ready records source _ (atFrame ▸ entry),
    hf ▸ actualAxis ▸ entry,readings mem,row,aligned,geometry,interval,?_⟩
  exact writer.owned_host_columns symbols handoff receipt u W ready records source il (readings mem) (readings endMem)
    interval fit fields atFrame cables widths low entry pair packetWidth selectorWidth

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedWriterReportFrame.lean
section

/-! # Compacted row count of the same returned writer and report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator ScheduleClock SignedTaskArena TeamContraction.ProcessorSlots
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

variable {w teams : ℕ} {task : SignedTaskArena.Layout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {original reported later : Memory w}
local_atom "head" => (pub 0).val
local_atom "f" => Layout.fromFrame ((pub 0).val) (readings reported)

set_option maxHeartbeats 900000 in
/-- A report and its retained writer agree on the number of populated raw
rows in their common frame, including reports with arbitrary guessed bits. -/
theorem SparseEmission.issuedWriterFrame
    {fit : (Layout.fromFrame ((pub 0).val) (readings reported)).Fits w (readings reported)}
    {cells : task.fragments.cells=(Layout.fromFrame ((pub 0).val) (readings reported)).cells}
    (e : SparseEmission task f reported fit cells)
    (A : StartupArena) {ctl offsets reserve axes groups cap width query guesses gates : ℕ}
    (addresses : task.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : head=A.frame)
    (geometry : SparseGeometry task f offsets ctl)
    (controls : ∀ i : Fin 37, readings reported (ctl+i.val)=task.controls i.val)
    {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (teams+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (teams+1)} {pinLayout : Pins.Layout}
    {r s : Bank w} {events : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub mac r original events s later)
    (done : ReturnedWriters task.cube dir pp lp owner decl group pinLayout W)
    {before : ℕ → ℕ} (words : ReportWords task head (readings original) before (readings reported) true) :
    IssuedReportFrame task pub reported offsets ctl (dir.directory pp lp).length := by
  apply e.issuedFrame A addresses atFrame geometry controls
  have field := words.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  have same := done.low (head+9) (by have := words.primary; omega)
  exact field.trans ((congrArg Fin.val same).symm.trans done.emission.demand.count.symm)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
