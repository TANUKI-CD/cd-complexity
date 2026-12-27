-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeLabelCommonTeams
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
import OAI.Computability.BorderVNP.CubeScatterTransmissionInventory
import OAI.Computability.BorderVNP.RoutingISALoops

-- OAI/Computability/BorderVNP/CubeISALocalRowLabelArena.lean
section

/-! # The label and interval passes in the pinned cube arena

The incoming sparse tables determine the actual cable, delivery and cell counts.
The arena supplies the remaining nine words of the chooser and interval frame
through the jointly overlaid processor literal. A single high-water bound covers
all of these words and both scratch spans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM CubeHeaderInstall

/-- The chooser's contiguous scratch chain ends below the power table. -/
private theorem label_arena_order (a : CubeArena.Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.heads ≤ a.nodes ∧
    a.nodes ≤ a.demands ∧ a.demands ≤ a.cableMean ∧ a.cableMean ≤ a.dataMean ∧
    a.dataMean ≤ a.widthBase ∧ a.alphabet ≤ a.widthBase ∧ a.widthBase ≤ a.ordinalBase ∧
    a.ordinalBase ≤ a.powerBase := by
  have first := (arenaExtents a).1
  unfold Inputs.packetBase at first
  dsimp only [CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank,
    CubeArena.Layout.heads,CubeArena.Layout.nodes,CubeArena.Layout.demands,CubeArena.Layout.cableMean,
    CubeArena.Layout.dataMean,CubeArena.Layout.widthBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.powerBase]
  omega

/-- Recover the chooser and directed-interval room from the physical pin vector
and the counts in the published sparse frame. The only content-dependent bounds
are on the incoming sparse row names and their total encoded width. -/
theorem BootPins.labelPrefixFits {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame}
    {bits : List Bool} {m : Memory w} (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    let base := (pub 0).val
    let before := readings m
    let t := LabelIndex.layout base before
    LabelIndex.Endpoints t before → t.cableCount = a.cables → t.cells = a.cells →
    t.cables+t.cableCount*3 ≤ a.publicBase → t.deliveries+t.deliveryCount*7 ≤ a.publicBase →
    base+58 < a.header.header → 0 < a.header.d → a.stop < 2^w →
    LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t before) < 2^w →
    LabelPrefixFits base w before := by
  intro base before t ep count cells cab del frame positive top env
  obtain ⟨header,labels,heads,nodes,demand,cable,data,alphabet,widths,ordinals⟩ := label_arena_order a
  have endPower := (arenaExtents a).2.2
  have field (k v : ℕ) (eq : a.operand k = some v) (le : v ≤ a.powerBase) : before (base+k) = v :=
    pins.arenaOperand a old fresh profile gates outputs width off ell eq (by omega)
  have p48 := field 48 _ (show a.operand 48 = some a.publicBase from rfl) (by omega)
  have p49 : t.heads = a.heads := field 49 _ rfl (by omega)
  have p50 : t.nodes = a.nodes := field 50 _ rfl (by omega)
  have p51 : t.data = a.demands := field 51 _ rfl (by omega)
  have p52 : t.cableMean = a.cableMean := field 52 _ rfl (by omega)
  have p53 : t.dataMean = a.dataMean := field 53 _ rfl (by omega)
  have p56 : t.labels = a.alphabet := field 56 _ rfl (by omega)
  have p57 : before (base+57) = a.widthBase := field 57 _ rfl (by omega)
  have p58 : before (base+58) = a.ordinalBase := field 58 _ rfl (by omega)
  have alloc : LabelIndex.Allocated t := by
    refine ⟨by omega,by omega,?_,?_,?_,?_⟩
    · rw [p49,cells,p50]; rfl
    · rw [p50,count,p51,Nat.mul_comm a.cables 8]; rfl
    · rw [p51,cells,p52]; rfl
    · rw [p52,p56,p53,← pow_two]; rfl
  refine ⟨ep,alloc,p56 ▸ pow_pos positive _,?_,?_,?_,?_,by change LabelIndex.wordEnvelope t.labels _ < _; rwa [p56],?_,?_,?_⟩
  · rwa [p48]
  · rw [p48]; omega
  · change before (base+48)+t.cells ≤ t.heads
    rw [p48,cells,p49]; rfl
  · change t.dataMean+t.labels ≤ 2^w
    rw [p53,p56]; exact (show a.widthBase ≤ 2^w by omega)
  · change before (base+48)+t.cells ≤ before (base+57)
    rw [p48,p57,cells]; exact (show a.heads ≤ a.widthBase by omega)
  · change before (base+57)+t.labels^2 ≤ before (base+58)
    rw [p57,p56,p58]; rfl
  · change before (base+58)+t.cableCount ≤ 2^w
    rw [p58,count]; exact (show a.powerBase ≤ 2^w by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowLabelPublished.lean
section

/-! # Label scratch on the compact directory produced by the native geometry

Both incoming sparse tables have their physical widths and valid endpoint
names after the private placement and compact publication. The transmitted
pin vector supplies the chooser's output arrays on that same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- The actual memory returned by the delivery writer meets all requirements
of the two public label passes, using the physical intercell volume and the
maximum literal demand of all teams for the arithmetic envelope. -/
theorem labelPrefixFits_published {W D s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame}
    {raw : List Bool} (a : CubeArena.Layout) (old : Fin 81 → Word W)
    (fresh profile gates outputs width off ell : ℕ) (start mid : Memory W)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw start)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s a.cables n a.cells d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0 < a.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (block : ∀ key, bits (live key) = dir.block) (bounds : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (origin dest gap : ℕ)
    (img : RoutingOutputs.Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (header : RoutingOutputs.Header (pub 0).val origin a.cables a.cells dir.entries (readings start))
    (demand : readings start ((pub 0).val+8) = dest)
    (prior : (pub 0).val+112 ≤ dest) (copy : f.dst+raw.length ≤ dest)
    (clear : (pub 0).val+9 < f.dst ∨ f.dst+raw.length ≤ (pub 0).val+9)
    (cables : origin+a.cables*3 ≤ a.publicBase) (frame : (pub 0).val+58 < a.header.header)
    (alpha : 0 < a.header.d) (top : a.stop < 2^W)
    (envelope : LabelIndex.wordEnvelope a.alphabet (Diagonal.ExternalSew.intercellWidth N cell +
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    let base := (pub 0).val
    let q := RoutingOutputs.privateLayout base origin a.cables a.cells dir.entries dir.description gap
    let tables := RoutingOutputs.bases origin a.cables a.cells dir.entries
    let pp := Directory.ISA.placement (readings mid) q.raw
    let lp := Directory.ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let result := Directory.ISA.publish mid base dest rows
    q.Image (readings start) dir.entries (readings mid) → q.Fits W (readings start) →
    dest+7*rows.length ≤ origin → rows.length < 2^W →
    (∀ i : Fin rows.length, ∀ v ∈ rows[i.val].words, v < 2^W) →
    LabelPrefixFits base W (readings result) := by
  intro base q tables pp lp rows result placed room sep cnt rawFit
  let t := LabelIndex.layout base (readings result)
  obtain ⟨co,cc,loc,rc,cn⟩ := RoutingOutputs.chooser_header (readings start) mid rows header demand
    (show base+11 < origin by omega) (show base+11 < dest by omega) placed cnt
  change t.cables = origin at co
  change t.cableCount = a.cables at cc
  change t.deliveries = dest at loc
  change t.deliveryCount = rows.length at rc
  change t.cells = a.cells at cn
  let l : LabelIndex.Layout := { t with
    cables := origin
    cableCount := a.cables
    deliveries := dest
    deliveryCount := rows.length
    cells := a.cells }
  have same : l = t := by dsimp only [l]; rw [← co,← cc,← loc,← rc,← cn]
  obtain ⟨_,_,ep,_⟩ := RoutingOutputs.after_private_placement l N cell aux siteID edgeID portID F x
    net code small hk hb positive dir original live block bounds base gap (readings start) mid
    img placed room rfl (by change base+9 < origin; omega) (by change base+9 < dest; omega)
    (.inr sep) rawFit
  have volume := CableTriples.published_inputWidth l N cell aux siteID edgeID portID F x net code hk le_rfl hb mid
    (img.cable_after_private F hk hb _ _ base origin dir.description gap (readings start) mid placed)
    dir pp lp base bounds.processors fields bounds.block tails rfl (by change base+9 < dest; omega)
    (by change base+9 < origin; omega) (.inr sep) rawFit
  change LabelIndex.Endpoints l (readings result) at ep
  change LabelIndex.inputWidth l (readings result) ≤ _ at volume
  rw [same] at ep volume
  have finalPins := pins.placedDirectory origin a.cables a.cells dir.entries dir.description gap dest rows
    placed (by omega) (by omega) prior copy clear
  apply finalPins.labelPrefixFits a old fresh profile gates outputs width off ell ep cc cn
    (show t.cables+t.cableCount*3 ≤ a.publicBase by omega)
    (show t.deliveries+t.deliveryCount*7 ≤ a.publicBase by omega) frame alpha top
  change LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t (readings result)) < 2^W
  apply lt_of_le_of_lt _ envelope
  unfold LabelIndex.wordEnvelope
  gcongr

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowGroupFields.lean
section

/-! # Reading all three group-scheduling frames after the actual declaration bootstrap -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall


/-- The three real frame loads see the installed cube dimensions, selected coordinate and power,
physical address literals, initial team count and exterior-budget word. The cell count is the
value published by the geometry prefix, preserved through its label and declaration passes. -/
theorem groupFields_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (base : (pub 0).val+112 ≤ a.header.header)
    (extent : f.dst+bits.length ≤ a.header.header) (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (budget : (old 0).val = X) (high : a.stop < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let t := teamLayout a r
    l.Fields (readings m) ∧ t.Frame frame (readings m) ∧
      (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fields frame (readings m) := by
  intro frame l t
  obtain ⟨image,loaded,_,claimed,chosen,_,_⟩ := decoded
  change readings m = powerHeaderImage a f.dst (readings selected) at image
  have atBoot := pins.powerHeader a image base extent
  have order := label_arena_order a
  have source := a.source_order
  have apart := a.separated
  have group : a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase := ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have numeric (k v : ℕ) (hk : a.operand k = some v) (hv : v ≤ a.stop) : readings m (frame+k) = v :=
    atBoot.arenaOperand a old fresh profile gates outputs width off ell hk (hv.trans_lt high)
  have pubBase := numeric 48 a.publicBase rfl (by omega)
  have demand := numeric 51 a.demands rfl (by omega)
  have alphabet := numeric 56 a.alphabet rfl (by omega)
  have weights := numeric 75 a.groupWeights rfl (by omega)
  have totals := numeric 76 a.teamTotals rfl (by omega)
  have owners := numeric 77 a.ownerBase rfl (by omega)
  have size : readings m (frame+11) = a.cells := by
    rw [image]
    unfold powerHeaderImage
    rw [headerImage_outside _ _ _ _ _ _ (.inl (show frame+11 < a.header.header by dsimp only [frame]; omega))]
    simp only [CubePowers.image,show ¬ a.powerBase ≤ frame+11 by dsimp only [frame]; omega,false_and,ite_false]
    exact count
  have num := numeric 74 a.header.d rfl (by have := source.2.2; omega)
  have rows : readings m (a.header.header+6) = a.header.volume a.n (selectorWidth a.n a.K a.h) := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  have nr : readings m (frame+1) = r+1 := atBoot.teams.trans teams
  exact ⟨⟨loaded.d,loaded.axes,loaded.header,weights,size,pubBase,demand,loaded.power,alphabet,
    loaded.bc,chosen,claimed,rows,loaded.blocks,loaded.powers _ (Nat.le_of_lt_succ axis)⟩,
    ⟨nr,num,weights,totals,owners⟩,⟨nr,(atBoot.budgetWord a old fresh profile gates outputs width off ell).trans budget,totals⟩⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowGroupCheckedFrame.lean
section

/-! # Constructing the actual frame for the seventh public scheduling instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall
open TeamContraction.JointHeader Finset

/-- The computed histogram, greedy team assignment and capacity guard all start
from the physical header and the fixed arena. The word bounds concern the real
aggregate histogram and exterior volume. -/
theorem checkedFrame_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (axes : a.header.a = a.n+1)
    (primary : (pub 0).val+112 ≤ a.header.header) (extent : f.dst+bits.length ≤ a.header.header)
    (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (reserved : a.teams = r+1) (budget : (old 0).val = X)
    (alpha : 0 < a.header.d) (high : a.stop < 2^w) (million : 1000000 < 2^w)
    (scaled : 1000000*X*(r+1) < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    (∑ i ∈ range a.header.d, l.weight (readings m) i) < 2^w →
      GroupWeights.CheckedFrame l (teamLayout a r) (readings m) w X := by
  intro frame l mass
  obtain ⟨hist,assign,guard⟩ := groupFields_of_decoded pub f a old fresh profile gates outputs width off ell
    bits selected m regs decl r X pins decoded axis primary extent count teams budget high
  have fit := weightFits_of_arena a w frame _ (readings m) axes alpha axis high mass
  have room := weightSetup_of_arena a w frame _ (readings m) primary axis high million fit
  have cap := budgetFits_of_arena a w frame r X reserved primary high million scaled
  have frameBound : frame+77 < 2^w := by
    have header := header_le_publicBase a
    have before := a.separated
    dsimp only [frame] at *
    omega
  refine ⟨hist,room,fit,teamAllocated_of_arena a w r reserved high,frameBound,assign,rfl,rfl,?_,guard,cap,?_⟩
  · intro k hk i _
    simp at hk
    exact (groupFrame_ne a frame primary k (by omega)).1 i
  · intro k hk
    simp at hk
    obtain ⟨one,two,three⟩ := groupFrame_ne a frame primary k (by omega)
    exact ⟨fun i _ => one i,fun j => two j.val,fun i _ => three i⟩

/-- From the actual return of the label and interval passes, execute the fitted powers
and declaration programs and recover the checked scheduling frame on their exact image.
The declaration needs only its intrinsic binary range checks here. -/
theorem checkedFrame_of_pins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (selected : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let input := powerHeaderImage a f.dst (readings selected)
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw selected → a.header = physical →
    frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header → readings selected (frame+11) = a.cells →
    f.teams = r+1 → a.teams = r+1 → (old 0).val = X → 0 < a.header.d → 0 < a.header.blocks →
    0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → 1000000 < 2^w → 1000000*X*(r+1) < 2^w →
    declarationInRange decl → (∑ i ∈ range a.header.d, l.weight input i) < 2^w →
    GroupWeights.CheckedFrame l (teamLayout a r) input w X := by
  intro frame l input raw physical pins eq primary extent count teams reserved budget alpha blocks stride high million scaled valid mass
  have check := publicBoot_pinned a old fresh gates outputs width off ell mac reg G claims pad decl
    pins eq primary extent alpha blocks stride high
  obtain ⟨_,out,m,_,_,decoded⟩ := check.complete valid
  have image : readings m = input := decoded.1
  rw [← image] at mass ⊢
  exact checkedFrame_of_decoded pub f a old fresh G.length gates outputs width off ell raw selected m out decl
    r X pins decoded valid.1 (congrArg Inputs.a eq) primary extent count teams reserved budget alpha high million scaled mass

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowGroupPrefix.lean
section

/-! # Checked execution of the first seven public scheduling stages in the fixed arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader Finset

/-- From the physical primary words and copied declaration, execute label selection,
directed intervals, powers, the static and dynamic header, the first-minimum test and
checked group assignment. Surplus declaration codes reject before any group arithmetic. -/
theorem groupPrefix_of_arena {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost frame (readings m)
    let wl := weightLayout a frame (readCode (a.n+1) decl.1)
    let tl := teamLayout a r
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = r+1 → a.teams = r+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(r+1) < 2^w →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro frame raw physical ext labelTicks wl tl pins eq primary extent alpha blocks stride high fitted count teams reserved budget million scaled
  obtain ⟨es,mid,selected,run,cost,atLabel,groups⟩ := groupPrefix_pinned pub f a old fresh gates outputs width off ell
    mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
  obtain ⟨low,cell⟩ := labelPrefix_preserved pub mac fitted run
  have limit := pins.arenaOperand a old fresh G.length gates outputs width off ell (k := 48)
    (value := a.publicBase) rfl (by have := a.separated; omega)
  change readings m (frame+48) = a.publicBase at limit
  refine ⟨es,mid,selected,run,cost,atLabel,fun x h => low x (limit ▸ h),?_⟩
  intro input groupNo rows mass
  by_cases valid : declarationInRange decl
  · have assigned := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected
      G claims pad decl r X atLabel eq primary extent (cell.trans count) teams reserved budget
      alpha blocks stride high million scaled valid (mass valid)
    exact groups wl tl X rfl assigned (mass valid) rfl rfl rfl rfl
  · obtain ⟨_,_,_,_,_,_,_,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
      mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
    refine ⟨fun h => (valid h.1).elim,?_⟩
    intro fs u mu path
    let initial := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
    let remaining := [CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (initial++remaining)) reg m fs u mu at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp
      ((Runs.block_append_iff (by simp [initial]) (by simp [remaining])).mp path)
    exact (valid (first.sound early).1).elim

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedCanonicalPrefix.lean
section

/-! # The honest public group prefix at the rounded physical epoch parameters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP.BurstRAM Crossing Physical MeanChoice LabelIndex TeamScales Filter
open RoutingISA RoutingISA.LocalRow RoutingISA.CubeHeaderInstall TeamContraction.JointHeader Tally

universe u v t

/-- The actual canonical seven-stage preparation returns at every sufficiently
large epoch. Its selected memory is reached by real label and cable-interval
code. Its final memory contains the physical chosen coordinate, all true
subtotals, and the actual greedy owners computed from the populated deliveries. -/
theorem PacketFormat.eventually_canonical_groupPrefix {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ {netDim : ℕ} {P : Type v} {bits : P → ℕ} {Cell : Type}
      [Fintype Cell] [DecidableEq Cell] {A : Type t} [Fintype A] (r R w d blocks : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs slotWidth off ell : ℕ)
      (G : List Bool) (claims : List (List Bool)) (pad cells cables maxRows cellStride : ℕ)
      (select : Packet n d blocks → Selector n p.K p.h) (reg : Bank w)
      (producer : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (before : Memory w) (dest : ℕ)
      (N : Network netDim P bits) (cell : N.Site → Cell) (recv : A → Cell) (size : A → ℕ) (M : ℕ),
      let X := exterior ξ r k
      let frame := (pub 0).val
      let stat := geometryInputs fresh G.length gates outputs slotWidth w d n blocks p.b p.h p.s
      let a : CubeArena.Layout := ⟨stat,n,p.b,p.h,p.K,p.s,cells,cables,maxRows,R+1,cellStride⟩
      let m := Packing.Directory.ISA.publish before frame dest (producer.directory pp lp)
      let dir := LabelIndex.layout frame (readings m)
      let decl := broadcast p.b p.s select
      let raw := TeamContraction.JointHeader.padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
      let ext := jointFields (a.extension old) fresh G.length gates outputs slotWidth off ell d n blocks p.b p.h p.s
      let i := chosen p.b p.s select
      let wl := weightLayout a frame i.val
      let tl := teamLayout a R
      let clock := (labelPrefixCost frame (readings m)+publicBootCost a f.dst) +
        (minimumCost n+(ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1)))
      ∀ (fit : LabelPrefixFits frame w (readings m)) (cellNum : Cell ≃ Fin dir.cells)
        (edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount) (dataOrd : A ↪ Fin dir.deliveryCount),
        RowPlacement (networkRows N cell recv size) (fromTables dir (readings m) fit.endpoints) cellNum
          (edgeOrd.sumMap dataOrd) → PackedLabelBudget N cell recv size ((X*(R+1) : ℕ) : ℝ) M (d^(n+1)) →
        producer.teams = R+1 → producer.processors = r → producer.literal = literal α k →
        0 < producer.fields → 0 < producer.block → producer.fields ≤ 2 →
        producer.entries*producer.description ≤ producer.teams*producer.processors*(producer.literal/2) →
        dir.deliveries = dest → dir.deliveryCount = (producer.directory pp lp).length → frame+9 < dest →
        (∀ j : Fin (producer.directory pp lp).length, ∀ t ∈ (producer.directory pp lp)[j.val].words, t < 2^w) →
        1 ≤ r → (R+1 : ℝ) ≤ (k : ℝ)^(2*α) → d = alphabet α k →
        blocks = blocksFor (X*(R+1) : ℕ) (p.h*p.b) (d^(n+1)) →
        BootPins pub f ext raw m → frame+112 ≤ stat.header → f.dst+raw.length ≤ stat.header →
        0 < d → 0 < blocks → 0 < bankWidth n p.b p.h p.K p.s → a.stop < 2^w →
        readings m (frame+11) = cells → f.teams = R+1 → (old 0).val = X →
        1000000 < 2^w → 1000000*X*(R+1) < 2^w →
        ∃ es mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected ∧
          traceCost es ≤ labelPrefixCost frame (readings m) ∧
          let input := powerHeaderImage a f.dst (readings selected)
          let groupNo := fun g : Fin d => (TeamNative.owner R (wl.weight input) g.val).val
          (∑ j ∈ Finset.range d, wl.weight input j) < 2^w ∧ capacities wl tl X input ∧
          BoundedRun pub mac (groupPrefix n (selectorWidth n p.K p.h)) reg m clock (fun z =>
            ScheduleResult wl tl input z.mem ∧ a.ScannerWords frame f.team i.val groupNo (readings pub) z.mem
              (subtotals itemRow (crossCount p.b p.s select) i) ∧ ∀ x < stat.header, z.mem x = readings m x) := by
  filter_upwards [p.eventually_directory_capacity hη fixed hα hξ hgap] with k caps
  intro netDim P bits Cell _ _ A _ r R w d blocks pub mac f old fresh gates outputs slotWidth off ell G claims pad cells cables maxRows
    cellStride select reg producer pp lp before dest N cell recv size M X frame stat a m dir decl raw ext i wl tl
    clock fit cellNum edgeOrd dataOrd place labelBudget teams proc lit fields block f2 tails pd count floor fitted
    hr hR groups bCount pins primary extent positive bpos stride high cellCount processors budget million scaled
  have valid := broadcast_passes_minimum p.b p.s select
  have ix : readCode (n+1) decl.1 = i.val := by simp [decl,i,broadcast,readCode,writeCode]
  let D : LengthDeclaration n d := (i,fun u j => readCode _ (decl.2 u j))
  have passes : passesLengths p.b p.s select D := by
    apply (passesLengths_iff ..).mpr
    simp [D,decl,i,broadcast,readCode,writeCode]
  obtain ⟨es,mid,selected,ran,ticks,here,low,next⟩ := groupPrefix_of_arena pub f a old fresh gates outputs
    slotWidth off ell mac reg m G claims pad decl R X pins rfl primary extent positive bpos stride high fit
    cellCount processors rfl budget million scaled
  refine ⟨es,mid,selected,ran,ticks,?_⟩
  intro input groupNo
  have check := publicBoot_pinned a old fresh gates outputs slotWidth off ell mac mid G claims pad decl here
    rfl primary extent positive bpos stride high
  obtain ⟨_,bootReg,bootMem,_,_,decoded⟩ := check.complete valid.1
  have mem : readings bootMem = input := decoded.1
  have labelFit : a.alphabet < 2^w := by
    have hd : d ≤ d*d := Nat.le_mul_of_pos_right _ positive
    have growth := Nat.pow_le_pow_left hd (n+1)
    have enough : (d*d)^(n+1) ≤ (d*d)^(n+1)*2*blocks*bankWidth n p.b p.h p.K p.s := by
      calc _ ≤ _*2 := by omega
           _ ≤ _*blocks := Nat.le_mul_of_pos_right _ bpos
           _ ≤ _*bankWidth n p.b p.h p.K p.s := Nat.le_mul_of_pos_right _ stride
    have pk : d^(n+1) ≤ a.packetEnd := growth.trans (enough.trans (Nat.le_add_left ..))
    have b := arenaExtents a
    have si : a.packetEnd+8+a.h ≤ a.powerBase := b.2.1
    change d^(n+1) < 2^w
    omega
  have data := groupImage_pinned pub mac f a old fresh G.length gates outputs slotWidth off ell reg m pins ran fit high
    labelFit cellCount positive i decl (.ofWords bootReg bootMem) decoded
  have preEq : readings (Packing.Directory.ISA.publish before frame dir.deliveries (producer.directory pp lp)) = readings m := by
    rw [pd]
  have selectedCount : readings selected (frame+11) = cells := by
    have base : stat.header ≤ a.publicBase := header_le_publicBase a
    exact (low _ (by omega)).trans cellCount
  have mkFrame (mass : (∑ j ∈ Finset.range wl.groups, wl.weight (readings bootMem) j) < 2^w) :
      CheckedFrame wl tl (readings bootMem) w X := by
    have h := checkedFrame_of_pins pub f a old fresh gates outputs slotWidth off ell mac mid selected G claims pad decl
      R X here rfl primary extent selectedCount processors rfl budget positive bpos stride high million scaled valid.1
    rw [mem] at mass ⊢
    rw [ix] at h
    exact h mass
  have general := @caps netDim P bits Cell _ _ A _ r w wl tl blocks dir producer pp lp frame before N cell recv size cellNum edgeOrd dataOrd M D select
    pub mac bootReg bootMem
  dsimp only at general
  rw [preEq] at general
  have budgetRoom := budgetFits_of_arena a w frame R X rfl primary high million scaled
  have calcCap := general fit.endpoints cellCount.symm positive place labelBudget teams proc lit fields block f2 tails count
    (pd ▸ floor) fitted hr hR groups bCount passes (mem ▸ data) rfl budgetRoom mkFrame
  rw [mem] at calcCap
  refine ⟨calcCap.1,calcCap.2,?_⟩
  have execute := next (fun _ => by rw [ix]; exact calcCap.1)
  rw [ix] at execute
  apply (execute.complete ⟨valid.1,valid.2,calcCap.2⟩).mono le_rfl
  rintro z ⟨scheduled,words,rest⟩
  refine ⟨scheduled,?_,rest⟩
  have wraw : a.ScannerWords frame f.team (readCode (n+1) decl.1) groupNo (readings pub) z.mem
      (fun u j => readCode (a.header.cap+1) (decl.2 u j)) := ix ▸ words
  exact CubeArena.Layout.ScannerWords.of_canonicalBroadcast a select decl rfl rfl wraw

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedCanonicalInput.lean
section

/-! # Accepted group capacities on each real return from label selection -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- Inputs used by the signed writer schedule on an honest, already published
physical table. The budget refers to the memory reached by the native prefix. -/
structure CanonicalInput {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (ext : Fin 81 → Word w) (raw : List Bool)
    (R X index : ℕ) (reg : Bank w) (m : Memory w) : Prop where
  /-- The copied public broadcast and reference operands. -/
  boot : BootPins pub f ext raw m
  /-- Sparse endpoints, arithmetic and scratch room for label selection. -/
  fit : LabelPrefixFits (pub 0).val w (readings m)
  /-- Number of physical cells in the published frame. -/
  cells : readings m ((pub 0).val+11) = a.cells
  /-- The physical budget holds on every returned selected memory. -/
  guard : ∀ {tr mid selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
    reg m tr mid selected →
    let input := powerHeaderImage a f.dst (readings selected)
    let wl := weightLayout a (pub 0).val index
    (∑ j ∈ Finset.range a.header.d, wl.weight input j) < 2^w ∧ capacities wl (teamLayout a R) X input

/-- The two public selection passes have unique returned memory, so a capacity
proof on one reached state covers every native return. -/
theorem canonicalInput_of_selected {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {f : BroadcastFrame} {a : CubeArena.Layout} {ext : Fin 81 → Word w} {raw : List Bool}
    {R X index : ℕ} {reg : Bank w} {m selected : Memory w} {tr mid}
    (boot : BootPins pub f ext raw m) (fit : LabelPrefixFits (pub 0).val w (readings m))
    (cells : readings m ((pub 0).val+11) = a.cells)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected)
    (bounds : let input := powerHeaderImage a f.dst (readings selected)
              let wl := weightLayout a (pub 0).val index
              (∑ j ∈ Finset.range a.header.d, wl.weight input j) < 2^w ∧ capacities wl (teamLayout a R) X input) :
    CanonicalInput pub mac f a ext raw R X index reg m := by
  refine ⟨boot,fit,cells,?_⟩
  intro es t mt other
  obtain ⟨_,_,rfl⟩ := other.unique_of_deterministic (by decide) run
  exact bounds

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRoutePinnedEntry.lean
section

/-! # Complete execution through the physical demand-compiler entry from the pinned cube header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader

/-- Charge for the two native directories between group assignment and the compiler for data demands. -/
def directoryTicks (a : CubeArena.Layout) (frame : ℕ) :=
  (CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter frame).count*(24+27*(a.n+1)))

/-- The actual header controls all nine public stages. Their success criterion includes
the binary declaration range, the first minimizing coordinate and the genuine team capacities.
Every successful return contains the physical owner words and retains the raw source directory. -/
theorem beforeWriters_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let axis := Fin.ofNat (a.n+1) index
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings m)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 2 ≤ a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = R+1 → a.teams = R+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings m (frame+92)=controls ∧ readings m (controls+9)=a.cellBank ∧ readings m (controls+10)=a.cellStride →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner R (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) s m ticks
          (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
          (fun z => NativeEntry a frame controls axis R input (readings m) z.mem ∧
            DirectorySources a frame controls axis (fun mem => a.ScannerWords frame f.team index groupNo (readings pub) mem rows) w z.mem) := by
  intro frame raw physical ext index axis wl tl labelTicks ticks pins shape primary extent two blocks bank room fit cells teams reserved budget million scaled ctl controlWords
  have alpha : 0 < a.header.d := by omega
  obtain ⟨tr,mid,selected,run,cost,atLabel,kept,first⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell mac s m G claims pad decl R X
    pins shape primary extent alpha blocks bank room fit cells teams reserved budget million scaled
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input groupNo rows mass
  have group := first mass
  by_cases valid : declarationInRange decl
  · have high : a.header.header ≤ a.publicBase := header_le_publicBase a
    have cellCount := (kept (frame+11) (by omega)).trans cells
    have checked := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected G claims pad decl R X
      atLabel shape primary extent cellCount teams reserved budget alpha blocks bank room million scaled valid (mass valid)
    have idx : axis.val = index := Nat.mod_eq_of_lt valid.1
    have cf : GroupWeights.CheckedFrame (weightLayout a frame axis.val) tl input w X := by
      rw [idx]; exact checked
    apply beforeWriters_test a controls axis input _ cf _ (DirectoryPointers.of_boot a old fresh G.length gates outputs width off ell controls pins controlWords room)
      two bank primary ctl room
    exact group.mono le_rfl Iff.rfl (fun _ z => ⟨by rw [idx]; exact z.1,z.2⟩)
  · refine ⟨fun h => (valid h.1).elim,?_⟩
    intro es t mt path
    let core := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (core++[CellBanks.install,PairDirectory.directory])) s m es t mt at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp ((Runs.block_append_iff (by simp [core]) (by simp)).mp path)
    exact (valid (group.sound early).1.1).elim

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCommonOwners.lean
section

/-! # A common team assignment from the actual public data, labels and declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission Packing.Directory

variable (a : CubeArena.Layout) (frame : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
local notation "weights" => weightLayout a frame axis.val

private theorem array_word (m : ℕ → ℕ) (saved : ℕ) {x : ℕ} (lo : a.publicBase ≤ x) (hi : x < a.powerBase) :
    powerHeaderImage a saved m x = m x := by
  change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) m) x = _
  rw [headerImage_outside _ _ _ _ _ _ (.inr ((arena_label_arrays a).1.trans lo))]
  simp [CubePowers.image,show ¬a.powerBase ≤ x by omega]

/-- The power and header passes retain precisely the label and incoming demand of every cell. -/
theorem cell_words_after_header (m : ℕ → ℕ) (saved c : ℕ) (hc : c < a.cells) :
    powerHeaderImage a saved m (a.publicBase+c) = m (a.publicBase+c) ∧
      powerHeaderImage a saved m (a.demands+c) = m (a.demands+c) := by
  obtain ⟨_,endLabels,startData,endData,widths⟩ := arena_label_arrays a
  exact ⟨array_word a m saved (by omega) (by omega),array_word a m saved (by omega) (by omega)⟩

/-- The shared dense declaration seen by the physical group schedule is exactly the table
in the pinned nine-stage return. This holds through both intervening directory writers. -/
theorem NativeEntry.stored_rows {w controls : ℕ} {input orig final : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}
    (entry : NativeEntry a frame controls axis R input orig final)
    (sources : DirectorySources a frame controls axis P w final)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1)
    (table : ∀ m, P m → CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows) :
    CubeLengths.StoredRows input (a.header.header+13+a.header.entries) rows := by
  obtain ⟨assigned,res,im⟩ := entry.image
  obtain ⟨ms,mc,prop,cells,pairs⟩ := sources
  have stored := table (readings ms) prop
  intro u v j
  let x := a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).val
  have rowLt := (CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).isLt
  have below : x < a.header.packetBase := by
    change _ < a.header.d*a.header.d*(a.n+1) at rowLt
    simp only [x,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,axes]
    omega
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have hp := (arena_label_arrays a).1
  have actual := scheduled_before a res im.pairRows ⟨rfl,rfl,rfl,rfl,rfl⟩ (x:=x) (by omega)
  have after := pairs.outside x (Or.inl (by change x < a.pairDirectory; omega))
  have c := (a.cellWriter frame controls axis).written_outside (readings ms) (a.cellWriter frame controls axis).cells x
    (Or.inl (by change x < a.hostDirectory; omega))
  change input x = _
  rw [← actual,after,congrFun cells x,c]
  exact stored u v j

private theorem row_word {m : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (stored : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows)
    (s t : ℕ) (hs : s < a.header.d) (ht : t < a.header.d) :
    m ((weights).rowAddr s t) = rows (Sym2.mk ⟨min s t,(min_le_left s t).trans_lt hs⟩ ⟨max s t,max_lt hs ht⟩) axis := by
  let x : Fin a.header.d := ⟨min s t,(min_le_left s t).trans_lt hs⟩
  let y : Fin a.header.d := ⟨max s t,max_lt hs ht⟩
  have le : x ≤ y := (min_le_left s t).trans (le_max_left s t)
  have read := stored x y axis
  rw [CubeLengths.entryOrder_val,ite_eq_left le] at read
  simpa only [x,y,weightLayout,GroupWeights.Layout.rowAddr,Nat.add_assoc] using read

private theorem loads_prefix (left right : ℕ → ℕ) (k : ℕ) (eq : ∀ j < k, left j=right j) :
    TeamNative.loads R left k=TeamNative.loads R right k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TeamNative.loads,TeamNative.loads,ih (fun j hj => eq j (by omega)),eq k (by omega)]

/-- The same physical declaration and actual native per-cell words force the same integer
histogram, greedy owner of each symbol and receiving team of each placed cell. -/
theorem common_owners {u v : ℕ → ℕ} (positive : 0 < a.header.d)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (first : CubeLengths.StoredRows u (a.header.header+13+a.header.entries) rows)
    (second : CubeLengths.StoredRows v (a.header.header+13+a.header.entries) rows)
    (cells : ∀ c < a.cells, u (a.publicBase+c)=v (a.publicBase+c) ∧ u (a.demands+c)=v (a.demands+c)) :
    (∀ s < a.header.d, (weights).weight u s=(weights).weight v s) ∧
      (∀ s : Fin a.header.d, TeamNative.owner R ((weights).weight u) s.val =
        TeamNative.owner R ((weights).weight v) s.val) ∧
      ∀ c < a.cells, a.receivingOwner frame axis R u c = a.receivingOwner frame axis R v c := by
  have symbol (c : ℕ) (hc : c < a.cells) : (weights).symbol u c = (weights).symbol v c := by
    change u (a.publicBase+c)/_ % _ = v (a.publicBase+c)/_ % _
    rw [(cells c hc).1]
  have same (s : ℕ) (hs : s < a.header.d) : (weights).weight u s=(weights).weight v s := by
    unfold GroupWeights.Layout.weight
    congr 1
    · apply Finset.sum_congr rfl
      intro q _
      have modLt := Nat.mod_lt q positive
      unfold GroupWeights.Layout.rowCharge
      rw [show (weights).groups = a.header.d from rfl]
      rw [row_word a frame axis first s (q%a.header.d) hs modLt,row_word a frame axis second s (q%a.header.d) hs modLt]
    · apply Finset.sum_congr rfl
      intro c hc
      have inside : c < a.cells := Finset.mem_range.mp hc
      unfold GroupWeights.Layout.dataCharge
      rw [symbol c inside]
      change (if _ then u (a.demands+c) else 0) = if _ then v (a.demands+c) else 0
      rw [(cells c inside).2]
  have owners (s : Fin a.header.d) : TeamNative.owner R ((weights).weight u) s.val =
      TeamNative.owner R ((weights).weight v) s.val :=
    congrArg firstMinimum (loads_prefix R _ _ s.val (fun j hj => same j (hj.trans s.isLt)))
  refine ⟨same,owners,fun c hc => ?_⟩
  unfold CubeArena.Layout.receivingOwner
  rw [symbol c hc]
  exact owners ⟨(weights).symbol v c,Nat.mod_lt _ positive⟩

/-- Reindex the data compiler's placement by the common receiver assignment, using
only cell numbers that actually occur in its positive-width directory. -/
theorem DemandInput.congr_owner {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {w : ℕ}
    {pub : Arg → Word w} {m : Memory w} {u v : ℕ → Fin (R+1)} (h : DemandInput a D pp lp u pub m)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, u c=v c) : DemandInput a D pp lp v pub m := by
  refine ⟨h.ready,h.records,h.count,h.raw,fun i => ?_⟩
  have eq := same _ (BankPlacement.populated_cell_lt place bounds i)
  exact ⟨(h.cells i).1.trans (congrArg Fin.val eq),(h.cells i).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteTeamOwners.lean
section

/-! # Common source and receiving teams in the native schedules of all processors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission

variable {R w : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (saved : T → ℕ) (selected orig final : T → ℕ → ℕ)

local notation "input" => fun u => powerHeaderImage a (saved u) (selected u)
local notation "group" => fun (u : T) (g : Fin a.header.d) => TeamNative.owner R (GroupWeights.Layout.weight (weightLayout a frame axis.val) ((input) u)) (Fin.val g)
local notation "owner" => fun (u : T) => a.receivingOwner frame axis R ((input) u)

/-- Physical owner comparison for two exterior inputs or two different teams.
Only the stored true declaration and the actual chosen label and incoming demand at
each cell must agree with the designated reference execution. -/
theorem native_exterior_owners (pub : T → Arg → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1) (positive : 0 < a.header.d)
    (native : ∀ u, NativeEntry a frame controls axis R ((input) u) (orig u) (final u))
    (sources : ∀ u, DirectorySources a frame controls axis
      (fun mem => a.ScannerWords frame (team u).val axis.val (fun g => ((group) u g).val) (pub u) mem rows) w (final u))
    (labels : ∀ u c, c < a.cells → selected u (a.publicBase+c)=selected ref (a.publicBase+c) ∧
      selected u (a.demands+c)=selected ref (a.demands+c)) :
    ∀ u, (group) u = (group) ref ∧ ∀ c < a.cells, (owner) u c = (owner) ref c := by
  have stored (u : T) := (native u).stored_rows a frame axis R (sources u) rows axes (fun _ words => words.table)
  intro u
  have same (c : ℕ) (hc : c < a.cells) := labels u c hc
  have inputSame (c : ℕ) (hc : c < a.cells) :
      (input) u (a.publicBase+c)=(input) ref (a.publicBase+c) ∧ (input) u (a.demands+c)=(input) ref (a.demands+c) := by
    obtain ⟨lu,du⟩ := cell_words_after_header a (selected u) (saved u) c hc
    obtain ⟨lz,dz⟩ := cell_words_after_header a (selected ref) (saved ref) c hc
    exact ⟨lu.trans ((same c hc).1.trans lz.symm),du.trans ((same c hc).2.trans dz.symm)⟩
  have owners := common_owners a frame axis R positive rows (stored u) (stored ref) inputSame
  exact ⟨funext owners.2.1,owners.2.2⟩


end RoutingISA.Evaluator

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission

variable {R w : ℕ} (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (saved : Fin (R+1) → ℕ) (selected orig final : Fin (R+1) → ℕ → ℕ)

local notation "input" => fun u => powerHeaderImage a (saved u) (selected u)
local notation "group" => fun (u : Fin (R+1)) (g : Fin a.header.d) => TeamNative.owner R (GroupWeights.Layout.weight (weightLayout a frame axis.val) ((input) u)) (Fin.val g)
local notation "owner" => fun (u : Fin (R+1)) => a.receivingOwner frame axis R ((input) u)

/-- Each genuine team computes the same symbol owners and the same receiver for every placed cell.
The canonical assignment may consequently be read from team zero. The two inputs that must agree
across the actual label runs are the chosen label and total incoming demand at each cell. -/
theorem native_common_owners (pub : Fin (R+1) → Arg → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1) (positive : 0 < a.header.d)
    (native : ∀ u, NativeEntry a frame controls axis R ((input) u) (orig u) (final u))
    (sources : ∀ u, DirectorySources a frame controls axis
      (fun mem => a.ScannerWords frame u.val axis.val (fun g => ((group) u g).val) (pub u) mem rows) w (final u))
    (labels : ∀ u c, c < a.cells → selected u (a.publicBase+c)=selected 0 (a.publicBase+c) ∧
      selected u (a.demands+c)=selected 0 (a.demands+c)) :
    ∀ u, (group) u = (group) 0 ∧ ∀ c < a.cells, (owner) u c = (owner) 0 c :=
  native_exterior_owners (fun u => u) 0 a frame controls axis saved selected orig final pub rows axes positive
    native sources labels

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteExteriorOwners.lean
section

/-! # Canonical owner tables across arbitrary exterior and team indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex

/-- The native public prefix on every indexed exterior/team input computes one common group and cell assignment
from the actual compacted network. All label and demand words and their table bases
are read from the corresponding native histories. -/
theorem packed_exterior_owners {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w)) (final : T → ℕ → ℕ)
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, NativeEntry a frame controls axis R (input u) (readings (mem u)) (final u)) →
      (∀ u, DirectorySources a frame controls axis (fun m => a.ScannerWords frame (team u).val axis.val
        (fun g => (group u g).val) (readings (pub u)) m rows) w (final u)) →
      ∀ u, group u=group ref ∧ ∀ c < a.cells, owner u c=owner ref c := by
  intro dir cells input group owner edges data place native sources
  obtain ⟨_,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  obtain ⟨_,labelsEnd,startData,dataEnd,widthBase⟩ := arena_label_arrays a
  have powEnd : a.powerBase+a.n+1=a.groupWeights := by simp only [CubeArena.Layout.groupWeights,Nat.add_assoc]
  have alph : a.alphabet ≤ a.alphabet^2 := by
    rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
  have f48 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=48) (value:=a.publicBase) rfl (by omega)
  have f51 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=51) (value:=a.demands) rfl (by omega)
  have f56 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=56) (value:=a.alphabet) rfl (by omega)
  have f57 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=57) (value:=a.widthBase) rfl (by omega)
  have asc {k l : ℕ} (h : k=l) : (List.finRange l).map (finCongr h).symm=List.finRange k := by
    subst l; simp
  have same := GroupWeights.common_selected_words N cell recv width pub mac banks mem selected trace afterLabels labelRun fit
    (a.alphabet-1) (List.finRange a.cells) cells edges data place (fun u => asc _) (fun u => congrArg (·-1) (f56 u)) (fun u => by
      change (dir u).data+(dir u).cells ≤ readings (mem u) ((pub u 0).val+57)
      have d51 : (dir u).data=a.demands := f51 u
      have d11 : (dir u).cells=a.cells := count u
      have d57 : readings (mem u) ((pub u 0).val+57)=a.widthBase := f57 u
      rw [d51,d11,d57]; exact dataEnd)
  apply native_exterior_owners team ref a frame controls axis (fun u => (f u).dst) (fun u => readings (selected u))
    (fun u => readings (mem u)) final (fun u => readings (pub u)) rows axes positive native sources
  intro u c hc
  have word := same u ref ⟨c,hc⟩
  change readings (selected u) (readings (mem u) ((pub u 0).val+48)+c) =
      readings (selected ref) (readings (mem ref) ((pub ref 0).val+48)+c) ∧
      readings (selected u) ((dir u).data+c)=readings (selected ref) ((dir ref).data+c) at word
  have label (t : T) : readings (mem t) ((pub t 0).val+48)=a.publicBase := f48 t
  have demand (t : T) : (dir t).data=a.demands := f51 t
  rwa [label,label,demand,demand] at word

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteEmitterInputs.lean
section

/-! # Physical writer operands obtained from the nine-stage group computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission Packing.Directory
open private public_image_word from OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows

variable {w R : ℕ}

/-- The true slotted input directory and geometric allocation for the native data writer. -/
structure SlottedWriter (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pins : Pins.Layout) (pub : Arg → Word w) (slotted : Memory w) (base : ℕ) {I : Type*} [Fintype I]
    (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ) where
  pinFrame : Pins.Frame pins (readings pub) (readings slotted)
  pointers : readings slotted ((pub 0).val+8)=base ∧ readings slotted ((pub 0).val+12)=ar.records ∧
    readings slotted ((pub 0).val+72)=ar.hostDirectory
  rawStart : (pub 0).val+112 ≤ base
  rawEnd : base+(D.directory pp lp).length*7 ≤ ar.header.header
  teams : D.teams = pins.teams
  fields : 0 < D.fields
  tailRoom : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2)
  active : 0 < pins.teams
  processors : D.processors = pins.processors
  literal : D.literal = pins.literal
  tapeRoom : pins.processors*pins.stride ≤ ar.pairBase
  substituteRoom : pins.ibase+pins.count ≤ ar.pairBase
  /-- The typed slot of every compact delivery in its actual receiving-cell bank. -/
  placement : BankPlacement D pp lp I cell id width
  destinations : D.DestinationBounds
  slabs : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {slotted data : Memory w} {base controls team : ℕ}
variable {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "rawList" => D.directory pp lp
local notation "rawLen" => List.length (D.directory pp lp)
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "shared" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))

/-- Complete data and shared writer inputs at an actual prefix return. -/
structure PreparedEmission (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (m : Memory w) : Prop where
  demand : DemandInput ar D pp lp owner pub m
  pinLayout : (DataWriter.layout (readings pub) (readings m)).pins = pins
  sharedFields : let emit := DataWriter.layout (readings pub) (readings m)
                 (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fields
                   (readings (DataWriter.publish emit pub m))
  sharedFit : let emit := DataWriter.layout (readings pub) (readings m)
              (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fits w
                (readings (DataWriter.publish emit pub m))
  symbols : let emit := DataWriter.layout (readings pub) (readings m)
            SymbolFrame (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length)
              (readings (DataWriter.publish emit pub m)) ar.header.blocks ar.K ar.h decl group

/-- The actual prefix image supplies every operand of both subsequent writers. Equality of
receiving owners is only required on the genuinely populated cells. -/
theorem SlottedWriter.emission (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (native : NativeEntry ar (pub 0).val controls decl.1 R input (readings initialRAM) (readings data))
    (sources : DirectorySources ar (pub 0).val controls decl.1 (fun m => ar.ScannerWords (pub 0).val team decl.1.val
      (fun x => (group x).val) (readings pub) m decl.2) w (readings data))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : rawLen+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    PreparedEmission ar D pp lp owner decl group pins pub data := by
  obtain ⟨dem,pk⟩ := native.demand ar controls decl.1 input D pp lp pins slotted data base P.pinFrame P.pointers
    P.rawStart P.rawEnd P.teams P.fields P.tailRoom ((Nat.le_add_right ..).trans rows) fit P.active P.processors
    P.literal P.tapeRoom P.substituteRoom P.placement P.destinations P.slabs
  have finalDem : DemandInput ar D pp lp owner pub data := by
    refine ⟨dem.ready,dem.records,dem.count,dem.raw,?_⟩
    intro i
    have bound := BankPlacement.populated_cell_lt P.placement P.destinations i
    simpa only [cells _ bound] using dem.cells i
  obtain ⟨ms,mc,scanner,bank,pair⟩ := sources
  let banks := ar.cellWriter (pub 0).val controls decl.1
  let pairs := ar.pairWriter (pub 0).val
  let emit := DataWriter.layout (readings pub) (readings data)
  have out : emit.output = ar.records := dem.records
  have count : emit.count = rawLen := dem.count.symm
  obtain ⟨ok,fields,_⟩ := ar.shared_emission pub mac reg team decl.1 (fun x => (group x).val) decl.2 ms mc data banks pairs
    scanner bank pair low axes rfl rfl cap fit out (count.symm ▸ rows)
  have continued := scanner.transfer axes low (out := readings (DataWriter.publish emit pub data))
    (fun x hx ne => public_image_word ar (readings ms) pub banks pairs emit mc data bank pair rfl rfl out x hx ne)
  have sy : SymbolFrame shared (readings (DataWriter.publish emit pub data)) ar.header.blocks ar.K ar.h decl group :=
    ⟨⟨rfl,rfl,rfl,continued.table,ar.rowSelectorBits_eq⟩,continued.owners⟩
  exact ⟨finalDem,pk,by simpa only [← count] using fields,by simpa only [← count] using ok,sy⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteGuardColumns.lean
section

/-! # The exact source-row columns of the label and budget guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- All seven source columns fit before any group or data writer executes. -/
theorem SlottedWriter.source_words (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) (i : Fin (D.directory pp lp).length) :
    ∀ x ∈ (D.directory pp lp)[i.val].words, x < 2^w := by
  obtain ⟨_,_,_,_,_,_,_,stop⟩ := a.writer_order
  obtain ⟨_,_,_,_,bank,_⟩ := a.separated
  apply D.populated_words_fit_of_slabs pp lp P.destinations P.fields P.tailRoom
  · rw [P.teams,← P.pinFrame.teams]
    exact (slotted _).isLt.le
  · rw [P.processors,← P.pinFrame.processors]
    exact (slotted _).isLt.le
  · have fields := P.destinations.fields
    omega
  · rw [P.literal,← P.pinFrame.literal]
    exact (slotted _).isLt
  · intro k
    rw [P.placement.entry]
    have := (cell (P.placement.key k)).isLt
    obtain ⟨_,labels,grp,own,pair,host,rec,_⟩ := a.writer_order
    omega
  · intro k
    rw [P.placement.entry,← P.placement.width_eq k]
    have h := (DataSlabs.base_end_le cell id width (P.placement.key k)).trans (P.slabs _)
    have scale := Nat.le_mul_of_pos_left a.cellStride (Nat.zero_lt_of_lt (cell (P.placement.key k)).isLt)
    change a.cellBank+a.cells*a.cellStride < 2^w at arenaFit
    exact h.trans (by omega)

/-- Match each row in the actual pre-label publication with the true receiver and width used
by the group histogram. The source slab allocation supplies the original word bounds. -/
theorem SlottedWriter.guard_columns (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) :
    let rows := D.directory pp lp
    let frame := (pub 0).val
    let mem := ISA.publish slotted frame base rows
    let dir := LabelIndex.layout frame (readings mem)
    dir.deliveryCount=rows.length ∧ ∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings mem) i.val =
      (rows[i.val].cell,rows[i.val].width) := by
  intro rows frame mem dir
  have low := P.rawStart
  have high := P.rawEnd
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have start : frame+9 < base := by dsimp only [frame]; omega
  have num : rows.length < 2^w := by change base+rows.length*7 ≤ _ at high; omega
  have f8 : dir.deliveries=base := by
    change readings mem (frame+8)=base
    have keep : mem (frame+8)=slotted (frame+8) := by
      rw [show mem=ISA.publish slotted frame base rows from rfl,ISA.publish,Function.update_of_ne (by omega : frame+8 ≠ frame+9),
        ISA.putWords_outside _ _ _ _ (.inl (by omega))]
    exact (congrArg Fin.val keep).trans P.pointers.1
  refine ⟨(congrArg Fin.val (ISA.publish_read slotted frame base rows start).1).trans (DiagonalResidueRAM.word_val _ _ num),?_⟩
  intro i
  have atRow := Packing.CableTriples.deliveryAt_publish slotted frame dir rows (by rw [f8]; exact start) i
    (P.source_words arenaFit i)
  rw [f8] at atRow
  exact atRow

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteNativeGuardInput.lean
section

/-! # Binding the native group-budget guard to the real compacted source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

/-- Renumber the finite data inventory while retaining each receiving cell and width. -/
theorem PhysicalImage.comp {l : Layout} {orig : ℕ → ℕ} {n blocks b K h : ℕ} {decl : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {A B : Type*} [Fintype A] [Fintype B]
    {recv : A → Fin l.cells} {width : A → ℕ} (im : PhysicalImage l orig blocks b K h decl label recv width)
    (order : B ≃ A) : PhysicalImage l orig blocks b K h decl label (recv ∘ order) (width ∘ order) :=
  { im with demands := fun c => (im.demands c).trans (order.sum_comp (fun i => if recv i=c then width i else 0)).symm }

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset

/-- The real compact data directory, decoded header and label-prefix run construct every numerical
and state input required by the table capacity theorem. In particular, the receiving owner is
read at the actual published cell of each positive-width source row. -/
theorem native_guard_inventory {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame) (a : CubeArena.Layout)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (m : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) (rows : List Packing.Directory.Row) (selected : Memory w) {es mid}
    (labelRun : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) rawDecl.1)
    let D : LengthDeclaration a.n a.header.d := ⟨axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j)⟩
    let dir := LabelIndex.layout frame (readings m)
    let wl := weightLayout a frame axis.val
    let tl := teamLayout a R
    let orig := powerHeaderImage a f.dst (readings selected)
    let group := fun g : Fin a.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := a.receivingOwner frame axis R orig
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → declarationInRange rawDecl →
      (∑ i ∈ range a.header.d, wl.weight orig i) < 2^w → dir.deliveryCount=rows.length →
      (∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings m) i.val=(rows[i.val].cell,rows[i.val].width)) →
      ∃ (label : Fin a.cells → Label (a.n+1) a.header.d) (recv : Fin rows.length → Fin a.cells),
        PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv (fun i => rows[i.val].width) ∧
        CheckedFrame wl tl orig w X ∧ (∀ i : Fin rows.length, (recv i).val=rows[i.val].cell ∧
          owner rows[i.val].cell=group (label (recv i) axis)) ∧
        ∀ {t mt fs}, Runs pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m fs t mt →
          ScheduleResult wl tl orig (readings mt) ∧ ∀ x : Fin a.header.d, readings mt (a.ownerBase+x.val)=(group x).val := by
  intro frame raw physical ext axis D dir wl tl orig group owner pins shape low copied positive blocks bank fit labels cells
    teams reserved budget million scaled valid mass rowCount cols
  have axisEq : axis.val=readCode (a.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
  obtain ⟨tr,t,ms,first,_,atLabel,kept,seven⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell
    mac reg m G claims pad rawDecl R X pins shape low copied positive blocks bank fit labels cells teams reserved budget million scaled
  have terminal := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  have preserved := (kept (frame+11) (by have := header_le_publicBase a; omega)).trans cells
  have actualMass : (∑ i ∈ range a.header.d, (weightLayout a frame (readCode (a.n+1) rawDecl.1)).weight orig i) < 2^w := by
    rw [← axisEq]
    exact mass
  have setup := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac t selected G claims pad rawDecl
    R X atLabel shape low copied preserved teams reserved budget positive blocks bank fit million scaled valid actualMass
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad rawDecl atLabel shape low copied
    positive blocks bank fit
  obtain ⟨_,out,mout,_,_,decoded⟩ := boot.complete valid
  have alphaFit : a.alphabet < 2^w := by
    have large : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive labels.endpoints a.n
  let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm labels.endpoints
  let order := finCongr rowCount.symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have image : PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv size :=
    groupImage_pinned pub mac f a old fresh G.length gates outputs width off ell reg m pins labelRun labels fit alphaFit
      cells positive axis rawDecl (.ofWords out mout) decoded
  have eqWidth : size ∘ order=fun i : Fin rows.length => rows[i.val].width := by
    funext i
    exact congrArg Prod.snd (cols i)
  have eqCell (i : Fin rows.length) : (recv (order i)).val=rows[i.val].cell := congrArg Prod.fst (cols i)
  refine ⟨label,recv ∘ order,eqWidth ▸ image.comp order,?_,?_,?_⟩
  · change CheckedFrame (weightLayout a frame axis.val) tl orig w X
    rw [axisEq]
    exact setup
  · intro i
    refine ⟨eqCell i,?_⟩
    change TeamNative.owner R (wl.weight orig) (wl.symbol orig rows[i.val].cell)=TeamNative.owner R (wl.weight orig) (label (recv (order i)) axis).val
    rw [← eqCell i,image.symbol_eq]
  · intro t' mt fs prefixRun
    obtain ⟨sched,scanner,_⟩ := ((seven (fun _ => actualMass)).sound prefixRun).2
    constructor
    · change ScheduleResult (weightLayout a frame axis.val) tl orig (readings mt)
      rw [axisEq]
      exact sched
    · intro x
      change readings mt (a.ownerBase+x.val)=(TeamNative.owner R ((weightLayout a frame axis.val).weight orig) x.val).val
      rw [axisEq]
      exact scanner.owners x

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCompleteSchedule.lean
section

/-! # Complete success and inverse readback of the physical public group schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission

variable {w R : ℕ} {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r : Bank w} {slotted : Memory w}
variable {base controls team ticks : ℕ} {decl : LengthDeclaration ar.n ar.header.d} {ok : Prop}
variable {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "entries" => List.length (D.directory pp lp)
local notation "g" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "selectorBits" => Tally.selectorWidth ar.n ar.K ar.h

/-- The state properties discharged by the true first nine native passes. -/
def WriterSources (ar : CubeArena.Layout) (frame controls team R : ℕ) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (args : Arg → ℕ) (input orig m : ℕ → ℕ) (w : ℕ) : Prop :=
  NativeEntry ar frame controls decl.1 R input orig m ∧
    DirectorySources ar frame controls decl.1
      (fun z => ar.ScannerWords frame team decl.1.val (fun x => (group x).val) args z decl.2) w m

/-- The actual shared writer and the true source inventory retained by a normal native return. -/
structure ReturnedWriters (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {m mt : Memory w} {es : List (TeamRAM.Event w)}
    (H : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac r m es t mt) : Prop where
  emission : PreparedEmission ar D pp lp owner decl group pins pub H.dataInput
  low : ∀ x < ar.header.header, H.dataInput x = m x
  written : (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Emitted
    (readings H.sharedInput) (readings mt)

/-- Final shared writer source facts, on the actual reached intermediate RAM. -/
theorem ReturnedWriters.shared_inputs {t : Bank w} {mt : Memory w} {es : List (TeamRAM.Event w)}
    {H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt}
    (cert : ReturnedWriters ar D pp lp owner decl group pins H) :
    (g).Fields (readings H.sharedInput) ∧ (g).Fits w (readings H.sharedInput) ∧
      SymbolFrame g (readings H.sharedInput) ar.header.blocks ar.K ar.h decl group := by
  rw [H.dataImage cert.emission.demand.ready]
  exact ⟨cert.emission.sharedFields,cert.emission.sharedFit,cert.emission.symbols⟩

/-- Successful native executions are exactly those admitted by the real prefix. Both directions
use the slotted input, decoded group/cell/label-pair directories and physically computed writer addresses. -/
theorem SlottedWriter.complete_schedule (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (first : TestRun pub mac (.block (beforeWriters ar.n selectorBits)) r initialRAM ticks ok (fun z =>
      WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) z.mem w))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ok → ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : entries+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    (ok → ∃ es t mt, ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H ∧
      traceCost es ≤ ticks + (DataWriter.setup.slots+entries*(DataWriter.step.slots+1)+5+SharedRows.budget ar.header.d)) ∧
    (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n selectorBits) r initialRAM es t mt → ok ∧
      ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt, ReturnedWriters ar D pp lp owner decl group pins H) := by
  have cert {dataReg : Bank w} {data : Memory w} (pass : ok)
      (entry : WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) (readings data) w) :=
    P.emission mac dataReg entry.1 entry.2 cells low axes (cap pass) rows fit
  constructor
  · intro pass
    obtain ⟨ps,u,mu,rs,cost,entry⟩ := first.complete pass
    have out := cert (dataReg := u) pass entry
    let emit := DataWriter.layout (readings pub) (readings mu)
    let sharedInput := DataWriter.publish emit pub mu
    have rd := out.demand.ready
    obtain ⟨ds,v,dataRun,dataTicks⟩ := DataWriter.program_runs pub mac u mu rd.frame rd.teams rd.stride rd.output rd.separate rd.rows
    obtain ⟨ss,t,mt,sharedRun,sharedTicks,emitted⟩ :=
      SharedRows.run_program pub mac g v sharedInput out.sharedFit rfl out.sharedFields
    let H := WriterHistory.mk (n := ar.n) (bits := selectorBits) u mu v sharedInput ps ds ss rs dataRun sharedRun rfl
    have kept (x : ℕ) (hx : x < ar.header.header) : mu x = initialRAM x := Fin.ext (entry.1.low x hx)
    refine ⟨ps++(ds++ss),t,mt,H,⟨out,kept,emitted⟩,?_⟩
    rw [cost_append,cost_append]
    have count : emit.count = entries := out.demand.count.symm
    change traceCost ds ≤ DataWriter.setup.slots+emit.count*(DataWriter.step.slots+1)+5 at dataTicks
    rw [count] at dataTicks
    change traceCost ss ≤ SharedRows.budget ar.header.d at sharedTicks
    omega
  · intro es t mt run
    obtain ⟨H⟩ := scheduleGroups_writerHistory run
    obtain ⟨pass,entry⟩ := first.sound H.prefixRun
    have out := cert (dataReg := H.dataRegs) pass entry
    have shared := H.emitted out.demand.ready g rfl out.sharedFit out.sharedFields
    rw [← H.dataImage out.demand.ready] at shared
    exact ⟨pass,H,out,fun x hx => Fin.ext (entry.1.low x hx),shared⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteScheduledGuard.lean
section

/-! # The actual checked-budget subtrace of the returned group program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube VPVNP.BurstRAM

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The physical check runs on the same RAM that the group prefix returns. Its event
stream is a genuine chronological suffix of the group's public event stream. -/
theorem groupPrefix_budget_return (run : Runs pub mac (LocalRow.groupPrefix n bits) r m es t mt) :
    ∃ prior tail u, es = prior++tail ∧ Runs pub mac TeamBudget.check u mt tail t mt := by
  let first := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum]
  change Runs pub mac (.block (first++[GroupWeights.checkedSchedule])) r m es t mt at run
  obtain ⟨v,mv,fs,gs,h,_,group⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : first ≠ []) (by decide : [GroupWeights.checkedSchedule] ≠ [])).mp run)
  obtain ⟨u,mu,ds,hs,k,_,guard⟩ := Runs.seq_iff.mp group
  have back := guard.memory_eq_of_storeFree (by decide)
  subst mu
  exact ⟨fs++ds,hs,u,by rw [h,k,List.append_assoc],guard⟩

/-- The actual group, capacity check and directory continuation within a return of the entire schedule. -/
theorem WriterHistory.groupBudget (H : WriterHistory n bits pub mac r m es t mt) :
    ∃ v mv first rest u prior guard,
      H.prefixTrace = first++rest ∧ Runs pub mac (LocalRow.groupPrefix n bits) r m first v mv ∧
      first = prior++guard ∧ Runs pub mac TeamBudget.check u mv guard v mv ∧
      Runs pub mac (.seq CellBanks.install PairDirectory.directory) v mv rest H.dataRegs H.dataInput := by
  let ps := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  have split : Runs pub mac (.block (ps++[CellBanks.install,PairDirectory.directory])) r m H.prefixTrace H.dataRegs H.dataInput :=
    H.prefixRun
  obtain ⟨v,mv,fs,gs,whole,first,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : ps ≠ []) (by decide : [CellBanks.install,PairDirectory.directory] ≠ [])).mp split)
  obtain ⟨prev,guard,u,sub,pass⟩ := groupPrefix_budget_return (n := n) (bits := bits) first
  exact ⟨v,mv,fs,gs,u,prev,guard,whole,first,sub,pass,tail⟩

/-- Numeric room and the physical frame of the guard on the actual post-assignment memory. -/
theorem scheduled_budget_frame {l : GroupWeights.Layout} {team : TeamNative.Layout} {X : ℕ}
    {orig : ℕ → ℕ} (checked : GroupWeights.CheckedFrame l team orig w X)
    (assigned : GroupWeights.ScheduleResult l team orig (readings mt)) (base : (pub 0).val = l.frame) :
    let budget : TeamBudget.Layout := ⟨team.r+1,X,team.totals⟩
    budget.Fields (readings pub 0) (readings mt) ∧ budget.Fits (readings pub 0) w := by
  intro budget
  change budget.Fields (pub 0).val (readings mt) ∧ budget.Fits (pub 0).val w
  rw [base]
  have keep (j : ℕ) (hj : j ∈ [1,31,76]) : readings mt (l.frame+j) = orig (l.frame+j) :=
    assigned.other _ (checked.keepBudget j hj).1 (checked.keepBudget j hj).2.1 (checked.keepBudget j hj).2.2
  exact ⟨⟨(keep 1 (by decide)).trans checked.budgetFields.teams,(keep 31 (by decide)).trans checked.budgetFields.X₀,
    (keep 76 (by decide)).trans checked.budgetFields.totals⟩,checked.budgetFits⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
