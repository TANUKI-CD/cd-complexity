-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
import OAI.Computability.BorderVNP.CubeScatterCommonPrepared
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.CubeScatterRawCopy
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.TransmissionImageReturns
import OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
import OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles
import OAI.Computability.BorderVNP.CubeTeamRawDeclaration
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins

-- OAI/Computability/BorderVNP/CubeScatterTransmissionViews.lean
section

/-! # Shared selector and crossing words in the returned transmission RAM

The pair word is read directly from the forward ordered buffer. The original
shared writer and scheduler identify its width and owners. For co-located
owners its bits are the single chronological guesses. For distinct owners
they are the specified exterior hops, including their relay and ordinal.
The reverse view contains the same word. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open DiagonalResidueRAM BorderVNP.Cube BorderVNP.Cube.Scatter

open private square_key from OAI.Computability.BorderVNP.CubeSharedRowsEmission

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins

/-- Read the bit digits at the given addresses of an actual team history. -/
def receivedWord (m : Memory w) (base width : ℕ) : List Bool :=
  List.ofFn fun j : Fin width => decide ((m (base+j.val)).val = 1)

@[simp] theorem receivedWord_length (m : Memory w) (base width : ℕ) :
    (receivedWord m base width).length = width := List.length_ofFn

private theorem receivedDigit {m : Memory w} {a : ℕ} {b : Bool} (word : 0 < w)
    (readAt : m a = wordBit w b) : decide ((m a).val = 1) = b := by
  rw [readAt,wordBit_val (Nat.one_lt_pow word.ne' (by decide))]
  cases b <;> rfl

/-- Actual per-team images of the emitted shared records immediately before the
common scheduler, together with the scheduler's record base and count. -/
structure SharedWriters (f : Delivery) (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) : Prop where
  emitted : ∀ u, g.Emitted (src u) (f.before u)
  fitted : ∀ u, g.Fits w (src u)
  records : f.table.records = g.records
  count : f.table.count = g.dataCount+g.groups.choose 2
  room : g.banks+g.stride*g.groups^2 ≤ 2^w

/-- All ordered pair buffers lie in this protected memory interval. -/
def pairRegion (g : SharedRows.Layout) : Set ℕ :=
  Set.Ico g.banks (g.banks+g.stride*g.groups^2)

private theorem view_inside (g : SharedRows.Layout) {a b j width : ℕ}
    (ha : a < g.groups) (hb : b < g.groups) (fits : width ≤ g.stride) (hj : j < width) :
    g.view a b+j ∈ pairRegion g := by
  have key := square_key ha hb
  have enough := Nat.mul_le_mul_left g.stride key
  rw [Nat.mul_succ] at enough
  change g.banks ≤ g.banks+g.stride*(a*g.groups+b)+j ∧
    g.banks+g.stride*(a*g.groups+b)+j < g.banks+g.stride*g.groups^2
  omega

/-- The three scheduled record words used by the receiver are precisely the
two actual symbol-owner entries and the emitted selector-plus-cut width. -/
theorem SharedWriters.fields {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u : Fin (R+1)) {a b : ℕ} (ab : a < b) (bg : b < g.groups) :
    let row := f.row (g.rowIndex a b)
    row.first = src u (g.owners+a) ∧ row.second = src u (g.owners+b) ∧
    row.width = g.selectors+g.crossWidth (src u) a b := by
  let actual := g.shared_range_fields (f.image u) f.allocated writer.records writer.count
    (writer.emitted u).rows ab bg
  let scheduled := tableRange_fields (f.image u) f.allocated (f.records u) (writer.count ▸ g.index_lt ab bg)
  exact ⟨scheduled.2.1.symm.trans actual.2.1,scheduled.2.2.1.symm.trans actual.2.2.1,
    scheduled.2.2.2.1.symm.trans actual.2.2.2.1⟩

/-- Every bit of a co-located pair's forward raw word is the unique chronological
guess for that row and position. -/
theorem SharedWriters.local_digit {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u : Fin (R+1)) {a b j : ℕ} (ab : a < b) (bg : b < g.groups)
    (first : (f.row (g.rowIndex a b)).first = u.val) (second : (f.row (g.rowIndex a b)).second = u.val)
    (inside : j < (f.row (g.rowIndex a b)).width) :
    decide (((H u).history.val.2.2 (g.view a b+j)).val = 1) = (H u).bits (g.rowIndex a b) j := by
  have read := f.local_pair g u (writer.emitted u) (writer.fitted u) writer.records writer.count writer.room
    ab bg first second inside
  apply receivedDigit f.word
  exact read.1.trans (by cases (H u).bits (g.rowIndex a b) j <;> rfl)

/-- Every bit of a remotely transmitted pair's raw word is the exterior bit at
the true scheduled relay and hop ordinal. -/
theorem SharedWriters.remote_digit {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u z : Fin (R+1)) (diff : u ≠ z) {a b j : ℕ}
    (ab : a < b) (bg : b < g.groups) (first : (f.row (g.rowIndex a b)).first = u.val)
    (second : (f.row (g.rowIndex a b)).second = z.val) (inside : j < (f.row (g.rowIndex a b)).width) :
    let k := f.table.ordinal f.row (g.rowIndex a b)+j
    let v := Routing.relay L.three diff k
    ∃ p : Hop L.three L.width u v, p.1 = z ∧ p.2.val = k ∧
      decide (((H u).history.val.2.2 (g.view a b+j)).val = 1) = (L.exteriorEquiv ext).hop u v p := by
  obtain ⟨p,hz,hk,read,_⟩ := f.remote_pair g u z diff src writer.emitted writer.fitted writer.records
    writer.count writer.room ab bg first second inside
  exact ⟨p,hz,hk,receivedDigit f.word read⟩

/-- Both distinct ordered views contain the entire physical word, including
when the two symbols belong to one team. Every input read lies inside the
reserved source banks and fits the machine word width. -/
theorem SharedWriters.pair_resident {f : Delivery} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f g src) (u z : Fin (R+1)) {a b : ℕ} (ab : a < b) (bg : b < g.groups)
    (first : (f.row (g.rowIndex a b)).first = u.val) (second : (f.row (g.rowIndex a b)).second = z.val) :
    let width := (f.row (g.rowIndex a b)).width
    let raw := receivedWord (H u).history.val.2.2 (g.view a b) width
    Resident (pairRegion g) (H u).history.val.2.2 (g.view a b) raw ∧
      Resident (pairRegion g) (H z).history.val.2.2 (g.view b a) raw := by
  intro width raw
  have widthFit : width ≤ g.stride := by
    dsimp only [width]
    rw [(writer.fields u ab bg).2.2]
    exact (writer.fitted u).widthFit b bg a ab
  have words (j : ℕ) (hj : j < width) : ∃ bit : Bool,
      (H u).history.val.2.2 (g.view a b+j) = wordBit w bit ∧
      (H z).history.val.2.2 (g.view b a+j) = wordBit w bit := by
    by_cases h : u = z
    · subst z
      let bit := (H u).bits (g.rowIndex a b) j
      have eq : (if bit then (1 : Word w) else 0) = wordBit w bit := by cases bit <;> rfl
      have read := f.local_pair g u (writer.emitted u) (writer.fitted u) writer.records writer.count writer.room
        ab bg first second hj
      exact ⟨bit,read.1.trans eq,read.2.trans eq⟩
    · obtain ⟨p,_,_,x,y⟩ := f.remote_pair g u z h src writer.emitted writer.fitted writer.records writer.count
        writer.room ab bg first second hj
      exact ⟨_,x,y⟩
  have len : raw.length = width := receivedWord_length ..
  have read (j : Fin raw.length) :
      (H u).history.val.2.2 (g.view a b+j.val) = wordBit w raw[j] ∧
      (H z).history.val.2.2 (g.view b a+j.val) = wordBit w raw[j] := by
    obtain ⟨bit,hx,hy⟩ := words j.val (len ▸ j.isLt)
    have digit : raw[j] = bit := by
      change (List.ofFn fun k : Fin width => decide (((H u).history.val.2.2 (g.view a b+k.val)).val=1))[j.val] = bit
      rw [List.getElem_ofFn]
      exact receivedDigit f.word hx
    rw [digit]; exact ⟨hx,hy⟩
  have bounds {x y : ℕ} (hx : x < g.groups) (hy : y < g.groups) (j : ℕ) (hj : j < raw.length) :
      g.view x y+j ∈ pairRegion g ∧ g.view x y+j < 2^w := by
    have inside := view_inside g hx hy widthFit (len ▸ hj)
    exact ⟨inside,inside.2.trans_le writer.room⟩
  exact ⟨⟨fun j => (read j).1,bounds (ab.trans bg) bg⟩,⟨fun j => (read j).2,bounds bg (ab.trans bg)⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionPayload.lean
section

/-! # Decoding the actual transmitted words of the cube declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins
variable {a q blocks K h b s : ℕ}

/-- The physical declaration and owner words in the actual shared writer's
input memory. One team suffices because the common scheduler agrees on rows. -/
structure SymbolFrame (g : SharedRows.Layout) (mem : ℕ → ℕ) (blocks K h : ℕ)
    (decl : LengthDeclaration a q) (group : Fin q → Fin (R+1)) : Prop
    extends SharedRows.DeclarationFields g mem blocks K h decl where
  /-- The owner word for every group is the one read by the emitter. -/
  owners : ∀ x : Fin q, mem (g.owners+x.val) = (group x).val

/-- Before validating a selector, the owners are already the exact greedy
assignment on the advertised weights read by the native group schedule. -/
theorem SymbolFrame.of_schedule {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before mem : ℕ → ℕ} {decl : LengthDeclaration a l.groups}
    (result : GroupWeights.ScheduleResult l teams before mem)
    (declared : SharedRows.DeclarationFields g mem blocks K h decl) (aligned : g.owners = teams.owners) :
    SymbolFrame g mem blocks K h decl (fun x => TeamNative.owner teams.r (l.weight before) x.val) :=
  ⟨declared,fun x => aligned ▸ result.owners x.val x.isLt⟩

/-- The actual native group-weight and least-load schedule supplies the owners
of the specific passing packet selector tuple. -/
theorem SymbolFrame.of_greedy {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before mem : ℕ → ℕ} {decl : LengthDeclaration a l.groups} {A : Type*} [Fintype A]
    (result : GroupWeights.ScheduleResult l teams before mem)
    (select : Packet a l.groups blocks → Selector a K h) (pass : passesLengths b s select decl)
    (label : Fin l.cells → Label (a+1) l.groups) (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h decl label recv dataWidth)
    (declared : SharedRows.DeclarationFields g mem blocks K h decl) (aligned : g.owners = teams.owners) :
    SymbolFrame g mem blocks K h decl (greedyOwner teams.r b s label recv dataWidth select) :=
  ⟨declared, fun x => aligned ▸ greedyOwner_stored result select pass label recv dataWidth image x⟩

/-- One raw word per strict unordered pair, read from its lower group's actual
returned memory using the physical scheduler's original width and address. -/
def ReturnedDelivery.receivedRows (f : Delivery) (g : SharedRows.Layout)
    (group : Fin q → Fin (R+1)) (p : Symbols q) : List Bool :=
  receivedWord (H (group p.val.1)).history.val.2.2 (g.view p.val.1 p.val.2)
    (f.row (g.rowIndex p.val.1 p.val.2)).width

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The actual original table row has the declaration's two owners and exact
selector-plus-cut width, and both ordered banks contain its complete raw word. -/
theorem SharedWriters.declaredRows (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (p : Symbols q) :
    let x := p.val.1
    let y := p.val.2
    let row := f.row (g.rowIndex x y)
    let raw := f.receivedRows g group p
    row.first = (group x).val ∧ row.second = (group y).val ∧
    raw.length = SharedRows.reserved blocks K h decl p ∧
    Resident (pairRegion g) (H (group x)).history.val.2.2 (g.view x y) raw ∧
    Resident (pairRegion g) (H (group y)).history.val.2.2 (g.view y x) raw := by
  intro x y row raw
  have ylt : y.val < g.groups := frame.groups ▸ y.isLt
  obtain ⟨first,second,width⟩ := writer.fields anchor p.property ylt
  have fx := first.trans (frame.owners x)
  have fy := second.trans (frame.owners y)
  exact ⟨fx,fy,(receivedWord_length ..).trans (width.trans (frame.toDeclarationFields.width p)),
    writer.pair_resident (group x) (group y) p.property ylt fx fy⟩

/-- The checked selector prefixes and pair declarations force a unique physical
payload for all received RAM words simultaneously. No choice is made per
ordered endpoint. -/
theorem SharedWriters.decode_received (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (selectors : ∀ p : Symbols q, (decodeSelectors a K h (packetVisits blocks decl.1 p).length
      ((f.receivedRows g group p).take (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)))).isSome)
    (declaration : ∀ select : Packet a q blocks → Selector a K h,
      (∀ p : Symbols q, (f.receivedRows g group p).take
        (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)) = commonSelectors select decl.1 p) →
      passesLengths b s select decl) :
    ∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group := by
  apply (sharedWords_iff decl _).mp
  exact ⟨fun p => (writer.declaredRows frame p).2.2.1,selectors,declaration⟩

/-- The two successive inputs to an owned strict-row packet and singleton
scatter are resident at their actual ordered pair address in its team's RAM.
The supplied and singleton words may contain arbitrary private values. -/
theorem SharedWriters.physical_streams (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) :
    let x := p.val.1
    let y := p.val.2
    let u := if high then group y else group x
    let base := if high then g.view y x else g.view x y
    let sel := commonSelectors select decl.1 p
    Resident (pairRegion g) (H u).history.val.2.2 base sel ∧
      Resident (pairRegion g) (H u).history.val.2.2 (base+sel.length)
        (commonCrossings b decl.1 p select supply single) := by
  intro x y u base sel
  let cross := commonCrossings b decl.1 p select supply single
  have resident : Resident (pairRegion g) (H u).history.val.2.2 base (f.receivedRows g group p) := by
    have pair := (writer.declaredRows frame p).2.2.2
    cases high
    · exact pair.1
    · exact pair.2
  have raw : sel++cross = f.receivedRows g group p := by
    rw [show cross = (rowCrossKeys b s select decl.1 p).map (rowCrossValue supply single) from commonCrossings_eq_keys ..]
    exact congrFun emits p
  rw [← raw] at resident
  constructor
  · simpa only [List.length_nil,Nat.add_zero] using
      Resident.slice [] sel cross (by simpa only [List.nil_append] using resident :
        Resident (pairRegion g) (H u).history.val.2.2 base ([]++sel++cross))
  · exact Resident.slice sel cross [] (by simpa only [List.append_nil] using resident)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterScheduledDeclaration.lean
section

/-! # Reading the physical shared writer's declaration after the native owner schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase RoutingISA RoutingISA.CubeLengths BorderVNP.Cube BorderVNP.Cube.Physical

variable {n blocks b h K s : ℕ} {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
variable {before mem : ℕ → ℕ} {decl : LengthDeclaration n l.groups}

/-- The native weight/owner schedule preserves every word of the earlier declared
row table. Its stored group-owner words and the physical selector width give the
input frame read by the common shared-interval writer. -/
theorem SymbolFrame.of_nativeDeclaration (result : GroupWeights.ScheduleResult l teams before mem)
    (rows : StoredRows before g.lengths decl.2) (groups : g.groups = l.groups)
    (axes : g.axes = n+1) (axis : g.axis = decl.1.val)
    (selectors : g.selectors = 2*blocks*(l.groups.choose 2)^n *
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Cube.Edge (n+1))) h)
    (aligned : g.owners = teams.owners)
    (room : g.lengths+l.groups*l.groups*(n+1) ≤ min l.weights (min teams.totals teams.owners)) :
    SymbolFrame g mem blocks K h decl (fun x => TeamNative.owner teams.r (l.weight before) x.val) := by
  apply SymbolFrame.of_schedule result _ aligned
  refine ⟨groups,axes,axis,?_,selectors⟩
  intro x y j
  let k := (entryOrder l.groups (n+1) ((x,y),j)).val
  have bound : k < l.groups*l.groups*(n+1) := (entryOrder l.groups (n+1) ((x,y),j)).isLt
  have fresh : g.lengths+k < min l.weights (min teams.totals teams.owners) := (Nat.add_lt_add_left bound _).trans_le room
  have ht : g.lengths+k < min teams.totals teams.owners := fresh.trans_le (min_le_right ..)
  have lw := fresh.trans_le (min_le_left ..)
  have tw := ht.trans_le (min_le_left ..)
  have ow := ht.trans_le (min_le_right ..)
  exact (result.other (g.lengths+k) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega)).trans (rows x y j)

/-- On a genuine passing declaration the frame for these same physical shared
writers uses the tuple-dependent greedy owners of the manuscript's weighted groups. -/
theorem SymbolFrame.of_nativeGroupImage {A : Type*} [Fintype A]
    (result : GroupWeights.ScheduleResult l teams before mem)
    (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select decl)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h decl label recv dataWidth)
    (groups : g.groups = l.groups) (axes : g.axes = l.axes) (axis : g.axis = l.axis)
    (selectors : g.selectors = l.selectors) (lengths : g.lengths = l.rows) (aligned : g.owners = teams.owners)
    (room : g.lengths+l.groups*l.groups*(n+1) ≤ min l.weights (min teams.totals teams.owners)) :
    SymbolFrame g mem blocks K h decl (greedyOwner teams.r b s label recv dataWidth select) := by
  have fields := SymbolFrame.of_nativeDeclaration result (lengths ▸ image.rows) groups
    (axes.trans image.axes) (axis.trans image.axis) (selectors.trans image.selectors) aligned room
  exact SymbolFrame.of_greedy result select pass label recv dataWidth image fields.toDeclarationFields aligned

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteWrittenRecords.lean
section

/-! # The common routing table produced by the data and shared-row writers

The prefix consists of the populated delivery demands in directory order. The
suffix consists of the strictly increasing pairs of grouping symbols, in the
same triangular order as the native writer. The four scheduling columns are
independent of a team's local source and destination addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA RoutingISA.Transmission TeamContraction VPVNP.BurstRAM
open Packing.Directory (Row)

variable {q a R : ℕ}

/-- Rank by increasing upper endpoint and then lower endpoint, as in the physical suffix. -/
private def rank (p : Symbols q) : Fin (q.choose 2) :=
  ⟨p.val.2.val.choose 2+p.val.1.val,by
    have next := Nat.choose_le_choose 2 p.val.2.isLt
    rw [SharedRows.choose_succ_two] at next
    have lt : p.val.1.val < p.val.2.val := p.property
    omega⟩

private theorem rank_injective : Function.Injective (rank (q := q)) := by
  intro p r h
  have eqn : p.val.2.val.choose 2+p.val.1.val = r.val.2.val.choose 2+r.val.1.val := congrArg Fin.val h
  have hp : p.val.1.val < p.val.2.val := p.property
  have hr : r.val.1.val < r.val.2.val := r.property
  have right : p.val.2.val = r.val.2.val := by
    rcases lt_trichotomy p.val.2.val r.val.2.val with hl|he|hg
    · have next := Nat.choose_le_choose 2 hl
      rw [SharedRows.choose_succ_two] at next
      omega
    · exact he
    · have next := Nat.choose_le_choose 2 hg
      rw [SharedRows.choose_succ_two] at next
      omega
  rw [right] at eqn
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel eqn)) (Fin.ext right))

/-- Public ordinals of the two consecutive types of records. -/
noncomputable def ordinal (dataCount q : ℕ) :
    Fin dataCount ⊕ Symbols q ≃ Fin (dataCount+q.choose 2) :=
  let pairs := Equiv.ofBijective (rank (q := q)) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨rank_injective,(Owned.card_symbols q).trans (Fintype.card_fin _).symm⟩)
  ((Equiv.refl _).sumCongr pairs).trans finSumFinEquiv

/-- Genuine data records retain the compact directory order. -/
theorem ordinal_data (count : ℕ) (i : Fin count) : (ordinal count q (.inl i)).val = i.val := rfl

/-- The shared ordinal is exactly the addressable triangular rank after the data prefix. -/
theorem ordinal_shared (count : ℕ) (p : Symbols q) :
    (ordinal count q (.inr p)).val = count+p.val.2.val.choose 2+p.val.1.val := by
  change count+(p.val.2.val.choose 2+p.val.1.val) = _
  omega

/-- The four common scheduling columns of one populated data row. -/
def dataRow (owner : ℕ → Fin (R+1)) (r : Row) : TableRow := ⟨1,r.team,(owner r.cell).val,r.width⟩

/-- A real shared row has the two greedy group owners and the full reserved length. -/
def sharedRow (blocks K h : ℕ) (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (p : Symbols q) :
    TableRow := ⟨0,(group p.val.1).val,(group p.val.2).val,SharedRows.reserved blocks K h D p⟩

/-- Common semantic table at every physical team; ordinals beyond the published count are unused. -/
noncomputable def combinedRow (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (i : ℕ) : TableRow :=
  if hi : i < data.length+q.choose 2 then
    ((ordinal data.length q).symm ⟨i,hi⟩).elim (fun k => dataRow owner data[k.val]) (sharedRow blocks K h D group)
  else ⟨0,0,0,0⟩

variable (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
variable (D : LengthDeclaration a q) (group : Fin q → Fin (R+1))

private theorem atOrdinal (e : Fin data.length ⊕ Symbols q) :
    combinedRow data owner blocks K h D group (ordinal data.length q e).val =
      e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group) := by
  simp only [combinedRow,dite_eq_left (ordinal data.length q e).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- At a populated prefix position the semantic table reads its actual data row. -/
theorem data_at (i : Fin data.length) :
    combinedRow data owner blocks K h D group i.val = dataRow owner data[i.val] :=
  atOrdinal data owner blocks K h D group (.inl i)

/-- At a native shared suffix position the semantic table reads exactly that symbol pair. -/
theorem shared_at (g : SharedRows.Layout) (count : g.dataCount = data.length) (p : Symbols q) :
    combinedRow data owner blocks K h D group (g.rowIndex p.val.1 p.val.2) = sharedRow blocks K h D group p := by
  rw [SharedRows.Layout.rowIndex,count,← ordinal_shared data.length p]
  exact atOrdinal data owner blocks K h D group (.inr p)

/-- The native scheduler's total width consists exactly of the populated data
widths and one reserved list per strict symbol pair, including co-owned rows. -/
theorem sum_width :
    (∑ i ∈ Finset.range (data.length+q.choose 2), (combinedRow data owner blocks K h D group i).width) =
      (∑ i : Fin data.length, data[i.val].width) + ∑ p : Symbols q, SharedRows.reserved blocks K h D p := by
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).width
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (Finset.sum_congr rfl fun e _ => congrArg TableRow.width (atOrdinal data owner blocks K h D group e))
    _ = _ := Fintype.sum_sum_type f

/-- The complete post-state of the data writer and appended shared writer has all
four common scheduler columns, including their exact physical widths. -/
theorem recordsMatch_of_writers {w : ℕ} (tab : TableLayout) (g : SharedRows.Layout) (emit : DataWriter.Layout)
    (pub : Arg → Word w) (m : Memory w) (before : ℕ → ℕ)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : SymbolFrame g (readings (DataWriter.publish emit pub m)) blocks K h D group)
    (frameBase : g.frame = (pub 0).val) (output : g.records = emit.output) (sched : tab.records = emit.output)
    (count : g.dataCount = emit.count) (dataCount : data.length = emit.count)
    (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin data.length, DataWriter.demandAt (readings m) (emit.input+i.val*7) = data[i.val])
    (fitted : ∀ i : Fin data.length, ∀ x ∈ DataWriter.record emit (readings m) data[i.val], x < 2^w)
    (owners : ∀ i : Fin data.length, readings m (emit.owners+data[i.val].cell*2) = (owner data[i.val].cell).val) :
    tab.recordsMatch (combinedRow data owner blocks K h D group) before := by
  have gCount := count.trans dataCount.symm
  have size : tab.count = data.length+q.choose 2 := by rw [total,gCount,frame.groups]
  intro k hk
  let ord : Fin (data.length+q.choose 2) := ⟨k,size ▸ hk⟩
  obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective ord
  have ind : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
  cases key with
  | inl i =>
    change i.val = k at ind
    subst k
    rw [data_at]
    have field (j : Fin 7) := DataWriter.retained_record emit pub m shared frameBase output count sep
      (dataCount ▸ i.isLt) (raw i) (fitted i) j
    simp only [sched,Nat.mul_comm 7 i.val,Nat.add_comm (i.val*7) emit.output]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [DataWriter.record,dataRow] using field 0
    · exact field 1
    · exact (field 2).trans (owners i)
    · exact field 3
  | inr p =>
    have ki : g.rowIndex p.val.1 p.val.2 = k := by rw [SharedRows.Layout.rowIndex,gCount,← ordinal_shared]; exact ind
    rw [← ki]
    rw [shared_at data owner blocks K h D group g gCount p]
    have field (j : Fin 7) := shared.rows p.val.2.val (frame.groups ▸ p.val.2.isLt) p.val.1.val p.property j
    have addr : 7*g.rowIndex p.val.1 p.val.2+tab.records = g.address (g.rowIndex p.val.1 p.val.2) := by
      rw [SharedRows.Layout.address,sched,output,Nat.add_comm]
    simp only [addr]
    refine ⟨?_,?_,?_,?_⟩
    · simpa [SharedRows.Layout.row,sharedRow] using field 0
    · exact (field 1).trans (frame.owners p.val.1)
    · exact (field 2).trans (frame.owners p.val.2)
    · exact (field 3).trans (frame.toDeclarationFields.width p)

/-- Valid source teams and the bound on the two physical volume sums furnish the
native scheduler's full `RowsFit` property. -/
theorem rowsFit {w : ℕ} (tab : TableLayout) (total : tab.count = data.length+q.choose 2)
    (teams : R+1 = tab.teams) (senders : ∀ i : Fin data.length, data[i.val].team < R+1)
    (room : (∑ i : Fin data.length, data[i.val].width) + (∑ p : Symbols q, SharedRows.reserved blocks K h D p) < 2^w) :
    tab.RowsFit w (combinedRow data owner blocks K h D group) := by
  constructor
  · intro k hk
    obtain ⟨key,keyEq⟩ := (ordinal data.length q).surjective (⟨k,total ▸ hk⟩ : Fin (data.length+q.choose 2))
    have hv : (ordinal data.length q key).val = k := congrArg Fin.val keyEq
    rw [← hv,atOrdinal]
    cases key with
    | inl i => exact ⟨by change 1 < 2; decide,teams ▸ senders i,teams ▸ (owner data[i.val].cell).isLt⟩
    | inr p => exact ⟨by change 0 < 2; decide,teams ▸ (group p.val.1).isLt,teams ▸ (group p.val.2).isLt⟩
  · rwa [total,sum_width]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterDeliveredStart.lean
section

/-! # Carrying the returned transmission words through the actual cube installation

The signed input stage installs the fixed cube tables before scanning its owned
groups. Both directed endpoint views survive those writes when the table arena
starts after the last pair buffer. The conclusion holds for the memory of every
returning native execution, so it can be used when reading a passing history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit

open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

/-- The actual return of the table installer leaves the input words below the
fresh pointer unchanged, including every ordered pair buffer and the extended frame. -/
theorem TeamHistory.install_before (hist : TeamHistory w) (frame : Frame)
    (idBase : ℕ) (id : TableEntry a b h K s → ℕ)
    (fit : CubeConstants.Fits frame w (readings hist.pub 0) idBase id)
    (fields : CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2))
    {es out mem} (run : Runs hist.pub hist.macros (CubeConstants.install id)
      hist.history.val.2.1 hist.history.val.2.2 es out mem) (j : ℕ) (below : j < frame.zeroAddr) :
    mem j = hist.history.val.2.2 j := by
  have ht := CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2 frame idBase id fit fields
  have hit := (ht.asTest (detOfUnsigned _ (CubeConstants.install_unsigned id).1)).sound run
  have eq := congrFun hit.2 j
  exact Fin.ext (eq.trans (CubeConstants.image_before frame idBase id _ fit j below))

/-- The actual signed input installer returns, for the same registers and RAM as
the completed transmission. Its exact slot bound carries through to all protected reads. -/
theorem TeamHistory.install_for_scan (hist : TeamHistory w) (frame : Frame) (idBase : ℕ)
    (id : TableEntry a b h K s → ℕ)
    (fit : CubeConstants.Fits frame w (readings hist.pub 0) idBase id)
    (fields : CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2)) :
    BoundedRun hist.pub hist.macros (CubeConstants.install id) hist.history.val.2.1 hist.history.val.2.2
      (CubeConstants.install id).slots (fun z => z.mem = CubeConstants.image frame idBase id (readings hist.history.val.2.2) ∧
        ∀ j < frame.zeroAddr, z.mem j = readings hist.history.val.2.2 j) :=
  (CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2 frame idBase id fit fields).mono
    le_rfl (fun _ eq => ⟨eq,fun j hj => (congrFun eq j).trans (CubeConstants.image_before frame idBase id _ fit j hj)⟩)

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- For any owned strict row, the scanner starts with the real decoded selector and
crossing words at the two correct pointers in the returned memory of the fixed-table installer. -/
theorem SharedWriters.scanner_streams (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) (frame : Frame) (idBase : ℕ) (id : TableEntry a b h K s → ℕ)
    (arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr) :
    let team := if high then group p.val.2 else group p.val.1
    let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
    let hist := H team
    let sel := commonSelectors select decl.1 p
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
        Resident (pairRegion g) mem base sel ∧
        Resident (pairRegion g) mem (base+sel.length) (commonCrossings b decl.1 p select supply single) := by
  intro team base hist sel fit fields es out mem run
  obtain ⟨prefixWords,suffixWords⟩ := writer.physical_streams symbols select pass supply single emits p high
  have preserved (j : ℕ) (hj : j ∈ pairRegion g) : mem j = hist.history.val.2.2 j :=
    TeamHistory.install_before hist frame idBase id fit fields run j (hj.2.trans_le arena)
  exact ⟨prefixWords.congr preserved,suffixWords.congr preserved⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteIncidentSum.lean
section

/-! # The exterior width charged to one native team by the compact routing table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset
open Packing.Directory (Row)


variable {q a R : ℕ}

set_option maxHeartbeats 900000 in
/-- The actual compact ordinal charges each remote row to this team only if it
sends or receives that row. The outgoing data charge is taken in physical
directory order; shared and incoming charges are collected over its owned groups. -/
theorem incident_le (data : List Row) (owner : ℕ → Fin (R+1)) (blocks K h : ℕ)
    (D : LengthDeclaration a q) (group : Fin q → Fin (R+1)) (recvGroup : Fin data.length → Fin q)
    (matchOwner : ∀ i : Fin data.length, owner data[i.val].cell = group (recvGroup i))
    (team : Fin (R+1)) :
    (∑ i : Fin (data.length+q.choose 2), (combinedRow data owner blocks K h D group i.val).exteriorWidth team.val) ≤
      (data.map (fun r => if r.team = team.val then r.width else 0)).sum +
        ∑ x : Fin q, if group x = team then SharedRows.incident blocks K h D x +
          (∑ i : Fin data.length, if recvGroup i = x then data[i.val].width else 0) else 0 := by
  let sent (i : Fin data.length) := if data[i.val].team = team.val then data[i.val].width else 0
  let recv (x : Fin q) (i : Fin data.length) := if group x = team then
    if recvGroup i = x then data[i.val].width else 0 else 0
  let shared (x : Fin q) (p : Symbols q) := if group x = team then
    if x = p.val.1 ∨ x = p.val.2 then SharedRows.reserved blocks K h D p else 0 else 0
  have sends : (data.map (fun r => if r.team = team.val then r.width else 0)).sum = ∑ i, sent i := by
    conv_lhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
    rfl
  have chargeData (i : Fin data.length) : (dataRow owner data[i.val]).exteriorWidth team.val ≤ sent i+∑ x, recv x i := by
    have credit : (∑ x : Fin q, recv x i) = if group (recvGroup i) = team then data[i.val].width else 0 := by
      rw [sum_eq_single (recvGroup i)]
      · simp [recv]
      · intro x _ ne
        simp [recv,Ne.symm ne]
      · simp
    rw [credit]
    by_cases sender : data[i.val].team = team.val <;> by_cases receiver : group (recvGroup i) = team
    all_goals simp [dataRow,TableRow.exteriorWidth,sent,matchOwner,sender,receiver,Fin.val_inj]
    all_goals split_ifs <;> omega
  have chargeShared (p : Symbols q) : (sharedRow blocks K h D group p).exteriorWidth team.val ≤ ∑ x, shared x p := by
    unfold TableRow.exteriorWidth
    split
    next test =>
      have hit : group p.val.1 = team ∨ group p.val.2 = team := by simpa [sharedRow,Fin.val_inj] using test.2
      rcases hit with left | right
      · calc
          _ = shared p.val.1 p := by simp [sharedRow,shared,left]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
      · calc
          _ = shared p.val.2 p := by simp [sharedRow,shared,right]
          _ ≤ ∑ x, shared x p := single_le_sum (f := fun x => shared x p) (fun _ _ => Nat.zero_le _) (mem_univ _)
    · exact Nat.zero_le _
  let f (e : Fin data.length ⊕ Symbols q) :=
    (e.elim (fun i => dataRow owner data[i.val]) (sharedRow blocks K h D group)).exteriorWidth team.val
  calc
    _ = ∑ e, f e := ((ordinal data.length q).sum_comp _).symm.trans
      (sum_congr rfl fun e _ => congrArg (fun r : TableRow => r.exteriorWidth team.val) (atOrdinal ..))
    _ = (∑ i, (dataRow owner data[i.val]).exteriorWidth team.val) +
        ∑ p, (sharedRow blocks K h D group p).exteriorWidth team.val := Fintype.sum_sum_type f
    _ ≤ (∑ i, (sent i+(∑ x, recv x i))) + ∑ p, ∑ x, shared x p :=
      Nat.add_le_add (sum_le_sum fun i _ => chargeData i) (sum_le_sum fun p _ => chargeShared p)
    _ = (∑ i, sent i) + ∑ x, ((∑ p, shared x p) + ∑ i, recv x i) := by
      rw [sum_add_distrib,sum_comm (f := fun i x => recv x i),sum_comm (f := fun p x => shared x p),sum_add_distrib]
      omega
    _ = _ := by
      rw [sends]
      congr 1
      apply sum_congr rfl
      intro x _
      by_cases hit : group x = team <;> simp [shared,recv,SharedRows.incident,hit]

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteIncidentCapacity.lean
section

/-! # The physical two-hop link capacity at the signed evaluator's routing seam -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- At any team the real data and shared table has at most its outgoing literal
allocation plus one checked load of incident shared and incoming bits. -/
theorem table_exterior_le (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (block : 0 < dir.block)
    (X : ℕ) (team : Fin (teams.r+1)) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    let data := dir.directory pp lp
    (∑ i ∈ range (data.length+l.groups.choose 2),
      (combinedRow data owner blocks K h decl group i).exteriorWidth team.val) ≤
      (dir.fields+1)*(dir.processors*dir.literal)+X/256 := by
  intro data
  rw [← Fin.sum_univ_eq_sum_range]
  have bound := incident_le data owner blocks K h decl group (fun j => label (recv (order j)) decl.1) cells team
  apply bound.trans
  apply Nat.add_le_add (dir.populated_outgoing pp lp team.val procs fields block)
  simp_rw [incoming_compact data order label recv width sizes decl.1]
  exact charge_le_teamLimit sched image group owners team X cap

/-- The successful native budget check, the literal source layout and the
rounded link scale furnish the capacity required by every physical scheduler
pair, using the actual published data and strict-row table. -/
theorem capacity_of_budget_return {α ξ : ℝ} {n w : ℕ}
    (calibrated : FitsLinksAt α ξ n) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Bank w) (m : Memory w) (sched : GroupWeights.ScheduleResult l teams orig (readings m))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ j : Fin (dir.directory pp lp).length, (dir.directory pp lp)[j.val].width = width (order j))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ j : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[j.val].cell = group (label (recv (order j)) decl.1))
    (owners : ∀ x : Fin l.groups, readings m (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (f : BroadcastFrame)
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (proc_eq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α n)
    (teamRoom : (tab.teams : ℝ) ≤ (n:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(n:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams n) :
    let X := TeamScales.exterior ξ f.processors n
    let budget : TeamBudget.Layout := ⟨teams.r+1,X,teams.totals⟩
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows → budget.Fields (readings pub 0) (readings m) → budget.Fits (readings pub 0) w →
    ∀ {es t mt}, Runs pub mac TeamBudget.check regs m es t mt →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix rows) u v +
        Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro X budget rows fitted guardFields guardFit es t mt run
  apply calibrated tab rows (fun i hi => (fitted.labels i hi).2) hR f (proc_eq ▸ procs) teamRoom headerRoom link
  intro u
  let j : Fin (teams.r+1) := Fin.cast teamCount.symm u
  have cap := HostScatter.teamCap_of_budget_run pub mac budget regs m guardFields guardFit run j
  have amount := table_exterior_le sched image dir pp lp order sizes owner group cells owners procs fields block X j cap
  have source : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*(f.processors*TeamScales.literal α n) :=
    Nat.mul_le_mul (by omega) (proc_eq ▸ Nat.mul_le_mul_left dir.processors literal)
  rw [total]
  exact amount.trans (Nat.add_le_add_right source _)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedDeliveredView.lean
section

/-! # True delivered strict-row words at the outer team's native row entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- A passing physical shared assignment, when read from the actual successful
receivers, prepares either owner's complete strict-side scatter and vertex role.
The current memory may already contain earlier role outputs. -/
theorem SharedWriters.strict_side_ready (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (A : Padding.Banks.Data a q blocks b h K s) (p : Symbols q) (high : Bool)
    (pass : passesLengths b s A.select decl)
    (emits : sharedWords decl ⟨⟨A.select,pass⟩,fun _ => rowCrossValue A.supply (fun z => A.value z.1.val z.2)⟩ =
      f.receivedRows g group)
    (pub : Arg → Word w) (r₀ : Bank w) (m : Memory w) (power vertexBase stop out : ℕ) :
    let u := if high then group p.val.2 else group p.val.1
    let l := TeamRowPrepare.Layout.ofShared g u.val
    let k := key (oriented p high)
    let old := (H u).history.val.2.2
    Seed A l power pub old → Allocation A l power vertexBase stop w →
    readings r₀ 7 = out → vertexBase ≤ out → out+(2*blocks*(q.choose 2)^a)*(3*2^a) ≤ stop →
    (∀ j ∈ source l power a, m j = old j) → TeamRowPrepare.ReadyRow l (readings m) k (.ofWords r₀ m) →
    OwnedStages.SideReady (A.packet p high (l.view k) (l.crossing k)) (A.side power l.header out)
      pub (source l power a) r₀ m := by
  intro u l k old seed room cursor low endRoom previous ready
  have axis : A.axis = decl.1 := Fin.ext (seed.axis.symm.trans frame.axis)
  obtain ⟨sels,crosses⟩ := writer.physical_streams frame A.select pass A.supply (fun z => A.value z.1.val z.2) emits p high
  have ptr : l.view k = if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2 := by
    rw [TeamRowPrepare.Layout.ofShared_view,frame.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,TeamRowPrepare.Layout.ofShared,pairRegion,pow_two]
  apply strict_ready seed room p high r₀ out cursor low endRoom previous ready
  · rw [region,ptr,axis]
    exact sels
  · rw [region,ptr,axis]
    exact crosses

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedDeliveredPrefix.lean
section

/-! # The raw prefix observed at an actual unvalidated receiver view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRowSources

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h : ℕ} {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The common raw prefix of a genuinely transmitted row is resident in either
directed owner view at the actual current cursor. Only the advertised frame and
the fixed prefix width are used, so this also applies to malformed cut lengths
and to prefixes which the selector reader will reject. -/
theorem SharedWriters.raw_prefix (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (p : Symbols q) (high : Bool)
    (power : ℕ) (m : Memory w) :
    let u := if high then group p.val.2 else group p.val.1
    let l := TeamRowPrepare.Layout.ofShared g u.val
    let k := key (oriented p high)
    let width := rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)
    let raw := (f.receivedRows g group p).take width
    (∀ j ∈ source l power a, m j = (H u).history.val.2.2 j) →
      raw.length = 2*blocks*(q.choose 2)^a*Tally.selectorWidth a K h ∧
      Resident (source l power a) m (l.view k) raw := by
  intro u l k width raw previous
  let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
  obtain ⟨_,_,size,lower,upper⟩ := writer.declaredRows frame p
  have resident : Resident (pairRegion g) (H u).history.val.2.2 base (f.receivedRows g group p) := by
    cases high
    · exact lower
    · exact upper
  have ptr : l.view k = base := by
    rw [TeamRowPrepare.Layout.ofShared_view,frame.groups,(key_digits (oriented p high)).1,(key_digits (oriented p high)).2]
    cases high <;> rfl
  have region : Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d)) = pairRegion g := by
    simp only [l,TeamRowPrepare.Layout.ofShared,pairRegion,pow_two]
  have widthFit : width ≤ (f.receivedRows g group p).length := size ▸ Nat.le_add_right ..
  have spelling : raw.length = width := by simp only [raw,List.length_take,Nat.min_eq_left widthFit]
  have lifted : Resident (source l power a) (H u).history.val.2.2 (l.view k) (f.receivedRows g group p) :=
    resident_views (region ▸ ptr ▸ resident)
  refine ⟨spelling.trans ?_,?_⟩
  · rw [show width = _ from Physical.Owned.strict_rowSelectorBits K h decl.1 p]
    simp [Tally.selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]
  · simpa only [rawChunk,List.drop_zero,Nat.add_zero,raw] using
      ((lifted.congr previous).chunk 0 width (Nat.zero_le _))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterCheckedPayload.lean
section

/-! # Decoding the routed shared payload from actual public and owned-row checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The physical prefix readback identifies one selector tuple for all teams. Their actual
row and public-minimum returns force its declaration, pin every auxiliary total and make
these very received RAM words decode to a unique common payload. -/
theorem SharedWriters.decode_checked (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h)
    (readback : ∀ p : Symbols q, (f.receivedRows g group p).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk p.val.1 p.val.2)) = commonSelectors select decl.1 p)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : CheckedScans group pub mac decl select b s)
    (labels : q^(a+1) ≤ 2^w) (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w)
    (cap : declarationCap a q blocks b h s < 2^w)
    {p : Arg → Word w} {mc : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w} {es t' mt}
    (minRun : Runs p mc CubeLengths.publicMinimum reg m es t' mt)
    (fit : CubeLengths.Fits w (readings p) (readings m))
    (shape : (CubeLengths.layout (readings p) (readings m)).entries = q*q*(a+1))
    (dim : (CubeLengths.layout (readings p) (readings m)).coordinates = a+1)
    (index : (CubeLengths.layout (readings p) (readings m)).chosen = decl.1.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings p) (readings m)).claimed decl.2) :
    (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
      ∀ j : Fin (a+1), readings m ((CubeLengths.layout (readings p) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨passing,totals⟩ := scans.passes labels packets cap minRun fit shape dim index table
  refine ⟨writer.decode_received frame ?_ ?_,totals⟩
  · intro sym
    rw [readback,commonSelectors_decode]
    rfl
  · intro other prefixes
    exact (commonSelectors_injective decl.1 (fun sym => (prefixes sym).symm.trans (readback sym))) ▸ passing

/-- Payload recovery using the two adjacent programs in the actual signed scheduling table.
The header decoder's stores provide the totals before the native minimum test. -/
theorem SharedWriters.decode_scheduled (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h)
    (readback : ∀ sym : Symbols q, (f.receivedRows g group sym).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk sym.val.1 sym.val.2)) = commonSelectors select decl.1 sym)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : CheckedScans group pub mac decl select b s) (labels : q^(a+1) ≤ 2^w)
    (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w) (cap : declarationCap a q blocks b h s < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs t' mt}
    (decode : Runs p mc HeaderDecode.program reg m es u mu) (minimum : Runs p mc CubeLengths.minimum u mu fs t' mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = q) (axes : dyn.a = a+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
        ∀ j : Fin (a+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l fit dense target dim index table
  obtain ⟨least,totals⟩ := scheduledMinimum_return decl dyn decode minimum fits atFrame primary header
    totalsRoom separate sumRoom radix axes fit dense target dim index table
  have pass := (rows_and_minimum_iff group b s select decl).mp
    ⟨fun _ _ _ => scans.row_counts labels packets cap _,least⟩
  refine ⟨writer.decode_received frame ?_ ?_,totals⟩
  · intro sym
    rw [readback,commonSelectors_decode]
    rfl
  · intro other prefixes
    exact (commonSelectors_injective decl.1 (fun sym => (prefixes sym).symm.trans (readback sym))) ▸ pass

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterRawPayload.lean
section

/-! # Recovering the common payload from raw received prefixes and native returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The actual lower-owner visits identify all selector words. Their declaration checkers and
native column/minimum instructions then force a unique interpretation of the raw deliveries,
including all rows with two groups on one team. No selector tuple is an input. -/
theorem SharedWriters.decode_raw_scheduled (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : RawScans group pub mac decl (fun sym => (f.receivedRows g group sym).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk sym.val.1 sym.val.2))) blocks b h K s) (labels : q^(a+1) ≤ 2^w)
    (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w) (cap : declarationCap a q blocks b h s < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs t' mt}
    (decode : Runs p mc HeaderDecode.program reg m es u mu) (minimum : Runs p mc CubeLengths.minimum u mu fs t' mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = q) (axes : dyn.a = a+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
        ∀ j : Fin (a+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨select,⟨words,⟨checked⟩⟩,_⟩ := scans.recover
  exact writer.decode_scheduled frame select words checked labels packets cap dyn decode minimum fits atFrame
    primary header totalsRoom separate sumRoom radix axes

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteWrittenVolume.lean
section

/-! # Bounds for the physical routing table

Every populated demand originates on one of the actual teams. The budget check
bounds the sum of the physical widths of those demands and of the strict shared
lists because the histogram counts each demand once and each shared list twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical GroupWeights RoutingISA RoutingISA.Transmission TeamContraction Packing.Directory

/-- A populated private row comes from an occupied block of the reserved processor tails.
A live row comes from the enumerated team in its candidate index. -/
theorem populated_sender (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (r : Row) (populated : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,pos⟩ := (d.mem_directory_iff pp lp r).mp populated
  by_cases branch : i < 2*d.entries
  · simp only [Packing.Directory.Layout.row,ite_eq_left branch] at pos ⊢
    let start := (i/2)*d.description
    let proc := start/(d.literal/2)+i%2
    let part := slice start d.description (d.literal/2) (i%2)
    change 0 < part.2 at pos
    have bit := (mem_slice_iff start d.description (d.literal/2) (i%2) part.1).mp
      (show part.1 ≤ part.1 ∧ part.1 < part.1+part.2 by omega)
    have entry : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    have high : start+d.description ≤ d.entries*d.description := by
      rw [show start+d.description = (i/2+1)*d.description by simp [start,Nat.add_mul]]
      exact Nat.mul_le_mul_right _ entry
    have lt : proc*(d.literal/2) < d.teams*d.processors*(d.literal/2) :=
      lt_of_le_of_lt bit.2.2.1 (lt_of_lt_of_le bit.2.1 (high.trans storage))
    exact (Nat.div_lt_iff_lt_mul processors).mpr (Nat.lt_of_mul_lt_mul_right lt)
  · simp only [Packing.Directory.Layout.row,ite_eq_right branch,Packing.Directory.Layout.liveRow] at ⊢
    apply (Nat.div_lt_iff_lt_mul processors).mpr
    apply (Nat.div_lt_iff_lt_mul fields).mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ (d.literal/d.block+1))).mpr
    change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
    change i-2*d.entries < d.teams*d.processors*d.fields*(d.literal/d.block+2)
    omega

/-- The aggregate group histogram dominates the scheduler's unscaled sum of widths.
This remains true for shared lists whose two symbol owners are the same team. -/
theorem widths_le_weights {A : Type*} [Fintype A] {l : GroupWeights.Layout} {mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ} (image : PhysicalImage l mem blocks b K h D label recv width) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) ≤
      ∑ i ∈ Finset.range l.groups, l.weight mem i := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hist := Finset.sum_le_sum (s := Finset.univ) (f := fun s : Fin l.groups =>
    SharedRows.incident blocks K h D s + SharedRows.dataAt (label ∘ recv) width D.1 s)
    (g := fun s => l.weight mem s.val) (fun s _ => by
      rw [image.weight_eq_groupWords s,SharedRows.groupWords,dite_eq_left s.isLt,TeamNative.scaledWeight]
      simp only [Fin.eta]
      omega)
  rw [Finset.sum_add_distrib,SharedRows.sum_incident,SharedRows.sum_dataAt] at hist
  omega

/-- The native aggregate guard provides word room for the scheduler's exact
width sum at the returned team schedule. -/
theorem widths_fit_of_guard {A : Type*} [Fintype A] {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w) :
    (∑ i, width i) + (∑ p, SharedRows.reserved blocks K h D p) < 2^w :=
  lt_of_le_of_lt ((widths_le_weights image).trans ((schedule.passes_iff X).mp guard).2) room

/-- The allocated word envelope for the native budget test includes its aggregate cap. -/
theorem budgetLimit_fit {budget : TeamBudget.Layout} {frame w : ℕ} (fit : budget.Fits frame w) :
    budget.totalLimit < 2^w :=
  lt_of_le_of_lt (Nat.div_le_self _ _) fit.allScaled

/-- Match the width sum of the semantic prefix to the physical group inventory,
at the actual published seven-word demand directory. -/
theorem published_width_sum {w : ℕ} (dir : LabelIndex.Layout) (m : VPVNP.BurstRAM.Memory w)
    (data : List Row) (head : ℕ) (count : dir.deliveryCount = data.length)
    (before : head+9 < dir.deliveries)
    (fits : ∀ i : Fin data.length, ∀ a ∈ data[i.val].words, a < 2^w) :
    (∑ i : Fin data.length, data[i.val].width) = ∑ j : Fin dir.deliveryCount,
      (LabelIndex.deliveryAt dir (readings (ISA.publish m head dir.deliveries data)) j.val).2 := by
  rw [Packing.CableTriples.published_deliveryWidth_eq dir m data head count before fits]
  conv_rhs => rw [← List.ofFn_get data,List.map_ofFn,List.sum_ofFn]
  rfl

/-- A genuine populated directory and checked physical group histogram furnish all
label and aggregate bounds consumed by the native router. -/
theorem rowsFit_of_schedule {l : GroupWeights.Layout} {t : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h w X : ℕ} {D : LengthDeclaration n l.groups}
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (processors : 0 < d.processors) (fields : 0 < d.fields)
    (storage : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (owners : ℕ → Fin (t.r+1)) (group : Fin l.groups → Fin (t.r+1))
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {width : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv width)
    (schedule : ScheduleResult l t orig mem) (guard : (TeamBudget.Layout.mk (t.r+1) X t.totals).Passes mem)
    (room : (TeamBudget.Layout.mk (t.r+1) X t.totals).totalLimit < 2^w)
    (volume : (∑ i : Fin (d.directory pp lp).length, (d.directory pp lp)[i.val].width) = ∑ a, width a)
    (tab : TableLayout) (count : tab.count = (d.directory pp lp).length+l.groups.choose 2)
    (teams : t.r+1 = tab.teams) (sources : d.teams = t.r+1) :
    tab.RowsFit w (combinedRow (d.directory pp lp) owners blocks K h D group) := by
  apply rowsFit _ _ _ _ _ _ _ tab count teams
  · intro i
    rw [← sources]
    exact populated_sender d pp lp processors fields storage _ (List.getElem_mem i.isLt)
  · rw [volume]
    exact widths_fit_of_guard image schedule guard room

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterArenaDelivered.lean
section

/-! # The delivered declaration and row streams at the actual owned scanner's ABI -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube CubeHeaderInstall

/-- The decoded secondary declaration array precedes all three arrays written by
the weight and group-owner passes. This gives the concrete separation for
reading the declared widths from the shared writer's source RAM. -/
theorem Layout.declaration_before_schedule (a : Layout) (axes : a.header.a = a.n+1) :
    a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤
      min a.groupWeights (min a.teamTotals a.ownerBase) := by
  have stat : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes]; omega
  have bp : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,_,_⟩ := a.source_order
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  unfold Layout.groupWeights Layout.teamTotals Layout.ownerBase
  simp only [Layout.teamTotals,Layout.groupWeights]
  omega

/-- A length-only cube lookup arena installed at the first fresh address cannot
overwrite any of the actual directed symbol pair views. -/
theorem Layout.orderedViews_before_tables (a : Layout) :
    a.pairBase+a.pairStride*a.header.d^2 ≤ a.stop := by
  rw [Nat.mul_comm a.pairStride]
  exact a.separated.2.2.2.2.1.le.trans a.separated.2.2.2.2.2

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

/-- Every word needed by the row invariant survives the real signed installer,
using the same arena as the row's packet, singleton, and vertex directories. -/
theorem TeamHistory.install_scanner_source (hist : TeamHistory w) (ar : CubeArena.Layout)
    (team axis selectors : ℕ) (template : Frame) (id : TableEntry a b h K s → ℕ)
    (frameLow : readings hist.pub 0+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1) :
    let frame := CubeConstants.inArena template ar.stop a b h K s
    let idBase := CubeConstants.idBase ar.stop a b h K s
    let scan := ar.scanner (readings hist.pub 0) team axis selectors
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
      ∀ j ∈ TeamRowSources.source scan ar.powerBase ar.n, mem j = hist.history.val.2.2 j := by
  intro frame idBase scan fit fields es out mem run j hj
  exact TeamHistory.install_before hist frame idBase id fit fields run j
    (ar.scanner_source_lt _ team axis selectors frameLow axes hj)

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Exact initial selector and crossing residency in the full protected source set
used by the physical strict-side program. This applies to either oriented view
of a co-located or remotely delivered symbol pair. -/
theorem SharedWriters.owned_sources (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) (ar : CubeArena.Layout) (template : Frame) (id : TableEntry a b h K s → ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) (groups : g.groups = ar.header.d) :
    let team := if high then group p.val.2 else group p.val.1
    let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
    let hist := H team
    let sel := commonSelectors select decl.1 p
    let frame := CubeConstants.inArena template ar.stop a b h K s
    let idBase := CubeConstants.idBase ar.stop a b h K s
    let protectedWords := TeamRowSources.source (TeamRowPrepare.Layout.ofShared g team.val) ar.powerBase a
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
        Resident protectedWords mem base sel ∧
        Resident protectedWords mem (base+sel.length) (commonCrossings b decl.1 p select supply single) := by
  intro team base hist sel frame idBase protectedWords fit fields es out mem run
  have arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr := by
    simpa only [banks,spacing,groups,frame,CubeConstants.inArena] using ar.orderedViews_before_tables
  obtain ⟨sels,cross⟩ := writer.scanner_streams symbols select pass supply single emits p high frame idBase id
    arena fit fields run
  have lift {ptr : ℕ} {bs : List Bool} (read : Resident (pairRegion g) mem ptr bs) : Resident protectedWords mem ptr bs := by
    apply TeamRowSources.resident_views
    simpa only [pairRegion,TeamRowPrepare.Layout.ofShared,pow_two] using read
  exact ⟨lift sels,lift cross⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionInventory.lean
section

/-! # Static scanner inputs survive the actual shared writer, scheduler, and transmission

The immutable frame, declaration, powers and owner words lie before the
transmission records. The public scheduler writes beyond the records, and
the actual delivery histories preserve every low address up to the read extent.
The shared emitter changes one low word, publishing the count at frame 13.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.TeamRowSources

/-- Every static word of the row scanner outside the directed pair buffers precedes
the public routing records. This includes all claims, header fields, owner words and powers. -/
theorem Layout.scanner_before_pair_directory (ar : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ source (ar.scanner frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    j < ar.pairDirectory := by
  have decl : ar.header.header+13+2*(ar.header.d*ar.header.d*(ar.n+1))+(ar.n+1) = ar.header.packetBase := by
    simp [CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,axes]
  have high : ar.header.packetBase ≤ ar.packetEnd := Nat.le_add_right _ _
  have vert : ar.vertexBase ≤ ar.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := ar.separated
  obtain ⟨powers,owners,_⟩ := ar.source_order
  have recordsHigh : ar.ownerBase+ar.header.d = ar.pairDirectory := rfl
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((claim|owner)|(((prim|head)|power)|view))
  all_goals first | exact False.elim (staticWord view) | rcases ‹_ ∧ _› with ⟨lo,hi⟩; omega

/-- In particular all static scanner words precede the seven-word routing table. -/
theorem Layout.scanner_before_records (ar : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ source (ar.scanner frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    j < ar.records := (ar.scanner_before_pair_directory frame team axis selectors frameLow axes hj staticWord).trans_le
      ((show ar.pairDirectory ≤ ar.hostDirectory from Nat.le_add_right ..).trans (Nat.le_add_right ..))

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

/-- The shared writer's poststate is preserved at each address below the routing
records all the way through the real per-team return. The region includes the
published row count and every immutable scanner input other than the delivered views. -/
theorem ReturnedDelivery.returned_before_records (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (x : ℕ) (low : x < ar.records) :
    readings (H u).history.val.2.2 x = f.before u x := by
  have before (a : TableArray) (kind : a = .widths ∨ a = .ordinals ∨ a = .offsets ∨ a = .used) :
      x < f.table.base a := by
    rcases kind with rfl | rfl | rfl | rfl <;> rw [table] <;>
      simp only [CubeArena.Layout.table,TableLayout.reserve,TableLayout.base] <;> omega
  have outside (a : TableArray) (kind : a = .widths ∨ a = .ordinals ∨ a = .offsets ∨ a = .used) :
      ¬ f.table.contains a x := fun inside => (Nat.not_le_of_gt (before a kind)) inside.1
  have init := (f.image u).outside x (outside _ (Or.inl rfl)) (outside _ (Or.inr (Or.inl rfl)))
    (outside _ (Or.inr (Or.inr (Or.inl rfl)))) (outside _ (Or.inr (Or.inr (Or.inr rfl))))
  have xo : x < f.table.ordinals := before .ordinals (Or.inr (Or.inl rfl))
  have extent : x < f.table.readExtent (pins u) :=
    xo.trans_le ((Nat.le_add_right _ _).trans (f.table.readExtent_bounds _).1)
  have kept := (f.placed u).before_low (i := (H u).count) le_rfl extent
  rw [(H u).output]
  exact (congrArg Fin.val kept).trans init

/-- Every low field except the emitter's count is preserved from immediately
before the shared writer to the actual returned team memory. -/
theorem SharedWriters.returned_static (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (x : ℕ) (low : x < ar.records) (other : x ≠ g.frame+13) :
    readings (H u).history.val.2.2 x = src u x := by
  have records : g.records = ar.records := writer.records.symm.trans (congrArg TableLayout.records table)
  have below : x < g.address g.dataCount := by unfold SharedRows.Layout.address; rw [records]; omega
  exact (f.returned_before_records ar frame count table u x low).trans
    ((writer.emitted u).outside x other (Or.inl below))

/-- The low field changed by the shared emitter contains its actual full row count
at the end of transmission. -/
theorem SharedWriters.returned_count (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (frame count : ℕ) (table : f.table = ar.table frame count)
    (u : Fin (R+1)) (low : g.frame+13 < ar.records) :
    readings (H u).history.val.2.2 (g.frame+13) = g.dataCount+g.groups.choose 2 :=
  (f.returned_before_records ar frame count table u _ low).trans (writer.emitted u).count

/-- The complete value of every immutable scanner input at transmission return:
the count is the actual emitted count, and every other static operand is exactly
the shared writer's input word. -/
theorem SharedWriters.returned_scanner_static (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (count team axis selectors : ℕ) (table : f.table = ar.table g.frame count)
    (u : Fin (R+1)) (frameLow : g.frame+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    {j : ℕ} (hj : j ∈ TeamRowSources.source (ar.scanner g.frame team axis selectors) ar.powerBase ar.n)
    (staticWord : j ∉ Set.Ico ar.pairBase (ar.pairBase+ar.pairStride*(ar.header.d*ar.header.d))) :
    readings (H u).history.val.2.2 j = if j = g.frame+13 then g.dataCount+g.groups.choose 2 else src u j := by
  have before := ar.scanner_before_records _ team axis selectors frameLow axes hj staticWord
  by_cases eq : j = g.frame+13
  · subst j
    exact (writer.returned_count ar _ _ table u before).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right eq]
    exact writer.returned_static ar _ _ table u _ before eq

end TeamContraction

end BorderVNP
end Computability
end OAI

end
