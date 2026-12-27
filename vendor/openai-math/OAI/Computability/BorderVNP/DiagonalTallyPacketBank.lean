-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalNativeBroadcastUnit
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.TransmissionImageReturns
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
import OAI.Computability.BorderVNP.RoutingISATableOrdinalEquiv
import OAI.Computability.BorderVNP.CellLiteralLoops
import OAI.Computability.BorderVNP.FiniteCellEvaluation
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

-- OAI/Computability/BorderVNP/DiagonalNativeUnitWiring.lean
section

/-! # The unit column on actual wired inputs

All teams inspect their incident blocks in the single exterior assignment. Their product
therefore has only one surviving exterior assignment. Its contribution is the standard
basis column selected by the stored distinguished pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- One team's unit test on the original exterior assignment and the live pin. -/
def LocalUnit (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) : Prop :=
  (∀ v : Fin (R+1), ∀ hv : u ≠ v, ∀ a : Fin r, ∀ b : Fin link, ext (blockOf u v hv,a,b) = false) ∧
    (u = 0 → pin = advised)

/-- All local tests refer to the same exterior wires and the same distinguished column. -/
theorem forall_localUnit (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) :
    (∀ u, LocalUnit u pin advised ext) ↔ ext = (fun _ => false) ∧ pin = advised := by
  constructor
  · intro h
    refine ⟨?_,(h 0).2 rfl⟩
    funext i
    obtain ⟨⟨⟨u,v⟩,lt⟩,a,b⟩ := i
    simpa only [blockOf, dite_eq_left lt] using (h u).1 v lt.ne a b
  · rintro ⟨rfl,rfl⟩ u
    exact ⟨fun _ _ _ _ => rfl,fun _ => rfl⟩

/-- Contracting the exact zero-one contributions over all exterior wires gives the
distinguished unit column, including the case of a zero-bit live pin. -/
theorem unit_column (pin advised : Fin d → Bool) :
    (∑ ext : Exterior R r link → Bool, ∏ u : Fin (R+1), if LocalUnit u pin advised ext then (1 : ℤ) else 0) =
      if pin = advised then 1 else 0 := by
  simp_rw [Fintype.prod_boole,forall_localUnit]
  by_cases eq : pin = advised <;> simp [eq,Finset.sum_ite_eq']

variable (G : Wiring R r t d link inner n Edge)

/-- On actual processor fields, the combined native unit test sees exactly the shared
incident wires and the advised pin. The two endpoint orders of a block share its bits. -/
theorem Wiring.unitTest_iff (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 0 < w) (room : d ≤ r*(G.program.length+t)) :
    UnitTest (G.transferFrame u header dst) (G.pinLayout u ibase hbase starbase) m ↔ LocalUnit u pin advised ext := by
  refine and_congr ?_ (G.identityMatches_iff u pin advised ext ibase hbase starbase m physical reference
    (Nat.one_lt_pow hw.ne' (by decide)) room)
  let f := G.transferFrame u header dst
  have read (v : Fin (R+1)) (hd : u ≠ v) (pos : Fin (r*link)) :
      readings m (f.addr v pos.val) = (ext (blockOf u v hd,finProdFinEquiv.symm pos)).toNat :=
    G.read_exterior_val hw u v hd pin ext ibase hbase starbase m physical pos
  constructor
  · intro zero v hd a b
    let pos := finProdFinEquiv (a,b)
    have cap : pos.val < f.capacity := by simp [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm]
    have z := zero v.val v.isLt (fun e => hd (Fin.ext e.symm)) pos.val (Nat.zero_le _) cap
    change readings m (f.addr v pos.val) = 0 at z
    rw [read v hd pos,show finProdFinEquiv.symm pos = (a,b) from finProdFinEquiv.symm_apply_apply _] at z
    cases h : ext (blockOf u v hd,a,b) <;> simp_all
  · intro zero v hv hd j _ hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hd (congrArg Fin.val eq.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    change readings m (f.addr v' pos.val) = 0
    rw [read v' ne pos,show ext (blockOf u v' ne,finProdFinEquiv.symm pos) = false from zero _ ne _ _]
    rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionDataImage.lean
section

/-! # Reading a compiled data row from the scheduled transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word)
open private prefix_length from OAI.Computability.BorderVNP.FiniteCellCopiesScan
open private addFieldVal cursorVal from OAI.Computability.BorderVNP.TransmissionImageReturns

variable {w : ℕ}

private theorem prefix_read (d : Layout) (m : Memory w) {i k : ℕ} (hi : i < k) (j : Fin 7) :
    putWords m d.output (emittedPrefix d m k) (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [emittedPrefix,putWords_append,prefix_length]
    by_cases h : i = k
    · subst k; exact putWords_read _ _ (encoded d m i) ⟨j.val,j.isLt⟩
    · rw [putWords_outside _ _ _ _ (Or.inl (by have := j.isLt; omega))]
      exact ih (by omega)

/-- The published count and every column of every populated data transfer record are
present in the addressed memory handed to the shared-row append phase. -/
theorem publish_read (d : Layout) (pub : Arg → Word w) (m : Memory w)
    (separate : (pub 0).val+13 < d.output ∨ d.output+d.count*7 ≤ (pub 0).val+13) :
    publish d pub m ((pub 0).val+13) = word w d.count ∧ ∀ i < d.count, ∀ j : Fin 7,
      publish d pub m (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  refine ⟨Function.update_self ..,fun i hi j => ?_⟩
  have neq : d.output+i*7+j.val ≠ (pub 0).val+13 := by rcases separate with a | a <;> have := j.isLt <;> omega
  rw [publish,Function.update_of_ne neq,prefix_read d m hi]

/-- Data semantics of the complete seven words in a physical scheduler record. The
scheduler computes the extra ordinal in its separate table and leaves the source,
owner and both slot words intact. -/
theorem range_fields {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w) {i : ℕ} (hi : i < l.count)
    (d : Layout) (m : Memory w) (r : Row)
    (recorded : ∀ j : Fin 7, before (l.records+i*7+j.val) =
      (record d (readings m) r)[j.val]'j.isLt) :
    let v := tableRange l after i
    v.kind.val = 1 ∧ v.teamA.val = r.team ∧
      v.teamB.val = readings m (d.owners+r.cell*2) ∧ v.width.val = r.width ∧
      v.source.val = r.sourceBase d.pins ∧ v.dstA.val = 0 ∧
      v.dstB.val = readings m (d.owners+r.cell*2+1) + r.slot := by
  let base := cursorAt (Fin.ofNat _ l.records : Word w) 7 i
  have cap : l.records+i*7+6 < 2^w := by
    have := al.address (l.contains_record hi (by decide : 6 < 7)); omega
  have bv : base.val = l.records+i*7 := cursorVal l.records 7 i (by omega)
  have column (j : Fin 7) : readings after (base + Fin.ofNat _ j.val).val =
      (record d (readings m) r)[j.val]'j.isLt := by
    have h := l.contains_record hi j.isLt
    have inside : l.contains .records (l.records+i*7+j.val) := by
      convert h using 1; omega
    rw [addFieldVal _ _ (by have := j.isLt; omega),bv,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside),recorded]
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings after base.val = 1
  simpa [record] using column 0

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionTableAllocation.lean
section

/-! # Deterministic physical placement of the routing tables

Reserve the arrays from a chosen base after the full boot frame, input and any earlier
scratch buffers. The public bases depend on the maximum number of rows, so a dynamically
emitted row count changes the loop extent without moving any later array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The order of the six native arrays, allowing gaps between them. -/
structure TableLayout.Ordered (l : TableLayout) : Prop where
  /-- All 31 boot fields precede the transmission records. -/
  frame : l.frame + 31 ≤ l.records
  /-- All seven-word records precede the square width table. -/
  records : l.records + 7*l.count ≤ l.widths
  /-- The width table precedes the cubic offset table. -/
  widths : l.widths + l.teams^2 ≤ l.offsets
  /-- The offset table precedes the oriented total table. -/
  offsets : l.offsets + l.teams^3 ≤ l.used
  /-- The oriented total table precedes the ordinal table. -/
  used : l.used + l.teams^2 ≤ l.ordinals

/-- Increasing half-open array intervals give all word-fit and separation
conditions required by the scheduler. -/
theorem TableLayout.Ordered.allocated {l : TableLayout} (ordered : l.Ordered)
    {w : ℕ} (teams : 2 < l.teams) (room : l.ordinals+l.count < 2^w) : l.Allocated w := by
  obtain ⟨frame,records,widths,offsets,used⟩ := ordered
  refine ⟨teams,by omega,?_,?_⟩
  · intro a
    cases a <;> simp only [TableLayout.base,TableLayout.length] <;> omega
  · intro a b i hn ha hb
    cases a <;> cases b <;> simp_all only [TableLayout.contains,TableLayout.base,TableLayout.length,
      ne_eq,not_true_eq_false] <;> omega

/-- Place the six routing arrays in their native order. The row count can be
chosen after the public record capacity and all directory pointers are fixed. -/
def TableLayout.reserve (frame records R maxRows count : ℕ) : TableLayout :=
  let widths := records + 7*maxRows
  let offsets := widths + R^2
  let used := offsets + R^3
  let ordinals := used + R^2
  ⟨frame,R,count,records,widths,offsets,used,ordinals⟩

/-- First address available for later payload or cell-input arrays. -/
def TableLayout.reserveEnd (records R maxRows : ℕ) : ℕ :=
  records + 8*maxRows + 2*R^2 + R^3

/-- Reserving from any base after the boot frame accommodates every emitted row count
up to the prescribed capacity. -/
theorem TableLayout.reserve_ordered {frame records R maxRows count : ℕ} (frameRoom : frame+31 ≤ records)
    (rows : count ≤ maxRows) : (TableLayout.reserve frame records R maxRows count).Ordered := by
  constructor <;> dsimp [TableLayout.reserve] <;> omega

/-- The fixed allocation's upper sentinel bounds the live ordinal array. -/
theorem TableLayout.reserve_extent {frame records R maxRows count : ℕ} (rows : count ≤ maxRows) :
    let l := TableLayout.reserve frame records R maxRows count
    l.ordinals+l.count ≤ TableLayout.reserveEnd records R maxRows := by
  dsimp [TableLayout.reserve,TableLayout.reserveEnd]
  omega

/-- A single fitted upper sentinel supplies every required address bound for the
concrete scheduler allocation. -/
theorem TableLayout.reserve_allocated {w frame records R maxRows count : ℕ} (teams : 2 < R)
    (frameRoom : frame+31 ≤ records) (rows : count ≤ maxRows)
    (room : TableLayout.reserveEnd records R maxRows < 2^w) :
    (TableLayout.reserve frame records R maxRows count).Allocated w :=
  (TableLayout.reserve_ordered frameRoom rows).allocated teams
    ((TableLayout.reserve_extent rows).trans_lt room)

/-- The same quartic word range used by the packed-directory writer covers this
allocation's final sentinel when the base, team count and record capacity fit the
public bound. -/
theorem TableLayout.reserveEnd_le_wordBound {records R maxRows B : ℕ}
    (base : records ≤ B) (teams : R ≤ B) (rows : maxRows ≤ B) :
    TableLayout.reserveEnd records R maxRows ≤ Packing.Directory.ISA.wordBound B := by
  calc
    _ ≤ B + 8*B + 2*B^2 + B^3 := by unfold TableLayout.reserveEnd; gcongr
    _ ≤ _ := by unfold Packing.Directory.ISA.wordBound; nlinarith [Nat.zero_le (B^4), Nat.zero_le (B^3)]

/-- All earlier memory, including any extended frame fields before the chosen record
base, survives construction of the scheduling tables. -/
theorem TableLayout.Image.before_records {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {a : ℕ} (ha : a < l.records) :
    mem a = before a := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  apply image.outside <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] <;> omega

/-- The physical processor layout in the boot frame, including the header destination
in field 25, remains available in the post-scheduler memory. -/
theorem TableLayout.Image.broadcast_of_ordered {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {pub : Arg → ℕ} (hf : pub 0 = l.frame)
    {f : BroadcastFrame} (initial : f.At pub before) : f.At pub mem := by
  have eq (i : ℕ) (hi : i < 31) : frameField pub mem i = frameField pub before i := by
    unfold frameField
    apply image.before_records ordered
    have := ordered.frame
    omega
  simpa only [BroadcastFrame.At, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 5 (by decide), eq 25 (by decide)] using initial

/-- A row's destinations after the scheduling allocation are disjoint from the
physical descriptor and ordinal arrays at every intervening write. -/
theorem Transmission.Range.directorySeparated_of_ordered {w : ℕ} {l : TableLayout} (ordered : l.Ordered)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.directorySeparated self l := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨room,fun a ha => Or.inl ?_⟩
  rcases ha with h | h <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] at h <;> omega

/-- Placing destinations after the ordinal table separates them from the entire schedule:
the physical frame, all cubic offsets and both orientations of the totals. -/
theorem Transmission.Range.scheduleSeparated_of_ordered {w : ℕ} {l : TableLayout}
    {row : ℕ → TableRow} {before : ℕ → ℕ} {m : Memory w}
    (image : l.Image row before (readings m)) (ordered : l.Ordered)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.scheduleSeparated self pub m l.teams := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub) (readings m) i = before (l.frame+i) := by
    change readings m ((pub 0).val+i) = before (l.frame+i)
    rw [hf]
    exact image.before_records ordered (by have := ordered.frame; omega)
  apply r.scheduleSeparated_of_above
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨le_trans ?_ after,room⟩
  rw [Transmission.scheduleCeiling,field 17 (by decide),field 18 (by decide),
    loaded.2.2.2.2.1,loaded.2.2.2.2.2.1]
  change max ((pub 0).val+26) (max (l.offsets+l.teams^3) (l.used+l.teams^2)) ≤ l.ordinals+l.count
  obtain ⟨frame,rec,widths,off,used⟩ := ordered
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeRouteChecks.lean
section

/-! # The padding and relay checks on the scheduler's actual table image

Both read-only checks consume the memory produced by the preceding interval and
offset passes. The word-level relay room follows from the two oriented leg lengths
and the allocated arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

variable {w : ℕ}

/-- On the allocated scheduling image the actual padding and relay scans have the
physical Boolean tests as their complete and sound conditions. Every return preserves
the complete external memory, including the received common broadcast. -/
theorem route_checks {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) before) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    let width := tableWidth l row teams
    let len := fun x y => l.partnerLength row x f.team y
    NativeLinkCheck pub mac (.seq checkPadding checkRelays) s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots +
        relayCheckCost l.teams len)
      ((∀ v : Fin f.teams, v.val ≠ f.team → f.ZeroFrom (readings m) (f.usedPrefix fit width v) v) ∧
        RelayChecks l.teams len (readings pub) (readings m) f.team) := by
  intro width len
  have atFrame := image.broadcast_of_ordered ordered hf im
  have a := Schedule.of_table image al pub hf loaded f atFrame fit teams capacity
  have chk := checkPadding_schedule f pub mac s m atFrame fit width a.table a.pair a.capacity
  apply chk.seq
  intro t
  have fld (j : ℕ) (hj : j ≤ 20) : readings m (l.frame+j) = before (l.frame+j) :=
    image.before_records ordered (by have := ordered.frame; omega)
  have state : l.frameFields (readings m) := by
    simpa only [TableLayout.frameFields,fld 1 (by decide),fld 12 (by decide),fld 13 (by decide),
      fld 16 (by decide),fld 17 (by decide),fld 18 (by decide),fld 20 (by decide)] using loaded
  have relay := checkRelays_test pub mac al row t m rowsFit hf state atFrame.1 (fit.own.trans_eq teams)
    image.widths (image.relayRooms al (readings pub) hf loaded f atFrame fit capacity)
  have keep {z : Bank w} {mz : Memory w} (h : RelayState l (readings m) f.team l.teams (.ofWords z mz)) : mz = m :=
    funext fun i => Fin.ext (congrFun h.2.1 i)
  constructor
  · intro valid
    obtain ⟨es,z,mz,run,ct,post⟩ := relay.complete valid
    exact ⟨es,z,keep post ▸ run,ct⟩
  · intro es z mz run
    obtain ⟨valid,post⟩ := relay.sound run
    exact ⟨keep post,valid⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCellCopiesContraction.lean
section

/-! # Cellwise tensor contraction with shared site directories

At an original cell, every bottom copy uses the same literal site table.
Reindexing the independent internal wires and the actual assigned site lists
expresses the complete tensor power by one joint checked report per cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing
open scoped BigOperators Classical
open private siteList_prod from OAI.Computability.BorderVNP.FiniteCellEvaluation

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F] {copies : ℕ}

omit [Field F] in
/-- A degree-three site contributes its table once, even when the copy count is zero.
The expanded visit count determines only the width of the scalar reports. -/
theorem directory_layout (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    (directory N sites table copies w).boxes = [sites.map (factor N table)] ∧
    (directory N sites table copies w).records = [.box 0 0 copies (Fintype.card (Wire N))] ∧
    ((directory N sites table copies w).reportedCounts.map List.length).sum = Fintype.card F * w := by
  simp [directory,List.map_ofFn,Function.comp_def]

omit [Field F] in
/-- Every reported bit lies below the total linear lane bank plus the joint report
width, independent of the number of times any literal table is visited. -/
theorem claimAddress_lt (copies w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) :
    claimAddress N copies w v i < width N copies + Fintype.card F*w :=
  by simpa only [claimAddress,Nat.mul_comm w (Fintype.card F)] using Nat.add_lt_add_left (finProdFinEquiv (i,v)).isLt (width N copies)

variable {Cell : Type} [Fintype Cell] (cell : N.Site → Cell)

omit [Fintype Cell] in
/-- One joint report at a cell recovers the entries on exactly that cell's actual sites. -/
theorem sum_scan_cell (table : N.Tables F) (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (v : Cell) :
    let sites := siteList N cell v
    (∑ c, scan N sites table (Nat.clog 2 (copies*sites.length+1)) a x c) =
      ∏ i : Fin copies, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val := by
  intro sites
  rw [sum_scan]
  exact Finset.prod_congr rfl fun i _ => siteList_prod N cell table (a i) (x i) v

/-- The complete tensor power on independent external ports, summed over the actual
internal cable assignments with exactly one physically checked count tuple per cell. -/
theorem value_by_cells (table : N.Tables F) (x : Fin copies → Ports bits) :
    (∏ i : Fin copies, N.value table (x i)) =
      ∑ a : Fin copies → N.Assignment, ∏ v : Cell,
        let sites := siteList N cell v
        ∑ c, scan N sites table (Nat.clog 2 (copies*sites.length+1)) a x c := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∏ i : Fin copies, ∏ v : Cell, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val :=
      Finset.prod_congr rfl fun i _ => (Fintype.prod_fiberwise cell (N.read table (a i) (x i))).symm
    _ = ∏ v : Cell, ∏ i : Fin copies, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val :=
      Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun v _ => (sum_scan_cell N cell table a x v).symm

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCellTracePower.lean
section

/-! # A terminal field return for the cell multiplicity scanner

The scanner multiplies field factors along its deterministic count-bit loop.
The compiled finite control carries this accumulator into its sole possible
successful native terminal. At a nonzero output the consumed choice tape is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open VPVNP.RAMTape CellMacro.StackTape TeamPrivateTape

private theorem deterministicLeaves {K Q : Type} [DecidableEq K] {V : Type*}
    (C : StackCode K Q) (weight : Q → V) (hd : ∀ q l r, C q ≠ .choose l r) (fuel : ℕ) (q : Q) (s : Stacks K) :
    FieldReplay.leaves C weight fuel q s = ∅ ∨ ∃ v, FieldReplay.leaves C weight fuel q s = {([],v)} := by
  classical
  induction fuel generalizing q s with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [FieldReplay.leaves]
    cases h : C q with
    | push | pop | goto => exact ih _ _
    | choose l r => exact (hd q l r h).elim
    | halt b => cases b <;> simp

private theorem nonzero_deterministic_return {K Q : Type} [DecidableEq K] {F : Type*} [Field F]
    (C : StackCode K Q) (weight : Q → F) (hd : ∀ q l r, C q ≠ .choose l r) (fuel : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) {z : F} (hz : z ≠ 0) :
    (bs,z) ∈ FieldReplay.leaves C weight fuel q s ↔ bs = [] ∧ z = FieldStack.paths C weight fuel q s := by
  rw [FieldReplay.paths_eq_sum]
  rcases deterministicLeaves C weight hd fuel q s with h | ⟨v,h⟩ <;> simp [h,hz]

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- The weighted scanner becomes a finite, deterministic program with an actual field ID
in its terminal state. The accumulator starts at the ID of one. -/
noncomputable def powerCode (v : Fin k → F) :=
  FieldStack.productCode (FieldPowers.program v) FieldPowers.factor

/-- Scalar emitted on the private machine's accepting terminal. -/
noncomputable def powerOutput (q : FieldStack.ProductState (FieldPowers.State k (Fintype.card F)) F) :=
  FieldStack.productOutput FieldPowers.factor (fun _ => 1) q

private theorem powerDeterministic (v : Fin k → F) (q l r) : powerCode v q ≠ .choose l r := by
  rcases q with ⟨q,a⟩
  cases q with
  | visit left => by_cases h : left.val = 0 <;> simp [powerCode,FieldStack.productCode,FieldPowers.program,h,StackOp.rename]
  | read | useBit => simp [powerCode,FieldStack.productCode,FieldPowers.program,StackOp.rename]

/-- At the physical two-tick compilation clock and fixed scalar table, exactly the empty
private tape can return a nonzero product, and the product equals the decoded field powers. -/
theorem power_native_return (v : Fin k → F) (t : Fin k → SymbolTape (Option Bool)) (bs : List Bool)
    {z : F} (hz : z ≠ 0) :
    let counts := values (Equiv.refl (Fin k)) t
    let fuel := 1 + ∑ i, (2*(counts i).length+2)
    let start : FieldStack.ProductState (FieldPowers.State k (Fintype.card F)) F :=
      (.visit (Fin.last k),Fintype.equivFin F 1)
    FieldSelect.nativeReturn (table (Equiv.refl (Fin k)) (powerCode v) (fun _ => false)) none
      (terminalOutput powerOutput) (2*fuel) (.ready start) t bs = some z ↔
      bs = [] ∧ z = ∏ i, v i ^ FieldPowers.digits (counts i) := by
  intro counts fuel start
  rw [nativeReturn_iff,nonzero_deterministic_return _ _ (powerDeterministic v) _ _ _ _ hz]
  have h := FieldStack.productCode_value (FieldPowers.program v) FieldPowers.factor (fun _ => 1)
    fuel (.visit (Fin.last k)) counts (1 : F)
  change FieldStack.paths (powerCode v) powerOutput fuel start counts = _ at h
  rw [one_mul, FieldPowers.evaluate] at h
  rw [h]

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteLocalCell.lean
section

/-! # A private component at one public cell of the finite-field construction

Its sites and private cables are exactly the fine sites and whole cables inside
the cell. A crossing cable has one local port, at its endpoint in this cell.
All remaining local ports are the original external inputs attached here.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

/-- An endpoint of a crossing cable at this cell. A crossing has only one such endpoint here. -/
abbrev Boundary := {e : N.CrossingEdge cell // cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}

/-- An original externally supplied port attached to a fine site inside this cell. -/
abbrev External := {p : P // cell (N.attach p) = c}

/-- Locally supplied crossing cables and original ports. -/
abbrev Port := Boundary N cell c ⊕ External N cell c

/-- The supplied words retain their original widths. -/
def portWidth : Port N cell c → ℕ :=
  Sum.elim (fun e => N.width e.val.val) (fun p => bits p.val)

/-- The one endpoint of a crossing edge lying inside the cell. -/
def endpoint (e : Boundary N cell c) : {v : N.Site // cell v = c} :=
  if hs : cell (N.src e.val.val) = c then ⟨N.src e.val.val,hs⟩
  else ⟨N.dst e.val.val,e.property.resolve_left hs⟩

/-- A tensor network for just one local box, before summing its fine private
cable words. Its internal assignment type is the cell's exact InsideAssignment. -/
abbrev network : Network D (Port N cell c) (portWidth N cell c) where
  Site := {v : N.Site // cell v = c}
  Edge := N.InsideEdge cell c
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨N.src e.val,e.property.1⟩
  dst e := ⟨N.dst e.val,e.property.2⟩
  width e := N.width e.val
  attach := Sum.elim (endpoint N cell c) (fun p => ⟨N.attach p.val,p.property⟩)
  position v := N.position v.val
  in_ball v := N.in_ball v.val

/-- The external data at this box is precisely its incident crossing words
and attached original port words. -/
def ports (a : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : ∀ p : External N cell c, Fin (bits p.val) → Bool) : Ports (portWidth N cell c) :=
  fun q => match q with
    | .inl e => a e
    | .inr p => x p

omit [Fintype P] [Fintype Cell] in
/-- The local endpoint of the crossing cable agrees with the fine site that reads it. -/
private theorem endpoint_eq (v : {v : N.Site // cell v = c}) (e : N.Edge)
    (cross : cell (N.src e) ≠ cell (N.dst e)) (hv : N.src e = v.val ∨ N.dst e = v.val) :
    endpoint N cell c ⟨⟨e,cross⟩,hv.imp (fun h => (congrArg cell h).trans v.property)
      (fun h => (congrArg cell h).trans v.property)⟩ = v := by
  apply Subtype.ext
  rcases hv with hs | hd
  · simp only [endpoint,dite_eq_left ((congrArg cell hs).trans v.property)]
    exact hs
  · have hn : cell (N.src e) ≠ c := fun hs => cross (hs.trans ((congrArg cell hd).trans v.property).symm)
    simp only [endpoint,dite_eq_right hn]
    exact hd

/-- Restrict each fine table to the local network. An edge that stays in
the cell reads a private cable. Every other incident fine edge reads the
external word at its unique crossing port. -/
noncomputable def tables {A : Type*} (table : N.Tables A) : (network N cell c).Tables A :=
  fun v a x => table v.val (fun e =>
    if h : cell (N.src e.val) = cell (N.dst e.val) then
      let ends := e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun hd => (congrArg cell hd).trans v.property)
      let hs := ends.elim id (h.trans ·)
      a ⟨⟨e.val,hs,h.symm.trans hs⟩, e.property.imp (fun hh => Subtype.ext hh) (fun hh => Subtype.ext hh)⟩
    else
      x ⟨.inl ⟨⟨e.val,h⟩,e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun hd => (congrArg cell hd).trans v.property)⟩, endpoint_eq N cell c v _ h e.property⟩)
    (fun p => x ⟨.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩,Subtype.ext p.property⟩)

omit [Fintype P] in
/-- The complete local contraction, with exactly its local assignments and
boundary lanes, equals the corresponding polynomial or field entry in the
aggregated physical cell table. -/
theorem value_eq_cellTables {A : Type*} [CommSemiring A]
    (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : N.Tables A) (a x) :
    (network N cell c).value (tables N cell c table) (ports N cell c a x) =
      N.cellTables cell position table c a x := by
  unfold Network.value Network.cellTables
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro v _
  apply congrArg (fun e => table v.val e (fun p => x ⟨p.val,(congrArg cell p.property).trans v.property⟩))
  funext e
  by_cases h : cell (N.src e.val) = cell (N.dst e.val) <;> simp [h,ports]

end FiniteLocalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteLocalCellScan.lean
section

/-! # Sparse finite-field scans on the actual one-cell network

The private wire bank contains exactly the internal cable words of this cell.
The crossing and original external words are supplied at its boundary. One
joint tuple of reported field multiplicities is summed for the whole bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell
open Crossing FieldDirectory
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

/-- The physical enumeration of every actual fine site inside this one public cell. -/
noncomputable def siteList : List (network N cell c).Site :=
  List.ofFn (Fintype.equivFin (network N cell c).Site).symm

omit [Fintype P] [Fintype Cell] in
/-- Site enumeration includes every local factor once, including when there are none. -/
theorem siteList_prod {A : Type*} [CommMonoid A] (f : (network N cell c).Site → A) :
    ((siteList N cell c).map f).prod = ∏ s, f s := by
  rw [siteList, List.map_ofFn, List.prod_ofFn]
  exact (Fintype.equivFin (network N cell c).Site).symm.prod_comp f

variable {F : Type*} [Field F] [Fintype F]
  (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (table : N.Tables F)

/-- At fixed boundary data, summing both the private wire assignments and the
literal finite-field report recovers the exact entry of the cell's tensor. -/
theorem sum_scan_cellTables (a : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : ∀ p : External N cell c, Fin (bits p.val) → Bool) :
    let sites := siteList N cell c
    let w := Nat.clog 2 (sites.length + 1)
    (∑ z : (network N cell c).Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
      FieldDirectory.scan (network N cell c) sites (tables N cell c table) w z (ports N cell c a x) report) =
      N.cellTables cell position table c a x := by
  dsimp only
  rw [← value_eq_cellTables N cell c position table a x]
  unfold Network.value
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact (FieldDirectory.sum_scan _ _ _ _ (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) z _).trans
    (siteList_prod N cell c _)

/-- Repeated copies share one physical directory and a single set of subtotal
words. Summing those words and all independent private assignments recovers
the product of the original cell entries on their supplied boundary data. -/
theorem sum_copies_scan_cellTables {copies : ℕ}
    (a : Fin copies → ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : Fin copies → ∀ p : External N cell c, Fin (bits p.val) → Bool) :
    let sites := siteList N cell c
    let w := Nat.clog 2 (copies * sites.length + 1)
    (∑ z : Fin copies → (network N cell c).Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
      Copies.scan (network N cell c) sites (tables N cell c table) w z
        (fun i => ports N cell c (a i) (x i)) report) =
      ∏ i : Fin copies, N.cellTables cell position table c (a i) (x i) := by
  dsimp only
  let M := network N cell c
  let T := tables N cell c table
  let X (i : Fin copies) := ports N cell c (a i) (x i)
  let f (i : Fin copies) (z : M.Assignment) := ∏ v : M.Site, M.read T z (X i) v
  calc
    _ = ∑ z : Fin copies → M.Assignment, ∏ i : Fin copies, f i (z i) := by
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro z _
      exact (Copies.sum_scan M _ T z X).trans (Finset.prod_congr rfl fun i _ => siteList_prod N cell c _)
    _ = ∏ i : Fin copies, ∑ z : M.Assignment, f i z := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← value_eq_cellTables N cell c position table (a i) (x i)]
      unfold Network.value
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro z _
      apply Finset.prod_congr (Finset.ext fun _ => by simp)
      intro v _
      rfl

end FiniteLocalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteLocalCellFactors.lean
section

/-! # The actual finite-field sparse entries of a local cell component -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell

open Crossing FieldDirectory
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

omit [Fintype P] [Fintype Cell] [DecidableEq Cell] in
private theorem wire_injective (v : N.Site) : Function.Injective (FieldDirectory.wire N v) := by
  rintro (⟨⟨e,he⟩,i⟩ | ⟨⟨e,he⟩,i⟩) (⟨⟨e',he'⟩,j⟩ | ⟨⟨e',he'⟩,j⟩) h
  all_goals simp only [FieldDirectory.wire,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  all_goals cases h
  all_goals rfl

/-- The unique original wire or external port corresponding to a local bank bit. -/
def originalWire : Wire (network N cell c) → Wire N
  | .inl ⟨e,i⟩ => .inl ⟨e.val,i⟩
  | .inr ⟨.inl e,i⟩ => .inl ⟨e.val.val,i⟩
  | .inr ⟨.inr p,i⟩ => .inr ⟨p.val,i⟩

omit [Fintype P] [Fintype Cell] in
/-- A local private bit, crossing bit and external bit can never alias at this component. -/
theorem originalWire_injective : Function.Injective (originalWire N cell c) := by
  rintro (⟨⟨e,he⟩,i⟩ | ⟨(⟨⟨e,he⟩,hc⟩ | ⟨e,he⟩),i⟩)
    (⟨⟨e',he'⟩,j⟩ | ⟨(⟨⟨e',he'⟩,hc'⟩ | ⟨e',he'⟩),j⟩) h
  all_goals simp only [originalWire,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  all_goals cases h
  all_goals first | rfl | exact False.elim (he' (he.1.trans he.2.symm))
                  | exact False.elim (he (he'.1.trans he'.2.symm))

omit [Fintype P] [Fintype Cell] in
private theorem crossing_end (e : Boundary N cell c) :
    N.src e.val.val = (endpoint N cell c e).val ∨ N.dst e.val.val = (endpoint N cell c e).val := by
  unfold endpoint
  split <;> simp

/-- Each incident lane at a fine site in the cell comes from the exact
corresponding internal or external lane at that original site. -/
def originalLane (v : (network N cell c).Site) : Lane (network N cell c) v → Lane N v.val
  | .inl ⟨e,i⟩ => .inl ⟨⟨e.val.val, e.property.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩,i⟩
  | .inr ⟨⟨.inl e,h⟩,i⟩ => .inl ⟨⟨e.val.val, (crossing_end N cell c e).imp
      (fun he => he.trans (congrArg Subtype.val h)) (fun he => he.trans (congrArg Subtype.val h))⟩,i⟩
  | .inr ⟨⟨.inr p,h⟩,i⟩ => .inr ⟨⟨p.val,congrArg Subtype.val h⟩,i⟩

omit [Fintype P] [Fintype Cell] in
private theorem originalLane_wire (v : (network N cell c).Site) (l : Lane (network N cell c) v) :
    wire N v.val (originalLane N cell c v l) = originalWire N cell c (wire (network N cell c) v l) := by
  rcases l with ⟨e,i⟩ | ⟨⟨e | p,h⟩,i⟩ <;> rfl

omit [Fintype P] [Fintype Cell] in
private theorem originalLane_inj (v : (network N cell c).Site) :
    Function.Injective (originalLane N cell c v) := by
  intro a b h
  apply wire_injective
  apply originalWire_injective N cell c
  simp only [← originalLane_wire, h]

omit [Fintype Cell] in
/-- Restricting to the local bank keeps every physical site at its original
degree bound, including loops and a boundary word that crosses a cell edge. -/
theorem lane_card_le (v : (network N cell c).Site) :
    Fintype.card (Lane (network N cell c) v) ≤ Fintype.card (Lane N v.val) := by
  exact Fintype.card_le_of_injective _ (originalLane_inj N cell c v)

variable {F : Type*} [Fintype F]

omit [Fintype Cell] in
/-- A literal trivalent site needs at most three locally numbered lane addresses
and eight scalar positions, even though many such sites share a public box. -/
theorem site_factor_size (table : N.Tables F) (v : (network N cell c).Site)
    (bound : Fintype.card (Lane N v.val) ≤ 3) :
    (addresses (network N cell c) v).length ≤ 3 ∧
    (rowIds (network N cell c) (tables N cell c table) v).length ≤ 8 := by
  apply literal_size (network N cell c) (tables N cell c table) v
  apply le_trans _ bound
  simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (originalLane N cell c v) (originalLane_inj N cell c v)

omit [Fintype Cell] in
/-- The sparse factor at one genuine site returns its fine-table field value
on the actual local hidden assignment and supplied public boundary. -/
theorem observe_site (table : N.Tables F) (v : (network N cell c).Site)
    (z : N.InsideAssignment cell c) (a x) (tail : ℕ → Bool) (copy : ℕ) :
    (factor (network N cell c) (tables N cell c table) v).observe
      (bank (network N cell c) z (ports N cell c a x) tail) 0 copy =
      some (false,some (Fintype.equivFin F (Diagonal.CellEntries.fineFactor cell table c z v a x)).val) := by
  rw [observe_factor]
  congr 4

end FiniteLocalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketDigits.lean
section

/-!
# Digit order in the fixed cube table

For a selected cube term and vertex the row bits are exactly the two kinds of demand
half-edges followed by the two kinds of incident supply half-edges. A fixed enumeration
of this finite digit type works for every packet using the cube identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open Crossing VPVNP.MotifBase VPVNP.RAMSerialization

/-- A single bit at an outgoing or incoming half-edge. -/
abbrev HalfBit {I V : Type} (src dst : I → V) (width : I → ℕ) (v : V) :=
  (Σ e : {e : I // src e = v}, Fin (width e.val)) ⊕
    (Σ e : {e : I // dst e = v}, Fin (width e.val))

/-- All local integer words at a vertex are encoded by their actual incidence digits. -/
def halfBits {I V : Type} (src dst : I → V) (width : I → ℕ) (v : V) :
    PortWords src dst width v ≃ (HalfBit src dst width v → Bool) where
  toFun z := Sum.elim
    (fun i => wordBits _ (z.1 i.1.val i.1.property.symm) i.2)
    (fun i => wordBits _ (z.2 i.1.val i.1.property.symm) i.2)
  invFun bits := (fun e he => (wordBits _).symm fun j => bits (.inl ⟨⟨e,he.symm⟩,j⟩),
    fun e he => (wordBits _).symm fun j => bits (.inr ⟨⟨e,he.symm⟩,j⟩))
  left_inv z := by
    apply Prod.ext <;> funext e he
    · exact (wordBits (width e)).symm_apply_apply (z.1 e he)
    · exact (wordBits (width e)).symm_apply_apply (z.2 e he)
  right_inv x := by
    funext i
    cases i with
    | inl i | inr i => simp

variable {n b h K s D : ℕ}

/-- The demand and supply data in one cube table row. -/
abbrev Row (u : Selector n K h) (v : Vertex (n+1)) :=
  DemandBasis n b h v × SupplyBasis s u v

/-- Individual bit positions in one row of the fixed table, including both ends
of any incident edge and every available digit of that end's word. -/
abbrev RowBit (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :=
  HalfBit (@start n) (@stop n) (fun _ => h*b) v ⊕
    HalfBit Prod.fst head (payload (onEdge s) u.2) v

/-- The old demands and selected supplies determine and are determined by the native bits. -/
def rowBits (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    Row (b := b) (s := s) u v ≃ (RowBit u v b s → Bool) :=
  ((halfBits (@start n) (@stop n) (fun _ => h*b) v).prodCongr
    (halfBits Prod.fst head (payload (onEdge s) u.2) v)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm

/-- The particular row supplied by the external words and shared incident edge assignments
of an individual packet. -/
def packetRow (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (y : (i : {e : (packetNetwork D b s u).Edge //
      (packetNetwork D b s u).src e = v ∨ (packetNetwork D b s u).dst e = v}) →
        Fin ((packetNetwork D b s u).width i.val) → Bool)
    (x : {p : Ends n // (packetNetwork D b s u).attach p = v} → Fin (h*b) → Bool) :
    Row (b := b) (s := s) u v :=
  (⟨fun e hv => (wordBits _).symm (x ⟨(e,false),hv.symm⟩),
    fun e hv => (wordBits _).symm (x ⟨(e,true),hv.symm⟩)⟩,
   ⟨fun e hv => (wordBits _).symm (y ⟨e,Or.inl hv.symm⟩),
    fun e hv => (wordBits _).symm (y ⟨e,Or.inr hv.symm⟩)⟩)

/-- Physical packet lookup identifies the full tagged table address, not just the value
of that row. Distinct positions can hold equal or zero field constants. -/
theorem packetTables_row {A : Type*} (ids : TableEntry n b h K s → A) (D : ℕ)
    (u : Selector n K h) (v : Vertex (n+1)) (y x) :
    packetTables ids D u v y x = ids ⟨u,v,packetRow D b s u v y x⟩ := rfl

/-- The Boolean digits of a selected row can be read directly from the physical ends
and incident edges. This reindexing introduces no fresh per-vertex cable assignments. -/
theorem packetRow_bits (u : Selector n K h) (v : Vertex (n+1)) (y x)
    (k : RowBit u v b s) :
    rowBits u v b s (packetRow D b s u v y x) k =
      match k with
      | .inl (.inl ⟨e,j⟩) => x ⟨(e.val,false),e.property⟩ j
      | .inl (.inr ⟨e,j⟩) => x ⟨(e.val,true),e.property⟩ j
      | .inr (.inl ⟨e,j⟩) => y ⟨e.val,Or.inl e.property⟩ j
      | .inr (.inr ⟨e,j⟩) => y ⟨e.val,Or.inr e.property⟩ j := by
  cases k with
  | inl k | inr k =>
    cases k with
    | inl k | inr k =>
      first
      | exact congrFun ((wordBits _).apply_symm_apply (x ⟨(_,false),k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (x ⟨(_,true),k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (y ⟨k.1.val,Or.inl k.1.property⟩)) k.2
      | exact congrFun ((wordBits _).apply_symm_apply (y ⟨k.1.val,Or.inr k.1.property⟩)) k.2

/-- Fixed number of physical digits for the given selector and vertex. -/
noncomputable def rowWidth (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : ℕ :=
  Fintype.card (RowBit u v b s)

/-- The finite directory orders local digit positions once for all input lengths. -/
noncomputable def bitOrder (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    RowBit u v b s ≃ Fin (rowWidth u v b s) := Fintype.equivFin _

/-- Row-number correspondence used in the native table. -/
noncomputable def rowIndex (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    Row (b := b) (s := s) u v ≃ Fin (2^(rowWidth u v b s)) :=
  ((rowBits u v b s).trans ((bitOrder u v b s).arrowCongr (Equiv.refl _))).trans
    (wordBits _).symm

/-- List of actual incident bits for the most-significant-first indirect gather. -/
noncomputable def physicalDigits (u : Selector n K h) (v : Vertex (n+1))
    (r : Row (b := b) (s := s) u v) : List Bool :=
  (List.ofFn fun k => rowBits u v b s r ((bitOrder u v b s).symm k)).reverse

/-- Native accumulation of the physical digit list produces the exact finite table row. -/
theorem physicalDigits_index (u : Selector n K h) (v : Vertex (n+1))
    (r : Row (b := b) (s := s) u v) :
    DiagonalTallyGather.readDigits 0 (physicalDigits u v r) = (rowIndex u v b s r).val := by
  rw [physicalDigits,DiagonalTallyGather.readDigits_reverse]
  convert VPVNP.TapeWord.value_wordBits (rowIndex u v b s r) using 2
  unfold rowIndex VPVNP.BurstRAM.wordBits
  simp [Equiv.arrowCongr,Function.comp_def]

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketTable.lean
section

/-! # The fixed directory of all cube table positions

The input to the lookup has a fixed-width selector, a fixed-width vertex and the
padded digits of the selected local row. Padding uses literal zero. Consequently
one finite integer table suffices for all packets and every input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open DiagonalTallyGather VPVNP.BurstRAM VPVNP.TapeWord

variable {n b h K s : ℕ}

private theorem exists_width_bound {α : Type*} [Fintype α] (f : α → ℕ) : ∃ M, ∀ x, f x ≤ M :=
  ⟨Finset.univ.sup f,fun x => Finset.le_sup (f := f) (Finset.mem_univ x)⟩

private noncomputable def rowBound (n b h K s : ℕ) :
    {M : ℕ // ∀ (u : Selector n K h) (v : Vertex (n+1)), rowWidth u v b s ≤ M} :=
  let ex := exists_width_bound (fun z : Selector n K h × Vertex (n+1) => rowWidth z.1 z.2 b s)
  ⟨ex.choose,fun u v => ex.choose_spec (u,v)⟩

/-- Fixed width for any selected local row in this cube identity. -/
noncomputable def maximumWidth (n b h K s : ℕ) : ℕ := (rowBound n b h K s).val

theorem rowWidth_le (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    rowWidth u v b s ≤ maximumWidth n b h K s := (rowBound n b h K s).property u v

/-- Literal code bits in decreasing significance order, for a fixed finite set. -/
noncomputable def prefixDigits {α : Type*} [Fintype α] (order : α ≃ Fin (Fintype.card α))
    (a : α) : List Bool :=
  (wordBits (⟨(order a).val,(order a).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ :
    Word (Nat.clog 2 (Fintype.card α)))).reverse

/-- The bit count of every selector prefix is exactly the manuscript's §8 selector cost. -/
theorem selector_prefix_width (n K h : ℕ) :
    Nat.clog 2 (Fintype.card (Selector n K h)) =
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  simp [Selector,VPVNP.MotifWidths.selectorBits]

/-- All raw bits named by the native selected-ID lookup at this vertex. -/
noncomputable def lookupDigits
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) : List Bool :=
  prefixDigits sel e.1 ++ prefixDigits vertex e.2.1 ++
    List.replicate (maximumWidth n b h K s - rowWidth e.1 e.2.1 b s) false ++
      physicalDigits e.1 e.2.1 e.2.2

private theorem readDigits_shift (a : ℕ) (bs : List Bool) :
    readDigits a bs = a*2^bs.length+readDigits 0 bs := by
  induction bs generalizing a with
  | nil => simp [readDigits]
  | cons b bs ih =>
    change readDigits (a+a+b.toNat) bs = a*2^(bs.length+1)+readDigits (0+0+b.toNat) bs
    rw [ih,ih (0+0+b.toNat),pow_succ]; ring

private theorem readDigits_append (a : ℕ) (xs ys : List Bool) :
    readDigits a (xs++ys) = readDigits a xs*2^ys.length+readDigits 0 ys := by
  rw [readDigits,List.foldl_append]
  exact readDigits_shift _ _

private theorem readDigits_zeros (len : ℕ) : readDigits 0 (List.replicate len false) = 0 := by
  induction len with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,readDigits] using ih

private theorem readDigits_prefix {α : Type*} [Fintype α] (order : α ≃ Fin (Fintype.card α)) (a : α) :
    readDigits 0 (prefixDigits order a) = (order a).val := by
  rw [prefixDigits,readDigits_reverse,value_wordBits]

/-- Position in the finite directory indexed by selector, vertex and local row. -/
noncomputable def lookupIndex
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) : ℕ :=
  ((sel e.1).val*2^Nat.clog 2 (Fintype.card (Vertex (n+1))) + (vertex e.2.1).val) *
    2^maximumWidth n b h K s + (rowIndex e.1 e.2.1 b s e.2.2).val

/-- Native high-to-low accumulation of the actual argument bits gives the precise table address. -/
theorem lookupDigits_index
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) (e : TableEntry n b h K s) :
    readDigits 0 (lookupDigits sel vertex e) = lookupIndex sel vertex e := by
  have h := rowWidth_le e.1 e.2.1 b s
  have hl : (physicalDigits e.1 e.2.1 e.2.2).length = rowWidth e.1 e.2.1 b s := by
    simp [physicalDigits]
  rw [lookupDigits,readDigits_append,readDigits_append,readDigits_append,
    readDigits_prefix,readDigits_prefix,readDigits_zeros,physicalDigits_index,
    Nat.add_zero,List.length_replicate,hl,lookupIndex]
  rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel h]
  simp [prefixDigits]

private theorem split_digits {x y i j cap : ℕ} (hi : i < cap) (hj : j < cap)
    (he : x*cap+i = y*cap+j) : x = y ∧ i = j := by
  have hc : 0 < cap := Nat.zero_lt_of_lt hi
  have rem := congrArg (· % cap) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at rem
  exact ⟨Nat.eq_of_mul_eq_mul_right hc (Nat.add_right_cancel (rem ▸ he)),rem⟩

/-- Two distinct table positions never alias, even if the table assigns them equal
scalars or the supplied edge has width zero. -/
theorem lookupIndex_injective
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1)))) :
    Function.Injective (lookupIndex (b := b) (s := s) sel vertex) := by
  rintro ⟨u,v,x⟩ ⟨t,z,y⟩ he
  have width (u : Selector n K h) (v : Vertex (n+1)) (x : Row (b := b) (s := s) u v) :
      (rowIndex u v b s x).val < 2^maximumWidth n b h K s :=
    (rowIndex u v b s x).isLt.trans_le (Nat.pow_le_pow_right (by decide) (rowWidth_le u v b s))
  obtain ⟨hp,hr⟩ := split_digits (width u v x) (width t z y) he
  have vertexBound (v : Vertex (n+1)) :=
    (vertex v).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)
  obtain ⟨hu,hv⟩ := split_digits (vertexBound v) (vertexBound z) hp
  have eu : u = t := sel.injective (Fin.ext hu)
  have ev : v = z := vertex.injective (Fin.ext hv)
  subst t; subst z
  have er := (rowIndex u v b s).injective (Fin.ext hr)
  subst y; rfl

/-- A fixed table of small natural IDs for the physical cube identity. It depends on the
identity and the two finite orders, and can be shared by all dynamic packet instances. -/
noncomputable def idTable
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1))))
    (id : TableEntry n b h K s → ℕ) (k : ℕ) : ℕ := by
  classical
  exact if he : ∃ e, lookupIndex sel vertex e = k then id he.choose else 0

/-- Reading that table with the exact incident arguments retrieves their designated ID. -/
theorem idTable_lookup
    (sel : Selector n K h ≃ Fin (Fintype.card (Selector n K h)))
    (vertex : Vertex (n+1) ≃ Fin (Fintype.card (Vertex (n+1))))
    (id : TableEntry n b h K s → ℕ) (e : TableEntry n b h K s) :
    idTable sel vertex id (readDigits 0 (lookupDigits sel vertex e)) = id e := by
  classical
  let ex : ∃ q : TableEntry n b h K s, lookupIndex sel vertex q = lookupIndex sel vertex e := ⟨e,rfl⟩
  rw [lookupDigits_index,idTable,dite_eq_left ex]
  exact congrArg id (lookupIndex_injective sel vertex ex.choose_spec)

end Cube.Tally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketLookup.lean
section

/-! # Fixed native lookup of the selected cube gadget IDs

Each owned cube vertex has one descriptor giving the first and ending word of a vector
of bit addresses. The native gather reads the actual selector and vertex bits and the
actual incident arguments. Its resulting word is an index in the fixed cube ID table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyPacket

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM DiagonalTallyGather
open private digitsAt_of_refsAt from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

/-- Public two-word descriptor and the reached bit values for a selected packet vertex. -/
structure Request where
  /-- First address of the vector of bit references. -/
  start : ℕ
  /-- Actual addresses and bits in most-significant-first order. -/
  digits : List (ℕ × Bool)

/-- The complete raw argument code for one native lookup. -/
def Request.index (r : Request) : ℕ := readDigits 0 (r.digits.map Prod.snd)

/-- Load the bit address vector and initialize its accumulator. -/
def startLookup : Code := .block [.load 50 40, .binary .add 40 40 63, .load 52 40,
  .binary .add 40 40 63, .constant 55 0]

/-- Compute the physical table address and fetch its selected gadget ID. -/
def lookupWord : Code := .block [.binary .add 56 43 55,.load 55 56]

/-- Keep the read ID in the output bank for the subsequent sparse tally record. -/
def keepWord : Code := .block [.store 42 55,.binary .add 42 42 63]

/-- One selected table-position lookup for one vertex. -/
def body : Code := .block [startLookup,DiagonalTallyGather.gather,lookupWord,keepWord]

/-- Scan every public packet-vertex descriptor for this team. -/
def loop : Code := .whileLt 40 41 body

/-- Slots 45 through 47 give the descriptor base, vertex count and shared fixed table.
Slot 71 is a fresh bank for the selected ID words. -/
def setup : Code := .block [readFrame 40 60 61 45,readFrame 41 60 61 46,
  readFrame 43 60 61 47,readFrame 42 60 61 71,.binary .add 41 41 41,
  .binary .add 41 40 41,.constant 63 1]

/-- Entry before materializing the corresponding cube tally increments. -/
def packetLookup : Code := .seq setup loop

variable {w : ℕ}

/-- Values of the descriptor fields and the input addresses they reference. -/
def Request.resident (r : Request) (m : Memory w) (p : ℕ) : Prop :=
  (m p).val = r.start ∧ (m (p+1)).val = r.start+r.digits.length ∧
    DiagonalTallyMaterialize.digitRefsAt m r.start r.digits

/-- Loop registers for the input row interval, next output ID and shared fixed table. -/
def ready (s : Bank w) (p stop dst table : ℕ) : Prop :=
  (s 40).val = p ∧ (s 41).val = stop ∧ (s 42).val = dst ∧ (s 43).val = table ∧ (s 63).val = 1

/-- Each native row fetches a genuine value at the index computed from its reached
bits, at a cost of at most eight ticks per bit plus ten ticks for the row. -/
theorem body_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (r : Request) (p stop dst table : ℕ) (hs : ready s p stop dst table) (hr : r.resident m p)
    (hptr : p+2 < 2^w) (hout : dst+1 < 2^w) (haddr : table+r.index < 2^w) :
    ∃ es t, Runs pub mac body s m es t (Function.update m dst (m (table+r.index))) ∧
      traceCost es ≤ 10+8*r.digits.length ∧ ready t (p+2) stop (dst+1) table := by
  obtain ⟨h40,h41,h42,h43,h63⟩ := hs
  obtain ⟨head,stopDigits,hrefs⟩ := hr
  have ha : startLookup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [startLookup,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,h40,h63]; omega
  obtain ⟨a,t,ra,ca,ta⟩ := Code.runReadOnly startLookup pub mac m s ha
  have ht : ready t (p+2) stop dst table ∧ readings t 50 = r.start ∧
      readings t 52 = r.start+r.digits.length ∧ readings t 55 = 0 := by
    change (readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧
      readings t 63 = _) ∧ _
    rw [ta]
    simp [startLookup,Code.block,Code.evalNat,Function.update,addressOp,readings,
      h40,h41,h42,h43,h63,head,stopDigits]
  obtain ⟨b,u,rb,cb,_,u55,keep⟩ := gather_runs pub mac t m (r.digits.map Prod.snd)
    r.start 0 (r.start+r.digits.length) ht.2.1 ht.2.2.2 ht.2.2.1 ht.1.2.2.2.2 (by simp)
    (digitsAt_of_refsAt m _ _ hrefs) (show r.index < 2^w by omega)
  have hu : ready u (p+2) stop dst table := by
    simpa only [ready,keep 40 (by decide) (by decide) (by decide),
      keep 41 (by decide) (by decide) (by decide),keep 42 (by decide) (by decide) (by decide),
      keep 43 (by decide) (by decide) (by decide),keep 63 (by decide) (by decide) (by decide)] using ht.1
  obtain ⟨u40,u41,u42,u43,u63⟩ := hu
  change (u 55).val = r.index at u55
  have hlookup : lookupWord.safeReadOnly w (readings pub) (readings m) (readings u) := by
    simp [lookupWord,Code.block,Code.safeReadOnly,readings,addressOpFits,u43,u55,haddr]
  obtain ⟨c,y,rc,cc,tc⟩ := Code.runReadOnly lookupWord pub mac m u hlookup
  have hy : ready y (p+2) stop dst table ∧ readings y 55 = (m (table+r.index)).val := by
    change (readings y 40 = _ ∧ readings y 41 = _ ∧ readings y 42 = _ ∧ readings y 43 = _ ∧
      readings y 63 = _) ∧ _
    rw [tc]
    simp [lookupWord,Code.block,Code.evalNat,readings,addressOp,Function.update,u40,u41,u42,u43,u55,u63]
  obtain ⟨⟨y40,y41,y42,y43,y63⟩,y55⟩ := hy
  have ys : y 55 = m (table+r.index) := Fin.ext y55
  let e := effect false y m keepWord
  have rd := effect_runs pub mac false y m keepWord (by decide)
  change Runs pub mac keepWord y m e.trace e.bank e.mem at rd
  have me : e.mem = Function.update m dst (m (table+r.index)) := by
    change Function.update m (y 42).val (y 55) = _
    rw [y42,ys]
  rw [me] at rd
  have y42' : (y 42+y 63).val = dst+1 := by rw [Fin.val_add,y42,y63,Nat.mod_eq_of_lt hout]
  have endState : ready e.bank (p+2) stop (dst+1) table := by
    simp [ready,e,keepWord,Code.block,effect,Function.update,BinaryOp.eval,y40,y41,y42',y43,y63]
  refine ⟨_,_,ra.seq (rb.seq (rc.seq rd)),?_,endState⟩
  unfold traceCost
  simp only [VPVNP.RAMBuckets.cost_append]
  change traceCost a+(traceCost b+(traceCost c+traceCost e.trace)) ≤ _
  have c₁ : startLookup.slots = 5 := by decide
  have c₂ : lookupWord.slots = 2 := by decide
  have c₃ : traceCost e.trace = 2 := (DiagonalTallyRAM.ordinary_cost (by decide) rd).trans rfl
  simp only [List.length_map] at cb
  omega

end DiagonalTallyPacket

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyPacketBank.lean
section

/-! # Addressing the actual selector, antipodal ends and directed cube edges

Every packet has a fixed slot for its selector, a rectangle for the two kinds of
demand endpoints, and a rectangle for directed edges. Unused slots in the latter
are skipped by the lookup. Their contents are immaterial to the result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.MotifBase VPVNP.RAMSerialization

/-- Little-endian integer code of a cube corner's binary coordinate tuple. -/
def vertexOrder (a : ℕ) : Vertex a ≃ Fin (Fintype.card (Vertex a)) :=
  (finFunctionFinEquiv : (Fin a → Fin 2) ≃ Fin (2^a)).trans (finCongr (by simp [Vertex]))

/-- Consecutive directed edges at one corner, ordered by their direction. -/
def edgeOrder (a : ℕ) : Edge a ≃ Fin (Fintype.card (Edge a)) :=
  ((vertexOrder a).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by simp [Edge])))

/-- Consecutive source and destination endpoint slots at each antipodal pair. -/
def endOrder (n : ℕ) : Ends n ≃ Fin (Fintype.card (Ends n)) :=
  ((vertexOrder n).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (by simp [Ends])))

/-- Copy number followed by the radix edge code of the ordered sequence in the selector. -/
def selectorOrder (n K h : ℕ) : Selector n K h ≃ Fin (Fintype.card (Selector n K h)) :=
  let tuple := (Equiv.piCongrRight fun _ : Fin h => edgeOrder (n+1)).trans finFunctionFinEquiv
  ((Equiv.refl (Fin K)).prodCongr tuple).trans
    (finProdFinEquiv.trans (finCongr (by simp [Selector])))

theorem edgeOrder_val (a : ℕ) (e : Edge a) :
    (edgeOrder a e).val = e.2.val+a*(vertexOrder a e.1).val := rfl

theorem endOrder_val (n : ℕ) (e : Ends n) :
    (endOrder n e).val = e.2.toNat+2*(vertexOrder n e.1).val := by
  cases e with
  | mk v b => cases b <;> rfl

variable {n b h K s D : ℕ}

/-- Per-edge public reservation for every possible selected term. -/
theorem supplyWidth_le (u : Selector n K h) (e : Edge (n+1)) (s : ℕ) :
    payload (onEdge s) u.2 e ≤ h*s := by
  unfold payload
  calc
    _ ≤ ∑ _ : Fin h, s := Finset.sum_le_sum fun _ _ => by unfold onEdge; split <;> omega
    _ = _ := by simp

/-- Width of the single physical selector field. -/
def selectorWidth (n K h : ℕ) : ℕ := Nat.clog 2 (Fintype.card (Selector n K h))

/-- Relative word address of one bit in a local demand endpoint. -/
def demandOffset (n b h K : ℕ) (e : Ends n) (j : Fin (h*b)) : ℕ :=
  selectorWidth n K h+(endOrder n e).val*(h*b)+j.val

/-- First supply word after the entire demand rectangle. -/
def supplyBase (n b h K : ℕ) : ℕ := selectorWidth n K h+Fintype.card (Ends n)*(h*b)

/-- Relative word address of one actual supply digit. The reservation uses the
uniform bound, so another term's narrower edge does not change this base. -/
def supplyOffset (n b h K s : ℕ) (e : Edge (n+1)) (j : ℕ) : ℕ :=
  supplyBase n b h K+(edgeOrder (n+1) e).val*(h*s)+j

/-- Total fixed reservation for one whole packet's publicly addressable bits. -/
def bankWidth (n b h K s : ℕ) : ℕ := supplyBase n b h K+Fintype.card (Edge (n+1))*(h*s)

private theorem rectangle_lt {m k : ℕ} (i : Fin m) {j : ℕ} (hj : j < k) :
    i.val*k+j < m*k := by
  have ht := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at ht
  omega

/-- Endpoint words occupy the half-open interval between selector and supplies. -/
theorem demandOffset_range (e : Ends n) (j : Fin (h*b)) :
    selectorWidth n K h ≤ demandOffset n b h K e j ∧ demandOffset n b h K e j < supplyBase n b h K := by
  have hi := rectangle_lt (endOrder n e) j.isLt
  unfold demandOffset supplyBase; omega

/-- Every true supply edge bit lies inside the reserved packet region. -/
theorem supplyOffset_range (u : Selector n K h) (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) :
    supplyBase n b h K ≤ supplyOffset n b h K s e j.val ∧
      supplyOffset n b h K s e j.val < bankWidth n b h K s := by
  have hi := rectangle_lt (edgeOrder (n+1) e) (j.isLt.trans_le (supplyWidth_le u e s))
  unfold supplyOffset bankWidth; omega

private theorem rect_inj {m k : ℕ} {i i' : Fin m} {j j' : ℕ} (hj : j < k) (hj' : j' < k)
    (he : i.val*k+j = i'.val*k+j') : i = i' ∧ j = j' := by
  have h := congrArg (· % k) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] at h
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hj) (Nat.add_right_cancel (h ▸ he))),h⟩

/-- The physical endpoint ordinal is recoverable uniquely from its bit address. -/
theorem demandOffset_injective {e e' : Ends n} {j j' : Fin (h*b)}
    (he : demandOffset n b h K e j = demandOffset n b h K e' j') : e = e' ∧ j = j' := by
  unfold demandOffset at he
  have hx : (endOrder n e).val*(h*b)+j.val = (endOrder n e').val*(h*b)+j'.val := by omega
  obtain ⟨a,z⟩ := rect_inj j.isLt j'.isLt hx
  exact ⟨(endOrder n).injective a, Fin.ext z⟩

/-- The shared supply edge and its digit are recoverable from the reserved address. -/
theorem supplyOffset_injective {e e' : Edge (n+1)} {j j' : ℕ} (hj : j<h*s) (hj' : j'<h*s)
    (he : supplyOffset n b h K s e j = supplyOffset n b h K s e' j') : e=e' ∧ j=j' := by
  unfold supplyOffset at he
  have hx : (edgeOrder (n+1) e).val*(h*s)+j = (edgeOrder (n+1) e').val*(h*s)+j' := by omega
  obtain ⟨a,z⟩ := rect_inj hj hj' hx
  exact ⟨(edgeOrder _).injective a,z⟩

/-- A relative packet address for each row digit. Incident half-edges at the two
vertices of a supply read the same edge-bit location. -/
def rowOffset (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) : ℕ :=
  match k with
  | .inl (.inl ⟨e,j⟩) => demandOffset n b h K (e.val,false) j
  | .inl (.inr ⟨e,j⟩) => demandOffset n b h K (e.val,true) j
  | .inr (.inl ⟨e,j⟩) => supplyOffset n b h K s e.val j.val
  | .inr (.inr ⟨e,j⟩) => supplyOffset n b h K s e.val j.val

/-- All locally referenced row digits belong to the packet. -/
theorem rowOffset_lt (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) :
    rowOffset u v k < bankWidth n b h K s := by
  cases k with
  | inl x =>
    cases x with
    | inl x | inr x =>
      exact (demandOffset_range ..).2.trans_le (Nat.le_add_right _ _)
  | inr x =>
    cases x with
    | inl x | inr x => exact (supplyOffset_range u _ _).2

end Cube.Tally

end BorderVNP
end Computability
end OAI

end
