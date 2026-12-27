-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
import OAI.Computability.BorderVNP.CubeScatterTransmissionInventory
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.FragmentRows

-- OAI/Computability/BorderVNP/TransmissionAssignedPayload.lean
section

/-! # Assigning genuine data and shared bits to their scheduled unordered-pair ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Interpret an assigned row/bit family on the actual public unordered-pair list.
Only positions outside the pair's true demand are padded. -/
noncomputable def TableLayout.recordPayload {N : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (value : Fin l.count → ℕ → Bool) (u z : Fin N) (j : ℕ) : Bool :=
  let key := l.pairKey u.val z.val
  if h : j < l.pairWidth row l.count key then
    let p := (l.recordBitsEquiv row key).symm ⟨j,h⟩
    value p.val.1 p.val.2
  else false

/-- At every transmitted offset this lookup recovers the indicated row and bit,
independently of the ordering of the two endpoints. -/
theorem TableLayout.recordPayload_eq {N : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (value : Fin l.count → ℕ → Bool) (u z : Fin N) (ne : u ≠ z) (i : Fin l.count)
    (first : (row i).first = u.val) (second : (row i).second = z.val) (j : ℕ) (hj : j < (row i).width) :
    l.recordPayload row value (min u z) (max u z) (l.ordinal row i+j) = value i j := by
  let key := l.pairKey (min u z).val (max u z).val
  have hkey : l.pairKey (row i).first (row i).second = key := by
    dsimp [key,TableLayout.pairKey]
    rw [first,second]
    rcases le_total u z with h | h <;> simp [h]
  let p : l.RecordBit row key :=
    ⟨(i,j),fun h => ne (Fin.ext (first.symm.trans (h.trans second))),hkey,hj⟩
  have atKey : l.ordinal row i+j = (l.recordBitsEquiv row key p).val := rfl
  change (if h : l.ordinal row i+j < l.pairWidth row l.count key then
    value ((l.recordBitsEquiv row key).symm ⟨l.ordinal row i+j,h⟩).val.1
      ((l.recordBitsEquiv row key).symm ⟨l.ordinal row i+j,h⟩).val.2 else false) = value i j
  rw [atKey,dite_eq_left (l.recordBitsEquiv row key p).isLt,Equiv.symm_apply_apply]

end RoutingISA

namespace Routing

open private source_swap source_endpoint from OAI.Computability.BorderVNP.RoutingMessages

/-- Either endpoint of a checked transmission reads the assigned payload, since the
designated source reads it and the physical relay compares its two legs. -/
theorem Checks.hop_payload {N : ℕ} {h : 2 < N} {width : Fin N → Fin N → ℕ} {Header Pad : Type}
    {fixed : Block N} {header : Header} {high payload : Fin N → Fin N → ℕ → Bool}
    {m : Messages h width Header Pad} (checks : Checks h width fixed header high payload m)
    (u v : Fin N) (p : Hop h width u v) :
    m.hop u v p = payload (min u p.1) (max u p.1) p.2.val := by
  obtain ⟨_,_,source,relay,_⟩ := checks
  rcases source_endpoint high u p.1 p.2.val with here | other
  · exact source u v p here
  · have src := other.trans (source_swap high u p.1 p.2.val)
    have eq := source p.1 v (otherHop h width p) src
    rw [relay u v p]
    change m.hop p.1 v (otherHop h width p) = payload (min p.1 u) (max p.1 u) p.2.val at eq
    simpa only [min_comm p.1 u,max_comm p.1 u] using eq

end Routing

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Boolean forced by one raw data row before any exterior assignment is chosen.
The ordinary field is the programmed input. The extra field uses the independently
chosen substitute, including the inactive zero padding. -/
def Wiring.dataBit (guess : Fin (R+1) → ℕ → Bool) (row : Packing.Directory.Row) (j : ℕ) : Bool :=
  let u := Fin.ofNat (R+1) row.team
  let off := row.offset+j
  if row.field = 0 then
    if h : row.processor < r then ((G.program ++ List.ofFn (G.literal u ⟨row.processor,h⟩))[off]?).getD false else false
  else
    let x := row.processor*(G.program.length+t)+off
    if u.val=0 ∧ x<d then guess u x else false

/-- Every actual raw data source word is the corresponding Boolean value, both for
ordinary processor literals and for a prepared secondary pin. -/
theorem Wiring.read_dataBit (guess : Fin (R+1) → ℕ → Bool) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ib hb sb : ℕ) (m : Memory w)
    (input : (G.processorFields u pin ext ib hb sb).ContainsInput m)
    (substituted : SubstitutionAt (G.pinLayout u ib hb sb) (guess u) m)
    (row : Packing.Directory.Row) (team : row.team = u.val) (proc : row.processor < r)
    (j : ℕ) (offset : row.offset+j < G.program.length+t) :
    m (row.sourceBase (G.pinLayout u ib hb sb)+j) = Fin.ofNat _ (G.dataBit guess row j).toNat := by
  have caller : Fin.ofNat (R+1) row.team = u := Fin.ext (by rw [team,Fin.val_ofNat,Nat.mod_eq_of_lt u.isLt])
  let L := G.pinLayout u ib hb sb
  by_cases field : row.field=0
  · have read := input.literal (⟨row.processor,proc⟩ : Fin L.processors) (⟨row.offset+j,offset⟩ : Fin L.literal)
    rw [Packing.Directory.Row.sourceBase,ite_eq_left field,Nat.add_assoc]
    apply read.trans
    change Fin.ofNat (2^w) (((G.program ++ List.ofFn (G.literal u ⟨row.processor,proc⟩))[row.offset+j]?).getD false).toNat = _
    unfold Wiring.dataBit
    rw [caller,ite_eq_left field,dite_eq_left proc]
  · let x := row.processor*L.literal+(row.offset+j)
    have lim : x < L.count := (Nat.add_lt_add_left offset _).trans_le
      ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right (G.program.length+t) proc)
    have read := substituted x lim
    rw [Packing.Directory.Row.sourceBase,ite_eq_right field,Nat.add_assoc _ row.offset,Nat.add_assoc]
    change m (L.ibase+x) = _
    rw [read]
    simp only [Wiring.dataBit,ite_eq_right field,caller]
    change (if L.active x then Fin.ofNat _ (guess u x).toNat else 0) = Fin.ofNat _ (if L.active x then guess u x else false).toNat
    split <;> rfl

/-- The assigned value of a table row bit, independently of the exterior. Data rows
use their forced Boolean sources and each shared row uses the expansion assignment. -/
def Wiring.assignedRows (guess : Fin (R+1) → ℕ → Bool) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    {count : ℕ} (shared : Fin count → ℕ → Bool) (i : Fin count) (j : ℕ) : Bool :=
  if h : i.val < (D.directory pp lp).length then G.dataBit guess (D.directory pp lp)[i.val] j else shared i j

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterHopRecord.lean
section

/-! # Inverting a physical relay hop to its nonlocal source record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Routing

private theorem pairKey_eq_ends (tab : TableLayout) {a b c d : ℕ}
    (ha : a < tab.teams) (hb : b < tab.teams) (hc : c < tab.teams) (hd : d < tab.teams)
    (key : tab.pairKey a b = tab.pairKey c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  let x : Fin tab.teams × Fin tab.teams := (⟨min a b,(min_le_left ..).trans_lt ha⟩,⟨max a b,max_lt ha hb⟩)
  let y : Fin tab.teams × Fin tab.teams := (⟨min c d,(min_le_left ..).trans_lt hc⟩,⟨max c d,max_lt hc hd⟩)
  have eqn : finProdFinEquiv x = finProdFinEquiv y := by
    apply Fin.ext
    change max a b+tab.teams*min a b = max c d+tab.teams*min c d
    simpa only [TableLayout.pairKey,Nat.add_comm,Nat.mul_comm] using key
  have same := finProdFinEquiv.injective eqn
  have lo : min a b = min c d := congrArg (fun z : Fin tab.teams × Fin tab.teams => z.1.val) same
  have hi : max a b = max c d := congrArg (fun z : Fin tab.teams × Fin tab.teams => z.2.val) same
  omega

/-- Every hop recovers its actual descriptor, its interior bit offset, both endpoints
up to orientation and its assigned data bit from the packed unordered list. -/
theorem TableLayout.hop_record {w N : ℕ} {hR : 2 < N} {width : Fin N → Fin N → ℕ} {u v : Fin N}
    (tab : TableLayout) (row : ℕ → TableRow) (fit : tab.RowsFit w row) (teams : N = tab.teams)
    (widthEq : width = Transmission.tableWidth tab row teams) (value : Fin tab.count → ℕ → Bool)
    (p : Hop hR width u v) :
    ∃ (i : Fin tab.count) (j : ℕ), j < (row i).width ∧ tab.ordinal row i+j = p.2.val ∧
      (((row i).first = u.val ∧ (row i).second = p.1.val) ∨
        ((row i).first = p.1.val ∧ (row i).second = u.val)) ∧
      tab.recordPayload row value (min u p.1) (max u p.1) p.2.val = value i j := by
  have hp : p.2.val ∈ pairBits hR u p.1 v (demand width u p.1) := p.2.property
  have ne : u ≠ p.1 := by
    rintro he
    simp only [pairBits,dite_eq_right (not_ne_iff.mpr he),Finset.notMem_empty] at hp
  simp only [pairBits,dite_eq_left ne] at hp
  have bound : p.2.val < demand width u p.1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  simp only [demand,ite_eq_right ne,widthEq] at bound
  let key := tab.pairKey u.val p.1.val
  have hq : p.2.val < tab.pairWidth row tab.count key := bound
  let e := tab.recordBitsEquiv row key
  let x := e.symm ⟨p.2.val,hq⟩
  obtain ⟨_,hk,inside⟩ := x.property
  have ordinal : tab.ordinal row x.val.1+x.val.2 = p.2.val := congrArg Fin.val (e.apply_symm_apply _)
  obtain ⟨_,first,second⟩ := fit.labels x.val.1 x.val.1.isLt
  have ends := pairKey_eq_ends tab first second (teams ▸ u.isLt) (teams ▸ p.1.isLt) hk
  refine ⟨x.val.1,x.val.2,inside,ordinal,ends,?_⟩
  rw [← ordinal]
  rcases ends with h | h
  · exact tab.recordPayload_eq row value u p.1 ne _ h.1 h.2 _ inside
  · simpa only [min_comm p.1 u,max_comm p.1 u] using
      tab.recordPayload_eq row value p.1 u ne.symm _ h.1 h.2 _ inside

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionAssigned.lean
section

/-! # Reading an assigned cube payload back from the physical transmission

A prescribed strict-row word is scattered into the compact triangular
descriptor table. The chronological local guesses and the assigned exterior
supply complementary positions. Consequently the native pair-bank reads
recover that prescribed word on every row. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open private shared_info from OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Compact native table index of a strict physical symbol pair. -/
def sharedIndex (g : SharedRows.Layout) (p : Symbols q) := g.rowIndex p.val.1 p.val.2

private theorem sharedIndex_injective (g : SharedRows.Layout) : Function.Injective (sharedIndex (q := q) g) := by
  intro p v eq
  have h := g.rowIndex_inj p.property v.property eq
  exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- The bit assignment for the compact shared records, extended by zero off the
actual rows and beyond the length of the provided word. -/
noncomputable def assignedShared (g : SharedRows.Layout) (raw : Symbols q → List Bool) : ℕ → ℕ → Bool :=
  Function.extend (sharedIndex g) (fun p j => ((raw p)[j]?).getD false) (fun _ _ => false)

/-- Each prescribed digit belongs to exactly one shared row of the native table. -/
theorem assignedShared_at (g : SharedRows.Layout) (raw : Symbols q → List Bool)
    (p : Symbols q) (j : ℕ) (inside : j < (raw p).length) :
    assignedShared g raw (sharedIndex g p) j = (raw p)[j] := by
  rw [assignedShared,(sharedIndex_injective g).extend_apply,List.getElem?_eq_getElem inside]
  rfl

private theorem receivedWord_at (m : Memory w) (base width j : ℕ) (hj : j < (receivedWord m base width).length) :
    (receivedWord m base width)[j] = decide ((m (base+j)).val = 1) := by
  simp only [receivedWord,List.getElem_ofFn]

/-- Replaying a prescribed complete chronological stream determines each
co-located bit at its actual table position. -/
private theorem TeamHistory.local_bit_of_choices (h : TeamHistory w) (bit : ℕ → ℕ → Bool)
    (stream : h.history.val.1.flatMap TeamRAM.Event.choices = tableChoiceBits h.rows h.team bit h.count)
    {i j : ℕ} (hi : i < h.count) (mode : (h.rows i).selected h.team = some (some .sharedHere))
    (hj : j < (h.rows i).width.val) : h.bits i j = bit i j := by
  have round : tableChoiceBits h.rows h.team h.bits h.count = List.ofFn h.word.val :=
    tableChoiceBits_decodeChoices h.rows h.team (List.ofFn h.word.val) (by simp)
  exact (tableChoiceBits_eq_iff_slot_eq h.rows h.team h.bits bit h.count).mp
    (round.trans (h.stream.symm.trans stream)) i hi mode j hj

/-- On the exterior assigned to these very data and shared words, the actual
forward pair-bank readback recovers all prescribed words. Co-located pairs use
the true native event stream, and remote pairs use the routed physical hop.
The criterion applies before any private scatter reads these buffers. -/
theorem SharedWriters.received_assigned (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    (dataCount : (D.directory pp lp).length = g.dataCount)
    (guess : Fin (R+1) → ℕ → Bool) {fixed : Block (R+1)} {header : Fin L.header → Bool}
    {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (f.table.recordPayload f.row
      (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val))) (L.exteriorEquiv ext))
    (streams : ∀ u, (H u).history.val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count) :
    f.receivedRows g group = raw := by
  funext p
  let u := group p.val.1
  let z := group p.val.2
  let a := p.val.1.val
  let b := p.val.2.val
  let i := sharedIndex g p
  have ab : a < b := p.property
  have bg : b < g.groups := frame.groups ▸ p.val.2.isLt
  have idx : i < f.table.count := writer.count ▸ g.index_lt ab bg
  obtain ⟨first,second,len,_,_⟩ := writer.declaredRows frame p
  apply List.ext_getElem (len.trans (lengths p).symm)
  intro j hj hraw
  have inside : j < (f.row i).width := by simpa only [ReturnedDelivery.receivedRows,receivedWord_length,i,sharedIndex] using hj
  apply (receivedWord_at (H u).history.val.2.2 (g.view a b) (f.row i).width j hj).trans
  have chosen := assignedShared_at g raw p j hraw
  by_cases eq : u = z
  · have ends : (f.row i).second = u.val := second.trans (congrArg Fin.val eq.symm)
    have digit := writer.local_digit u ab bg first ends inside
    obtain ⟨tag,ha,hb,hw,_,_⟩ := shared_info f g u (writer.emitted u) (writer.fitted u) writer.records writer.count ab bg
    let row := (H u).rows i
    have team : (H u).team = row.teamA := Fin.ext ((f.bank u).team.trans (ha.trans first).symm)
    have same : row.teamA = row.teamB := Fin.ext ((ha.trans first).trans (hb.trans ends).symm)
    have mode : row.selected (H u).team = some (some .sharedHere) := by
      change row.kind = 0 at tag
      rw [team]
      simp [Range.selected,Range.bank,decision,Decision.role,tag,same]
    exact digit.trans ((TeamHistory.local_bit_of_choices (H u) _ (streams u) ((f.fullCount u).symm ▸ idx) mode
      (hw.symm ▸ inside)).trans chosen)
  · obtain ⟨p',other,ordinal,digit⟩ := writer.remote_digit u z eq ab bg first second inside
    let pay := f.table.recordPayload (N := R+1) f.row
      (G.assignedRows guess D pp lp (fun k => assignedShared g raw k.val))
    have rowVal := (congrArg (fun k => pay (min u p'.1) (max u p'.1) k) ordinal).trans
      ((congrArg (fun peer => pay (min u peer) (max u peer) (f.table.ordinal f.row i+j)) other).trans
        (f.table.recordPayload_eq f.row _ u z eq ⟨i,idx⟩ first second j inside))
    have assigned := (checks.hop_payload u _ p').trans rowVal
    have shared : ¬i < (D.directory pp lp).length := by
      rw [dataCount]
      dsimp only [i,sharedIndex,SharedRows.Layout.rowIndex]
      omega
    change _ = G.assignedRows guess D pp lp (fun k => assignedShared g raw k.val) ⟨i,idx⟩ j at assigned
    rw [Wiring.assignedRows,dite_eq_right shared] at assigned
    exact digit.trans (assigned.trans chosen)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionLocalTape.lean
section

/-! # Reconstructing the entire actual local transmission tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open private index_covered from OAI.Computability.BorderVNP.CubeHostScatterCoupling


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

private theorem sharedHere_fields {r : Range w} {self : Word w} (mode : r.selected self = some (some .sharedHere)) :
    r.kind = 0 ∧ self = r.teamA ∧ r.teamA = r.teamB := by
  by_cases tag : r.kind = 0 <;> by_cases data : r.kind = 1 <;>
    by_cases left : self = r.teamA <;> by_cases same : r.teamA = r.teamB <;> by_cases right : self = r.teamB <;>
    simp_all [Range.selected,Range.bank,decision,Decision.role]

/-- All actual local transmission choices are exactly the co-owned slots of
the returned row words. Neither a remote bit nor any literal or substituted
data bit can insert an additional chronological guess. -/
theorem SharedWriters.recovered_local_tape (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (dataCount : (D.directory pp lp).length = g.dataCount)
    (u : Fin (R+1)) :
    (H u).history.val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g (f.receivedRows g group)) (H u).count := by
  have round : tableChoiceBits (H u).rows (H u).team (H u).bits (H u).count = List.ofFn (H u).word.val :=
    tableChoiceBits_decodeChoices (H u).rows (H u).team (List.ofFn (H u).word.val) (by simp)
  apply ((H u).stream.trans round.symm).trans
  apply (tableChoiceBits_eq_iff_slot_eq ..).mpr
  intro i hi mode j hj
  obtain ⟨tag,self,same⟩ := sharedHere_fields mode
  have shared : g.dataCount ≤ i := by
    by_contra! data
    have one := (f.placed u).columns.kind ⟨i,dataCount.symm ▸ data⟩
    have eq := congrArg Fin.val (one.symm.trans tag)
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow f.word.ne' (by decide : 1<2))] at eq
    omega
  have reach : i < f.table.count := (f.fullCount u) ▸ hi
  obtain ⟨y,hy,x,hxy,index⟩ := index_covered g shared (writer.count ▸ reach)
  let sym : Symbols q := ⟨(⟨x,frame.groups ▸ hxy.trans hy⟩,⟨y,frame.groups ▸ hy⟩),hxy⟩
  obtain ⟨_,ha,hb,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) reach
  rw [← f.ranges u] at ha hb width
  have first : (f.row i).first = u.val := ha.symm.trans ((congrArg Fin.val self).symm.trans (f.bank u).team)
  have second : (f.row i).second = u.val := hb.symm.trans ((congrArg Fin.val same).symm.trans (ha.trans first))
  have inside : j < (f.row i).width := hj.trans_eq width
  have idx : i = sharedIndex g sym := index
  rw [idx] at first second inside ⊢
  have digit := writer.local_digit u hxy hy first second inside
  have ueq : group sym.val.1 = u := Fin.ext ((writer.declaredRows frame sym).1.symm.trans first)
  have len : j < (f.receivedRows g group sym).length := by
    simpa only [ReturnedDelivery.receivedRows,receivedWord_length,sharedIndex] using inside
  rw [assignedShared_at _ _ _ _ len]
  have read := receivedWord_at (H (group sym.val.1)).history.val.2.2 (g.view x y) (f.row (sharedIndex g sym)).width j len
  exact digit.symm.trans ((congrArg (fun t => decide (((H t).history.val.2.2 (g.view x y+j)).val=1)) ueq.symm).trans read.symm)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterCoownedTape.lean
section

/-! # The local transmission tape determined by the four public descriptor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing


/-- List the assigned bits of each shared row whose two endpoints are the current team,
in native row order and then in increasing offset order. -/
def coownedStream {N : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (u : Fin N)
    (bits : ℕ → ℕ → Bool) : List Bool :=
  (List.range tab.count).flatMap fun i =>
    if (row i).kind=0 ∧ (row i).first=u.val ∧ (row i).second=u.val then
      List.ofFn (fun j : Fin (row i).width => bits i j.val)
    else []

private theorem sharedHere_iff {w : ℕ} (r : Range w) (self : Word w) :
    r.selected self = some (some .sharedHere) ↔ r.kind = 0 ∧ self = r.teamA ∧ r.teamA = r.teamB := by
  refine ⟨sharedHere_fields,?_⟩
  rintro ⟨tag,localTeam,same⟩
  simp [Range.selected,Range.bank,decision,Decision.role,tag,localTeam,same]

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- In any returned delivery, the complete local word for an assignment agrees with the
layout-defined stream. It depends only on the public record columns and the assigned bits. -/
theorem ReturnedDelivery.tableChoiceBits_eq_coownedStream
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (u : Fin (R+1)) (bits : ℕ → ℕ → Bool) :
    tableChoiceBits (H u).rows (H u).team bits (H u).count = coownedStream f.table f.row u bits := by
  let take (i : ℕ) := if (f.row i).kind=0 ∧ (f.row i).first=u.val ∧ (f.row i).second=u.val then
      List.ofFn (fun j : Fin (f.row i).width => bits i j.val) else []
  have atRow (i : ℕ) (hi : i < f.table.count) : ((H u).rows i).choiceBits (H u).team (bits i) = take i := by
    obtain ⟨tag,first,second,len,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) hi
    rw [← f.ranges u] at tag first second len
    have here := (f.bank u).team
    have sel : ((H u).rows i).selected (H u).team = some (some .sharedHere) ↔
        (f.row i).kind = 0 ∧ (f.row i).first = u.val ∧ (f.row i).second = u.val := by
      rw [sharedHere_iff]
      simp only [Fin.ext_iff,Fin.val_zero,tag,here,first,second]
      omega
    by_cases localPair : (f.row i).kind=0 ∧ (f.row i).first=u.val ∧ (f.row i).second=u.val
    · simp only [Range.choiceBits,sel.mpr localPair,ite_true,take,localPair]
      exact congrArg (fun z => List.ofFn (fun j : Fin z => bits i j.val)) len
    · simp only [Range.choiceBits,sel.not.mpr localPair,ite_false,take,localPair]
  have earlier (k : ℕ) (hk : k ≤ f.table.count) :
      tableChoiceBits (H u).rows (H u).team bits k = (List.range k).flatMap take := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tableChoiceBits,List.range_succ,List.flatMap_append,ih (by omega),atRow k hk]
      simp
  rw [f.fullCount]
  exact earlier _ le_rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFreeReceived.lean
section

/-! # Used grouped inputs in the returning transmission memories

The directory supplies a cell and base for each original team and tile.
Reading that cell's final physical memory at the selected lane recovers
the programmed literal or the chosen substituted index of the route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "D" => freeDirectory R r (G.program.length+t) link V g entries desc
local notation "Delivery" => ReturnedDelivery G inputPin ext wire D pp lp owner origin stride H PL

/-- The grouped input read from the actual receiver of this original team's
tile. Its base slot is the location populated by the live directory. -/
def receivedWord (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)
    (H : Fin (R+1) → TeamHistory w) (a : FreeBlock R V) (j : Fin g) : Word w :=
  let dst := lp (a.1.val*V+a.2.val)
  (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+j.val)

/-- Grouped Boolean ports as observed in the returned consumer memories.
Only the genuine literal and pin coordinates have prescribed contents. -/
def receivedBank (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)
    (H : Fin (R+1) → TeamHistory w) : Ports (fun _ : FreeBlock R V => g) :=
  fun a j => decide ((receivedWord lp owner origin stride H a j).val = 1)

private theorem word_at_field (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin (G.program.length+t)) :
    let a := freeLane hg room (fromField u p f j)
    let x := freeFieldOrdinal p f j R link
    let dst := lp (u.val*V+x/g)
    receivedWord lp owner origin stride H a.1 a.2 =
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g) := by
  obtain ⟨hu,hs,hl⟩ := freeLane_field hg room u p f j
  dsimp only
  unfold receivedWord
  rw [hu,hs,hl]

private theorem substitute_word (i : Fin pins → Bool) (u : Fin (R+1)) (x : ℕ) :
    (if (PL u).active x then Fin.ofNat (2^w) (extendGuess i x).toNat else 0) =
      Fin.ofNat _ (liveBit u i x).toNat := by
  by_cases h : u = 0
  · subst u
    by_cases hx : x < pins <;> simp [Layout.active,Wiring.pinLayout,extendGuess,liveBit,hx]
  · have hu : u.val ≠ 0 := fun hu => h (Fin.ext hu)
    simp [Layout.active,Wiring.pinLayout,hu,h,liveBit]

/-- A returning native route delivers every used group coordinate, in the
actual machine-word encoding, for both programmed literals and prepared
substitution bits. The external live pin of the calling team may differ
from the index being substituted into the parse family. -/
theorem received_free_word (delivery : Delivery) (hg : 0 < g)
    (room : r*(2*(G.program.length+t)+R*link) ≤ V*g) (i : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess i) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedWord lp owner origin stride H a.1 a.2 = Fin.ofNat _ (freeBits G i z).toNat := by
  rcases z with ⟨u,p,j | j⟩
  · let observe (x : ℕ) : Word w :=
      let dst := lp (u.val*V+x/g)
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g)
    have obs := word_at_field (lp := lp) (H := H) (owner := owner) (origin := origin)
      (stride := stride) hg room u p 0 j
    have pos : freeFieldOrdinal p 0 j R link = p.val*(D).stride+j.val := by
      simp [freeFieldOrdinal,freeDirectory,Packing.Directory.Layout.stride]
    have result := delivery.live_literal hg (by change 0 < 2; decide) u u rfl p j
    exact (obs.trans (congrArg observe pos)).trans (result.trans (by
      change TeamTapeInputEmit.headerWord w (G.program ++ List.ofFn (G.literal u p)) j.val = _
      simp [TeamTapeInputEmit.headerWord,freeBits]))
  · let observe (x : ℕ) : Word w :=
      let dst := lp (u.val*V+x/g)
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g)
    have obs := word_at_field (lp := lp) (H := H) (owner := owner) (origin := origin)
      (stride := stride) hg room u p 1 j
    have pos : freeFieldOrdinal p 1 j R link =
        p.val*(D).stride+((D).literal+((D).teams-1)*(D).link)+j.val := by
      simp [freeFieldOrdinal,freeDirectory,Packing.Directory.Layout.stride]
    have result := delivery.live_substitute hg (by change 1 < 2; decide) u u rfl p j (extendGuess i) (subst u)
    have field : (finProdFinEquiv (p,j)).val = p.val*(D).literal+j.val := by
      change j.val+(G.program.length+t)*p.val = p.val*(G.program.length+t)+j.val
      ac_rfl
    refine (obs.trans (congrArg observe pos)).trans (result.trans ?_)
    simp only [freeBits,field]
    exact substitute_word (G := G) (ib := ib) (hb := hb) (sb := sb) i u _

/-- Reading a genuine used lane as a Boolean recovers the original raw
substitution, including inputs outside the residue box. -/
theorem received_raw_bank (delivery : Delivery) (hg : 0 < g)
    (room : r*(2*(G.program.length+t)+R*link) ≤ V*g) (bits : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G bits z := by
  have read := received_free_word delivery hg room bits subst z
  change decide ((receivedWord lp owner origin stride H (freeLane hg room z).1 (freeLane hg room z).2).val = 1) = _
  rw [read]
  have lim : 1 < 2^w := Nat.one_lt_pow delivery.word.ne' (by decide)
  cases freeBits G bits z <;> simp [Nat.mod_eq_of_lt lim]

/-- The free-bank premise of the numbered tensor expansion follows from the
native transmission memories for any successfully decoded canonical pin. -/
theorem received_free_bank {I : Type*} (codec : PinCodec I pins) (delivery : Delivery)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    {bits : Fin pins → Bool} {i : I} (decoded : codec.decode bits = some i)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G (codec.encode i) z := by
  rw [← (codec.decode_eq_some bits i).mp decoded]
  exact received_raw_bank delivery hg room bits subst z

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFreePreparation.lean
section

/-! # Recovering the one substituted index across all native team routes

The first team supplies the substitution choices. Every other team's
returned setup clamps its whole second field. The protected input range
survives geometry, directory compilation, data and pair writers, and
the native scheduler before being sent to its final grouped locations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM
open scoped Classical

variable {R r t pins link inner n w : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

/-- Every actual returning family of pin initializers has one common
substitution, read from the lead team's true private choices. -/
theorem returned_substitution (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (m : Fin (R+1) → Memory w)
    (s : Fin (R+1) → Bank w)
    (frame : ∀ u, Pins.Frame (PL u) (readings (pub u)) (readings (m u)))
    (frameFit : ∀ u, (pub u 0).val+24 < 2^w)
    (strideFit : ∀ u, (PL u).stride < 2^w) (countFit : ∀ u, (PL u).count < 2^w)
    (indexFit : pins ≤ r*(G.program.length+t)) (fits : ∀ u, LoopFits w (PL u))
    (separated : ∀ u, Separated (PL u)) (z : ∀ u, Pins.Return (pub u) (mac u) (s u) (m u)) :
    ∃ bits : Fin pins → Bool, (z 0).val.1.flatMap TeamRAM.Event.choices = List.ofFn bits ∧
      ∀ u, SubstitutionAt (PL u) (extendGuess bits) (z u).val.2.2 := by
  choose chosen choices image using fun u => substitution_of_return (PL u) (pub u) (mac u) (m u)
    (s u) (frame u) (frameFit u) (Nat.succ_pos _) (strideFit u) (countFit u) indexFit
    (fits u) (separated u) (z u) (z u).val.2.2 (fun _ _ => rfl)
  refine ⟨chosen 0,choices 0,?_⟩
  intro u
  by_cases hu : u = 0
  · subst u
    exact image 0
  · intro x hx
    have ha : ¬ (PL u).active x := fun ha => hu (Fin.ext ha.1)
    simpa only [ite_eq_right ha] using image u x hx

/-- Compiling the seven-word delivery directory protects the frozen index
strictly above the frame count and below the first emitted raw row. -/
theorem substitution_directory {P : Pins.Layout} {guess : ℕ → Bool} {m : Memory w}
    (h : SubstitutionAt P guess m) (frame base : ℕ) (rows : List Packing.Directory.Row)
    (low : frame+9 < P.ibase) (high : P.ibase+P.count ≤ base) :
    SubstitutionAt P guess (Packing.Directory.ISA.publish m frame base rows) := by
  intro x hx
  have start : P.ibase+x < base := by omega
  rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : P.ibase+x ≠ frame+9)]
  rw [Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl start)]
  exact h x hx

/-- The physical geometry interpreter also leaves the entire frozen pin
array in place when its allocated scratch starts above the pin frame. -/
theorem substitution_geometry {P : Pins.Layout} {guess : ℕ → Bool} {m after : Memory w}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s final : Bank w}
    {fresh dest clock o : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (h : SubstitutionAt P guess m)
    (run : PackedHistoryCircuit.GeometryReturn pub mac s m fresh dest clock out trace final after)
    (upper : P.ibase+P.count ≤ fresh) : SubstitutionAt P guess after := by
  intro x hx
  rw [run.preserved _ (by omega)]
  exact h x hx

/-- Rewriting the private original-site placement changes only the slot
columns and per-cell counters. Frozen pins below both arrays survive. -/
theorem substitution_privatePlacement {P : Pins.Layout} {guess : ℕ → Bool} {m after : Memory w}
    (h : SubstitutionAt P guess m) (l : PrivatePlacement.Layout) {j : ℕ}
    (image : l.Image (readings m) j (readings after))
    (raw : P.ibase+P.count ≤ l.raw) (scratch : P.ibase+P.count ≤ l.scratch) :
    SubstitutionAt P guess after := by
  intro x hx
  apply Fin.ext
  have keep := image.outside (P.ibase+x) (fun k _ => by omega) (Or.inl (by omega))
  exact keep.trans (congrArg Fin.val (h x hx))

variable {G ib hb sb}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {V g entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w}
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc
local notation "Delivery" => ReturnedDelivery G inputPin ext wire dir pp lp owner origin stride H PL

/-- Actual shared-table emission and the scheduler image in the received
histories transport the frozen index to the memories used by the senders.
No byte equality at the receiving cell enters the numbered row formula. -/
theorem delivered_after_writers {I : Type*} (codec : PinCodec I pins) (delivery : Delivery)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    {bits : Fin pins → Bool} {i : I} (decoded : codec.decode bits = some i)
    (m : Fin (R+1) → Memory w) (sub : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (m u))
    (emit : Fin (R+1) → DataWriter.Layout) (group : Fin (R+1) → Cube.SharedRows.Layout)
    (pub : Fin (R+1) → Arg → Word w)
    (shared : ∀ u, (group u).Emitted (readings (DataWriter.publish (emit u) (pub u) (m u))) (delivery.before u))
    (frame : ∀ u, (group u).frame = (pub u 0).val) (records : ∀ u, (group u).records = (emit u).output)
    (ordered : delivery.table.Ordered) (output : ∀ u, delivery.table.records = (emit u).output)
    (low : ∀ u, (pub u 0).val+13 < ib u) (high : ∀ u, ib u+(PL u).count ≤ (emit u).output)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G (codec.encode i) z := by
  apply received_free_bank codec delivery hg room decoded _ z
  intro u
  exact (sub u).through_writers (emit u) (pub u) (shared u) (frame u) (records u)
    (delivery.image u) ordered (output u) (low u) (high u)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFreeCanonical.lean
section

/-! # The actual received free arguments on a fully assigned sewn path

A signed evaluation can use the same named input bank on every history
of a given raw substitution. The bijection leaves all assigned bits
in place and preserves the original cell factors and selected powers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM BorderVNP.Cube
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- History-independent Boolean input, with zero on unused grouped lanes. -/
noncomputable def canonicalBank (bits : Fin pins → Bool) : Ports (fun _ : FreeBlock R V => g) :=
  fillFree hg room (freeBits G bits) fun _ => false

/-- The bank used in the numbered row reads the true literal and the raw
substitution at every live input lane. -/
theorem canonical_read (bits : Fin pins → Bool) (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    canonicalBank (G := G) hg room bits a.1 a.2 = freeBits G bits z :=
  fillFree_read hg room (freeBits G bits) (fun _ => false) z

variable {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    (delivery : ReturnedDelivery G inputPin ext wire (freeDirectory R r (G.program.length+t) link V g entries desc)
      pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u)))
    (bits : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (extendGuess bits) (H u).initial)

local notation "actual" => receivedBank (V := V) (g := g) lp owner origin stride H
local notation "fixedBank" => canonicalBank (G := G) hg room bits

include delivery subst in
/-- Every participating receiver buffer agrees with the fixed named input
bank on the coordinates used by the compressed box tables. -/
theorem received_used (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    actual a.1 a.2 = fixedBank a.1 a.2 :=
  (received_raw_bank delivery hg room bits subst z).trans (canonical_read hg room bits z).symm

variable {D B cn cd b ht K s : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {N : Network D P (fun _ => 1)} {physical : PublicPort R r (G.program.length+t) link ≃ P}
    (hosts : BlockHosts N physical g) (t0 : Tracked Team Param Gadget B N)
    (packet : PacketPlacement (D := D) (P := FreeBlock R V) (bits := fun _ => g) Team cn cd b ht K
      (hosts.bundle.freeGroups hosts.groupOwner))
    (pos : TableEntry cn b ht K s → Gadget)

/-- Each passing assignment on the actual local memories contributes one
assignment on the same dense history and canonical substituted inputs. -/
noncomputable def receivedPassingEquiv :
    packet.Passing (hosts.grouped hg room t0) actual pos ≃ packet.Passing (hosts.grouped hg room t0) fixedBank pos :=
  groupedPassingEquiv (N := hosts.bundle.layout) _ (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tracked t0) actual fixedBank
    (received_used hg room delivery bits subst) packet pos

/-- The canonical assignment records the very same unary bits and all
the same local scalar multiplicities as the actual receiver assignment. -/
theorem receivedPassing_tally (a : packet.Passing (hosts.grouped hg room t0) actual pos) :
    packet.tally (hosts.grouped hg room t0) fixedBank pos
        (receivedPassingEquiv hg room delivery bits subst hosts t0 packet pos a) =
      packet.tally (hosts.grouped hg room t0) actual pos a :=
  grouped_passing_tally (N := hosts.bundle.layout) _ (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tracked t0) actual fixedBank
    (received_used hg room delivery bits subst) packet pos a

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFreeCell.lean
section

/-! # Cell-local argument addresses for the delivered grouped free bank

The sparse geometry emitter gives each real grouped port its current
cell and supplied offset. The subsequent private placement pass keeps
these live rows. Therefore the fine box's ordinary cell-macro port
lookup reads precisely that receiver address for every private choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs RoutingISA RoutingISA.Transmission
open VPVNP.BurstRAM
open scoped Classical

variable {D R V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- Actual live argument offsets in the compact per-cell supplied block. -/
def LivePlacement (lp : ℕ → ℕ × ℕ) : Prop := ∀ a : FreeBlock R V,
  let c := cell (N.attach a)
  lp (a.1.val*V+a.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
    (suppliedWidth N cell c) (.inr ⟨a,rfl⟩))

variable {s d k w J : ℕ} (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    {σ : Type} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- The emitted live offsets and their physical owners still agree with the
same sewn network after the genuine private-placement pass. -/
theorem live_placement_of_image (net : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (old : Fin J → N.Site) (head origin desc gap : ℕ) (before after : ℕ → ℕ)
    (image : Image F (siteID ∘ old) (portID ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J after) :
    LivePlacement N cell edgeID portID (Directory.ISA.placement after (bases origin m C J).livePairs) := by
  let base := (bases origin m C J).livePairs
  let l := privateLayout head origin m C J desc gap
  have keep (addr : ℕ) (ha : base ≤ addr) : after addr = before addr := by
    apply run.outside
    · intro j hj
      dsimp only [base,bases] at ha
      dsimp only [privateLayout,bases]
      omega
    · right
      dsimp only [base,bases] at ha
      dsimp only [PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied,privateLayout,bases]
      omega
  intro a
  let z := a.1.val*V+a.2.val
  have hpos : (finProdFinEquiv a).val = z := by
    dsimp [z,finProdFinEquiv]
    ac_rfl
  have h := (image.placed N cell aux siteID edgeID portID F net code fit old finProdFinEquiv.symm origin before).2.2.2
    (finProdFinEquiv a)
  let result (p : FreeBlock R V) := ((cell (N.attach p)).val,CellSlabs.start
    (suppliedRow N cell (cell (N.attach p)) edgeID portID) (suppliedWidth N cell (cell (N.attach p)))
    (.inr ⟨p,rfl⟩))
  change Directory.ISA.placement before base (finProdFinEquiv a).val =
    result (finProdFinEquiv.symm (finProdFinEquiv a)) at h
  rw [Equiv.symm_apply_apply,hpos] at h
  refine Eq.trans ?_ h
  apply Prod.ext
  · exact keep _ (Nat.le_add_right ..)
  · exact keep _ (by change base ≤ base+z*2+1; omega)

variable {W : ℕ} (H : Fin (R+1) → TeamHistory W) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)

/-- Full supplied vector at the physical RAM base of one receiving cell. -/
def nativeSupplied (c : Fin C) : Fin (suppliedSize N cell c) → Bool :=
  fun j => decide (((H (owner c.val)).history.val.2.2 (origin+c.val*stride+j.val)).val = 1)

private theorem port_start {P U : Type} [Fintype P] {sizes : P → ℕ} (N : Network D P sizes)
    (cell : N.Site → U) (c : U) (ei : N.Edge ↪ Fin m) (pi : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) (j : Fin (sizes p.val))
    (f : Fintype (Supplied N cell c)) :
    (port N cell c ei pi v p j).val = @CellSlabs.start _ f (suppliedRow N cell c ei pi)
      (suppliedWidth N cell c) (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩)+j.val := by
  dsimp only [port,suppliedOrdinal,CellSlabs.ordinal,Equiv.ofBijective,Equiv.coe_fn_mk,CellSlabs.start]
  change _ + j.val = _ + j.val
  apply congrArg (· + j.val)
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro a _
  rfl

set_option maxHeartbeats 700000 in
/-- The cell's actual sparse argument lookup agrees with its grouped
receiver buffer for all internal choices, staged box values and lanes. -/
theorem cell_reads_received (lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID portID lp)
    (c : Fin C) (inside : Fin (guessedSize N cell c) → Bool) (stage : Fin (siteSize N cell c aux) → Bool)
    (v : {v : N.Site // cell v = c}) (p : {p : FreeBlock R V // N.attach p = v.val}) (j : Fin g) :
    CellSparse.lookup (bank N cell c aux inside stage (nativeSupplied N cell H owner origin stride c))
        (portBase N cell c edgeID portID aux v p+j.val) = receivedBank lp owner origin stride H p.val j := by
  have placed (a : FreeBlock R V) (c : Fin C) (hc : cell (N.attach a) = c) :
      lp (a.1.val*V+a.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
        (suppliedWidth N cell c) (.inr ⟨a,hc⟩)) := by
    subst c
    exact placement a
  have hc := (congrArg cell p.property).trans v.property
  rw [port_at]
  unfold receivedBank receivedWord nativeSupplied
  rw [placed p.val c hc]
  have hv : (port N cell c edgeID portID v p j).val =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p.val,hc⟩)+j.val := by
    exact port_start N cell c edgeID portID v p j _
  let observe (a : ℕ) := decide (((H (owner c.val)).history.val.2.2 a).val = 1)
  apply congrArg observe
  rw [hv]
  simp only [Nat.add_assoc]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentLanes.lean
section

/-! # Bit positions of live fragment rows in the final supplied bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses
open scoped Classical

variable {R r w link V g entries desc : ℕ}

/-- Final cell and supplied-bank displacement of a lane of the original grouped word. -/
def laneAddress (lp : ℕ → ℕ × ℕ) (a : Σ _ : FreeBlock R V, Fin g) : ℕ × ℕ :=
  let place := lp (a.1.1.val*V+a.1.2.val)
  (place.1,place.2+a.2.val)

/-- Every bit in a positive live row is the placed lane of the original processor
and field that the row names. The field bit is exactly the source offset plus the
position within the emitted slice. -/
theorem live_row_lane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (lp : ℕ → ℕ × ℕ) (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (k : ℕ)
    (off : Fin ((freeDirectory R r w link V g entries desc).liveRow lp t p f k).width) :
    let row := (freeDirectory R r w link V g entries desc).liveRow lp t p f k
    ∃ j : Fin w, row.offset+off.val = j.val ∧
      (row.cell,row.slot+off.val) = laneAddress lp (freeLane hg room (fromField t p f j)) := by
  intro row
  let start := p.val*(2*w+R*link)+f.val*(w+R*link)
  let sl := slice start w g k
  let pos := sl.1+off.val
  let d := freeDirectory R r w link V g entries desc
  have hstart : p.val*d.stride + f.val*(d.literal+(d.teams-1)*d.link) = start := by
    simp [d,start,freeDirectory,Layout.stride]
  have hwidth : row.width = sl.2 := by
    change (slice _ w g k).2 = sl.2
    rw [hstart]
  have hl := (mem_slice_iff start w g k pos).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left (off.isLt.trans_eq hwidth) _⟩
  let j : Fin w := ⟨pos-start,by omega⟩
  have hj : freeFieldOrdinal p f j R link = pos := by
    change start+(pos-start) = pos
    exact Nat.add_sub_of_le hl.1
  have hdiv : pos/g = start/g+k :=
    (Nat.div_eq_iff hg).mpr ⟨hl.2.2.1,by have := hl.2.2.2; omega⟩
  have ha := freeLane_field hg room t p f j
  let a := freeLane hg room (fromField t p f j)
  change a.1.1 = t ∧ a.1.2.val = freeFieldOrdinal p f j R link/g ∧
    a.2.val = freeFieldOrdinal p f j R link%g at ha
  rw [hj,hdiv] at ha
  have hmod := Nat.div_add_mod' pos g
  rw [hdiv] at hmod
  have hleft : start ≤ sl.1 := le_max_left ..
  have hblock : (start/g+k)*g ≤ sl.1 := le_max_right ..
  refine ⟨j,?_,?_⟩
  · change (slice _ w g k).1-_+off.val = pos-start
    rw [hstart]
    change sl.1-start+off.val = pos-start
    dsimp only [pos]
    omega
  · change ((lp (t.val*V+(_/g+k))).1,(lp (t.val*V+(_/g+k))).2 +
      ((slice _ w g k).1-(_/g+k)*g) + off.val) =
      ((lp (a.1.1.val*V+a.1.2.val)).1,(lp (a.1.1.val*V+a.1.2.val)).2+a.2.val)
    rw [hstart,ha.1,ha.2.1,ha.2.2]
    change (_, _ + (sl.1-(start/g+k)*g) + off.val) = (_, _ + pos%g)
    congr 1
    dsimp only [pos] at hmod ⊢
    omega

variable {D C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- The whole grouped word fits before the end of the actual compact supplied bank. -/
theorem live_base_fits {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : FreeBlock R V) :
    let dest := lp (a.1.val*V+a.2.val)
    dest.2+g ≤ supplied dest.1 := by
  intro dest
  have h := place a
  let c := cell (N.attach a)
  change lp _ = (c.val,_) at h
  change (lp _).2+g ≤ supplied (lp _).1
  rw [h,counts]
  apply (CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨a,rfl⟩)).trans_eq
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

/-- Distinct original team/site/lane indices stay distinct in the compact
supplied bank, including co-located words from different teams. -/
theorem laneAddress_injective {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp) :
    Function.Injective (laneAddress (R := R) (V := V) (g := g) lp) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change ((lp (a.1.val*V+a.2.val)).1,(lp (a.1.val*V+a.2.val)).2+i.val) =
    ((lp (b.1.val*V+b.2.val)).1,(lp (b.1.val*V+b.2.val)).2+j.val) at h
  have placed (p : FreeBlock R V) (c : Fin C) (hc : cell (N.attach p) = c) :
      lp (p.1.val*V+p.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
        (suppliedWidth N cell c) (.inr ⟨p,hc⟩)) := by
    subst c
    exact place p
  have hh := congrArg Prod.fst h
  rw [place a,place b] at hh
  let c := cell (N.attach a)
  have hc : cell (N.attach b) = c := (Fin.ext hh).symm
  let x : Supplied N cell c := .inr ⟨a,rfl⟩
  let y : Supplied N cell c := .inr ⟨b,hc⟩
  rw [placed a c rfl,placed b c hc] at h
  have hoff := congrArg Prod.snd h
  let ord := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
  have eq : ord ⟨x,i⟩ = ord ⟨y,j⟩ := Fin.ext hoff
  have same := ord.injective eq
  have hw := congrArg Sigma.fst same
  have hab : a = b := congrArg Subtype.val (Sum.inr.inj hw)
  have hij := congrArg (fun z : Σ u, Fin (suppliedWidth N cell c u) => z.2.val) same
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hij)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentCover.lean
section

/-! # Exact coverage of the live literal and secondary-pin fragment pass

The compact delivery scan visits every genuinely used free lane. Its surviving
rows cover only these lanes: reserved private metadata, exterior-field gaps,
and the unused suffix of the last site block supply no fragment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses BorderVNP.Cube RoutingISA RoutingISA.SparseExterior
open scoped Classical

/-- Logical bit position in the final cell's supplied interval. -/
def Quad.atBit (q : Quad) (i : Fin q.width) : ℕ × ℕ := (q.cell,q.start+i.val)

variable {R r w link V g entries desc : ℕ}
local notation "D" => freeDirectory R r w link V g entries desc

/-- The third pass of the physical stream, after removing private descriptions. -/
def liveQuads (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ) :=
  (d.directory pp lp).filterMap (live supplied base)

private theorem cover_field (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    ∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width,
      q.atBit i = laneAddress lp (freeLane hg room (fromField t p f j)) := by
  let a := freeLane hg room (fromField t p f j)
  let dest := lp (a.1.1.val*V+a.1.2.val)
  obtain ⟨row,member,e,he,_,_,_,_,hc,hs⟩ := freeLane_delivered hg room entries desc pp lp t p f j
  change row.cell = dest.1 at hc
  change row.slot+e = dest.2+a.2.val at hs
  have fits : dest.2+g ≤ supplied dest.1 := fit a.1
  have hslot : row.slot < supplied row.cell := by
    rw [hc]
    have := a.2.isLt
    omega
  let q : Quad := ⟨row.cell,row.slot,base row.cell+row.slot,row.width⟩
  have accepted : live supplied base row = some q := ite_eq_left ⟨hslot,Nat.zero_lt_of_lt he⟩
  exact ⟨q,List.mem_filterMap.mpr ⟨row,member,accepted⟩,⟨e,he⟩,Prod.ext hc hs⟩

/-- The compact scan contains a fragment for every original surviving argument. -/
theorem cover_free (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (z : FreePort R r w) :
    ∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width,
      q.atBit i = laneAddress lp (freeLane hg room z) := by
  rcases z with ⟨t,p,j|j⟩
  · exact cover_field hg room pp lp supplied base fit t p 0 j
  · exact cover_field hg room pp lp supplied base fit t p 1 j

/-- An address is emitted by the populated delivery pass exactly when it is
the address of a surviving literal or pin bit. -/
theorem liveQuads_atBit_iff (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (y : ℕ × ℕ) :
    (∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width, q.atBit i = y) ↔
      ∃ z : FreePort R r w, laneAddress lp (freeLane hg room z) = y := by
  constructor
  · rintro ⟨q,hq,i,rfl⟩
    obtain ⟨row,member,accepted⟩ := List.mem_filterMap.mp hq
    obtain ⟨index,hi,hrow,_⟩ := ((D).mem_directory_iff pp lp row).mp member
    let n : Fin (D).candidates := ⟨index,hi⟩
    have eq : (D).row pp lp n = row := hrow
    have h := retained_live_candidate D pp lp supplied base privateAfter n (eq ▸ accepted)
    obtain ⟨t,p,f,k,_,source⟩ := h
    obtain rfl := (eq.symm.trans source)
    unfold live at accepted
    split at accepted
    · obtain rfl := Option.some.inj accepted
      obtain ⟨j,_,pos⟩ := live_row_lane (entries := entries) (desc := desc) hg room lp t p f k i
      exact ⟨fromField t p f j,pos.symm⟩
    · cases accepted
  · rintro ⟨z,rfl⟩
    exact cover_free hg room pp lp supplied base fit z

variable {dim C m n : ℕ} (N : Network dim (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- At the true live placement even a padded grouped word that shares a cell
with many other words has fragments precisely on the lanes in the free-port
embedding. -/
theorem liveQuads_lane_iff (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (place : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : Σ _ : FreeBlock R V, Fin g) :
    (∃ q ∈ liveQuads D pp lp supplied base, ∃ i : Fin q.width, q.atBit i = laneAddress lp a) ↔
      ∃ z : FreePort R r w, freeLane hg room z = a := by
  rw [liveQuads_atBit_iff hg room pp lp supplied base privateAfter
    (live_base_fits N cell edgeID portID place supplied counts)]
  exact exists_congr fun z => (laneAddress_injective N cell edgeID portID place).eq_iff

/-- Specialization to the actual native private-table image. Its owner and slot words
supply the separation required by the filter. -/
theorem liveQuads_native_lane_iff {W : ℕ} (l : PrivatePlacement.Layout) (before after : ℕ → ℕ)
    (image : l.Image before l.entries after) (valid : l.Fits W before)
    (oldCell : Fin l.entries → Fin C)
    (owners : ∀ j : Fin l.entries, l.owner before j.val = (oldCell j).val)
    (stored : ∀ c : Fin C, before (l.supplied+c.val) = suppliedSize N cell c)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (lp : ℕ → ℕ × ℕ) (supplied base : ℕ → ℕ)
    (place : LivePlacement N cell edgeID portID lp)
    (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : Σ _ : FreeBlock R V, Fin g) :
    (∃ q ∈ liveQuads (freeDirectory R r w link V g l.entries l.desc) (ISA.placement after l.raw) lp supplied base,
      ∃ i : Fin q.width, q.atBit i = laneAddress lp a) ↔ ∃ z : FreePort R r w, freeLane hg room z = a := by
  exact liveQuads_lane_iff N cell edgeID portID hg room _ lp supplied base
    (private_after_of_image l before after supplied image valid (fun j => by rw [owners j,stored,counts]))
    place counts a

/-- Every used free lane occurs in the stable per-cell span list extracted from
the full three-pass stream. Its fragment reads the addressed bit of the dense
received data at the cell's actual absolute bank pointer. -/
theorem spans_free_lane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (l : HostScatter.Layout) (m : ℕ → ℕ) (data : ℕ → ℕ → Bool) (z : FreePort R r w) :
    let pos := laneAddress lp (freeLane hg room z)
    ∃ s ∈ spans (stream l m supplied ((D).directory pp lp)) data pos.1, ∃ i : Fin s.bits.length,
      s.start+i.val = pos.2 ∧ s.source+i.val = m (l.cells+2*pos.1+1)+pos.2 ∧
      s.bits[i.val] = data pos.1 pos.2 := by
  intro pos
  let base := fun c => m (l.cells+2*c+1)
  obtain ⟨q,hq,i,he⟩ := cover_free (entries := entries) (desc := desc) hg room pp lp supplied base fit z
  change q.atBit i = pos at he
  have mem : q ∈ stream l m supplied ((D).directory pp lp) := List.mem_append_right _ hq
  have located := (stream_located l m supplied _ q mem).2
  have hc : q.cell = pos.1 := congrArg Prod.fst he
  have hs : q.start+i.val = pos.2 := congrArg Prod.snd he
  have len : (q.span data).bits.length = q.width := by simp [Quad.span]
  refine ⟨q.span data,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨mem,by simp [hc]⟩,rfl⟩,
    ⟨i.val,i.isLt.trans_eq len.symm⟩,hs,?_,?_⟩
  · change q.source+i.val = _
    rw [located,hc,Nat.add_assoc,hs]
  · simp [Quad.span,hc,hs]

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentRestore.lean
section

/-! # Reading occupied and omitted bits after the private sparse-input expansion

The dense index of a span bit is its logical start plus its lane. Only gaps
are filled with zero, and the unexpanded report suffix follows the bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

private theorem ordered_mem_start {width pos : ℕ} {ss : List Span} (h : Ordered width pos ss)
    {s : Span} (mem : s ∈ ss) : pos ≤ s.start := by
  induction ss generalizing pos with
  | nil => simp at mem
  | cons a ss ih =>
    rcases List.mem_cons.mp mem with rfl | hs
    · exact h.1
    · exact h.1.trans ((Nat.le_add_right ..).trans (ih h.2 hs))

/-- Restoring an ordered sparse bank gives precisely the fragment bit at its
logical index. This works for both crossing-wire and free-field fragments. -/
theorem expand_span_read (width : ℕ) (tail : List Bool) {pos : ℕ} {ss : List Span}
    (order : Ordered width pos ss) {s : Span} (mem : s ∈ ss) (i : Fin s.bits.length) :
    (expand width tail pos ss)[s.start+i.val-pos]? = some s.bits[i.val] := by
  induction ss generalizing pos with
  | nil => simp at mem
  | cons a ss ih =>
    rcases List.mem_cons.mp mem with rfl | hs
    · have lo := order.1
      rw [expand,List.append_assoc,List.getElem?_append_right (by simp only [List.length_replicate]; omega),
        List.length_replicate,show s.start+i.val-pos-(s.start-pos) = i.val by omega,
        List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt]
    · have before := order.1
      have hit := ordered_mem_start order.2 hs
      change a.start+a.bits.length ≤ s.start at hit
      rw [expand,List.getElem?_append_right (by
        simp only [List.length_append,List.length_replicate]
        omega),List.length_append,List.length_replicate]
      have loc : s.start+i.val-pos-(a.start-pos+a.bits.length) = s.start+i.val-a.stop := by
        unfold Span.stop
        omega
      rw [loc]
      exact ih order.2 hs

/-- Every logical supplied index outside all transmitted spans is restored as
zero, independent of the report data. -/
theorem expand_gap_read (width : ℕ) (tail : List Bool) {pos index : ℕ} {ss : List Span}
    (order : Ordered width pos ss) (lo : pos ≤ index) (hi : index < width)
    (miss : ∀ s ∈ ss, ¬(s.start ≤ index ∧ index < s.stop)) :
    (expand width tail pos ss)[index-pos]? = some false := by
  induction ss generalizing pos with
  | nil =>
    rw [expand,List.getElem?_append_left (by simp only [List.length_replicate]; omega),List.getElem?_replicate]
    simp [show index-pos < width-pos by omega]
  | cons s ss ih =>
    have before := order.1
    by_cases lt : index < s.start
    · rw [expand,List.append_assoc,List.getElem?_append_left (by simp only [List.length_replicate]; omega),
        List.getElem?_replicate]
      simp [show index-pos < s.start-pos by omega]
    · have past : s.stop ≤ index := by
        have := miss s List.mem_cons_self
        omega
      have hp : s.start+s.bits.length ≤ index := past
      rw [expand,List.getElem?_append_right (by simp only [List.length_append,List.length_replicate]; omega),
        List.length_append,List.length_replicate,
        show index-pos-(s.start-pos+s.bits.length) = index-s.stop by unfold Span.stop; omega]
      exact ih order.2 past fun a ha => miss a (List.mem_cons_of_mem _ ha)

end RoutingISA.SparseExterior

namespace Diagonal.ExternalSew.Fragments

open Packing.Directory BorderVNP.Cube RoutingISA.SparseExterior

variable {R r w link V g entries desc : ℕ}

/-- On a genuinely used grouped input, the private restoration of the three
physical fragment passes reads the original bit of the receiving cell. -/
theorem expand_free_lane_read (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (supplied : ℕ → ℕ)
    (fit : ∀ a : FreeBlock R V, let dest := lp (a.1.val*V+a.2.val); dest.2+g ≤ supplied dest.1)
    (l : HostScatter.Layout) (m : ℕ → ℕ) (data : ℕ → ℕ → Bool) (z : FreePort R r w) (tail : List Bool) :
    let pos := laneAddress lp (freeLane hg room z)
    let ss := spans (stream l m supplied ((freeDirectory R r w link V g entries desc).directory pp lp)) data pos.1
    Ordered (supplied pos.1) 0 ss → (expand (supplied pos.1) tail 0 ss)[pos.2]? = some (data pos.1 pos.2) := by
  intro pos ss order
  obtain ⟨s,mem,i,addr,_,bit⟩ := spans_free_lane (entries := entries) (desc := desc)
    hg room pp lp supplied fit l m data z
  have hs : s ∈ ss := mem
  have read := expand_span_read (supplied pos.1) tail order hs i
  simpa only [Nat.sub_zero,addr,bit] using read

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentLiveOrder.lean
section

/-! # Chronological order of positive public literal and pin pieces

The native directory numbers team, processor, field, and site step in
that order. Within one team every nonempty intersection ends before the
next one starts in the original processor bit string. In the final cell,
the same team's tile ordinals index the actual attached supplied ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical

private theorem pair_lt {n a b a' b' : ℕ} (hb' : b' < n) (h : n*a+b < n*a'+b') :
    a < a' ∨ a = a' ∧ b < b' := by
  have ha : a ≤ a' := by
    by_contra! ha
    have hm := Nat.mul_le_mul_left n (show a'+1 ≤ a from ha)
    rw [Nat.mul_succ] at hm
    omega
  rcases lt_or_eq_of_le ha with hlt | rfl
  · exact .inl hlt
  · exact .inr ⟨rfl,by omega⟩

/-- The raw chronological index compares exactly the source team, processor,
field and intersection step. -/
theorem live_index_order (d : Layout) {a a' : Fin d.teams} {p p' : Fin d.processors}
    {f f' : Fin d.fields} {k k' : Fin (d.literal/d.block+2)}
    (h : d.liveIndex a p f k < d.liveIndex a' p' f' k') :
    a < a' ∨ a = a' ∧ (p < p' ∨ p = p' ∧ (f < f' ∨ f = f' ∧ k < k')) := by
  unfold Layout.liveIndex at h
  simp only [Nat.add_assoc] at h
  obtain h₁ | ⟨e₁,hk⟩ := pair_lt k'.isLt (Nat.lt_of_add_lt_add_left h)
  · obtain h₂ | ⟨e₂,hf⟩ := pair_lt f'.isLt h₁
    · obtain ha | ⟨ea,hp⟩ := pair_lt p'.isLt h₂
      · exact .inl ha
      · exact .inr ⟨Fin.ext ea,.inl hp⟩
    · have ep : a = a' ∧ p = p' := by
        have eqv : finProdFinEquiv (a,p) = finProdFinEquiv (a',p') := Fin.ext (by
          change p.val+d.processors*a.val = p'.val+d.processors*a'.val
          omega)
        exact Prod.mk.inj (finProdFinEquiv.injective eqv)
      exact .inr ⟨ep.1,.inr ⟨ep.2,.inl hf⟩⟩
  · have ee : finProdFinEquiv (finProdFinEquiv (a,p),f) = finProdFinEquiv (finProdFinEquiv (a',p'),f') := by
      apply Fin.ext
      change f.val+d.fields*(p.val+d.processors*a.val) = f'.val+d.fields*(p'.val+d.processors*a'.val)
      simpa only [Nat.add_comm] using e₁
    have eqv := Prod.mk.inj (finProdFinEquiv.injective ee)
    have ep := Prod.mk.inj (finProdFinEquiv.injective eqv.1)
    exact .inr ⟨ep.1,.inr ⟨ep.2,.inr ⟨eqv.2,hk⟩⟩⟩

/-- The true source bit interval starts at the physical processor's first or
second live field and is clipped by the corresponding tile boundaries. -/
def fieldStart (r w R link : ℕ) (p : Fin r) (f : Fin 2) := p.val*(2*w+R*link)+f.val*(w+R*link)

/-- A positive clipped slice lies in both the source field and the selected tile. -/
theorem slice_bounds {a w g k : ℕ} (pos : 0 < (slice a w g k).2) :
    a ≤ (slice a w g k).1 ∧ (slice a w g k).1+(slice a w g k).2 ≤ a+w ∧
    (a/g+k)*g ≤ (slice a w g k).1 ∧ (slice a w g k).1+(slice a w g k).2 ≤ (a/g+k+1)*g := by
  dsimp only [slice] at pos ⊢
  rw [Nat.succ_mul]
  omega

/-- Both live fields end by the boundary of their processor row. -/
theorem field_end {r w R link : ℕ} (p : Fin r) (f : Fin 2) :
    fieldStart r w R link p f + w ≤ (p.val+1)*(2*w+R*link) := by
  fin_cases f <;> simp [fieldStart,Nat.succ_mul] <;> omega

/-- The lengths of true LP intersections are nonoverlapping in processor-bit
order for each team, even across adjacent fields or partial tiles. -/
theorem live_slice_order {R r w link V g entries desc : ℕ}
    {a a' : Fin (R+1)} {p p' : Fin r} {f f' : Fin 2} {k k' : Fin (w/g+2)}
    (h : (freeDirectory R r w link V g entries desc).liveIndex a p f k <
      (freeDirectory R r w link V g entries desc).liveIndex a' p' f' k')
    (first : 0 < (slice (fieldStart r w R link p f) w g k).2)
    (second : 0 < (slice (fieldStart r w R link p' f') w g k').2) :
    let x := slice (fieldStart r w R link p f) w g k
    let y := slice (fieldStart r w R link p' f') w g k'
    a < a' ∨ a = a' ∧ x.1+x.2 ≤ y.1 := by
  obtain ha | ⟨ha,hp | ⟨hp,hf | ⟨hf,hk⟩⟩⟩ := live_index_order _ h
  · exact .inl ha
  · refine .inr ⟨ha,?_⟩
    have e := (slice_bounds first).2.1.trans (field_end p f)
    have gap := Nat.mul_le_mul_right (2*w+R*link) (show p.val+1 ≤ p'.val from hp)
    exact e.trans (gap.trans ((Nat.le_add_right ..).trans (slice_bounds second).1))
  · subst p'
    have h0 : f = 0 := Fin.ext (by have := f'.isLt; change f.val < f'.val at hf; omega)
    have h1 : f' = 1 := Fin.ext (by have := f'.isLt; change f.val < f'.val at hf; omega)
    subst f
    subst f'
    have gap : fieldStart r w R link p 0+w ≤ fieldStart r w R link p 1 := by simp [fieldStart]
    exact .inr ⟨ha,(slice_bounds first).2.1.trans (gap.trans (slice_bounds second).1)⟩
  · subst p'
    subst f'
    let start := fieldStart r w R link p f
    have gap : (start/g+k.val+1)*g ≤ (start/g+k'.val)*g := by
      apply Nat.mul_le_mul_right
      change k.val < k'.val at hk
      omega
    exact .inr ⟨ha,(slice_bounds first).2.2.2.trans (gap.trans (slice_bounds second).2.2.1)⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
