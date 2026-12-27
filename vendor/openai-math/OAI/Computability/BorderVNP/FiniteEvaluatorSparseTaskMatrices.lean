-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique
import OAI.Computability.BorderVNP.DiagonalFundedWriterCableIndex
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock

-- OAI/Computability/BorderVNP/FiniteEvaluatorPrepareReportsInverse.lean
section

/-! # Recovering every actual finite report-preparation branch

Replay an arbitrary observed tape with trailing padding. The deterministic
clocked traversal consumes exactly the declared scalar positions and ends at
the same memory and bank. The physical bit-major matrix is uniquely readable
from those bits, including the empty case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM

/-- Required number of fresh bits in all the owned rows. -/
def capacity (rows : List Row) := (rows.flatMap Row.bits).length

/-- Split a chronological choice stream at the actual row boundaries. -/
def rebit : List Row → List Bool → List Row
  | [],_ => []
  | r::rs,t => {r with bits := t.take r.bits.length} :: rebit rs (t.drop r.bits.length)

@[simp] theorem rebit_length (rows : List Row) (t : List Bool) : (rebit rows t).length=rows.length := by
  induction rows generalizing t <;> simp [rebit, *]

/-- Shapes and addresses of two row records coincide. -/
def Row.SameShape (a b : Row) :=
  a.number=b.number ∧ a.base=b.base ∧ a.canonical=b.canonical ∧ a.bits.length=b.bits.length

private theorem capacity_cons (r : Row) (rs : List Row) : capacity (r::rs)=r.bits.length+capacity rs := by
  simp [capacity]

/-- All physical report cost is constant per row plus six ticks per supplied bit. -/
theorem ticks_eq (rows : List Row) :
    ticks rows=1+rows.length*(beginCell.slots+publish.slots+7)+6*capacity rows := by
  induction rows with
  | nil => simp [ticks,capacity]
  | cons r rs ih => rw [ticks,ih,capacity_cons,List.length_cons]; ring

private theorem shape (rs : List Row) (t : List Bool) (room : capacity rs ≤ t.length)
    (i : Fin rs.length) : rs[i].SameShape ((rebit rs t)[i.val]'(by simp)) := by
  induction rs generalizing t with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    rw [capacity_cons] at room
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [rebit,Row.SameShape,List.length_take_of_le (by omega : r.bits.length ≤ t.length)]
    · exact ih (t.drop r.bits.length) (by simp [List.length_drop]; omega) j

private theorem bits_rebit (rs : List Row) (t : List Bool) :
    (rebit rs t).flatMap Row.bits = t.take (capacity rs) := by
  induction rs generalizing t with
  | nil => simp [rebit,capacity]
  | cons r rs ih => simp only [rebit,List.flatMap_cons,capacity_cons,ih,List.take_add]

private theorem shape_ticks {rs : List Row} {t : List Bool} (room : capacity rs ≤ t.length) :
    ticks (rebit rs t)=ticks rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [capacity_cons] at room
    simp only [rebit,ticks,List.length_take_of_le (by omega : r.bits.length ≤ t.length)]
    rw [ih (by simp [List.length_drop]; omega)]

private theorem rebit_exact (rs : List Row) (t : List Bool) (room : capacity rs ≤ t.length) :
    rebit rs ((rebit rs t).flatMap Row.bits) = rebit rs t := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [capacity_cons] at room
    let first := t.take r.bits.length
    let rest := t.drop r.bits.length
    let bs := (rebit rs rest).flatMap Row.bits
    have len : first.length=r.bits.length := List.length_take_of_le (by omega)
    have tk : (first++bs).take r.bits.length=first := by simpa only [len] using (List.take_left (l₁:=first) (l₂:=bs))
    have dr : (first++bs).drop r.bits.length=bs := by simpa only [len] using (List.drop_left (l₁:=first) (l₂:=bs))
    change {r with bits := (first++bs).take r.bits.length}::rebit rs ((first++bs).drop r.bits.length) = _
    rw [tk,dr,ih (t:=rest) (by simp [rest,List.length_drop]; omega)]
    rfl

private theorem rebit_inputs {w : ℕ} (l : Layout) (p : ℕ) (rows : List Row) (m : ℕ → ℕ) (t : List Bool)
    (long : capacity rows ≤ t.length) (headers : ∀ i : Fin rows.length, rows[i].Stored (p+6*i.val) m)
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (p+6*i.val))
    (apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside l (p+6*j.val+k.val)) :
    Inputs l w (rebit rows t) p m := by
  apply inputs_from_stored
  · intro i
    let j : Fin rows.length := Fin.cast (rebit_length rows t) i
    obtain ⟨hn,hb,hc,_⟩ := shape rows t long j
    have hr := headers j
    exact ⟨hr.1.trans hn,hr.2.1.trans hb,hr.2.2.trans hc⟩
  · intro i
    let j : Fin rows.length := Fin.cast (rebit_length rows t) i
    obtain ⟨hn,hb,hc,hl⟩ := shape rows t long j
    have hr := room j
    change (rebit rows t)[j.val].Fits l w (p+6*j.val)
    simpa only [Row.Fits,Row.start,← hn,← hb,← hc,← hl] using hr
  · intro i j lt k
    let a := Fin.cast (rebit_length rows t) i
    let b := Fin.cast (rebit_length rows t) j
    obtain ⟨hn,hb,hc,hl⟩ := shape rows t long a
    have old := apart a b lt k
    change (rebit rows t)[a.val].Outside l (p+6*b.val+k.val)
    simpa only [Row.Outside,Row.start,← hn,← hb,← hc,← hl] using old

/-- Exhaustive inverse for any real report-preparation run. Both the physical
memory image and native trace cost are forced by its exact observed choice
string. Only initial headers, numerical bounds and actual write separation
are needed. -/
theorem prepare_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (rows : List Row) (ptr : (pub 0).val=l.frame) (seed : l.Seed rows.length (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (space : l.headers+6*rows.length < 2^w)
    (headers : ∀ i : Fin rows.length, rows[i].Stored (l.headers+6*i.val) (readings m))
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (l.headers+6*i.val))
    (apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside l (l.headers+6*j.val+k.val))
    {es u mu} (run : Runs pub mac prepareReports s m es u mu) :
    let choices := es.flatMap Event.choices
    choices.length=capacity rows ∧ TraceOK es choices es.length ∧ traceCost es ≤ setup.slots+ticks rows ∧
      readings mu=image l (rebit rows choices) (readings m) := by
  intro choices
  let t := choices++List.replicate (capacity rows) false
  have long : capacity rows ≤ t.length := by simp [t]
  let fresh := rebit rows t
  have length : fresh.length=rows.length := rebit_length ..
  have input := rebit_inputs l l.headers rows (readings m) t long headers room apart
  obtain ⟨fs,v,mv,rr,tr,cost,mem⟩ := prepare_run pub mac s m l fresh ptr (length ▸ seed) frame control (length ▸ space) input
  have tape : choices++List.replicate (capacity rows) false=(fs.flatMap Event.choices)++t.drop (capacity rows) := by
    rw [tr.2.1,bits_rebit]
    exact (List.take_append_drop _ t).symm
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c:=prepareReports) (by decide) run rr tape
  have chosen : choices=fresh.flatMap Row.bits := tr.2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [chosen,bits_rebit,List.length_take_of_le long]
  · exact ⟨rfl,rfl,tr.2.2⟩
  · exact cost.trans_eq (congrArg (setup.slots+·) (shape_ticks long))
  · rw [chosen,rebit_exact rows t long]
    exact mem

open private reportBits_eq from OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique

/-- Every physical bit stream of the prescribed length is the bit-major encoding
of exactly one field report matrix, even at zero width. -/
theorem decode_unique (F : Type*) [Fintype F] (digits : ℕ) (bs : List Bool) (hlen : bs.length=digits*Fintype.card F) :
    ∃! c : Fin (Fintype.card F) → Fin digits → Bool, FiniteScalarRounds.stream F c=bs := by
  let get := fun j : Fin (digits*Fintype.card F) => bs[j.val]'(by rw [hlen]; exact j.isLt)
  let c := fun (v : Fin (Fintype.card F)) (i : Fin digits) => get (finProdFinEquiv (i,v))
  have formula (r : Fin (Fintype.card F) → Fin digits → Bool) :
      FiniteScalarRounds.stream F r = List.ofFn fun j : Fin (digits*Fintype.card F) =>
        r (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := reportBits_eq r
  have read (r : Fin (Fintype.card F) → Fin digits → Bool) (h : FiniteScalarRounds.stream F r=bs) :
      ∀ i v, r v i=c v i := by
    rw [formula] at h
    intro i v
    let j := finProdFinEquiv (i,v)
    have hj := congrArg (fun l : List Bool => l[j.val]?) h
    rw [List.getElem?_ofFn,dite_eq_left j.isLt,List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt)] at hj
    exact (congrArg (fun p : Fin digits × Fin (Fintype.card F) => r p.2 p.1) (finProdFinEquiv.symm_apply_apply (i,v))).symm.trans
      (Option.some.inj hj)
  refine ⟨c,?_,fun r h => funext fun v => funext fun i => read r h i v⟩
  change FiniteScalarRounds.stream F c=bs
  rw [formula]
  have eq : (fun j : Fin (digits*Fintype.card F) => c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)=get := by
    funext j
    exact congrArg get (finProdFinEquiv.apply_symm_apply j)
  rw [eq]
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  rw [List.getElem_ofFn]

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorReportStart.lean
section

/-! # Public input of the finite field report program

The input records the six-word owned-cell headers, the locations and sizes of
the output arrays, and the separation needed to read all headers in order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA

/-- The initial words and address bounds read by the scalar report preparer. -/
structure Start {w : ℕ} (pub : Arg → Word w) (m : Memory w) (l : Layout) (rows : List Row) : Prop where
  ptr : (pub 0).val = l.frame
  seed : l.Seed rows.length (readings m)
  frame : l.frame+92 < 2^w
  control : l.control+27 < 2^w
  endHeaders : l.headers+6*rows.length < 2^w
  headers : ∀ i : Fin rows.length, rows[i].Stored (l.headers+6*i.val) (readings m)
  rooms : ∀ i : Fin rows.length, rows[i].Fits l w (l.headers+6*i.val)
  apart : ∀ i j : Fin rows.length, i < j → ∀ k : Fin 3, rows[i].Outside l (l.headers+6*j.val+k.val)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorOwnedReportRows.lean
section

/-! # Actual compact scalar-report rows of the native control publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation

/-- The zero bit string fixes the public shape of one row. The report
interpreter fills these positions from its own chronological guesses. -/
noncomputable def controlRows (ctl : CellControlRows.Layout) (source : ℕ → ℕ) (scalars digits : ℕ) : List Row :=
  List.ofFn fun j : Fin (ctl.before source ctl.cells) =>
    let c := TypedTaskBuilder.globalCell ctl.toLayout source j.val
    ⟨c,source (ctl.banks+2*c+1),source (ctl.offsets+2*ctl.cables+c),List.replicate (scalars*digits) false⟩

variable {ctl : CellControlRows.Layout} {source : ℕ → ℕ} {scalars digits w : ℕ} {pre : BeforeTasks} {banks : CellBanks.Layout}
local notation "rows" => controlRows ctl source scalars digits

/-- Physical numbering, original receive base and canonical width at each
true compact index. The last three header fields remain in the same six-word row. -/
theorem controlRow_at (i : Fin (rows).length) :
    let c := TypedTaskBuilder.globalCell ctl.toLayout source i.val
    rows[i.val].number=c ∧ rows[i.val].base=source (ctl.banks+2*c+1) ∧
      rows[i.val].canonical=source (ctl.offsets+2*ctl.cables+c) ∧ rows[i.val].bits.length=scalars*digits := by
  simp only [controlRows,List.getElem_ofFn,List.length_replicate,and_self]

/-- Different compact ordinals name different globally owned cells. -/
theorem controlRow_injective : Function.Injective (fun i : Fin (rows).length => rows[i.val].number) := by
  intro i j eq
  have hi : i.val < ctl.before source ctl.cells := by simpa [controlRows] using i.isLt
  have hj : j.val < ctl.before source ctl.cells := by simpa [controlRows] using j.isLt
  change rows[i.val].number = rows[j.val].number at eq
  rw [(controlRow_at i).1,(controlRow_at j).1] at eq
  exact Fin.ext ((TypedTaskBuilder.global_spec ctl.toLayout source hi).2.2.symm.trans
    ((congrArg (ctl.before source) eq).trans (TypedTaskBuilder.global_spec ctl.toLayout source hj).2.2))

/-- All compact rows use the allocated bank of their actual global cell. -/
theorem controlRow_bank (cells : ctl.cells=banks.cells)
    (bases : ∀ c < ctl.cells, source (ctl.banks+2*c+1)=banks.bank c)
    (widths : ∀ c < ctl.cells, source (ctl.offsets+2*ctl.cables+c)+scalars*digits ≤ banks.stride)
    (i : Fin (rows).length) : rows[i.val].InBank banks := by
  have valid : i.val < ctl.before source ctl.cells := by simpa [controlRows] using i.isLt
  have c := (TypedTaskBuilder.global_spec ctl.toLayout source valid).1
  obtain ⟨number,base,canonical,length⟩ := controlRow_at i
  exact ⟨number ▸ cells ▸ c,base.trans ((bases _ c).trans (congrArg banks.bank number.symm)),
    by rw [canonical,length]; exact widths _ c⟩

/-- Complete report-start ABI at the output of the six-word controller. The
public allocation can reserve more cells than the actual directory contains. -/
theorem controlRows_start (pub : Arg → Word w) (m : Memory w)
    (same : readings m=ctl.published source) (ptr : (pub 0).val=ctl.frame)
    (six : ctl.six=pre.six) (room : ctl.Room w) (count : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) (top : pre.limit < 2^w)
    (cells : ctl.cells=banks.cells) (bases : ∀ c < ctl.cells, source (ctl.banks+2*c+1)=banks.bank c)
    (widths : ∀ c < ctl.cells, source (ctl.offsets+2*ctl.cables+c)+scalars*digits ≤ banks.stride)
    (seed : (allocatedLayout pre ctl.frame ctl.control scalars digits).Seed (ctl.before source ctl.cells) (readings m))
    (control : ctl.control+27 < 2^w) :
    Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits) rows := by
  have len : (rows).length=ctl.before source ctl.cells := List.length_ofFn
  have bound : (rows).length ≤ ctl.cells := len ▸ ctl.toLayout.before_le source ctl.cells
  have fit := room.frame.1
  have endRows := room.result.2
  rw [six] at endRows
  have inBank := controlRow_bank cells bases widths
  refine ⟨ptr,len ▸ seed,by change ctl.frame+92 < 2^w; omega,control,by change pre.six+6*(rows).length < 2^w; omega,?_,?_,?_⟩
  · intro i
    have valid : i.val < ctl.before source ctl.cells := i.isLt.trans_eq len
    have stored := controller_header ctl source room valid (List.replicate (scalars*digits) false)
    change rows[i.val].Stored (pre.six+6*i.val) (readings m)
    simpa only [same,allocatedLayout,controlRows,List.getElem_ofFn,six] using stored
  · intro i
    exact row_fits_of_allocation (inBank i) count bankBefore top (i.isLt.trans_le ((bound.trans cells.le).trans count)) (controlRow_at i).2.2.2
  · intro i j _ k
    apply beyond_four_outside_le (inBank i) count bankBefore
    change pre.four ≤ pre.six+6*j.val+k.val
    have e : pre.four+4*pre.bound.cells=pre.six := rfl
    omega

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorTaskCubeChoices.lean
section

/-! # Exact report tapes of the complete physical task preparation

Every report bit string of the public length yields one complete preparatory
history. Every actual returning history yields its own unique bit string and
the same protected cube operands, including at an empty report directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement DiagonalResidueRAM
open OAI.Computability.BorderVNP.FiniteEvaluator.Reports (shape rebit_inputs bits_rebit shape_ticks)

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ)

/-- The complete true guess stream for one native owned-report directory. -/
abbrev ReportTape (rows : List Reports.Row) := {bs : List Bool // bs.length=Reports.capacity rows}

omit [Fintype F] in
/-- Replacing report values by any stream of the genuine public length preserves
the addresses, stored lengths, and all patch separations. -/
theorem Placement.rebit {packet cell deck stop : ℕ}
    (placed : Placement pub Y reports rows tasks supp count packet cell deck stop) (t : ReportTape rows) :
    Placement pub Y reports (Reports.rebit rows t.val) tasks supp count packet cell deck stop := by
  refine ⟨placed.frame,placed.ordered,placed.operands,placed.reportCounts,?_,placed.outputs,placed.patch⟩
  intro r hr
  obtain ⟨j,eq⟩ := List.get_of_mem hr
  let k : Fin rows.length := Fin.cast (Reports.rebit_length rows t.val) j
  obtain ⟨_,base,can,len⟩ := shape rows t.val t.property.symm.le k
  have old := placed.reportBits (rows.get k) (List.get_mem rows k)
  rw [← eq]
  change cell ≤ (Reports.rebit rows t.val)[k.val].base+(Reports.rebit rows t.val)[k.val].canonical ∧
    (Reports.rebit rows t.val)[k.val].base+(Reports.rebit rows t.val)[k.val].canonical+(Reports.rebit rows t.val)[k.val].bits.length ≤ deck
  simpa only [← base,← can,← len,Reports.Row.start,List.get_eq_getElem,Fin.getElem_fin] using old

variable (bank : Bank w) (m : Memory w)

/-- Source headers, arithmetic bounds and true supplemental sources before
executing any particular report choices. -/
structure Setup (pub : Arg → Word w) (m : Memory w) (reports : Reports.Layout) (rows : List Reports.Row)
    (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ) : Prop where
  ptr : (pub 0).val=reports.frame
  seed : reports.Seed rows.length (readings m)
  frame : reports.frame+92 < 2^w
  control : reports.control+27 < 2^w
  endHeaders : reports.headers+6*rows.length < 2^w
  headers : ∀ i : Fin rows.length, rows[i].Stored (reports.headers+6*i.val) (readings m)
  rooms : ∀ i : Fin rows.length, rows[i].Fits reports w (reports.headers+6*i.val)
  apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside reports (reports.headers+6*j.val+k.val)
  typed : ∀ t : ReportTape rows, let first := Reports.image reports (Reports.rebit rows t.val) (readings m)
    tasks.Fields first ∧ tasks.Room first w ∧ ∀ mt : Memory w, readings mt=tasks.published first → Launch pub tasks supp count controls mt

variable (start : Setup pub m reports rows tasks supp count controls)
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank m

include start in
/-- Every returning task program has the declared number of guesses, regardless
of their values or the recorded register and memory endpoint. -/
theorem choices_length (x : Hist) : (x.val.1.flatMap TeamRAM.Event.choices).length=Reports.capacity rows := by
  obtain ⟨u,mu,as,bs,eq,first,tail⟩ := Runs.seq_iff.mp x.property
  have read := Reports.prepare_cover pub mac bank m reports rows start.ptr start.seed start.frame start.control start.endHeaders
    start.headers start.rooms start.apart first
  have clean := tail.unsigned_events (by decide : (Code.seq TypedTaskBuilder.program Batch.entry).unsigned=true)
  rw [eq,List.flatMap_append,List.flatMap_eq_nil_iff.mpr (fun e he => (clean e he).1),List.append_nil]
  exact read.1

variable {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
variable (original : CubePacket.Prepared Y pub m)

local notation "ticks" => Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
  tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count

include start placed original in
/-- The observed flattened report tape is a bijection, and every actual
preparation endpoint satisfies the cube lookup and the native clock. -/
theorem return_equiv :
    ∃ E : Hist ≃ ReportTape rows, ∀ x : Hist, (E x).val=x.val.1.flatMap TeamRAM.Event.choices ∧
      CubePacket.Prepared Y pub x.val.2.2 ∧ traceCost x.val.1 ≤ ticks := by
  let read (x : Hist) : ReportTape rows := ⟨_,choices_length pub mac reports rows tasks supp count controls bank m start x⟩
  have inject : Function.Injective read := by
    intro x y eq
    have tapes : x.val.1.flatMap TeamRAM.Event.choices=y.val.1.flatMap TeamRAM.Event.choices := congrArg Subtype.val eq
    obtain ⟨h1,h2,h3⟩ := unique_returns (c:=prepareTasks) (prepareTasks.program_tag_native (by decide)) x.property y.property
      (tail:=[]) (tail':=[]) (by simpa using tapes)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  have existsRun (t : ReportTape rows) : ∃ x : Hist, read x=t ∧ CubePacket.Prepared Y pub x.val.2.2 ∧ traceCost x.val.1 ≤ ticks := by
    obtain ⟨fields,room,launch⟩ := start.typed t
    have data := rebit_inputs reports reports.headers rows (readings m) t.val t.property.symm.le start.headers start.rooms start.apart
    obtain ⟨es,z,mz,r,bs,hc,cube,_⟩ := run pub mac Y reports (Reports.rebit rows t.val) tasks supp count controls
      (placed.rebit pub Y reports rows tasks supp count t) bank m original start.ptr
      ((Reports.rebit_length rows t.val) ▸ start.seed) start.frame start.control
      ((Reports.rebit_length rows t.val) ▸ start.endHeaders) data fields room launch
    refine ⟨⟨⟨es,z,mz⟩,r⟩,Subtype.ext ?_,cube,?_⟩
    · change es.flatMap TeamRAM.Event.choices=t.val
      rw [bs,bits_rebit,List.take_of_length_le t.property.le]
    · simpa only [shape_ticks t.property.symm.le] using hc
  refine ⟨Equiv.ofBijective read ⟨inject,fun t => (existsRun t).imp (fun _ h => h.1)⟩,fun x => ⟨rfl,?_⟩⟩
  obtain ⟨y,same,done⟩ := existsRun (read x)
  exact inject same ▸ done

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorTaskMatrices.lean
section

/-! # Real preparatory report tapes indexed by finite scalar matrices

Every owned cell supplies all field-label digits in the bit-major order
read by the actual scalar routine. Splitting at the stored cell lengths
identifies this family of matrices with the full native report tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open FiniteScalarRounds
open OAI.Computability.BorderVNP.FiniteEvaluator.Reports (shape bits_rebit capacity_cons)

variable (F : Type*) [Fintype F] (d : ℕ)

/-- A bit for every owned row, field label and binary place. -/
abbrev Matrices (rows : List Reports.Row) := Fin rows.length → Index F → Fin d → Bool

private def encodeRows (rows : List Reports.Row) (c : Matrices F d rows) : List Bool :=
  (List.ofFn fun i => stream F (c i)).flatten

private theorem fields_read (rows : List Reports.Row) (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F)
    (c : Matrices F d rows) : ∀ i : Fin rows.length,
      ((Reports.rebit rows (encodeRows F d rows c))[i.val]'(by simp)).bits = stream F (c i) := by
  induction rows with
  | nil => exact fun i => Fin.elim0 i
  | cons r rs ih =>
    let rest : Matrices F d rs := fun j => c j.succ
    have head : r.bits.length=(stream F (c 0)).length := (sized 0).trans (stream_length F (c 0)).symm
    have code : encodeRows F d (r::rs) c=stream F (c 0) ++ encodeRows F d rs rest := by
      unfold encodeRows
      rw [List.ofFn_succ,List.flatten_cons]
    have tail := ih (fun i => sized i.succ) rest
    intro i
    rw [code]
    simp only [Reports.rebit,head,List.take_left,List.drop_left]
    exact Fin.cases rfl (fun j => tail j) i

private theorem encode_length (rows : List Reports.Row) (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F)
    (c : Matrices F d rows) : (encodeRows F d rows c).length=Reports.capacity rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have head := sized 0
    have rest := ih (fun i => sized i.succ) (fun j => c j.succ)
    change r.bits.length = d*Fintype.card F at head
    rw [capacity_cons]
    unfold encodeRows
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,stream_length,head]
    exact congrArg (d*Fintype.card F+·) rest

/-- Every tuple of field report matrices has one chronological tape and every
legal tape comes from exactly one such tuple. -/
noncomputable def matrixEquiv (rows : List Reports.Row)
    (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F) :
    Matrices F d rows ≃ ReportTape rows := by
  let pack (c : Matrices F d rows) : ReportTape rows := ⟨encodeRows F d rows c,encode_length F d rows sized c⟩
  apply Equiv.ofBijective pack
  constructor
  · intro a b same
    have bits : encodeRows F d rows a=encodeRows F d rows b := congrArg Subtype.val same
    funext i
    have w := fields_read F d rows sized a i
    rw [bits,fields_read F d rows sized b i] at w
    obtain ⟨c,_,unique⟩ := Reports.decode_unique F d (stream F (a i)) (stream_length ..)
    exact (unique _ rfl).trans (unique _ w).symm
  · intro bs
    let source := Reports.rebit rows bs.val
    have len : source.length=rows.length := Reports.rebit_length ..
    let values (i : Fin rows.length) := (source[i.val]'(by rw [len]; exact i.isLt)).bits
    have right (i : Fin rows.length) : (values i).length=d*Fintype.card F :=
      (shape rows bs.val bs.property.symm.le i).2.2.2.symm.trans (sized i)
    let c : Matrices F d rows := fun i => (Reports.decode_unique F d (values i) (right i)).exists.choose
    have live (i : Fin rows.length) : stream F (c i)=values i := (Reports.decode_unique F d (values i) (right i)).exists.choose_spec
    refine ⟨c,Subtype.ext ?_⟩
    change (List.ofFn fun i => stream F (c i)).flatten=bs.val
    have maps : (List.ofFn values)=source.map Reports.Row.bits := by
      apply List.ext_getElem (by simp [len])
      intro j hj hk
      simp only [List.getElem_ofFn,List.getElem_map,values]
    simp_rw [live]
    rw [maps,← List.flatMap_def,show source=Reports.rebit rows bs.val from rfl,bits_rebit,List.take_of_length_le bs.property.le]

/-- Reading the corresponding row in the physical tape recovers the supplied
matrix in the exact order seen by the scalar routine. -/
theorem matrixEquiv_read (rows : List Reports.Row)
    (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F) (c : Matrices F d rows) (i : Fin rows.length) :
    ((Reports.rebit rows (matrixEquiv F d rows sized c).val)[i.val]'(by simp)).bits=stream F (c i) :=
  fields_read F d rows sized c i

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorTaskOutput.lean
section

/-! # The exact intermediate RAM of every returned finite report history

Each actual task return came from a published seven-word task table on its
own observed scalar-report bits. The supplemental splice writes the final
RAM from that specific table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped Classical
open OAI.Computability.BorderVNP.FiniteEvaluator.Reports (rebit_inputs bits_rebit)

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
  (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (Y : CubePacket.Inputs n b h K s F)
  (report : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
  (supp : ℕ → Batch.Cell) (count controls : ℕ) (bank : Bank w) (mem : Memory w)
  (start : Setup pub mem report rows tasks supp count controls)
  {packet cell deck stop : ℕ} (placed : Placement pub Y report rows tasks supp count packet cell deck stop)
  (original : CubePacket.Prepared Y pub mem)

include start placed original in
/-- Reconstruction from any native return of the report, task writer and splice.
The recovered prefix and its published data are at the real cutoff immediately
before that splice. -/
theorem return_image (x : Evaluator.Returns prepareTasks pub mac bank mem) :
    let stream := x.val.1.flatMap TeamRAM.Event.choices
    ∃ middle : Memory w, readings middle=tasks.published (Reports.image report (Reports.rebit rows stream) (readings mem)) ∧
      x.val.2.2=Batch.written middle supp count := by
  let tape : ReportTape rows := ⟨_,choices_length pub mac report rows tasks supp count controls bank mem start x⟩
  obtain ⟨fields,room,launch⟩ := start.typed tape
  have inputs := rebit_inputs report report.headers rows (readings mem) tape.val tape.property.symm.le start.headers start.rooms start.apart
  obtain ⟨_,_,_,_,_,_,_,⟨middle,image,writes⟩,unique⟩ := run_image pub mac Y report (Reports.rebit rows tape.val)
    tasks supp count controls (placed.rebit pub Y report rows tasks supp count tape) bank mem original start.ptr
    ((Reports.rebit_length rows tape.val) ▸ start.seed) start.frame start.control
    ((Reports.rebit_length rows tape.val) ▸ start.endHeaders) inputs fields room launch
  have same : x.val.1.flatMap TeamRAM.Event.choices=(Reports.rebit rows tape.val).flatMap Reports.Row.bits := by
    rw [bits_rebit,List.take_of_length_le tape.property.le]
  exact ⟨middle,image,(unique _ _ _ x.property same).2.2.trans writes⟩

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorReportFactors.lean
section

/-! # Numerical value of the actual finite field report continuations

The full native task history is indexed by the matrices guessed at its owned
cells. After each such history the signed compact validators and scalar readers
act on the resulting RAM. The owned cube data survive these histories, so all
of them use the same numerical product of addressed cube entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {w n b h K s : ℕ}

/-- The signed checks on the compact cell inputs, cast to the field and multiplied
by the actual scalar-report readback from the same owned rows. -/
noncomputable def Cells.Inputs.hostFactor (X : Cells.Inputs F) (pub : Arg → Word w) (mem : Memory w) : F :=
  let f := CellDispatch.Frame.ofMemory pub mem
  ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod

namespace TaskReadback

open CellPacket.Supplement

variable (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (N : ℕ)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ)
variable (start : Setup pub mem reports rows tasks supp count controls)
variable {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
variable (original : CubePacket.Prepared Y pub mem) (fields : reports.scalars=Fintype.card F)

section
variable (codec : Cells.Codec)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank mem
local notation "Values" => Matrices F reports.digits rows

include start placed original fields in
/-- Exact field sum of the two final pieces of the assembled positive branch,
beginning immediately before the real report choices. -/
theorem report_factors_for (ticks burst clock : ℕ) (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ E : Values ≃ Hist, (∀ c : Values, ∀ i : Fin rows.length,
      ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N codec ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel (.seq prepareTasks privateReturns) bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i := by
  obtain ⟨decode,physical⟩ := return_equiv pub mac Y reports rows tasks supp count controls bank mem start placed original
  have sized (i : Fin rows.length) : rows[i].bits.length=reports.digits*Fintype.card F := by
    obtain ⟨_,_,_,_,dim⟩ := start.rooms i
    simpa only [fields,Nat.mul_comm] using dim
  let E := (matrixEquiv F reports.digits rows sized).trans decode.symm
  have bits (c : Values) : (matrixEquiv F reports.digits rows sized c).val=(E c).val.1.flatMap TeamRAM.Event.choices := by
    simpa only [E,Equiv.trans_apply,Equiv.apply_symm_apply] using (physical (E c)).1
  refine ⟨E,fun c i => ?_,?_⟩
  · rw [← bits c]
    exact matrixEquiv_read F reports.digits rows sized c i
  · intro X done
    have choices : 1 ≤ clock := by
      have pos : N≠0 := by rintro rfl; norm_num [TeamScales.width,Real.zero_rpow] at oneWord
      exact (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero pos)).trans choiceCap
    let Bnd := Evaluator.BoundedReturns prepareTasks pub mac bank mem ticks burst clock
    let := Fintype.ofFinite Bnd
    have within (c : Values) : Within ticks burst clock (E c).val.1 :=
      ((E c).property.nativeOnly_limits (by decide)).mono (by have := (done c).2.2; omega) (Nat.zero_le _) choices
    let real : Values ≃ Bnd := E.trans ⟨fun x => ⟨x,by simpa only [Equiv.apply_symm_apply] using within (E.symm x)⟩,
      Subtype.val,fun _ => rfl,fun _ => rfl⟩
    rw [boundedWeight_seq,← real.sum_comp,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨cells,src,time⟩ := done c
    have observed := (physical (E c)).2.1
    have after := CubePacket.Prepared.post (X c) cells Y observed src
    change weight pub lib ret fuel prepareTasks bank (E c).val.1 *
        boundedWeight pub lib ret fuel privateReturns (E c).val.2.1 (E c).val.2.2 (ticks-traceCost (E c).val.1) burst clock =
      (X c).hostFactor pub (E c).val.2.2 * ∏ i, Y.scalar i
    rw [weight_native pub lib ret fuel (E c).property (by decide),one_mul]
    exact CellsCube.bounded_prepared_for (X c) Y pub codec (E c).val.2.1 (E c).val.2.2 N _ _ _ cells after wide privateRoom oneWord
      (by omega) wordCap choiceCap

end

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank mem
local notation "Values" => Matrices F reports.digits rows

include start placed original fields in
/-- Exact field sum of the two final pieces of the assembled positive branch,
beginning immediately before the real report choices. -/
theorem report_factors (ticks burst clock : ℕ) (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ E : Values ≃ Hist, (∀ c : Values, ∀ i : Fin rows.length,
      ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel (.seq prepareTasks privateReturns) bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i :=
  report_factors_for pub bank mem N Y reports rows tasks supp count controls start placed original fields .dense
    ticks burst clock wide privateRoom oneWord wordCap choiceCap

end TaskReadback
end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorReportMatrices.lean
section

/-! # Finite field matrices of native report returns

Flattening the actual chronological guesses bijects the report preparer's
returning histories with the tapes of the declared length. Splitting at the
owned-cell boundaries gives one bit-major field matrix per cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM TeamRAM
open TaskReadback (ReportTape Matrices)


variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} {l : Layout} {rows : List Row}
variable (start : Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
local notation "Hist" => Returns prepareReports pub mac s m

include start

private theorem cover (x : Hist) :
    let bs := x.val.1.flatMap Event.choices
    bs.length = capacity rows ∧ TraceOK x.val.1 bs x.val.1.length ∧
      traceCost x.val.1 ≤ setup.slots+ticks rows ∧ readings x.val.2.2 = image l (rebit rows bs) (readings m) :=
  prepare_cover pub mac s m l rows start.ptr start.seed start.frame start.control start.endHeaders
    start.headers start.rooms start.apart x.property

/-- Recover the chronological report guesses from a native return. Their length
is fixed by the owned-cell headers, including when the directory is empty. -/
def Start.returnTape (x : Hist) : ReportTape rows := ⟨_,(cover start mac s x).1⟩

private theorem bijective : Function.Bijective (start.returnTape mac s) := by
  constructor
  · intro x y eq
    obtain ⟨trace,bank,mem⟩ := prepare_unique x.property y.property (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext trace (Prod.ext bank mem))
  · intro tape
    have len := rebit_length rows tape.val
    have input := rebit_inputs l l.headers rows (readings m) tape.val tape.property.symm.le
      start.headers start.rooms start.apart
    obtain ⟨es,t,mt,run,tr,_,_⟩ := prepare_run pub mac s m l (rebit rows tape.val)
      start.ptr (len ▸ start.seed) start.frame start.control (len ▸ start.endHeaders) input
    refine ⟨⟨(es,t,mt),run⟩,Subtype.ext ?_⟩
    change es.flatMap Event.choices = tape.val
    rw [tr.2.1,bits_rebit,List.take_of_length_le tape.property.le]

/-- Each tape of the physical length gives exactly one complete native return. -/
noncomputable def Start.tapeEquiv : ReportTape rows ≃ Hist :=
  (Equiv.ofBijective _ (bijective start mac s)).symm

variable (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F)

include fields

/-- Every owned header reserves all binary places of all the field labels. -/
theorem Start.bit_length (i : Fin rows.length) : rows[i].bits.length=l.digits*Fintype.card F := by
  simpa only [fields,Nat.mul_comm] using (start.rooms i).2.2.2.2

/-- All complete native returns, indexed by a bit-major field matrix at every
owned global cell. The return contains the chronological events, final bank
and final memory. -/
noncomputable def Start.matrixEquiv : Matrices F l.digits rows ≃ Hist :=
  (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields)).trans (start.tapeEquiv mac s)

/-- The trace has exactly the matrix tape's choices, positive signs and the
native time bound. The output memory is the full chronological write image. -/
theorem Start.matrixEquiv_spec (c : Matrices F l.digits rows) :
    let x := start.matrixEquiv mac s F fields c
    let bs := (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c).val
    TraceOK x.val.1 bs x.val.1.length ∧ traceCost x.val.1 ≤ setup.slots+ticks rows ∧
      readings x.val.2.2 = image l (rebit rows bs) (readings m) := by
  intro x bs
  have tape := (start.tapeEquiv mac s).symm_apply_apply
    (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c)
  have eq : x.val.1.flatMap Event.choices = bs := congrArg Subtype.val tape
  simpa only [eq] using (cover start mac s x).2

/-- Read the matrix of any genuine report return directly from its own events,
in the chronological owned-row order seen by the field evaluator. -/
theorem Start.matrixEquiv_recover (x : Hist) (i : Fin rows.length) :
    ((rebit rows (x.val.1.flatMap Event.choices))[i.val]'(by simp)).bits =
      FiniteScalarRounds.stream F ((start.matrixEquiv mac s F fields).symm x i) := by
  let c := (start.matrixEquiv mac s F fields).symm x
  have eq := (start.matrixEquiv_spec mac s F fields c).1.2.1
  simp only [c,Equiv.apply_symm_apply] at eq
  rw [eq]
  exact TaskReadback.matrixEquiv_read ..

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorReportMatrixReadback.lean
section

/-! # Physical readback of the finite report matrices

At each owned global cell the returned memory contains the common report
length, two cleared supplemental counters, and one bit for every field label
and binary place. Later owned rows write disjoint physical locations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamRAM

open private reportBits_eq from OAI.Computability.BorderVNP.FiniteDiagonalCellTraceUnique

private theorem image_readback_at (l : Layout) (rows : List Row) (mem : ℕ → ℕ) (i : Fin rows.length)
    (sep : rows[i].Separated l)
    (later : ∀ j : Fin rows.length, i < j → ∀ a, ¬ rows[i].Outside l a → rows[j].Outside l a) :
    let mt := image l rows mem
    let r := rows[i]
    mt (l.tails+r.number) = r.bits.length ∧ mt (l.counters+2*r.number) = 0 ∧
      mt (l.counters+2*r.number+1) = 0 ∧ ∀ k : Fin r.bits.length, mt (r.start+k.val) = r.bits[k].toNat := by
  have split : rows.take i.val ++ rows[i.val] :: rows.drop (i.val+1) = rows := by
    rw [List.getElem_cons_drop i.isLt,List.take_append_drop]
  have endAt := final_readback l (rows.take i.val) (rows.drop (i.val+1)) rows[i.val] mem sep
  rw [split] at endAt
  apply endAt
  intro z hz a h
  obtain ⟨j,rfl⟩ := List.get_of_mem hz
  have lim := j.isLt.trans_eq (show (rows.drop (i.val+1)).length = rows.length-(i.val+1) by simp)
  let k : Fin rows.length := ⟨i.val+1+j.val,by omega⟩
  have lt : i < k := by change i.val < i.val+1+j.val; omega
  simpa only [List.get_eq_getElem,List.getElem_drop,Fin.getElem_fin,k,Fin.val_mk] using later k lt a h

private theorem Row.SameShape.outside {r s : Row} (same : r.SameShape s) (l : Layout) (a : ℕ) :
    r.Outside l a ↔ s.Outside l a := by
  obtain ⟨number,base,canonical,length⟩ := same
  simp only [Row.Outside,Row.start,number,base,canonical,length]

private theorem Row.SameShape.separated {r s : Row} (same : r.SameShape s) (l : Layout) :
    r.Separated l ↔ s.Separated l := by
  obtain ⟨number,base,canonical,length⟩ := same
  simp only [Row.Separated,Row.start,number,base,canonical,length]

private theorem stream_at {F : Type*} [Fintype F] {d : ℕ} (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (v : FiniteScalarRounds.Index F) (k : Fin d) :
    (FiniteScalarRounds.stream F c)[(finProdFinEquiv (k,v)).val]'(by
      rw [FiniteScalarRounds.stream_length]; exact (finProdFinEquiv (k,v)).isLt) = c v k := by
  have stream : FiniteScalarRounds.stream F c = List.ofFn fun j : Fin (d*Fintype.card F) =>
      c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := reportBits_eq c
  simp only [stream,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} {l : Layout} {rows : List Row}

/-- An arbitrary real return preserves every address outside the public row
footprints. Report guesses can alter the words inside each footprint only. -/
theorem Start.output_outside (start : Start pub m l rows) {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (x : Returns prepareReports pub mac s m) (a : ℕ) (outside : ∀ i : Fin rows.length, rows[i].Outside l a) :
    readings x.val.2.2 a = readings m a := by
  let tape := start.returnTape mac s x
  have result := prepare_cover pub mac s m l rows start.ptr start.seed start.frame start.control
    start.endHeaders start.headers start.rooms start.apart x.property
  rw [result.2.2.2]
  apply image_outside
  intro r hr
  obtain ⟨j,rfl⟩ := List.get_of_mem hr
  let i := Fin.cast (rebit_length rows tape.val) j
  exact ((shape rows tape.val tape.property.symm.le i).outside l a).mp (outside i)

/-- The actual output bank of a matrix-indexed return, at the exact physical
addresses belonging to the selected owned cell. The separation hypotheses
concern only the addresses and lengths in the original public rows. -/
theorem Start.matrixEquiv_readback (start : Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F) (c : TaskReadback.Matrices F l.digits rows)
    (i : Fin rows.length) (sep : rows[i].Separated l)
    (later : ∀ j : Fin rows.length, i < j → ∀ a, ¬ rows[i].Outside l a → rows[j].Outside l a) :
    let mt := readings (start.matrixEquiv mac s F fields c).val.2.2
    let r := rows[i]
    mt (l.tails+r.number) = l.digits*Fintype.card F ∧ mt (l.counters+2*r.number) = 0 ∧
      mt (l.counters+2*r.number+1) = 0 ∧ ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val) = (c i v k).toNat := by
  let tape := TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c
  let fresh := rebit rows tape.val
  have len : fresh.length = rows.length := rebit_length ..
  let idx := Fin.cast len.symm i
  have same (j : Fin rows.length) := shape rows tape.val tape.property.symm.le j
  have head : rows[i].SameShape fresh[idx] := same i
  have separated := (head.separated l).mp sep
  have later' (j : Fin fresh.length) (lt : idx < j) (a : ℕ) (h : ¬ fresh[idx].Outside l a) : fresh[j].Outside l a :=
    ((same (Fin.cast len j)).outside l a).mp (later (Fin.cast len j) lt a (fun old => h ((head.outside l a).mp old)))
  have read := image_readback_at l fresh (readings m) idx separated later'
  have bits : fresh[idx].bits = FiniteScalarRounds.stream F (c i) :=
    TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i
  intro mt r
  have output : mt = image l fresh (readings m) := (start.matrixEquiv_spec mac s F fields c).2.2
  rw [output]
  change image l fresh (readings m) (l.tails+rows[i].number) = _ ∧ _
  have num : r.number = fresh[idx].number := head.1
  have beg : r.start = fresh[idx].start := congrArg₂ Nat.add head.2.1 head.2.2.1
  refine ⟨(congrArg (fun n => image l fresh (readings m) (l.tails+n)) num).trans
    (read.1.trans (head.2.2.2.symm.trans (start.bit_length F fields i))),?_,?_,?_⟩
  · rw [num]; exact read.2.1
  · rw [num]; exact read.2.2.1
  · intro v k
    let j := finProdFinEquiv (k,v)
    have size : j.val < fresh[idx].bits.length := by rw [bits,FiniteScalarRounds.stream_length]; exact j.isLt
    have bit := read.2.2.2 ⟨j.val,size⟩
    rw [beg,bit]
    have value := congrArg (fun bs : List Bool => bs[j.val]?) bits
    rw [List.getElem?_eq_getElem size,List.getElem?_eq_getElem (by rw [FiniteScalarRounds.stream_length]; exact j.isLt)] at value
    exact congrArg Bool.toNat ((Option.some.inj value).trans (stream_at (c i) v k))

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorControlReportMatrix.lean
section

/-! # Scalar reports at the original controlled receive banks

Every native scalar-report return preserves the previously delivered input of
each owned cell. Its fresh matrix follows that prefix in the global cell's
allocated receive bank. Both the lower public words and the later four-word
and six-word directories survive the report stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation

variable {w scalars digits : ℕ} {ctl : CellControlRows.Layout} {source : ℕ → ℕ}
variable {pre : BeforeTasks} {banks : CellBanks.Layout} {pub : Arg → Word w} {m : Memory w}
variable {mac : TeamOpcode.Macros w 8} {s : Bank w}
local notation "rows" => controlRows ctl source scalars digits
local notation "l" => allocatedLayout pre ctl.frame ctl.control scalars digits
local notation "Hist" => Returns prepareReports pub mac s m
variable (start : Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits)
  (controlRows ctl source scalars digits))
variable (inBank : ∀ i : Fin (controlRows ctl source scalars digits).length,
  (controlRows ctl source scalars digits)[i].InBank banks)
variable (count : banks.cells ≤ pre.bound.cells) (before : banks.bankStart+banks.cells*banks.stride ≤ pre.start)

include inBank count before in
/-- Recover an arbitrary report return's field matrices at the true global
cell's allocated tail, zero counters, and bit-major receive addresses. -/
theorem control_matrix_readback (F : Type*) [Fintype F] (fields : scalars = Fintype.card F)
    (x : Hist) (i : Fin (rows).length) :
    let r := rows[i]
    let mt := readings x.val.2.2
    let c := (start.matrixEquiv mac s F fields).symm x
    mt (pre.tailWidths+r.number) = digits*Fintype.card F ∧ mt (pre.counters+2*r.number) = 0 ∧
      mt (pre.counters+2*r.number+1) = 0 ∧ ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val) = (c i v k).toNat := by
  let c := (start.matrixEquiv mac s F fields).symm x
  have separated : rows[i].Separated (l) := row_separated_le (inBank i) count before
  have later (j : Fin (rows).length) (lt : i < j) (a : ℕ) (hit : ¬ rows[i].Outside (l) a) : rows[j].Outside (l) a :=
    row_apart_le (inBank i) (inBank j) count before (fun eq => lt.ne (controlRow_injective eq)) a hit
  have seen := start.matrixEquiv_readback mac s F fields c i separated later
  simp only [c,Equiv.apply_symm_apply] at seen
  simpa only [allocatedLayout] using seen

include start inBank before in
/-- All the old canonical bits of this same globally owned cell remain in
its supplied bank, immediately before the newly appended field report. -/
theorem control_matrix_prefix (x : Hist) (i : Fin (rows).length) (j : ℕ) (inside : j < rows[i].canonical) :
    readings x.val.2.2 (rows[i].base+j) = readings m (rows[i].base+j) := by
  apply start.output_outside
  intro k
  exact supplied_outside_of_banks (inBank i) (inBank k) before
    (fun eq => congrArg (fun j : Fin (rows).length => rows[j]) (controlRow_injective eq)) inside

include start inBank before in
/-- All words below the original receive banks survive every possible native
report history, including the public frame, geometry and owner columns there. -/
theorem control_matrix_low (x : Hist) (a : ℕ) (low : a < banks.bankStart) : readings x.val.2.2 a = readings m a := by
  apply start.output_outside
  intro i
  have base := (inBank i).2.1
  have lo : banks.bankStart ≤ rows[i].base := by rw [base]; exact Nat.le_add_right ..
  have tail : pre.tailWidths = pre.start := rfl
  have counts : pre.start ≤ pre.counters := by
    simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  simp only [Row.Outside,Row.start,allocatedLayout]
  omega

include start inBank count before in
/-- The four-word and six-word control tables and all later addresses survive
the report pass even when the public cell reservation has unused entries. -/
theorem control_matrix_directory (x : Hist) (a : ℕ) (high : pre.four ≤ a) : readings x.val.2.2 a = readings m a :=
  start.output_outside x a (fun i => beyond_four_outside_le (inBank i) count before high)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorScalarReportDirectory.lean
section

/-! # Native finite matrices at the allocated owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalResidueRAM

/-- The true scalar report start and receiving banks at the output of the
control publisher, including any unused global cell reservations. -/
structure Directory {w : ℕ} (pub : Arg → Word w) (m : Memory w) (pre : BeforeTasks) (banks : CellBanks.Layout)
    (ctl : CellControlRows.Layout) (source : ℕ → ℕ) (scalars digits : ℕ) : Prop where
  start : Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits) (controlRows ctl source scalars digits)
  inBank : ∀ i : Fin (controlRows ctl source scalars digits).length, (controlRows ctl source scalars digits)[i].InBank banks
  cells : banks.cells ≤ pre.bound.cells
  before : banks.bankStart+banks.cells*banks.stride ≤ pre.start

variable {w scalars digits : ℕ} {pub : Arg → Word w} {m : Memory w} {pre : BeforeTasks} {banks : CellBanks.Layout}
variable {ctl : CellControlRows.Layout} {source : ℕ → ℕ} {s : Bank w} {mac : TeamOpcode.Macros w 8}
variable (d : Directory pub m pre banks ctl source scalars digits) (F : Type*) [Fintype F] (fields : scalars=Fintype.card F)
local notation "rows" => controlRows ctl source scalars digits
local notation "hist" => Returns prepareReports pub mac s m

/-- All native finite report returns are the actual chronological bit-major
matrices. Each returned cell records the exact public tail length, both cleared
counters, and the bit at every allocated scalar address. -/
theorem Directory.matrix_returns :
    let E := d.start.matrixEquiv mac s F fields
    (∀ x : hist, let values := E.symm x
      TraceOK x.val.1 ((TaskReadback.matrixEquiv F digits (rows) (d.start.bit_length F fields)) values).val x.val.1.length ∧
        traceCost x.val.1 ≤ setup.slots+ticks (rows) ∧
        ∀ i : Fin (rows).length,
          ((rebit (rows) (x.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits = FiniteScalarRounds.stream F (values i)) ∧
    (∀ (x : hist) (i : Fin (rows).length), let mt := readings x.val.2.2
      let r := rows[i]
      mt (pre.tailWidths+r.number)=digits*Fintype.card F ∧ mt (pre.counters+2*r.number)=0 ∧
        mt (pre.counters+2*r.number+1)=0 ∧
          ∀ v k, mt (r.start+(finProdFinEquiv (k,v)).val)=((E.symm x) i v k).toNat) := by
  intro E
  constructor
  · intro x values
    have result := d.start.matrixEquiv_spec mac s F fields values
    have he : d.start.matrixEquiv mac s F fields values=x := Equiv.apply_symm_apply E x
    simp only [he] at result
    exact ⟨result.1,result.2.1,fun i => d.start.matrixEquiv_recover mac s F fields x i⟩
  · exact control_matrix_readback d.start d.inBank d.cells d.before F fields

include d

/-- An arbitrary report return retains the whole primary, geometry and owner
region below the receiving banks, including owners of other teams. -/
theorem Directory.low (x : hist) (a : ℕ) (ha : a < banks.bankStart) :
    readings x.val.2.2 a=readings m a := control_matrix_low d.start d.inBank d.before x a ha

/-- The six native header words and every later reserved directory word survive
the scalar report return. -/
theorem Directory.directory_word (x : hist) (a : ℕ) (ha : pre.four ≤ a) :
    readings x.val.2.2 a=readings m a := control_matrix_directory d.start d.inBank d.cells d.before x a ha

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorOwnedContinuation.lean
section

/-! # The true padding branch of the finite-field continuation

After the owned groups have returned, the four physical tests and writers
continue to the report choices and private calls exactly when the padded
ends have their required values. A failed test contributes the empty sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {w dim b h K s : ℕ}
variable (pub : Arg → Word w) (N : ℕ) (bank : Bank w) (mem : Memory w)

/-- The actual instructions following the cube's owned-group table in the assembled branch. -/
def codeFor (tasks : Code) : Code := .seq OpenSuffix.code (.seq tasks privateReturns)

section
variable (codec : Cells.Codec) (tasks : Code)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned_stage (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq tasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) (codeFor tasks))) bank mem ticks burst clock :=
  (reassociate_boundedWeight pub clib cret fuel [CubeDeck.install table,TeamRows.ownedGroups dim b h K s]
    OpenSuffix.code (.seq tasks privateReturns) bank mem ticks burst clock).symm

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected_stage (fail : ¬valid) :
    boundedWeight pub clib cret fuel (codeFor tasks) bank mem ticks burst clock=0 := by
  have no (x : Prefix) : False := fail (((OpenSuffix.run H ready).sound x.val.property).1)
  exact (boundedWeight_seq pub clib OpenSuffix.code (.seq tasks privateReturns) bank mem ticks burst clock cret fuel).trans
    (Finset.sum_eq_zero fun x _ => (no x).elim)

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing_stage (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel (codeFor tasks) bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq tasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock := by
  have test : TestRun pub mac OpenSuffix.code bank mem testCost valid (fun z => z.mem=H.image (pub 0).val (readings mem)) := OpenSuffix.run H ready
  obtain ⟨es,t,mt,run,cost,result⟩ := test.complete pass
  let z : Evaluator.Returns OpenSuffix.code pub mac bank mem := ⟨⟨es,t,mt⟩,run⟩
  have unsigned : OpenSuffix.code.unsigned=true := by decide
  have det : OpenSuffix.code.deterministic=true := by decide
  have cap : Within ticks burst clock es := ⟨cost.trans fits,fun e he => (run.deterministic_extra det e he).le.trans (Nat.zero_le _),
    fun e he => by rw [(run.unsigned_events unsigned e he).1]; exact Nat.zero_le _⟩
  let p : Prefix := ⟨z,cap⟩
  have only (x : Prefix) : x=p := by
    obtain ⟨as,regs,ram⟩ := x.val.property.unique_of_deterministic det run
    exact Subtype.ext (Subtype.ext (Prod.ext as (Prod.ext regs ram)))
  refine ⟨z,result,cost,?_⟩
  let := Fintype.ofFinite Prefix
  rw [codeFor,boundedWeight_seq,Finset.sum_eq_single p]
  · change weight pub clib cret fuel OpenSuffix.code bank es * _ = _
    rw [weight_native pub clib cret fuel run (OpenSuffix.code.nativeOnly_of_unsigned unsigned),one_mul]
  · intro x _ ne
    exact (ne (only x)).elim
  · intro out; exact (out (Finset.mem_univ _)).elim

end

/-- The actual instructions following the cube's owned-group table in the assembled branch. -/
def code : Code := .seq OpenSuffix.code (.seq prepareTasks privateReturns)

section
variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned_for (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq prepareTasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) code)) bank mem ticks burst clock :=
  at_owned_stage pub N bank mem codec prepareTasks table ticks burst clock

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected_for (fail : ¬valid) :
    boundedWeight pub clib cret fuel code bank mem ticks burst clock=0 :=
  rejected_stage (F:=F) pub N bank mem codec prepareTasks H ready ticks burst clock fail

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing_for (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel code bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq prepareTasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock :=
  passing_stage (F:=F) pub N bank mem codec prepareTasks H ready ticks burst clock pass fits
end

local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) clib fuel

/-- Reassociate the actual assembled code at its two native boundaries,
preserving the charged physical histories and all fetched scalar factors. -/
theorem at_owned (table : TableEntry dim b h K s → F) (ticks burst clock : ℕ) :
    boundedWeight pub clib cret fuel (.seq (openCells table) (.seq prepareTasks privateReturns)) bank mem ticks burst clock =
    boundedWeight pub clib cret fuel (.seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups dim b h K s) code)) bank mem ticks burst clock :=
  at_owned_for pub N bank mem .dense table ticks burst clock

variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (ticks burst clock : ℕ)
local notation "valid" => Padding.Layout.Valid (Padding.Layout.fromFrame (Fin.val (pub 0)) (readings mem)) (readings mem)
local notation "testCost" => OpenSuffix.Inputs.cost H (Fin.val (pub 0)) (readings mem)
local notation "Prefix" => Evaluator.BoundedReturns OpenSuffix.code pub mac bank mem ticks burst clock

include ready in
/-- A rejected padding assignment has exactly zero field contribution at every
native resource allowance. -/
theorem rejected (fail : ¬valid) :
    boundedWeight pub clib cret fuel code bank mem ticks burst clock=0 :=
  rejected_for (F:=F) pub N bank mem .dense H ready ticks burst clock fail

include ready in
/-- On valid padded ends the native public suffix has exactly one returning
history, and the report program starts from its true bank and final RAM with
the exact residual clock. -/
theorem passing (pass : valid) (fits : testCost ≤ ticks) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧ traceCost z.val.1 ≤ testCost ∧
      boundedWeight pub clib cret fuel code bank mem ticks burst clock =
        boundedWeight pub clib cret fuel (.seq prepareTasks privateReturns) z.val.2.1 z.val.2.2
          (ticks-traceCost z.val.1) burst clock :=
  passing_for (F:=F) pub N bank mem .dense H ready ticks burst clock pass fits

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorOwnedFactors.lean
section

/-! # The local evaluation of a genuinely returned owned-group assignment

At a passing physical padding assignment, the four public opening stages
have one exact RAM endpoint. The remaining native paths are indexed by the
field-label reports of its owned cells. At that endpoint the source cube
entries are those of the original assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube CellPacket.Supplement
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {w n b h K s : ℕ}
variable (pub : Arg → Word w) (N : ℕ) (bank : Bank w) (mem : Memory w)
variable (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
variable (a : CubeArena.Layout) (reserved : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (Y : CubePacket.Inputs n b h K s F) (original : CubePacket.Prepared Y pub mem)
variable (report : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
variable (supp : ℕ → Batch.Cell) (count controls : ℕ)
variable (openPlace : OpenSuffix.Placement H a reserved (pub 0).val (readings mem))
variable (writePlace : TaskReadback.Placement pub Y report rows tasks supp count a.header.packetBase a.cellBank a.stop deckEnd)
variable (gap : deckEnd ≤ reserved.start)
variable (source : ∀ out : Memory w, readings out=H.image (pub 0).val (readings mem) →
  TaskReadback.Setup pub out report rows tasks supp count controls)
variable (fieldCount : report.scalars=Fintype.card F)

section
variable (codec : Cells.Codec)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Values" => TaskReadback.Matrices F (Reports.Layout.digits report) rows

include ready original openPlace writePlace gap source fieldCount in
/-- Full finite-field multiplier after the owned row program, on its real
passing memory, with the two true charges subtracted from the overall clock. -/
theorem passing_factors_for (ticks burst clock : ℕ)
    (padding : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (time : H.cost (pub 0).val (readings mem) ≤ ticks)
    (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      ∃ E : Values ≃ Evaluator.Returns prepareTasks pub mac z.val.2.1 z.val.2.2,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧
      (∀ c : Values, ∀ i : Fin rows.length,
        ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
          FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N codec ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost z.val.1+traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel code bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i := by
  obtain ⟨z,image,_,suffix⟩ := passing_for (F:=F) pub N bank mem codec H ready ticks burst clock padding time
  have held := original.transfer Y (OpenSuffix.placed_words H a reserved deckEnd Y ready openPlace z.property
    writePlace.ordered.1 writePlace.ordered.2.2.2 gap writePlace.operands)
  obtain ⟨E,bits,factors⟩ := TaskReadback.report_factors_for pub z.val.2.1 z.val.2.2 N Y report rows tasks supp count controls
    (source _ image) writePlace held fieldCount codec (ticks-traceCost z.val.1) burst clock wide privateRoom oneWord wordCap choiceCap
  refine ⟨z,E,image,bits,fun X checked => suffix.trans (factors X ?_)⟩
  intro c
  obtain ⟨cell,locations,clockRoom⟩ := checked c
  exact ⟨cell,locations,by omega⟩

end

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Values" => TaskReadback.Matrices F (Reports.Layout.digits report) rows

include ready original openPlace writePlace gap source fieldCount in
/-- Full finite-field multiplier after the owned row program, on its real
passing memory, with the two true charges subtracted from the overall clock. -/
theorem passing_factors (ticks burst clock : ℕ)
    (padding : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (time : H.cost (pub 0).val (readings mem) ≤ ticks)
    (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ z : Evaluator.Returns OpenSuffix.code pub mac bank mem,
      ∃ E : Values ≃ Evaluator.Returns prepareTasks pub mac z.val.2.1 z.val.2.2,
      readings z.val.2.2=H.image (pub 0).val (readings mem) ∧
      (∀ c : Values, ∀ i : Fin rows.length,
        ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
          FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost z.val.1+traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel code bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i :=
  passing_factors_for pub N bank mem H ready a reserved deckEnd Y original report rows tasks supp count controls
    openPlace writePlace gap source fieldCount .dense ticks burst clock padding time wide privateRoom oneWord wordCap choiceCap

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparseTaskMatrices.lean
section

/-! # The genuine report choices of the complete sparse preparation

The scalar-report producer is followed by the actual fragment writer, stable
bucket, typed table, supplemental splice and sparse exterior emitter. Every
fixed legal report matrix determines one full native return. Every native
return recovers its matrix and the final compressed memory of those stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w}
  {l : Reports.Layout} {rows : List Reports.Row}
  (start : Reports.Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
  (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F)

local notation "Values" => TaskReadback.Matrices F l.digits rows
local notation "first" => Reports.Start.matrixEquiv start mac s F fields
local notation "before" => SignedPrep.beforeTyped
local notation "join" => seqReturnEquiv prepareReports before pub mac s m

variable (X : ∀ c : TaskReadback.Matrices F l.digits rows,
  Inputs pub ((Reports.Start.matrixEquiv start mac s F fields) c).val.2.2)
  (ready : ∀ c, (X c).Ready)

include X ready in
/-- The actual unique five-stage suffix from the report producer's physical
bank and memory. -/
noncomputable def suffixReturn (c : Values) :
    Returns before pub mac ((first) c).val.2.1 ((first) c).val.2.2 :=
  (return_unique (X c) (ready c) mac ((first) c).val.2.1).exists.choose

include X ready in
/-- Genuine choice matrices are in bijection with all native histories of
the real six-stage field task preparation. -/
noncomputable def matrixReturns : Values ≃ Returns prepareSparseTasks pub mac s m := by
  let forward := fun c : Values => (join) ⟨(first) c,suffixReturn start mac s F fields X ready c⟩
  refine Equiv.ofBijective forward ⟨?_,?_⟩
  · intro c d same
    exact (first).injective (congrArg Sigma.fst ((join).injective same))
  · intro full
    obtain ⟨⟨head,tail⟩,back⟩ := (join).surjective full
    obtain ⟨c,rfl⟩ := (first).surjective head
    exact ⟨c,(congrArg (fun v => (join) ⟨(first) c,v⟩) (return_eq _ tail)).trans back⟩

/-- The entire chronology, exact compressed final image, real middle report
image, signed output, and native charge all belong to this same run. -/
theorem matrixReturns_spec (c : Values) :
    let out := matrixReturns start mac s F fields X ready c
    let head := (first) c
    let tail := suffixReturn start mac s F fields X ready c
    let bs := (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c).val
    out.val.1=head.val.1++tail.val.1 ∧ out.val.2=tail.val.2 ∧
    TraceOK out.val.1 bs out.val.1.length ∧
    traceCost out.val.1 ≤ Reports.setup.slots+Reports.ticks rows+(X c).cost ∧
    readings head.val.2.2=Reports.image l (Reports.rebit rows bs) (readings m) ∧
    readings out.val.2.2=(X c).image := by
  let head := (first) c
  let tail := suffixReturn start mac s F fields X ready c
  obtain ⟨earlier,upper,report⟩ := start.matrixEquiv_spec mac s F fields c
  obtain ⟨suffix,lower,done⟩ := return_facts (X c) (ready c) tail
  refine ⟨rfl,rfl,?_,?_,report,done⟩
  · change TraceOK (head.val.1++tail.val.1) _ (head.val.1++tail.val.1).length
    simpa only [List.append_nil,List.length_append] using earlier.append suffix
  · change traceCost (head.val.1++tail.val.1) ≤ _
    rw [Transmission.cost_append]
    exact Nat.add_le_add upper lower

/-- At every actual six-stage endpoint the recovered matrix has exactly the
bit-major report written by the guesser at each real owned row. -/
theorem matrixReturns_bits (c : Values) (i : Fin rows.length) :
    let out := matrixReturns start mac s F fields X ready c
    ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=FiniteScalarRounds.stream F (c i) := by
  intro out
  let get (bs : List Bool) := ((Reports.rebit rows bs)[i.val]'(by simp)).bits
  refine (congrArg get (matrixReturns_spec start mac s F fields X ready c).2.2.1.2.1).trans ?_
  exact TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end
