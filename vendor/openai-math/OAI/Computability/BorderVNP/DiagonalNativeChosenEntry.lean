-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.GeometryOutputPrefix
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.DiagonalNativeBroadcastUnit
import OAI.Computability.BorderVNP.ResidueEntryBudgetFamily
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.PackedBankProfileWidths
import OAI.Computability.BorderVNP.TransmissionChosenPacket

-- OAI/Computability/BorderVNP/DiagonalTallyReportDriver.lean
section

/-! # Traversing the actual compact owned cells and their retained bottom bundles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyOperandArray

/-- Read one word of the public control structure reached through frame slot 92. -/
def readControl (dst : Reg) (n : Fin 256) : Code := .block [.constant 60 n,
  .binary .add 60 2 60,.load dst 60]

/-- Physical layout and initial output cursors, before visiting the first owned cell. -/
def prepareSetup : Code := .block [readFrame 2 60 61 92,readControl 0 17,
  readFrame 1 60 61 90,.constant 60 6,.binary .mul 1 1 60,.binary .add 1 0 1,
  readControl 3 19,readFrame 9 60 61 95,readControl 10 27,readControl 11 22,readFrame 12 60 61 81,
  readControl 17 23,readControl 23 24,.binary .add 23 17 23,
  readControl 20 25,readFrame 30 60 61 44,readControl 31 26,.constant 32 0]

/-- Load a scalar from the current row and advance its public cursor by one word. -/
def consume (cursor dst : Reg) : Code := .block [.load dst cursor,.binary .add cursor cursor 63]

/-- Read the independently prepared six-word owned-cell header. The canonical count
region precedes all weighted use flags, and the private and external cursors differ
by the private assignment prefix. -/
def enterCell : Code := .block [.constant 63 1,.constant 60 6,consume 0 7,
  consume 0 22,consume 0 4,consume 0 15,consume 0 5,consume 0 6,
  .binary .add 24 15 4,.binary .mul 61 10 11,.binary .add 24 24 61,
  .binary .add 22 22 4,.copy 4 22,.binary .mul 5 5 60,.binary .add 5 3 5,
  .binary .mul 6 6 60,.binary .add 6 3 6,readControl 28 12,readControl 61 13,
  .binary .mul 61 7 61,.binary .add 28 28 61,.copy 8 28,.constant 29 0,.constant 21 0]

/-- The six public fields contain an actual delivered source address, clone count,
bottom lane base/stride/capacity, and beginning of the staged lanes. -/
def enterBundle : Code := .block [.constant 63 1,consume 5 16,consume 5 21,consume 5 25,
  consume 5 26,consume 5 27,consume 5 19,.binary .add 16 16 23]

/-- Preserve the packed metadata of every processed bundle until the tally materializer
has performed all its indirect reads. -/
def advancePacked : Code := .block [.load 60 20,.constant 61 3,.binary .mul 60 60 61,
  .constant 61 1,.binary .add 60 60 61,.binary .add 20 20 60]

/-- Decode the delivered positions, write the private checker bindings and the actual
use operands, then reserve the packed fields for their later indirect reads. -/
def bundleKernel : Code := .block [.seq TallySidecar.decode Packing.BottomReports.Writer.program,
  writer .unary,advancePacked]

/-- Read one retained bottom bundle and compile its supplemental records. -/
def bundleReports : Code := .seq enterBundle bundleKernel

/-- Install the true supplement row/word counts and compact tail width for this cell.
Restore the bit cursor to the start of the count-and-use region for the one guess pass. -/
def publishCell : Code := .block [.constant 63 1,readControl 60 14,.constant 61 2,
  .binary .mul 61 61 7,.binary .add 60 60 61,.store 60 29,.binary .add 60 60 63,
  .binary .sub 61 28 8,.store 60 61,.binary .sub 18 22 4,readControl 60 7,
  .binary .add 60 60 7,.store 60 18,.copy 22 4]

/-- Emit the count descriptors and all original-bundle bindings, before sampling the report tail. -/
def cellPrefix : Code := .block [enterCell,writer .count,.whileLt 5 6 bundleReports]

/-- Zero-bundle cells still contain all their genuine gadget count fields. -/
def cellReports : Code := .seq cellPrefix (.seq publishCell guessReports)

/-- The entire native preparation runs before typed task construction and all private calls. -/
def prepareCellReports : Code := .block [prepareSetup,.whileLt 0 1 cellReports,writeFrame 32 60 61 35]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportBundle.lean
section

/-! # Executing the complete native kernel for a delivered bottom bundle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyPacketEmit
open DiagonalTallyBits TallySidecar
open Packing.BottomReports
open private decoded_field from OAI.Computability.BorderVNP.PackedBottomGridBank

/-- Chronological write of the packed metadata, the private checker bindings, and the
actual reference and descriptor tables for all copies of the marked positions. -/
def bundleImage {w : ℕ} (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (H : ℕ) (ps : List Position) (rel : ℕ → ℕ) : ℕ → ℕ :=
  f.image .unary (Writer.write (readings (outputMemory m g.side (words H ps))) g.dst
    (((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record))

/-- All output cursors of the current bundle, including the private-stack report cursor. -/
structure BundleResult (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (n : ℕ) (r : Reg → ℕ) : Prop where
  /-- Persistent decoded metadata immediately after the count and triples. -/
  packed : r 20=f.side+1+3*n
  /-- Compact external use-report pointer after all marked copies. -/
  external : r 22=f.external+f.nrefs .unary
  /-- Corresponding use cursor inside the private macro assignment. -/
  privateUse : r 24=g.useStart+n*g.copies
  /-- Supplemental checker packet cursor, including the zero-padding row. -/
  supplement : r 28=g.dst+9*n+6
  /-- Number of supplemental records, including the padding record. -/
  supplementCount : r 29=g.previousRows+n+1
  /-- Next five-word operand descriptor. -/
  descriptors : r 30=f.descriptors+5*f.nrows .unary
  /-- Next indirect bit-address vector. -/
  refs : r 31=f.refs+f.nrefs .unary
  /-- Accumulated local operand count. -/
  operands : r 32=f.prior+f.nrows .unary

/-- Exact physical execution on a genuine decoded box, with no table of selected rows
in the common advice. The number of copies affects the operand writer and the lane
strides, while the sidecar is read just once per bottom bundle. -/
theorem bundleKernel_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : DiagonalTallyOperandArray.Frame) (g : Writer.Frame)
    (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (load : f.Loaded (readings s)) (lg : g.loaded (.ofWords s m))
    (fit : f.Fits .unary w) (fg : g.Fits w ps.length rel)
    (marks : f.marked=ps.length) (hp : (s 16).val=p) (hh : (s 17).val=H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H<2^w) (sideRoom : g.side+(1+3*ps.length)<2^w)
    (separate : p+(1+3*ps.length)*H ≤ g.side ∨ g.side+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i<ps.length), rel i=ps[i].stagedReportRel)
    (refSep : f.side<f.refs) (descSep : f.side<f.descriptors) :
    ∃ es t mt, Runs pub mac bundleKernel s m es t mt ∧
      traceCost es ≤ TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 H+rowsSetup.slots+
        DiagonalTallyBits.ticks (3*ps.length) H+(28*ps.length+23)+f.cost .unary+advancePacked.slots ∧
      readings mt=bundleImage m f g H ps rel ∧ BundleResult f g ps.length (readings t) := by
  have side : f.side=g.side := load.side.symm.trans lg.1.2.1
  obtain ⟨a,t₁,m₁,r₁,c₁,h₁⟩ := Writer.decode_write_runs pub mac s m g p H ps rel lg fg hp hh hw
    rawRoom sideRoom separate valid raw rows
  have l₁ : f.Loaded (readings t₁) := by
    obtain ⟨a,b,c,d,e,h,i,j,k,l⟩ := load
    constructor <;> first | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans a
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans b
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans c
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans d
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans e
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans h
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans i
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans j
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans k
                          | exact (congrArg Fin.val (r₁.keepsReg (by decide))).trans l
  let before := readings (outputMemory m g.side (words H ps))
  let rows' := ((g.rows rel ps.length)++[g.zeroRow ps.length]).flatMap CellSparse.Packet.record
  have out₁ : readings m₁=Writer.write before g.dst rows' := h₁.image
  have len : rows'.length=9*ps.length+6 := by
    simp [rows',List.flatMap_append,g.rows_words_length,Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  have hdr₁ : (m₁ f.side).val=f.marked := by
    change readings m₁ f.side=_
    rw [out₁,side,Writer.write_outside _ _ _ _ (by rw [len]; have := fg.disjoint; omega),marks]
    have hd := decoded_field m g.side H ps hw valid 0 (by simp [fields])
    simpa [before,readings,fields] using hd
  obtain ⟨b,t₂,m₂,r₂,c₂,h₂,ext,desc,refs,oper⟩ :=
    DiagonalTallyOperandArray.writer_runs f .unary pub mac t₁ m₁ l₁ fit hdr₁
  have img : readings m₂=bundleImage m f g H ps rel := by rw [h₂,out₁]; rfl
  have hdr₂ : (m₂ f.side).val=f.marked := by
    change readings m₂ f.side=_
    rw [h₂,DiagonalTallyOperandArray.Frame.image,written_before _ _ _ descSep,written_before _ _ _ refSep]
    exact hdr₁
  have ptr : (t₂ 20).val=f.side := (congrArg Fin.val (r₂.keepsReg (by decide))).trans l₁.side
  have hs := fit.sideEnd
  have hm := fit.small
  have hwpos : w≠0 := by rintro rfl; simp at hm
  have safe : advancePacked.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [advancePacked,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,ptr,hdr₂,hwpos]; omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := advancePacked.runReadOnly pub mac m₂ t₂ safe
  have pack : readings t₃ 20=f.side+1+3*ps.length := by
    rw [e₃]
    simp [advancePacked,Code.block,Code.evalNat,Function.update,addressOp,readings,ptr,hdr₂,marks]; omega
  refine ⟨_,_,_,r₁.seq (r₂.seq r₃),?_,img,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    omega
  · have keep (j : Reg) (h : advancePacked.keeps j=true) := congrArg Fin.val (r₃.keepsReg h)
    have keep' (j : Reg) (h : (DiagonalTallyOperandArray.writer .unary).keeps j=true) :=
      congrArg Fin.val (r₂.keepsReg h)
    exact ⟨pack,(keep 22 (by decide)).trans ext,
      (keep 24 (by decide)).trans ((keep' 24 (by decide)).trans h₁.useLane),
      (keep 28 (by decide)).trans ((keep' 28 (by decide)).trans h₁.output),
      (keep 29 (by decide)).trans ((keep' 29 (by decide)).trans h₁.count),
      (keep 30 (by decide)).trans desc,(keep 31 (by decide)).trans refs,(keep 32 (by decide)).trans oper⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportModel.lean
section

/-! # Compact cells, their chronological report bits and the emitted operand order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM TallySidecar DiagonalTallyMaterialize
open Packing.BottomReports

/-- Addresses and fixed field dimensions supplied to the owner's traversal. -/
structure ReportLayout where
  /-- Public frame address. -/
  frame : ℕ
  /-- Frame-92 control subdirectory. -/
  control : ℕ
  /-- Beginning of the six-word owned-cell headers. -/
  headers : ℕ
  /-- Beginning of the globally grouped six-word bottom bundle headers. -/
  bundleTable : ℕ
  /-- Number of parameter coordinates before the gadget counts. -/
  parameters : ℕ
  /-- Number of possible gadget IDs, fixed with the shortening identity. -/
  gadgets : ℕ
  /-- Per-gadget count bit width. -/
  countWidth : ℕ
  /-- Scalar width of the delivered private sidecar metadata. -/
  fieldWidth : ℕ
  /-- Reserved one-copy box body length before the separate sidecar. -/
  bodyCap : ℕ
  /-- Address of the literal zero word. -/
  zeroAddr : ℕ
  /-- Tail-width output words indexed by genuine global cell. -/
  tailWidths : ℕ
  /-- Reserved supplemental checker-row arena. -/
  supplement : ℕ
  /-- Address stride of that arena between global cells. -/
  supplementStride : ℕ
  /-- Address of the two supplemental counters per global cell. -/
  counters : ℕ

/-- Persistent physical output cursors across owned cells. -/
structure ReportCursor where
  /-- First unused packed metadata word. -/
  packed : ℕ
  /-- First unused five-word descriptor position. -/
  descriptors : ℕ
  /-- First unused indirect bit-address word. -/
  refs : ℕ
  /-- Number of complete operands already emitted. -/
  prior : ℕ

/-- One immutable site description, its public clone geometry, and the prescribed
use bits of the currently considered expanded assignment. -/
structure ReportBundle where
  /-- The six public physical operands read from the retained-site traversal. -/
  header : BundleHeader
  /-- The actual original factor description in the opaque box prefix. -/
  factors : List CellSparse.Factor
  /-- Listed weighted positions, with immutable one-copy relative staging lanes. -/
  positions : List Position
  /-- One true/false choice for each listed position and each copy, in that order. -/
  uses : Fin (positions.length*header.copies) → Bool

/-- An owned cell and the reports physically guessed before its private call. -/
structure ReportCell (l : ReportLayout) where
  /-- Global cell number in the prepared owned row. -/
  number : ℕ
  /-- Absolute RAM address of the cell's supplied words. -/
  external : ℕ
  /-- Number of original supplied words before the supplement. -/
  supplied : ℕ
  /-- Number of private wires before the supplied wires in the private assignment. -/
  privateWires : ℕ
  /-- First ordinal in the stable globally grouped bottom-bundle array. -/
  first : ℕ
  /-- The cell's actual retained bottom bundles in their native order. -/
  bundles : List ReportBundle
  /-- Checked gadget fields, little-endian per coordinate. -/
  counts : Fin l.gadgets → Fin l.countWidth → Bool

/-- The owned-cell ABI contains every cell, including an empty original-bundle range. -/
def ReportCell.headerWords {l : ReportLayout} (c : ReportCell l) : List ℕ :=
  [c.number,c.external,c.supplied,c.privateWires,c.first,c.first+c.bundles.length]

/-- Number of actual weighted-use bits in this bottom bundle. -/
def ReportBundle.useCount (b : ReportBundle) := b.positions.length*b.header.copies

/-- The exact compact choice stream, with each reported bit guessed once. -/
def ReportCell.bits {l : ReportLayout} (c : ReportCell l) : List Bool :=
  (List.ofFn fun g => List.ofFn (c.counts g)).flatten ++ c.bundles.flatMap (fun b => List.ofFn b.uses)

/-- Exact count-and-use width supplied to the typed task row builder. -/
def ReportCell.tailWidth {l : ReportLayout} (c : ReportCell l) : ℕ :=
  l.gadgets*l.countWidth+(c.bundles.map ReportBundle.useCount).sum

theorem ReportCell.bits_length {l : ReportLayout} (c : ReportCell l) : c.bits.length=c.tailWidth := by
  simp [bits,tailWidth,List.length_flatten,List.map_ofFn,
    Function.comp_def,List.ofFn_const]
  rfl

/-- The per-cell count writer starts immediately after the original supplied inputs. -/
def ReportCell.countFrame {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,0,0,c.external+c.supplied,
    q.descriptors,q.refs,q.prior⟩

/-- A bundle's unary writer uses that site's decoded metadata and the current physical cursors. -/
def ReportBundle.frame (l : ReportLayout) (b : ReportBundle) (q : ReportCursor) (external : ℕ) :
    DiagonalTallyOperandArray.Frame :=
  ⟨l.parameters,l.gadgets,l.countWidth,l.zeroAddr,q.packed,b.positions.length,b.header.copies,
    external,q.descriptors,q.refs,q.prior⟩

/-- Reserve just the emitted words after the gadget block. -/
def ReportCursor.afterCounts (q : ReportCursor) (l : ReportLayout) : ReportCursor :=
  ⟨q.packed,q.descriptors+5*l.gadgets,q.refs+l.gadgets*l.countWidth,q.prior+l.gadgets⟩

/-- Reserve the count header, three fields per mark, and one operand per actual marked copy. -/
def ReportCursor.afterBundle (q : ReportCursor) (b : ReportBundle) : ReportCursor :=
  ⟨q.packed+1+3*b.positions.length,q.descriptors+5*b.useCount,q.refs+b.useCount,q.prior+b.useCount⟩

/-- The immutable source of the given flattened position/copy occurrence. -/
def ReportBundle.source (b : ReportBundle) (i : Fin b.useCount) : Position :=
  b.positions[i.val/b.header.copies]'(by
    have hi := i.isLt
    change i.val<b.positions.length*b.header.copies at hi
    have hp : 0<b.header.copies := by
      by_contra! hz
      have e : b.header.copies=0 := by omega
      simp [e] at hi
    exact (Nat.div_lt_iff_lt_mul hp).mpr hi)

/-- A real emitted use row, with the address of the source parameter and exponent, its
own report bit and the corresponding binary increment. -/
def ReportBundle.operand (b : ReportBundle) (q : ReportCursor) (external : ℕ) (i : Fin b.useCount) :
    Operand :=
  let a := q.packed+3*(i.val/b.header.copies)+1
  unaryOperand a (a+1) (q.refs+i.val) (external+i.val) (b.source i).parameter (b.source i).place (b.uses i)

/-- All chronological uses for the grouped bottom bundles, retaining exact physical addresses. -/
def bundleOperands : List ReportBundle → ReportCursor → ℕ → List Operand
  | [],_,_ => []
  | b::bs,q,a => List.ofFn (b.operand q a) ++ bundleOperands bs (q.afterBundle b) (a+b.useCount)

/-- The actual descriptor order of one owned cell, before the final cube suffix. -/
def ReportCell.operands {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : List Operand :=
  (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) ++
    bundleOperands c.bundles (q.afterCounts l) (c.external+c.supplied+l.gadgets*l.countWidth)

/-- The next owned cell inherits precisely the four advanced global cursors. -/
def ReportCell.after {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) : ReportCursor :=
  c.bundles.foldl ReportCursor.afterBundle (q.afterCounts l)

/-- The physical operand list of all owned cells in native order. -/
def cellOperands {l : ReportLayout} : List (ReportCell l) → ReportCursor → List Operand
  | [],_ => []
  | c::cs,q => c.operands q ++ cellOperands cs (c.after q)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportHeaderRun.lean
section

/-! # Native reads of the six-word cell and bottom-bundle headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA Packing.BottomReports

/-- The invariant frame-wide operands of the two nested scans. -/
def ReportLayout.stable (l : ReportLayout) (r : Reg → ℕ) : Prop :=
  r 2=l.control ∧ r 3=l.bundleTable ∧ r 9=l.parameters ∧ r 10=l.gadgets ∧
  r 11=l.countWidth ∧ r 12=l.zeroAddr ∧ r 17=l.fieldWidth ∧ r 23=l.fieldWidth+l.bodyCap

/-- The four output cursors at the beginning of a cell or bundle. -/
def ReportCursor.loaded (q : ReportCursor) (r : Reg → ℕ) : Prop :=
  r 20=q.packed ∧ r 30=q.descriptors ∧ r 31=q.refs ∧ r 32=q.prior

/-- The independently populated common directory and sparse-writer control scalars. -/
def ReportLayout.seed (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (m : ℕ → ℕ) : Prop :=
  m (l.frame+92)=l.control ∧ m (l.frame+90)=owned ∧ m (l.frame+95)=l.parameters ∧
  m (l.frame+81)=l.zeroAddr ∧ m (l.frame+44)=q.descriptors ∧
  m (l.control+17)=l.headers ∧ m (l.control+19)=l.bundleTable ∧
  m (l.control+22)=l.countWidth ∧ m (l.control+23)=l.fieldWidth ∧ m (l.control+24)=l.bodyCap ∧
  m (l.control+25)=q.packed ∧ m (l.control+26)=q.refs ∧ m (l.control+27)=l.gadgets

/-- The compact header traversal starts with zero prior cell operands. -/
theorem prepareSetup_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (q : ReportCursor) (owned : ℕ) (fp : (pub 0).val=l.frame)
    (zero : q.prior=0) (seed : l.seed q owned (readings m))
    (frame : l.frame+95<2^w) (ctl : l.control+27<2^w) (data : l.headers+6*owned<2^w)
    (raw : l.fieldWidth+l.bodyCap<2^w) :
    ∃ es t, Runs pub mac prepareSetup s m es t m ∧ traceCost es ≤ prepareSetup.slots ∧
      l.stable (readings t) ∧ q.loaded (readings t) ∧
      (t 0).val=l.headers ∧ (t 1).val=l.headers+6*owned := by
  obtain ⟨ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,refs,u⟩ := seed
  simp only [readings] at ctrl num pars zaddr desc heads bundles hc field body packed refs u
  have safe : prepareSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.safeReadOnly,
      Code.evalNat,Function.update,addressOpFits,addressOp,readings,fp,ctrl,num,heads,field,body]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := prepareSetup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change l.stable (readings t) ∧ q.loaded (readings t) ∧ readings t 0=_ ∧ readings t 1=_
  rw [eq]
  simp (config := {decide := true}) [prepareSetup,readControl,readFrame,Code.block,Code.evalNat,
    Function.update,addressOp,readings,fp,ctrl,num,pars,zaddr,desc,heads,bundles,hc,field,body,packed,
    refs,u,ReportLayout.stable,ReportCursor.loaded,zero,Nat.mul_comm 6]

/-- Local cursors immediately after reading the genuine owned header. -/
def ReportCell.entered {l : ReportLayout} (c : ReportCell l) (p : ℕ) (r : Reg → ℕ) : Prop :=
  r 0=p+6 ∧ r 7=c.number ∧ r 4=c.external+c.supplied ∧ r 15=c.privateWires ∧
  r 5=l.bundleTable+6*c.first ∧ r 6=l.bundleTable+6*(c.first+c.bundles.length) ∧
  r 22=c.external+c.supplied ∧ r 24=c.privateWires+c.supplied+l.gadgets*l.countWidth ∧
  r 8=l.supplement+c.number*l.supplementStride ∧ r 28=l.supplement+c.number*l.supplementStride ∧
  r 29=0 ∧ r 21=0

/-- All header arithmetic and native array cursors fit in this cell. -/
def ReportCell.headerFits {l : ReportLayout} (c : ReportCell l) (p w : ℕ) : Prop :=
  l.control+13<2^w ∧ p+6<2^w ∧ c.external+c.supplied<2^w ∧
  c.privateWires+c.supplied+l.gadgets*l.countWidth<2^w ∧
  l.bundleTable+6*(c.first+c.bundles.length)<2^w ∧ l.supplement+c.number*l.supplementStride<2^w

/-- Reading the actual compact row, without consulting the later typed task's extent,
provides the canonical private and external addresses for its own supplement. -/
theorem enterCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : ReportLayout) (c : ReportCell l) (p : ℕ)
    (hp : (s 0).val=p) (hs : l.stable (readings s)) (fit : c.headerFits p w)
    (supp : (m (l.control+12)).val=l.supplement) (stride : (m (l.control+13)).val=l.supplementStride)
    (row : CellPacket.WordsAt (readings m) p c.headerWords) :
    ∃ es t, Runs pub mac enterCell s m es t m ∧ traceCost es ≤ enterCell.slots ∧ c.entered p (readings t) := by
  obtain ⟨ctl,btable,_,u,Hc,_,_,_⟩ := hs
  simp only [readings] at ctl btable u Hc
  obtain ⟨hctl,hend,hext,hprivate,hpast,hsupp⟩ := fit
  have r0 := row ⟨0,by simp [ReportCell.headerWords]⟩
  have r1 := row ⟨1,by simp [ReportCell.headerWords]⟩
  have r2 := row ⟨2,by simp [ReportCell.headerWords]⟩
  have r3 := row ⟨3,by simp [ReportCell.headerWords]⟩
  have r4 := row ⟨4,by simp [ReportCell.headerWords]⟩
  have r5 := row ⟨5,by simp [ReportCell.headerWords]⟩
  simp [ReportCell.headerWords,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterCell.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [enterCell,consume,readControl,Code.block,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,hw,
      Nat.add_assoc,Nat.mul_comm _ 6]
    omega
  obtain ⟨es,t,r,cost,eq⟩ := enterCell.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  rw [eq]
  simp (config := {decide := true}) [ReportCell.entered,enterCell,consume,readControl,Code.block,Code.evalNat,
    Function.update,addressOp,readings,hp,ctl,btable,u,Hc,r0,r1,r2,r3,r4,r5,supp,stride,Nat.add_assoc,
    Nat.mul_comm _ 6]

/-- The public six-word bundle row supplies exactly the addresses and dimensions used by the
private row writer. Its sidecar is at the fixed offset from the *delivered* site address. -/
theorem enterBundle_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (b : BundleHeader) (p skip : ℕ) (hp : (s 5).val=p) (hs : (s 23).val=skip)
    (hend : p+6<2^w) (hraw : b.siteSlot+skip<2^w) (row : CellPacket.WordsAt (readings m) p b.words) :
    ∃ es t, Runs pub mac enterBundle s m es t m ∧ traceCost es ≤ enterBundle.slots ∧
      (t 5).val=p+6 ∧ (t 16).val=b.siteSlot+skip ∧ (t 21).val=b.copies ∧
      (t 25).val=b.boxBase ∧ (t 26).val=b.stride ∧ (t 27).val=b.cap ∧ (t 19).val=b.orig := by
  have r0 := row ⟨0,by simp [BundleHeader.words]⟩
  have r1 := row ⟨1,by simp [BundleHeader.words]⟩
  have r2 := row ⟨2,by simp [BundleHeader.words]⟩
  have r3 := row ⟨3,by simp [BundleHeader.words]⟩
  have r4 := row ⟨4,by simp [BundleHeader.words]⟩
  have r5 := row ⟨5,by simp [BundleHeader.words]⟩
  simp [BundleHeader.words,readings] at r0 r1 r2 r3 r4 r5
  have hw : w≠0 := by rintro rfl; simp at hend
  have safe : enterBundle.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [enterBundle,consume,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,hw,hp,hs,r0,Nat.add_assoc]; omega
  obtain ⟨es,t,r,cost,eq⟩ := enterBundle.runReadOnly pub mac m s safe
  refine ⟨es,t,r,cost,?_⟩
  change readings t 5=_ ∧ readings t 16=_ ∧ readings t 21=_ ∧ readings t 25=_ ∧
    readings t 26=_ ∧ readings t 27=_ ∧ readings t 19=_
  rw [eq]
  simp (config := {decide := true}) [enterBundle,consume,Code.block,Code.evalNat,Function.update,
    addressOp,readings,hp,hs,r0,r1,r2,r3,r4,r5,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportMemory.lean
section

/-! # Chronological memory images of the compact cell report traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyBits TallySidecar Packing.BottomReports
open private decoded_field from OAI.Computability.BorderVNP.PackedBottomGridBank

/-- The decoded sidecar's chronological word writes have exactly the literal natural values. -/
theorem packed_readings {w : ℕ} (m : Memory w) (a H : ℕ) (ps : List Position) (hw : H ≤ w)
    (valid : Fits H ps) :
    readings (outputMemory m a (words H ps))=Writer.write (readings m) a (fields ps) := by
  funext k
  have len : (words H ps).length=(fields ps).length := by simp [words]
  by_cases here : a ≤ k ∧ k<a+(fields ps).length
  · let i : Fin (fields ps).length := ⟨k-a,by omega⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,Writer.write_read]
    exact decoded_field m a H ps hw valid _ i.isLt
  · have ho : k<a ∨ a+(fields ps).length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ ho]
    exact congrArg Fin.val (outputMemory_outside _ _ _ _ (len ▸ ho))

/-- Physical guesses write the specified bit values, once at each consecutive address. -/
theorem guessed_readings {w : ℕ} (m : Memory w) (a : ℕ) (bs : List Bool) (hw : 1<2^w) :
    readings (putBits m a bs)=Writer.write (readings m) a (bs.map Bool.toNat) := by
  funext k
  by_cases here : a ≤ k ∧ k<a+bs.length
  · let i : Fin bs.length := ⟨k-a,by omega⟩
    let j : Fin (bs.map Bool.toNat).length := ⟨i.val,by simp⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,show a+i.val=a+j.val by rfl,Writer.write_read]
    change (putBits m a bs (a+i.val)).val=(bs.map Bool.toNat)[i.val]
    rw [putBits_get,wordBit_val hw,List.getElem_map]
  · have ho : k<a ∨ a+bs.length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ (by simpa using ho)]
    exact congrArg Fin.val (putBits_outside _ _ _ _ ho)

/-- Cursors for one cell's compact tail, its binding packet and the persistent operand arrays. -/
structure LocalReportCursor extends ReportCursor where
  /-- Absolute next use-bit address in the team's supplied array. -/
  external : ℕ
  /-- Corresponding use address in the complete private assignment. -/
  privateUse : ℕ
  /-- Current output position within this cell's supplemental packet. -/
  supplement : ℕ
  /-- Number of supplemental checker records already emitted. -/
  previousRows : ℕ

/-- Exact local state advance from one genuine original bundle. -/
def LocalReportCursor.advance (a : LocalReportCursor) (b : ReportBundle) : LocalReportCursor :=
  ⟨a.toReportCursor.afterBundle b,a.external+b.useCount,a.privateUse+b.useCount,
    a.supplement+9*b.positions.length+6,a.previousRows+b.positions.length+1⟩

/-- One private box's staged lane in the immutable scalar field order. -/
def ReportBundle.relative (b : ReportBundle) (i : ℕ) := ((b.positions[i]?).map Position.stagedReportRel).getD 0

/-- Public strided checker rows emitted for this original bundle. -/
def ReportBundle.rows (b : ReportBundle) (q : LocalReportCursor) : List CellSparse.Record :=
  let f := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  f.rows b.relative b.positions.length ++ [f.zeroRow b.positions.length]

/-- Exact numerical memory image of the native bundle's three distinct outputs. -/
def ReportBundle.image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) : ℕ → ℕ :=
  let packed := Writer.write m q.packed (fields b.positions)
  let checked := Writer.write packed q.supplement ((b.rows q).flatMap CellSparse.Packet.record)
  (b.frame l q.toReportCursor q.external).image .unary checked

/-- The local register contents at the start of a genuine bundle iteration. -/
def LocalReportCursor.ready (q : LocalReportCursor) (l : ReportLayout) (p stop : ℕ) (r : Reg → ℕ) : Prop :=
  l.stable r ∧ q.toReportCursor.loaded r ∧ r 5=p ∧ r 6=stop ∧ r 22=q.external ∧
    r 24=q.privateUse ∧ r 28=q.supplement ∧ r 29=q.previousRows

/-- The scalar address and capacity bounds for the true sidecar and its compact outputs. -/
structure ReportBundle.Input {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p description : ℕ) (m : ℕ → ℕ) : Prop where
  /-- The six-word row produced by the genuine public placement and stable grouping. -/
  header : CellPacket.WordsAt m p b.header.words
  /-- The complete private string, including its actual opaque box and marked site rows. -/
  received : ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors (bits l.fieldWidth b.positions) j).toNat
  /-- The opaque prefix fits in its common reservation. -/
  bodyRoom : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  /-- Actual marked metadata fits in the delivered site slice. -/
  descriptionRoom : l.fieldWidth+l.bodyCap+(bits l.fieldWidth b.positions).length ≤ description
  /-- The site metadata width fits a machine word. -/
  width : l.fieldWidth ≤ w
  /-- All immutable numeric metadata fields fit in their declared bit width. -/
  values : TallySidecar.Fits l.fieldWidth b.positions
  /-- The physical public header fits. -/
  headerEnd : p+6<2^w
  /-- The supplied literal description interval fits. -/
  rawEnd : b.header.siteSlot+description<2^w
  /-- The packed metadata and raw literal intervals are disjoint. -/
  rawPacked : b.header.siteSlot+description ≤ q.packed ∨
    q.packed+1+3*b.positions.length ≤ b.header.siteSlot
  /-- Strided row writer bounds from the actual geometry and immutable marked positions. -/
  rowFit : (b.header.writer q.packed q.privateUse q.supplement q.previousRows).Fits w
    b.positions.length b.relative
  /-- Every indirect address and operand-count update fits. -/
  operandFit : (b.frame l q.toReportCursor q.external).Fits .unary w
  /-- The first packed scalar survives both later output arrays. -/
  outputAfter : q.packed<q.refs ∧ q.packed<q.descriptors

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportBundleStep.lean
section

/-! # Consuming a real retained-site header and its delivered private payload -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyBits TallySidecar Packing.BottomReports

/-- Registers with fixed input data throughout the cell traversal. -/
def stableRegs : List Reg := [2,3,9,10,11,12,17,23]

/-- The layout-wide input registers remain available across native fragments that do not write them. -/
theorem ReportLayout.stable_after {w : ℕ} (l : ReportLayout) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
    (hs : l.stable (readings s)) (kept : stableRegs.all c.keeps=true) : l.stable (readings t) := by
  have eq (j : Reg) (hj : j∈stableRegs) : readings t j=readings s j :=
    congrArg Fin.val (r.keepsReg ((List.all_eq_true.mp kept) j hj))
  simpa only [ReportLayout.stable,eq 2 (by decide),eq 3 (by decide),eq 9 (by decide),eq 10 (by decide),
    eq 11 (by decide),eq 12 (by decide),eq 17 (by decide),eq 23 (by decide)] using hs

/-- Explicit tick allowance charged to one source description and its actual weighted copies. -/
def ReportBundle.cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  enterBundle.slots + (TallySidecar.headerSetup.slots+DiagonalTallyBits.ticks 1 l.fieldWidth+rowsSetup.slots+
  DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth + (28*b.positions.length+23)+
  (b.frame l q.toReportCursor q.external).cost .unary+advancePacked.slots)

/-- One whole bundle iteration consumes the genuine six-word geometry row and opaque site
string. The next cursor state and numerical memory image contain no predicted reads. -/
theorem ReportBundle.runs {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p stop description : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ready : q.ready l p stop (readings s)) (input : b.Input (w := w) l q p description (readings m)) :
    ∃ es t mt, Runs pub mac bundleReports s m es t mt ∧ traceCost es ≤ b.cost l q ∧
      (q.advance b).ready l (p+6) stop (readings t) ∧ readings mt=b.image l q (readings m) := by
  obtain ⟨stable,loaded,ptr,stopReg,ext,priv,supp,rows⟩ := ready
  obtain ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ := stable
  obtain ⟨packed,descs,refs,prior⟩ := loaded
  have data := input.descriptionRoom
  have rawEnd := input.rawEnd
  obtain ⟨a,t₁,r₁,c₁,next,site,copies,base,stride,cap,orig⟩ :=
    enterBundle_runs pub mac s m b.header p _ ptr skip input.headerEnd (by omega) input.header
  let f := b.frame l q.toReportCursor q.external
  let g := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  have keep (j : Reg) (hj : enterBundle.keeps j=true) : readings t₁ j=readings s j :=
    congrArg Fin.val (r₁.keepsReg hj)
  have lf : f.Loaded (readings t₁) := ⟨(keep 9 (by decide)).trans params,(keep 10 (by decide)).trans gadgets,
    (keep 11 (by decide)).trans width,(keep 12 (by decide)).trans zero,(keep 20 (by decide)).trans packed,
    copies,(keep 22 (by decide)).trans ext,(keep 30 (by decide)).trans descs,(keep 31 (by decide)).trans refs,
    (keep 32 (by decide)).trans prior⟩
  have lg : g.loaded (.ofWords t₁ m) := ⟨⟨orig,(keep 20 (by decide)).trans packed,copies,base,stride,cap⟩,
    (keep 24 (by decide)).trans priv,(keep 28 (by decide)).trans supp,(keep 29 (by decide)).trans rows⟩
  have raw := delivered_words m b.header.siteSlot l.fieldWidth l.bodyCap b.factors b.positions
    input.bodyRoom input.descriptionRoom input.received
  have len := bits_length l.fieldWidth b.positions
  have rawRoom : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth<2^w := by
    rw [← Nat.mul_comm,← len]; omega
  have sideRoom := input.operandFit.sideEnd
  change q.packed+1+3*b.positions.length<2^w at sideRoom
  have apart := input.rawPacked
  have rawSep : b.header.siteSlot+l.fieldWidth+l.bodyCap+(1+3*b.positions.length)*l.fieldWidth ≤ q.packed ∨
      q.packed+(1+3*b.positions.length) ≤ b.header.siteSlot+l.fieldWidth+l.bodyCap := by
    rw [← Nat.mul_comm,← len]; omega
  obtain ⟨e,t,mt,r₂,c₂,img,post⟩ := bundleKernel_runs pub mac t₁ m f g _ _ b.positions b.relative lf lg
    input.operandFit input.rowFit rfl (by simpa [Nat.add_assoc] using site) ((keep 17 (by decide)).trans H)
    input.width rawRoom (by change q.packed+(1+3*b.positions.length)<2^w; omega)
    rawSep
    input.values raw (fun i hi => by simp [ReportBundle.relative,List.getElem?_eq_getElem hi])
    input.outputAfter.1 input.outputAfter.2
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,?_⟩
  · rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add c₁ c₂
  · refine ⟨l.stable_after run ⟨ctrl,tab,params,gadgets,width,zero,H,skip⟩ (by decide),
      ⟨post.packed,post.descriptors,post.refs,post.operands⟩,?_,?_,post.external,
      post.privateUse,post.supplement,post.supplementCount⟩
    · exact (congrArg Fin.val (r₂.keepsReg (by decide))).trans next
    · exact (congrArg Fin.val (run.keepsReg (by decide))).trans stopReg
  · rw [img]
    unfold bundleImage ReportBundle.image
    rw [packed_readings _ _ _ _ input.width input.values]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportBundleLoop.lean
section

/-! # Scanning every retained bundle of an owned cell, including empty sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- Chronological memory images from the true ordered bundle section. -/
def bundleImages (l : ReportLayout) : List ReportBundle → LocalReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | b::bs,q,m => bundleImages l bs (q.advance b) (b.image l q m)

/-- Necessary physical input ranges, stated on the explicit numeric write images. -/
def bundleInputs (w : ℕ) (l : ReportLayout) (description : ℕ) :
    List ReportBundle → LocalReportCursor → ℕ → (ℕ → ℕ) → Prop
  | [],_,_,_ => True
  | b::bs,q,p,m => b.Input (w := w) l q p description m ∧
    bundleInputs w l description bs (q.advance b) (p+6) (b.image l q m)

/-- The actual sparse loop visits each original description once and each of its
marked copies once, in the native order. -/
def bundleTicks (l : ReportLayout) : List ReportBundle → LocalReportCursor → ℕ
  | [],_ => 1
  | b::bs,q => 1+b.cost l q+bundleTicks l bs (q.advance b)

/-- Fixed compiled loop for the half-open range named by the six-word cell header. -/
theorem bundleLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (description : ℕ) (bs : List ReportBundle) (q : LocalReportCursor)
    (p : ℕ) (s : Bank w) (m : Memory w)
    (ready : q.ready l p (p+6*bs.length) (readings s))
    (input : bundleInputs w l description bs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 5 6 bundleReports) s m es t mt ∧
      traceCost es ≤ bundleTicks l bs q ∧
      (bs.foldl LocalReportCursor.advance q).ready l (p+6*bs.length) (p+6*bs.length) (readings t) ∧
      readings mt=bundleImages l bs q (readings m) := by
  induction bs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero,List.foldl_nil,bundleTicks,bundleImages] at ready ⊢
    have endLoop : ¬s 5<s 6 := by
      change ¬readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,m,.whileDone endLoop,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],
      ready,rfl⟩
  | cons b bs ih =>
    have tailEnd : p+6*(b::bs).length=(p+6)+6*bs.length := by simp; omega
    have guard : s 5<s 6 := by
      change readings s 5<readings s 6
      rw [ready.2.2.1,ready.2.2.2.1,tailEnd]; omega
    obtain ⟨a,t,mt,r₁,c₁,h₁,m₁⟩ := b.runs l q p _ description pub mac s m ready input.1
    rw [tailEnd] at h₁
    obtain ⟨e,u,mu,r₂,c₂,h₂,m₂⟩ := ih (q.advance b) (p+6) t mt h₁ (m₁ ▸ input.2)
    have r := Runs.whileStep guard r₁ r₂
    refine ⟨_,u,mu,r,?_,?_,?_⟩
    · change 1+traceCost (a++e) ≤ 1+b.cost l q+bundleTicks l bs (q.advance b)
      rw [show traceCost (a++e)=traceCost a+traceCost e from VPVNP.RAMBuckets.cost_append ..]; omega
    · simpa only [List.foldl_cons,tailEnd] using h₂
    · rw [m₂,m₁,bundleImages]

/-- The global descriptor cursors are the ones used in the exact operand list. -/
theorem local_fold_global (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).toReportCursor =
      bs.foldl ReportCursor.afterBundle q.toReportCursor := by
  induction bs generalizing q with
  | nil => rfl
  | cons b bs ih => exact ih (q.advance b)

/-- Only actual marked copies consume the compact use tail. -/
theorem local_fold_external (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).external=q.external+(bs.map ReportBundle.useCount).sum := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih => simp [List.foldl_cons,ih,LocalReportCursor.advance,Nat.add_assoc]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportPublish.lean
section

/-! # Publishing supplemental counters and guessing the actual compact report bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM Packing.BottomReports

/-- Actual terminal register values after the cell's count and bundle writers. -/
structure ReportCell.PublishRegs {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (r : Reg → ℕ) : Prop where
  control : r 2 = l.control
  number : r 7 = c.number
  start : r 4 = c.external+c.supplied
  packet : r 8 = l.supplement+c.number*l.supplementStride
  external : r 22 = q.external
  supplement : r 28 = q.supplement
  rows : r 29 = q.previousRows

/-- Bounds and pointer reads for the terminal three native stores. The tail-directory
pointer is read after both counter stores. -/
structure ReportCell.PublishFit {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (w : ℕ) (m : ℕ → ℕ) : Prop where
  counters : m (l.control+14) = l.counters
  widths : m (l.control+7) = l.tailWidths
  controlEnd : l.control+14 < 2^w
  counterEnd : l.counters+2*c.number+1 < 2^w
  widthEnd : l.tailWidths+c.number < 2^w
  supplementLe : l.supplement+c.number*l.supplementStride ≤ q.supplement
  externalLe : c.external+c.supplied ≤ q.external
  firstClear : l.control+7 ≠ l.counters+2*c.number
  pastClear : l.control+7 ≠ l.counters+2*c.number+1

/-- Memory after installing the record count, its actual scalar payload length, and the
exact number of supplemental bits obtained from the external cursor difference. -/
def ReportCell.publishImage {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (m : ℕ → ℕ) : ℕ → ℕ :=
  let counted := Writer.write m (l.counters+2*c.number)
    [q.previousRows,q.supplement-(l.supplement+c.number*l.supplementStride)]
  Function.update counted (l.tailWidths+c.number) (q.external-(c.external+c.supplied))

/-- The actual bit guesses follow the three scalar stores in chronological order. -/
def ReportCell.finalImage {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ) :=
  Writer.write (c.publishImage q m) (c.external+c.supplied) (c.bits.map Bool.toNat)

/-- Every physical report lane contains its prescribed choice in the complete image. -/
theorem ReportCell.finalBits {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ) :
    CellPacket.WordsAt (c.finalImage q m) (c.external+c.supplied) (c.bits.map Bool.toNat) :=
  Writer.write_read _ _ _

/-- The two counter words and the actual tail width survive the subsequent guesses
when their physical addresses lie outside the compact bit interval. -/
theorem ReportCell.finalCounters {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor) (m : ℕ → ℕ)
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth)
    (separate : l.tailWidths+c.number < l.counters+2*c.number ∨ l.counters+2*c.number+2 ≤ l.tailWidths+c.number)
    (counterGap : l.counters+2*c.number+2 ≤ c.external+c.supplied ∨ q.external ≤ l.counters+2*c.number)
    (widthGap : l.tailWidths+c.number < c.external+c.supplied ∨ q.external ≤ l.tailWidths+c.number) :
    CellPacket.WordsAt (c.finalImage q m) (l.counters+2*c.number)
      [q.previousRows,q.supplement-(l.supplement+c.number*l.supplementStride)] ∧
    c.finalImage q m (l.tailWidths+c.number)=c.tailWidth := by
  have len : (c.bits.map Bool.toNat).length=c.tailWidth := by simp [bits_length]
  constructor
  · intro i
    have hi : i.val<2 := i.isLt
    rw [finalImage,Writer.write_outside _ _ _ _ (by rw [len]; omega),publishImage,
      Function.update_of_ne (by omega)]
    exact Writer.write_read _ _ _ i
  · rw [finalImage,Writer.write_outside _ _ _ _ (by rw [len]; omega),publishImage,Function.update_self,eqEnd]
    omega

private theorem publish_trace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es t mt} (r : Runs pub mac publishCell s m es t mt) :
    TraceOK es [] publishCell.slots := by
  have h := effect_runs pub mac false s m publishCell (by decide)
  obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) h
  simp [publishCell,readControl,Code.block,effect,TraceOK,tick,Code.slots]

/-- Native execution writes both counters and the tail width, resets the bit cursor,
and leaves the exact positive deterministic trace. -/
theorem publishCell_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m)) :
    ∃ es t mt, Runs pub mac publishCell s m es t mt ∧ TraceOK es [] publishCell.slots ∧
      traceCost es=publishCell.slots ∧ readings mt=c.publishImage q (readings m) ∧
      readings t 22=c.external+c.supplied ∧ readings t 18=q.external-(c.external+c.supplied) := by
  let z := NatState.ofWords s m
  obtain ⟨r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉⟩ := regs
  obtain ⟨hc,ht,bc,br,bt,hs,he,clear₁,clear₂⟩ := fit
  change z.reg 2=_ at r₂
  change z.reg 7=_ at r₇
  change z.reg 4=_ at r₄
  change z.reg 8=_ at r₈
  change z.reg 22=_ at r₂₂
  change z.reg 28=_ at r₂₈
  change z.reg 29=_ at r₂₉
  change z.mem (l.control+14)=_ at hc
  change z.mem (l.control+7)=_ at ht
  have hw : w ≠ 0 := by rintro rfl; simp at bc
  have safe : publishCell.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,hw,r₂,r₇,r₄,r₈,r₂₂,r₂₈,
      r₂₉,hc,ht,clear₁,clear₂,bc,br,bt,hs,he]
    omega
  obtain ⟨es,t,mt,r,_,state⟩ := publishCell.runFixed pub mac s m safe
  change NatState.ofWords t mt = publishCell.fixedEval (readings pub) z at state
  have tr := publish_trace pub mac s m r
  refine ⟨es,t,mt,r,tr,(plain_return publishCell (by decide) r).1.trans tr.1,?_,?_,?_⟩
  · change (NatState.ofWords t mt).mem = _
    rw [state]
    simp (config := {decide := true}) [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      ReportCell.publishImage,Writer.write,Function.update,r₂,r₇,r₄,r₈,r₂₂,r₂₈,r₂₉,hc,ht,clear₁,clear₂]
    rfl
  · change (NatState.ofWords t mt).reg 22 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄]
  · change (NatState.ofWords t mt).reg 18 = _
    rw [state]
    simp [publishCell,readControl,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,r₄,r₂₂]

/-- All and only the actual report choices are consumed on this execution. Its counter
stores, compact report image and native tick charge refer to the same path. -/
theorem publishGuess_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : LocalReportCursor)
    (regs : c.PublishRegs q (readings s)) (fit : c.PublishFit q w (readings m))
    (eqEnd : q.external=c.external+c.supplied+c.tailWidth) :
    ∃ es t mt, Runs pub mac (.seq publishCell guessReports) s m es t mt ∧
      TraceOK es c.bits (publishCell.slots+(6*c.bits.length+6)) ∧
      traceCost es=publishCell.slots+(6*c.bits.length+6) ∧ readings mt=c.finalImage q (readings m) ∧
      ∀ j : Reg, j.val<33 → j≠18 → j≠22 → t j=s j := by
  obtain ⟨xs,u,mu,ru,tu,_,mi,hs,hn⟩ := publishCell_runs pub mac s m l c q regs fit
  have he := (s 22).isLt
  change readings s 22 < 2^w at he
  rw [regs.external,eqEnd] at he
  have hl : (u 18).val=c.bits.length := by rw [show (u 18).val=_ from hn,eqEnd,c.bits_length]; omega
  obtain ⟨ys,t,rt,tt,keep⟩ := guessReports_runs pub mac u mu (c.external+c.supplied) c.bits hs hl
    (by rwa [c.bits_length])
  have run := ru.seq rt
  have tr : TraceOK (xs++ys) c.bits (publishCell.slots+(6*c.bits.length+6)) := by
    simpa only [List.nil_append] using tu.append tt
  refine ⟨_,_,_,run,tr,(plain_return _ (by decide) run).1.trans tr.1,?_,?_⟩
  · rw [guessed_readings _ _ _ (by have := fit.controlEnd; omega),mi]
    rfl
  · intro j hj h18 h22
    have kept : ∀ i : Reg, i.val<33 → i≠18 → i≠22 → publishCell.keeps i=true := by decide
    exact (keep j hj).trans (ru.keepsReg (kept j hj h18 h22))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAStageLink.lean
section

/-! # Physically staged instructions of the signed matrix evaluator

The literal and epoch-program loaders, raw data lowering, per-packet finite
table lookup, and tally materialization are part of the static word table.
The remaining group instructions specify the label and ownership computations
and the local scatter and cell argument preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM

/-- Prepare owners, emit original literal and pin delivery rows, and append the
shared selector and crossing lists computed from the declared group widths. -/
def publicGroups (owners shared : Code) : Code :=
  .block [owners, Transmission.DataWriter.program, shared]

/-- Only the true per-packet table lookup and checked per-cell reported data
supply the occurrence counts passed to the native tally stage. -/
def tallied (requests : Code) : Code :=
  .block [requests, DiagonalTallyPacket.packetLookup, DiagonalTallyMaterialize.materialize]

/-- Native staged evaluator, with its ordinary literal frame installation,
Boolean epoch-frame evaluation, concrete transmission-row writer and residue
query evaluator all included in the assembled instruction table. -/
def staged (owners shared arguments requests : Code) : Code :=
  assemble ExtendedFrame.install GeometryAdvice.reconstruct (publicGroups owners shared)
    arguments (tallied requests)

/-- A native path through the staged table runs through the physical loads,
validations and private calls in exactly the order encoded by the assembler. -/
theorem staged_execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {owners shared arguments requests : Code}
    (ho : owners.withoutAccept = true) (hs : shared.withoutAccept = true)
    (ha : arguments.withoutAccept = true) (hr : requests.withoutAccept = true)
    {s : Bank w} {m bits es} :
    let c := staged owners shared arguments requests
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  have data : Transmission.DataWriter.program.withoutAccept = true := by decide
  have packet : DiagonalTallyPacket.packetLookup.withoutAccept = true := by decide
  have reports : DiagonalTallyMaterialize.materialize.withoutAccept = true := by decide
  exact execute_iff (by decide) (by decide)
    (by simp only [publicGroups,Code.block,Code.withoutAccept,ho,data,hs,Bool.and_self]) ha
    (by simp only [tallied,Code.block,Code.withoutAccept,hr,packet,reports,Bool.and_self])

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeExpansionValue.lean
section

/-! # The native expansion as a sum of owned-cell products and checked residues

The pre-call code includes the real geometry reconstruction, public directories and
routing. Its returns determine the live private inputs. Each cell's independent
signed choices factor out of the actual post-call occurrence and tally continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction CellDispatch
open scoped BigOperators Classical

variable {w : ℕ}

/-- All stages that prepare the true cell-call arguments, including the complete route. -/
def prepareExpansion (epochs groups arguments : Code) : Code :=
  .block [epochs,Packing.Directory.ISA.program,groups,route,arguments]

/-- Populate the selected occurrence records and turn their checked subtotals into query bits. -/
def finishExpansion (occurrences : Code) : Code := .seq occurrences DiagonalTallyRAM.complete

private theorem expansion_split (epochs groups arguments occurrences : Code) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (expansionBody epochs groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq (prepareExpansion epochs groups arguments) (.seq callOwnedCells (finishExpansion occurrences))) s m es t mt :=
  Runs.block_append_iff (a := [epochs,Packing.Directory.ISA.program,groups,route,arguments])
    (b := [callOwnedCells,occurrences,DiagonalTallyRAM.complete]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (epochs groups arguments occurrences : Code)

/-- The exact dependent product of the real preparation, private call directory and
final tally paths. No extra machine choices are introduced by the equivalence. -/
noncomputable def expansionReturnEquiv :
    (Σ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      Σ c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2,
      Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2) ≃
    Returns (expansionBody epochs groups arguments occurrences) pub mac s m := by
  let prepare := prepareExpansion epochs groups arguments
  let finish := finishExpansion occurrences
  let e : Returns (.seq prepare (.seq callOwnedCells finish)) pub mac s m ≃
      Returns (expansionBody epochs groups arguments occurrences) pub mac s m :=
    Equiv.subtypeEquivRight (fun _ => (expansion_split epochs groups arguments occurrences).symm)
  exact (Equiv.sigmaCongrRight fun p : Returns prepare pub mac s m => seqReturnEquiv callOwnedCells finish pub mac p.val.2.1 p.val.2.2).trans
    ((seqReturnEquiv prepare (.seq callOwnedCells finish) pub mac s m).trans e)

/-- Event histories and final states under the expansion path correspondence. -/
theorem expansionReturnEquiv_val (p : Returns (prepareExpansion epochs groups arguments) pub mac s m)
    (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
    (z : Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2) :
    (expansionReturnEquiv pub mac s m epochs groups arguments occurrences ⟨p,c,z⟩).val =
      (p.val.1 ++ (c.val.1 ++ z.val.1),z.val.2) := rfl

private theorem finish_det (hd : occurrences.deterministic = true) :
    (finishExpansion occurrences).deterministic = true := by
  simp only [finishExpansion,Code.deterministic,hd,
    show DiagonalTallyRAM.complete.deterministic = true by decide,Bool.and_self]

private theorem finish_sub (hd : occurrences.deterministic = true) :
    Subsingleton (Returns (finishExpansion occurrences) pub mac s m) := by
  constructor
  intro a b
  obtain ⟨he,hs,hm⟩ := a.property.unique_of_deterministic (finish_det occurrences hd) b.property
  exact Subtype.ext (Prod.ext he (Prod.ext hs hm))

/-- The actual post-call tally-and-entry value. Deterministic tally code either rejects
or supplies a unique serialized query to the staged matrix reader. -/
noncomputable def tallyValue (hd : occurrences.deterministic = true) : ℤ :=
  have := finish_sub pub mac s m occurrences hd
  letI := Fintype.ofFinite (Returns (finishExpansion occurrences) pub mac s m)
  ∑ z : Returns (finishExpansion occurrences) pub mac s m,
    pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2

/-- A successful unsigned subtotal and occurrence scan contributes precisely the
entry determined by its true output registers and serialized memory. -/
theorem tallyValue_of_return (hd : occurrences.deterministic = true) (hu : occurrences.unsigned = true)
    {es t mt} (r : Runs pub mac (finishExpansion occurrences) s m es t mt) :
    tallyValue pub mac s m occurrences hd = leadMultiplicity pub mac t mt := by
  let z : Returns (finishExpansion occurrences) pub mac s m := ⟨(es,t,mt),r⟩
  have := finish_sub pub mac s m occurrences hd
  let := Fintype.ofFinite (Returns (finishExpansion occurrences) pub mac s m)
  change (∑ y : Returns _ _ _ _ _, pathWeight y.val.1 * leadMultiplicity pub mac y.val.2.1 y.val.2.2) = _
  rw [Fintype.sum_subsingleton _ z]
  have unsigned : (finishExpansion occurrences).unsigned = true := by
    simp only [finishExpansion,Code.unsigned,hu,show DiagonalTallyRAM.complete.unsigned = true by decide,Bool.and_self]
  have plus : pathWeight es = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simp [(r.unsigned_events unsigned a ha).2,TeamRAM.Sign.value]
  change pathWeight es * _ = _
  rw [plus,one_mul]

/-- Every preparation return selects the corresponding physically addressed finite cell
histories. Their signed sum multiplies one common post-call tally value. -/
theorem expansion_signed_sum (hd : occurrences.deterministic = true)
    (choices : List (Word w) → Finset Outcome) (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : ∀ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    [Fintype (Returns (prepareExpansion epochs groups arguments) pub mac s m)]
    [Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac s m)] :
    (∑ z : Returns (expansionBody epochs groups arguments occurrences) pub mac s m,
      pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2) =
    ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      let f := Frame.ofMemory pub p.val.2.2
      pathWeight p.val.1 * ((∑ es ∈ f.histories pub p.val.2.2 choices, pathWeight es) *
        tallyValue pub mac (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  let Prep := Returns (prepareExpansion epochs groups arguments) pub mac s m
  let Calls (p : Prep) := Returns callOwnedCells pub mac p.val.2.1 p.val.2.2
  let Tally (p : Prep) (c : Calls p) := Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2
  let : ∀ p : Prep, Fintype (Calls p) := fun p =>
    Fintype.ofEquiv _ (cellHistoriesEquiv pub mac p.val.2.1 p.val.2.2 spec frameFit (room p)).symm
  let : ∀ (p : Prep) (c : Calls p), Fintype (Tally p c) := fun p c => by
    have := finish_sub pub mac c.val.2.1 c.val.2.2 occurrences hd
    exact Fintype.ofFinite _
  let e := expansionReturnEquiv pub mac s m epochs groups arguments occurrences
  rw [← e.sum_comp (fun z => pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [Fintype.sum_sigma,← cell_sum_with pub mac p.val.2.1 p.val.2.2 spec frameFit (room p)
    (fun t mt => tallyValue pub mac t mt occurrences hd),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ z : Tally p c, pathWeight (p.val.1 ++ (c.val.1 ++ z.val.1)) *
    leadMultiplicity pub mac z.val.2.1 z.val.2.2) = pathWeight p.val.1 *
      (pathWeight c.val.1 * ∑ z : Tally p c, pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2)
  simp only [Finset.mul_sum,pathWeight,List.map_append,List.prod_append,mul_assoc]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeOwnedProduct.lean
section

/-! # The full native evaluation sum in terms of owned sparse cells

Each fresh substituted index gives one initial pin preparation. Every subsequent
successful argument preparation determines the true cell directory in memory.
Its signed contribution is the owned sparse product times the checked tally
and matrix-entry continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator Pins
open scoped BigOperators Classical

variable {w d h n : ℕ}

/-- Actual sparse inputs for the private directory after argument materialization.
Each owned burst contains the canonical serialized statement and meets its two clocks. -/
structure PreparedCells (d h n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- Local sparse statement and boundary bits per physical row. -/
  cell : ℕ → CellInput
  /-- The burst's end address fits in the machine address space. -/
  span : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    (m ((CellDispatch.Frame.ofMemory pub m).address i+1)).val+(m ((CellDispatch.Frame.ofMemory pub m).address i+2)).val ≤ 2^w
  /-- The burst fits the team's square-root allowance. -/
  cap : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    (m ((CellDispatch.Frame.ofMemory pub m).address i+2)).val ≤ TeamScales.width n (1/2)
  /-- The actual words fetched by each owned call decode to the stated local sparse input. -/
  words : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    TeamRAM.previous m ((CellDispatch.Frame.ofMemory pub m).burst m i) = CompactFrame.pack w (serialized d (cell i).stmt)
  /-- The compiled cell statement fits the fixed generator's stack depth. -/
  depth : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    ((cell i).directory.program (cell i).privateWires).FitsDepth d h
  /-- The complete private tape generator and validator fit the allowed private steps. -/
  clock : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    2*(cell i).allowance w d ≤ n^25

/-- Integer product of the actual sparse directories' private signed sums on this team. -/
noncomputable def PreparedCells.product {pub : Arg → Word w} {m : Memory w} (C : PreparedCells d h n pub m) : ℤ :=
  let f := CellDispatch.Frame.ofMemory pub m
  ((f.ownedRows m 0 f.count).map (fun i => (C.cell i).weight)).prod

/-- The finite private native outcomes on the prepared physical argument banks have
the same signed sum as their exact sparse cell product. -/
theorem PreparedCells.histories {pub : Arg → Word w} {m : Memory w} (C : PreparedCells d h n pub m) (hw : 0 < w) :
    (∑ es ∈ (CellDispatch.Frame.ofMemory pub m).histories pub m (choices (generate d h) n), pathWeight es) = C.product :=
  sparse_directory_sum pub C.cell hw C.span C.cap C.words C.depth C.clock

variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (d h n : ℕ) (epochs groups arguments occurrences : Code)

local notation "mac" => install (generate d h) n routines

/-- Exact end-to-end evaluation-branch sum. The local clocks and addressing hypotheses
concern the physical cell inputs, and no assertion about the final polynomial is needed. -/
theorem evaluate_owned_product {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (hd : occurrences.deterministic = true) (hw : 0 < w) (hf : (pub 0).val+15 < 2^w)
    (room : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2),
      let f := CellDispatch.Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2), PreparedCells d h n pub p.val.2.2)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (z : Returns (expansionBody epochs groups arguments occurrences) pub mac
      (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac z.val.2.1 z.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
    ∑ b : Fin k → Bool, ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2,
      pathWeight p.val.1 * ((C b p).product * tallyValue pub mac
        (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  rw [evaluate_sum pub mac epochs groups arguments occurrences s m pins]
  apply Finset.sum_congr rfl
  intro b _
  rw [expansion_signed_sum pub mac _ _ epochs groups arguments occurrences hd (choices (generate d h) n)
    (mem_choices (generate d h) n routines) hf (room b)]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [(C b p).histories hw]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativePackedProduct.lean
section

/-! # Evaluation with the actual typed cell translator

The generator in the private routine slot is arbitrary here. Its physical packed-row
contract supplies a genuine bounded private execution for each owned cell. This
allows the evaluator to run the concrete typed translator over delivered packet bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator

variable {w : ℕ}

/-- The local cell inputs and the argument words of an installed finite private generator.
The verified generator produces the sparse statement on the exact fetched bytes. -/
structure GeneratedCells (gen : Fragment IO) (n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- The finite sparse input at each actual row of the native directory. -/
  cell : ℕ → CellInput
  /-- Typed payload bits serialized at the actual burst location. -/
  payload : ℕ → List Bool
  /-- The fitted true burst, canonical bytes and private generator execution. -/
  packed : PackedRows (Frame.ofMemory pub m) m gen n payload (fun i => (cell i).stmt.expand [])

/-- The product of all independent private choices on the team's owned rows. -/
noncomputable def GeneratedCells.product {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (C : GeneratedCells gen n pub m) : ℤ :=
  let f := Frame.ofMemory pub m
  ((f.ownedRows m 0 f.count).map (fun i => (C.cell i).weight)).prod

/-- Product formula from the native private machine's true row-generation runs. -/
theorem GeneratedCells.histories {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (C : GeneratedCells gen n pub m) :
    (∑ es ∈ (Frame.ofMemory pub m).histories pub m (choices gen n), pathWeight es) = C.product := by
  unfold pathWeight
  rw [sum_directory pub gen n C.packed]
  unfold product
  congr 1
  apply List.map_congr_left
  intro i _
  exact value_external_directory ..

variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (gen : Fragment IO) (n : ℕ) (epochs groups arguments occurrences : Code)

local notation "mac" => install gen n routines

/-- The native evaluator sum with the physically installed private machine, including
the concrete translator that reads compressed typed cell packets. The sparse product
counts only choices that its actual bounded native runs admit. -/
theorem evaluate_packed_product {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (hd : occurrences.deterministic = true) (hf : (pub 0).val+15 < 2^w)
    (room : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2),
      let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2), GeneratedCells gen n pub p.val.2.2)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (z : Returns (expansionBody epochs groups arguments occurrences) pub mac
      (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac z.val.2.1 z.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
    ∑ b : Fin k → Bool, ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2,
      pathWeight p.val.1 * ((C b p).product * tallyValue pub mac
        (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  rw [evaluate_sum pub mac epochs groups arguments occurrences s m pins]
  apply Finset.sum_congr rfl
  intro b _
  rw [expansion_signed_sum pub mac _ _ epochs groups arguments occurrences hd (choices gen n)
    (mem_choices gen n routines) hf (room b)]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [(C b p).histories]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeChosenEntry.lean
section

/-! # The actual checked tally continuation gives the chosen Fourier matrix entry

The selected reader, the literal board program, the two independent pin arrays and
the serialized exponent arrays all refer to one concrete machine state. Invalid
binary pin encodings give zero under the same physical reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
open scoped Classical BigOperators

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- On the lead team, a genuine completed occurrence and tally run contributes the
entry of the chosen reader at its substituted row, original live column and exact
parameter and gadget exponents. The board program is the one in the native literal. -/
theorem ChosenReader.tallyValue_entry (reader : ChosenReader chart teams r multBits tally W pin)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (occurrences : Code) (det : occurrences.deterministic = true) (unsgn : occurrences.unsigned = true)
    {es post out} (run : Runs pub mac (finishExpansion occurrences) bank mem es post out)
    (lead : out (pub 0).val = 0) (base entry dense row col totals : ℕ) (extension : Fin 81 → Word W)
    (layout : DiagonalResidueRAM.Layout base entry dense
      (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) (Fintype.card (guess reader)) reader.gates W)
    (room : (pub 0).val+30 < 2^W)
    (control : packFrame pub out dense entry (6+3*reader.gates+Fintype.card query))
    (literal : DiagonalTallyBits.WordsAt out dense
      ((reader.nativePacket base entry row col totals extension).entry.map wordBits))
    (rowBits colBits : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : G.Entry ⊕ ι → ℕ)
    (rowImage : ∀ j, out (row+j.val) = wordBit W (rowBits j)) (colImage : ∀ j, out (col+j.val) = wordBit W (colBits j))
    (powers : ∀ (i : Fin h) (j : Fin tally), out (totals+i.val*tally+j.val) = wordBit W ((μ i).testBit j.val))
    (gadgets : ∀ (i : G.Entry ⊕ ι) (j : Fin tally), out (totals+(h+(Fintype.equivFin (G.Entry ⊕ ι) i).val)*tally+j.val) =
      wordBit W ((δ i).testBit j.val))
    (range : ResidueIndex.Fits (chart.pinRadius teams r) (parameterShift μ))
    (widthP : ∀ i, μ i < 2^tally) (multiplicity : ∀ i, δ i < 2^multBits) (widthG : ∀ i, δ i < 2^tally) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    (tallyValue pub mac bank mem occurrences det : ZMod R.p) =
      (codec.decode rowBits).elim 0 fun i => (codec.decode colBits).elim 0 fun j =>
        entryWeight R.p (Module.finBasis (ZMod R.p) chart.E) (chart.pinRadius teams r) (R.p^reader.power)
          (pow_pos R.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice) μ i j
          (∏ l, chart.gadgets l ^ δ l) := by
  intro codec
  rw [tallyValue_of_return pub mac bank mem occurrences det unsgn run,leadMultiplicity,ite_eq_left lead]
  push_cast
  exact reader.counts W pub mac (leadBank pub post out) out base entry dense row col totals layout room control
    literal rowBits colBits μ δ rowImage colImage powers gadgets range widthP multiplicity widthG

/-- The same completed tally on every other team supplies the Boolean unit factor. -/
theorem tallyValue_otherTeam {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (occurrences : Code) (det : occurrences.deterministic = true) (unsgn : occurrences.unsigned = true)
    {es post out} (run : Runs pub mac (finishExpansion occurrences) bank mem es post out) (other : out (pub 0).val ≠ 0) :
    tallyValue pub mac bank mem occurrences det = 1 := by
  rw [tallyValue_of_return pub mac bank mem occurrences det unsgn run,leadMultiplicity,ite_eq_right other]

end Diagonal

end BorderVNP
end Computability
end OAI

end
