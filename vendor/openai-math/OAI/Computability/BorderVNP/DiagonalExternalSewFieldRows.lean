-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellSparseExteriorNative
import OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.CrossingCellBoxRecords
import OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Computability.BorderVNP.PackedCellAddressScatter
import OAI.Computability.BorderVNP.GeometryFrameEncoding

-- OAI/Computability/BorderVNP/CellSparseExteriorBatch.lean
section

/-! # Replacing the live external pointer in the seven-word typed call rows

The original logical cell bank and its report tail stay at their physical
addresses. The scanner reads the compact cell and span directories, encodes
only the true live data at the reserved compressed address, and publishes the
two fields consumed by the subsequent typed initializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode

/-- Absolute pointers of the real compact task table and the sparse argument arenas. -/
structure Layout where
  /-- Base address of the team frame. -/
  frame : ℕ
  /-- Address of the extended geometry control header. -/
  control : ℕ
  /-- Number of compact rows owned by the team. -/
  count : ℕ
  /-- Address of the seven-word task array. -/
  tasks : ℕ
  /-- Address of the six-word owned-cell metadata. -/
  six : ℕ
  /-- Start of the per-cell fragment offset and count pairs. -/
  pairs : ℕ
  /-- Start of the stable fragment descriptor triples. -/
  triples : ℕ
  /-- Start of the reserved compressed external buffers. -/
  compact : ℕ
  /-- Reserved external-buffer words per global cell. -/
  stride : ℕ
  /-- Address of the used external lengths indexed by global cell. -/
  counts : ℕ

/-- The global host ordinal, dense bank and owned section of one typed row. -/
structure Owned where
  /-- Global cell ordinal in the full call directory. -/
  global : ℕ
  /-- Address of its logical supplied bank in team memory. -/
  dense : ℕ
  /-- Index of its first live fragment in the bucket. -/
  first : ℕ
  /-- Live fragment and report data for this cell. -/
  field : Field

/-- The original typed row and six-word header name the same supplied region. -/
structure Owned.Stored (o : Owned) (l : Layout) (i : ℕ) (m : ℕ → ℕ) : Prop where
  number : m (l.six+6*i)=o.global
  width : m (l.six+6*i+2)=o.field.width
  base : m (l.tasks+7*i+2)=o.dense
  size : m (l.tasks+7*i+3)=o.field.width+o.field.tail.length
  start : m (l.pairs+2*o.global)=o.first
  length : m (l.pairs+2*o.global+1)=o.field.spans.length

/-- The finite set of scalar addresses used by the batch row loader. -/
def Owned.addresses (o : Owned) (l : Layout) (i : ℕ) :=
  [l.six+6*i,l.six+6*i+2,l.tasks+7*i+2,l.tasks+7*i+3,l.pairs+2*o.global,l.pairs+2*o.global+1]

/-- Actual compressed field address in this team's workspace. -/
def Owned.dest (o : Owned) (l : Layout) := l.compact+o.global*l.stride

/-- Logical source intervals and staging destinations all lie in machine address space. -/
structure Owned.Fits (o : Owned) (l : Layout) (i w : ℕ) : Prop where
  constants : 7 < 2^w
  header : l.six+6*i+2 < 2^w
  task : l.tasks+7*i+3 < 2^w
  pair : l.pairs+2*o.global+1 < 2^w
  triples : l.triples+3*(o.first+o.field.spans.length) < 2^w
  tail : o.dense+o.field.width+o.field.tail.length < 2^w
  output : o.dest l+o.field.bytes.length < 2^w
  counter : l.counts+o.global < 2^w
  advance : i+1 < 2^w

/-- Numeric memory image of one native compression and publication. -/
def Owned.image (o : Owned) (l : Layout) (i : ℕ) (m : ℕ → ℕ) :=
  let z := putDigits m (o.dest l) o.field.bytes
  let z := Function.update z (l.tasks+7*i+2) (o.dest l)
  let z := Function.update z (l.tasks+7*i+3) o.field.bytes.length
  Function.update z (l.counts+o.global) o.field.bytes.length

/-- Read an indirect sparse arena control word; register 61 retains the actual header. -/
private def controlWord (r : Reg) (offset : Word 8) :=
  Code.block [.constant 63 offset,.binary .add 62 61 63,.load r 62]

/-- Load the ordinary owned-task and six-word bases, bucket starts and reserved
compressed output. The task loop only iterates over physically owned cells. -/
def setup : Code := .block [
  readFrame 40 62 63 90,readFrame 41 62 63 89,readFrame 61 62 63 92,
  controlWord 42 17,controlWord 43 31,controlWord 44 32,controlWord 45 34,
  controlWord 46 35,controlWord 47 36,.constant 48 0,.constant 53 1]

/-- Set the single-cell writer's six input registers from the actual table words. -/
def readOwned : Code := .block [
  .constant 54 6,.binary .mul 54 48 54,.binary .add 54 42 54,.load 50 54,
  .constant 55 2,.binary .add 54 54 55,.load 23 54,
  .constant 54 7,.binary .mul 54 48 54,.binary .add 49 41 54,
  .binary .add 49 49 55,.load 24 49,.binary .add 54 49 53,.load 25 54,
  .binary .add 24 24 23,.binary .sub 25 25 23,
  .binary .mul 54 50 55,.binary .add 54 43 54,.load 56 54,.binary .add 54 54 53,.load 57 54,
  .constant 55 3,.binary .mul 21 56 55,.binary .add 21 44 21,.binary .mul 22 57 55,.binary .add 22 21 22,
  .binary .mul 51 50 46,.binary .add 51 45 51,.copy 20 51,.binary .add 52 47 50]

/-- Publish the encoded external base and length in the original typed row,
plus the actual used length at the sparse-arena count word. -/
def publish : Code := .block [.binary .sub 54 20 51,.store 49 51,.binary .add 49 49 53,
  .store 49 54,.store 52 54,.binary .add 48 48 53]

/-- Compress one genuine cell and advance the compact task row. -/
def step : Code := .seq readOwned (.seq Native.write publish)

/-- The fixed native sparse exterior stage. Invoke it after the supplemental
descriptor prepass and immediately before the true typed initializer. -/
def prepare : Code := .seq setup (.whileLt 48 40 step)

/-- No private choices or premature halts occur in the sparse serialization stage. -/
theorem ordinary : prepare.deterministic=true ∧ prepare.withoutAccept=true := by decide

/-- Registers held across the scan and each invocation of the private-burst writer. -/
def Layout.Ready (l : Layout) (i : ℕ) (s : Reg → ℕ) : Prop :=
  s 40=l.count ∧ s 41=l.tasks ∧ s 42=l.six ∧ s 43=l.pairs ∧ s 44=l.triples ∧ s 45=l.compact ∧
  s 46=l.stride ∧ s 47=l.counts ∧ s 48=i ∧ s 53=1

/-- Live native operands on entry to the RLE writer, including registers retained
for subsequent publication into the current typed row. -/
def Owned.Ready (o : Owned) (l : Layout) (i : ℕ) (s : Reg → ℕ) : Prop :=
  l.Ready i s ∧ s 21=l.triples+3*o.first ∧ s 22=l.triples+3*(o.first+o.field.spans.length) ∧
  s 23=o.field.width ∧ s 24=o.dense+o.field.width ∧ s 25=o.field.tail.length ∧ s 20=o.dest l ∧
  s 49=l.tasks+7*i+2 ∧ s 51=o.dest l ∧ s 52=l.counts+o.global

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorBatchRow.lean
section

/-! # Physical operands and publication for one genuine owned RLE task row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The three frame operands and seven indirect controls read by the native entry. -/
structure Layout.Loaded (l : Layout) (m : ℕ → ℕ) : Prop where
  count : m (l.frame+90)=l.count
  tasks : m (l.frame+89)=l.tasks
  control : m (l.frame+92)=l.control
  six : m (l.control+17)=l.six
  pairs : m (l.control+31)=l.pairs
  triples : m (l.control+32)=l.triples
  compact : m (l.control+34)=l.compact
  stride : m (l.control+35)=l.stride
  counts : m (l.control+36)=l.counts



set_option maxRecDepth 6000 in
/-- Load the installed public controls, including the actual returned owned count. -/
theorem setup_run (s : Bank w) (m : Memory w) (l : Layout) (fp : (pub 0).val=l.frame)
    (loaded : l.Loaded (readings m)) (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ l.Ready 0 (readings t) := by
  obtain ⟨count,table,ctl,six,pairs,triples,compressed,stride,counts⟩ := loaded
  change readings pub 0=l.frame at fp
  have positive : w≠0 := by rintro rfl; simp at frame
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,controlWord,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,fp,ctl,positive]
    omega
  obtain ⟨es,t,run,hc,regs⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨_,_,run,hc,?_⟩
  simp (config := {decide := true}) [Layout.Ready,regs,setup,controlWord,readFrame,Code.block,Code.evalNat,
    addressOp,fp,ctl,count,table,six,pairs,triples,compressed,stride,counts]

set_option maxRecDepth 6000 in
/-- Read the global cell ID, true pair-directory endpoints, dense supplied extent
and report tail from the two physical source tables. -/
theorem readOwned_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (input : o.Stored l i (readings m)) (room : o.Fits l i w) :
    ∃ es t, Runs pub mac readOwned s m es t m ∧ traceCost es ≤ readOwned.slots ∧ o.Ready l i (readings t) := by
  obtain ⟨count,tasks,six,pairs,triples,compact,stride,counts,cursor,one⟩ := ready
  obtain ⟨number,width,base,size,start,spans⟩ := input
  obtain ⟨constants,header,task,pair,ends,tail,output,counter,advance⟩ := room
  unfold Owned.dest at output
  have endEq : l.triples+o.first*3+o.field.spans.length*3=l.triples+3*(o.first+o.field.spans.length) := by ring
  have safe : readOwned.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readOwned,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      tasks,six,pairs,triples,compact,stride,counts,cursor,one,Nat.mul_comm i 6,Nat.mul_comm i 7,
      number,width,base,size,start,spans,Nat.mul_comm o.global 2,Nat.mul_comm o.first 3,
      Nat.mul_comm o.field.spans.length 3]
    omega
  obtain ⟨es,t,run,hc,regs⟩ := readOwned.runReadOnly pub mac m s safe
  refine ⟨_,_,run,hc,?_⟩
  simp (config := {decide := true}) [Owned.Ready,Layout.Ready,Owned.dest,regs,readOwned,Code.block,Code.evalNat,addressOp,
    count,tasks,six,pairs,triples,compact,stride,counts,cursor,one,Nat.mul_comm i 6,Nat.mul_comm i 7,
    number,width,base,size,start,spans,Nat.mul_comm o.global 2,Nat.mul_comm o.first 3,
    Nat.mul_comm o.field.spans.length 3,Nat.mul_add]
  omega

set_option maxRecDepth 6000 in
/-- Both compact task fields and the true encoded count are published. -/
theorem publish_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (task : readings s 49=l.tasks+7*i+2)
    (dest : readings s 51=o.dest l) (counter : readings s 52=l.counts+o.global)
    (cursor : readings s 20=o.dest l+o.field.bytes.length) (room : o.Fits l i w) :
    BoundedRun pub mac publish s m publish.slots (fun z =>
      l.Ready (i+1) z.reg ∧ z.mem=Function.update (Function.update (Function.update (readings m)
        (l.tasks+7*i+2) (o.dest l)) (l.tasks+7*i+3) o.field.bytes.length) (l.counts+o.global) o.field.bytes.length) := by
  obtain ⟨count,tasks,six,pairs,triples,compact,stride,counts,index,one⟩ := ready
  have taskFit := room.task
  have inc := room.advance
  have safe : publish.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [publish,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      NatState.ofWords,addressOp,addressOpFits,task,cursor,dest,index,one]
    omega
  apply (publish.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  simp (config := {decide := true}) [Layout.Ready,publish,Code.block,Code.fixedEval,Code.evalNat,
    NatState.ofWords,addressOp,count,tasks,six,pairs,triples,compact,stride,counts,index,one,task,cursor,dest,counter]

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorBatchRun.lean
section

/-! # Execution of the full owned sparse external input preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Physical state after precisely the first `i` compact task rows have been encoded. -/
def written (l : Layout) (owned : ℕ → Owned) (initial : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => initial
  | i+1 => (owned i).image l i (written l owned initial i)

/-- All operands read by one native iteration, including the addressed interval
data and the raw count-and-use suffix in the original dense physical bank. -/
def Owned.Source (o : Owned) (l : Layout) (i a : ℕ) : Prop :=
  a ∈ o.addresses l i ∨
    (l.triples+3*o.first ≤ a ∧ a < l.triples+3*(o.first+o.field.spans.length)) ∨
    (o.dense+o.field.width ≤ a ∧ a < o.dense+o.field.width+o.field.tail.length) ∨
    ∃ r ∈ o.field.spans, r.source ≤ a ∧ a < r.source+r.bits.length

/-- An address not mutated by this iteration's encoded bits or three publications. -/
def Owned.Outside (o : Owned) (l : Layout) (i a : ℕ) : Prop :=
  (a<o.dest l ∨ o.dest l+o.field.bytes.length ≤ a) ∧
  a≠l.tasks+7*i+2 ∧ a≠l.tasks+7*i+3 ∧ a≠l.counts+o.global

/-- Exact entry-level row, original physical live inputs and every word-fit test. -/
structure Owned.Initial (o : Owned) (l : Layout) (i : ℕ) (m : Memory w) : Prop where
  row : o.Stored l i (readings m)
  inputs : Native.Stored m (l.triples+3*o.first) (o.dense+o.field.width) o.field.spans o.field.tail
  fits : o.Fits l i w
  ordered : Ordered o.field.width 0 o.field.spans
  room : Native.Room w (l.triples+3*o.first) (o.dense+o.field.width) (o.dest l) o.field.bytes.length o.field.spans o.field.tail

/-- Any live address outside earlier result regions has its exact original value. -/
theorem written_preserve (l : Layout) (owned : ℕ → Owned) (m : ℕ → ℕ) {i j : ℕ} (ij : i ≤ j)
    (a : ℕ) (safe : ∀ k, i ≤ k → k < j → (owned k).Outside l k a) :
    written l owned m j a=written l owned m i a := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases last : i=j+1
    · rw [last]
    · obtain ⟨outside,t₁,t₂,ct⟩ := safe j (by omega) (by omega)
      rw [written,Owned.image,Function.update_of_ne ct,Function.update_of_ne t₂,
        Function.update_of_ne t₁,putDigits_outside _ _ _ _ outside]
      exact ih (by omega) fun k hk hk' => safe k hk (by omega)

/-- Transport an original row's verified data through preceding disjoint cell writes. -/
theorem Owned.Initial.congr {l : Layout} {o : Owned} {i : ℕ} {m mt : Memory w} (h : o.Initial l i m)
    (same : ∀ a, o.Source l i a → readings mt a=readings m a) : o.Initial l i mt := by
  have scalar (a : ℕ) (ha : a ∈ o.addresses l i) := same a (.inl ha)
  have hdr := h.row
  have row : o.Stored l i (readings mt) := by
    constructor <;> apply Eq.trans (scalar _ (by simp [Owned.addresses]))
    all_goals first | exact hdr.number | exact hdr.width | exact hdr.base | exact hdr.size | exact hdr.start | exact hdr.length
  refine ⟨row,⟨?_,?_,?_⟩,h.fits,h.ordered,h.room⟩
  · intro j
    have old := h.inputs.rows j
    have atRow (k : ℕ) (hk : k<3) :
        readings mt (l.triples+3*o.first+3*j.val+k) = readings m (l.triples+3*o.first+3*j.val+k) := by
      apply same _ (.inr (.inl ?_))
      have := j.isLt
      omega
    exact ⟨(atRow 0 (by decide)).trans old.logical,(atRow 1 (by decide)).trans old.physical,(atRow 2 (by decide)).trans old.length⟩
  · intro r hr k hk
    exact (same (r.source+k) (.inr (.inr (.inr ⟨r,hr,by omega,by omega⟩)))).trans (h.inputs.sources r hr k hk)
  · intro k hk
    exact (same (o.dense+o.field.width+k) (.inr (.inr (.inl ⟨by omega,by omega⟩)))).trans (h.inputs.reports k hk)

/-- Total per-row allowance, including the counted-loop guard. -/
def Owned.charge (o : Owned) (w : ℕ) := 1+readOwned.slots+(4+Native.ticks w o.field.spans o.field.tail)+publish.slots

private theorem step_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (initial : o.Initial l i m) :
    ∃ es t mt, Runs pub mac step s m es t mt ∧ traceCost es+1 ≤ o.charge w ∧
      l.Ready (i+1) (readings t) ∧ readings mt=o.image l i (readings m) := by
  obtain ⟨a,u,read,ha,caller,ptr,past,logical,tail,num,dst,task,dest,counter⟩ :=
    readOwned_run (pub:=pub) (mac:=mac) s m l o i ready initial.row initial.fits
  have endEq : readings u 22=(l.triples+3*o.first)+3*o.field.spans.length := by rw [past]; ring
  obtain ⟨b,v,mv,write,hb,out⟩ := Native.write_run (pub:=pub) (mac:=mac) u m (l.triples+3*o.first)
    o.field.width (o.dense+o.field.width) o.field.spans o.field.tail (by have := initial.fits.constants; omega)
    ptr endEq logical tail num initial.ordered initial.inputs (dst ▸ initial.room)
  have held (j : Reg) (hj : 40 ≤ j.val) : readings v j=readings u j := congrArg Fin.val (write.keepsReg (Native.keeps_high j hj))
  have keep : l.Ready i (readings v) := by
    simp only [Layout.Ready,held 40 (by decide),held 41 (by decide),held 42 (by decide),held 43 (by decide),
      held 44 (by decide),held 45 (by decide),held 46 (by decide),held 47 (by decide),held 48 (by decide),held 53 (by decide)]
    exact caller
  obtain ⟨c,z,mz,pubRun,hc,done,mem⟩ := publish_run (pub:=pub) (mac:=mac) v mv l o i keep
    ((held 49 (by decide)).trans task) ((held 51 (by decide)).trans dest) ((held 52 (by decide)).trans counter)
    (out.cursor.trans (congrArg (·+o.field.bytes.length) dst)) initial.fits
  have effect : readings mv=putDigits (readings m) (o.dest l) o.field.bytes := out.memory.trans (congrArg (fun d => putDigits _ d _) dst)
  refine ⟨_,_,_,read.seq (write.seq pubRun),?_,done,?_⟩
  · rw [show traceCost (a++(b++c))=traceCost a+(traceCost b+traceCost c) from by simp [traceCost,VPVNP.RAMBuckets.cost_append]]
    dsimp only [Owned.charge]
    omega
  · change readings mz=_ at mem
    rw [mem,effect]; rfl

private theorem loop_run (l : Layout) (owned : ℕ → Owned) (m : Memory w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (i : ℕ) (hi : i ≤ l.count) (s : Bank w) (mi : Memory w)
    (ready : l.Ready i (readings s)) (current : readings mi=written l owned (readings m) i) :
    ∃ es t mt, Runs pub mac (.whileLt 48 40 step) s mi es t mt ∧
      traceCost es ≤ (∑ j ∈ Ico i l.count, (owned j).charge w)+1 ∧ readings mt=written l owned (readings m) l.count := by
  have cursor := ready.2.2.2.2.2.2.2.2.1
  by_cases last : i=l.count
  · have guard : ¬s 48 < s 40 := show ¬readings s 48<readings s 40 by rw [cursor,ready.1,last]; omega
    exact ⟨_,s,mi,.whileDone guard,by change 1≤_; omega,current.trans (congrArg (written l owned (readings m)) last)⟩
  · have lt : i<l.count := by omega
    have guard : s 48<s 40 := show readings s 48<readings s 40 by rwa [cursor,ready.1]
    have input := (initial i lt).congr (mt:=mi) fun a h => by
      rw [current]; exact written_preserve l owned (readings m) (i:=0) (Nat.zero_le i) a (fun k _ hk => safe i lt k hk a h)
    obtain ⟨x,u,mu,run,hx,ready',img⟩ := step_run (pub:=pub) (mac:=mac) s mi l (owned i) i ready input
    have next : readings mu=written l owned (readings m) (i+1) := by rw [img,current,written]
    obtain ⟨y,t,mt,tail,hy,hm⟩ := loop_run l owned m initial safe (i+1) lt u mu ready' next
    refine ⟨_,_,_,.whileStep guard run tail,?_,hm⟩
    change 1+traceCost (x++y) ≤ _
    rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..,sum_eq_sum_Ico_succ_bot lt]
    omega
termination_by l.count-i

/-- The actual frame-driven owned scan, including every write of the compressed
external arguments and their pointers, at a linear cost in the true per-row data. -/
theorem prepare_run (s : Bank w) (m : Memory w) (l : Layout) (owned : ℕ → Owned)
    (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) :
    ∃ es t mt, Runs pub mac prepare s m es t mt ∧
      traceCost es ≤ setup.slots+(∑ i ∈ range l.count, (owned i).charge w)+1 ∧
      readings mt=written l owned (readings m) l.count ∧ (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) := by
  obtain ⟨x,u,head,hx,ready⟩ := setup_run (pub:=pub) (mac:=mac) s m l fp loaded frame header
  obtain ⟨y,t,mt,tail,hy,hm⟩ := loop_run (pub:=pub) (mac:=mac) l owned m initial safe 0 (Nat.zero_le _) u m ready rfl
  have all := head.seq tail
  refine ⟨_,_,_,all,?_,hm,all.unsigned_events (by decide)⟩
  rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at hy
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorTyped.lean
section

/-! # Binding the actual sparse preparation postimage to the typed task initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellPacketEncode

/-- The original descriptor stream, scratch arena, burst and call row are used by
the same initializer. Its two external operands now refer to the actual encoded buffer. -/
def Owned.typed (o : Owned) (l : Layout) (original : TypedBatch.Task) : TypedBatch.Task :=
  { original with cell := { original.cell with externalBase := o.dest l, external := o.field.bytes } }

/-- Every source of the true typed initializer except the separately produced
RLE external array. Includes the actual opaque original-site data. -/
def TypedSources (t : TypedBatch.Task) (a : ℕ) :=
  (t.cell.descriptorBase ≤ a ∧ a<t.cell.descriptorBase+3*t.cell.chunks.length) ∨
  ∃ c ∈ t.cell.chunks, c.base ≤ a ∧ a<c.endSource

/-- Numerically distinct result rows and compact intervals preserve every already
published field and every future initializer read. -/
structure Protected (l : Layout) (owned : ℕ → Owned) (original : ℕ → TypedBatch.Task) : Prop where
  scalar : ∀ i < l.count, ∀ j < l.count, ∀ k ∈ [0,1,4,5,6], (owned j).Outside l j (l.tasks+7*i+k)
  bytes : ∀ i < l.count, ∀ k < (owned i).field.bytes.length, ∀ j < l.count, j ≠ i → (owned j).Outside l j ((owned i).dest l+k)
  self : ∀ i < l.count, ∀ k < (owned i).field.bytes.length, let a := (owned i).dest l+k
    a ≠ l.tasks+7*i+2 ∧ a ≠ l.tasks+7*i+3 ∧ a ≠ l.counts+(owned i).global
  counter : ∀ i < l.count, l.counts+(owned i).global ≠ l.tasks+7*i+2 ∧ l.counts+(owned i).global ≠ l.tasks+7*i+3
  row : ∀ i < l.count, ∀ j < l.count, j ≠ i → ∀ k ∈ [2,3], (owned j).Outside l j (l.tasks+7*i+k)
  original : ∀ i < l.count, ∀ a, TypedSources (original i) a → ∀ j < l.count, (owned j).Outside l j a

variable {w : ℕ}

/-- Every initializer reads exactly its patched row and the physically staged
compact external data. The original geometrical descriptors and their opaque
body sources stay valid through the complete owning-team scan. -/
theorem stored_after (l : Layout) (owned : ℕ → Owned) (original : ℕ → TypedBatch.Task)
    (m mt : Memory w) (post : readings mt=written l owned (readings m) l.count) (safe : Protected l owned original)
    (i : ℕ) (hi : i<l.count) (row : (original i).Stored m l.tasks i)
    (desc : WordsAt (readings m) (original i).cell.descriptorBase (descriptors (original i).cell.chunks))
    (chunks : ∀ c ∈ (original i).cell.chunks, c.Stored (readings m)) :
    ((owned i).typed l (original i)).Stored mt l.tasks i ∧ ((owned i).typed l (original i)).cell.Stored mt := by
  let o := owned i
  let t := original i
  have keep (a : ℕ) (h : ∀ j < l.count, (owned j).Outside l j a) : readings mt a = readings m a := by
    rw [post]; exact written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) _ (fun j _ hj => h j hj)
  have scalar (k : ℕ) (hk : k ∈ [0,1,4,5,6]) : readings mt (l.tasks+7*i+k) = readings m (l.tasks+7*i+k) :=
    keep _ (fun j hj => safe.scalar i hi j hj k hk)
  have later (a : ℕ) (h : ∀ j, i<j → j<l.count → (owned j).Outside l j a) :
      readings mt a = o.image l i (written l owned (readings m) i) a := by
    rw [post]; exact written_preserve l owned (readings m) (i:=i+1) hi a (fun j hj hlt => h j hj hlt)
  have newRow (k : ℕ) (hk : k ∈ [2,3]) := later (l.tasks+7*i+k) (fun j hj hlt => safe.row i hi j hlt hj.ne' k hk)
  have off := safe.counter i hi
  have ptr : readings mt (l.tasks+7*i+2) = o.dest l := by
    rw [newRow 2 (by decide),Owned.image,Function.update_of_ne off.1.symm,Function.update_of_ne (by omega),Function.update_self]
  have num : readings mt (l.tasks+7*i+3) = o.field.bytes.length := by
    rw [newRow 3 (by decide),Owned.image,Function.update_of_ne off.2.symm,Function.update_self]
  have source (a : ℕ) (h : TypedSources t a) := keep a (safe.original i hi a h)
  obtain ⟨a,b,_,_,d,e,f⟩ := row
  refine ⟨⟨(scalar 0 (by decide)).trans a,(scalar 1 (by decide)).trans b,ptr,num,
    (scalar 4 (by decide)).trans d,(scalar 5 (by decide)).trans e,(scalar 6 (by decide)).trans f⟩,
    ⟨?_,?_,?_⟩⟩
  · intro j
    change readings mt (t.cell.descriptorBase+j.val)=_
    have lt := j.isLt.trans_eq (descriptors_length t.cell.chunks)
    rw [source _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩)]
    exact desc j
  · intro c hc
    exact (chunks c hc).congr (fun a h₁ h₂ => source a (.inr ⟨c,hc,h₁,h₂⟩))
  · intro k hk
    have last := later (o.dest l+k) (fun j hj hlt => safe.bytes i hi k hk j hlt hj.ne')
    obtain ⟨d₁,d₂,d₃⟩ := safe.self i hi k hk
    change readings mt (o.dest l+k) = o.field.bytes[k].toNat
    rw [last,Owned.image,Function.update_of_ne d₃,Function.update_of_ne d₂,Function.update_of_ne d₁]
    exact putDigits_read _ _ _ ⟨k,hk⟩

/-- Replacing the two exterior operands supplies the same original private
directory and exactly the encoded suffix specified by the physical driver. -/
theorem Owned.typed_payload (o : Owned) (l : Layout) (t : TypedBatch.Task) (D : CellSparse.Directory) (p : ℕ)
    (packet : t.cell.packet=CellSparse.Packet.bits D p) :
    (o.typed l t).cell.payload = CellSparse.Packet.input D p o.field.bytes := by
  change envelope t.cell.packet o.field.bytes = _
  rw [packet]; rfl

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockTypedInput.lean
section

/-! # Physical typed directory sources after sparse exterior encoding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket CellPacketEncode

/-- The live frame, seven-word sources and argument allocation at the typed
initializer. The stored cell input here uses the physical exterior encoding. -/
structure TypedDirectoryInput {w : ℕ} (pub : Arg → Word w) (m : Memory w) (table count n : ℕ)
    (tasks : ℕ → TypedBatch.Task) (cells : ℕ → CellInput) : Prop where
  /-- The last frame operand fits in a word. -/
  frame : (pub 0).val+90 < 2^w
  /-- The published width is this machine's word width. -/
  width : (m ((pub 0).val+30)).val=w
  /-- The native task table starts at the specified base. -/
  base : (m ((pub 0).val+89)).val=table
  /-- The native table contains exactly the specified owned rows. -/
  length : (m ((pub 0).val+90)).val=count
  /-- Each of the seven source words of each task is addressable. -/
  space : table+7*count ≤ 2^w
  /-- Every typed task has disjoint argument and publication regions. -/
  allocated : TypedBatch.Allocated w table count tasks
  /-- Both its header and its variable argument sections occur at the input addresses. -/
  stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m
  /-- The call and compact data addresses fit. -/
  room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w
  /-- Each selected row names its actual physical payload and fits the burst cap. -/
  placed : TypedBatch.PlacedRows pub m tasks count n cells
  /-- Owner words and directory frame survive typed publication. -/
  control : TypedBatch.ControlLayout pub m tasks count

/-- The actual sparse writer image supplies each rewritten typed row and its
encoded payload. The root frame and original owner words survive, so the
same compact row witnesses apply at the private call directory. -/
theorem typedDirectory_of_sparseImage {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) (original : ℕ → TypedBatch.Task)
    (D : ℕ → Directory) (privateWires : ℕ → ℕ) (external : ℕ → SparseExterior.Field)
    (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m)) (frame : l.frame+92 < 2^w)
    (post : readings mt=SparseExterior.written l owned (readings m) l.count)
    (clearRows : SparseExterior.Protected l owned original) (width : readings m (l.frame+30)=w)
    (prior : ∀ i < l.count, (original i).Stored m l.tasks i ∧
      WordsAt (readings m) (original i).cell.descriptorBase (descriptors (original i).cell.chunks) ∧
      ∀ c ∈ (original i).cell.chunks, c.Stored (readings m))
    (registers : ∀ i < l.count, ∀ k ∈ [0,14,15,30,89,90], (owned i).Outside l i (l.frame+k))
    (owners : ∀ i < l.count, ∀ j < (Frame.ofMemory pub m).count, (owned i).Outside l i ((Frame.ofMemory pub m).address j)) :
    let tasks := fun i => (owned i).typed l (original i)
    let f := Frame.ofMemory pub m
    l.tasks+7*l.count ≤ 2^w → TypedBatch.Allocated w l.tasks l.count tasks →
    (∀ j < l.count, (tasks j).callRow+2 < 2^w ∧ (tasks j).cell.Room w) → TypedBatch.ControlLayout pub m tasks l.count →
    (∀ i < f.count, readings m (f.address i)=f.team → ∃ j < l.count, (original j).callRow=f.address i ∧
      (original j).cell.packet=Packet.bits (D i) (privateWires i) ∧ (owned j).field=external i) →
    (∀ j < l.count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) →
    TypedDirectoryInput pub mt l.tasks l.count n tasks (fun i => ⟨D i,privateWires i,(external i).bytes⟩) ∧
      Frame.ofMemory pub mt=f ∧ (∀ i < f.count, mt (f.address i)=m (f.address i)) := by
  intro tasks f space allocation room control ordinals cap
  have unchanged (a : ℕ) (clear : ∀ i < l.count, (owned i).Outside l i a) : mt a=m a := by
    apply Fin.ext
    change readings mt a = readings m a
    rw [post]
    exact SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) a (fun j _ hj => clear j hj)
  have fld (k : ℕ) (hk : k ∈ [0,14,15,30,89,90]) : mt ((pub 0).val+k)=m ((pub 0).val+k) :=
    unchanged _ (fun i hi => fp ▸ registers i hi k hk)
  have ff : Frame.ofMemory pub mt=f := by
    simp only [f,Frame.ofMemory,show mt (pub 0).val=m (pub 0).val from fld 0 (by decide),fld 14 (by decide),fld 15 (by decide)]
  have own (i : ℕ) (hi : i < f.count) : mt (f.address i)=m (f.address i) :=
    unchanged _ fun j hj => owners j hj i hi
  have live : ∀ i < l.count, (tasks i).Stored mt l.tasks i ∧ (tasks i).cell.Stored mt := by
    intro i hi
    obtain ⟨row,desc,chunks⟩ := prior i hi
    exact SparseExterior.stored_after l owned original m mt post clearRows i hi row desc chunks
  have ctl : TypedBatch.ControlLayout pub mt tasks l.count := ⟨control.frame,fun j hj i hi => by
    rw [ff] at hi ⊢; exact control.owners j hj i hi⟩
  have placed : TypedBatch.PlacedRows pub mt tasks l.count n (fun i => ⟨D i,privateWires i,(external i).bytes⟩) := by
    refine ⟨?_,cap⟩
    intro i hi belongs
    rw [ff] at hi belongs ⊢
    rw [own i hi] at belongs
    obtain ⟨j,hj,address,packet,field⟩ := ordinals i hi belongs
    refine ⟨j,hj,address,?_⟩
    rw [←field]
    exact (owned j).typed_payload l (original j) (D i) (privateWires i) packet
  refine ⟨⟨by rw [fp]; omega,?_,?_,?_,space,allocation,live,room,placed,ctl⟩,ff,own⟩
  · rw [fld 30 (by decide),fp]; exact width
  · rw [fld 89 (by decide),fp]; exact loaded.tasks
  · rw [fld 90 (by decide),fp]; exact loaded.count

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorBudget.lean
section

/-! # Valid sparse exterior bursts obey the original native square-root and tape budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open Filter TeamScales CellMacro CellMacro.Generator CellSparse
open private compact_digits small_width from OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec

/-- Word count and true transition cutoff for each physical compressed external burst. -/
def PrivateCallsAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w p U : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0<w → w≤n →
    ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
    (∀ z ∈ f.spans, 0<z.bits.length) →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
    (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
    (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
    (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ width n (1/2) ∧ clock w D p f ≤ n^25

private theorem spans_size (ss : List Span) (width pos : ℕ) (ordered : Ordered width pos ss) :
    pos+(ss.map (fun s => s.bits.length)).sum ≤ width := by
  induction ss generalizing pos with
  | nil => simpa [Ordered] using ordered
  | cons s ss ih =>
    have h := ih s.stop ordered.2
    have start := ordered.1
    simp only [List.map_cons,List.sum_cons,Span.stop] at h ⊢
    omega

private theorem span_count (ss : List Span) (positive : ∀ s ∈ ss, 0<s.bits.length) :
    ss.length ≤ (ss.map fun s => s.bits.length).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have a := positive s List.mem_cons_self
    have b := ih (fun x hx => positive _ (List.mem_cons_of_mem _ hx))
    simp; omega

/-- Per-cell compact payload, using the binary width of actual gaps and avoiding
an extra factor of the external RAM word width on the square-root probe bound. -/
theorem Field.bytes_le (e : Field) {E L : ℕ} (bound : e.width+e.tail.length ≤ E) (digits : e.width.size ≤ L)
    (ordered : Ordered e.width 0 e.spans) (positive : ∀ s ∈ e.spans, 0<s.bits.length) :
    e.bytes.length ≤ 8*(E+1)*(L+1) := by
  have length := encode_length e.tail e.spans ordered (Nat.lt_size_self e.width)
  have total := spans_size e.spans e.width 0 ordered
  have count := (span_count e.spans positive).trans (by simpa only [Nat.zero_add] using total)
  have product := Nat.mul_le_mul (show 2*e.width.size+4 ≤ 4*(L+1) by omega)
    (show e.spans.length+1 ≤ E+1 by omega)
  have paid : E ≤ (E+1)*(L+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  change (encode e.width e.tail 0 e.spans).length ≤ _
  rw [show 4*(L+1)*(E+1)=4*((E+1)*(L+1)) by ring] at product
  rw [Nat.mul_assoc]
  omega

/-- With the genuine typed-directory compiler and RLE restorer installed,
the same uniform `n^(1/2)` word and `n^25` transition bounds follow from the
local expanded dimensions. This covers arbitrary gap positions and report bits. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p U : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      M ≤ width n (1/5) → E ≤ width n (1/4) → 0<w → w≤n →
      ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
      (∀ s ∈ f.spans, 0<s.bits.length) →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ width n (1/2) ∧ clock w D p f ≤ n^25 := by
  obtain ⟨K,g,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let e := max 1 (max j g)
  let W := B+2
  let P := (8*A+4)*(4*W+4)+9
  let C := K+42*P+140
  obtain ⟨ω,hω,physical⟩ := eventually_compiled_load_log A C e
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n budget hn
  intro r M E w p U hr batch hM hE hw hwn D f he order positive static compact rec report mass raw rawDigits fmt tabs widths
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := logWidth r n+1
  have x1 : 1≤X := by dsimp [X]; omega
  have l1 : 1≤L := by dsimp [L]; omega
  have y1 : 1≤Y := by dsimp [Y]; omega
  have pow1 : 1 ≤ L^e := Nat.one_le_pow _ _ l1
  have powL : L ≤ L^e := by simpa using Nat.pow_le_pow_right l1 (le_max_left 1 (max j g))
  have hJ := Nat.pow_le_pow_right l1 ((le_max_left j g).trans (le_max_right 1 _))
  have hG : L^g ≤ L^e := Nat.pow_le_pow_right l1 ((le_max_right j g).trans (le_max_right 1 _))
  have mn := hM.trans (small_width hn _ (by norm_num))
  have en := hE.trans (small_width hn _ (by norm_num))
  have cubic := compact_digits hr mn en
  have work := compile D p M E U (4*X^3) L l1 static mass raw rawDigits compact (by simpa only [pow_one,X,L] using cubic) fmt tabs widths
  have tr := work.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.pow_le_pow_right x1 (show 63≤96 by decide))) hG)
  have scalar (v : ℕ) (hv : v ∈ Packet.words D p) : v.size ≤ W*L^e := by
    have lim := Packet.words_bounded _ _ raw v hv
    rcases max_choice 3 U with h|h
    · rw [h] at lim
      have b : (3:ℕ).size ≤ W := by change 2≤B+2; omega
      exact (Nat.size_le_size lim).trans (b.trans (Nat.le_mul_of_pos_right _ pow1))
    · rw [h] at lim
      exact (Nat.size_le_size lim).trans ((Nat.le_succ _).trans (rawDigits.trans (Nat.mul_le_mul (Nat.le_add_right ..) hJ)))
  have pay := Packet.input_length_from_static D p f.bytes static mass scalar
  have digits : f.width.size ≤ logWidth r n := (Nat.size_le_size ((Nat.le_add_right ..).trans (he.trans en))).trans (size_le_logWidth n r hr)
  have ext := f.bytes_le he digits order positive
  change f.bytes.length ≤ 8*(E+1)*L at ext
  have large : E+1 ≤ Y := by dsimp [Y]; omega
  have pp : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have p1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 large) powL
  have pf : 4*(W*L^e)+4 ≤ (4*W+4)*L^e := by rw [Nat.add_mul (4*W) 4, Nat.mul_assoc 4 W]; omega
  have mp := Nat.mul_le_mul (Nat.mul_le_mul_left (8*A+4) pp) pf
  have yz : 1 ≤ Y*L^e := y1.trans (Nat.le_mul_of_pos_right _ pow1)
  have hpay : (Packet.input D p f.bytes).length ≤ P*(Y*L^e) := by
    change _ ≤ (8*A+4)*(M+1)^2*(4*(W*L^e)+4)+1+f.bytes.length at pay
    rw [show (8*A+4)*Y*((4*W+4)*L^e)=(8*A+4)*(4*W+4)*(Y*L^e) by ring] at mp
    have exBound := ext.trans p1
    rw [Nat.mul_assoc 8] at exBound
    dsimp only [P]; rw [Nat.add_mul]; omega
  have sc := Private.restore_cost_le f.width 0 f.tail f.spans order positive
  change f.restoreCost ≤ _ at sc
  have xp := Nat.pow_le_pow_right x1 (show 3≤96 by decide)
  have root : f.width+f.tail.length+1 ≤ X := by dsimp [X]; omega
  have re := sc.trans (Nat.mul_le_mul_left 100 ((Nat.pow_le_pow_left root 3).trans xp))
  have scale := Nat.le_mul_of_pos_right (X^96) pow1
  have yx := (Nat.pow_le_pow_left (show M+1≤X by dsimp [X]; omega) 2).trans (Nat.pow_le_pow_right x1 (by decide : 2≤96))
  have lin : X ≤ X^96 := by simpa using Nat.pow_le_pow_right x1 (by decide : 1≤96)
  have ex : E ≤ X := by dsimp [X]; omega
  have scale1 := x1.trans (lin.trans scale)
  have yg : Y ≤ 3*X^96 := by dsimp [Y]; omega
  have metaBound : (Packet.bits D p).length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input,RationalHitting.StackLanguage.codeWord_length]; omega
  have mt := metaBound.trans (hpay.trans (Nat.mul_le_mul_left P (Nat.mul_le_mul_right (L^e) yg)))
  have length := expand_length f.tail f.spans order
  have dense : f.values.length ≤ E := by change (expand _ _ _ _).length ≤ _; omega
  have paid : f.restoreCost+CellPrivate.translateClock D p+14*(Packet.bits D p).length+12*f.values.length+22 ≤ C*X^96*L^e := by
    have regroup (p x l : ℕ) : p*(3*x*l)=3*(p*(x*l)) := by ring
    rw [regroup] at mt
    rw [Nat.mul_assoc K] at tr
    have combine (k p x l : ℕ) : (k+42*p+140)*x*l=k*(x*l)+42*(p*(x*l))+140*(x*l) := by ring
    rw [show C=K+42*P+140 from rfl,combine]
    omega
  obtain ⟨q,h⟩ := budget r M E w p hr batch hM hE hw hwn D static compact rec report _ _
    (by simpa only [Nat.mul_assoc,L,Y] using hpay.trans (Nat.mul_le_mul_right _ (show P≤C by dsimp [C]; omega))) paid
  refine ⟨q,?_⟩
  dsimp only [clock]
  have eq := CompactPacket.packet_work D p (f.restoreCost+CellPrivate.translateClock D p) f.values
  dsimp only at eq
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoomStride.lean
section

/-! # Length-only scratch and burst reservations for genuine signed cell calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales VPVNP.BurstRAM CellMacro CellSparse
open private small_width from OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
open private frame_length from OAI.Computability.BorderVNP.PackedCellAddressScatter

/-- Each unpacked private argument has its own address window. The bound is
independent of its actual source directories and guessed report bits. -/
def scratchWindow (n : ℕ) := (n+1)^2

/-- A packed private call uses no more than the physical square-root probe
bound, hence fits this integral length-only window. -/
def burstWindow (n : ℕ) := n+1

/-- The true framed burst occupies enough physical bits to recover its payload. -/
theorem packed_payload_room {w : ℕ} (hw : 0<w) (payload : List Bool) :
    payload.length ≤ w*(CompactFrame.pack w payload).length := by
  have h := TeamPrivateCall.inputBits_length (CompactFrame.pack w payload)
  rw [CompactFrame.inputBits_pack hw,List.length_append,List.length_replicate,frame_length] at h
  rw [Nat.mul_comm]; omega

/-- The actual private burst's certified probe bound covers all three
reservations: raw compact exterior bytes, unpacked scratch and packed words. -/
theorem windows_of_packet {w n p : ℕ} (D : Directory) (f : SparseExterior.Field)
    (hn : 1≤n) (hw : 0<w) (width : w≤n)
    (packed : (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2)) :
    f.bytes.length ≤ scratchWindow n ∧ (Packet.input D p f.bytes).length ≤ scratchWindow n ∧
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ burstWindow n := by
  have count := packed.trans (small_width hn (1/2) (by norm_num))
  have digits := (packed_payload_room hw (Packet.input D p f.bytes)).trans (Nat.mul_le_mul width count)
  have sq : n*n ≤ scratchWindow n := by unfold scratchWindow; nlinarith
  have src : f.bytes.length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input]
  exact ⟨src.trans (digits.trans sq),digits.trans sq,count.trans (Nat.le_succ _)⟩

/-- Apply the selected schedule's authentic private interpreter receipt to
a sorted sparse cell. No separate bound on its encoded payload is required. -/
theorem windows_from_private {A T B j H R k n r : ℕ} (receipt : SparseExterior.PrivateCallsAt A T B j H R k n r)
    (hn : 1≤n) (M E w p U : ℕ) (hM : M≤width n (1/5)) (hE : E≤width n (1/4)) (hw : 0<w) (hW : w≤n)
    (D : Directory) (f : SparseExterior.Field) (size : f.width+f.tail.length≤E)
    (order : SparseExterior.Ordered f.width 0 f.spans) (positive : ∀ z ∈ f.spans, 0<z.bits.length)
    (static : D.StaticBounds A M) (compact : D.CompactFields p (4*(M+E+1)^3))
    (records : D.records.length≤4*(M+E+1)^3) (reports : D.reportedCounts.length≤4*(M+E+1)^3)
    (mass : Packet.storedMass D≤A*(M+1)^2) (raw : Packet.RawFields D p U) (digits : U.size+1≤B*(logWidth r n+1)^j)
    (shapes : ∀ row ∈ D.records, (Packet.record row).length≤H)
    (tables : ∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T)
    (counts : ∀ bs ∈ D.reportedCounts, bs.length≤R*(logWidth r n+1)^k) :
    f.bytes.length ≤ scratchWindow n ∧ (Packet.input D p f.bytes).length ≤ scratchWindow n ∧
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ burstWindow n :=
  windows_of_packet D f hn hw hW (receipt M E w p U hM hE hw hW D f size order positive static compact
    records reports mass raw digits shapes tables counts).1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSourceTableBounds.lean
section

/-! # Fixed local table sizes of the actual finite-field and crossing boxes

The high-degree polynomial used to print an individual factor is applied to
its local tuple. The degree-three input sites have at most eight entries, and
the paid crossing bank uses the fixed lane dimension of its chosen template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- The finite-field row reader emitted by a degree-three original site has
at most eight key wires and eight actual stored scalar IDs. -/
theorem factor_tableBound (table : N.Tables F) (s : N.Site) (h : Fintype.card (Lane N s) ≤ 3) :
    (factor N table s).TableBound 8 := by
  obtain ⟨ha,hr⟩ := literal_size N table s h
  exact ⟨ha.trans (by decide),hr⟩

/-- The actual scalar fields of a finite-field leaf lie in the fixed one-copy
wire and field enumerations. -/
theorem factor_fields (table : N.Tables F) (s : N.Site) {U : ℕ}
    (h : Fintype.card (Lane N s) ≤ 3) (h₈ : 8 ≤ U)
    (hw : Fintype.card (Wire N) ≤ U) (hf : Fintype.card F ≤ U) :
    Packet.FactorFields (factor N table s) U := by
  obtain ⟨ha,hr⟩ := literal_size N table s h
  refine ⟨⟨⟨ha.trans (by omega),hr.trans h₈⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ((wireNumber N (wire N s ((Fintype.equivFin (Lane N s)).symm j))).isLt.le).trans hw
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ((Fintype.equivFin F (row N table s j.val)).isLt.le).trans hf

namespace Copies

/-- Every stored factor in the actual bottom-bundle packet is a degree-three
input-site table. Multiplicity and stride do not affect this assertion. -/
theorem stored_tableBound (sites : List N.Site) (table : N.Tables F) (copies w : ℕ)
    (h : ∀ s ∈ sites, Fintype.card (Lane N s) ≤ 3) :
    ∀ fs ∈ (directory N sites table copies w).boxes, ∀ f ∈ fs, f.TableBound 8 := by
  intro fs hs f hf
  change fs ∈ [sites.map (factor N table)] at hs
  rw [List.mem_singleton] at hs
  subst fs
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
  exact factor_tableBound N table s (h s hs)

/-- A concrete upper bound for every scalar in the encoded finite-field
bottom-bundle packet, including all report-bit addresses. -/
noncomputable def rawLimit (sites : List N.Site) (copies w privateWires : ℕ) (F : Type*) [Fintype F] :=
  privateWires + sites.length + copies + Fintype.card (Wire N) + Fintype.card F + w +
    width N copies + Fintype.card F*w + 8

/-- The actual sparse packet meets the raw field bound, with the complete
original data stored once even for an empty or zero-copy bundle. -/
theorem rawFields (sites : List N.Site) (table : N.Tables F) (copies w privateWires : ℕ)
    (h : ∀ s ∈ sites, Fintype.card (Lane N s) ≤ 3) :
    Packet.RawFields (directory N sites table copies w) privateWires (rawLimit N sites copies w privateWires F) := by
  let U := rawLimit N sites copies w privateWires F
  have h₈ : 8 ≤ U := by dsimp [U,rawLimit]; omega
  have hw : Fintype.card (Wire N) ≤ U := by dsimp [U,rawLimit]; omega
  have hf : Fintype.card F ≤ U := by dsimp [U,rawLimit]; omega
  refine ⟨by dsimp [rawLimit]; omega, ?_, ?_, ?_, ?_⟩
  · simp only [directory,List.length_cons,List.length_nil,List.length_ofFn]
    exact ⟨by omega,by omega,hf⟩
  · intro fs hs
    change fs ∈ [sites.map (factor N table)] at hs
    rw [List.mem_singleton] at hs
    subst fs
    refine ⟨by simp only [List.length_map]; dsimp [rawLimit]; omega,?_⟩
    intro f hmem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hmem
    exact factor_fields N table s (h s hs) h₈ hw hf
  · intro r hr
    change r ∈ [.box 0 0 copies (Fintype.card (Wire N))] at hr
    rw [List.mem_singleton] at hr
    subst r
    exact ⟨trivial,Nat.zero_le _,Nat.zero_le _,by dsimp [rawLimit]; omega,hw⟩
  · intro bs hb
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb
    refine ⟨by simp only [List.length_ofFn]; dsimp [rawLimit]; omega,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    have ht := claimAddress_lt N copies w v i
    dsimp [rawLimit]
    omega

end Copies
end FieldDirectory

namespace Crossing.CellBox

open CellSparse

variable {D d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

omit [Fintype P] in
/-- A fixed paid crossing template uses at most the larger of its lane count
and its complete one-copy table of binary entries. -/
theorem factor_tableBound (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) :
    (factor N id v order addr).TableBound (max d (2^d)) := by
  simp only [factor,Factor.TableBound,rows,List.length_ofFn]
  exact ⟨le_max_left ..,le_max_right ..⟩

omit [Fintype P] in
/-- The sparse crossing bank stores exactly one fixed-arity private factor. -/
theorem bank_stored_tableBound {A : ℕ} (N : Fin A → Network D P bits) (p : Fin A → ℕ)
    (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d) (id : ∀ t, (N t).Tables ℕ) :
    ∀ fs ∈ (bankDirectory N p a v order id).boxes, ∀ f ∈ fs, f.TableBound (max d (2^d)) := by
  intro fs hfs f hf
  simp only [bankDirectory,directory,List.mem_singleton] at hfs
  subst fs
  rw [List.mem_singleton] at hf
  subst f
  exact factor_tableBound _ _ _ _ _

end Crossing.CellBox

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFourSlot.lean
section

/-! # Inverse addresses in the four-slot exterior directory

An occupied interval selects one of the two probes in the low team's
site block and one of the two possible blocks at the high team. Reading
that address recovers its physical team, processor, field rank, remote
block, starting offset and width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open scoped Classical

variable {R r literal stride link g : ℕ}
private abbrev C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link

/-- The first probe owns a repeated local field. -/
def rightProbe (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  let A := fieldStart literal stride link c.1 false
  decide (¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link))

/-- The first block at the partner is measured from the local clipped field start. -/
def remoteBase (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : ℕ :=
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  (B+(c.2.val.1*g-A))/g

/-- The other selector distinguishes the two possible blocks at the partner. -/
def nextBlock (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  decide (c.2.val.2 ≠ remoteBase c)

/-- Addresses are allocated at the low team and at the initial block of that end. -/
def index (V : ℕ) (hg : 0 < g) (fit : literal+R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) :
    Fin (R+1) × Fin V × (Bool × Bool) :=
  (c.1.1.val.1,⟨c.2.val.1,fieldBlock_lt _ _ _ _ V hg fit room c false⟩,rightProbe c,nextBlock c)

private theorem lowRanks (b : Routing.Block (R+1)) :
    b.val.1.val ≤ (fieldRank b false).val ∧
      (fieldRank b false).val+1 = b.val.2.val ∧ (fieldRank b true).val = b.val.1.val := by
  have h : b.val.1.val < b.val.2.val := b.property
  change b.val.1.val ≤ (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1) ∧
    (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1)+1 = b.val.2.val ∧
    (if b.val.1.val < b.val.2.val then b.val.1.val else b.val.1.val-1) = b.val.1.val
  rw [ite_eq_right (not_lt_of_gt h),ite_eq_left h]
  omega

variable (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g))

/-- Reading the inverse address gives exactly the nonempty, ordered physical
cable interval, including its two actual endpoint names. -/
theorem row_index (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride) :
    row R r literal stride link g c.1.1.val.1.val c.2.val.1 (rightProbe c) (nextBlock c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,pieceWidth _ _ c⟩ := by
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  let i := pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  change (A+i.val)/g = c.2.val.1 at hl
  change (B+i.val)/g = c.2.val.2 at hr
  let x := c.2.val.1*g + if rightProbe c then g-1 else 0
  have hm : A ≤ x ∧ x < A+link := probe_mem hg small i.isLt hl
  have hd := decode_probe c.1.2 (fieldRank c.1.1 false) x (hg.trans_le small) fit hm
  have ho := remote_eq (B := B) hg hl
  rw [hr] at ho
  change c.2.val.2 = remoteBase c ∨ c.2.val.2 = remoteBase c+1 at ho
  have hnext : remoteBase c+(nextBlock c).toNat = c.2.val.2 := by
    rcases ho with h | h
    · simp [nextBlock,h]
    · simp [nextBlock,h]
  obtain ⟨hu,hpartner,hother⟩ := lowRanks c.1.1
  have hA : c.1.2.val*stride+literal+(fieldRank c.1.1 false).val*link = A := rfl
  have hB : c.1.2.val*stride+literal+c.1.1.val.1.val*link = B := by
    change _ = c.1.2.val*stride+literal+(fieldRank c.1.1 true).val*link
    rw [hother]
  have dup : rightProbe c = false ∨ ¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link) := by
    by_cases hit : A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link
    · exact Or.inl (decide_eq_false (not_not_intro hit))
    · exact Or.inr hit
  have hremote : (B+(c.2.val.1*g-A))/g + (nextBlock c).toNat = c.2.val.2 := hnext
  have hcut := bounds_piece c
  change bounds A B g link c.2.val.1 c.2.val.2 = pieceBounds _ _ c at hcut
  have hwidth := pieceWidth_eq_bounds _ _ hg c
  have hpos := pieceWidth_pos _ _ c
  have hlt : (pieceBounds _ _ c).1 < (pieceBounds _ _ c).2 := by omega
  dsimp only [x] at hd
  dsimp only [row]
  simp only [hd.1,hd.2.2,hA,hB,hremote,hcut,hd.2.1,hu,dup,hlt,c.1.2.isLt,(fieldRank c.1.1 false).isLt,
    hpartner,← hwidth,true_and,decide_true]

/-- Two live intervals cannot occupy the same address, even when some of the
four padded candidates are empty. -/
theorem index_injective (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Function.Injective (index (R := R) (r := r) V hg fit room) := by
  intro a b h
  have ht := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.1) h
  have hs := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.2.1.val) h
  have he := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) =>
    row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2) h
  change row _ _ _ _ _ _ a.1.1.val.1.val a.2.val.1 (rightProbe a) (nextBlock a) =
    row _ _ _ _ _ _ b.1.1.val.1.val b.2.val.1 (rightProbe b) (nextBlock b) at he
  rw [row_index a hg small fit,row_index b hg small fit] at he
  have hproc := congrArg Row.proc he
  have hpartner := congrArg Row.partner he
  have hremote := congrArg Row.remote he
  rcases a with ⟨⟨⟨⟨u,v⟩,hu⟩,i⟩,⟨⟨s,t⟩,h₁⟩⟩
  rcases b with ⟨⟨⟨⟨u',v'⟩,hv⟩,j⟩,⟨⟨s',t'⟩,h₂⟩⟩
  change u = u' at ht
  change s = s' at hs
  change t = t' at hremote
  change v.val = v'.val at hpartner
  change i.val = j.val at hproc
  obtain rfl := Fin.ext hpartner
  obtain rfl := Fin.ext hproc
  subst u'; subst s'; subst t'
  rfl

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFourSlotLive.lean
section

/-! # The live four-slot addresses are exactly the occupied exterior intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open Finset

variable {R r literal stride link g V : ℕ}

/-- Every positive row decoded at a padded four-slot address is the genuine
ordered interval between its two actual team blocks, and encodes back to
the same address. -/
theorem exists_index_of_live (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (team : Fin (R+1)) (site : Fin V) (right next : Bool)
    (live : (row R r literal stride link g team.val site.val right next).live = true) :
    ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link,
      index V hg fit room c = (team,site,right,next) := by
  let base := site.val*g
  let x := base + if right then g-1 else 0
  let p := x/stride
  let col := x%stride
  let k := (col-literal)/link
  let A := p*stride+literal+k*link
  let B := p*stride+literal+team.val*link
  let firstRemote := (B+(base-A))/g
  let m := firstRemote+next.toNat
  let cut := bounds A B g link site.val m
  change decide (p<r ∧ literal≤col ∧ k<R ∧ team.val≤k ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2) = true at live
  obtain ⟨hp,hl,hk,ht,hdup,hcut⟩ := of_decide_eq_true live
  let high : Fin (R+1) := ⟨k+1,by omega⟩
  let b : Routing.Block (R+1) := ⟨(team,high),show team.val < k+1 by omega⟩
  let f : Routing.Block (R+1) × Fin r := (b,⟨p,hp⟩)
  have loRank : (fieldRank b false).val = k := by
    change (if high.val < team.val then high.val else high.val-1) = k
    dsimp [high]
    rw [ite_eq_right (by omega)]
  have hiRank : (fieldRank b true).val = team.val := by
    change (if team.val < high.val then team.val else team.val-1) = team.val
    rw [ite_eq_left (show team.val < high.val from b.property)]
  let st := fieldStart (R := R) (r := r) literal stride link
  have hA : st f false = A := by
    change p*stride+literal+(fieldRank b false).val*link = _
    rw [loRank]
  have hB : st f true = B := by
    change p*stride+literal+(fieldRank b true).val*link = _
    rw [hiRank]
  have bitLt : cut.1 < link := hcut.trans_le (Nat.min_le_left _ _)
  let bit : Fin link := ⟨cut.1,bitLt⟩
  have hpair : blockPair st g f bit = (site.val,m) := by
    have h := (mem_bounds_iff (A := A) (B := B) (s := site.val) (t := m) hg bitLt).mp ⟨le_rfl,hcut⟩
    simpa only [blockPair,hA,hB,bit] using Prod.ext h.1 h.2
  let c : Pieces st g link := ⟨f,⟨(site.val,m),mem_image.mpr ⟨bit,mem_univ _,hpair⟩⟩⟩
  have hraw : A ≤ x ∧ x < A+link := mem_decoded (hg.trans_le small) hl
  have hright : rightProbe c = right := by
    change decide (¬(st f false ≤ base ∧ base < st f false+link)) = right
    rw [hA]
    cases right
    · have hx : x = base := by simp [x]
      rw [hx] at hraw
      simp [hraw]
    · have hn : ¬(A≤base ∧ base<A+link) := hdup.resolve_left (by decide)
      simp [hn]
  have hbase : remoteBase c = firstRemote := by
    change (st f true+(site.val*g-st f false))/g = _
    rw [hA,hB]
  have hnext : nextBlock c = next := by
    change decide (m ≠ remoteBase c) = next
    rw [hbase]
    cases next <;> simp [m]
  refine ⟨c,?_⟩
  change (team,site,rightProbe c,nextBlock c) = _
  rw [hright,hnext]

/-- The four-slot reader's live flag recognizes exactly the image of the injective
address map of occupied intervals. -/
theorem row_live_iff (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (x : Fin (R+1) × Fin V × (Bool × Bool)) :
    (row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2).live = true ↔
      ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, index V hg fit room c = x := by
  constructor
  · exact exists_index_of_live hg small fit room x.1 x.2.1 x.2.2.1 x.2.2.2
  · rintro ⟨c,rfl⟩
    exact congrArg Row.live (row_index c hg small fit)

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewOrdinal.lean
section

/-! # Stable public row ordinals of all four-slot exterior cable candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- The two probe bits are stored in high/low order. -/
def bitPair : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Row-major ordering with the team varying slowest and the probe bits fastest. -/
def slotOrdinal (teams sites : ℕ) : (Fin teams × Fin sites × (Bool×Bool)) ≃ Fin (4*teams*sites) :=
  (((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) bitPair).trans finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by ring)))

/-- Numeric form of the stable ordinal. -/
theorem slotOrdinal_val {teams sites : ℕ} (u : Fin teams) (s : Fin sites) (a b : Bool) :
    (slotOrdinal teams sites (u,s,a,b)).val = (u.val*sites+s.val)*4 + 2*a.toNat + b.toNat := by
  cases a <;> cases b <;> change _ + (sites*4)*u.val = _ <;>
    simp [bitPair,finTwoEquiv,finProdFinEquiv] <;> ring

/-- The stable exterior directory is appended after the fixed old cable rectangle. -/
def appendedSlot (old teams sites : ℕ) (x : Fin teams × Fin sites × (Bool×Bool)) : Fin (old+4*teams*sites) :=
  Fin.natAdd old (slotOrdinal teams sites x)

/-- Decoding by quotient and remainder returns the original team, site and both probes. -/
theorem appendedSlot_decode (old : ℕ) {teams sites : ℕ} (u : Fin teams) (s : Fin sites) (a b : Bool) :
    let idx := (appendedSlot old teams sites (u,s,a,b)).val - old
    idx/4/sites = u.val ∧ idx/4%sites = s.val ∧ idx%4/2 = a.toNat ∧ idx%4%2 = b.toNat := by
  have hs : 0 < sites := Nat.zero_lt_of_lt s.isLt
  dsimp only
  have addr : (appendedSlot old teams sites (u,s,a,b)).val = old+(slotOrdinal teams sites (u,s,a,b)).val := rfl
  rw [addr,Nat.add_sub_cancel_left,slotOrdinal_val]
  have digit : 2*a.toNat+b.toNat < 4 := by cases a <;> cases b <;> decide
  have parts : (2*a.toNat+b.toNat)/2 = a.toNat ∧ (2*a.toNat+b.toNat)%2 = b.toNat := by
    cases a <;> cases b <;> decide
  rw [Nat.add_assoc,Nat.mul_comm _ 4,Nat.mul_comm u.val sites]
  simp only [Nat.mul_add_div (by decide : 0 < 4),Nat.div_eq_of_lt digit,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt digit,Nat.mul_add_div hs,Nat.div_eq_of_lt s.isLt,Nat.mod_eq_of_lt s.isLt,
    parts.1,parts.2,true_and]

/-- Each physical nonempty interval has its actual unique row in the appended
directory. All reserved probe positions fit even when no interval occupies them. -/
def pieceOrdinal {R r literal stride link g : ℕ} (old sites : ℕ) (hg : 0 < g)
    (small : g ≤ link) (fit : literal+R*link ≤ stride) (room : r*stride ≤ sites*g) :
    Pieces (fieldStart (R := R) (r := r) literal stride link) g link ↪ Fin (old+4*(R+1)*sites) where
  toFun c := appendedSlot old (R+1) sites (index sites hg fit room c)
  inj' := by
    intro a b eq
    apply index_injective sites hg small fit room
    apply (slotOrdinal (R+1) sites).injective
    apply Fin.ext
    have h := congrArg Fin.val eq
    change old+_ = old+_ at h
    exact Nat.add_left_cancel h

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFields.lean
section

/-! # Boolean fields of the sewn and grouped terminal pack

Each possible exterior interval has three columns in the stable rectangle. Both
endpoint words name original grid sites through their retained public identifiers.
One grouped port of width `g` is used per original team and grid site. The pointer
and width bits of these parameter-only columns select two shared constant gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Sparse ABI parameters of the exterior fields. -/
structure Params where
  /-- One fewer than the number of teams. -/
  R : ℕ
  /-- Processors per team. -/
  processors : ℕ
  /-- Number of bits in one literal or pinned field. -/
  literal : ℕ
  /-- Width of the pair field. -/
  link : ℕ
  /-- Initial site-block width. -/
  g : ℕ
  /-- Number of initial grid sites. -/
  sites : ℕ

/-- Size of the four-slot rectangle appended after the internal cable rows. -/
def Params.slots (p : Params) := 4*(p.R+1)*p.sites

/-- Physical probe address for one candidate ordinal. -/
def Params.key (p : Params) (j : Fin p.slots) := (FourSlot.slotOrdinal (p.R+1) p.sites).symm j

/-- Parameter-only arithmetic for the actual clipped candidate. -/
def Params.record (p : Params) (j : Fin p.slots) : FourSlot.Row :=
  let x := p.key j
  FourSlot.row p.R p.processors p.literal (2*p.literal+p.R*p.link) p.link p.g
    x.1.val x.2.1.val x.2.2.1 x.2.2.2

/-- The raw public site pointer. A dead slot has a canonical zero word. -/
def Params.pointer (p : Params) (name : ℕ → ℕ → ℕ) (j : Fin p.slots) (high : Bool) :=
  let r := p.record j
  if r.live then
    if high then name r.partner r.remote else name (p.key j).1.val (p.key j).2.1.val
  else 0

/-- No unused exterior candidate contributes any cable bits. -/
def Params.width (p : Params) (j : Fin p.slots) :=
  let r := p.record j
  if r.live then r.width else 0

/-- One shared false and one shared true output, along with every input wire. -/
noncomputable def constants (σ : Type*) [Fintype σ] : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial (id : σ → σ)).step (fun b : Bool => (.const b : Expr σ))).withInput

/-- Live input wire or the constant selected by the fixed public geometry bit. -/
theorem constants_eval {σ : Type*} [Fintype σ] (x : σ → Bool) :
    (constants σ).eval x = Sum.elim x id := by
  funext i
  cases i <;> simp [constants,StatementCircuit.Expr.eval]

/-- The shared constant stage has at most two Boolean gates. -/
theorem constants_size (σ : Type*) [Fintype σ] : (constants σ).size ≤ 2 := by
  unfold constants
  rw [Frame.withInput_size]
  simpa using (Frame.initial (id : σ → σ)).step_size_le (fun b : Bool => (.const b : Expr σ)) 1 (fun _ => le_rfl)

/-- Fixed most-significant-first bit projections of a word from the shared constants. -/
def constPins {σ : Type*} (w a : ℕ) (i : Fin w) : σ ⊕ Bool := .inr (a.testBit (w-1-i.val))

/-- Recover a constant word from its public pins. -/
theorem constPins_value {σ : Type*} [Fintype σ] (x : σ → Bool) (w a : ℕ) (fit : a < 2^w) :
    value ((constants σ).eval x ∘ constPins w a) = a := by
  rw [constants_eval]
  exact (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

variable {σ : Type*} {s old n C d k w : ℕ} (F : Fields s old n C d k w σ)

/-- Append the sparse exterior columns, retain the true dynamic internal cable and
site columns, and expose exactly one compressed free block per team and site. -/
def fields (p : Params) (name : ℕ → ℕ → ℕ) :
    Fields s (old+p.slots) ((p.R+1)*p.sites) C d k w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.cells
  owner v j := .inl (F.owner v j)
  auxWidth v j := .inl (F.auxWidth v j)
  ptr
    | .inl (.inl i) => Sum.elim (fun u j => .inl (F.ptr (.inl (.inl u)) j))
        (fun u => constPins d (p.pointer name u false)) (finSumFinEquiv.symm i)
    | .inl (.inr i) => Sum.elim (fun u j => .inl (F.ptr (.inl (.inr u)) j))
        (fun u => constPins d (p.pointer name u true)) (finSumFinEquiv.symm i)
    | .inr i => let a : Fin (p.R+1) × Fin p.sites := finProdFinEquiv.symm i
                constPins d (name a.1.val a.2.val)
  edgeWidth i := Sum.elim (fun u j => .inl (F.edgeWidth u j)) (fun u => constPins w (p.width u))
    (finSumFinEquiv.symm i)
  portWidth _ := constPins w p.g

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewFieldRows.lean
section

/-! # Semantic exterior rows in the Boolean fields of the final pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort
open scoped Classical

/-- Positive block width, the two-probe property, and capacity of the initial site directory. -/
structure Params.Valid (p : Params) : Prop where
  /-- The site block is nonempty. -/
  block : 0 < p.g
  /-- A site block meets at most two exterior fields. -/
  small : p.g ≤ p.link
  /-- All processor slots fit the initial site blocks. -/
  room : p.processors*(2*p.literal+p.R*p.link) ≤ p.sites*p.g

/-- The physical nonempty exterior wires. -/
abbrev Params.Wires (p : Params) := Cables p.R p.processors p.literal p.link p.g

/-- Stable injection of true physical wires into the entire four-slot rectangle. -/
def Params.ordinal (p : Params) (h : p.Valid) : p.Wires ↪ Fin p.slots :=
  (⟨FourSlot.index p.sites h.block (by omega) h.room,
    FourSlot.index_injective p.sites h.block h.small (by omega) h.room⟩ :
    p.Wires ↪ Fin (p.R+1) × Fin p.sites × (Bool×Bool)).trans (FourSlot.slotOrdinal _ _).toEmbedding

/-- The three exterior fields at the true wire's stable sparse ordinal are
its low and high host names and its complete field interval width. -/
theorem Params.ordinal_fields (p : Params) (h : p.Valid) (name : ℕ → ℕ → ℕ) (c : p.Wires) :
    let i := p.ordinal h c
    p.pointer name i false = name c.1.1.val.1.val c.2.val.1 ∧
      p.pointer name i true = name c.1.1.val.2.val c.2.val.2 ∧ p.width i = cableWidth c := by
  have fit : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link := by omega
  have key : p.key (p.ordinal h c) = FourSlot.index p.sites h.block fit h.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  simp only [Params.pointer,Params.width,Params.record,key,FourSlot.index,
    FourSlot.row_index c h.block h.small fit,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨trivial,trivial,trivial⟩

/-- A reserved ordinal outside the physical wire image has zero width in the
actual Boolean columns, independently of its natural clipped arithmetic. -/
theorem Params.width_unused (p : Params) (h : p.Valid) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal h)) : p.width j = 0 := by
  have live : (p.record j).live ≠ true := by
    intro isLive
    obtain ⟨c,he⟩ := (FourSlot.row_live_iff h.block h.small (by omega) h.room (p.key j)).mp isLive
    apply unused
    refine ⟨c,?_⟩
    apply (FourSlot.slotOrdinal _ _).symm.injective
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  simp [Params.width,live]

/-- Physical embedding of the union of old cables and sewn exterior cables. -/
def mergedEdges {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old) :
    (E ⊕ p.Wires) ↪ Fin (old+p.slots) :=
  (prev.sumMap (p.ordinal h)).trans finSumFinEquiv.toEmbedding

/-- Every old or new slot not hit by the combined embedding is a hole on its own side. -/
theorem merged_hole {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old)
    (i : Fin (old+p.slots)) (hi : i ∉ Set.range (mergedEdges p h prev)) :
    match finSumFinEquiv.symm i with
    | .inl j => j ∉ Set.range prev
    | .inr j => j ∉ Set.range (p.ordinal h) := by
  rcases eq : finSumFinEquiv.symm i with j|j
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inl e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inr e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end
