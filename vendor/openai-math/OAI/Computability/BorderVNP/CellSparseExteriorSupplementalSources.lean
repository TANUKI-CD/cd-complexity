-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalTallyReportCellPrefix
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.RoutingISANativeTags
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.RoutingISATypedBudget

-- OAI/Computability/BorderVNP/DiagonalTallyReportCost.lean
section

/-! # Charging the native report preparation to its physical sparse input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyOperandArray

/-- The one gadget block uses a single descriptor and one address vector per gadget. -/
theorem countWriter_cost (f : Frame) :
    f.cost .count=19+10*(f.gadgets*f.width)+105*f.gadgets := by
  unfold Frame.cost
  change 6+(f.gadgets*f.width*(6+3+1)+1)+5+(5*f.gadgets*(17+3+1)+1)+6=_
  ring

/-- The unary descriptor writer's cost is linear in the number of actual marked copies. -/
theorem unaryWriter_cost (f : Frame) : f.cost .unary=20+125*(f.marked*f.copies) := by
  unfold Frame.cost
  change 7+(f.marked*f.copies*(1+3+1)+1)+5+(5*(f.marked*f.copies)*(20+3+1)+1)+6=_
  ring

/-- The compact original-site scalar metadata costs one scan per bundle. Only the
marked positions incur the second, per-copy charge. -/
theorem ReportBundle.sparse_cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :
    b.cost l q ≤ 128*(1+b.positions.length)*(l.fieldWidth+1)+125*b.useCount := by
  have h := DiagonalTallyBits.ticks_le 1 l.fieldWidth
  have h' := DiagonalTallyBits.ticks_le (3*b.positions.length) l.fieldWidth
  unfold ReportBundle.cost
  rw [unaryWriter_cost]
  change 14+(5+DiagonalTallyBits.ticks 1 l.fieldWidth+3+
    DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth+(28*b.positions.length+23)+
    (20+125*(b.positions.length*b.header.copies))+6) ≤
    128*(1+b.positions.length)*(l.fieldWidth+1)+125*(b.positions.length*b.header.copies)
  nlinarith [Nat.zero_le (b.positions.length*l.fieldWidth)]

/-- Number of weighted one-copy positions plus one header per genuine source bundle. -/
def originalFields (bs : List ReportBundle) := (bs.map (fun b => 1+b.positions.length)).sum

/-- Number of actual weighted copies, the only report work proportional to clone multiplicity. -/
def weightedCopies (bs : List ReportBundle) := (bs.map ReportBundle.useCount).sum

/-- Uniform bound on the actual retained-bundle loop, including its final guard. -/
theorem bundleTicks_sparse (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) :
    bundleTicks l bs q ≤ 1+129*originalFields bs*(l.fieldWidth+1)+125*weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [bundleTicks,originalFields,weightedCopies]
  | cons b bs ih =>
    have step := b.sparse_cost l q
    have tail := ih (q.advance b)
    change 1+b.cost l q+bundleTicks l bs (q.advance b) ≤ _
    simp only [originalFields,weightedCopies,List.map_cons,List.sum_cons] at ⊢
    unfold originalFields weightedCopies at tail
    nlinarith [Nat.zero_le (b.positions.length*l.fieldWidth)]

/-- Cost of the whole per-cell prefix, counter publication and exact compact bit
sampling. The parameter count occurs only in addresses; no length-h array is visited here. -/
theorem ReportCell.sparse_cost {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    c.prefixCost q + publishCell.slots + (6*c.bits.length+6) ≤
      78+105*l.gadgets+16*(l.gadgets*l.countWidth)+
      129*originalFields c.bundles*(l.fieldWidth+1)+131*weightedCopies c.bundles := by
  have hb := bundleTicks_sparse l c.bundles (c.localStart q)
  rw [ReportCell.prefixCost,countWriter_cost,c.bits_length]
  change 34+(19+10*(l.gadgets*l.countWidth)+105*l.gadgets)+
    bundleTicks l c.bundles (c.localStart q)+18+
    (6*(l.gadgets*l.countWidth+weightedCopies c.bundles)+6) ≤ _
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportCell.lean
section

/-! # Native execution and exact chronological choices of one owned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Full native memory image for an owned cell, including its exact physically sampled tail. -/
def ReportCell.image {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :=
  c.finalImage (c.localEnd q) (c.prefixImage q m)

/-- All numeric input and allocation conditions of an owned cell, on its chronological
natural memory images. No machine execution is assumed. -/
def ReportCell.Input {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (w p description : ℕ) (m : ℕ → ℕ) :=
  c.PrefixInput q w p description m ∧ c.PublishFit (c.localEnd q) w (c.prefixImage q m)

/-- Work for exactly this cell's compiled native instructions. -/
def ReportCell.work {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  c.prefixCost q+publishCell.slots+(6*c.bits.length+6)

/-- Each step preserves the uniform outer inputs and advances the four persistent cursors.
The only choices are the emitted count and use flags of this one cell. -/
theorem ReportCell.runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.Input q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellReports s m es t mt ∧ TraceOK es c.bits es.length ∧
      traceCost es ≤ c.work q ∧ l.stable (readings t) ∧ (c.after q).loaded (readings t) ∧
      (t 0).val=p+6 ∧ readings mt=c.image q (readings m) := by
  obtain ⟨a,u,mu,r₁,c₁,pre,img⟩ := c.prefix_runs pub mac s m l q p description hs hq cursor input.1
  obtain ⟨loc,ptr,num,start,sbase⟩ := pre
  obtain ⟨ls,lq,_,_,ext,_,supp,rows⟩ := loc
  have regs : c.PublishRegs (c.localEnd q) (readings u) := ⟨ls.1,num,start,sbase,ext,supp,rows⟩
  obtain ⟨b,t,mt,r₂,tr₂,cb,img₂,keep⟩ := publishGuess_runs pub mac u mu l c (c.localEnd q)
    regs (img ▸ input.2) (c.external_end q)
  have fields := r₁.unsigned_events (by decide)
  have tr₁ : TraceOK a [] a.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1,fun e he => (fields e he).2⟩
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,l.stable_after run hs (by decide),?_,?_,?_⟩
  · rw [List.length_append,tr₂.1]
    simpa only [List.nil_append] using tr₁.append tr₂
  · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..,cb,work,
      Nat.add_assoc]
    exact Nat.add_le_add_right c₁ _
  · rw [c.global_end q] at lq
    obtain ⟨packed,desc,refs,prior⟩ := lq
    exact ⟨(congrArg Fin.val (keep 20 (by decide) (by decide) (by decide))).trans packed,
      (congrArg Fin.val (keep 30 (by decide) (by decide) (by decide))).trans desc,
      (congrArg Fin.val (keep 31 (by decide) (by decide) (by decide))).trans refs,
      (congrArg Fin.val (keep 32 (by decide) (by decide) (by decide))).trans prior⟩
  · exact (congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))).trans ptr
  · rw [img₂,img,image]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportBatch.lean
section

/-! # Complete native report preparation over the true owned-cell array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Physical memory after preparing the actual owned cells, in their stable order. -/
def cellImages {l : ReportLayout} : List (ReportCell l) → ReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | c::cs,q,m => cellImages cs (c.after q) (c.image q m)

/-- Numeric and address conditions on the actual chronological intermediate memory,
including every private site literal and the checker's supplemental arena. -/
def cellInputs {l : ReportLayout} (w description : ℕ) :
    List (ReportCell l) → ReportCursor → ℕ → (ℕ → ℕ) → Prop
  | [],_,_,_ => True
  | c::cs,q,p,m => c.Input q w p description m ∧ cellInputs w description cs (c.after q) (p+6) (c.image q m)

/-- Sum of the actual variable cell charges and loop tests. -/
def cellTicks {l : ReportLayout} : List (ReportCell l) → ReportCursor → ℕ
  | [],_ => 1
  | c::cs,q => 1+c.work q+cellTicks cs (c.after q)

/-- Chronological order of the private report-bit choices. -/
def reportBits {l : ReportLayout} (cs : List (ReportCell l)) : List Bool := cs.flatMap ReportCell.bits

/-- The descriptor pointer and count advance together over all weighted copies. -/
theorem bundleOperands_length (bs : List ReportBundle) (q : ReportCursor) (p : ℕ) :
    (bundleOperands bs q p).length=weightedCopies bs := by
  induction bs generalizing q p with
  | nil => rfl
  | cons b bs ih => simp [bundleOperands,weightedCopies,ih]

private theorem fold_prior (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).prior=q.prior+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.add_assoc]

/-- Number of five-word descriptors at the end of one cell. -/
theorem ReportCell.after_prior {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).prior=q.prior+(c.operands q).length := by
  simp [after,fold_prior,operands,ReportCursor.afterCounts,bundleOperands_length,Nat.add_assoc,countFrame]

/-- The aggregate count passed in frame slot 35 is the true emitted list length. -/
theorem cellOperands_count {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cs.foldl (fun a c => c.after a) q).prior=q.prior+(cellOperands cs q).length := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih => simp [cellOperands,List.foldl_cons,ih,c.after_prior,Nat.add_assoc]

private theorem cells_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) (p description : ℕ) (s : Bank w) (m : Memory w)
    (stable : l.stable (readings s)) (loaded : q.loaded (readings s)) (ptr : (s 0).val=p)
    (stop : (s 1).val=p+6*cs.length) (input : cellInputs w description cs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cellReports) s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ cellTicks cs q ∧ (cs.foldl (fun a c => c.after a) q).loaded (readings t) ∧
      readings mt=cellImages cs q (readings m) := by
  induction cs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at stop
    have guard : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; rw [ptr,stop]; omega
    exact ⟨_,s,m,.whileDone guard,by simp [TraceOK,tick,reportBits],
      by simp [cellTicks,traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],loaded,rfl⟩
  | cons c cs ih =>
    have endAddr : p+6*(c::cs).length=(p+6)+6*cs.length := by simp; omega
    have guard : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,endAddr]; omega
    obtain ⟨a,u,mu,r₁,tr₁,c₁,st,ld,p',m₁⟩ := c.runs pub mac s m l q p description stable loaded ptr input.1
    have stp : (u 1).val=(p+6)+6*cs.length := (congrArg Fin.val (r₁.keepsReg (by decide))).trans (stop.trans endAddr)
    obtain ⟨b,t,mt,r₂,tr₂,c₂,final,image⟩ := ih (c.after q) (p+6) u mu st ld p' stp (m₁ ▸ input.2)
    refine ⟨_,t,mt,.whileStep guard r₁ r₂,?_,?_,final,?_⟩
    · simpa only [reportBits,List.flatMap_cons,List.length_cons,List.length_append] using (tr₁.append tr₂).cons_tick
    · change 1+traceCost (a++b) ≤ 1+c.work q+cellTicks cs (c.after q)
      rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [image,m₁,cellImages]

/-- The actual pre-call owner traversal installs the true operand count and every physically
addressed report bit, private checker binding and tally descriptor. Only the represented
cell bits are guessed. All arithmetic and delivery preconditions refer to real input words
and the explicitly given intermediate memory writes. -/
theorem prepareCellReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : cellInputs w description cs q l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareCellReports s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length := by
  obtain ⟨a,u,r₁,c₁,st,ld,ptr,stop⟩ := prepareSetup_runs pub mac s m l q cs.length fp zero seed frame ctl headerRoom raw
  obtain ⟨b,y,my,r₂,tr₂,c₂,final,img⟩ := cells_run pub mac l cs q l.headers description u m st ld ptr stop input
  let z := NatState.ofWords y my
  have count : z.reg 32=(cellOperands cs q).length := by
    have he := final.2.2.2
    change readings y 32=(cellOperands cs q).length
    simpa [cellOperands_count,zero] using he
  have safe : (writeFrame 32 60 61 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings,fp]; omega
  obtain ⟨d,t,mt,r₃,c₃,e₃⟩ := (writeFrame 32 60 61 35).runFixed pub mac y my safe
  have plain {code : Code} {s₀ m₀ xs s₁ m₁} (r : Runs pub mac code s₀ m₀ xs s₁ m₁) (h : code.unsigned=true) :
      TraceOK xs [] xs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (r.unsigned_events h e he).1,fun e he => (r.unsigned_events h e he).2⟩
  refine ⟨_,t,mt,r₁.seq (r₂.seq r₃),?_,?_,?_⟩
  · simpa only [List.length_append,List.nil_append,List.append_nil] using
      (plain r₁ (by decide)).append (tr₂.append (plain r₃ (by decide)))
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost d) ≤ _
    omega
  · have he := congrArg NatState.mem e₃
    change readings mt=((writeFrame 32 60 61 35).fixedEval (readings pub) z).mem at he
    rw [he]
    have hm : z.mem=cellImages cs q (readings m) := img
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,readings,fp,count,hm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Once the actual report stream is fixed, two native returns are identical in every
event, register and shared-memory word, including all original load/store histories. -/
theorem prepareCellReports_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m a t mt b u mu} (ra : Runs pub mac prepareCellReports s m a t mt)
    (rb : Runs pub mac prepareCellReports s m b u mu)
    (choice : a.flatMap TeamRAM.Event.choices=b.flatMap TeamRAM.Event.choices) :
    a=b ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareCellReports) (by decide) ra rb
    (tail := []) (tail' := []) (by simpa using choice)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportBatchCost.lean
section

/-! # Sparse total native charge over the owning team's true cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalResidueRAM

/-- Actual original-site header and one-copy weighted metadata volume. -/
def teamOriginal {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => originalFields c.bundles).sum

/-- Actual number of expanded marked occurrences among this owner's cells. -/
def teamWeighted {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => weightedCopies c.bundles).sum

/-- All loop guards, header decoding, supplemental rows, and sampled bits are
charged to the owned cells and genuine metadata. The multiplicity term charges
only the physically listed marked positions. -/
theorem cellTicks_sparse {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    cellTicks cs q ≤ 1+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
      129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  induction cs generalizing q with
  | nil => simp [cellTicks,teamOriginal,teamWeighted]
  | cons c cs ih =>
    have step := c.sparse_cost q
    have tail := ih (c.after q)
    change 1+(c.prefixCost q+publishCell.slots+(6*c.bits.length+6))+cellTicks cs (c.after q) ≤ _
    simp only [teamOriginal,teamWeighted,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    unfold teamOriginal teamWeighted at tail
    nlinarith

/-- Uniform ordinary-tick bound for the complete native owner program, with no
work on unused staging capacity and no per-cell scan of the parameter vector. -/
theorem prepare_sparse_charge {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ≤
      54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
      129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  have h := cellTicks_sparse cs q
  change 49+cellTicks cs q+4 ≤ _
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportAllocation.lean
section

/-! # Length-only address reservations for the native report and selected-cube stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- Length-only ceilings for the two private scratch partitions of a processor. -/
structure Bounds where
  /-- Total number of global cells, bounding the owned subset as well. -/
  cells : ℕ
  /-- Total number of retained one-copy site descriptions. -/
  bundles : ℕ
  /-- Upper bound on marked one-copy positions in a single retained description. -/
  marked : ℕ
  /-- Bound on the expanded marked copies among all cells of the processor. -/
  uses : ℕ
  /-- Fixed gadget coordinate count. -/
  gadgets : ℕ
  /-- Width of each cell gadget count. -/
  countWidth : ℕ
  /-- Bound on actual owned cube vertices. -/
  vertices : ℕ
  /-- Fixed number of bit references for a cube lookup. -/
  cubeWidth : ℕ
  /-- Upper bound on supplemental checker words in any one cell. -/
  supplementStride : ℕ

/-- The per-cell controls and true supplemental sources precede typed private task windows. -/
structure BeforeTasks where
  /-- First address available after the earlier geometry and receive banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- One width word per global cell. -/
def BeforeTasks.tailWidths (a : BeforeTasks) := a.start

/-- Reserved contiguous supplemental row stream of every global cell. -/
def BeforeTasks.supplement (a : BeforeTasks) := a.tailWidths+a.bound.cells

/-- Two returned scalar counters per global cell. -/
def BeforeTasks.counters (a : BeforeTasks) := a.supplement+a.bound.cells*a.bound.supplementStride

/-- Merged count scratch for typed calls. -/
def BeforeTasks.merged (a : BeforeTasks) := a.counters+2*a.bound.cells

/-- Compact four-word supplemental headers for the owned cells. -/
def BeforeTasks.four (a : BeforeTasks) := a.merged+a.bound.cells

/-- Independent six-word scanner headers for the owned cells. -/
def BeforeTasks.six (a : BeforeTasks) := a.four+4*a.bound.cells

/-- Two first/past bundle ordinals per global cell. -/
def BeforeTasks.ranges (a : BeforeTasks) := a.six+6*a.bound.cells

/-- The stable six-word list of genuine bottom bundles. -/
def BeforeTasks.bundleTable (a : BeforeTasks) := a.ranges+2*a.bound.cells

/-- First free word for later typed task windows. -/
def BeforeTasks.limit (a : BeforeTasks) := a.bundleTable+6*a.bound.bundles

/-- The exact pre-task footprint includes only address reservations; the program
writes the actual headers and rows counted in its sparse tick bounds. -/
theorem BeforeTasks.footprint (a : BeforeTasks) : a.limit =
    a.start+16*a.bound.cells+a.bound.cells*a.bound.supplementStride+6*a.bound.bundles := by
  simp [limit,bundleTable,ranges,six,four,merged,counters,supplement,tailWidths]; ring

/-- The lookup and tally partitions start after the typed call windows, earlier packet
vertex triples and immutable finite cube tables. -/
structure AfterTasks where
  /-- First fresh address after all previous input banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- Two begin/end reference words for each owned vertex. -/
def AfterTasks.lookupRows (a : AfterTasks) := a.start

/-- Gather references to actual incident physical packet bits. -/
def AfterTasks.lookupRefs (a : AfterTasks) := a.lookupRows+2*a.bound.vertices

/-- One chosen cube table ID per owned vertex. -/
def AfterTasks.ids (a : AfterTasks) := a.lookupRefs+a.bound.vertices*a.bound.cubeWidth

/-- The real packed count and three-word metadata rows for each original bundle. -/
def AfterTasks.packed (a : AfterTasks) := a.ids+a.bound.vertices+1

/-- Actual physical bit references for cell count and use operands. -/
def AfterTasks.refs (a : AfterTasks) := a.packed+a.bound.bundles*(1+3*a.bound.marked)+1

/-- The five-word descriptor array, also reserving the subsequent cube suffix. -/
def AfterTasks.descriptors (a : AfterTasks) :=
  a.refs+(a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses)+1

/-- Upper bound for the true cell-plus-cube operand count. -/
def Bounds.operands (b : Bounds) := b.cells*b.gadgets+b.uses+b.vertices

/-- Lowest permitted start of the generated scatter records. -/
def AfterTasks.fresh (a : AfterTasks) := a.descriptors+5*a.bound.operands+1

/-- Fixed address of the local subtotal bank, independently of the actual count.
The compiled alignment routine puts the generated records immediately before it. -/
def AfterTasks.localBase (a : AfterTasks) := a.fresh+2*a.bound.operands

/-- Exact tail allocation size before dynamic tally evaluation. Gaps separate source
words and output cursors even at degenerate dimensions. -/
theorem AfterTasks.footprint (a : AfterTasks) : a.fresh=a.start+4+3*a.bound.vertices+
    a.bound.vertices*a.bound.cubeWidth+a.bound.bundles*(1+3*a.bound.marked)+
    a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses+5*a.bound.operands := by
  simp [fresh,descriptors,refs,packed,ids,lookupRefs,lookupRows]; ring

/-- The pre-task reservations supply exactly the listed task/geometry control fields.
Other independently installed control scalars are read from the underlying layout. -/
def BeforeTasks.controls (a : BeforeTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 7 => a.tailWidths | 11 => a.four | 12 => a.supplement | 13 => a.bound.supplementStride
  | 14 => a.counters | 15 => a.merged | 16 => 1+a.bound.gadgets*(1+a.bound.countWidth)
  | 17 => a.six | 18 => a.ranges | 19 => a.bundleTable | i => previous i

/-- The six post-task supplemental input controls are length-only scalar words. -/
def AfterTasks.controls (a : AfterTasks) (fieldWidth bodyCap : ℕ) (previous : ℕ → ℕ) : ℕ → ℕ
  | 22 => a.bound.countWidth | 23 => fieldWidth | 24 => bodyCap | 25 => a.packed
  | 26 => a.refs | 27 => a.bound.gadgets | i => previous i

/-- The post-task frame pointers share the existing vertex triples in slot 78 and the
immutable recipe, ID lookup, and literal addresses already installed by cube setup. -/
def AfterTasks.frameFields (a : AfterTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 34 => a.localBase | 44 => a.descriptors | 45 => a.lookupRows | 71 => a.ids
  | 80 => a.lookupRefs | i => previous i

/-- One scalar ceiling suffices for the allocation proof; separately bounded geometric
dimensions retain their own concrete values in the actual address formulas. -/
structure Bounds.Le (b : Bounds) (K : ℕ) : Prop where
  /-- Global cell count. -/
  cells : b.cells ≤ K
  /-- Retained bottom-bundle count. -/
  bundles : b.bundles ≤ K
  /-- Maximum one-copy marked count. -/
  marked : b.marked ≤ K
  /-- Actual expanded marked-copy ceiling. -/
  uses : b.uses ≤ K
  /-- Gadget alphabet cardinality. -/
  gadgets : b.gadgets ≤ K
  /-- Count bit width. -/
  countWidth : b.countWidth ≤ K
  /-- Owned-vertex ceiling. -/
  vertices : b.vertices ≤ K
  /-- Fixed lookup digit width. -/
  cubeWidth : b.cubeWidth ≤ K
  /-- Per-cell supplemental address stride. -/
  supplementStride : b.supplementStride ≤ K

/-- Pre-task geometry/control allocation fits a fixed polynomial in the common length ceiling. -/
theorem BeforeTasks.polynomial_room (a : BeforeTasks) {K : ℕ} (h : a.bound.Le K) :
    a.limit ≤ a.start+23*(K+1)^2 := by
  rw [a.footprint]
  have prod := Nat.mul_le_mul h.cells h.supplementStride
  nlinarith [h.cells,h.bundles]

/-- The complete lookup/metadata/operand partition has a fixed cubic bound independent
of the profile and private assignment. -/
theorem AfterTasks.polynomial_room (a : AfterTasks) {K : ℕ} (h : a.bound.Le K) :
    a.fresh ≤ a.start+32*(K+1)^3 := by
  rw [a.footprint]
  unfold Bounds.operands
  have lu := Nat.mul_le_mul h.vertices h.cubeWidth
  have pm := Nat.mul_le_mul h.bundles (show 1+3*a.bound.marked ≤ 1+3*K by have := h.marked; omega)
  have cg := Nat.mul_le_mul h.cells h.gadgets
  have cw := Nat.mul_le_mul cg h.countWidth
  nlinarith [h.vertices,h.uses]

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAlign.lean
section

/-! # Aligning the sparse records before the fixed-address residue query -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize

/-- Frame word 34 initially names the length-only local subtotal bank. Move the record
start back by two words per actual operand. Subsequent allocation restores the fixed
subtotal pointer by adding exactly this runtime record length. -/
def alignTallies : Code := .block [readFrame 48 60 61 34,readFrame 49 60 61 35,
  .binary .add 49 49 49,.binary .sub 48 48 49,writeFrame 48 60 61 34]

/-- Native address alignment before materialization. All earlier input words apart from
the destination pointer remain available to the subsequent indirect reads. -/
theorem alignTallies_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base count : ℕ) (hb : (m ((pub 0).val+34)).val=base)
    (hc : (m ((pub 0).val+35)).val=count) (room : (pub 0).val+35<2^w) (fit : 2*count ≤ base) :
    ∃ es t mt, Runs pub mac alignTallies s m es t mt ∧ traceCost es ≤ alignTallies.slots ∧
      readings mt=Function.update (readings m) ((pub 0).val+34) (base-2*count) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) := by
  let z := NatState.ofWords s m
  have bl : base<2^w := hb ▸ (m ((pub 0).val+34)).isLt
  have safe : alignTallies.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [alignTallies,readFrame,writeFrame,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,
      NatState.ofWords,z,readings,hb,hc]; omega
  obtain ⟨es,t,mt,r,cost,eq⟩ := alignTallies.runFixed pub mac s m safe
  have e := congrArg NatState.mem eq
  refine ⟨es,t,mt,r,cost,?_,ordinary_run (by decide) r⟩
  simpa (config := {decide := true}) [alignTallies,readFrame,writeFrame,Code.block,Code.fixedEval,
    Code.evalNat,addressOp,Function.update,NatState.ofWords,z,readings,hb,hc,two_mul] using e

/-- The length-only local-bank endpoint replaces just the initial records pointer
of the same ordinary source frame. -/
def Arena.alignedSeed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  ({a with fresh := a.fresh+2*a.count} : Arena).seed pub m p

/-- The single native pointer update supplies exactly the ordinary allocator's expected input. -/
theorem Arena.seed_after_align {w : ℕ} (a : Arena) (pub : Arg → Word w) (m mt : Memory w)
    (p : ℕ) (before : a.alignedSeed pub m p)
    (image : readings mt=Function.update (readings m) ((pub 0).val+34) a.fresh) : a.seed pub mt p := by
  obtain ⟨dim,_,count,raw,teams,team,width,ptr,hw⟩ := before
  have read (j : ℕ) : (mt ((pub 0).val+j)).val=(Function.update (readings m) ((pub 0).val+34) a.fresh)
      ((pub 0).val+j) := congrFun image _
  simp [Arena.seed,read,Function.update,readings,dim,count,raw,teams,team,width,ptr,hw]

end DiagonalTallyRAM

namespace DiagonalTallyAllocation

open DiagonalTallyRAM

/-- The true scatter-record interval ends at the fixed subtotal address on every history. -/
def AfterTasks.arenaFor (a : AfterTasks) (count raw dim teams team width : ℕ) : Arena :=
  ⟨a.localBase-2*count,raw,dim,count,teams,team,width⟩

/-- Every prior physically emitted descriptor precedes the dynamically aligned record array. -/
theorem AfterTasks.arena_lower (a : AfterTasks) {count : ℕ} (bound : count ≤ a.bound.operands)
    (raw dim teams team width : ℕ) :
    a.fresh ≤ (a.arenaFor count raw dim teams team width).fresh := by
  change a.fresh ≤ a.fresh+2*a.bound.operands-2*count
  omega

/-- The local subtotal and entry-reader addresses depend only on the public length parameters.
In particular every legal history with the same dimensions uses the identical Fourier query bank. -/
theorem AfterTasks.fixed_outputs (a : AfterTasks) {count : ℕ} (bound : count ≤ a.bound.operands)
    (raw dim teams team width w : ℕ) :
    let ar := a.arenaFor count raw dim teams team width
    ar.frame.localBase=a.localBase ∧ ar.frame.claims=a.localBase+dim ∧
      ar.frame.totals=a.localBase+dim+teams*dim+dim ∧
      (ar.bitFrame w).dst=a.localBase+dim+teams*dim+dim+dim+1 := by
  have hb : 2*count ≤ a.localBase := by unfold localBase; omega
  simp [arenaFor,Arena.frame,Arena.bitFrame,Nat.sub_add_cancel hb]

/-- The length-only upper endpoint supplies the complete arithmetic arena bound. -/
theorem AfterTasks.arena_fits (a : AfterTasks) {count raw dim teams team width w frame : ℕ}
    (countBound : count ≤ a.bound.operands) (dir : frame+45 ≤ a.fresh)
    (rawBefore : raw+teams*dim*width ≤ a.fresh)
    (endFit : a.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (teamFit : team<teams) (teamsFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w) :
    (a.arenaFor count raw dim teams team width).Fits w frame := by
  have lo := a.arena_lower countBound raw dim teams team width
  have out := (a.fixed_outputs countBound raw dim teams team width w).2.2.2
  exact ⟨dir.trans lo,rawBefore.trans lo,by rw [out]; exact endFit,teamFit,teamsFit,widthFit,wpos⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAlignedEvaluation.lean
section

/-! # Complete fixed-address evaluation on the actual sparse operand count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize
open private supplied_unchanged from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

/-- Align the runtime record interval, initialize the fixed-address sums, and compute the
entire residue query at the length-only address installed in the entry-reader frame. -/
def alignedAllocateAndEvaluate : Code := .seq alignTallies allocateAndEvaluate

/-- Every operand still lies before a later fresh record boundary. -/
theorem supplied_mono {w : ℕ} (m : Memory w) {lo hi : ℕ} (hle : lo ≤ hi) (p : ℕ) (os : List Operand)
    (input : supplied m lo p os) : supplied m hi p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨word,before,res,fit,tail⟩ := input
    exact ⟨word.trans hle,⟨before.1.trans_le hle,before.2.1.trans_le hle,before.2.2.1.trans hle,
      fun j hj => (before.2.2.2 j hj).trans_le hle⟩,res,fit,ih _ tail⟩

/-- The same genuine sparse input and broadcast produce the exact common query bits,
with the additional alignment update touching only the dedicated frame pointer. -/
theorem alignedAllocateAndEvaluate_natural_runs {w : ℕ} (a : Arena) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (os : List Operand)
    (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (seed : a.alignedSeed pub m p) (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101<2^w)
    (ops : supplied m a.fresh p os)
    (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q ∧ q≠(pub 0).val+34)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q ∧ q≠(pub 0).val+34)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (bits : DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows))
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t m', Runs pub mac alignedAllocateAndEvaluate s m es t m' ∧
      traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j))=
        word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨a₀,u,mu,r₀,c₀,img,trace₀⟩ := alignTallies_runs pub mac s m _ _ seed.2.1 seed.2.2.1
    (by omega) (Nat.le_add_left _ _)
  change readings mu=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at img
  rw [Nat.add_sub_cancel] at img
  have keep (j : ℕ) (hn : j≠(pub 0).val+34) : mu j=m j := by
    apply Fin.ext
    change readings mu j=readings m j
    rw [img,Function.update_of_ne hn]
  have raw' : DiagonalTallyBits.WordsAt mu a.raw (broadcast a.width rows) :=
    DiagonalTallyBits.words_congr m mu a.raw a.width _ bits (by
      intro b hb
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb
      exact length_wordBits _) (by
      intro j hj hi
      simp only [broadcast,List.length_ofFn] at hi
      exact keep _ (rawSep _ hj hi).2)
  have ops' := supplied_unchanged m mu p a.fresh os ops (fun j hj => keep j (opSep j hj).2)
  obtain ⟨b,t,mt,r₁,c₁,tr₁,data⟩ := allocateAndEvaluate_natural_runs a pub mac u mu os p rows
    (a.seed_after_align pub m mu p seed img) fit hdir ops' (fun j hj => (opSep j hj).1)
    (fun j hj hi => (rawSep j hj hi).1) count coords raw' localCounts rowFit sumFit
  refine ⟨_,t,mt,r₀.seq r₁,?_,?_,data⟩
  · rw [show traceCost (a₀++b)=traceCost a₀+traceCost b from VPVNP.RAMBuckets.cost_append ..,Nat.add_assoc]
    exact Nat.add_le_add c₀ c₁
  · intro e he
    exact (List.mem_append.mp he).elim (trace₀ e) (tr₁ e)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocationRate.lean
section

/-! # Polynomial address room for length-only residue query pointers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- One-past-last query bit produced for any legal count in the indicated dimensions. -/
def AfterTasks.endAddress (a : AfterTasks) (dim teams w : ℕ) :=
  a.localBase+dim+teams*dim+dim+dim+1+dim*w

/-- A fixed polynomial controls the entire post-task region including the right-aligned
sparse record bank, common subtotal arrays and all serialized Fourier query words. -/
theorem AfterTasks.endAddress_le (a : AfterTasks) {K dim teams w : ℕ}
    (hb : a.bound.Le K) (hd : dim ≤ 2*K) (ht : teams ≤ K) (hw : w ≤ K) :
    a.endAddress dim teams w ≤ a.start+64*(K+1)^3 := by
  have b := a.polynomial_room hb
  have td := Nat.mul_le_mul ht hd
  have dw := Nat.mul_le_mul hd hw
  have cg := Nat.mul_le_mul hb.cells hb.gadgets
  unfold endAddress localBase Bounds.operands
  nlinarith [hb.uses,hb.vertices]

/-- The allocation formulas separate the live geometry sources and the complete
per-cell counter, row and header banks from the later typed task windows. -/
theorem BeforeTasks.ordered (a : BeforeTasks) :
    a.tailWidths+a.bound.cells ≤ a.supplement ∧
    a.supplement+a.bound.cells*a.bound.supplementStride ≤ a.counters ∧
    a.counters+2*a.bound.cells ≤ a.merged ∧ a.merged+a.bound.cells ≤ a.four ∧
    a.four+4*a.bound.cells ≤ a.six ∧ a.six+6*a.bound.cells ≤ a.ranges ∧
    a.ranges+2*a.bound.cells ≤ a.bundleTable ∧ a.bundleTable+6*a.bound.bundles ≤ a.limit := by
  exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportWrites.lean
section

/-! # Persistent reads from the actual chronological report writes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit Packing.BottomReports

/-- One physically contiguous block of report words written by the owner. -/
structure ReportWrite where
  /-- Absolute destination. -/
  address : ℕ
  /-- The actual successive natural scalar values. -/
  data : List ℕ

/-- Consecutive native stores as a numerical memory update. -/
def ReportWrite.apply (s : ReportWrite) (m : ℕ → ℕ) := Writer.write m s.address s.data

/-- Chronological execution of a list of compact write intervals. -/
def applyWrites (m : ℕ → ℕ) (ss : List ReportWrite) := ss.foldl (fun x s => s.apply x) m

/-- The two destination intervals have no shared word. -/
def ReportWrite.apart (s t : ReportWrite) :=
  s.address+s.data.length ≤ t.address ∨ t.address+t.data.length ≤ s.address

/-- Words outside every written range survive the whole report traversal. -/
theorem writes_outside (m : ℕ → ℕ) (ss : List ReportWrite) (a : ℕ)
    (no : ∀ t∈ss, a<t.address ∨ t.address+t.data.length ≤ a) : applyWrites m ss a=m a := by
  induction ss generalizing m with
  | nil => rfl
  | cons t ts ih =>
    change applyWrites (t.apply m) ts a=m a
    rw [ih _ (fun z hz => no z (.tail _ hz))]
    exact Writer.write_outside _ _ _ _ (no _ List.mem_cons_self)

/-- Every block is read back exactly after the whole write plan on disjoint physical intervals. -/
theorem writes_readback (m : ℕ → ℕ) (ss : List ReportWrite) (apart : ss.Pairwise ReportWrite.apart)
    (s : ReportWrite) (mem : s∈ss) :
    CellPacket.WordsAt (applyWrites m ss) s.address s.data := by
  induction ss generalizing m with
  | nil => simp at mem
  | cons t ts ih =>
    obtain ⟨dis,tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | ht
    · intro i
      change applyWrites (s.apply m) ts (s.address+i.val)=_
      rw [writes_outside _ _ _ (by
        intro u hu
        have h := dis u hu
        have hi := i.isLt
        rcases h with a | b <;> omega)]
      exact Writer.write_read _ _ _ i
    · exact ih (t.apply m) tail ht

private theorem written_as_words (base : ℕ) (values m : ℕ → ℕ) (len : ℕ) :
    written base values m len=Writer.write m base (List.ofFn fun i : Fin len => values i.val) := by
  funext p
  by_cases h : base ≤ p ∧ p<base+len
  · let i : Fin len := ⟨p-base,by omega⟩
    let j : Fin (List.ofFn fun k : Fin len => values k.val).length := ⟨i.val,by simp⟩
    have eq : p=base+i.val := by dsimp [i]; omega
    rw [eq,written_at _ _ _ i.isLt,show base+i.val=base+j.val by rfl,Writer.write_read]
    simp [j]
  · rw [written,ite_eq_right (by omega),Writer.write_outside _ _ _ _ (by simp; omega)]

/-- The actual bit-reference block and the five-word descriptor block of one writer. -/
def operandWrites (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind) : List ReportWrite :=
  [⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
   ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩]

theorem operandWrites_image (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind)
    (m : ℕ → ℕ) : f.image k m=applyWrites m (operandWrites f k) := by
  simp only [DiagonalTallyOperandArray.Frame.image,written_as_words,operandWrites,applyWrites,
    List.foldl_cons,List.foldl_nil,ReportWrite.apply]

/-- Chronological outputs for one original retained site. -/
def ReportBundle.writes (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  [⟨q.packed,TallySidecar.fields b.positions⟩,⟨q.supplement,(b.rows q).flatMap CellSparse.Packet.record⟩] ++
    operandWrites (b.frame l q.toReportCursor q.external) .unary

theorem ReportBundle.writes_image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) :
    b.image l q m=applyWrites m (b.writes l q) := by
  rw [image,operandWrites_image,writes]
  rfl

/-- The compact memory writes of all bundles in their stable physical order. -/
def bundleWrites (l : ReportLayout) : List ReportBundle → LocalReportCursor → List ReportWrite
  | [],_ => []
  | b::bs,q => b.writes l q ++ bundleWrites l bs (q.advance b)

theorem bundleWrites_image (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (m : ℕ → ℕ) :
    bundleImages l bs q m=applyWrites m (bundleWrites l bs q) := by
  induction bs generalizing q m with
  | nil => rfl
  | cons b bs ih =>
    rw [bundleImages,ih,b.writes_image,bundleWrites]
    simp only [applyWrites,List.foldl_append]

/-- Per-cell counter, width and sampled report words after emitting the physical bindings. -/
def ReportCell.finalWrites {l : ReportLayout} (c : ReportCell l) (endCursor : LocalReportCursor) :
    List ReportWrite :=
  [⟨l.counters+2*c.number,[endCursor.previousRows,endCursor.supplement-(l.supplement+c.number*l.supplementStride)]⟩,
   ⟨l.tailWidths+c.number,[endCursor.external-(c.external+c.supplied)]⟩,
   ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩]

/-- True compact layout of the entire cell, including the scalar words in the typed task input. -/
def ReportCell.writes {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  operandWrites (c.countFrame q) .count ++ bundleWrites l c.bundles (c.localStart q) ++
    c.finalWrites (c.localEnd q)

theorem ReportCell.writes_image {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :
    c.image q m=applyWrites m (c.writes q) := by
  simp only [image,finalImage,publishImage,prefixImage,bundleWrites_image,operandWrites_image,
    writes,finalWrites,applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,ReportWrite.apply]
  rfl

/-- Complete chronological plan for the true owned headers. -/
def cellWrites {l : ReportLayout} : List (ReportCell l) → ReportCursor → List ReportWrite
  | [],_ => []
  | c::cs,q => c.writes q ++ cellWrites cs (c.after q)

theorem cellWrites_image {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) :
    cellImages cs q m=applyWrites m (cellWrites cs q) := by
  induction cs generalizing q m with
  | nil => rfl
  | cons c cs ih =>
    rw [cellImages,ih,c.writes_image,cellWrites]
    simp only [applyWrites,List.foldl_append]

/-- Final dynamic count in the real frame word, after all owned-cell writes. -/
def prepareWrites {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :=
  cellWrites cs q ++ [⟨l.frame+35,[(cellOperands cs q).length]⟩]

theorem prepareWrites_image {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) :
    Function.update (cellImages cs q m) (l.frame+35) (cellOperands cs q).length =
      applyWrites m (prepareWrites cs q) := by
  rw [cellWrites_image,prepareWrites]
  simp only [applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,ReportWrite.apply,Writer.write]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportRanges.lean
section

/-! # Cursor advances and occupied physical intervals of report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- The number of compact packed source scalars in a list of genuine original bundles. -/
def packedWords (bs : List ReportBundle) := (bs.map fun b => 1+3*b.positions.length).sum

/-- Scalar length of the emitted supplemental checker rows for these genuine bundles. -/
def supplementWords (bs : List ReportBundle) := (bs.map fun b => 9*b.positions.length+6).sum

/-- Both cursor increments count actual emitted scalar words. -/
theorem bundle_fold_fields (bs : List ReportBundle) (q : LocalReportCursor) :
    let e := bs.foldl LocalReportCursor.advance q
    e.packed=q.packed+packedWords bs ∧ e.refs=q.refs+weightedCopies bs ∧
      e.descriptors=q.descriptors+5*weightedCopies bs ∧ e.supplement=q.supplement+supplementWords bs := by
  induction bs generalizing q with
  | nil => simp [packedWords,weightedCopies,supplementWords]
  | cons b bs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨p,r,d,s⟩ := ih (q.advance b)
    simp only [LocalReportCursor.advance,ReportCursor.afterBundle] at p r d s
    simp only [packedWords,weightedCopies,supplementWords,List.map_cons,List.sum_cons,Nat.mul_add]
    simp only [LocalReportCursor.advance,ReportCursor.afterBundle] at ⊢
    simp only [packedWords,weightedCopies,supplementWords] at p r d s
    omega

/-- Global streams after the count writer and every original bundle of one cell. -/
theorem cell_after_fields {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).packed=q.packed+packedWords c.bundles ∧
    (c.after q).refs=q.refs+l.gadgets*l.countWidth+weightedCopies c.bundles ∧
    (c.after q).descriptors=q.descriptors+5*(l.gadgets+weightedCopies c.bundles) := by
  obtain ⟨p,r,d,_⟩ := bundle_fold_fields c.bundles (c.localStart q)
  rw [← c.global_end q]
  exact ⟨p,r,by simpa [ReportCell.localEnd,ReportCell.localStart,ReportCursor.afterCounts,Nat.mul_add,Nat.add_assoc] using d⟩

/-- Total compact source-word stream of the selected team. -/
def teamPacked {l : ReportLayout} (cs : List (ReportCell l)) := (cs.map fun c => packedWords c.bundles).sum

/-- The actual terminal global cursors, including the fixed count block for every owned cell. -/
theorem cells_fold_fields {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    let e := cs.foldl (fun a c => c.after a) q
    e.packed=q.packed+teamPacked cs ∧ e.refs=q.refs+cs.length*(l.gadgets*l.countWidth)+teamWeighted cs ∧
      e.descriptors=q.descriptors+5*(cs.length*l.gadgets+teamWeighted cs) := by
  induction cs generalizing q with
  | nil => simp [teamPacked,teamWeighted]
  | cons c cs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨p,r,d⟩ := ih (c.after q)
    obtain ⟨cp,cr,cd⟩ := cell_after_fields c q
    simp only [teamPacked,teamWeighted,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add]
    simp only [teamPacked,teamWeighted,Nat.mul_add] at p r d
    rw [Nat.mul_add] at cd
    omega

/-- Half-open containment of the entire store block, allowing zero-word arrays. -/
def ReportWrite.within (s : ReportWrite) (a b : ℕ) := a ≤ s.address ∧ s.address+s.data.length ≤ b

private theorem row_length (b : ReportBundle) (q : LocalReportCursor) :
    ((b.rows q).flatMap CellSparse.Packet.record).length=9*b.positions.length+6 := by
  rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
  simp [Writer.Frame.zeroRow,
    CellSparse.Packet.record,CellSparse.Packet.port]

/-- The four physical output streams over a contiguous sequence of original bundles. -/
def bundleRange (q e : LocalReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨
    s.within q.descriptors e.descriptors ∨ s.within q.supplement e.supplement

theorem bundle_write_range (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (s : ReportWrite) (hs : s∈b.writes l q) : bundleRange q (q.advance b) s := by
  simp only [ReportBundle.writes,operandWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|(rfl|rfl)
  · exact Or.inl ⟨le_rfl,by simp [LocalReportCursor.advance,ReportCursor.afterBundle,TallySidecar.fields_length]; omega⟩
  · exact Or.inr (Or.inr (Or.inr ⟨le_rfl,by rw [row_length]; change q.supplement+(9*b.positions.length+6) ≤ q.supplement+9*b.positions.length+6; omega⟩))
  · exact Or.inr (Or.inl ⟨le_rfl,by simp [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrefs,
      LocalReportCursor.advance,ReportCursor.afterBundle,ReportBundle.useCount]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨le_rfl,by simp [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
      LocalReportCursor.advance,ReportCursor.afterBundle,ReportBundle.useCount]⟩))

theorem bundleWrites_range (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor)
    (s : ReportWrite) (hs : s∈bundleWrites l bs q) :
    bundleRange q (bs.foldl LocalReportCursor.advance q) s := by
  induction bs generalizing q with
  | nil => simp [bundleWrites] at hs
  | cons b bs ih =>
    rw [bundleWrites,List.mem_append] at hs
    simp only [List.foldl_cons]
    obtain ⟨p,r,d,a⟩ := bundle_fold_fields bs (q.advance b)
    rcases hs with hb|ht
    · have h := bundle_write_range b l q s hb
      unfold bundleRange ReportWrite.within at h ⊢
      omega
    · have h := ih (q.advance b) ht
      unfold bundleRange ReportWrite.within at h ⊢
      have hp : q.packed ≤ (q.advance b).packed := by change _ ≤ q.packed+1+3*b.positions.length; omega
      have hr : q.refs ≤ (q.advance b).refs := Nat.le_add_right ..
      have hd : q.descriptors ≤ (q.advance b).descriptors := Nat.le_add_right ..
      have ha : q.supplement ≤ (q.advance b).supplement := by change _ ≤ q.supplement+9*b.positions.length+6; omega
      omega

/-- The three globally contiguous output streams shared by all cells of one owner. -/
def cursorRange (q e : ReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨ s.within q.descriptors e.descriptors

/-- All other stores lie in the true global cell's supplemental rows, counter pair,
width word or freshly guessed tail of the receiving bank. -/
def cellRange {l : ReportLayout} (c : ReportCell l) (s : ReportWrite) :=
  let a := l.supplement+c.number*l.supplementStride
  s.within a (a+supplementWords c.bundles) ∨ s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth)

theorem cell_write_range {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (s : ReportWrite) (hs : s∈c.writes q) : cursorRange q (c.after q) s ∨ cellRange c s := by
  obtain ⟨p,r,d⟩ := cell_after_fields c q
  simp only [ReportCell.writes,List.mem_append] at hs
  rcases hs with (hc|hb)|hf
  · simp only [operandWrites,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> left
    · apply Or.inr; apply Or.inl
      simp [ReportWrite.within,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,r]
    · apply Or.inr; apply Or.inr
      simp [ReportWrite.within,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrows,d,Nat.mul_add]
  · have h := bundleWrites_range l c.bundles (c.localStart q) s hb
    obtain ⟨_,_,_,a⟩ := bundle_fold_fields c.bundles (c.localStart q)
    change bundleRange (c.localStart q) (c.localEnd q) s at h
    change (c.localEnd q).supplement=(c.localStart q).supplement+supplementWords c.bundles at a
    simp only [bundleRange,c.global_end q,ReportCell.localStart,ReportCursor.afterCounts,a] at h
    unfold cursorRange cellRange ReportWrite.within at *
    omega
  · right
    simp only [ReportCell.finalWrites,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> simp [cellRange,ReportWrite.within,c.bits_length]

/-- Each store from the whole chronological preparation belongs to an actual owned
cell or to one of the three persistent arrays between its initial and final cursors. -/
theorem cellWrites_range {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    cursorRange q (cs.foldl (fun a c => c.after a) q) s ∨ ∃ c∈cs, cellRange c s := by
  induction cs generalizing q with
  | nil => simp [cellWrites] at hs
  | cons c cs ih =>
    simp only [cellWrites,List.mem_append] at hs
    simp only [List.foldl_cons]
    obtain ⟨p,r,d⟩ := cell_after_fields c q
    obtain ⟨ep,er,ed⟩ := cells_fold_fields cs (c.after q)
    rcases hs with hc|ht
    · rcases cell_write_range c q s hc with h|h
      · left; unfold cursorRange ReportWrite.within at h ⊢; omega
      · exact Or.inr ⟨c,List.mem_cons_self,h⟩
    · rcases ih (c.after q) ht with h|⟨v,hv,h⟩
      · left; unfold cursorRange ReportWrite.within at h ⊢; omega
      · exact Or.inr ⟨v,.tail _ hv,h⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportDisjoint.lean
section

/-! # Separation of chronological writes into the four bundle streams and cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- Order of the four stream partitions over this range of original bundles. -/
def bundleOrdered (q e : LocalReportCursor) :=
  e.supplement ≤ q.packed ∧ e.packed ≤ q.refs ∧ e.refs ≤ q.descriptors

private theorem bundle_step_mono (q : LocalReportCursor) (b : ReportBundle) :
    q.supplement ≤ (q.advance b).supplement ∧ q.packed ≤ (q.advance b).packed ∧
      q.refs ≤ (q.advance b).refs ∧ q.descriptors ≤ (q.advance b).descriptors := by
  simp only [LocalReportCursor.advance,ReportCursor.afterBundle]
  omega

private theorem bundle_step_apart (l : ReportLayout) (q : LocalReportCursor) (b : ReportBundle)
    (h : bundleOrdered q (q.advance b)) : (b.writes l q).Pairwise ReportWrite.apart := by
  have len : ((b.rows q).flatMap CellSparse.Packet.record).length=9*b.positions.length+6 := by
    rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
    simp [Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  simp only [bundleOrdered,LocalReportCursor.advance,ReportCursor.afterBundle] at h
  simp only [ReportBundle.writes,operandWrites,List.cons_append,List.nil_append,List.pairwise_cons,
    List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,and_true,forall_eq_or_imp,
    forall_eq,false_implies,implies_true]
  simp only [ReportWrite.apart,ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
    DiagonalTallyOperandArray.Frame.nrefs,List.length_ofFn,TallySidecar.fields_length,len,ReportBundle.useCount] at *
  omega

/-- All bundle output blocks are pairwise disjoint once their actual four terminal
cursors fit before the next physical banks. -/
theorem bundleWrites_pairwise (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor)
    (h : bundleOrdered q (bs.foldl LocalReportCursor.advance q)) :
    (bundleWrites l bs q).Pairwise ReportWrite.apart := by
  induction bs generalizing q with
  | nil => simp [bundleWrites]
  | cons b bs ih =>
    simp only [List.foldl_cons,bundleOrdered] at h
    obtain ⟨p,r,d,a⟩ := bundle_fold_fields bs (q.advance b)
    have mono := bundle_step_mono q b
    rw [bundleWrites,List.pairwise_append]
    refine ⟨bundle_step_apart l q b (by unfold bundleOrdered; omega),
      ih (q.advance b) (by unfold bundleOrdered; omega),?_⟩
    intro s hs t ht
    have x := bundle_write_range b l q s hs
    have y := bundleWrites_range l bs (q.advance b) t ht
    unfold bundleRange ReportWrite.within at x y
    unfold ReportWrite.apart
    omega

/-- Every indexed bank used by this cell lies below the next shared partition. -/
def ReportCell.banksOrdered {l : ReportLayout} (c : ReportCell l) (packed : ℕ) :=
  c.external+c.supplied+c.tailWidth ≤ l.tailWidths ∧ l.tailWidths+c.number+1 ≤ l.supplement ∧
    l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ l.counters ∧
    l.counters+2*c.number+2 ≤ packed

/-- The guess interval and supplemental reservation of two genuine distinct cells
are disjoint, along with their width and counter words. -/
def ReportCell.banksApart {l : ReportLayout} (c d : ReportCell l) :=
  (c.external+c.supplied+c.tailWidth ≤ d.external+d.supplied ∨
    d.external+d.supplied+d.tailWidth ≤ c.external+c.supplied) ∧
  (l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ l.supplement+d.number*l.supplementStride ∨
    l.supplement+d.number*l.supplementStride+supplementWords d.bundles ≤ l.supplement+c.number*l.supplementStride) ∧
  c.number ≠ d.number

private theorem count_ranges {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (s : ReportWrite) (h : s∈operandWrites (c.countFrame q) .count) :
    s.within q.refs (c.localStart q).refs ∨ s.within q.descriptors (c.localStart q).descriptors := by
  simp only [operandWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp [ReportWrite.within,ReportCell.localStart,ReportCursor.afterCounts,
    ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrows,DiagonalTallyOperandArray.Frame.nrefs]

private theorem final_ranges {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (s : ReportWrite) (h : s∈c.finalWrites q) :
    s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth) := by
  simp only [ReportCell.finalWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp [ReportWrite.within,c.bits_length]

private theorem one_cell_pairwise {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (bounds : c.banksOrdered q.packed)
    (separate : (c.after q).packed ≤ q.refs ∧ (c.after q).refs ≤ q.descriptors) :
    (c.writes q).Pairwise ReportWrite.apart := by
  obtain ⟨p,r,d⟩ := cell_after_fields c q
  have ⟨ep,er,ed,ea⟩ := bundle_fold_fields c.bundles (c.localStart q)
  change (c.localEnd q).supplement=(c.localStart q).supplement+supplementWords c.bundles at ea
  have hp : (c.localEnd q).packed=(c.after q).packed := congrArg ReportCursor.packed (c.global_end q)
  have hr : (c.localEnd q).refs=(c.after q).refs := congrArg ReportCursor.refs (c.global_end q)
  have hd : (c.localEnd q).descriptors=(c.after q).descriptors := congrArg ReportCursor.descriptors (c.global_end q)
  unfold ReportCell.banksOrdered at bounds
  have bp : (bundleWrites l c.bundles (c.localStart q)).Pairwise ReportWrite.apart :=
    bundleWrites_pairwise _ _ _ (by
      change bundleOrdered (c.localStart q) (c.localEnd q)
      simp only [bundleOrdered,hp,hr,ea,ReportCell.localStart,ReportCursor.afterCounts]
      omega)
  have cp : (operandWrites (c.countFrame q) .count).Pairwise ReportWrite.apart := by
    simp [operandWrites,ReportWrite.apart,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,
      DiagonalTallyOperandArray.Frame.nrows]
    omega
  have fp : (c.finalWrites (c.localEnd q)).Pairwise ReportWrite.apart := by
    simp [ReportCell.finalWrites,ReportWrite.apart,c.bits_length]
    omega
  simp only [ReportCell.writes,List.pairwise_append]
  refine ⟨⟨cp,bp,?_⟩,fp,?_⟩
  · intro s hs t ht
    have x := count_ranges c q s hs
    have y := bundleWrites_range l c.bundles (c.localStart q) t ht
    change bundleRange (c.localStart q) (c.localEnd q) t at y
    simp only [bundleRange,hp,hr,hd,ea,ReportCell.localStart,ReportCursor.afterCounts,ReportWrite.within] at x y
    unfold ReportWrite.apart
    omega
  · intro s hs t ht
    have y := final_ranges c (c.localEnd q) t ht
    unfold ReportWrite.within at y
    unfold ReportWrite.apart
    rcases List.mem_append.mp hs with h|h
    · have x := count_ranges c q s h
      simp only [ReportWrite.within,ReportCell.localStart,ReportCursor.afterCounts] at x
      omega
    · have x := bundleWrites_range l c.bundles (c.localStart q) s h
      change bundleRange (c.localStart q) (c.localEnd q) s at x
      simp only [bundleRange,hp,hr,hd,ea,ReportCell.localStart,ReportCursor.afterCounts,ReportWrite.within] at x
      omega

/-- The global streams advance monotonically across cells. The four cell-indexed
partitions can be visited in any order with distinct receiving-bank and cell ordinals. -/
theorem cellWrites_pairwise {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (bank : ∀ c∈cs, c.banksOrdered q.packed) (distinct : cs.Pairwise ReportCell.banksApart)
    (ordered : let e := cs.foldl (fun a c => c.after a) q; e.packed ≤ q.refs ∧ e.refs ≤ q.descriptors) :
    (cellWrites cs q).Pairwise ReportWrite.apart := by
  induction cs generalizing q with
  | nil => simp [cellWrites]
  | cons c cs ih =>
    obtain ⟨bc,br⟩ := List.forall_mem_cons.mp bank
    obtain ⟨dc,dr⟩ := List.pairwise_cons.mp distinct
    dsimp only [List.foldl_cons] at ordered
    obtain ⟨p,r,d⟩ := cell_after_fields c q
    obtain ⟨ep,er,ed⟩ := cells_fold_fields cs (c.after q)
    rw [cellWrites,List.pairwise_append]
    refine ⟨one_cell_pairwise c q bc (by omega),ih (c.after q) (fun v hv => ?_) dr (by omega),?_⟩
    · have h := br v hv
      unfold ReportCell.banksOrdered at h ⊢
      omega
    · intro s hs t ht
      have x := cell_write_range c q s hs
      have y := cellWrites_range cs (c.after q) t ht
      unfold ReportCell.banksOrdered at bc
      unfold ReportWrite.apart
      rcases y with y|⟨v,hv,y⟩
      · simp only [cursorRange,cellRange,ReportWrite.within] at x y
        omega
      · have bv := br v hv
        have different := dc v hv
        simp only [ReportCell.banksOrdered,ReportCell.banksApart] at bv different
        simp only [cursorRange,cellRange,ReportWrite.within] at x y
        omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportOperandSource.lean
section

/-! # Reading the source fields and absolute pointer arrays of actual report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

/-- Read a block after the full native write history. -/
def present {w : ℕ} (m : Memory w) (s : ReportWrite) := CellPacket.WordsAt (readings m) s.address s.data

/-- The genuine output segments give every pointer that the operand materializer probes. -/
theorem arraysAt_of_present {w : ℕ} (m : Memory w) (f : Frame) (k : Kind)
    (read : ∀ s∈operandWrites f k,present m s) : f.ArraysAt k (readings m) := by
  have refs := read ⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩ (by simp [operandWrites])
  have desc := read ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩ (by simp [operandWrites])
  constructor
  · intro i hi
    simpa using desc ⟨i,by simpa using hi⟩
  · intro i hi
    simpa using refs ⟨i,by simpa using hi⟩

private theorem source_fields (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i]?=(ps[i]?).map Position.parameter ∧
    (ps.flatMap Position.fields)[3*i+1]?=(ps[i]?).map Position.place := by
  induction ps generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i => simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

/-- Real packed scalar positions read the immutable parameter name and exponent place of each
specific clone. The bounds also handle bundles with no copies without any division probe. -/
theorem ReportBundle.sourceWords {w : ℕ} (b : ReportBundle) (q : ReportCursor) (m : Memory w)
    (stored : present m ⟨q.packed,fields b.positions⟩) (i : Fin b.useCount) :
    let a := q.packed+3*(i.val/b.header.copies)+1
    (m a).val=(b.source i).parameter ∧ (m (a+1)).val=(b.source i).place := by
  have hi := i.isLt
  change i.val<b.positions.length*b.header.copies at hi
  have hb : 0<b.header.copies := by
    by_contra! hz
    have e : b.header.copies=0 := by omega
    simp [e] at hi
  let j := i.val/b.header.copies
  have hj : j<b.positions.length := (Nat.div_lt_iff_lt_mul hb).mpr hi
  have h0 : 3*j+1<(fields b.positions).length := by rw [fields_length]; omega
  have h1 : 3*j+1+1<(fields b.positions).length := by rw [fields_length]; omega
  have a0 := stored ⟨3*j+1,h0⟩
  have a1 := stored ⟨3*j+1+1,h1⟩
  have src := source_fields b.positions j
  have f0 : (fields b.positions)[3*j+1]?=some (b.source i).parameter := by
    simpa [fields,source,List.getElem?_eq_getElem hj,j] using src.1
  have f1 : (fields b.positions)[3*j+1+1]?=some (b.source i).place := by
    simpa [fields,source,List.getElem?_eq_getElem hj,j] using src.2
  simp only [List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,Option.some.injEq] at f0 f1
  change (m (q.packed+3*j+1)).val=_ ∧ (m (q.packed+3*j+1+1)).val=_
  constructor
  · simpa only [readings,Nat.add_assoc] using a0.trans f0
  · simpa only [readings,Nat.add_assoc] using a1.trans f1

/-- Every five-word descriptor is available to the native materializer at its actual position. -/
def residents {w : ℕ} (m : Memory w) : ℕ → List Operand → Prop
  | _,[] => True
  | p,o::os => o.resident m p ∧ residents m (p+5) os

/-- Concatenation preserves the five-word physical stride. -/
theorem residents_append {w : ℕ} (m : Memory w) (p : ℕ) (xs ys : List Operand)
    (hx : residents m p xs) (hy : residents m (p+5*xs.length) ys) : residents m p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa using hy
  | cons x xs ih =>
    exact ⟨hx.1,ih (p+5) hx.2 (by simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hy)⟩

/-- Per-ordinal physical reads imply readiness of the whole finite block. -/
theorem residents_ofFn {w n : ℕ} (m : Memory w) (p : ℕ) (os : Fin n → Operand)
    (each : ∀ i, (os i).resident m (p+5*i.val)) : residents m p (List.ofFn os) := by
  induction n generalizing p with
  | zero => simp [residents]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using each 0,ih (p+5) (fun i => os i.succ) ?_⟩
    intro i
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using each i.succ

/-- From actual operand reads, only address ranges and ordinary arithmetic bounds remain
to obtain the verified materializer's full source condition. -/
theorem supplied_of_residents {w : ℕ} (m : Memory w) (p limit : ℕ) (os : List Operand)
    (inputs : residents m p os) (room : p+5*os.length ≤ limit)
    (bounds : ∀ o∈os, o.before limit ∧ o.fits w) : supplied m limit p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    simp only [List.length_cons,Nat.mul_succ] at room
    have head := bounds o List.mem_cons_self
    exact ⟨by omega,head.1,inputs.1,head.2,ih (p+5) inputs.2 (by omega)
      (fun x hx => bounds x (.tail _ hx))⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportBitsRead.lean
section

/-! # Absolute readback and uniqueness of the compact report choice bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord

/-- Each physical raw bit in a list occupies one ordinary word. -/
def literalBitsAt (m : ℕ → ℕ) (p : ℕ) (bs : List Bool) := CellPacket.WordsAt m p (bs.map Bool.toNat)

/-- Read a list of bundles in the same order as the actual use report tail. -/
def useBitsAt (m : ℕ → ℕ) : ℕ → List ReportBundle → Prop
  | _,[] => True
  | p,b::bs => (∀ i : Fin b.useCount,m (p+i.val)=(b.uses i).toNat) ∧
    useBitsAt m (p+b.useCount) bs

private theorem ofFn_bits {n : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin n → Bool)
    (h : literalBitsAt m p (List.ofFn f)) (i : Fin n) : m (p+i.val)=(f i).toNat := by
  simpa using h ⟨i.val,by simp⟩

private theorem count_bits {u H : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin u → Fin H → Bool)
    (h : literalBitsAt m p (List.ofFn fun g => List.ofFn (f g)).flatten) :
    ∀ g j, m (p+g.val*H+j.val)=(f g j).toNat := by
  induction u generalizing p with
  | zero => exact fun g => g.elim0
  | succ u ih =>
    rw [literalBitsAt,List.ofFn_succ,List.flatten_cons,List.map_append] at h
    intro g
    refine Fin.cases ?_ (fun i j => ?_) g
    · intro j
      simpa using ofFn_bits m p (f 0) h.left j
    · have hr : literalBitsAt m (p+H) (List.ofFn fun g => List.ofFn (f g.succ)).flatten := by
        simpa only [literalBitsAt,List.length_map,List.length_ofFn] using h.right
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (p+H) (fun g => f g.succ) hr i j

private theorem use_bits (m : ℕ → ℕ) (p : ℕ) (bs : List ReportBundle)
    (h : literalBitsAt m p (bs.flatMap fun b => List.ofFn b.uses)) : useBitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [literalBitsAt,List.flatMap_cons,List.map_append] at h
    exact ⟨ofFn_bits m p b.uses h.left,ih (p+b.useCount) (by
      simpa only [literalBitsAt,List.length_map,List.length_ofFn,ReportBundle.useCount] using h.right)⟩

/-- Any later memory retaining the genuine contiguous choice words supplies the checked
gadget fields and exactly one use bit per represented marked copy. -/
theorem ReportCell.readBits {l : ReportLayout} (c : ReportCell l) (m : ℕ → ℕ)
    (h : literalBitsAt m (c.external+c.supplied) c.bits) :
    (∀ g j, m (c.external+c.supplied+g.val*l.countWidth+j.val)=(c.counts g j).toNat) ∧
    useBitsAt m (c.external+c.supplied+l.gadgets*l.countWidth) c.bundles := by
  rw [literalBitsAt,bits,List.map_append] at h
  refine ⟨count_bits _ _ _ h.left,use_bits _ _ _ ?_⟩
  simpa [literalBitsAt,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] using h.right

/-- Checking a fixed-width gadget multiplicity forces every physically guessed digit of it. -/
theorem countBits_unique {n : ℕ} (a b : Fin n → Bool)
    (h : value (List.ofFn a)=value (List.ofFn b)) : a=b :=
  List.ofFn_injective (eq_of_length_value (by simp) h)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorSupplementalSources.lean
section

/-! # Original chunk sources on the memory between the supplemental and exterior passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellSparse CellSparse.Packet

variable {w count tasks controls : ℕ} {Site : Type}

/-- The source placement restricted to the packet metadata read by the supplemental pass. -/
def Owned.metadata (o : Owned Site) : Placed Site := { o.placed with external := [] }

/-- The original descriptor prefix, original-site bodies, geometry and supplemental
records supply all the metadata reads before an exterior buffer is encoded. -/
theorem metadataOriginal (o : Owned Site) (m : Memory w)
    (rows : WordsAt (readings m) o.placed.descriptorBase (CellPacket.descriptors (prefixChunks o.placed)))
    (boxes : ∀ c ∈ prefixChunks o.placed, c.Stored (readings m))
    (geom : WordsAt (readings m) o.geometry (fieldList record o.placed.rows++fieldList vector o.placed.reports))
    (supp : WordsAt (readings m) o.layout.supplement (o.extra.flatMap record)) :
    Original o.metadata o.layout o.geometry o.extra m := by
  refine ⟨rows,boxes,geom,supp,?_⟩
  intro j hj
  exact False.elim (Nat.not_lt_zero j hj)

/-- The real seven-word row survives the supplemental stores. Its full patched
descriptor stream and original-site sources are readable before the sparse pass
publishes the encoded exterior and its two replacement operands. -/
theorem patchedMetadata (m : Memory w) (owned : ℕ → Owned Site) (i : ℕ) (hi : i<count) :
    let o := owned i
    let cells := fun j => (owned j).cell
    let patched := written m cells count
    o.typed.Stored m tasks i →
    Stored o.cell tasks controls i m → Room o.cell w →
    o.layout.reportWords=(fieldList vector o.placed.reports).length →
    o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail →
    Original o.metadata o.layout o.geometry o.extra m →
    (o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged) →
    (∀ k ≤ i, ∀ a, originalSource o.metadata o.layout o.geometry o.extra a → (cells k).Outside a) →
    (∀ k, i < k → k < count → ∀ a,
      (⟨Supplement.task o.layout o.metadata o.geometry o.extra,o.callRow⟩ : TypedBatch.Task).SourceAt tasks i a →
      (cells k).Outside a) →
    (∀ k < count, ∀ j < 7, (cells k).Outside (tasks+7*i+j)) →
    o.typed.Stored patched tasks i ∧
      WordsAt (readings patched) o.typed.cell.descriptorBase (CellPacket.descriptors o.typed.cell.chunks) ∧
      ∀ c ∈ o.typed.cell.chunks, c.Stored (readings patched) := by
  intro o cells patched row scalars room report prefixEnd original self early later taskRows
  have source := typed_stored m cells hi o.metadata o.geometry o.callRow o.extra rfl report prefixEnd
    scalars room original self early later
  exact ⟨task_row m cells o.typed row taskRows,source.descriptors,source.chunks⟩

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end
