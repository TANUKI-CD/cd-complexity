-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.CubeScatterSharedStreams
import OAI.Computability.BorderVNP.RoutingISATableProof
import OAI.Computability.BorderVNP.CubeISAPacketTally
import OAI.Computability.BorderVNP.TransmissionCost
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.CubeMeanPacked

-- OAI/Computability/BorderVNP/CubeISAOwnedPacketStage.lean
section

/-! # Packet scatter and vertex stages from the installed side of an owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Cube.Physical.Owned Cube.Tally DiagonalResidueRAM VPVNP.BurstRAM Owned OwnedVertex

variable {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
variable (D : PacketRowData n l.d l.blocks b h K s)

/-- Fixed native packet scatter including its register initialization. -/
def packetStage (n b h K s : ℕ) : Code :=
  .seq (OwnedRowSetup.packet n b h K s) (rowLoop (packetCandidate n) (ownedPacket n b h K s))

/-- Cost of initializing and traversing the packet candidates with their actual callback. -/
def packetStageCost (n d blocks b h K s : ℕ) : ℕ :=
  (OwnedRowSetup.packet n b h K s).slots +
    ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1)

/-- Common word-fit conditions for both the packet scatter and the later vertex pass. -/
structure PacketRoom (l : OwnedRowSetup.Layout) (w n b h K s frame : ℕ) : Prop where
  /-- Frame addresses and local mixed-radix operands. -/
  layout : l.Fits w n frame
  /-- Local packet counter bound fits. -/
  trials : packetTrials n l.d l.blocks < 2^w
  /-- Selector and physical vertex ranges fit the actual machine word. -/
  keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w
  /-- The fixed packet bank stride fits the machine word. -/
  stride : bankWidth n b h K s < 2^w
  /-- The packet bank has at least one physical position. -/
  positive : 0 < bankWidth n b h K s
  /-- The exclusive end of the full stable packet bank. -/
  bank : l.bank+(l.d*l.d)^(n+1)*2*l.blocks*bankWidth n b h K s ≤ 2^w

/-- Scalar and memory effects of the real setup, including all inputs subsequently
consumed by the packet scatter and the vertex-directory callback. -/
theorem preparePacketStage (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s) :
    TraceRun pub mac (OwnedRowSetup.packet n b h K s) r m [] (OwnedRowSetup.packet n b h K s).slots
      (fun t mt => packetReady (blocks := l.blocks) D.axis D.pair D.stride D.base 0 (.ofWords t mt) ∧
        readings t 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val ∧
        readings t 5 = n ∧ readings t 8 = selectorWidth n K h ∧
        readings t 9 = Fintype.card (Selector n K h) ∧
        (∀ j, OwnedRowSetup.Held j → readings t j = readings r j) ∧ mt = m) := by
  have count : Fintype.card (Selector n K h) < 2^w := (le_max_left ..).trans_lt fit.keys
  have width : selectorWidth n K h < 2^w := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans_lt count
  apply (traceRun_unsigned (OwnedRowSetup.packet_run pub mac r m l D.axis D.pair b h K s loaded fit.layout
    fit.trials width count fit.stride entry.zero entry.one entry.axis entry.left entry.right)
    (OwnedRowSetup.packet_unsigned n b h K s)).mono le_rfl
  rintro t mt ⟨ready,dim,bits,choices,keep,memory⟩
  refine ⟨stride ▸ base ▸ ready,(keep 3 (by decide)).trans group,dim,bits,choices,keep,?_⟩
  exact funext fun j => Fin.ext (congrFun memory j)

/-- A strict-side packet scatter entered directly from the outer symbol pair.
Only actual selected packets supply private choices or update the bank. -/
theorem packetStage_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s)
    (prepared : D.PreparedRow src m) :
    TraceRun pub mac (packetStage n b h K s) r m (rowChoices packetTrialValid D.choices)
      (packetStageCost n l.d l.blocks b h K s) (fun t mt =>
        let z := D.before m (packetTrials n l.d l.blocks)
        Keeps r t ∧ t 36 = word w z.sel ∧ t 37 = word w z.cross ∧ mt = z.mem) := by
  let z := D.before m (packetTrials n l.d l.blocks)
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w z.sel ∧ t 37 = word w z.cross ∧ mt = z.mem
  have first := preparePacketStage l D pub mac r m entry group loaded fit base stride
  have run := first.seq (Q := post) (fun u mu hi => by
    obtain ⟨ready,owner,dim,bits,card,keep,hm⟩ := hi
    subst mu
    have en : D.Entry u m := ⟨ready,owner,(keep 4 (by decide)).trans entry.axis,dim,bits,card,
      (Fin.ext (keep 36 (by decide))).trans sel,(Fin.ext (keep 37 (by decide))).trans cross⟩
    have low : selectorWidth n K h ≤ D.stride := by rw [stride]; unfold bankWidth supplyBase; omega
    have bank : D.base+(l.d*l.d)^(n+1)*2*l.blocks*D.stride ≤ 2^w := by rw [base,stride]; exact fit.bank
    apply (D.scatterRow_run pub mac src u m en prepared (stride ▸ fit.positive) low bank fit.keys).mono le_rfl
    intro t mt result
    exact ⟨keeps_setup_loop keep result.low,result.selector,result.crossing,result.memory⟩)
  simpa only [packetStage,packetStageCost,post,z,List.nil_append] using run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedVertexStage.lean
section

/-! # Writing the owned vertices from the actual packet-bank selector words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

/-- Initialize the mixed-radix iterator and emit the vertices on this side of the row. -/
def vertexStage (n b h K s : ℕ) : Code := .seq (OwnedRowSetup.packet n b h K s) (vertexRow n)

/-- Tick allowance for preparation, packet selection, and the actual three-word vertex records. -/
def vertexStageCost (n d blocks b h K s : ℕ) : ℕ :=
  (OwnedRowSetup.packet n b h K s).slots + ((∑ t : Fin (packetTrials n d blocks),
    (6*n+22 + if packetTrialValid t then 2+emitPacketCost n (selectorWidth n K h) else 1))+1)

/-- The vertex row has an unsigned trace and keeps both routed stream cursors. -/
theorem vertexRow_frame (n : ℕ) : (vertexRow n).unsigned = true ∧ (vertexRow n).keeps 36 = true ∧
    (vertexRow n).keeps 37 = true := by
  obtain ⟨u,c36,c37⟩ := packetCandidate_frame n
  change ((packetCandidate n).unsigned && true) = true ∧
    ((packetCandidate n).keeps 36 && true) = true ∧ ((packetCandidate n).keeps 37 && true) = true
  simpa only [Bool.and_true] using And.intro u (And.intro c36 c37)

/-- The complete vertex stage is deterministic. In particular the selector already in
addressed memory determines every directory word on any returning path. -/
theorem vertexStage_deterministic (n b h K s : ℕ) : (vertexStage n b h K s).deterministic = true := by
  change ((OwnedRowSetup.packet n b h K s).deterministic && ((packetCandidate n).deterministic && true)) = true
  simp [OwnedRowSetup.packet_deterministic,packetCandidate_deterministic]

/-- Installed selector bits produce the exact dense vertex directory. The row advances only
its output cursor among the outer control registers. Both routed stream cursors survive. -/
theorem vertexStage_run {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
    (D : PacketRowData n l.d l.blocks b h K s) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (out : ℕ) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s) (output : readings r 7 = out)
    (bankRoom : D.base+(l.d*l.d)^(n+1)*2*l.blocks*D.stride ≤ out)
    (directoryRoom : out+(2*l.blocks*(l.d.choose 2)^n)*(3*2^n) < 2^w)
    (stored : ∀ p : Packet n l.d l.blocks, p.1.1 D.axis = D.pair →
      SelectorRead.Stored (readings m) (bankAt D.base D.stride p) (D.select p)) :
    TraceRun pub mac (vertexStage n b h K s) r m [] (vertexStageCost n l.d l.blocks b h K s) (fun t mt =>
      (∀ j, Control j → j ≠ 7 → t j = r j) ∧ t 36 = r 36 ∧ t 37 = r 37 ∧
      readings t 7 = out+(2*l.blocks*(l.d.choose 2)^n)*(3*2^n) ∧
      readings mt = (rowImage (blocks := l.blocks) D.axis D.pair D.high D.base D.stride
        (selectorWidth n K h) out (readings m) (packetTrials n l.d l.blocks)).2) := by
  have width : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow ((le_max_left ..).trans fit.keys.le)
  have within : selectorWidth n K h ≤ D.stride := by rw [stride]; unfold bankWidth supplyBase; omega
  have small : 3 < 2^w := by have h := fit.layout.primary; omega
  have valid (p : Packet n l.d l.blocks) (hp : p.1.1 D.axis = D.pair) :
      SelectorRead.Valid (readings m) (bankAt D.base D.stride p) (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    have word := stored p hp
    refine ⟨fun j hj => ?_,word.rank ▸ (selectorOrder n K h (D.select p)).isLt⟩
    rw [word ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  change TraceRun pub mac (.seq _ _) r m ([] ++ []) (_ + _) _
  apply (preparePacketStage l D pub mac r m entry group loaded fit base stride).seq
  rintro u mu ⟨ready,owner,dim,bits,choices,keep,hm⟩
  subst mu
  have tested := vertexRow_run pub mac D.axis D.pair D.high D.base D.stride out (selectorWidth n K h)
    (Fintype.card (Selector n K h)) u m ready owner ((keep _ (by decide)).trans entry.axis) dim
    ((keep _ (by decide)).trans output) bits choices (stride ▸ fit.positive) width within bankRoom
    directoryRoom fit.trials ((le_max_right ..).trans fit.keys.le) small
  obtain ⟨unsigned,c36,c37⟩ := vertexRow_frame n
  obtain ⟨es,t,mt,run,ok,cost,image,cursor,_,low⟩ := traceRun_unsigned (tested.complete valid) unsigned
  refine ⟨es,t,mt,run,ok,cost,?_,(run.keepsReg c36).trans (Fin.ext (keep _ (by decide))),
    (run.keepsReg c37).trans (Fin.ext (keep _ (by decide))),cursor,image⟩
  intro j hj h7
  have bounds := (by decide : ∀ j : Reg, Control j → j.val < 24 ∧ j ≠ 18 ∧ OwnedRowSetup.Held j) j hj
  exact Fin.ext ((low j bounds.1 h7 bounds.2.1).trans (keep j bounds.2.2))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedSingleTape.lean
section

/-! # Encoding a singleton row's local bit fields from a chronological tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- The diagonal singleton loop consumes one private bit at each used slot, while the
off-diagonal loop has only shared loads. -/
theorem localBits_eq (t : Fin (singlePairTrials n d)) :
    D.localBits t = if D.left = D.right then D.bits t else [] := by
  unfold localBits positions
  generalize D.bits t = bs
  by_cases eqn : D.left = D.right <;> simp only [eqn,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,singlePositions]
  all_goals induction bs <;> simp_all only [List.map_nil,List.map_cons,List.flatMap_nil,List.flatMap_cons,
    Position.digit,Digit.choices,List.singleton_append,List.nil_append]

/-- Predicted number of private bits at this trial. -/
def privateWidth (t : Fin (singlePairTrials n d)) :=
  if D.selected t ∧ D.left = D.right then len else 0

/-- Replace only the singleton values at a diagonal grouping pair, by the successive tape bits
of the corresponding label trial. Every off-diagonal source bit is left in place. -/
def withTape (tape : ℕ → Bool) : SingleRowData n d len :=
  let draw (p : Label (n+1) d × Label (n+1) d) (j : Fin len) :=
    if h : D.left = D.right ∧ p.1 D.axis = D.left ∧ p.2 D.axis = D.right then
      let t := (singleOrderedPairs D.axis D.left D.right).symm ⟨p,h.2⟩
      tape (ChoiceTape.offset D.privateWidth t.val + j.val)
    else D.value p j
  {D with value := draw}

/-- Original values are retained on every crossing singleton and every label pair outside
the visited diagonal row. -/
theorem withTape_exterior (tape : ℕ → Bool) (p : Label (n+1) d × Label (n+1) d)
    (outside : ¬(D.left = D.right ∧ p.1 D.axis = D.left ∧ p.2 D.axis = D.right)) :
    (D.withTape tape).value p = D.value p := by
  funext j
  simp only [withTape,outside,dite_false]

/-- The recovered fields give the specified consecutive bit slice at a selected diagonal trial. -/
theorem withTape_diagonal (tape : ℕ → Bool) (same : D.left = D.right) (t : Fin (singlePairTrials n d)) :
    (D.withTape tape).bits t = ChoiceTape.segment tape (ChoiceTape.offset D.privateWidth t.val) len := by
  let p := (singleOrderedPairs D.axis D.left D.right) t
  have yes : D.left = D.right ∧ p.val.1 D.axis = D.left ∧ p.val.2 D.axis = D.right := ⟨same,p.property⟩
  have back : (singleOrderedPairs D.axis D.left D.right).symm ⟨p.val,yes.2⟩ = t := Equiv.symm_apply_apply ..
  apply List.ext_getElem (by simp [bits,ChoiceTape.segment])
  intro j hj _
  simp only [bits,List.getElem_ofFn]
  change (D.withTape tape).value p.val _ = _
  simp only [withTape,dite_eq_left yes,back,ChoiceTape.segment,List.getElem_map,List.getElem_range',Nat.one_mul]

/-- The starting crossing address does not depend on private diagonal singleton values. -/
theorem withTape_cursor (tape : ℕ → Bool) (m : Memory w) (k : ℕ) :
    ((D.withTape tape).before m k).1 = (D.before m k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [(D.withTape tape).before_visit m t yes,D.before_visit m t yes]
        exact congrArg (· + D.crossWords) ih
      · rw [(D.withTape tape).before_skip m t yes,D.before_skip m t yes]
        exact ih
    · simpa only [before,hk,dite_false] using ih

/-- The guessed singleton values can be replaced while retaining every routed-source requirement. -/
theorem prepared_withTape {src : Set ℕ} (tape : ℕ → Bool) (m : Memory w) (ready : D.PreparedRow src m) :
    (D.withTape tape).PreparedRow src m := by
  intro t ok
  rw [D.withTape_cursor]
  apply (ready t ok).of_routed
  change (singlePositions (decide (D.left=D.right)) (D.bits t)).map Position.routed =
    (singlePositions (decide (D.left=D.right)) ((D.withTape tape).bits t)).map Position.routed
  by_cases same : D.left = D.right
  · simp [same,singlePositions,bits,Function.comp_def,Position.routed]
  · have keep := D.withTape_exterior tape (D.pair t) (by simp [same])
    change _ = (singlePositions _ (List.ofFn ((D.withTape tape).value (D.pair t)))).map _
    rw [keep]
    rfl

/-- The full native row consumes exactly the initial slice predicted by its fixed trial widths. -/
theorem withTape_choices (tape : ℕ → Bool) :
    rowChoices (D.withTape tape).selected (D.withTape tape).localBits =
      ChoiceTape.segment tape 0 (ChoiceTape.offset D.privateWidth (singlePairTrials n d)) := by
  apply ChoiceTape.row_segment
  intro t
  change (if D.selected t then (D.withTape tape).localBits t else []) = _
  by_cases valid : D.selected t <;> by_cases same : D.left = D.right
  · rw [ite_eq_left valid,localBits_eq,ite_eq_left (show (D.withTape tape).left = (D.withTape tape).right from same),D.withTape_diagonal tape same t]
    simp [privateWidth,same,valid]
  · rw [ite_eq_left valid,localBits_eq,ite_eq_right (show (D.withTape tape).left ≠ (D.withTape tape).right from same)]
    simp [privateWidth,same,ChoiceTape.segment]
  all_goals simp [valid,privateWidth,ChoiceTape.segment]

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedSingleRowInverse.lean
section

/-! # Recovering every singleton-row return from its actual private bit tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- All fetched singleton-row instructions, including the symbolic candidate guard, have
the ordinary native opcode tag. -/
theorem native_tags (n : ℕ) : ∀ pc, (rowLoop (singleCandidate n) scatterSingle).program.tag pc = .native := by
  apply Code.program_tag_native
  have cand := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [rowLoop,Code.nativeOnly,cand,body,Bool.and_self]

/-- On every returning singleton row, zero-extension of its actual chronological choice word
reconstructs the selected diagonal bits. This yields the exact memory, cursors, private-choice
sequence, event signs and tick bound, retaining all original crossing and off-row values. -/
theorem recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (initial : Bank w) (m₀ : Memory w) (entry : D.Entry initial)
    (prepared : D.PreparedRow src m₀) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m₀ ((pub 0).val+56) = d^(n+1)) (bankAt : readings m₀ ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : d^(n+1)*d^(n+1) ≤ 2^w)
    (allocation : D.bank+d^(n+1)*d^(n+1)*len < 2^w)
    {es t mt} (run : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) initial m₀ es t mt) :
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      traceCost es ≤ (∑ t : Fin (singlePairTrials n d), (6*n+17+3 + if D.selected t then startSingle.slots+5*len+2 else 1))+1 ∧
      E.At initial m₀ (singlePairTrials n d) t mt := by
  intro E
  let bs := es.flatMap TeamRAM.Event.choices
  let tape := ChoiceTape.extend bs
  have start : E.Entry initial := ⟨entry.zero,entry.one,entry.radix,entry.tails,entry.place,entry.left,
    entry.right,entry.start,entry.bound,entry.width,entry.selector,entry.crossing⟩
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := E.scatterRow_run pub mac src initial m₀ start
    (D.prepared_withTape tape m₀ prepared) frameZ frameBank zAt bankAt frameFit keys allocation
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (singlePairTrials n d))
  have agree := (congrArg (· ++ a) (tr.2.1.trans (D.withTape_choices tape))).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (native_tags n) canon run agree
  exact ⟨tr,cost,state⟩

/-- Equal actual private bits determine a unique chronological singleton-row return. -/
theorem unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt fs y my}
    (first : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) r m es t mt)
    (second : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) r m fs y my)
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = y ∧ mt = my :=
  unique_returns (native_tags n) first second (tail := []) (tail' := []) (by simpa using eqn)

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedStageInverse.lean
section

/-! # Converse and trace uniqueness for the complete oriented singleton stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- The entire addressed setup and singleton row have native tags. -/
theorem singleStage_nativeOnly (n : ℕ) : (singleStage n).nativeOnly = true := by
  have setup : OwnedRowSetup.single.nativeOnly = true := by decide
  have candidate := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [singleStage,rowLoop,Code.nativeOnly,setup,candidate,body,Bool.and_self]

/-- All PCs of the two successive setup and scatter stages, including both label swaps, are native. -/
theorem doubleStage_native (n : ℕ) : ∀ pc, (doubleStage n).program.tag pc = .native := by
  apply Code.program_tag_native
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [doubleStage,Code.nativeOnly,singleStage_nativeOnly,swap,Bool.and_self]

/-- Every return from the complete addressed singleton stage, including its frame reads, is
the physical scatter of the reconstructed diagonal values on that exact chronological tape. -/
theorem singleStage_recover {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.left D.right r)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (prepared : D.PreparedRow src m) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : D.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w)
    {es t mt} (run : Runs pub mac (singleStage n) r m es t mt) :
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    let out := E.before m (singlePairTrials n l.d)
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧ traceCost es ≤ singleStageCost D ∧
      Keeps r t ∧ t 36 = word w D.selector ∧ t 37 = word w out.1 ∧ mt = out.2 := by
  intro E out
  let bs := es.flatMap TeamRAM.Event.choices
  let tape := ChoiceTape.extend bs
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := singleStage_run pub mac l E src r m entry sel cross loaded fit
    (D.prepared_withTape tape m prepared) frameZ frameBank zAt bankAt frameFit keys allocation
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (singlePairTrials n l.d))
  have agree := (congrArg (· ++ a) (tr.2.1.trans (D.withTape_choices tape))).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns ((singleStage n).program_tag_native (singleStage_nativeOnly n)) canon run agree
  exact ⟨tr,cost,state⟩

/-- Between distinct groups all singleton words are loaded from the shared crossing list. -/
theorem strictChoices {n d len : ℕ} (D : SingleRowData n d len) (strict : D.left ≠ D.right) :
    rowChoices D.selected D.localBits = [] := by
  have empty (t) : D.localBits t = [] := by rw [D.localBits_eq,ite_eq_right strict]
  simp [rowChoices,empty]

/-- If the two addressed passes run at opposite orientations of a strict row, the forward
image also characterizes every returning path. All loads, stores, old words and the restored
control bank agree with the prescribed, choice-free execution. -/
theorem strict_double_return {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {l : OwnedRowSetup.Layout}
    (first second : SingleRowData n l.d (l.blocks*l.bc))
    (strictA : first.left ≠ first.right) (strictB : second.left ≠ second.right)
    {cost : ℕ} {Q : Bank w → Memory w → Prop}
    (forward : TraceRun pub mac (doubleStage n) r m
      (rowChoices first.selected first.localBits ++ rowChoices second.selected second.localBits) cost Q)
    {es t mt} (run : Runs pub mac (doubleStage n) r m es t mt) :
    TraceOK es [] es.length ∧ traceCost es ≤ cost ∧ Q t mt := by
  rw [strictChoices first strictA,strictChoices second strictB] at forward
  obtain ⟨fs,y,my,canon,tr,budget,post⟩ := forward
  have empty : fs.flatMap TeamRAM.Event.choices = [] := tr.2.1
  have agree : fs.flatMap TeamRAM.Event.choices ++ es.flatMap TeamRAM.Event.choices =
      es.flatMap TeamRAM.Event.choices ++ [] := by rw [empty]; simp
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (doubleStage_native n) canon run agree
  exact ⟨tr,budget,post⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamPrivateKeysTrials.lean
section

/-! # Private choices in the order of the native packet and singleton trials

Each accepted packet contributes the choices from its body slots. An accepted
singleton contributes its bits when the two symbols at the grouping coordinate
coincide. Rejected trials contribute the empty list to both native scans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned RoutingISA.Owned

/-- The packet row consumes the private digits of each visited body in trial order. -/
theorem PacketRowData.rowChoices_eq_visits {n d blocks b h K s : ℕ}
    (D : PacketRowData n d blocks b h K s) :
    rowChoices packetTrialValid D.choices = (packetVisits blocks D.axis D.pair).flatMap
      fun p => ((D.body p).map Position.digit).flatMap Digit.choices := by
  rw [← D.all_words, rowChoices, List.ofFn_eq_map, ← List.flatMap_def]
  apply List.flatMap_congr
  intro t _
  by_cases ok : packetTrialValid t <;>
    simp [PacketRowData.choices, PacketRowData.trialWords, packetTrial, ok, PacketRowData.packet]

/-- A diagonal row consumes every visited singleton bit in slot order. A strict
row reads its singleton bits from the shared stream and consumes no private choices. -/
theorem SingleRowData.rowChoices_eq_visits {n d blocks width : ℕ}
    (D : SingleRowData n d (blocks * width)) :
    rowChoices D.selected D.localBits = if D.left = D.right then
      (singleVisits blocks width D.axis D.left D.right).map D.slotBit else [] := by
  by_cases diag : D.left = D.right
  · rw [ite_eq_left diag, singleVisits, List.map_flatMap, rowChoices, List.ofFn_eq_map,
      ← List.flatMap_def]
    apply List.flatMap_congr
    intro t _
    rw [D.localBits_eq, ite_eq_left diag, D.candidate_bits]
  · simp [rowChoices, D.localBits_eq, diag]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAPacketTallyPrefix.lean
section

/-! # Actual crossing contributions over prefixes of the owned packet scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open Physical Physical.Owned Finset

variable {n d blocks : ℕ}

/-- One contribution at a mixed-radix counter. Skipped counters contribute zero. -/
def atTrial (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (k : ℕ) (j : Fin (n+1)) : ℕ :=
  if hk : k < packetTrials n d blocks then
    ((packetTrial i sym ⟨k,hk⟩).map (fun p => f p j)).getD 0
  else 0

/-- Sum at one direction after scanning a prefix of the local candidates. -/
def rowPrefix (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (k : ℕ) (j : Fin (n+1)) : ℕ := ∑ t ∈ range k, atTrial i sym f t j

/-- At a valid counter the new summand is precisely the associated physical packet. -/
theorem prefix_valid (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (t : Fin (packetTrials n d blocks)) (good : packetTrialValid t) (j : Fin (n+1)) :
    rowPrefix i sym f (t.val+1) j = rowPrefix i sym f t.val j + f (packetRowEquiv i sym ⟨t,good⟩).val j := by
  simp [rowPrefix,sum_range_succ,atTrial,t.isLt,packetTrial,good]

/-- The row receives no update at a rejected mixed-radix candidate. -/
theorem prefix_skip (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (t : Fin (packetTrials n d blocks)) (bad : ¬packetTrialValid t) (j : Fin (n+1)) :
    rowPrefix i sym f (t.val+1) j = rowPrefix i sym f t.val j := by
  simp [rowPrefix,sum_range_succ,atTrial,t.isLt,packetTrial,bad]

/-- All visited packets together give the physical sum over the one owned unordered row. -/
theorem prefix_full (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (j : Fin (n+1)) :
    rowPrefix i sym f (packetTrials n d blocks) j = ∑ p : {p : Packet n d blocks // p.1.1 i = sym}, f p.val j := by
  let val (t : Fin (packetTrials n d blocks)) := atTrial i sym f t.val j
  calc
    _ = ∑ t : Fin (packetTrials n d blocks), val t := (Fin.sum_univ_eq_sum_range ..).symm
    _ = ∑ t, if packetTrialValid t then val t else 0 := sum_congr rfl fun t _ => by
      by_cases ht : packetTrialValid t <;> simp [ht,val,atTrial,packetTrial]
    _ = ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}, val t.val := by
      rw [← sum_filter, sum_subtype (p := packetTrialValid) (univ.filter packetTrialValid) (fun _ => by simp) val]
    _ = _ := Fintype.sum_equiv (packetRowEquiv i sym) _ _ fun t => by
      simp [val,atTrial,packetTrial,t.property]

/-- The true physical crossing width from a valid selector, in any coordinate,
is at most the number of edge slots times the edge width. -/
theorem contribution_le (K h b s : ℕ) (mem : ℕ → ℕ) (base : ℕ) (p : Packet n d blocks) (j : Fin (n+1)) :
    contribution K h b s mem base p j ≤ h*s := by
  unfold contribution
  split
  · omega
  · rw [RowAccum.packet_direction_sum]
    simpa using (sum_le_sum (s := (univ : Finset (Fin h))) (g := fun _ => s) (fun k _ =>
      show (if _ then s else 0) ≤ s by split <;> omega))

/-- A public per-packet width bound limits every intermediate row count. -/
theorem prefix_le (i : Fin (n+1)) (sym : Symbols d) (f : Packet n d blocks → Fin (n+1) → ℕ)
    (B : ℕ) (bound : ∀ p j, f p j ≤ B) (k : ℕ) (j : Fin (n+1)) :
    rowPrefix i sym f k j ≤ k*B := by
  have point (t : ℕ) : atTrial i sym f t j ≤ B := by
    unfold atTrial
    split
    · cases packetTrial i sym _ with
      | none => simp
      | some p => exact bound p j
    · omega
  simpa [rowPrefix] using (sum_le_sum (s := range k) (g := fun _ => B) (fun t _ => point t))

end Cube.PacketTally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAPacketTallyRow.lean
section

/-! # Native execution of every selected packet in one physical declaration row

The invariant tracks the subtotal in every cut direction and preserves the
header, packet banks and all memory outside the local row and digit scratch.
Validity is tested on the actual selector words stored at each packet address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PacketTally

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM Tally
open scoped Classical

/-- An address outside both mutable work arrays. -/
def Outside (n h row scratch a : ℕ) : Prop :=
  (a < row ∨ row+(n+1) ≤ a) ∧ (a < scratch ∨ scratch+h ≤ a)

/-- Natural fit and separation facts for the fixed owned-row allocation. -/
structure Rooms (w n d blocks K h row scratch head bank stride : ℕ) : Prop where
  /-- The header fits eight words. -/
  metadata : head+7 < 2^w
  /-- Candidate enumeration fits one counter. -/
  counter : packetTrials n d blocks < 2^w
  /-- Packet stride is positive. -/
  positive : 0 < stride
  /-- The selector prefix fits in one packet. -/
  width : selectorWidth n K h ≤ stride
  /-- The complete padded packet bank fits. -/
  packets : bank+(d*d)^(n+1)*2*blocks*stride ≤ 2^w
  /-- The mutable pair row fits. -/
  rowWords : row+(n+1) ≤ 2^w
  /-- The temporary decoded edge sequence fits. -/
  digitWords : scratch+h ≤ 2^w
  /-- Row and scratch do not overlap. -/
  work : scratch+h ≤ row ∨ row+(n+1) ≤ scratch
  /-- Metadata survives the writes. -/
  metadataOutside : ∀ k < 8, Outside n h row scratch (head+k)
  /-- Every allocated packet word survives the writes. -/
  packetOutside : ∀ a, bank ≤ a → a < bank+(d*d)^(n+1)*2*blocks*stride → Outside n h row scratch a

private theorem header_transfer {mem old : ℕ → ℕ} {a n K h row scratch s : ℕ}
    (head : Header old a n K h row scratch s) (keep : ∀ k < 8, mem (a+k) = old (a+k)) :
    Header mem a n K h row scratch s :=
  ⟨(keep 0 (by decide)).trans head.bits,(keep 1 (by decide)).trans head.terms,
    (keep 2 (by decide)).trans head.radix,(keep 3 (by decide)).trans head.rowBase,
    (keep 4 (by decide)).trans head.dimension,(keep 5 (by decide)).trans head.digits,
    (keep 6 (by decide)).trans head.count,(keep 7 (by decide)).trans head.edgeWidth⟩

private theorem words_transfer (n K h : ℕ) {mem old : ℕ → ℕ} {a : ℕ}
    (same : ∀ k < selectorWidth n K h, mem (a+k) = old (a+k)) :
    (SelectorRead.Valid mem a (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h))) ∧
      selection n K h mem a = selection n K h old a := by
  have decoded : SelectorRead.decoded mem a (selectorWidth n K h) =
      SelectorRead.decoded old a (selectorWidth n K h) := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [same j.val j.isLt]
  have valid : SelectorRead.Valid mem a (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    unfold SelectorRead.Valid
    rw [decoded]
    exact and_congr_left' (forall_congr' fun j => forall_congr' fun hj => by rw [same j hj])
  refine ⟨valid,?_⟩
  by_cases hv : SelectorRead.Valid old a (selectorWidth n K h) (Fintype.card (Selector n K h))
  · simp only [selection,dite_eq_left hv,dite_eq_left (valid.mpr hv),Option.some.injEq]
    congr 2
    exact congrArg Fin.val decoded
  · simp only [selection,dite_eq_right hv,dite_eq_right (valid.not.mpr hv)]

private structure RowState {n d blocks : ℕ} (i : Fin (n+1)) (sym : Symbols d)
    (f : Packet n d blocks → Fin (n+1) → ℕ) (old : ℕ → ℕ) (h row scratch : ℕ)
    (reg : Reg → ℕ) (k : ℕ) (z : NatState) : Prop where
  low : ∀ r : Reg, r.val < 24 → r ≠ 18 → z.reg r = reg r
  cursor : z.reg 18 = k
  subtotal : ∀ j : Fin (n+1), z.mem (row+j.val) = old (row+j.val) + rowPrefix i sym f k j
  outside : ∀ a, Outside n h row scratch a → z.mem a = old a

private theorem ready_transfer {n d blocks : ℕ} (i : Fin (n+1)) (sym : Symbols d)
    (stride bank k : ℕ) (x y : NatState)
    (head : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 x)
    (low : ∀ r : Reg, r.val < 24 → r ≠ 18 → y.reg r = x.reg r) (cursor : y.reg 18 = k) :
    RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank k y := by
  simp only [RoutingISA.Owned.packetReady] at head ⊢
  simp only [low 0 (by decide) (by decide),low 1 (by decide) (by decide),
    low 2 (by decide) (by decide),low 10 (by decide) (by decide),low 11 (by decide) (by decide),
    low 12 (by decide) (by decide),low 13 (by decide) (by decide),low 14 (by decide) (by decide),
    low 15 (by decide) (by decide),low 16 (by decide) (by decide),low 17 (by decide) (by decide),
    low 19 (by decide) (by decide),cursor,true_and]
  tauto

/-- Complete concrete scan of a strict physical row, including skipped trials and
the native selector and accumulator callback at every valid trial. The success
condition involves only the original addressed packet words. -/
theorem row_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (b s row scratch bank stride : ℕ)
    (ready : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (room : Rooms w n d blocks K h row scratch (readings r 8) bank stride)
    (sums : ∀ j : Fin (n+1), readings m (row+j.val)+packetTrials n d blocks*(h*s) < 2^w) :
    let addr := fun p : Packet n d blocks => bank+packetIndex p*stride
    let f := fun (p : Packet n d blocks) => contribution K h b s (readings m) (addr p) p
    TestRun pub mac (RoutingISA.Owned.rowLoop (RoutingISA.Owned.packetCandidate n) callback) r m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then cost n K h else 1))+1)
      (∀ p : {p : Packet n d blocks // p.1.1 i = sym}, SelectorRead.Valid (readings m) (addr p.val)
        (selectorWidth n K h) (Fintype.card (Selector n K h)))
      (fun z => (∀ j : Fin (n+1), z.mem (row+j.val) = readings m (row+j.val)+∑ p : {p : Packet n d blocks // p.1.1 i = sym}, f p.val j) ∧
        (∀ a, Outside n h row scratch a → z.mem a = readings m a) ∧
        (∀ q : Reg, q.val < 24 → q ≠ 18 → z.reg q = readings r q) ∧ z.reg 18 = packetTrials n d blocks) := by
  let old := readings m
  let reg := readings r
  let addr (p : Packet n d blocks) := bank+packetIndex p*stride
  let f (p : Packet n d blocks) := contribution K h b s old (addr p) p
  let I := RowState i sym f old h row scratch reg
  let good (t : Fin (packetTrials n d blocks)) := ∀ ht : packetTrialValid t,
    SelectorRead.Valid old (addr (packetRowEquiv i sym ⟨t,ht⟩).val) (selectorWidth n K h)
      (Fintype.card (Selector n K h))
  have init : I 0 (.ofWords r m) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cur,_⟩ := ready
    exact ⟨fun _ _ _ => rfl,cur,fun j => by simp [rowPrefix,old,NatState.ofWords],fun _ _ => rfl⟩
  have stable : RoutingISA.Owned.stableLow I := fun k z y hs keep hm =>
    ⟨fun j hj ne => (keep j hj).trans (hs.low j hj ne),(keep 18 (by decide)).trans hs.cursor,
      fun j => (congrFun hm _).trans (hs.subtotal j),fun a ha => (congrFun hm a).trans (hs.outside a ha)⟩
  have regs k z (hs : I k z) := ready_transfer i sym stride bank k _ z ready hs.low hs.cursor
  have skip (t : Fin (packetTrials n d blocks)) (ht : ¬packetTrialValid t) (z : NatState) (hs : I t.val z) :
      I (t.val+1) (RoutingISA.Owned.increment 18 z) := by
    refine ⟨fun j hj ne => (Function.update_of_ne ne ..).trans (hs.low j hj ne),
      by simp [RoutingISA.Owned.increment,hs.cursor],
      fun j => ?_,hs.outside⟩
    simpa only [RoutingISA.Owned.increment,prefix_skip i sym f t ht] using hs.subtotal j
  have visit (t : Fin (packetTrials n d blocks)) (ht : packetTrialValid t) (u : Bank w) (mu : Memory w)
      (hs : I t.val (.ofWords u mu)) (atPacket : RoutingISA.Owned.packetAt i sym stride bank t (.ofWords u mu)) :
      TestRun pub mac callback u mu (cost n K h) (good t) (RoutingISA.Owned.nextAt I 18 t.val) := by
    let p := (packetRowEquiv i sym ⟨t,ht⟩).val
    have rank := trialPacketIndex_eq i sym ⟨t,ht⟩
    have pk : readings u 24 = addr p := by simpa only [NatState.ofWords,addr,p,← rank] using atPacket.1
    have pkIndex : packetIndex p < (d*d)^(n+1)*2*blocks := rank ▸ trialPacketIndex_lt i sym t
    have bound : addr p+stride ≤ bank+(d*d)^(n+1)*2*blocks*stride := by
      have v := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt pkIndex)
      rw [Nat.succ_mul] at v
      dsimp [addr]; omega
    have width := room.width
    have packetSpace := room.packets
    have packetRoom : addr p+selectorWidth n K h ≤ 2^w := by omega
    have h8 : readings u 8 = reg 8 := hs.low 8 (by decide) (by decide)
    have live : Header (readings mu) (readings u 8) n K h row scratch s := by
      rw [h8]
      exact header_transfer head fun k hk => hs.outside _ (room.metadataOutside k hk)
    have liveBits (k : ℕ) (hk : k < selectorWidth n K h) :
        readings mu (addr p+k) = old (addr p+k) := by
      apply hs.outside _ (room.packetOutside _ ?_ ?_)
      · dsimp [addr]; omega
      · omega
    have ⟨valid,sel⟩ := words_transfer n K h liveBits
    have fit (j : ℕ) (hj : j < n+1) : readings mu (row+j)+h*s < 2^w := by
      let v : Fin (n+1) := ⟨j,hj⟩
      have start := hs.subtotal v
      change readings mu (row+j) = old (row+j)+rowPrefix i sym f t.val v at start
      have sum := sums v
      have pre := prefix_le i sym f (h*s) (fun p j => contribution_le ..) t.val v
      have mx := Nat.mul_le_mul_right (h*s) (Nat.succ_le_of_lt t.isLt)
      rw [Nat.succ_mul] at mx
      change old (row+j)+packetTrials n d blocks*(h*s) < _ at sum
      omega
    have run := callback_test (pub := pub) (mac := mac) u mu p b s row scratch (addr p) pk live
      (h8 ▸ room.metadata) packetRoom room.rowWords room.digitWords room.work fit
    apply run.mono le_rfl (valid.trans ⟨fun good _ => good,fun good => good ht⟩)
    rintro z ⟨⟨rows,out⟩,low⟩
    have cur := (low 18 (by decide)).trans hs.cursor
    have one : reg 1 = 1 := ready.2.1
    refine ⟨(low 1 (by decide)).trans ((hs.low 1 (by decide) (by decide)).trans one),cur,
      ⟨fun j hj ne => (Function.update_of_ne ne ..).trans ((low j (by omega)).trans (hs.low j hj ne)),
      by simp [RoutingISA.Owned.increment,cur],fun j => ?_,
      fun a ha => (out a ha.1 ha.2).trans (hs.outside a ha)⟩⟩
    have cg : contribution K h b s (readings mu) (addr p) p j = f p j := by
      simp only [f,contribution,sel]
    change z.mem (row+j.val) = old (row+j.val) + rowPrefix i sym f (t.val+1) j
    rw [rows j,cg,show readings mu (row+j.val) = _ from hs.subtotal j,prefix_valid i sym f t ht]
    exact Nat.add_assoc ..
  have run := RoutingISA.Owned.packetRow_run pub mac i sym stride bank callback (fun _ => cost n K h)
    good I stable regs room.counter room.positive (fun t => trialPacketBase_lt i sym t room.positive room.packets)
    visit skip r m init
  apply run.mono le_rfl ?_ ?_
  · constructor
    · intro all p
      let t := (packetRowEquiv i sym).symm p
      have same : packetRowEquiv i sym t = p := Equiv.apply_symm_apply ..
      exact same ▸ all t.val t.property t.property
    · intro all t ht _
      exact all (packetRowEquiv i sym ⟨t,ht⟩)
  · intro z hs
    exact ⟨fun j => (hs.subtotal j).trans (congrArg (old (row+j.val)+·) (prefix_full i sym f j)),
      hs.outside,hs.low,hs.cursor⟩

/-- Constant setup, linear selector read and one quotient and row update per slot. -/
theorem cost_eq (n K h : ℕ) : cost n K h = 39 + 12*selectorWidth n K h + 15*h := by
  change 24+(4+selectorWidth n K h*12+1+3+(15*h+7)) = _
  omega

/-- On the selector assignment stored in the owned packet banks, the entire packet
pass adds exactly the first sum in the strict physical row formula. -/
theorem physical_row_run {w n d blocks K h : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (b s row scratch bank stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (ready : RoutingISA.Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (head : Header (readings m) (readings r 8) n K h row scratch s)
    (room : Rooms w n d blocks K h row scratch (readings r 8) bank stride)
    (sums : ∀ j : Fin (n+1), readings m (row+j.val)+packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val)) :
    BoundedRun pub mac (RoutingISA.Owned.rowLoop (RoutingISA.Owned.packetCandidate n) callback) r m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then cost n K h else 1))+1)
      (fun z => (∀ j : Fin (n+1), z.mem (row+j.val) = readings m (row+j.val) +
        ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
          crossCount b s select (.inl (packetRowEquiv i sym t).val) j) ∧
        (∀ a, Outside n h row scratch a → z.mem a = readings m a) ∧
        (∀ q : Reg, q.val < 24 → q ≠ 18 → z.reg q = readings r q) ∧ z.reg 18 = packetTrials n d blocks) := by
  have run := row_run pub mac r m i sym b s row scratch bank stride ready head room sums
  have valid (p : {p : Packet n d blocks // p.1.1 i = sym}) :
      SelectorRead.Valid (readings m) (bank+packetIndex p.val*stride) (selectorWidth n K h)
        (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,(stored p).rank ▸ (selectorOrder n K h (select p.val)).isLt⟩
    rw [stored p ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  apply (run.complete valid).mono le_rfl
  rintro z ⟨rowAt,remaining⟩
  refine ⟨fun j => (rowAt j).trans (congrArg (readings m (row+j.val)+·) ?_),remaining⟩
  apply Fintype.sum_equiv (packetRowEquiv i sym).symm
  intro p
  rw [Equiv.apply_symm_apply]
  simp only [contribution,selection_of_stored (stored p)]
  rfl

end Cube.PacketTally

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISADeclaredRowTally.lean
section

/-! # Native recomputation of the actual physical declaration row

A strict symbol pair runs its own packet loop and both disjoint singleton
orientations. A diagonal pair needs only its one singleton loop. Starting
with zero row words gives precisely the row of the physical declaration
tested by the two groups, with no reliance on a supplied subtotal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d blocks K h : ℕ}

/-- The sum of selected packet contributions in one strict row. -/
def packetCount (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (sym : Symbols d) (j : Fin (n+1)) : ℕ :=
  ∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
    crossCount B s select (.inl (packetRowEquiv i sym t).val) j

/-- The three local loops partition the strict row, including all singleton offsets. -/
theorem strict_partition (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    packetCount B s select i sym j +
      SingleTally.countAt B s select i sym.val.1 sym.val.2 j +
      SingleTally.countAt B s select i sym.val.2 sym.val.1 j =
    subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  have hsum := RowAccum.strictRow_subtotal B s select i j sym
  rw [Fintype.sum_sum_type, ← Nat.add_assoc] at hsum
  exact hsum

/-- Strict-row code executes the packet tally and both ordered singleton passes. -/
def strict (n : ℕ) : Code :=
  .seq (Owned.rowLoop (Owned.packetCandidate n) PacketTally.callback)
    (.seq (SingleTally.oriented n) (.seq SingleTally.swap (SingleTally.oriented n)))

/-- Exact trace allowance of the sparse strict-row traversal. -/
def strictCost (i : Fin (n+1)) (sym : Symbols d) (blocks B K h : ℕ) : ℕ :=
  ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then
    PacketTally.cost n K h else 1))+1) +
    ((4+SingleTally.rowCost i sym.val.1 sym.val.2 (blocks*(h*B))) +
    (3+(4+SingleTally.rowCost i sym.val.2 sym.val.1 (blocks*(h*B)))))

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- A real selector tuple stored at its packet bank addresses yields its
full physical subtotal. No memory outside the local row and decoder scratch
is modified. The starting subtotal may be nonzero. -/
theorem strict_run (r : Bank w) (m : Memory w) (i : Fin (n+1)) (sym : Symbols d)
    (B s base scratch bank stride : ℕ) (select : Packet n d blocks → Selector n K h)
    (ready : Owned.packetReady (blocks := blocks) i sym stride bank 0 (.ofWords r m))
    (cfg : SingleTally.Config i sym.val.1 sym.val.2 base (blocks*(h*B)) (.ofWords r m))
    (header : PacketTally.Header (readings m) (readings r 8) n K h base scratch s)
    (room : PacketTally.Rooms w n d blocks K h base scratch (readings r 8) bank stride)
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (packetFit : ∀ j : Fin (n+1), readings m (base+j.val)+packetTrials n d blocks*(h*s) < 2^w)
    (stored : ∀ p : {p : Packet n d blocks // p.1.1 i = sym},
      SelectorRead.Stored (readings m) (bank+packetIndex p.val*stride) (select p.val))
    (fit : ∀ j : Fin (n+1), readings m (base+j.val) +
      subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j < 2^w) :
    BoundedRun pub mac (strict n) r m (strictCost i sym blocks B K h) fun z =>
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val) +
        subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j) ∧
      ∀ x, PacketTally.Outside n h base scratch x → z.mem x = readings m x := by
  let PC := packetCount B s select i sym
  let S := SingleTally.countAt B s select i sym.val.1 sym.val.2
  let T := SingleTally.countAt B s select i sym.val.2 sym.val.1
  have total (j : Fin (n+1)) : PC j + S j + T j =
      subtotals itemRow (crossCount B s select) i (Sym2.mk sym.val.1 sym.val.2) j :=
    strict_partition B s select i j sym
  apply (PacketTally.physical_row_run pub mac r m i sym B s base scratch bank stride select
    ready header room packetFit stored).seq
  intro u mu hp
  have pu (j : Fin (n+1)) : readings mu (base+j.val) = readings m (base+j.val) + PC j := hp.1 j
  have conf := cfg.transfer fun q hq h18 _ => hp.2.2.1 q hq h18
  have headroom (j : Fin (n+1)) : readings mu (base+j.val) + S j < 2^w := by
    have hh := fit j
    rw [← total j] at hh
    rw [pu]
    omega
  apply (SingleTally.oriented_run pub mac i sym.val.1 sym.val.2 base B s select u mu conf ctr labelFit
    dim room.rowWords headroom).seq
  intro v mv hv
  have vv (j : Fin (n+1)) : readings mv (base+j.val) = readings m (base+j.val) + PC j + S j :=
    (hv.2.1 j).trans (congrArg (·+S j) (pu j))
  apply (SingleTally.swap_run pub mac i sym.val.1 sym.val.2 base (blocks*(h*B)) v mv hv.1).seq
  intro y my hy
  have yv : readings my = readings mv := hy.2
  have lastroom (j : Fin (n+1)) : readings my (base+j.val) + T j < 2^w := by
    rw [yv,vv]
    have hh := fit j
    rw [← total j] at hh
    omega
  apply (SingleTally.oriented_run pub mac i sym.val.2 sym.val.1 base B s select y my hy.1 ctr labelFit
    dim room.rowWords lastroom).mono le_rfl
  intro z hz
  constructor
  · intro j
    rw [hz.2.1 j,yv,vv,← total j]
    simp only [T, Nat.add_assoc]
  · intro x hx
    rw [hz.2.2 x hx.1,yv]
    exact (hv.2.2 x hx.1).trans (hp.2.1 x hx)

/-- A diagonal row is exactly the physical ordered singleton pass. -/
theorem diagonal_run (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a : Fin d)
    (B s base : ℕ) (select : Packet n d blocks → Selector n K h)
    (cfg : SingleTally.Config i a a base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w)
    (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), readings m (base+j.val) +
      subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j < 2^w) :
    BoundedRun pub mac (SingleTally.oriented n) r m (4+SingleTally.rowCost i a a (blocks*(h*B))) fun z =>
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val) +
        subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x := by
  have he (j : Fin (n+1)) : SingleTally.countAt B s select i a a j =
      subtotals itemRow (crossCount B s select) i (Sym2.mk a a) j :=
    RowAccum.diagonalRow_subtotal B s select i j a
  exact (SingleTally.oriented_run pub mac i a a base B s select r m cfg ctr labelFit dim room
    (fun j => (he j).symm ▸ fit j)).mono le_rfl fun _ hz =>
      ⟨fun j => (hz.2.1 j).trans (congrArg (readings m (base+j.val)+·) (he j)), hz.2.2⟩

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISADeclaredRowFrame.lean
section

/-! # Keeping the outer unordered-pair cursor across a row tally

Registers 22 and 23 carry the current unordered-pair trial and its bound.
Neither the packet candidate filter nor the scalar row updates overwrite
these registers on either conditional branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.DeclaredRow

private theorem candidates_keep (n : ℕ) :
    (Owned.packetCandidate n).keeps 22 = true ∧ (Owned.packetCandidate n).keeps 23 = true ∧
    (Owned.singleCandidate n).keeps 22 = true ∧ (Owned.singleCandidate n).keeps 23 = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).keeps 22 && true) = true ∧
      ((Owned.packetCandidate n).keeps 23 && true) = true ∧
      (Owned.singleCandidate n).keeps 22 = true ∧ (Owned.singleCandidate n).keeps 23 = true
    simpa only [Bool.and_true] using ih

/-- The sole diagonal row scan preserves each reserved outer cursor word. -/
theorem diagonal_keeps (n : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (SingleTally.oriented n).keeps k = true := by
  obtain ⟨_,_,h22,h23⟩ := candidates_keep n
  rcases hk with rfl | rfl
  · change ((Owned.singleCandidate n).keeps 22 && true) = true
    simp [h22]
  · change ((Owned.singleCandidate n).keeps 23 && true) = true
    simp [h23]

/-- The packet and two singleton orientations of a strict row preserve the
outer unordered-pair cursor and its bound on all executed paths. -/
theorem strict_keeps (n : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (strict n).keeps k = true := by
  obtain ⟨h22,h23,_,_⟩ := candidates_keep n
  have hs := diagonal_keeps n k hk
  rcases hk with rfl | rfl
  · change (((Owned.packetCandidate n).keeps 22 && true) &&
      ((SingleTally.oriented n).keeps 22 && (SingleTally.oriented n).keeps 22)) = true
    simp [h22,hs]
  · change (((Owned.packetCandidate n).keeps 23 && true) &&
      ((SingleTally.oriented n).keeps 23 && (SingleTally.oriented n).keeps 23)) = true
    simp [h23,hs]

end RoutingISA.DeclaredRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowCode.lean
section

/-! # Native per-role verification of the cube declaration

The row is addressed by its two sorted symbols, while its raw subtotal is
recomputed from zero for each owner role. Eight native words after the entire
packet bank describe the tallier and the next words hold its decoded digits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally Constants

/-- Keep the outgoing vertex cursor and the two actual singleton radix powers
before converting those powers to the strict packet-loop dimensions. -/
def snapshot : Code := .block [.copy 61 7,.copy 6 11,.copy 7 12]

/-- Store one metadata field and advance the descriptor cursor. -/
def push (src : Reg) : Code := .block [.store 51 src,.binary .add 51 51 1]

/-- Append a fixed-template natural to the actual descriptor. -/
def pushLiteral (value : ℕ) : Code := .seq (literal (digits value)) (push 58)

/-- Derive the descriptor address from the sparse packet-trial allocation and
write the first two fields from the fixed selector parameters. -/
def beginHeader : Code := .block [.binary .mul 50 19 11,.binary .mul 50 50 16,.binary .add 50 17 50,
  .copy 51 50,push 8,push 9]

/-- Materialize the complete packet descriptor and the digit scratch pointer.
The raw row always occupies the first dimension words at H[0]. -/
def metadata (n h s : ℕ) : Code := .block [beginHeader,pushLiteral (Fintype.card (Edge (n+1))),
  CubeLengths.field 9 0,push 9,.binary .add 53 5 1,push 53,
  .constant 53 8,.binary .add 53 50 53,push 53,pushLiteral h,pushLiteral s,.copy 8 50]

/-- Read H[1] and derive its actual row-major address. Install the coordinate
count and the raw row for clearing before the selected-role subtotal traversal. -/
def rowAddress : Code := .block [CubeLengths.field 59 1,.binary .mul 53 14 10,.binary .add 53 53 15,
  .binary .add 57 5 1,.binary .mul 53 53 57,.binary .add 59 59 53,.copy 56 0,.copy 58 9]

/-- Read the scalar shape, retain its native radix powers and install packet parameters. -/
def prime (n b h K s : ℕ) : Code := .block [OwnedRowSetup.single,snapshot,OwnedRowSetup.packetRadices,
  OwnedRowSetup.parameters n b h K s]

/-- Install all shape, packet, scalar, metadata and row address registers. -/
def setup (n b h K s : ℕ) : Code := .seq (prime n b h K s) (.seq (metadata n h s) rowAddress)

/-- Prepare the direct guarded comparison and restore the caller's vertex cursor. -/
def finish : Code := .block [.copy 7 61,.copy 56 0,.binary .add 57 5 1,.copy 58 9,.copy 60 1]

/-- Strict row verifier for an already assembled incident packet bank. The two
singleton orientations are followed by restoring the ordered symbol registers. -/
def strictChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (DeclaredRow.strict n)
    (.seq SingleTally.swap (.seq finish compare))))

/-- Diagonal row verifier for one scalar orientation of an incident symbol. -/
def diagonalChecked (n b h K s : ℕ) : Code :=
  .seq (setup n b h K s) (.seq clear (.seq (SingleTally.oriented n) (.seq finish compare)))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowFrame.lean
section

/-! # Control and register preservation of the native per-role declaration checks

The inner tallies retain the outer loop cursors, both saved addresses, and the
fixed data used by the following comparison. The full row verifiers include
the header installation and restore the caller's vertex cursor before returning.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Constants

/-- Fixed arithmetic literals only write register 58. -/
private theorem literalKeeps (bits : List Bool) (k : Reg) (ne : k ≠ 58) : (literal bits).keeps k = true := by
  induction bits with
  | nil => simp [literal,Code.keeps,ne]
  | cons b bs ih => cases b <;> simp [literal,Code.keeps,ne,ih]

private theorem detOfUnsigned (c : Code) (h : c.unsigned = true) : c.deterministic = true := by
  induction c <;> simp_all [Code.unsigned,Code.deterministic]

private theorem candidatesKeep (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (Owned.packetCandidate n).keeps k = true ∧ (Owned.singleCandidate n).keeps k = true := by
  induction n with
  | zero =>
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n ih =>
    have unfoldCandidate :
        (Owned.packetCandidate (n+1)).keeps k = ((Owned.packetCandidate n).keeps k && true) ∧
        (Owned.singleCandidate (n+1)).keeps k = (Owned.singleCandidate n).keeps k := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
    simp only [unfoldCandidate.1,unfoldCandidate.2,Bool.and_true,ih,and_self]

/-- Each scalar orientation preserves the row verifier's persistent word registers. -/
theorem diagonalTally_keeps (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (SingleTally.oriented n).keeps k = true := by
  have h := (candidatesKeep n k hk).2
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals change ((Owned.singleCandidate n).keeps _ && true) = true
  all_goals simpa only [Bool.and_true] using h

/-- The packet loop and both scalar orientations preserve all the words needed
at the final comparison, including the saved claim address and vertex cursor. -/
theorem strictTally_keeps (n : ℕ) (k : Reg) (hk : k ∈ ([0,1,5,9,22,23,59,61] : List Reg)) :
    (DeclaredRow.strict n).keeps k = true := by
  have p := (candidatesKeep n k hk).1
  have s := diagonalTally_keeps n k hk
  have expand : (DeclaredRow.strict n).keeps k =
      (((Owned.packetCandidate n).keeps k && true) &&
        ((SingleTally.oriented n).keeps k && (SingleTally.oriented n).keeps k)) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  simp only [expand,p,s,Bool.and_true]

private theorem setupKeeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (setup n b h K s).keeps k = true := by
  rcases hk with rfl|rfl
  all_goals
    simp (config := {decide := true}) [setup,prime,metadata,OwnedRowSetup.parameters,pushLiteral,
      Code.block,Code.keeps,literalKeeps]

/-- The complete strict-row verifier never assigns either outer unordered-pair loop register. -/
theorem strictChecked_keeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (strictChecked n b h K s).keeps k = true := by
  have su := setupKeeps n b h K s k hk
  have t := DeclaredRow.strict_keeps n k hk
  rcases hk with rfl|rfl
  all_goals change ((setup n b h K s).keeps _ && (true && ((DeclaredRow.strict n).keeps _ && true))) = true
  all_goals simp only [su,t,Bool.and_true]

/-- The complete diagonal-row verifier preserves the same outer cursor and bound. -/
theorem diagonalChecked_keeps (n b h K s : ℕ) (k : Reg) (hk : k = 22 ∨ k = 23) :
    (diagonalChecked n b h K s).keeps k = true := by
  have su := setupKeeps n b h K s k hk
  have t := DeclaredRow.diagonal_keeps n k hk
  rcases hk with rfl|rfl
  all_goals change ((setup n b h K s).keeps _ && (true && ((SingleTally.oriented n).keeps _ && true))) = true
  all_goals simp only [su,t,Bool.and_true]

private theorem candidates (n : ℕ) :
    (Owned.packetCandidate n).unsigned = true ∧ (Owned.singleCandidate n).unsigned = true ∧
    (Owned.packetCandidate n).withoutAccept = true ∧ (Owned.singleCandidate n).withoutAccept = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Owned.packetCandidate n).unsigned && true) = true ∧ (Owned.singleCandidate n).unsigned = true ∧
      ((Owned.packetCandidate n).withoutAccept && true) = true ∧ (Owned.singleCandidate n).withoutAccept = true
    simpa only [Bool.and_true] using ih

/-- The singleton tally uses positive, choice-free instructions. -/
theorem diagonalTally_unsigned (n : ℕ) : (SingleTally.oriented n).unsigned = true := by
  change ((Owned.singleCandidate n).unsigned && true) = true
  simp [(candidates n).2.1]

/-- The complete strict tally uses positive, choice-free instructions. -/
theorem strictTally_unsigned (n : ℕ) : (DeclaredRow.strict n).unsigned = true := by
  change (((Owned.packetCandidate n).unsigned && true) &&
    ((SingleTally.oriented n).unsigned && (SingleTally.oriented n).unsigned)) = true
  simp [(candidates n).1,diagonalTally_unsigned]

/-- Every returning execution of the singleton tally is deterministic. -/
theorem diagonalTally_deterministic (n : ℕ) : (SingleTally.oriented n).deterministic = true :=
  detOfUnsigned _ (diagonalTally_unsigned n)

/-- Every returning execution of the strict tally is deterministic. -/
theorem strictTally_deterministic (n : ℕ) : (DeclaredRow.strict n).deterministic = true :=
  detOfUnsigned _ (strictTally_unsigned n)

private theorem diagonalTallyReturns (n : ℕ) : (SingleTally.oriented n).withoutAccept = true := by
  change ((Owned.singleCandidate n).withoutAccept && true) = true
  simp [(candidates n).2.2.2]

private theorem strictTallyReturns (n : ℕ) : (DeclaredRow.strict n).withoutAccept = true := by
  change (((Owned.packetCandidate n).withoutAccept && true) &&
    ((SingleTally.oriented n).withoutAccept && (SingleTally.oriented n).withoutAccept)) = true
  simp [(candidates n).2.2.1,diagonalTallyReturns]

private theorem setupUnsigned (n b h K s : ℕ) : (setup n b h K s).unsigned = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters_unsigned,
    Code.block,Code.unsigned,(literal_unsigned _).1]

private theorem setupReturns (n b h K s : ℕ) : (setup n b h K s).withoutAccept = true := by
  simp (config := {decide := true}) [setup,prime,metadata,pushLiteral,OwnedRowSetup.parameters,
    Code.block,Code.withoutAccept,(literal_unsigned _).2]

/-- The complete strict-row verifier emits only unsigned, choice-free events. -/
theorem strictChecked_unsigned (n b h K s : ℕ) : (strictChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((DeclaredRow.strict n).unsigned && true))) = true
  simp [setupUnsigned,strictTally_unsigned]

/-- The complete diagonal-row verifier emits only unsigned, choice-free events. -/
theorem diagonalChecked_unsigned (n b h K s : ℕ) : (diagonalChecked n b h K s).unsigned = true := by
  change ((setup n b h K s).unsigned && (true && ((SingleTally.oriented n).unsigned && true))) = true
  simp [setupUnsigned,diagonalTally_unsigned]

/-- The whole strict role returns to its continuation on a successful execution. -/
theorem strictChecked_withoutAccept (n b h K s : ℕ) : (strictChecked n b h K s).withoutAccept = true := by
  change ((setup n b h K s).withoutAccept && (true && ((DeclaredRow.strict n).withoutAccept && true))) = true
  simp [setupReturns,strictTallyReturns]

/-- The whole diagonal role returns to its continuation on a successful execution. -/
theorem diagonalChecked_withoutAccept (n b h K s : ℕ) : (diagonalChecked n b h K s).withoutAccept = true := by
  change ((setup n b h K s).withoutAccept && (true && ((SingleTally.oriented n).withoutAccept && true))) = true
  simp [setupReturns,diagonalTallyReturns]

/-- The complete strict-row verifier has at most one returning execution. -/
theorem strictChecked_deterministic (n b h K s : ℕ) : (strictChecked n b h K s).deterministic = true :=
  detOfUnsigned _ (strictChecked_unsigned n b h K s)

/-- The complete diagonal-row verifier has at most one returning execution. -/
theorem diagonalChecked_deterministic (n b h K s : ℕ) : (diagonalChecked n b h K s).deterministic = true :=
  detOfUnsigned _ (diagonalChecked_unsigned n b h K s)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowMetadata.lean
section

/-! # Writing the physical packet-tally descriptor for a local declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open Cube Cube.Tally VPVNP.BurstRAM Constants

/-- First descriptor address immediately after the sparse packet-trial reservation. -/
def metadataHead (base trials radix stride : ℕ) := base+trials*radix*stride

/-- Complete eight-word physical metadata in consecutive write order. -/
def metadataWords (n K h row head s : ℕ) : List ℕ := [
  selectorWidth n K h,Fintype.card (Selector n K h),Fintype.card (Edge (n+1)),
  row,n+1,head+8,h,s]

private theorem push_eval (src : Reg) (p : Arg → ℕ) (z : NatState) (one : z.reg 1 = 1) :
    (push src).fixedEval p z =
      ⟨Function.update z.reg 51 (z.reg 51+1),Function.update z.mem (z.reg 51) (z.reg src)⟩ := by
  simp [push,Code.block,Code.fixedEval,Code.evalNat,addressOp,one]

private theorem push_safe (src : Reg) (p : Arg → ℕ) (z : NatState) {w : ℕ}
    (one : z.reg 1 = 1) (room : z.reg 51+1 < 2^w) : (push src).fixedSafe w p z := by
  simp [push,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,addressOpFits,one,room]

private theorem lit_eval (x w : ℕ) (p : Arg → ℕ) (z : NatState)
    (one : z.reg 1 = 1) (unit : z.reg 57 = 1) (fits : x < 2^w) :
    (pushLiteral x).fixedEval p z = ⟨Function.update (Function.update z.reg 58 x) 51 (z.reg 51+1),
      Function.update z.mem (z.reg 51) x⟩ := by
  simp (config := {decide:=true}) [pushLiteral,Code.fixedEval,(literal_word_effect x w p z unit fits).2,push_eval,one]

private theorem lit_safe (x w : ℕ) (p : Arg → ℕ) (z : NatState)
    (one : z.reg 1 = 1) (unit : z.reg 57 = 1) (fits : x < 2^w) (room : z.reg 51+1 < 2^w) :
    (pushLiteral x).fixedSafe w p z := by
  obtain ⟨safe,value⟩ := literal_word_effect x w p z unit fits
  simp (config := {decide:=true}) [pushLiteral,Code.fixedSafe,value,safe,push_safe,one,room]

private theorem secondary_eval (p : Arg → ℕ) (z : NatState) :
    (CubeLengths.field 9 0).fixedEval p z =
      ⟨Function.update (Function.update (Function.update z.reg 63 0) 62 (z.mem (p 0+63)))
        9 (z.mem (z.mem (p 0+63))),z.mem⟩ := by
  simp (config := {decide:=true}) [CubeLengths.field,Code.block,Code.fixedEval,Code.evalNat,addressOp,readFrame_fixedEval]
  funext j
  by_cases h9 : j = 9 <;> by_cases h62 : j = 62 <;> by_cases h63 : j = 63 <;> simp_all

private theorem secondary_safe (p : Arg → ℕ) (z : NatState) (w : ℕ)
    (hf : p 0+63 < 2^w) (hh : z.mem (p 0+63) < 2^w) : (CubeLengths.field 9 0).fixedSafe w p z := by
  simp (config := {decide:=true}) [CubeLengths.field,Code.block,readFrame,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
    Code.evalNat,addressOpFits,addressOp,hf,hh]
  omega

/-- The eight table entries give exactly the packet tally's checked header. -/
theorem metadataWords_header (n K h row head s : ℕ) (m : ℕ → ℕ) :
    PacketTally.Header (Constants.image head (metadataWords n K h row head s) m) head n K h row (head+8) s := by
  have field (k : Fin 8) := Constants.image_at head (metadataWords n K h row head s) m
    (⟨k.val,k.isLt⟩ : Fin (metadataWords n K h row head s).length)
  exact ⟨field 0,field 1,field 2,field 3,field 4,field 5,field 6,field 7⟩

/-- The local row's descriptor writer fetches the true H[0], issues all eight consecutive
stores, restores the descriptor and subtotal pointers, and leaves all other addresses alone.
The two actual frame reads are below the descriptor reservation. -/
theorem metadata_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (n K h s base trials radix stride header row : ℕ)
    (one : readings r 1 = 1) (dim : readings r 5 = n) (bits : readings r 8 = selectorWidth n K h)
    (count : readings r 9 = Fintype.card (Selector n K h)) (rad : readings r 11 = radix)
    (span : readings r 16 = stride) (bank : readings r 17 = base) (steps : readings r 19 = trials)
    (unit : readings r 57 = 1)
    (primary : readings m ((pub 0).val+63) = header) (secondary : readings m header = row)
    (primaryBefore : (pub 0).val+63 < metadataHead base trials radix stride)
    (headerBefore : header < metadataHead base trials radix stride)
    (productFit : trials*radix < 2^w)
    (room : metadataHead base trials radix stride + 8 + h < 2^w)
    (edgesFit : Fintype.card (Edge (n+1)) < 2^w) (axesFit : n+1 < 2^w) (sFit : s < 2^w) :
    let head := metadataHead base trials radix stride
    BoundedRun pub mac (metadata n h s) r m (metadata n h s).slots (fun z =>
      z.reg 8 = head ∧ z.reg 9 = row ∧ PacketTally.Header z.mem head n K h row (head+8) s ∧
      (∀ a, a < head ∨ head+8 ≤ a → z.mem a = readings m a) ∧
      (∀ j : Reg, j ∉ ([8,9,50,51,53,58,62,63] : List Reg) → z.reg j = readings r j)) := by
  intro head
  let p := readings pub
  let st := NatState.ofWords r m
  have r8 : st.reg 8 = selectorWidth n K h := bits
  have r9 : st.reg 9 = Fintype.card (Selector n K h) := count
  have r11 : st.reg 11 = radix := rad
  have r16 : st.reg 16 = stride := span
  have r17 : st.reg 17 = base := bank
  have r19 : st.reg 19 = trials := steps
  have r1 : st.reg 1 = 1 := one
  have r57 : st.reg 57 = 1 := unit
  have r5 : st.reg 5 = n := dim
  let A := p 0+63
  have hA : A < head := primaryBefore
  have hH : header < head := headerBefore
  have atA : st.mem A = header := primary
  have atH : st.mem header = row := secondary
  have hRoom : head+8+h < 2^w := room
  have space (k : ℕ) (hk : k ≤ 8) : head+k < 2^w := by omega
  have noA (k : ℕ) : A ≠ head+k := by omega
  have noH (k : ℕ) : header ≠ head+k := by omega
  have termEq : base+trials*radix*stride = head := rfl
  have mulFit : trials*radix*stride < 2^w := by omega
  have fitH : h < 2^w := by omega
  have fitA : A < 2^w := by omega
  have fitHeader : header < 2^w := by omega
  have rd (z : NatState) := secondary_eval p z
  have lv (x : ℕ) (z : NatState) := lit_eval x w p z
  have ls (x : ℕ) (z : NatState) := lit_safe x w p z
  simp at edgesFit
  have hv : 8 < 2^w := by omega
  have headFit : head < 2^w := by omega
  have belowA : A ≠ head := Nat.ne_of_lt hA
  have belowH : header ≠ head := Nat.ne_of_lt hH
  have aeq : p 0+63 = A := rfl
  have safe : (metadata n h s).fixedSafe w p st := by
    simp (config := {decide:=true,maxDischargeDepth:=20}) [metadata,beginHeader,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,push_eval,push_safe,lv,ls,rd,secondary_safe,r1,r5,r8,r9,r11,r16,r17,r19,r57,Nat.add_assoc,
      termEq,aeq,atA,atH,belowA,belowH,noA,noH,space,headFit,productFit,mulFit,hv,fitH,fitA,fitHeader,edgesFit,axesFit,sFit]
  obtain ⟨es,t,mt,run,cost,out⟩ := (metadata n h s).runFixed pub mac r m safe
  have eval : NatState.ofWords t mt = (metadata n h s).fixedEval p st := out
  let ws := metadataWords n K h row head s
  have results : (NatState.ofWords t mt).reg 8 = head ∧ (NatState.ofWords t mt).reg 9 = row ∧
      (NatState.ofWords t mt).mem = Constants.image head ws st.mem := by
    rw [eval]
    simp (config := {decide:=true,maxDischargeDepth:=20}) [metadata,beginHeader,Code.block,Code.fixedEval,Code.evalNat,addressOp,push_eval,
      lv,rd,r1,r5,r8,r9,r11,r16,r17,r19,r57,Nat.add_assoc,termEq,aeq,atA,atH,belowA,belowH,noA,noH,fitH,edgesFit,sFit,
      ws,metadataWords,Constants.image]
  obtain ⟨out8,out9,image⟩ := results
  refine ⟨es,t,mt,run,cost,out8,out9,image ▸ metadataWords_header n K h row head s st.mem,?_,?_⟩
  · intro a ha
    rw [image]
    exact Constants.image_outside head ws _ _ ha
  · intro j hj
    have keepsLit (bs : List Bool) (hn : j ≠ 58) : (literal bs).keeps j = true := by
      induction bs with
      | nil => simpa only [literal,Code.keeps,decide_eq_true_eq] using hn
      | cons b bs ih => cases b <;> simp [literal,Code.keeps,ih,hn]
    have ne := hj
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at ne
    obtain ⟨h8,h9,h50,h51,h53,h58,h62,h63⟩ := ne
    apply congrArg Fin.val (run.keepsReg ?_)
    simp [metadata,beginHeader,Code.block,push,pushLiteral,CubeLengths.field,readFrame,Code.keeps,
      h8,h9,h50,h51,h53,h62,h63,keepsLit _ h58]

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeMeanPlan.lean
section

/-! # The finite-field packet plan produced by the actual native mean-label scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (distinct : cs.Nodup) (cover : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Every padded slot, including those on entirely vacant pairs, belongs to
this physical field plan. The assignment sum uses one fixed table for each
packet selected by the native conditional-mean placement. -/
noncomputable def meanPlan : FieldPacketPlan N F where
  Cell := Cell
  finiteCell := inferInstance
  decEqCell := inferInstance
  cell := cell
  dimension := cube.pred
  alphabet := d
  blocks := blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
  bitWidth := cube.b
  copies := cube.h
  alternatives := cube.copies
  supply := cube.width
  count := m
  order := ord
  label := meanPackedLabel N cell recv dataWidth cs cube.pred d hd
  capacity := load_le_blocks ord (crossSrc N cell) (crossDst N cell) (crossWidth N cell) _
    (fun e => e.property) ((Nat.cast_nonneg _).trans budget.dataVolume) cube.block_pos
    (pow_pos hd _) (meanPackedLoads N cell recv dataWidth cs distinct cover cube.pred d hd budget).1
  table := fun _ => cube.table
  valid := fun _ => cube.valid

/-- The native scatter and the finite-field expansion use the same slot
embedding of the original live crossing bits. -/
theorem meanPlan_slot :
    (meanPlan N cell recv dataWidth ord cs distinct cover cube hd budget).slot =
      meanPackedEmbedding N cell recv dataWidth ord cs distinct cover cube.pred d hd cube.block_pos budget := rfl

/-- Including a vacant padded packet opens its true scalar identity, with all
selector words retained in the physical field contraction. -/
theorem meanPlan_table (p : Packet cube.pred d (blocksFor W (cube.h*cube.b) (d^(cube.pred+1)))) :
    (meanPlan N cell recv dataWidth ord cs distinct cover cube hd budget).table p = cube.table := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end
