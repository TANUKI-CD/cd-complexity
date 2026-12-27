-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.CubeScatterSharedStreams
import OAI.Computability.BorderVNP.CubeScatterCommonPrepared
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.RoutingISALoops
import Mathlib.Data.List.NodupEquivFin
import OAI.Computability.BorderVNP.CubeISAPacketTally
import OAI.Computability.BorderVNP.CubeGroupChargeBounds

-- OAI/Computability/BorderVNP/CubeISAOwnedStrictScatter.lean
section

/-! # All three scatters at one incident side of a strict group row

The copied common words supply every routed bit in public packet order
followed by both ordered singleton families. The two oriented passes
restore the symbol registers before the vertex-directory pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Layout of one complete physical row under the installed frame and power table. -/
def layout (power header : ℕ) : OwnedRowSetup.Layout :=
  ⟨d,blocks,h*b,power,header,D.base⟩

/-- Packet scatter followed by both ordered singleton passes. -/
def strictScatter (n b h K s : ℕ) : Code := .seq (packetStage n b h K s) (doubleStage n)

/-- Data and allocation bounds for the singleton reservation and the real source words. -/
structure SingleRoom (w n d len frame bank : ℕ) : Prop where
  /-- Highest primary singleton frame operand. -/
  frameFit : frame+88 < 2^w
  /-- All product label-pair keys fit. -/
  keys : d^(n+1)*d^(n+1) ≤ 2^w
  /-- The whole singleton output interval, including its sentinel. -/
  allocation : bank+d^(n+1)*d^(n+1)*len < 2^w

/-- The full native scatter starting from the routed strict-row lists. Every
call consumes the correct private choices and the end of the crossing stream
is the actual end of the common list. -/
theorem strictScatter_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (power header bank : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool)
    (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (stride : D.stride = bankWidth n b h K s)
    (loaded : (layout D power header).Loaded n (readings pub) (readings m))
    (fit : PacketRoom (layout D power header) w n b h K s (pub 0).val)
    (singleFit : SingleRoom w n d (blocks*(h*b)) (pub 0).val bank)
    (protect : Protected (layout D power header) n (pub 0).val src)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = d^(n+1)) (bankAt : readings m ((pub 0).val+88) = bank)
    (sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair))
    (crosses : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)))
    (packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w)
    (singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
      let addr := singleBase bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
      addr ∉ src ∧ addr < 2^w) :
    let N := singlePairTrials n d
    let endP := D.before m (packetTrials n d blocks)
    let first := D.singletonRow D.pair.val.1 D.pair.val.2 bank endP.sel endP.cross value
    let endA := first.before endP.mem N
    let second := D.singletonRow D.pair.val.2 D.pair.val.1 bank endP.sel endA.1 value
    let endB := second.before endA.2 N
    TraceRun pub mac (strictScatter n b h K s) r m
      (rowChoices packetTrialValid D.choices ++ (rowChoices first.selected first.localBits ++
        rowChoices second.selected second.localBits))
      (packetStageCost n d blocks b h K s+(singleStageCost first+(3+(singleStageCost second+3)))) (fun t mt =>
        Keeps r t ∧ t 36 = word w endP.sel ∧ t 37 = word w endB.1 ∧ mt = endB.2 ∧
        endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
        ∀ j ∈ src, mt j = m j) := by
  intro N endP first endA second endB
  obtain ⟨pReady,aReady,bReady,fullEnd,unchanged⟩ := D.strictRows_prepared src m bank value sels crosses packetDest singleDest
  have prefixRun := packetStage_run (layout D power header) D pub mac src r m entry group sel cross loaded fit
    rfl stride pReady
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w endP.sel ∧ t 37 = word w endB.1 ∧
    mt = endB.2 ∧ endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
    ∀ j ∈ src, mt j = m j
  apply prefixRun.seq (Q := post)
  rintro u mu ⟨keep,h36,h37,hm⟩
  subst mu
  have source j hj := D.before_source m pReady (packetTrials n d blocks) j hj
  have load := protect.loaded loaded source
  have secondRun := doubleStage_run pub mac (layout D power header) first second src u endP.mem
    (entry.keep keep) rfl rfl rfl rfl rfl rfl h36 h37 load fit.layout protect aReady bReady frameZ frameBank
    ((congrArg Fin.val (source _ frameZ)).trans zAt) ((congrArg Fin.val (source _ frameBank)).trans bankAt)
    singleFit.frameFit singleFit.keys singleFit.allocation
  apply secondRun.mono le_rfl
  rintro t mt ⟨rest,rs,rc,mem⟩
  exact ⟨fun j hj => (rest j hj).trans (keep j hj),rs,rc,mem,fullEnd,fun j hj =>
    (congrFun mem j).trans (unchanged j hj)⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedProgram.lean
section

/-! # Concrete programs for each incident side of a team-owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

/-- One incident side of a strict symbol pair. Scatter the native packets and
both singleton orientations, then append the owned vertices to the directory. -/
def strictSide (n b h K s : ℕ) : Code :=
  .seq (strictScatter n b h K s) (.seq (OwnedRowSetup.packet n b h K s) (OwnedVertex.vertexRow n))

/-- An equal-symbol row has one ordered singleton pass. -/
def diagonalSide (n : ℕ) : Code := singleStage n

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedStrictSide.lean
section

/-! # Full execution of an incident strict symbol row

The RAM reads the same delivered selector and crossing lists for either
incident group. It guesses that group's physical private bits, stores the
two ordered singleton families, and writes the exact three-word directory
records obtained by reading the packet bank that this execution produced.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- Physical addresses and singleton bits for an incident strict row. -/
structure SideData (n d blocks b h : ℕ) where
  /-- Address of the consecutive public powers of the alphabet size. -/
  power : ℕ
  /-- Address of the installed secondary header. -/
  header : ℕ
  /-- Start of the separate ordered singleton banks. -/
  bank : ℕ
  /-- Current append position in the vertex directory. -/
  out : ℕ
  /-- Actual routed singleton values for both orientations. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- The three physical memory updates before writing the directory. -/
def scattered (m : Memory w) : Memory w :=
  let p := D.before m (packetTrials n d blocks)
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank p.sel p.cross A.value
  let e := a.before p.mem (singlePairTrials n d)
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank p.sel e.1 A.value
  (c.before e.2 (singlePairTrials n d)).2

/-- Number of native instructions needed for the packet and ordered singleton
scatters, both orientation swaps, and the directory traversal. -/
def sideCost : ℕ :=
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank 0 0 A.value
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank 0 0 A.value
  packetStageCost n d blocks b h K s + (singleStageCost a+(3+(singleStageCost c+3))) +
    vertexStageCost n d blocks b h K s

/-- All real words, operands and disjoint addressed ranges needed by the native program. -/
structure SideReady (pub : Arg → Word w) (src : Set ℕ) (r : Bank w) (m : Memory w) : Prop where
  entry : Entry D.axis D.pair.val.1 D.pair.val.2 r
  group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val
  sel : r 36 = word w D.selector
  cross : r 37 = word w D.crossing
  output : readings r 7 = A.out
  stride : D.stride = bankWidth n b h K s
  loaded : (layout D A.power A.header).Loaded n (readings pub) (readings m)
  fit : PacketRoom (layout D A.power A.header) w n b h K s (pub 0).val
  singleFit : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.bank
  protect : Protected (layout D A.power A.header) n (pub 0).val src
  frameZ : (pub 0).val+56 ∈ src
  frameBank : (pub 0).val+88 ∈ src
  zAt : readings m ((pub 0).val+56) = d^(n+1)
  bankAt : readings m ((pub 0).val+88) = A.bank
  sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair)
  crosses : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => A.value z.1.val z.2))
  packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
    OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w
  singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
    let addr := singleBase A.bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
    addr ∉ src ∧ addr < 2^w
  packetsBeforeSingletons : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank
  singletonsBeforeDirectory : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ A.out
  directoryRoom : A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w

/-- Exact outer control registers, two stream cursors, dense directory append
position and the full memory, including all previous directory words. -/
structure SideResult (src : Set ℕ) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  keep : ∀ j, Control j → j ≠ 7 → t j = r j
  selector : t 36 = word w (D.selector+(commonSelectors D.select D.axis D.pair).length)
  crossing : t 37 = word w (D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => A.value z.1.val z.2)).length)
  output : readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n)
  image : readings mt = (OwnedVertex.rowImage (blocks := blocks) D.axis D.pair D.high D.base D.stride
    (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2
  source : ∀ j ∈ src, j < A.out → mt j = m j
  above : ∀ j ∈ src, A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ j → mt j = m j

/-- All packet selector words survive both later singleton passes. -/
theorem scattered_stored (m : Memory w) (positive : 1 < 2^w) (stride : bankWidth n b h K s ≤ D.stride)
    (separate : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank) (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings (scattered D A m)) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,hp⟩
  have he : (packetRowEquiv D.axis D.pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt D.axis D.pair t.val
  rw [trialPacketIndex_eq D.axis D.pair t,he] at idx
  have step := Nat.mul_le_mul_right D.stride idx
  change (packetIndex p+1)*D.stride ≤ _ at step
  rw [Nat.add_mul,one_mul] at step
  have width : selectorWidth n K h ≤ D.stride := by unfold bankWidth supplyBase at stride; omega
  intro j
  have below : OwnedVertex.bankAt D.base D.stride p+j.val < A.bank := by
    unfold OwnedVertex.bankAt
    have bound := j.isLt
    omega
  unfold scattered readings
  rw [SingleRowData.before_below_bank _ _ _ _ below,SingleRowData.before_below_bank _ _ _ _ below]
  exact D.final_stored m positive stride p hp j

/-- On each incident side, the native row realizes the prescribed physical
private choices and appends the records for exactly its owned half-cubes. -/
theorem strictSide_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (ready : SideReady D A pub src r m) :
    TraceRun pub mac (strictSide n b h K s) r m (rowChoices packetTrialValid D.choices) (sideCost D A)
      (SideResult D A src r m) := by
  let np := packetTrials n d blocks
  let ns := singlePairTrials n d
  let ep := D.before m np
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank ep.sel ep.cross A.value
  let ea := a.before ep.mem ns
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank ep.sel ea.1 A.value
  let ec := c.before ea.2 ns
  let l := layout D A.power A.header
  have start := strictScatter_run D pub mac src r m A.power A.header A.bank A.value ready.entry ready.group
    ready.sel ready.cross ready.stride ready.loaded ready.fit ready.singleFit ready.protect ready.frameZ ready.frameBank
    ready.zAt ready.bankAt ready.sels ready.crosses ready.packetDest ready.singleDest
  change TraceRun pub mac (strictScatter n b h K s) r m
    (rowChoices packetTrialValid D.choices ++ (rowChoices a.selected a.localBits ++ rowChoices c.selected c.localBits)) _ _ at start
  rw [strictChoices a D.pair.property.ne,strictChoices c D.pair.property.ne',List.append_nil,List.append_nil] at start
  have run := start.seq (Q := SideResult D A src r m) (fun u mu ⟨keep,hs,hc,hm,ending,unchanged⟩ => by
    have hu : mu = scattered D A m := hm
    have positive : 1 < 2^w := by have := ready.fit.layout.primary; omega
    have stored := scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons
    have bound : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out :=
      ready.packetsBeforeSingletons.trans ((Nat.le_add_right ..).trans ready.singletonsBeforeDirectory)
    apply (vertexStage_run l D pub mac u mu A.out (ready.entry.keep keep) ((congrArg Fin.val (keep 3 (by decide))).trans ready.group)
      (ready.protect.loaded ready.loaded unchanged) ready.fit rfl ready.stride ((congrArg Fin.val (keep 7 (by decide))).trans ready.output)
      bound ready.directoryRoom (hu ▸ stored)).mono le_rfl
    rintro t mt ⟨rest,h36,h37,output,image⟩
    have low := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride
      (selectorWidth n K h) A.out (readings mu) np).2
    have high := OwnedVertex.rowImage_above (blocks := blocks) D.axis D.pair D.high D.base D.stride
      (selectorWidth n K h) A.out (readings mu) np
    dsimp only at high
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at high
    exact ⟨fun j hj h7 => (rest j hj h7).trans (keep j hj),
      h36.trans (hs.trans (congrArg (word w) (D.final_cursors m).1)),
      h37.trans (hc.trans (congrArg (word w) ending)),output,hu ▸ image,
      fun j hj hlow => Fin.ext (((congrFun image j).trans (low j hlow)).trans (congrArg Fin.val (unchanged j hj))),
      fun j hj hhigh => Fin.ext (((congrFun image j).trans (high j hhigh)).trans (congrArg Fin.val (unchanged j hj)))⟩)
  have ticks : packetStageCost n d blocks b h K s +
      (singleStageCost a+(3+(singleStageCost c+3))) + vertexStageCost n l.d l.blocks b h K s = sideCost D A := rfl
  change TraceRun pub mac (strictSide n b h K s) r m (_ ++ []) (packetStageCost n d blocks b h K s +
    (singleStageCost a+(3+(singleStageCost c+3))) + vertexStageCost n l.d l.blocks b h K s) _ at run
  rwa [List.append_nil,ticks] at run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedGroups.lean
section

/-! # The concrete owned-group program in the signed evaluator

The row-role scan scatters the incident packet and singleton streams, writes
one triple per owned vertex, recomputes the declared row and checks it. The
directory's frame-46 count is obtained from its final word cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA

/-- A strict role scatters its half cube and both singleton orientations, appends
its owned vertex triples, then checks the freshly recomputed declaration row. -/
def strictRole (n b h K s : ℕ) : Code :=
  (OwnedStages.strictSide n b h K s).seq (LocalRow.strictChecked n b h K s)

/-- A repeated-symbol role handles its one singleton orientation and checks
its declared directional lengths. -/
def diagonalRole (n b h K s : ℕ) : Code :=
  (OwnedStages.diagonalSide n).seq (LocalRow.diagonalChecked n b h K s)

/-- Start appending three-word vertex records at the directory pointer in field 78. -/
def startVertices : Code := readFrame 7 62 63 78

/-- Convert the advanced word cursor into a vertex count and publish it in frame 46. -/
def finishVertices : Code := .block [readFrame 54 62 63 78,.binary .sub 55 7 54,
  .constant 56 3,.binary .div 55 55 56,writeFrame 55 62 63 46]

/-- Complete finite native group-stage bytecode used before emitting packet-call identifiers. -/
def ownedGroups (n b h K s : ℕ) : Code := .block [startVertices,
  scan (strictRole n b h K s) (diagonalRole n b h K s),finishVertices]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedVertexCount.lean
section

/-! # Publishing the owned vertex count from the actual record cursor

The native directory uses three words for each vertex. The start fragment
reads its base from frame field 78. The finish fragment measures the distance
from that base and publishes its quotient by three in field 46. Both routines
run with a unique unsigned trace of fixed length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Store the directory count in its public frame word. -/
def publishVertexCount {w : ℕ} (m : Memory w) (frame count : ℕ) : Memory w :=
  Function.update m (frame+46) (Fin.ofNat (2^w) count)

/-- The directory count can be read back at the actual frame address. -/
theorem publishVertexCount_here {w : ℕ} (m : Memory w) (frame count : ℕ) (fit : count < 2^w) :
    readings (publishVertexCount m frame count) (frame+46) = count := by
  simp [publishVertexCount,readings,Fin.ofNat,Nat.mod_eq_of_lt fit]

/-- Every word outside the directory count is preserved. -/
theorem publishVertexCount_other {w : ℕ} (m : Memory w) (frame count x : ℕ) (hx : x ≠ frame+46) :
    publishVertexCount m frame count x = m x := Function.update_of_ne hx ..

/-- The directory startup has four real opcode slots. -/
theorem startVertices_slots : startVertices.slots = 4 := rfl

/-- The two frame accesses and three arithmetic instructions occupy eleven slots. -/
theorem finishVertices_slots : finishVertices.slots = 11 := rfl

variable {w : ℕ}

private def straight : Code → Bool
  | .seq a b => straight a && straight b
  | c => c.isAtom

private theorem straight_length {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt)
    (h : straight c = true) : es.length = c.slots := by
  induction run with
  | @atom c _ _ _ _ _ _ hc _ _ => cases c <;> simp_all [Code.isAtom,Code.slots]
  | seq _ _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_append,Code.slots,ih a,jh b]
  | ifEq | ifLt | choose | whileDone | whileStep => contradiction

private theorem exactReturn {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} {k : ℕ} {P : Bank w → Memory w → Prop}
    (r : TraceRun pub mac c s m [] k P) (run : Runs pub mac c s m es t mt)
    (det : c.deterministic = true) (line : straight c = true) :
    TraceOK es [] c.slots ∧ traceCost es = c.slots ∧ P t mt := by
  obtain ⟨_,_,_,first,good,_,post⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic det run
  have size := straight_length first line
  exact ⟨size ▸ good,(first.deterministic_cost det).trans size,post⟩

/-- Start the owned-vertex directory by reading field 78 into the word cursor. -/
theorem startVertices_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base) :
    TraceRun pub mac startVertices s m [] 4 (fun t mt => readings t 7 = base ∧ mt = m) := by
  have safe := readFrame_fixedSafe 7 78 (readings pub) (.ofWords s m) w (by simpa [hf] using fit)
  apply (traceRun_unsigned (startVertices.runFixed pub mac s m safe) (by decide)).mono le_rfl
  intro t mt eqn
  have value := congrArg (fun z : NatState => z.reg 7) eqn
  have memory := congrArg NatState.mem eqn
  simp (config := {decide := true}) [startVertices,readFrame_fixedEval,NatState.ofWords,hf,ptr] at value memory
  exact ⟨value,funext fun j => Fin.ext (congrFun memory j)⟩

/-- Every actual return of the start routine has exactly four ordinary ticks,
no choice bits, and the register and memory described by the directory frame. -/
theorem startVertices_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {frame base : ℕ} {es t mt}
    (hf : readings pub 0 = frame) (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (run : Runs pub mac startVertices s m es t mt) :
    TraceOK es [] 4 ∧ traceCost es = 4 ∧ readings t 7 = base ∧ mt = m :=
  exactReturn (startVertices_run pub mac s m frame base hf fit ptr) run (by decide) (by decide)

private theorem finish_raw (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base) (hlo : base ≤ readings s 7) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt => readings t 7 = readings s 7 ∧
      mt = publishVertexCount m frame ((readings s 7-base)/3)) := by
  let n := (readings s 7-base)/3
  have nf : n < 2^w := (Nat.div_le_self ..).trans_lt ((Nat.sub_le ..).trans_lt (s 7).isLt)
  have val : (Fin.ofNat (2^w) n).val = n := Nat.mod_eq_of_lt nf
  have safeR := fun z => readFrame_fixedSafe 54 78 (readings pub) z w (by simpa [hf] using fit)
  have cap46 : frame+46 < 2^w := by omega
  have c3 : 3 < 2^w := by omega
  have safe : finishVertices.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [finishVertices,Code.block,Code.fixedSafe,Code.fixedEval,
      readFrame_fixedEval,writeFrame,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      NatState.ofWords,hf,ptr,safeR,c3,hlo,cap46]
    omega
  apply (traceRun_unsigned (finishVertices.runFixed pub mac s m safe) (by decide)).mono le_rfl
  intro t mt eqn
  have cursor := congrArg (fun z : NatState => z.reg 7) eqn
  have memory := congrArg NatState.mem eqn
  simp (config := {decide := true}) [finishVertices,Code.block,Code.fixedEval,readFrame_fixedEval,
    writeFrame,Code.evalNat,addressOp,NatState.ofWords,hf,ptr] at cursor memory
  refine ⟨cursor,funext fun j => Fin.ext ?_⟩
  have atJ := congrFun memory j
  by_cases same : j = frame+46
  · subst j
    change (mt (frame+46)).val = (publishVertexCount m frame n (frame+46)).val
    rw [publishVertexCount,Function.update_self,val]
    simpa [n,readings] using atJ
  · simpa [readings,publishVertexCount,same] using atJ

/-- An exact number of appended vertex triples is recorded in field 46. -/
theorem finishVertices_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base count : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (cursor : readings s 7 = base+3*count) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt =>
      readings t 7 = readings s 7 ∧ mt = publishVertexCount m frame count) := by
  have lo : base ≤ readings s 7 := by omega
  have quotient : (readings s 7-base)/3 = count := by omega
  simpa only [quotient] using finish_raw pub mac s m frame base hf fit ptr lo

/-- On a complete triple boundary the published word reconstructs the final cursor,
including an empty directory. Only the count word changes. -/
theorem finish_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame base : ℕ) (hf : readings pub 0 = frame)
    (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (hlo : base ≤ readings s 7) (aligned : 3 ∣ readings s 7-base) :
    TraceRun pub mac finishVertices s m [] 11 (fun t mt =>
      readings t 7 = base+3*readings mt (frame+46) ∧
      mt = publishVertexCount m frame ((readings s 7-base)/3)) := by
  obtain ⟨n,hn⟩ := aligned
  have cur : readings s 7 = base+3*n := by omega
  have q : (readings s 7-base)/3 = n := by omega
  have nf : n < 2^w := by have := (s 7).isLt; change readings s 7 < 2^w at this; omega
  apply (finishVertices_run pub mac s m frame base n hf fit ptr cur).mono le_rfl
  rintro t mt ⟨h, rfl⟩
  exact ⟨by rw [publishVertexCount_here m frame n nf,h,cur], by rw [q]⟩

/-- Invert any returning finish routine on a directory of exactly `count` triples. -/
theorem finishVertices_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {frame base count : ℕ} {es t mt}
    (hf : readings pub 0 = frame) (fit : frame+78 < 2^w) (ptr : readings m (frame+78) = base)
    (cursor : readings s 7 = base+3*count) (run : Runs pub mac finishVertices s m es t mt) :
    TraceOK es [] 11 ∧ traceCost es = 11 ∧ readings t 7 = readings s 7 ∧
      mt = publishVertexCount m frame count :=
  exactReturn (finishVertices_run pub mac s m frame base count hf fit ptr cursor) run (by decide) (by decide)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedRun.lean
section

/-! # Complete traversal and publication of the owned vertex directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- Vertices written for a strict endpoint role in one ordered symbol row. -/
def strictVertices (n d blocks : ℕ) := (2*blocks*(d.choose 2)^n)*2^n

/-- The number of vertex records belonging to the first `q` endpoint views of
this team's public traversal. -/
def vertexPrefix (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (n blocks q : ℕ) :=
  ∑ k ∈ Finset.range q, if owner (k/l.d) = l.teamID ∧ k/l.d ≠ k%l.d
    then strictVertices n l.d blocks else 0

/-- All counts and writes of the full owned-group evaluator, including initialization
from field 78 and publication of the computed vertex count in field 46. -/
theorem ownedGroups_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (n blocks b h K s : ℕ) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ)
    (bits : ℕ → List Bool) (I : ℕ → Memory w → Prop) (base : ℕ) (r : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame) (start : I 0 m)
    (inventory : ∀ q mu, I q mu → l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ mu, I q mu → I (q+1) mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q mu →
      readings u 7 = base+3*vertexPrefix l owner n blocks q →
      TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu) →
      TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s)
        u mu (bits q) (cost q) (fun t mt =>
          I (q+1) mt ∧ readings t 7 = readings u 7 +
            (if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
            readings t 22 = q ∧ readings t 23 = l.d*l.d)) :
    let N := l.d*l.d
    let count := vertexPrefix l owner n blocks N
    TraceRun pub mac (ownedGroups n b h K s) r m (choices l owner bits) (4+(ticks l owner cost+11))
      (fun t mt => readings t 7 = base+3*count ∧
        ∃ pre : Memory w, I N pre ∧ mt = publishVertexCount pre l.frame count) := by
  let J (q : ℕ) (p : Word w) (mu : Memory w) :=
    I q mu ∧ p.val = base+3*vertexPrefix l owner n blocks q
  have frameFit : l.frame+78 < 2^w := by have := fit.frameFit; omega
  have ptr := (inventory 0 m start).2.1
  have init := startVertices_run pub mac r m l.frame base hf frameFit ptr
  have stage (u : Bank w) (mu : Memory w) (hu : readings u 7 = base ∧ mu = m) :
      TraceRun pub mac (scan (strictRole n b h K s) (diagonalRole n b h K s)) u mu
        (choices l owner bits) (ticks l owner cost) (fun t mt =>
          J (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
    obtain ⟨hu,rfl⟩ := hu
    have initial : J 0 (u 7) mu := ⟨start,by simpa [vertexPrefix,readings] using hu⟩
    have publicWords q p mu' (hj : J q p mu') :
        l.Fields (readings mu') ∧ ∀ g < l.d, readings mu' (l.ownerBase+g) = owner g :=
      ⟨(inventory q mu' hj.1).1,(inventory q mu' hj.1).2.2⟩
    have miss (q : ℕ) (hq : q < l.d*l.d) (ho : owner (q/l.d) ≠ l.teamID) p mu' (hj : J q p mu') : J (q+1) p mu' := by
      refine ⟨skip q hq ho mu' hj.1,?_⟩
      simpa [vertexPrefix,Finset.sum_range_succ,ho] using hj.2
    have work (q : ℕ) (hq : q < l.d*l.d) (ho : owner (q/l.d) = l.teamID)
        (v : Bank w) (mv : Memory w) (hj : J q (v 7) mv)
        (ready : TeamRowPrepare.ReadyRow l (readings mv) q (.ofWords v mv)) :
        TraceRun pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s)
          v mv (bits q) (cost q) (Next l J q) := by
      apply (visit q hq ho v mv hj.1 hj.2 ready).mono le_rfl
      rintro z mz ⟨hi,h7,h22,h23⟩
      refine ⟨⟨hi,?_⟩,h22,h23⟩
      change readings z 7 = _
      have cur : readings v 7 = _ := hj.2
      by_cases hd : q/l.d = q%l.d <;>
        simp [h7,cur,vertexPrefix,Finset.sum_range_succ,ho,hd,Nat.mul_add,Nat.add_assoc]
    exact scan_run pub mac _ _ l owner cost bits J u mu fit hf initial publicWords miss work
  let N := l.d*l.d
  let count := vertexPrefix l owner n blocks N
  let post (t : Bank w) (mt : Memory w) := readings t 7 = base+3*count ∧
    ∃ pre : Memory w, I N pre ∧ mt = publishVertexCount pre l.frame count
  have next (u : Bank w) (mu : Memory w) (hu : readings u 7 = base ∧ mu = m) :=
    (stage u mu hu).seq (Q := post) (fun v mv hv =>
      (finishVertices_run pub mac v mv l.frame base count hf frameFit
        (inventory N mv hv.1.1).2.1 hv.1.2).mono le_rfl
          (fun t mt ht => ⟨ht.1.trans hv.1.2, mv,hv.1.1,ht.2⟩))
  simpa only [ownedGroups,Code.block,List.nil_append,List.append_nil,N,count,post]
    using init.seq next

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedPositive.lean
section

/-! # Event signs of the native owned-group traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA
open private scan Indexing Indexing.lookup Indexing.advance ownerCode from OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm

private theorem mode_program_positive (xs : List Mode) : (program xs).positive = true := by
  have hc (a : Mode) : a.code.positive=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.positive,hc,ih,Bool.and_self]

private theorem scan_positive (key : Reg) (advance : Code) (ha : advance.positive=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).positive=true) :
    (scan key advance branches).positive=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,Code.positive,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_positive (idx : Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).positive=true) : (Indexing.lookup idx branches).positive=true := by
  have ha : (Indexing.advance idx).positive=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.positive,scan_positive _ _ ha _ hb,Bool.and_self]

/-- Positive signs for every packet mode and selector dispatch branch. -/
theorem ownedPacket_positive (n b h K s : ℕ) : (ownedPacket n b h K s).positive=true := by
  have dp : (scatterPacket n b h K s).positive=true := by
    unfold scatterPacket dispatch
    apply lookup_positive
    intro k
    apply lookup_positive
    intro i
    simp only [ownerCode,Code.positive,mode_program_positive,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.positive,dp,mode_program_positive,
    show startPacket.positive=true by decide,show decodeOwner.positive=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter
open private singleTail from OAI.Computability.BorderVNP.CubeISARowAccumDecoder

private theorem positive_of_unsigned {c : Code} (hc : c.unsigned = true) : c.positive = true := by
  induction c <;> simp_all [Code.unsigned,Code.positive]

/-- Every event of the compiled group traversal, including the local binary
guesses in its packet and singleton rows, has positive sign. -/
theorem ownedGroups_positive (n b h K s : ℕ) : (ownedGroups n b h K s).positive=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).positive=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).positive && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (singleTail k).positive=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (singleTail k).positive))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).positive=true := by
    change (true && (Owned.packetFilter n).positive) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).positive=true := by
    change (true && (true && (singleTail n).positive)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).positive=true :=
    positive_of_unsigned (Constants.literal_unsigned _).1
  have pa : (OwnedRowSetup.parameters n b h K s).positive=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.positive,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).positive=true := by
    simp only [LocalRow.pushLiteral,Code.positive,lit,show (LocalRow.push 58).positive=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.positive,pc,sc,pa,
    ownedPacket_positive,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedReturn.lean
section

/-! # Reconstructing the native group traversal and vertex publication

The row induction starts at the vertex pointer read from field 78 and visits
the actual branches in order. Each returning branch sees the vertex cursor for
its own prefix. The final store publishes the number of those vertex triples
in field 46.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM TeamRowPrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The exact four portions of a returning group program, including their
chronological events and the physical memory immediately before publication. -/
structure OwnedReturnTrace (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (n b h K s : ℕ) (r : Bank w) (original : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Register bank after loading the directory pointer from frame field 78. -/
  initial : Bank w
  /-- Bank at ordinal zero after calculating the square row bound. -/
  scanStart : Bank w
  /-- Bank after the final ordered pair and the terminating loop guard. -/
  afterScan : Bank w
  /-- Complete memory image at entry to the count publication routine. -/
  pre : Memory w
  /-- Actual events of the initial pointer load. -/
  startEvents : List (TeamRAM.Event w)
  /-- Actual events of the row ordinal and bound initialization. -/
  setupEvents : List (TeamRAM.Event w)
  /-- One inner role history for each row ordinal, empty for an unowned row. -/
  rows : List (List (TeamRAM.Event w))
  /-- Complete row-loop trace, including preparation, dispatch, and cursor increments. -/
  rowEvents : List (TeamRAM.Event w)
  /-- Actual events computing and storing the final count in frame field 46. -/
  finishEvents : List (TeamRAM.Event w)
  start : Runs pub mac startVertices r original startEvents initial original
  setup : Runs pub mac TeamRowPrepare.setup initial original setupEvents scanStart original
  history : ReturnedRows pub mac l (strictRole n b h K s) (diagonalRole n b h K s)
    0 scanStart original rows rowEvents afterScan pre
  finish : Runs pub mac finishVertices afterScan pre finishEvents t mt
  chronology : es = startEvents ++ ((setupEvents ++ rowEvents) ++ finishEvents)

variable {l : Layout} {n blocks b h K s : ℕ} {r : Bank w} {original : Memory w}
variable {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}

/-- Replay all four pieces of the recovered history. -/
theorem OwnedReturnTrace.runs (H : OwnedReturnTrace pub mac l n b h K s r original es t mt) :
    Runs pub mac (ownedGroups n b h K s) r original es t mt := by
  rw [H.chronology]
  exact H.start.seq ((H.setup.seq H.history.runs).seq H.finish)

/-- The private tape is the chronological concatenation of just the inner
role words. All events, including the final public count store, have positive sign. -/
theorem OwnedReturnTrace.traceOK (H : OwnedReturnTrace pub mac l n b h K s r original es t mt) :
    DiagonalResidueRAM.TraceOK es (H.rows.flatMap (List.flatMap TeamRAM.Event.choices)) es.length := by
  refine ⟨rfl,?_,H.runs.positive (ownedGroups_positive ..)⟩
  have zero {c : Code} {a ma fs z mz} (run : Runs pub mac c a ma fs z mz) (u : c.unsigned = true) :
      fs.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (run.unsigned_events u e he).1
  apply (congrArg (List.flatMap TeamRAM.Event.choices) H.chronology).trans
  simp only [List.flatMap_append,zero H.start (by decide),zero H.setup (by decide),zero H.finish (by decide),
    List.nil_append,List.append_nil,H.history.choices]

/-- Invert every actual return of the finite owned-group program. The
induction hypothesis may describe the entire private memory image and the
immutable deck. At each owned row the callback receives the true directory
cursor and a run of the concrete branch selected by the two symbols. -/
theorem ownedGroups_return_induction (n blocks b h K s : ℕ) (l : Layout) (owner : ℕ → ℕ)
    (I : ℕ → Memory w → Prop) (base : ℕ) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (initial : I 0 original)
    (inventory : ∀ q mu, I q mu → l.Fields (readings mu) ∧ readings mu (l.frame+78) = base ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ mu, I q mu → I (q+1) mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q mu →
      readings u 7 = base+3*vertexPrefix l owner n blocks q →
      ReadyRow l (readings mu) q (.ofWords u mu) → ∀ ys v mv,
      Runs pub mac (if q/l.d = q%l.d then diagonalRole n b h K s else strictRole n b h K s) u mu ys v mv →
      I (q+1) mv ∧ readings v 7 = readings u 7+(if q/l.d = q%l.d then 0 else 3*strictVertices n l.d blocks) ∧
        readings v 22 = q ∧ readings v 23 = l.d*l.d)
    (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    let N := l.d*l.d
    let count := vertexPrefix l owner n blocks N
    ∃ H : OwnedReturnTrace pub mac l n b h K s r original es t mt,
      readings H.scanStart 7 = base ∧ I N H.pre ∧ readings t 7 = base+3*count ∧
        mt = publishVertexCount H.pre l.frame count ∧ readings mt (l.frame+46) = count := by
  let J (q : ℕ) (v : Word w) (m : Memory w) := I q m ∧ v.val = base+3*vertexPrefix l owner n blocks q
  have room : l.frame+78 < 2^w := by have := fit.frameFit; omega
  have step {q : ℕ} {a : Bank w} {ma ys v mv} (hq : q < l.d*l.d) (hj : J q (a 7) ma)
      (rd : ReadyRow l (readings ma) q (.ofWords a ma))
      (actual : Visit pub mac l (strictRole n b h K s) (diagonalRole n b h K s) q a ma ys v mv) :
      Next l J q v mv := by
    have gd : q/l.d < l.d := (pairAt l.d ⟨q,hq⟩).1.isLt
    have word := (inventory q ma hj.1).2.2 _ gd
    cases actual with
    | skip miss =>
      have other : owner (q/l.d) ≠ l.teamID := word ▸ miss
      refine ⟨⟨skip q hq other ma hj.1,?_⟩,rd.cursor,rd.bound⟩
      simpa only [vertexPrefix,Finset.sum_range_succ,other,false_and,ite_false,Nat.add_zero] using hj.2
    | offDiagonal owned different role =>
      have own : owner (q/l.d) = l.teamID := word ▸ owned
      have hc := visit q hq own a ma hj.1 hj.2 rd _ _ _ (by simpa only [ite_eq_right different] using role)
      refine ⟨⟨hc.1,?_⟩,hc.2.2⟩
      change readings _ 7 = _
      have cursor : readings a 7 = _ := hj.2
      simp [hc.2.1,cursor,vertexPrefix,Finset.sum_range_succ,own,different,Nat.mul_add,Nat.add_assoc]
    | onDiagonal owned equal role =>
      have own : owner (q/l.d) = l.teamID := word ▸ owned
      have hc := visit q hq own a ma hj.1 hj.2 rd _ _ _ (by simpa only [ite_eq_left equal] using role)
      refine ⟨⟨hc.1,?_⟩,hc.2.2⟩
      change readings _ 7 = _
      have cursor : readings a 7 = _ := hj.2
      simp only [hc.2.1,cursor,vertexPrefix,Finset.sum_range_succ,equal,ne_self_iff_false,and_false,ite_false,
        ite_true,Nat.add_zero]
  obtain ⟨startEvents,init,mi,tail,rfl,start,rest⟩ := seq_split run
  obtain ⟨_,_,beginning,sameMem⟩ := startVertices_return frame room (inventory 0 original initial).2.1 start
  subst mi
  obtain ⟨scanEvents,afterScan,pre,finishEvents,rfl,scanRun,finishRun⟩ := seq_split rest
  have atZero : J 0 (init 7) original := ⟨initial,by simpa [vertexPrefix,readings] using beginning⟩
  obtain ⟨setupEvents,a,rows,rowEvents,rfl,setupRun,history,hj,_,_⟩ := scan_decode_indexed J fit frame
    (fun h => (inventory _ _ h.1).1) step atZero scanRun
  have countAt : readings afterScan 7 = _ := hj.2
  obtain ⟨_,_,same,published⟩ := finishVertices_return frame room (inventory _ pre hj.1).2.1 countAt finishRun
  have fits : vertexPrefix l owner n blocks (l.d*l.d) < 2^w := by
    have : readings afterScan 7 < 2^w := (afterScan 7).isLt
    omega
  refine ⟨⟨init,a,afterScan,pre,startEvents,setupEvents,rows,rowEvents,finishEvents,
    start,setupRun,history,finishRun,rfl⟩,(congrArg Fin.val (setupRun.keepsReg setup_keeps)).trans beginning,
    hj.1,same.trans countAt,published,?_⟩
  rw [published,publishVertexCount_here _ _ _ fits]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRawSingleFrame.lean
section

/-! # Protected words through a singleton row on arbitrary routed input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical.Owned Cube.Scatter VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Owned CellDispatch

/-- In a returning singleton row, only accepted families can write and each writes in its
real ordered-pair interval. All protected source words and low loop controls survive, even
if a crossing word read by the scatter is an arbitrary machine word. -/
theorem singleLoop_raw_frame {w n d len : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (D : SingleRowData n d len) (src : Set ℕ) (orig : Bank w) (old : Memory w)
    (ready : singleReady D.axis D.left D.right 0 (.ofWords orig old)) (width : readings orig 21 = len)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings old ((pub 0).val+56) = d^(n+1)) (bankAt : readings old ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n d len (pub 0).val D.bank)
    (protect : ∀ k : Fin (singlePairTrials n d), D.selected k → ∀ x ∈ src, x < D.address k ∨ D.address k+len ≤ x)
    {es t mt} (path : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) orig old es t mt) :
    (∀ j : Reg, j.val < 24 → j ≠ 18 → t j = orig j) ∧ (∀ x ∈ src, mt x = old x) ∧ t 36 = orig 36 := by
  let I (r : Bank w) (m : Memory w) := (∀ j : Reg, j.val < 24 → j ≠ 18 → r j = orig j) ∧
    ∀ x ∈ src, m x = old x
  let body := Code.seq (singleCandidate n) (.seq (.ifEq 40 1 scatterSingle .nop) (.binary .add 18 18 1))
  have step {r : Bank w} {m : Memory w} {gs u mu} (inv : I r m) (lt : r 18 < r 19)
      (run : Runs pub mac body r m gs u mu) : I u mu := by
    obtain ⟨r0,r1,r10,r11,r12,r14,r15,_,r19⟩ := ready
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (inv.1 j hj hn)
    let k : Fin (singlePairTrials n d) := ⟨readings r 18, by
      have h19 : readings r 19 = singlePairTrials n d := (low _ (by decide) (by decide)).trans r19
      exact h19 ▸ lt⟩
    obtain ⟨_,v,mv,_,_,candidate,tail⟩ := seq_split run
    obtain ⟨_,y,my,_,_,branch,inc⟩ := seq_split tail
    obtain ⟨fu,fv,key,dst⟩ := D.fits k room.keys room.allocation
    have prepared := (singleCandidate_run pub mac r m D.axis D.left D.right k
      ((low 0 (by decide) (by decide)).trans r0) ((low 1 (by decide) (by decide)).trans r1)
      ((low 10 (by decide) (by decide)).trans r10) ((low 11 (by decide) (by decide)).trans r11)
      ((low 12 (by decide) (by decide)).trans r12) ((low 14 (by decide) (by decide)).trans r14)
      ((low 15 (by decide) (by decide)).trans r15) rfl fu fv).asTest (singleCandidate_deterministic n)
    obtain ⟨lcode,rcode,flag,preserve,sameMem⟩ := (prepared.sound candidate).2
    have v1 : readings v 1 = 1 := (preserve _ (by decide)).trans ((low _ (by decide) (by decide)).trans r1)
    have v21 : readings v 21 = len := (preserve _ (by decide)).trans ((low _ (by decide) (by decide)).trans width)
    have mb (x : ℕ) (hx : x ∈ src) : mv x = old x :=
      (Fin.ext (congrFun sameMem x)).trans (inv.2 x hx)
    have lowY (j : Reg) (hj : j.val < 24) : y j = v j :=
      branch.keepsReg ((by decide : ∀ j : Reg, j.val < 24 → (Code.ifEq 40 1 scatterSingle .nop).keeps j = true) j hj)
    have lowU (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) : u j = orig j :=
      (inc.keepsReg (by simp [Code.keeps,hn])).trans ((lowY j hj).trans ((Fin.ext (preserve j hj)).trans (inv.1 j hj hn)))
    have im : mu = my := by
      have bump : Runs pub mac (.binary .add 18 18 1) y my [tick w] (Function.update y 18 (y 18+y 1)) my :=
        Runs.localStep _ rfl rfl
      exact (inc.unique_of_deterministic (by decide) bump).2.2
    obtain ⟨_,_,chosen⟩ := eq_split branch
    refine ⟨lowU,fun x hx => im ▸ ?_⟩
    by_cases passed : v 40 = v 1
    · rw [ite_eq_left passed] at chosen
      have ok : D.selected k := by
        by_contra wrong
        have wrong' : ¬ singleTrialValid D.axis D.left D.right k := wrong
        have h40 : readings v 40 = 0 := by simpa only [NatState.ofWords,ite_eq_right wrong'] using flag
        have eqn : readings v 40 = readings v 1 := congrArg Fin.val passed
        omega
      have oldZ := (congrArg Fin.val (mb _ frameZ)).trans zAt
      have oldB := (congrArg Fin.val (mb _ frameBank)).trans bankAt
      exact (scatterSingle_raw_outside D.bank (d^(n+1)) len (D.codes k).1 (D.codes k).2
        lcode rcode v21 oldZ oldB room.frameFit key dst chosen x (protect k ok x hx)).trans (mb x hx)
    · rw [ite_eq_right passed] at chosen
      have nop : Runs pub mac .nop v mv [tick w] v mv := Runs.localStep _ rfl rfl
      exact (congrFun (chosen.unique_of_deterministic (by decide) nop).2.2 x).trans (mb x hx)
  have result := (path.while_invariant 18 19 body I step rfl ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩).1
  have k36 := (singleCandidate_frame n).2.1
  have kept : (rowLoop (singleCandidate n) scatterSingle).keeps 36 = true := by
    change ((singleCandidate n).keeps 36 && true) = true
    simpa only [Bool.and_true] using k36
  exact ⟨result.1,result.2,path.keepsReg kept⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedRawDoubleStage.lean
section

/-! # Two addressed singleton orientations on unvalidated crossing words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical.Owned Cube.Scatter VPVNP.BurstRAM Owned CellDispatch
open private Reversed Reversed.keep swapTrace reverseEntry reverse_twice from OAI.Computability.BorderVNP.CubeScatterSharedStreams

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- An actual addressed singleton stage has the row's write confinement, preserves the
outer control bank, and does not move the routed selector cursor. -/
theorem singleStage_raw_frame (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc))
    (src : Set ℕ) {r : Bank w} {m : Memory w} {es t mt} (entry : Entry D.axis D.left D.right r)
    (loaded : l.Loaded n (readings pub) (readings m)) (fits : l.Fits w n (readings pub 0))
    (frameZ : (pub 0).val+56 ∈ src) (frameB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n l.d (l.blocks*l.bc) (pub 0).val D.bank)
    (protect : ∀ k : Fin (singlePairTrials n l.d), D.selected k → ∀ x ∈ src,
      x < D.address k ∨ D.address k+l.blocks*l.bc ≤ x)
    (path : Runs pub mac (singleStage n) r m es t mt) :
    Keeps r t ∧ t 36 = r 36 ∧ ∀ x ∈ src, mt x = m x := by
  obtain ⟨_,u,mu,_,_,setup,loop⟩ := seq_split path
  obtain ⟨ready,_,width,held,im⟩ := ((OwnedRowSetup.single_run pub mac r m l D.axis D.left D.right loaded fits
    entry.zero entry.one entry.axis entry.left entry.right).asTest (by decide) |>.sound setup).2
  have hm : mu = m := funext fun a => Fin.ext (congrFun im a)
  subst mu
  obtain ⟨low,old,sel⟩ := singleLoop_raw_frame D src u m ready width frameZ frameB zAt bankAt room protect loop
  exact ⟨keeps_setup_loop held low,sel.trans (Fin.ext (held _ (by decide))),old⟩

private theorem swap_return {r : Bank w} {m : Memory w} {es t mt} (path : Runs pub mac OwnedRowSetup.swap r m es t mt) :
    Reversed r t ∧ mt = m := by
  obtain ⟨_,_,_,canonical,_,_,post⟩ := swapTrace pub mac r m
  obtain ⟨_,rfl,rfl⟩ := canonical.unique_of_deterministic (by decide) path
  exact post

/-- Both singleton orientations and the two real swaps keep every separated selector or
source cell intact. This statement allows arbitrary values throughout the crossing stream. -/
theorem doubleStage_raw_frame (l : OwnedRowSetup.Layout) (A B : SingleRowData n l.d (l.blocks*l.bc))
    (src : Set ℕ) {r : Bank w} {m : Memory w} {es t mt} (entry : Entry A.axis A.left A.right r)
    (axis : B.axis = A.axis) (left : B.left = A.right) (right : B.right = A.left) (sameBank : B.bank = A.bank)
    (loaded : l.Loaded n (readings pub) (readings m)) (fits : l.Fits w n (readings pub 0))
    (pframe : Protected l n (pub 0).val src) (frameZ : (pub 0).val+56 ∈ src) (frameB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = A.bank)
    (room : SingleRoom w n l.d (l.blocks*l.bc) (pub 0).val A.bank)
    (protectA : ∀ k : Fin (singlePairTrials n l.d), A.selected k → ∀ x ∈ src,
      x < A.address k ∨ A.address k+l.blocks*l.bc ≤ x)
    (protectB : ∀ k : Fin (singlePairTrials n l.d), B.selected k → ∀ x ∈ src,
      x < B.address k ∨ B.address k+l.blocks*l.bc ≤ x)
    (path : Runs pub mac (doubleStage n) r m es t mt) : Keeps r t ∧ t 36 = r 36 ∧ ∀ x ∈ src, mt x = m x := by
  obtain ⟨_,a,ma,_,_,runA,afterA⟩ := seq_split path
  obtain ⟨_,c,mc,_,_,flipA,afterFlip⟩ := seq_split afterA
  obtain ⟨_,z,mz,_,_,runB,flipB⟩ := seq_split afterFlip
  obtain ⟨keepA,selA,oldA⟩ := singleStage_raw_frame l A src entry loaded fits frameZ frameB zAt bankAt room protectA runA
  obtain ⟨swapA,memA⟩ := swap_return flipA
  subst mc
  have eb : Entry B.axis B.left B.right c := axis ▸ left ▸ right ▸ reverseEntry (entry.keep keepA) swapA
  have zA := (congrArg Fin.val (oldA _ frameZ)).trans zAt
  have bA := (congrArg Fin.val (oldA _ frameB)).trans (bankAt.trans sameBank.symm)
  obtain ⟨keepB,selB,oldB⟩ := singleStage_raw_frame l B src eb (pframe.loaded loaded oldA) fits
    frameZ frameB zA bA (sameBank ▸ room) protectB runB
  obtain ⟨swapB,memB⟩ := swap_return flipB
  have controls := reverse_twice keepA swapA keepB swapB
  obtain ⟨_,_,stableA⟩ := swapA
  obtain ⟨_,_,stableB⟩ := swapB
  exact ⟨controls,
    (stableB 36 (by decide) (by decide) (by decide)).trans
      (selB.trans ((stableA 36 (by decide) (by decide) (by decide)).trans selA)),
    fun x hx => (congrFun memB x).trans ((oldB x hx).trans (oldA x hx))⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterCrossKeys.lean
section

/-! # Decoding arbitrary raw cut bits in physical packet order

A crossing stream visits every active bit in the chosen direction once. The
physical source order gives an equivalence between its raw positions and
its dependent cut lanes, including selectors with zero width on an edge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.MotifBase

variable {n h K s : ℕ}

/-- One active bit of the chosen cut in a selected packet. -/
abbrev CrossLane (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :=
  Σ v : Vertex (n+1), Fin (payload (onEdge s) u.2 (v,i))

/-- The physical rectangular address of the cut lane. -/
def crossSlot (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (q : CrossLane u i s) : BodySlot n b h s :=
  .inr ((q.1,i),⟨q.2.val,q.2.isLt.trans_le (supplyWidth_le u (q.1,i) s)⟩)

/-- Decode the finite slot only when it is a selected bit in the chosen direction. -/
def crossKey {b : ℕ} (u : Selector n K h) (i : Fin (n+1)) : BodySlot n b h s → Option (CrossLane u i s)
  | .inl _ => none
  | .inr ((v,k),j) =>
    if k=i then if hj : j.val < payload (onEdge s) u.2 (v,i) then some ⟨v,⟨j.val,hj⟩⟩ else none else none

/-- The explicit slot map is the inverse of the successful key decoder. -/
theorem crossKey_iff {b : ℕ} (u : Selector n K h) (i : Fin (n+1)) (slot : BodySlot n b h s)
    (q : CrossLane u i s) : crossKey u i slot = some q ↔ slot = crossSlot b u i q := by
  constructor
  · cases slot with
    | inl _ => simp [crossKey]
    | inr a =>
      obtain ⟨⟨v,k⟩,j⟩ := a
      simp only [crossKey]
      split_ifs with hk hj
      · intro he
        obtain rfl := Option.some.inj he
        subst k
        rfl
      · simp
      · simp
  · rintro rfl
    cases q with
    | mk v j => simp [crossSlot,crossKey,j.isLt]

/-- The active cut lanes in the precise order in which the native body reads them. -/
def crossKeys (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) : List (CrossLane u i s) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j => crossKey u i ((bodyOrder n b h s).symm j)

/-- Every selected-axis lane occurs in the raw crossing stream. -/
theorem crossKeys_mem (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (q : CrossLane u i s) :
    q ∈ crossKeys b u i s := by
  refine List.mem_filterMap.mpr ⟨bodyOrder n b h s (crossSlot b u i q),List.mem_finRange _,?_⟩
  exact (crossKey_iff u i _ q).mpr (Equiv.symm_apply_apply ..)

/-- The traversal uses one raw position per cut lane, without duplicates. -/
theorem crossKeys_nodup (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (crossKeys b u i s).Nodup := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro j k hj q hq q' hq' eq
  subst q'
  apply hj.ne
  apply (bodyOrder n b h s).symm.injective
  exact ((crossKey_iff u i _ q).mp hq).trans ((crossKey_iff u i _ q).mp hq').symm

/-- Reading the concrete supply assignment on the cut-lane list gives the exact native crossing stream. -/
theorem crossingStream_eq_keys (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    crossingStream b u i z = (crossKeys b u i s).map (fun q => z (q.1,i) q.2) := by
  rw [crossingStream,bodyPositions,List.ofFn_eq_map,List.filterMap_map,crossKeys,List.map_filterMap]
  apply List.filterMap_congr
  intro j _
  simp only [Function.comp_def]
  cases (bodyOrder n b h s).symm j with
  | inl q =>
    rcases q with ⟨e,k⟩
    simp only [ownedPosition,crossKey]
    split_ifs <;> rfl
  | inr q =>
    rcases q with ⟨⟨v,k⟩,a⟩
    by_cases hk : k=i
    · subst k
      simp only [ownedPosition,crossKey,ite_true]
      split_ifs <;> rfl
    · simp only [ownedPosition,crossKey,hk,ite_false]
      split_ifs <;> rfl

/-- The number of cut keys is exactly the selected payload. -/
theorem crossKeys_length (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (crossKeys b u i s).length = ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) := by
  have h := crossingStream_length (s := s) b u i (fun _ _ => false)
  rw [crossingStream_eq_keys,List.length_map] at h
  exact h

/-- A word of exactly the declared cut length has one and only one assignment
to the active cut bits. Its inverse reads the index of the lane in the native traversal. -/
noncomputable def crossingEquiv (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (CrossLane u i s → Bool) ≃ {xs : List Bool // xs.length = (crossKeys b u i s).length} := by
  classical
  let ks := crossKeys b u i s
  let ord := List.Nodup.getEquivOfForallMemList ks (crossKeys_nodup ..) (crossKeys_mem b u i)
  refine ⟨fun f => ⟨ks.map f,by simp [ks]⟩,
    fun xs q => xs.val[(ord.symm q).val]'(by rw [xs.property]; exact (ord.symm q).isLt),?_,?_⟩
  · intro f
    funext q
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply q)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simp [ks,xs.property])
    intro j hj _
    have hlt : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hlt⟩ := ord.symm_apply_apply ⟨j,hlt⟩
    simp [eq]

/-- Encoding in the cut-word equivalence preserves the actual table's crossing order. -/
theorem crossingEquiv_encode (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ((crossingEquiv b u i s) fun q => z (q.1,i) q.2).val = crossingStream b u i z :=
  (crossingStream_eq_keys ..).symm

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAOwnedStrictSideInverse.lean
section

/-! # Inverting a full native strict side into its physical bits

Extend the actual finite chronological word to a tape. Its owned packet bits
give a physical realization with the same routed input streams. The resulting
native execution is unique all the way through both ordered singleton passes
and the final directory stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- The entire strict-side traversal uses only ordinary register, memory and binary-choice instructions. -/
theorem strictSide_nativeOnly (n b h K s : ℕ) : (strictSide n b h K s).nativeOnly = true := by
  have setup := (OwnedRowSetup.packet n b h K s).nativeOnly_of_unsigned (OwnedRowSetup.packet_unsigned ..)
  have vertices := (OwnedVertex.vertexRow n).nativeOnly_of_unsigned (vertexRow_frame n).1
  have swap : OwnedRowSetup.swap.nativeOnly = true := by decide
  simp only [strictSide,strictScatter,packetStage,doubleStage,Code.nativeOnly,setup,
    PacketRowData.loop_nativeOnly,singleStage_nativeOnly,swap,vertices,Bool.and_self]

/-- All fetched PCs in the complete strict-side program carry the native opcode tag. -/
theorem strictSide_native (n b h K s : ℕ) : ∀ pc, (strictSide n b h K s).program.tag pc = .native :=
  Code.program_tag_native _ (strictSide_nativeOnly n b h K s)

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- The complete public crossing list is invariant under changing private physical words. -/
theorem crossing_exterior (x z) (outside : D.KeepsExterior x z) :
    commonCrossings b D.axis D.pair D.select z (fun q => A.value q.1.val q.2) =
      commonCrossings b D.axis D.pair D.select D.supply (fun q => A.value q.1.val q.2) := by
  have packet (p : Packet n d blocks) : crossingStream b (D.select p) D.axis (z p) =
      crossingStream b (D.select p) D.axis (D.supply p) := by
    simp only [crossingStream_eq_keys]
    apply List.map_congr_left
    intro q _
    exact (outside p).2.2 (q.1,D.axis) q.2 (.inl rfl)
  simp only [commonCrossings,packet]

/-- Every true normal return produces the precise choices and memory of a physical
assignment agreeing with the incoming public words and the untouched side. -/
theorem strictSide_recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (ready : SideReady D A pub src r m)
    {es t mt} (run : Runs pub mac (strictSide n b h K s) r m es t mt) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      TraceOK es (rowChoices packetTrialValid (D.withWords x z).choices) es.length ∧
      traceCost es ≤ sideCost D A ∧ SideResult (D.withWords x z) A src r m t mt := by
  let bs := es.flatMap TeamRAM.Event.choices
  obtain ⟨x,z,outside,routed,tape⟩ := D.realize_tape (ChoiceTape.extend bs)
  let E := D.withWords x z
  have streams := crossing_exterior D A x z outside
  have inputs : SideReady E A pub src r m := {ready with crosses := streams ▸ ready.crosses}
  obtain ⟨fs,y,my,canon,tr,cost,post⟩ := strictSide_run E A pub mac src r m inputs
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (packetTrials n d blocks))
  have agree := (congrArg (· ++ a) (tr.2.1.trans tape)).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (strictSide_native n b h K s) canon run agree
  exact ⟨x,z,outside,routed,tr,cost,post⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterRowCrossKeys.lean
section

/-! # Every raw crossing word decodes to one valuation of its strict row

The order starts with native packet trials and their active cut lanes, then
continues with the two directed singleton scans. Each physical shared bit of
the row occurs once in this list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- A physical shared bit on this strict row, either a cut lane in its selected
packet or one singleton bit from the unordered row. -/
abbrev RowCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :=
  (Σ p : {p : Packet n d blocks // p.1.1 i = sym}, CrossLane (select p.val) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2}

private def rowPackets (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (packetVisits blocks i sym).attachWith (fun p => p.1.1 i = sym) (fun p hp => (mem_packetVisits blocks i sym p).mp hp)

private def rowSingles (blocks width : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (singleVisits blocks width i sym.val.1 sym.val.2 ++ singleVisits blocks width i sym.val.2 sym.val.1).attachWith
    (fun z => itemRow i (.inr z : Item n d blocks width) = Sym2.mk sym.val.1 sym.val.2)
    (fun z hz => (mem_singleVisits_append blocks width i sym.val.1 sym.val.2 z).mp hz)

/-- All row keys in their actual raw suffix order. -/
def rowCrossKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    List (RowCrossBit b s select i sym) :=
  ((rowPackets blocks i sym).sigma (fun p => crossKeys b (select p.val) i s)).map Sum.inl ++
    (rowSingles blocks (h*b) i sym).map Sum.inr

/-- Every physical key of the strict row occurs in its emitted list. -/
theorem rowCrossKeys_mem (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (x : RowCrossBit b s select i sym) : x ∈ rowCrossKeys b s select i sym := by
  rw [rowCrossKeys,List.mem_append]
  cases x with
  | inl q =>
    obtain ⟨p,k⟩ := q
    apply Or.inl
    refine List.mem_map.mpr ⟨⟨p,k⟩,List.mem_sigma.mpr ⟨?_,crossKeys_mem b (select p.val) i k⟩,rfl⟩
    exact (List.mem_attachWith _ p).mpr ((mem_packetVisits blocks i sym p.val).mpr p.property)
  | inr z =>
    apply Or.inr (List.mem_map.mpr ⟨z,?_,rfl⟩)
    exact (List.mem_attachWith _ z).mpr ((mem_singleVisits_append blocks (h*b) i _ _ z.val).mpr z.property)

/-- No two raw suffix offsets refer to the same physical row bit. -/
theorem rowCrossKeys_nodup (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (rowCrossKeys b s select i sym).Nodup := by
  have hp : (rowPackets blocks i sym).Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [rowPackets,List.attachWith_map_subtype_val] using packetVisits_nodup blocks i sym)
  have hs : (rowSingles blocks (h*b) i sym).Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [rowSingles,List.attachWith_map_subtype_val] using singleVisits_append_nodup blocks (h*b) i _ _ sym.property.ne)
  refine List.nodup_append.mpr ⟨(hp.sigma (fun _ => crossKeys_nodup ..)).map Sum.inl_injective,
    hs.map Sum.inr_injective,?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Sum.inl_ne_inr

/-- The physical value of one shared row bit. -/
def rowCrossValue {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : RowCrossBit b s select i sym → Bool
  | .inl ⟨p,k⟩ => z p.val (k.1,i) k.2
  | .inr x => single x.val

/-- Encoding the physical valuation gives exactly the native packet and
singleton crossing stream, bit for bit. -/
theorem commonCrossings_eq_keys (b : ℕ) (i : Fin (n+1)) (sym : Symbols d) (select : Packet n d blocks → Selector n K h)
    {s : ℕ} (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    commonCrossings b i sym select z single = (rowCrossKeys b s select i sym).map (rowCrossValue z single) := by
  rw [rowCrossKeys,List.map_append,List.map_map,List.map_map,commonCrossings,List.append_assoc]
  congr 1
  · rw [List.sigma,List.map_flatMap]
    let f := fun p : Packet n d blocks => crossingStream b (select p) i (z p)
    change (packetVisits blocks i sym).flatMap f = _
    rw [← (List.attachWith_map_subtype_val (fun p hp => (mem_packetVisits blocks i sym p).mp hp)),List.flatMap_map]
    apply List.flatMap_congr
    intro p _
    simp only [f,List.map_map,crossingStream_eq_keys]
    rfl
  · change _ = (rowSingles blocks (h*b) i sym).map (fun x => single x.val)
    rw [rowSingles,List.attachWith_map_val,List.map_append]

/-- The number of raw key positions is exactly the declared row width at its grouping cut. -/
theorem rowCrossKeys_length (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (rowCrossKeys b s select i sym).length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i := by
  have eq := commonCrossings_length (b := b) (s := s) i sym select (fun _ _ _ => false) (fun _ => false)
  rwa [commonCrossings_eq_keys,List.length_map] at eq

/-- Bijection between valuations on exactly the physical shared bits of this
row and arbitrary raw suffixes of the declared length. -/
noncomputable def rowCrossEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (RowCrossBit b s select i sym → Bool) ≃
      {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i} := by
  classical
  let ks := rowCrossKeys b s select i sym
  let ord := List.Nodup.getEquivOfForallMemList ks (rowCrossKeys_nodup ..) (rowCrossKeys_mem b s select i sym)
  have len := rowCrossKeys_length b s select i sym
  refine ⟨fun f => ⟨ks.map f,by simpa only [List.length_map] using len⟩,
    fun xs q => xs.val[(ord.symm q).val]'(by rw [xs.property,← len]; exact (ord.symm q).isLt),?_,?_⟩
  · intro f
    funext q
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply q)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simpa only [List.length_map] using len.trans xs.property.symm)
    intro j hj _
    have hlt : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hlt⟩ := ord.symm_apply_apply ⟨j,hlt⟩
    simp [eq]

/-- Encoding the row valuation recovers the native common suffix. -/
theorem rowCrossEquiv_encode (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    ((rowCrossEquiv b s select i sym) (rowCrossValue z single)).val = commonCrossings b i sym select z single :=
  (commonCrossings_eq_keys ..).symm

/-- Supply digits recovered from a row valuation on its active cut. Other
positions receive a fixed zero extension. -/
def rowSupply {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (select p).2 e)) : Bool :=
  if hp : p.1.1 i = sym then
    if he : e.2 = i then f (.inl ⟨⟨p,hp⟩,e.1,⟨j.val,by simpa only [← he] using j.isLt⟩⟩) else false
  else false

/-- Singleton digits recovered from this unordered row. -/
def rowSingleton {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) (z : SingleSlot n d blocks (h*b)) : Bool :=
  if hz : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2 then f (.inr ⟨z,hz⟩) else false

/-- The two concrete arrays recovered from the row valuation restrict to that
same valuation at every physical key. -/
theorem rowCrossValue_extend {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) : rowCrossValue (rowSupply f) (rowSingleton f) = f := by
  funext x
  cases x with
  | inl q => rcases q with ⟨p,v,j⟩; simp only [rowCrossValue,rowSupply,dite_eq_left p.property,dite_true]
  | inr z => simp only [rowCrossValue,rowSingleton,dite_eq_left z.property]

/-- Decoding a raw suffix and populating the physical arrays produces those
exact raw bits again in the native trial order. -/
theorem commonCrossings_decode (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (raw : {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i}) :
    let f := (rowCrossEquiv b s select i sym).symm raw
    commonCrossings b i sym select (rowSupply f) (rowSingleton f) = raw.val := by
  intro f
  rw [commonCrossings_eq_keys,rowCrossValue_extend]
  exact congrArg Subtype.val ((rowCrossEquiv b s select i sym).apply_symm_apply raw)

/-- Each arbitrary word of the declared length encodes precisely one assignment
on the physical shared row bits. -/
theorem existsUnique_rowCrossValue (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (raw : List Bool) (len : raw.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i) :
    ∃! f : RowCrossBit b s select i sym → Bool, (rowCrossKeys b s select i sym).map f = raw := by
  let e := rowCrossEquiv b s select i sym
  let x : {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i} := ⟨raw,len⟩
  exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x),fun f hf => e.injective ((Subtype.ext hf).trans (e.apply_symm_apply x).symm)⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRowCoverage.lean
section

/-! # Coverage of the actual endpoint roles by the distributed row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical

/-- Every ordered view occurs at exactly its actual owner team and ordinal. -/
def visitEquiv {d : ℕ} {Team : Type*} (owner : Fin d → Team) :
    (Σ team : Team, {q : Fin (d*d) // owner (pairAt d q).1 = team}) ≃ Fin d × Fin d where
  toFun a := pairAt d a.2.val
  invFun p := ⟨owner p.1,finProdFinEquiv p,by simp [pairAt]⟩
  left_inv a := by
    obtain ⟨t,⟨q,hq⟩⟩ := a
    subst t
    simp [pairAt]
    exact Subtype.ext (finProdFinEquiv.apply_symm_apply q)
  right_inv p := by simp [pairAt]

/-- A co-owned strict pair still has two different physical endpoint visits. -/
theorem swapped_ordinals_ne {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    finProdFinEquiv (u,v) ≠ finProdFinEquiv (v,u) := by
  intro eqn
  exact huv (congrArg Prod.fst (finProdFinEquiv.injective eqn))

/-- Acceptance of every incident row at every physical team checks all unordered
rows, including repeated symbols. The global minimum check then forces the
unique declaration. -/
theorem rows_and_minimum_iff {n d blocks K h : ℕ} {Team : Type*} (owner : Fin d → Team)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d) :
    ((∀ team (q : Fin (d*d)), owner (pairAt d q).1 = team →
        ∀ j, D.2 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j =
          subtotals itemRow (crossCount b s select) D.1 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j) ∧
      D.1 = firstMinimum (fun j => ∑ r, D.2 r j)) ↔ passesLengths b s select D := by
  change (_ ∧ _) ↔ (∀ r j, D.2 r j = subtotals _ _ D.1 r j) ∧ _
  apply and_congr_left
  intro _
  constructor
  · intro checks row
    induction row using Sym2.inductionOn with
    | _ u v =>
      have check := checks (owner u) (finProdFinEquiv (u,v)) (by simp [pairAt])
      simpa [pairAt] using check
  · exact fun all _ q _ => all _

/-- The checked rows and the native minimum pin both the cut index and every
length entry to the values obtained from the recovered packet selectors. -/
theorem rows_force_declaration {n d blocks K h : ℕ} {Team : Type*} (owner : Fin d → Team)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d)
    (rows : ∀ team (q : Fin (d*d)), owner (pairAt d q).1 = team →
      ∀ j, D.2 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j =
        subtotals itemRow (crossCount b s select) D.1 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j)
    (least : D.1 = firstMinimum (fun j => ∑ r, D.2 r j)) :
    D = (chosen b s select,subtotals itemRow (crossCount b s select) (chosen b s select)) :=
  (passesLengths_iff b s select D).mp ((rows_and_minimum_iff owner b s select D).mp ⟨rows,least⟩)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end
