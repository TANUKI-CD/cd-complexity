-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.BranchIncidenceCount
import OAI.Computability.BorderVNP.TeamSiteChunkRun
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.TeamLocalClockStartupExact
import OAI.Computability.BorderVNP.ResidueJetChange
import OAI.Computability.VPVNP.PerronRelation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.ModelExtension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

-- OAI/Computability/BorderVNP/FiniteProcessorLoop.lean
section

/-! # Field-augmented elementary instruction loop

Clock charging, timestamp reset and ordinary memory callbacks are the same
elementary instructions of the signed validator and carry a neutral field factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open VPVNP.BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
open private rename_acc from OAI.Computability.BorderVNP.BranchIncidenceCount
open private callback from OAI.Computability.BorderVNP.TeamBurstCallbackReplay

variable {Q Γ : Type} {p r k a m g width H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ width+1}

/-- The private-halt factor in the actual nested instruction loop. -/
noncomputable def loopFactor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : Loop.Label P Q m g → F
  | .privateCall _ j _ q => privateFactor (lib j) (w j) q
  | _ => 1

/-- The original loop code with field weights, ready to install in the physical processor. -/
noncomputable def loopCode (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) :=
  FieldStack.productCode (Loop.code P lib) (loopFactor lib w)

/-- A charged fetch preserves the accumulator on every physical clock and dispatcher row. -/
theorem clock_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pub : Fin k → Word width) (s : TeamOpcode.State width p r)
    (block left elapsed cap : Word width) (safe : elapsed.val+left.val < 2^width)
    (base : Stacks (TeamSite.Port r k (m*g))) (hc : base ∘ TeamSite.Port.clock = TeamLocalClock.bank pub s block left elapsed cap)
    (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed cap
    ∃ n ≤ 1050*(width+1)^2, StackRuns (replay (loopCode P lib w)) n
      ((.clock sg (.enter s.pc),Fintype.equivFin F acc),bits) base
      ((.clock sg (.exit x.1),Fintype.equivFin F acc),bits) (installStacks TeamSite.Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,h⟩ := TeamLocalClock.Loop.step P pub s block left elapsed cap safe
  let label := fun q => (Loop.Label.clock (P := P) (Q := Q) (m := m) (g := g) sg q,Fintype.equivFin F acc)
  have r := h.lift TeamSite.Port.clock (fun _ _ he => TeamSite.Port.clock.inj he) label base (target := loopCode P lib w) (by
    intro q hq
    have eq : Loop.code P lib (.clock sg q) = (TeamLocalClock.Loop.rows P q).rename TeamSite.Port.clock (.clock sg) := by
      cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at hq
    simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  have he := installStacks_eq (fun _ _ he => TeamSite.Port.clock.inj he) base (TeamLocalClock.bank pub s block left elapsed cap) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment r bits⟩

/-- Timestamp clearing contributes no field factor and reaches the original next PC. -/
theorem reset_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pc : Fin p) (s : Stacks (TeamSite.Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (loopCode P lib w)) ((s (.clock .stamp)).length+1)
      ((Loop.resume sg pc,Fintype.equivFin F acc),bits) s
      ((.clock sg (.enter pc),Fintype.equivFin F acc),bits) (Function.update s (.clock .stamp) []) := by
  let q := fun z => (Loop.Label.reset (P := P) (Q := Q) (m := m) (g := g) sg pc z,Fintype.equivFin F acc)
  apply replay_segment
  apply TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (loopCode P lib w) q (.clock sg (.enter pc),Fintype.equivFin F acc)
  intro u
  simp only [loopCode,FieldStack.productCode,q,Loop.code,loopFactor,Equiv.symm_apply_apply,mul_one,rename_acc]
  congr 1
  funext o
  cases o <;> rfl

/-- An ordinary memory callback consumes the same previous-word bits, emits the
same records and preserves the field accumulator. -/
theorem memory_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (pc : Fin p) (op : TeamMemoryCallback.Op r) (old : Word width) (suffix : List Bool)
    {s : Stacks (TeamSite.Port r k (m*g))} {rs : List (WordRecord (width+1))}
    (ready : Work.Ready hw H rs s) (pub : Fin k → Word width) (state : TeamOpcode.State width p r)
    (meter : Fin 6 → Word width) (tick cap : Word width)
    (clock : s ∘ TeamSite.Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*width+227 ∧ StackRuns (replay (loopCode P lib w)) t
      ((.clock sg (.exit (.callback (Work.memoryExit pc op))),Fintype.equivFin F acc),(wordBits old).reverse++suffix) s
      ((Loop.resume sg pc,Fintype.equivFin F acc),suffix) out ∧ Work.Ready hw H (rs++TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ TeamSite.Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have entry := ready.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix entry free
  let label := fun z => (Loop.Label.memory (P := P) (Q := Q) (m := m) (g := g) sg pc op z,Fintype.equivFin F acc)
  have path := TeamLink.replay_lift run (loopCode P lib w) TeamSite.memory TeamSite.memory_injective label s (by
    intro j hj
    have eq : Loop.code P lib (.memory sg pc op j) = (TeamMemoryCallback.code op j).rename TeamSite.memory (.memory sg pc op) := by
      cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj
    simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  have first : StackRuns (replay (loopCode P lib w)) 1
      ((.clock sg (.exit (.callback (Work.memoryExit pc op))),Fintype.equivFin F acc),(wordBits old).reverse++suffix) s
      (label (TeamMemoryCallback.entry op),(wordBits old).reverse++suffix) s := by
    cases op <;> apply StackRuns.cons _ (StackRuns.nil ..) <;> apply StackStep.goto <;>
      simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,Work.memoryExit,label,callback,StackOp.rename]
  have last : StackRuns (replay (loopCode P lib w)) 1 (label .done,suffix) (Work.withMemory s b)
      ((Loop.resume sg pc,Fintype.equivFin F acc),suffix) (Work.withMemory s b) := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,label,StackOp.rename])
  rw [installStacks_eq TeamSite.memory_injective s (s ∘ TeamSite.memory) (fun _ => rfl),Work.installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,ready.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorLoopBurst.lean
section

/-! # The physical burst prefix of a field-valued callback

The consecutive read words, old-value guesses, emitted record pairs and clocks
are those of the original guarded burst. The field accumulator reaches the
private loader without changing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)
open private rename_acc from OAI.Computability.BorderVNP.BranchIncidenceCount
open private callback from OAI.Computability.BorderVNP.TeamBurstCallbackReplay
open private burstClock from OAI.Computability.BorderVNP.TeamSiteChunkRun

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

omit [Field F] in
private theorem rows_acc {K R : Type} (addr len : Fin r) (ports : TeamBurstCallbackSetup.Port r → K)
    (label : TeamBurstCallback.State addr len → R) (resume : R) (z : TeamBurstCallback.State addr len) (acc : F) :
    (TeamBurstCallback.rows addr len ports label resume z).rename id (fun q => (q,Fintype.equivFin F acc)) =
    TeamBurstCallback.rows addr len ports (fun q => (label q,Fintype.equivFin F acc)) (resume,Fintype.equivFin F acc) z := by
  cases z with
  | setup u | entry u =>
    simp only [TeamBurstCallback.rows,rename_acc]
    congr 1
    funext z
    cases z <;> rfl
  | loop q =>
    cases q with
    | test =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,StackOp.rename,id_eq]
      congr 1
      funext b
      cases b <;> rfl
    | guess u =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,rename_acc]
      congr 1
      funext z
      cases z <;> rfl
    | emit u | finish u =>
      simp only [TeamBurstCallback.rows,TeamBurstProbe.rows,rename_acc]
      congr 1
      funext z
      cases z <;> rfl

/-- A valid physical burst produces the exact record suffix, fills the private
input in chronological order, and retains every clock and architectural port.
Its last transition already enters the real private loader. -/
theorem burst_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc), TeamBurstProbe.choices vs++suffix) s
        ((.privateCall sg j pc (.load .start),Fintype.equivFin F acc),suffix) out ∧
      Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = s ∘ Port.clock := by
  let label := fun z => (Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc z,Fintype.equivFin F acc)
  let resume := (Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start),Fintype.equivFin F acc)
  let base := s ∘ Loop.burstPort
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (loopCode P lib weights) Loop.burstPort Loop.burstPort_injective label resume
      (fun z => by simp only [loopCode,FieldStack.productCode,label,loopFactor,Equiv.symm_apply_apply,mul_one,Loop.code]
                   exact rows_acc ..) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s base (fun _ => rfl), installBurst] at run
  have first : StackRuns (replay (loopCode P lib weights)) 1
      ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc), TeamBurstProbe.choices vs++suffix) s
      (label (TeamBurstCallback.start addr len),TeamBurstProbe.choices vs++suffix) s := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,callback,label,StackOp.rename])
  refine ⟨_,_,by omega,first.trans run,?_,burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show withBurst s u (probe (.operand .address)) = _ from step.address, length_wordBits]
    | tick => rw [show withBurst s u (probe (.operand .tick)) = _ from step.time, length_wordBits]
    | before => rw [show withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w; rw [guard]
      cases i with
      | length => change (s (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorLoopPrivate.lean
section

/-! # Physical read interval and native finite-field callback

The ordinary RAM loop passes the previous words directly to the private
interpreter. The original burst, native choices, cleanup and sign continuation
use exactly their existing bounded elementary time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

/-- The actual weighted callback from the charged register bank, through each probe
and the bounded native path, back to the next RAM instruction's reset label. -/
theorem loop_private_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (TeamSite.Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (fuel : ℕ) (hf : n < fuel) (suffix : List Bool) :
    let ret := FieldSelect.nativeReturn (lib j).table (lib j).alphabet.blank (weights j) fuel (lib j).start
      (TeamPrivateTape.input (lib j).alphabet.blank (lib j).digit (lib j).inputTape (TeamPrivateCall.inputBits vs)) choices
    ∃ t out, t ≤ 1+TeamBurstCallback.entryCost w length.val+TeamBurstProbe.loopTime w length.val 0 +
        ((2*g+4)*(vs.length*w)+n*(3*(m*g)+2)+2*(m*g)+6) ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback (.call j addr len pc))),Fintype.equivFin F acc),TeamBurstProbe.choices vs++(choices++suffix)) s
        ((Loop.resume (Loop.times sg sign) pc,Fintype.equivFin F (acc * adjustment sign ret)),suffix) out ∧
      Ready hw H (rs++TeamBurstProbe.records start tick vs) out ∧ out ∘ TeamSite.Port.clock = s ∘ TeamSite.Port.clock := by
  intro ret
  obtain ⟨t,b,ht,burst,ready,clock⟩ := burst_run P lib weights acc sg j addr len pc h start length tick cap
    address count stamp maxBurst legal free vs hv (choices++suffix)
  let raw := TeamPrivateCall.inputBits vs
  let label := fun q : FieldStack.ProductState (TeamPrivateCompiler.Control Q m g) F =>
    (Loop.Label.privateCall (P := P) sg j pc q.1,q.2)
  have run := FieldProcessor.private_run (lib j) (weights j) raw native fuel hf acc suffix
  have path := TeamLink.replay_lift run (loopCode P lib weights) privateTape privateTape_injective label b (by
    rintro ⟨q,i⟩ hc
    cases q with
    | result sg => simp [privateCode,FieldStack.productCode,TeamPrivateCompiler.code,StackOp.returns] at hc
    | load z | run z =>
      simp only [loopCode,FieldStack.productCode,label,loopFactor,Loop.code,Macro.rows,privateCode]
      generalize TeamPrivateCompiler.code (lib j).alphabet (lib j).digit (lib j).inputTape (lib j).table (lib j).start _ = op
      cases op <;> rfl)
  rw [installStacks_eq privateTape_injective b (TeamPrivateInput.initial raw) (congrFun ready.privateInput),installPrivate] at path
  let after := Fintype.equivFin F (acc*adjustment sign ret)
  have last : StackRuns (replay (loopCode P lib weights)) 1 ((.privateCall sg j pc (.result sign),after),suffix) (clearPrivate b)
      ((Loop.resume (Loop.times sg sign) pc,after),suffix) (clearPrivate b) := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,privateFactor,StackOp.rename])
  have time := TeamPrivateCompiler.run_input_cost_le (lib j).alphabet (lib j).digit (lib j).inputTape
    (lib j).table (lib j).start raw native
  rw [show raw.length = vs.length*w from TeamPrivateCall.inputBits_length vs] at time
  exact ⟨_,_,by omega,(burst.trans path).trans last,ready.clearPrivate,clock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorCallback.lean
section

/-! # All finite-field callbacks of the actual validator

An enabled callback updates the processor by the native field correction for the
resolved opcode. The words, choices, records and signed continuation coincide
with the original physical instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Work TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
open private callback from OAI.Computability.BorderVNP.TeamBurstCallbackReplay
open private ordinary_budget burst_budget slots_empty encode_negative from OAI.Computability.BorderVNP.TeamSiteChunkRun

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

private theorem choose_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (sg : Option Bool) (acc : F) (yes no : Fin p) (b : Bool) (rest : List Bool) (s : Stacks (Port r k (m*g))) :
    StackRuns (replay (loopCode P lib weights)) 1
      ((.clock sg (.exit (.callback (.native (.choose yes no)))),Fintype.equivFin F acc),b::rest) s
      ((Loop.resume sg (if b then yes else no),Fintype.equivFin F acc),rest) s := by
  cases b <;> apply StackRuns.cons _ (StackRuns.nil ..) <;> exact .goto (by
    simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,callback,StackOp.rename])

/-- Every successful RAM event replays on the real charged site with exactly its
old-word and native choices. Its canonical records are appended, the native
successor registers are committed, and its path contribution multiplies the
site sign before the next instruction is entered. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (weights : Returns Q Γ F m a) (acc : F) (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k (m*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).eval fuel) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).eval fuel) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (loopCode P lib weights)) t
        ((.clock sg (.exit (.callback out)),Fintype.equivFin F acc),eventBits e ++ suffix) s
        ((Loop.resume (Loop.times sg (signBit e.sign)) next.pc,Fintype.equivFin F (acc*eventAdjustment lib weights fuel out e)),suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  have regs (i) : s (isa (.reg i)) = wordBits (bank.reg i) := congrFun clock (.isa (.reg i))
  have st : s (.clock .stamp) = wordBits tick := congrFun clock .stamp
  have max : s (.clock .maxBurst) = wordBits win.cap := congrFun clock .maxBurst
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,callback,StackOp.rename,TeamBurstProbe.choices])) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,callback,StackOp.rename,TeamBurstProbe.choices])) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [eventAdjustment,mul_one,slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,choose_run P lib weights sg acc yes no b suffix s,work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib weights sg acc pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [eventAdjustment,mul_one,times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib weights sg acc pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [eventAdjustment,mul_one,times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc =>
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).eval fuel vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).eval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,ready,bank'⟩ := loop_private_run P lib weights acc sg j addr len pc work (bank.reg addr)
      (bank.reg len) tick win.cap (regs addr) (regs len) st max ⟨cap,legal⟩ (length ▸ free)
      vs length native fuel hn suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at ready
    rw [length] at ht
    simp only [eventAdjustment,returned,signBit_sign]
    exact ⟨_,_,ht.trans (burst_budget _ _ _ _ _ _ hn.le),run,ready,bank'.trans clock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorChunk.lean
section

/-! # Chronological finite-field instruction blocks

The physical guarded fetch, exact callback and timestamp reset realize every
source event in its original time. The whole chunk reads its recorded private
choices and carries the product of field adjustments to its exit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment TeamTapeHandoff
open BurstRAM (Word wordBits)
open RAMSerialization (WordRecord)
open TeamRAM (Event)
open TeamEventRecords (physicalSlots)
open private charged_result old_length_le from OAI.Computability.BorderVNP.TeamSiteChunkRun

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

/-- One full charged native instruction, with no hidden choices in dispatch or reset.
The output is ready for any subsequent instruction on the same bank. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (weights : Returns Q Γ F m a) (acc : F)
    (pub : Fin k → Word w) (s next : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (e : Event w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).eval fuel) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).eval fuel) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ instructionBudget w m g fuel e.action.extra ∧
      StackRuns (replay (loopCode P lib weights)) n ((.clock sg (.enter s.pc),Fintype.equivFin F acc),eventBits e++rest) base
        ((.clock (Loop.times sg (signBit e.sign)) (.enter next.pc),Fintype.equivFin F (acc*eventAdjustment lib weights fuel (TeamOpcode.prepare P pub s).1 e)),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) out ∧
      out ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).eval fuel
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let ticks := c.first
  let cb := win.callbackBank pub prep.2.reg ticks
  let mid := installStacks Port.clock base cb
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := clock_run P lib weights sg acc pub s c.block c.global c.elapsed c.cap safe base clock (eventBits e++rest)
  rw [cr] at guard
  have cm : mid ∘ Port.clock = cb := funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,hs⟩ := c.charged_values e.action.extra safe fits
  have tickBound : ticks.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,callback,hr,cbank⟩ := callback_run P lib fuel weights acc sg prep.1 prep.2 e next win ticks pub
    (ready.installClock cb) cm act go cap tickBound (by omega) rest
  have reset := reset_run P lib weights (Loop.times sg (signBit e.sign)) (acc*eventAdjustment lib weights fuel prep.1 e) next.pc b rest
  have tickLen : (b (.clock .stamp)).length = w := (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show ticks.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,_,Nat.add_le_add_right (Nat.add_le_add hn ht) _, (guard.trans callback).trans reset,hr.reset,
    reset_clock win pub next ticks b cbank,?_⟩
  rw [List.length_append,hblock]
  have hlen := slots_length_le (c.elapsed.val+1) e
  omega

/-- The complete chronological native block replays from the actual register, countdown
and record bank. Every subsequent continuation receives the untouched suffix of choice
bits and the unmodified order of the accumulated typed sorter slots. -/
theorem chunk_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (fuel : ℕ) (weights : Returns Q Γ F m a) (pub : Fin k → Word w) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {es : List (Event w)} (chunk : Chunk (P.fetch pub (fun j => (lib j).eval fuel)) s c es last fin)
    (sg : Option Bool) (acc : F) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (rest : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ n out, n ≤ Work.chunkBudget w m g fuel es ∧
      StackRuns (replay (loopCode P lib weights)) n ((.clock sg (.enter s.pc),Fintype.equivFin F acc),chunkBits es++rest) base
        ((.clock (chunkSign sg es) (.enter last.pc),Fintype.equivFin F (acc*foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es)),rest) out ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) out ∧
      out ∘ Port.clock = fin.bank pub last ∧
      (rs++chunkSlots (c.elapsed.val+1) es).length + 2*fin.block.val ≤ 4*H := by
  induction chunk generalizing sg acc rs base with
  | nil =>
    simp only [foldEvents,mul_one]
    refine ⟨0,base,le_rfl,.nil ..,?_,clock,?_⟩ <;> simpa only [chunkSlots,TeamEventRecords.historySlots,List.append_nil]
  | @cons s c e next es last fin act go fits cap later ih =>
    obtain ⟨n,b,hn,first,hb,cb,room⟩ := event_run P lib fuel weights acc pub s next c sg e rs base
      (chunkBits es++rest) safe fits cap act go clock ready space
    obtain ⟨_,_,time,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨t,out,ht,tail,ready',bank',space'⟩ := ih (Loop.times sg (signBit e.sign)) (acc*eventAdjustment lib weights fuel (TeamOpcode.prepare P pub s).1 e) _ b hs cb hb room
    have hgo : (P.fetch pub (TeamSiteEvents.macros lib fuel) s).advance e.choices e.old = some (next,e.sign) := go
    have stamp : (c.charge e.action.extra).elapsed.val + 1 = c.elapsed.val+1+(1+e.action.extra) := by omega
    refine ⟨n+t,out,Nat.add_le_add hn ht,?_,?_,bank',?_⟩
    · simpa only [chunkBits, List.flatMap_cons, List.append_assoc, chunkSign,List.foldl_cons,foldEvents,hgo,mul_assoc] using first.trans tail
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using ready'
    · simpa only [chunkSlots,TeamEventRecords.historySlots, stamp, List.append_assoc] using space'

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorBudget.lean
section

/-! # Clock for an entire physical team processor

The bound includes reading the raw input, emitting time-zero records, loading the
public words, extracting the handoffs, executing the signed instruction block,
checking its endpoint, closing the shared buffer, and verifying both sorting lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Budget

open Filter TeamTapeSorting

/-- Upper bound from the real input parser and time-zero emitter. The sorter uses words
one bit wider than the ISA so the two phases of the last address fit. -/
def inputCost (n w capacity dataLength : ℕ) : ℕ :=
  46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*capacity+4) +
    (10*(w+1)+20*capacity+13+TeamTapeInputEmit.budget (w+1) dataLength)

/-- Exact startup instruction count after time-zero emission and before frame decoding. -/
def prefixCost (r k w : ℕ) (last : Bool) : ℕ :=
  ((5*(w+1)+2+2) + ((k+8)*(6*w+2)+1)) +
    ((r+2)*(5*w+2)+1) + roleTime last (Layout.frameSize r w)

/-- Physical clock envelope for either a live block or a propagated halt, including
the final transition from an accepted endpoint to buffer closure. -/
def endpoint (r w body : ℕ) : ℕ :=
  TeamLocalClock.Startup.budget r w + 1 + body + (7*r+45)*(w+1) + 1

/-- Exact closure cost for the shared record buffer. -/
def close (w capacity rowCount : ℕ) : ℕ :=
  (4*capacity-rowCount)*(25*(w+1)+12)+1+(2*(4*capacity*5*(w+1))+1)

/-- Both sorting lanes of the real owner, with their actual routing-table startup. -/
def sort (n d e w : ℕ) : ℕ :=
  600*(n+1)^2+2*siteBudget d e (w+1)+1

/-- The whole processor path, including the sorter fuel needed after the last
deterministic transition. -/
def total (r k n d e w dataLength body rowCount : ℕ) (last : Bool) : ℕ :=
  inputCost n w (2^e) dataLength + prefixCost r k w last + endpoint r w body +
    close w (2^e) rowCount + sort n d e w

/-- All phases fit below the chosen elementary clock, uniformly in the site, its
handoff contents, the number of emitted records, and the chosen RAM path. -/
theorem total_le {r k n d e w dataLength body : ℕ} (rowCount : ℕ) (last : Bool)
    (hn : 4000010 ≤ n) (hr : r+2 ≤ n) (hk : k+8 ≤ n) (hw : w+1 ≤ n) (hB : 2^e ≤ n)
    (hd : 2+e+d ≤ n) (hdata : dataLength ≤ n) (hbody : body ≤ n^28) :
    total r k n d e w dataLength body rowCount last ≤ n^29 := by
  have pos : 1 ≤ n := by omega
  have lin : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have one : 1 ≤ n^2 := pos.trans lin
  have log : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  have init : inputCost n w (2^e) dataLength ≤ 400*n^2 := by
    calc
      _ ≤ 46*n+19+(3*n+9*n+7*n+4)+(10*n+20*n+13+(n*(138*n+60)+1)) := by
        unfold inputCost TeamTapeInputEmit.budget; gcongr
      _ ≤ _ := by nlinarith
  have width : w ≤ n := by omega
  have role : roleTime last (Layout.frameSize r w) ≤ 30*n^2 := by
    have size : Layout.frameSize r w ≤ 1+n*n :=
      Nat.add_le_add_left (Nat.mul_le_mul hr width) 1
    cases last <;> simp only [roleTime, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;> nlinarith
  have front : prefixCost r k w last ≤ 60*n^2 := by
    calc
      _ ≤ ((5*n+2+2)+(n*(6*n+2)+1))+(n*(5*n+2)+1)+30*n^2 := by
        unfold prefixCost; gcongr
      _ ≤ _ := by nlinarith
  have cube : n^2 ≤ n^3 := Nat.pow_le_pow_right pos (by decide)
  have bound : endpoint r w body ≤ n^28+262*n^3 := by
    have reg : 8*r+200 ≤ 208*n := by omega
    have finish : 7*r+45 ≤ 52*n := by omega
    calc
      _ ≤ 208*n*n^2+1+n^28+52*n*n+1 := by
        unfold endpoint TeamLocalClock.Startup.budget; gcongr
      _ ≤ _ := by nlinarith
  have closed : close w (2^e) rowCount ≤ 190*n^2 := by
    have slots : 4*2^e-rowCount ≤ 4*n := (Nat.sub_le ..).trans (Nat.mul_le_mul_left 4 hB)
    calc
      _ ≤ 4*n*(25*n+12)+1+(2*(4*n*5*n)+1) := by unfold close; gcongr
      _ ≤ _ := by nlinarith
  have sorter := TeamTapeSorting.siteBudget_le hn (hB.trans (by omega)) hd hw
  have add : (n+1)^2 ≤ 4*n^2 := by nlinarith
  have sorted : sort n d e w ≤ 2400*n^2+2*n^8+1 := by unfold sort; omega
  have p2 : n^2 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  have p3 : n^3 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  have p8 : n^8 ≤ n^28 := Nat.pow_le_pow_right pos (by decide)
  calc
    _ ≤ 4000*n^28 := by unfold total; omega
    _ ≤ n*n^28 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- The fixed source and register table determine the threshold. The same threshold
covers all processor counts, choices and inputs satisfying the geometry bounds. -/
theorem eventually_clock (r k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w dataLength body : ℕ} (rowCount : ℕ) (last : Bool),
      w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n → body ≤ n^28 →
      total r k n d e w dataLength body rowCount last ≤ n^36 := by
  filter_upwards [eventually_ge_atTop 4000010, eventually_ge_atTop (r+2),
    eventually_ge_atTop (k+8)] with n hn hr hk
  intro d e w dataLength body rowCount last hw hB hd hdata hbody
  exact (total_le rowCount last hn hr hk hw hB hd hdata hbody).trans
    (Nat.pow_le_pow_right (by omega) (by decide))


/-- The source's native private-machine clock and the block's logical tick charge
already suffice for the whole processor. There is one threshold for every word
width, processor index, record count and native path of the fixed table. -/
theorem eventually_chunk_clock (r k m g : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w dataLength fuel : ℕ} (es : List (TeamRAM.Event w))
      (rowCount : ℕ) (last : Bool), w+1 ≤ n → 2^e ≤ n → 2+e+d ≤ n → dataLength ≤ n →
      fuel ≤ n^25+1 → TeamTapeHandoff.cost es ≤ n →
      total r k n d e w dataLength (Work.chunkBudget w m g fuel es + Work.closeBudget w)
        rowCount last ≤ n^36 := by
  filter_upwards [eventually_clock r k, Work.eventually_chunk_budget m g, eventually_ge_atTop 1]
    with n full chunk pos
  intro d e w dataLength fuel es rowCount last hw hB hd hdata hf charge
  exact full rowCount last hw hB hd hdata
    ((chunk es (by omega) hf charge).trans (Nat.pow_le_pow_right pos (by decide)))

/-- Subtracting the steps actually taken before the sorter leaves its full required
fuel. This includes the transition into record closure. -/
theorem sorter_fuel {r k n d e w dataLength body rowCount elapsed clock : ℕ} {last : Bool}
    (fits : total r k n d e w dataLength body rowCount last ≤ clock)
    (spent : elapsed ≤ inputCost n w (2^e) dataLength + prefixCost r k w last +
      endpoint r w body + close w (2^e) rowCount) :
    sort n d e w ≤ clock-elapsed := by
  unfold total at fits
  omega

end TeamSite.Processor.Budget

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchDegreeRational.lean
section

/-! # Bounded relations for rational parameter functions

In §9.2 the coordinates of the deformed map and its exceptional locus are rational
in the affine parameters with a common denominator. Adjoining one independent scale
makes their numerators and denominator a polynomial cone. Perron's degree bound for
this cone descends to the rational functions by choosing a nonzero scalar slice on
which the relation is still a nonzero polynomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K L : Type*} [Field K] [Infinite K] [Field L] [Algebra K L] {m d : ℕ}

/-- A rational parametrization in `m` variables with `m+1` output coordinates satisfies
a nonzero relation of singly exponential degree. The parameters may be evaluated in any
extension field where the common denominator is nonzero. -/
theorem rational_perron_relation (x : Fin m → L) (g : Fin (m+1) → L)
    (den : MvPolynomial (Fin m) K) (num : Fin (m+1) → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hfrac : ∀ i, g i * aeval x den = aeval x (num i)) :
    ∃ P : MvPolynomial (Fin (m+1)) K, P ≠ 0 ∧
      P.totalDegree ≤ perronSimplexBound (m+1) (d+1) ∧ aeval g P = 0 := by
  classical
  let scale (p : MvPolynomial (Fin m) K) : MvPolynomial (Fin (m+1)) K :=
    X 0 * rename Fin.succ p
  let cone : Fin ((m+1)+1) → MvPolynomial (Fin (m+1)) K := Fin.cons (scale den) (scale ∘ num)
  have hdeg (p : MvPolynomial (Fin m) K) (hp : p.totalDegree ≤ d) : (scale p).totalDegree ≤ d+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right ((totalDegree_rename_le Fin.succ p).trans hp) 1
  obtain ⟨W, hW, hWd, hWzero⟩ := perron_relation cone
    (fun i => Fin.cases (hdeg den hd) (fun j => hdeg (num j) (hn j)) i)
  have hpoint : ∃ y : Fin ((m+1)+1) → K, eval y (W * X 0) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hW (X_ne_zero 0) (MvPolynomial.funext fun y => by simpa using h y)
  obtain ⟨y, hy⟩ := hpoint
  rw [map_mul, eval_X, mul_ne_zero_iff] at hy
  let k := y 0
  let slice : Fin ((m+1)+1) → MvPolynomial (Fin (m+1)) K :=
    Fin.cons (C k) (fun i => C k * X i)
  let P := aeval slice W
  have hval : aeval (fun i : Fin (m+1) => y i.succ / k) P = eval y W := by
    let ev := aeval (R := K) (fun i : Fin (m+1) => y i.succ / k)
    have he : (fun i => ev (slice i)) = y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, slice, k]
      · simp [ev, slice, k, mul_comm (y 0), hy.2]
    change ev (aeval slice W) = _
    rw [← AlgHom.comp_apply, comp_aeval, he, aeval_eq_eval]
  have hP : P ≠ 0 := by
    intro h
    exact hy.1 (by rwa [h, map_zero, eq_comm] at hval)
  have hPd : P.totalDegree ≤ W.totalDegree := by
    have hs (i) : (slice i).totalDegree ≤ 1 := by
      refine Fin.cases (by simp [slice]) (fun j => ?_) i
      exact (totalDegree_mul ..).trans (by simp)
    simpa only [P, one_mul] using substitute_degree slice hs W
  let k' := algebraMap K L k
  let arg : Fin (m+1) → L := Fin.cons (k' / aeval x den) x
  have hscale (p : MvPolynomial (Fin m) K) :
      aeval arg (scale p) = k' / aeval x den * aeval x p := by
    simp only [scale, map_mul, aeval_X, aeval_rename]
    rfl
  have hs (i : Fin ((m+1)+1)) : aeval g (slice i) = aeval arg (cone i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slice, cone, hscale, k', hden]
    · simp only [slice, cone, Fin.cons_succ, map_mul, aeval_C, aeval_X, Function.comp_apply,
        hscale, ← hfrac]
      field_simp [hden]
      exact mul_comm _ _
  refine ⟨P, hP, hPd.trans hWd, ?_⟩
  change aeval g (aeval slice W) = 0
  rw [← AlgHom.comp_apply, comp_aeval, funext hs, ← comp_aeval, AlgHom.comp_apply, hWzero, map_zero]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchBadLocus.lean
section

/-! # An effective hypersurface avoiding the bad generic fibers in §9.2

The rational map ψ and a nonzero regular function δ on its graph satisfy a bounded
relation. Remove all powers of the distinguished variable corresponding to δ. Its
constant coefficient is a nonzero polynomial on the target and its pullback is an
explicit multiple of δ in the graph algebra. This applies both to the chart boundary
and to the cleared Jacobian numerator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m d : ℕ}

private theorem eval_split (g : Fin m → L) (δ : L) (W : MvPolynomial (Fin (m+1)) K) :
    Polynomial.eval₂ (aeval g).toRingHom δ (finSuccEquiv K m W) = aeval (Fin.cons δ g) W := by
  have he : (Polynomial.eval₂RingHom (aeval g).toRingHom δ).comp (finSuccEquiv K m).toRingHom =
      (aeval (Fin.cons δ g)).toRingHom := by
    apply ringHom_ext
    · intro k
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he W

/-- From a relation in a nonzero graph function and a target map, extract a nonzero
equation cutting out the image of the zero locus of that function. The multiplier is a
polynomial in the graph function and target coordinates, so the identity specializes at
every graph point. -/
theorem bad_locus_of_relation (g : Fin m → L) (δ : L) (hδ : δ ≠ 0)
    (W : MvPolynomial (Fin (m+1)) K) (hW : W ≠ 0) (hz : aeval (Fin.cons δ g) W = 0) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ W.totalDegree ∧
      ∃ q : MvPolynomial (Fin (m+1)) K, aeval g f = δ * aeval (Fin.cons δ g) q := by
  let split := finSuccEquiv K m
  let P := split W
  have hP : P ≠ 0 := (map_ne_zero_iff split split.injective).mpr hW
  obtain ⟨Q, he, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  simp only [map_zero, sub_zero] at he hQ
  have hf : Q.coeff 0 ≠ 0 := fun h => hQ (Polynomial.X_dvd_iff.mpr h)
  let ev := Polynomial.eval₂RingHom (aeval (R := K) g).toRingHom δ
  have hX : ev Polynomial.X = δ := Polynomial.eval₂_X _ _
  have hC (p) : ev (Polynomial.C p) = aeval g p := Polynomial.eval₂_C _ _
  have heval (V : MvPolynomial (Fin (m+1)) K) : ev (split V) = aeval (Fin.cons δ g) V :=
    eval_split g δ V
  have hzP : ev P = 0 := (heval W).trans hz
  have hzQ : ev Q = 0 := by
    rw [he, map_mul, map_pow, hX] at hzP
    exact (mul_eq_zero.mp hzP).resolve_left (pow_ne_zero _ hδ)
  have hdvd : split.symm Q ∣ W := by
    have hp : Q ∣ P := by rw [he]; exact dvd_mul_left Q _
    simpa [P] using map_dvd split.symm hp
  have hc : (split (split.symm Q)).coeff 0 ≠ 0 := by simpa using hf
  have hdeg := totalDegree_coeff_finSuccEquiv_add_le (split.symm Q) 0 hc
  change ((split (split.symm Q)).coeff 0).totalDegree + 0 ≤ _ at hdeg
  rw [split.apply_symm_apply, Nat.add_zero] at hdeg
  refine ⟨Q.coeff 0, hf, hdeg.trans (totalDegree_le_of_dvd_of_isDomain hdvd hW),
    split.symm (-Q.divX), ?_⟩
  have h := congrArg ev (Polynomial.X_mul_divX_add Q)
  rw [map_add, map_mul, hzQ, hX, hC] at h
  rw [← heval, split.apply_symm_apply, map_neg, mul_neg]
  exact eq_neg_of_add_eq_zero_right h

/-- A degree-bounded nonzero polynomial excludes all images of the exceptional set `δ = 0`
for an `m`-parameter rational map to `m` coordinates. -/
theorem rational_bad_locus [Infinite K] (x g : Fin m → L) (δ : L) (hδ : δ ≠ 0)
    (den : MvPolynomial (Fin m) K) (num : Fin (m+1) → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hfrac : ∀ i, (Fin.cons δ g : Fin (m+1) → L) i * aeval x den = aeval x (num i)) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧
      f.totalDegree ≤ perronSimplexBound (m+1) (d+1) ∧
      ∃ q : MvPolynomial (Fin (m+1)) K, aeval g f = δ * aeval (Fin.cons δ g) q := by
  obtain ⟨W, hW, hWd, hz⟩ := rational_perron_relation x (Fin.cons δ g) den num hden hd hn hfrac
  obtain ⟨f, hf, hfd, hq⟩ := bad_locus_of_relation g δ hδ W hW hz
  exact ⟨f, hf, hfd.trans hWd, hq⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchRationalSubstitution.lean
section

/-! # Common denominators and graph specialization in §9.2

A degree-`e` polynomial in rational chart coordinates with common denominator `u`
has numerator of degree at most `e d` over `u^e`, when all coordinate numerators and
`u` have degree at most `d`. The resulting bad-locus equation specializes to the
whole graph chart, including points where `u` vanishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I σ K : Type*} [Field K]

/-- The numerator after substituting chart coordinates with one common denominator
and clearing to a prescribed total degree. -/
noncomputable def clearedSubstitution (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (e : ℕ) (p : MvPolynomial I K) : MvPolynomial σ K :=
  ∑ a ∈ p.support, C (p.coeff a) * (a.prod fun i j => num i ^ j) * den ^ (e-a.degree)

/-- Uniform total-degree bound for a cleared chart numerator. -/
theorem clearedSubstitution_degree (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    {d e : ℕ} (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    (clearedSubstitution den num e p).totalDegree ≤ e*d := by
  classical
  apply totalDegree_finsetSum_le
  intro a ha
  apply (totalDegree_mul ..).trans
  have hnum : (a.prod fun i j => num i ^ j).totalDegree ≤ a.degree * d := calc
    _ ≤ ∑ i ∈ a.support, (num i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hn i))
    _ = a.degree * d := (Finset.sum_mul ..).symm
  have hden := (totalDegree_pow den (e-a.degree)).trans (Nat.mul_le_mul_left _ hd)
  have hm := (totalDegree_mul (C (p.coeff a)) _).trans (by simpa using hnum)
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  exact (Nat.add_le_add hm hden).trans_eq (by rw [← Nat.add_mul, Nat.add_sub_of_le he])

/-- The cleared numerator evaluates to the original expression multiplied by the
specified denominator power. This identity needs no division. -/
theorem eval_clearedSubstitution {L : Type*} [CommRing L] [Algebra K L]
    (x : σ → L) (g : I → L) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (hg : ∀ i, g i * aeval x den = aeval x (num i)) {e : ℕ}
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    aeval x (clearedSubstitution den num e p) = aeval g p * (aeval x den)^e := by
  classical
  conv_rhs => lhs; rw [p.as_sum, map_sum]
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, aeval_C, aeval_monomial, Finsupp.prod,
    map_prod, ← hg, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  change _ * (_ * (aeval x den)^a.degree) * (aeval x den)^(e-a.degree) = _ * _ * (aeval x den)^e
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le he, mul_assoc]

/-- If a chart function vanishes, the corresponding target value lies on one nonzero
hypersurface of bounded degree. This holds on every point of the graph, since the identity
obtained over its generic parameter field belongs to the graph's defining kernel. -/
theorem rational_chart_bad_locus {L : Type*} [Infinite K] [Field L] [Algebra K L] {m d e : ℕ}
    (x : Fin m → L) (g : I → L) (den : MvPolynomial (Fin m) K) (num : I → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hg : ∀ i, g i * aeval x den = aeval x (num i))
    (δ : MvPolynomial I K) (ψ : Fin m → MvPolynomial I K) (hδ : aeval g δ ≠ 0)
    (hδd : δ.totalDegree ≤ e) (hψd : ∀ i, (ψ i).totalDegree ≤ e) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ perronSimplexBound (m+1) (e*d+1) ∧
      ∃ q : MvPolynomial I K, aeval g (aeval ψ f - δ*q) = 0 := by
  let v : Fin (m+1) → MvPolynomial I K := Fin.cons δ ψ
  let N := fun i => clearedSubstitution den num e (v i)
  have hv (i) : (v i).totalDegree ≤ e := Fin.cases hδd hψd i
  have hn' (i) : (N i).totalDegree ≤ e*d := clearedSubstitution_degree den num hd hn _ (hv i)
  have hnD : (den^e).totalDegree ≤ e*d := (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
  let p := fun i => aeval g (ψ i)
  have hfrac (i : Fin (m+1)) :
      (Fin.cons (aeval g δ) p : Fin (m+1) → L) i * aeval x (den^e) = aeval x (N i) := by
    rw [map_pow, eval_clearedSubstitution x g den num hg _ (hv i)]
    congr 1
    exact Fin.cases rfl (fun _ => rfl) i
  obtain ⟨f, hf, hfd, q, hq⟩ := rational_bad_locus x p (aeval g δ) hδ (den^e) N
    (by rw [map_pow]; exact pow_ne_zero _ hden) hnD hn' hfrac
  refine ⟨f, hf, hfd, aeval v q, ?_⟩
  rw [map_sub, map_mul, sub_eq_zero, ← AlgHom.comp_apply (aeval g) (aeval ψ),
    ← AlgHom.comp_apply (aeval g) (aeval v), comp_aeval, comp_aeval]
  have he : (fun i => aeval g (v i)) = Fin.cons (aeval g δ) p := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he]
  exact hq

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchIncidenceRelation.lean
section

/-!
# Bounded relations on the incidence strata of the weighted slices

On the stratum where the slice polynomial has leading coefficient `G ≠ 0`,
the `h` slice scalars are roots of a fixed polynomial in one variable.
Reducing powers of each root independently and applying a monomial count to
the rational parametrization of the graph gives a bounded equation relating
the roots to any one graph coordinate. The equation remains valid at graph
points where the original chart denominator vanishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {I K L : Type*} [Field K] [Field L] [Algebra K L] {h r d : ℕ}

private noncomputable def boxDegree {m k : ℕ} (u : Fin m → Fin (k+1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (u i).val

private theorem boxDegree_injective {m k : ℕ} : Function.Injective (boxDegree (m := m) (k := k)) := by
  intro u v e
  exact funext fun i => Fin.ext (DFunLike.congr_fun e i)

/-- A graph coordinate on a root incidence stratum satisfies a nonzero
equation with the selected roots. The cutoff depends on the number of
parameters, the root degree and the chart degree. -/
theorem exists_root_relation (z : Fin h → L) (g : I → L)
    (den : MvPolynomial (Fin h) K) (num : I → MvPolynomial (Fin h) K)
    (hden : aeval z den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hg : ∀ i, g i * aeval z den = aeval z (num i))
    (w G : MvPolynomial I K) (f : Fin (r+1) → MvPolynomial I K)
    (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    ∃ W : MvPolynomial (Fin (h+1)) K, W ≠ 0 ∧ W.totalDegree ≤ (h+1)*radius h (r+1) d ∧
      ∀ (v : I → K) (a : Fin h → K),
        (∀ p : MvPolynomial I K, aeval g p = 0 → eval v p = 0) → eval v G ≠ 0 →
        (∀ j, eval v G * (a j)^(r+1) + ∑ i, eval v (f i) * (a j)^i.val = 0) →
        eval (Fin.cons (eval v w) a) W = 0 := by
  classical
  let k := radius h (r+1) d
  let b := (h+1)*k
  let slot (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) := monomialSlot w G f u l
  have hslot (u l) : (slot u l).totalDegree ≤ b := degree_monomialSlot w G f hw hG hf u l
  let table u l := clearedSubstitution den num b (slot u l)
  have htable u l : (table u l).totalDegree ≤ b*d := clearedSubstitution_degree den num hd hn _ (hslot u l)
  obtain ⟨c, ⟨u₀, hu₀⟩, hc⟩ := exists_slot_relation h (r+1) d table htable
  let W : MvPolynomial (Fin (h+1)) K := ∑ u, monomial (boxDegree u) (c u)
  have hW : W ≠ 0 := by
    intro hz
    have hc₀ := congrArg (fun p : MvPolynomial (Fin (h+1)) K => p.coeff (boxDegree u₀)) hz
    exact hu₀ (by simpa [W, coeff_sum, coeff_monomial, boxDegree_injective.eq_iff] using hc₀)
  have hWd : W.totalDegree ≤ b := by
    apply totalDegree_finsetSum_le
    intro u _
    apply (totalDegree_monomial_le ..).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.le_of_lt_succ (u i).isLt)
    simpa [boxDegree, b] using hle
  have hgraph (l : Fin h → Fin (r+1)) : aeval g (∑ u, c u • slot u l) = 0 := by
    have h := congrArg (aeval z) (hc l)
    have hmap (u) : aeval z (table u l) = aeval g (slot u l) * (aeval z den)^b :=
      eval_clearedSubstitution z g den num hg _ (hslot u l)
    have he : aeval z (∑ u, c u • table u l) =
        aeval g (∑ u, c u • slot u l) * (aeval z den)^b := by
      simp only [map_sum, map_smul, hmap, Finset.sum_mul, smul_mul_assoc]
    rw [he, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hden)
  refine ⟨W, hW, hWd, ?_⟩
  intro v a hv hunit hroots
  have hzero (l : Fin h → Fin (r+1)) : ∑ u, c u * eval v (slot u l) = 0 := by
    simpa [map_sum, smul_eq_C_mul] using hv _ (hgraph l)
  let point : Fin (h+1) → K := Fin.cons (eval v w) a
  have hWval : eval point W = ∑ u, c u * ∏ j, point j ^ (u j).val := by
    simp only [W, map_sum, eval_monomial]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (point j))]
    rfl
  have hrow (u : Fin (h+1) → Fin (k+1)) :
      eval v G^(h*k) * (∏ j, point j^(u j).val) =
        ∑ l : Fin h → Fin (r+1), eval v (slot u l) * ∏ i, (a i)^(l i).val := by
    simp only [slot, map_monomialSlot]
    exact (sum_monomialSlot (eval v w) (eval v G) (eval v ∘ f) u a hroots).symm
  apply (mul_eq_zero.mp (show (eval v G)^(h*k) * eval point W = 0 from ?_)).resolve_left (pow_ne_zero _ hunit)
  rw [hWval, Finset.mul_sum]
  calc
    _ = ∑ u, c u * (eval v G^(h*k) * ∏ j, point j^(u j).val) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l : Fin h → Fin (r+1), (∑ u, c u * eval v (slot u l)) * ∏ i, (a i)^(l i).val := by
      simp only [hrow, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp only [hzero, zero_mul, Finset.sum_const_zero]

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchIncidenceBits.lean
section

/-! # Field size for simultaneous incidence exclusions

For all strata and graph coordinates together, the number of excluded
hypersurfaces is at most the product of the slice polynomial degree and
the ambient graph dimension. Multiplying by the bound for each relation
preserves a singly exponential grid bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open VPVNP

/-- A larger stratum degree only increases the allowed incidence box. -/
theorem radius_mono_stratum (h d : ℕ) {r B : ℕ} (hr : r ≤ B) :
    radius h r d ≤ radius h B d :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (max_le_max_right 1 hr)) h

/-- The bit length of the grid size bound is polynomial when the graph
dimension and stratum cutoff have polynomial bit length and the number
of independent parameters is polynomially bounded. -/
theorem polynomiallyBounded_clog_gridBound {h B coords d : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hB : PolynomiallyBounded fun n => Nat.clog 2 (B n))
    (hc : PolynomiallyBounded fun n => Nat.clog 2 (coords n))
    (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n)) :
    PolynomiallyBounded fun n => Nat.clog 2
      (B n * coords n * ((h n+1)*radius (h n) (B n) (d n))) := by
  have hs := (hh.add (.const 1)).clog
  have hone := (PolynomiallyBounded.const 1).clog
  have hm : PolynomiallyBounded fun n => Nat.clog 2 (max (B n) 1) :=
    (PolynomiallyBounded.clog_add hB hone).of_le fun n =>
      Nat.clog_mono_right 2 (by omega)
  have hr := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul hm
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_mul hs hd) hone)) hh
  exact PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog_mul hB hc)
    (PolynomiallyBounded.clog_mul hs hr)

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveGraphDimension.lean
section

/-!
# The dimension of the projective parameter charts

The closed graph chart has the same rational function field as the original
parameter space. Dividing each homogeneous ratio by the zeroth ratio recovers
the original independent variables. Noether normalization then determines the
dimension of the graph chart and the height at each point of its deformation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The graph chart parametrization over its scalar field. -/
noncomputable def graphChartAlgHom {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : MvPolynomial (Option σ ⊕ ι) K →ₐ[K] ParameterField σ K :=
  aeval (Sum.elim (fun j => homogeneousParameters σ K j / homogeneousParameters σ K k)
    (fun i => genericTable Y (X i)))

/-- The coordinate algebra map agrees with the chart equations used for the graph fiber. -/
theorem graphChartAlgHom_toRingHom {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : (graphChartAlgHom Y k).toRingHom = graphChartMap Y k := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change aeval _ (C a) = eval₂Hom _ _ (C a)
    rw [aeval_C, eval₂Hom_C, RingHom.comp_apply]
    change algebraMap K (ParameterField σ K) a = algebraMap _ _ (eval₂Hom C Y (C a))
    rw [eval₂Hom_C, IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (ParameterField σ K)]
    rfl
  · intro i
    change aeval _ (X i) = eval₂Hom _ _ (X i)
    rw [aeval_X, eval₂Hom_X']

/-- The rational function field of the graph chart is the full parameter field. -/
theorem chart_fraction_field {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0) :
    IsFractionRing (graphChartAlgHom Y k).range (ParameterField σ K) := by
  let S := (graphChartAlgHom Y k).range
  let T := IntermediateField.adjoin K (S : Set (ParameterField σ K))
  let u := homogeneousParameters σ K
  have hratio (j : Option σ) : u j / u k ∈ T :=
    IntermediateField.subset_adjoin K _ ⟨X (.inl j), aeval_X _ _⟩
  have hX (i : σ) : algebraMap (MvPolynomial σ K) (ParameterField σ K) (X i) ∈ T := by
    have h := T.div_mem (hratio (some i)) (hratio none)
    change u (some i) / u k / (1 / u k) ∈ T at h
    rw [div_div_div_cancel_right₀ hk, div_one] at h
    exact h
  have hpoly (p : MvPolynomial σ K) : algebraMap _ (ParameterField σ K) p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => exact T.algebraMap_mem a
    | add p q hp hq => simpa only [map_add] using T.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul] using T.mul_mem hp (hX i)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, q, _, he⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) z
  have h : z ∈ T := he ▸ T.div_mem (hpoly p) (hpoly q)
  obtain ⟨x, hx, y, hy, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp h
  rw [Algebra.adjoin_eq] at hx hy
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, eq⟩

/-- Each graph chart on a nonzero homogeneous parameter has dimension exactly
the number of independent parameters, regardless of the output dimension. -/
theorem chart_dimension {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0) :
    ringKrullDim (graphChartAlgHom Y k).range = Nat.card σ := by
  classical
  let S := (graphChartAlgHom Y k).range
  have : Algebra.FiniteType K S := .of_surjective (graphChartAlgHom Y k).rangeRestrict
    (graphChartAlgHom Y k).rangeRestrict_surjective
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K S
  let R := MvPolynomial (Fin n) K
  let : Algebra R S := g.toRingHom.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R S := ⟨hint⟩
  have : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let L := ParameterField σ K
  have : IsFractionRing S L := chart_fraction_field Y k hk
  have : Algebra.IsAlgebraic S L := IsLocalization.isAlgebraic L (nonZeroDivisors S)
  have : Algebra.IsAlgebraic (MvPolynomial σ K) L :=
    IsLocalization.isAlgebraic L (nonZeroDivisors (MvPolynomial σ K))
  let := Fintype.ofFinite σ
  have hA : IsTranscendenceBasis K (algebraMap R S ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) K).algebraMap_comp
  have hB : IsTranscendenceBasis K (algebraMap S L ∘ algebraMap R S ∘ X) := hA.algebraMap_comp
  have hC : IsTranscendenceBasis K (algebraMap (MvPolynomial σ K) L ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial σ K).algebraMap_comp
  have hcard := hB.lift_cardinalMk_eq hC
  have he : n = Nat.card σ := by simpa using hcard
  obtain ⟨m, hm, _⟩ := (⊥ : Ideal S).exists_le_maximal bot_ne_top
  exact (dimension_of_normalization m n g hinj hint).2.trans (congrArg _ he)

/-- The dimension requirement in the local height argument for (9.1) holds at
every closed point of the graph chart times the parameter line. -/
theorem chart_deformation_height {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0)
    (m : Ideal (Polynomial (graphChartAlgHom Y k).range)) [m.IsMaximal] :
    Ideal.height (R := Polynomial (graphChartAlgHom Y k).range) m = (Nat.card σ : ℕ∞) + 1 := by
  have : Algebra.FiniteType K (graphChartAlgHom Y k).range :=
    .of_surjective (graphChartAlgHom Y k).rangeRestrict (graphChartAlgHom Y k).rangeRestrict_surjective
  have : IsNoetherianRing (graphChartAlgHom Y k).range := Algebra.FiniteType.isNoetherianRing K _
  have : Algebra.FiniteType K (Polynomial (graphChartAlgHom Y k).range) :=
    Algebra.FiniteType.trans (S := (graphChartAlgHom Y k).range) inferInstance inferInstance
  have h := affineDomain_point_height (K := K) (A := Polynomial (graphChartAlgHom Y k).range) m
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, chart_dimension Y k hk] at h
  exact_mod_cast h

/-- Coordinate ring of a prime component of an affine scheme. -/
abbrev ComponentRing {A : Type*} [CommRing A] (P : Ideal A) := A ⧸ P

/-- The deformed slices have a horizontal affine curve through the retained
isolated point on the actual graph chart. -/
theorem exists_chart_curve {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0)
    (eqns : Finset (Polynomial (graphChartAlgHom Y k).range)) (count : eqns.card ≤ Nat.card σ)
    (m : Ideal (Polynomial (graphChartAlgHom Y k).range)) [m.IsMaximal]
    (isolated : m ∈ (Ideal.span (eqns : Set _) ⊔ Ideal.span {Polynomial.X}).minimalPrimes) :
    ∃ (P : Ideal (Polynomial (graphChartAlgHom Y k).range)),
      P ∈ (Ideal.span (eqns : Set _)).minimalPrimes ∧ P < m ∧
      ringKrullDim (ComponentRing (A := Polynomial (graphChartAlgHom Y k).range) P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk (R := Polynomial (graphChartAlgHom Y k).range) P Polynomial.X)) := by
  have : Algebra.FiniteType K (graphChartAlgHom Y k).range := .of_surjective
    (graphChartAlgHom Y k).rangeRestrict (graphChartAlgHom Y k).rangeRestrict_surjective
  have : Algebra.FiniteType K (Polynomial (graphChartAlgHom Y k).range) :=
    Algebra.FiniteType.trans (S := (graphChartAlgHom Y k).range) inferInstance inferInstance
  apply exists_affine_curve (K := K) (A := Polynomial (graphChartAlgHom Y k).range)
    eqns Polynomial.X m isolated
  rw [chart_deformation_height Y k hk]
  exact_mod_cast (Nat.lt_succ_of_le count)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchGraphBadLocus.lean
section

/-! # Exceptional hypersurfaces for the projective graph chart

Use the manuscript's chart of the graph itself as the source. The defining polynomial
identity remains valid on all points of its closed graph, including the parameter
boundary. The input to the final avoidance step is an explicit bound for the exceptional
function and the chosen map on that graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K : Type*} [Field K] {m d e : ℕ}

/-- Coordinate values in the generic field of a standard projective chart. -/
noncomputable def graphValues (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → ParameterField (Fin m) K :=
  Sum.elim (fun j => homogeneousParameters (Fin m) K j / homogeneousParameters (Fin m) K k)
    (fun i => genericTable Y (X i))

/-- Generic affine input coordinates of the polynomial table. -/
noncomputable def affineParameter (m : ℕ) (K : Type*) [Field K] (j : Fin m) :
    ParameterField (Fin m) K := algebraMap _ _ (X j : MvPolynomial (Fin m) K)

/-- Evaluation at the generic parameters is the fraction-field inclusion. -/
theorem eval_affineParameter (p : MvPolynomial (Fin m) K) :
    aeval (affineParameter m K) p = algebraMap _ (ParameterField (Fin m) K) p := by
  let inc := IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have h : aeval (affineParameter m K) = inc := by ext j; simp [inc, affineParameter]
  exact AlgHom.congr_fun h p

/-- In a graph chart all ratios and outputs have one denominator of degree at most one
and numerators of degree at most one more than the table degree. -/
theorem graphValues_rational (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) :
    ∃ (den : MvPolynomial (Fin m) K) (num : Option (Fin m) ⊕ I → MvPolynomial (Fin m) K),
      aeval (affineParameter m K) den ≠ 0 ∧ den.totalDegree ≤ 1 ∧
      (∀ j, (num j).totalDegree ≤ d+1) ∧ ∀ j,
      graphValues Y k j * aeval (affineParameter m K) den = aeval (affineParameter m K) (num j) := by
  let u : Option (Fin m) → MvPolynomial (Fin m) K := fun j => j.elim 1 X
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hu (j) : inc (u j) = homogeneousParameters (Fin m) K j := by
    cases j <;> simp [inc, u, homogeneousParameters]
  have hn (j) : inc (u j) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases j <;> simp [u]
  have hd (j) : (u j).totalDegree ≤ 1 := by cases j <;> simp [u]
  refine ⟨u k, Sum.elim u (fun i => Y i * u k), by rw [eval_affineParameter]; exact hn k, hd k, ?_, ?_⟩
  · rintro (j | i)
    · exact (hd j).trans (by omega)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) (hd k))
  · rintro (j | i)
    · simp only [eval_affineParameter, Sum.elim_inl, graphValues]
      change _ / _ * inc (u k) = inc (u j)
      rw [← hu, ← hu, div_mul_cancel₀ _ (hn k)]
    · simp only [eval_affineParameter, Sum.elim_inr, graphValues, genericTable, RingHom.comp_apply,
        eval₂Hom_X', map_mul]

/-- An explicit bounded target equation avoids the image of the zero locus of `δ`
on the entire graph chart. It suffices to check `δ` at the generic chart parameters. -/
theorem graphChart_bad_locus [Infinite K] (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (δ : MvPolynomial (Option (Fin m) ⊕ I) K)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (hδ : graphChartMap Y k δ ≠ 0)
    (hδd : δ.totalDegree ≤ e) (hψd : ∀ j, (ψ j).totalDegree ≤ e) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ perronSimplexBound (m+1) (e*(d+1)+1) ∧
      ∃ q : MvPolynomial (Option (Fin m) ⊕ I) K, graphChartMap Y k (aeval ψ f - δ*q) = 0 := by
  have eq (p : MvPolynomial (Option (Fin m) ⊕ I) K) :
      aeval (graphValues Y k) p = graphChartMap Y k p := by rw [← graphChartAlgHom_toRingHom]; rfl
  obtain ⟨den, num, hd, hdd, hn, hg⟩ := graphValues_rational Y k hY
  obtain ⟨f, hf, hfd, q, he⟩ := rational_chart_bad_locus (affineParameter m K) (graphValues Y k)
    den num hd (hdd.trans (by omega)) hn hg δ ψ (eq δ ▸ hδ) hδd hψd
  exact ⟨f, hf, hfd, q, (eq _) ▸ he⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchBitSum.lean
section

/-! # Lemma 2.3's weighted contraction over the actual guessed record bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords
open scoped Classical

variable {m g n r : ℕ}

/-- The bit-guess domain for `r` fixed-size blocks, before imposing any range, child,
or leaf constraints. -/
abbrev Guess (m g n r : ℕ) (d : Fin n) :=
  Fin r → Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool

/-- All the range, structure, and leaf conditions at once. -/
def Accepted (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) (bs : Guess m g n r d) : Prop :=
  ∀ i, CheckedBits d h (x i) (bs i)

/-- Count uses of one parameter by comparing its canonical record bits with the guessed
record at every slot. Sorting the same keys and counting each run yields this count. -/
noncomputable def uses (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) : ℕ :=
  ∑ i, (List.ofFn (bs i)).count (packBits t)

private theorem count_packed (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n))
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    (rs.map packBits).count (packBits t) = (rs.map (fun z => Finsupp.single z (1 : ℕ))).sum t := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
      List.count_cons, beq_iff_eq, packBits_injective.eq_iff]
    omega

/-- The count obtained from the raw record bits agrees with the grammar's occurrence
histogram for every tuple of accepted parses. -/
theorem uses_treeBits (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice (Fin g) d (x i)) (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d (fun i => treeBits d h (p i).1) t = counts d h x p t := by
  rw [uses, counts, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofFn_treeBits, count_packed, encode_histogram]

/-- A guessed batch is weighted by at most one unary polynomial factor for every
parameter and bit position in its total occurrence count. -/
noncomputable def bitWeight (d : Fin n) (bs : Guess m g n r d) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r*(2*d.val+1)+1)),
    if (uses d bs t).testBit j.val then X t ^ (2^j.val) else 1

/-- Contracting all raw record bits, rejecting malformed guesses and applying the unary
count-bit factors, gives exactly the product of the queried coefficients over the integers. -/
theorem product_eq_bit_sum (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
  let e : (∀ i, ParseChoice (Fin g) d (x i)) ≃ {bs // Accepted d h x bs} :=
    (Equiv.piCongrRight fun i => queryBitsEquiv d h (x i)).trans Equiv.subtypePiEquivPi.symm
  rw [product_eq_binary_weights]
  calc
    _ = ∑ p, bitWeight d (e p).val := by
      refine Finset.sum_congr rfl fun p _ => ?_
      change _ = bitWeight d (fun i => treeBits d h (p i).1)
      simp only [bitWeight, uses_treeBits d h x p]
    _ = ∑ bs : {bs // Accepted d h x bs}, bitWeight d bs.val :=
      e.sum_comp (fun bs => bitWeight d bs.val)
    _ = ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      simp

end ParseBatch

end BorderVNP
end Computability
end OAI

end
