-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ParseBatchBitSum
import OAI.Computability.BorderVNP.TeamSiteTimedSupply
import OAI.Computability.BorderVNP.ParseBooleanPhysical
import OAI.Computability.BorderVNP.TeamSiteEndpointHalt
import OAI.Computability.BorderVNP.TeamSiteSupplyBank
import OAI.Computability.BorderVNP.RoutingISACallInversion
import OAI.Computability.BorderVNP.TeamSiteSupply
import OAI.Computability.BorderVNP.TeamSiteSupplyGuard

-- OAI/Computability/BorderVNP/FiniteProcessorLoopClose.lean
section

/-! # The field product at the physical halt or handoff of a charged chunk -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamSiteEvents SupplyRun TeamPrivateFragment
open BurstRAM (Word)
open RAMSerialization (WordRecord)
open TeamRAM (Event)

variable {Q Γ : Type} {p r k a m g w H : ℕ} {F : Type*} [Field F] [Fintype F] {hw : 2 ≤ w+1}

/-- A complete guarded chunk carries its field product into the physical close or
handoff, on the actual chronological record bank and with its original clock. -/
theorem close_complete (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es last fin) (live : Option (Fin p)) (closed : Closed P pub last fin live)
    (sg : Option Bool) (acc : F) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (work : Work.Ready hw H rs base) (space : rs.length+2*c.block.val ≤ 4*H) :
    let endAcc := acc*foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es
    ∃ n b, n ≤ Work.chunkBudget w m g fuel es+Work.closeBudget w ∧
      StackRuns (replay (loopCode P lib weights)) n
        ((.clock sg (.enter s.pc),Fintype.equivFin F acc),chunkBits es++suffix) base
        ((.close (chunkSign sg es) live,Fintype.equivFin F endAcc),suffix) b ∧
      Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last := by
  intro endAcc
  obtain ⟨n,b,hn,path,ready,hclock,_⟩ := chunk_run P lib fuel weights pub chunk sg acc rs base suffix safe clock work space
  obtain ⟨t,ht,guard⟩ := clock_run P lib weights (chunkSign sg es) endAcc pub last fin.block fin.global fin.elapsed fin.cap
    (chunk.clock safe).2.2.1 b hclock suffix
  change StackRuns (replay (loopCode P lib weights)) _ _ _
    ((.clock (chunkSign sg es) (.exit (exit P pub last fin)),Fintype.equivFin F endAcc),suffix)
    (installStacks Port.clock b (outputBank P pub last fin)) at guard
  have noCall : ∀ o, exit P pub last fin ≠ .callback o := by
    rcases closed with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [h]
  rw [noncallback_bank P pub last fin noCall,installStacks_eq (fun _ _ he => Port.clock.inj he) b _ (congrFun hclock)] at guard
  have finalStep : StackRuns (replay (loopCode P lib weights)) 1
      ((.clock (chunkSign sg es) (.exit (exit P pub last fin)),Fintype.equivFin F endAcc),suffix) b
      ((.close (chunkSign sg es) live,Fintype.equivFin F endAcc),suffix) b := by
    rcases closed with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rw [h] <;> apply StackRuns.cons _ (StackRuns.nil ..) <;>
      exact .goto (by simp [replay,loopCode,FieldStack.productCode,Loop.code,loopFactor,StackOp.rename])
  exact ⟨_,_,by unfold Work.closeBudget; omega,(path.trans guard).trans finalStep,ready,hclock⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorEndpoint.lean
section

/-! # Field-augmented endpoint decoder, live loop and sender -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamSite.Endpoint TeamPrivateFragment TeamLocalClock TeamTapeHandoff
open BurstRAM (Word)
open RAMTape.PublicExprMachine
open private rename_acc from OAI.Computability.BorderVNP.BranchIncidenceCount

variable {Q Γ : Type} {p r k a m g w : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Only the instruction loop can contribute an endpoint field factor. -/
noncomputable def endpointFactor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) : Endpoint.Label P Q m g → F
  | .loop _ q => loopFactor lib weights q
  | _ => 1

/-- Actual finite-control endpoint with its accumulator. -/
noncomputable def endpointCode (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a) :=
  FieldStack.productCode (Endpoint.code P lib) (endpointFactor lib weights)

private def closing {P : TeamOpcode.Program p r k a} : Endpoint.Label P Q m g → Prop
  | .loop _ (.close ..) | .finish .. | .done .. | .invalid => True
  | _ => False

private theorem closing_next (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Endpoint.Label P Q m g) (hq : closing q) : FieldStack.AllNext closing (Endpoint.code P lib q) := by
  cases q with
  | startup _ _ => exact hq.elim
  | loop last q => cases q <;> first | exact hq.elim | trivial
  | finish sg q =>
    cases q <;> first
      | exact FieldStack.allNext_rename _ _ _ _ (fun _ => trivial)
      | (rename_i ok; cases ok <;> trivial)
  | done _ | invalid => trivial

omit [Fintype F] in
private theorem closing_neutral (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (q : Endpoint.Label P Q m g) (h : closing q) : endpointFactor lib weights q = 1 := by
  cases q with
  | loop last q => cases q <;> first | rfl | exact h.elim
  | _ => rfl

/-- All physical sender and closing rows preserve the field element. -/
theorem close_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (acc : F) {last sg live bits s q tail out n}
    (h : StackRuns (replay (Endpoint.code P lib)) n (.loop last (.close sg live),bits) s (q,tail) out) :
    StackRuns (replay (endpointCode P lib weights)) n ((.loop last (.close sg live),Fintype.equivFin F acc),bits) s
      ((q,Fintype.equivFin F acc),tail) out :=
  FieldStack.neutral_forward _ _ closing acc (closing_neutral P lib weights) (closing_next P lib) h trivial

/-- The physically checked predecessor frame is decoded on the original stacks,
and the field control enters its chosen next phase at the same time. -/
theorem predecessor_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit cap : Word w) (suffix bits : List Bool) (base : Stacks (Endpoint.Port r k (m*g)))
    (ready : base ∘ Endpoint.startup = Startup.input pub H limit cap (f.bits++suffix)) :
    ∃ t ≤ Startup.budget r w+1, StackRuns (replay (endpointCode P lib weights)) t
      ((.startup last (Startup.entry p r),Fintype.equivFin F acc),bits) base
      ((afterStartup last (Startup.result p f limit),Fintype.equivFin F acc),bits)
      (installStacks Endpoint.startup base (Startup.decoded pub f H (Startup.remaining p f limit) cap suffix)) := by
  obtain ⟨t,ht,hr⟩ := Startup.run p fits pub f H limit cap suffix
  let label := fun z => (Endpoint.Label.startup (P := P) (Q := Q) (m := m) (g := g) last z,Fintype.equivFin F acc)
  have lift := hr.lift Endpoint.startup startup_injective label base (target := endpointCode P lib weights) (by
    intro z hz
    have eq : Endpoint.code P lib (.startup last z) = (Startup.code p r k z).rename Endpoint.startup (.startup last) := by
      cases z with
      | done b => cases b <;> contradiction
      | _ => rfl
    simp only [endpointCode,FieldStack.productCode,label,endpointFactor,Equiv.symm_apply_apply,mul_one,eq,rename_acc])
  rw [installStacks_eq startup_injective base _ (congrFun ready)] at lift
  let b := installStacks Endpoint.startup base (Startup.decoded pub f H (Startup.remaining p f limit) cap suffix)
  have step : StackRuns (endpointCode P lib weights) 1 (label (.done (Startup.result p f limit))) b
      (afterStartup last (Startup.result p f limit),Fintype.equivFin F acc) b := by
    apply StackRuns.cons _ (StackRuns.nil ..)
    exact .goto (by simp [endpointCode,FieldStack.productCode,Endpoint.code,label,endpointFactor,StackOp.rename])
  exact ⟨_,by omega,replay_segment (lift.trans step) bits⟩

/-- Install an entire weighted loop run in the physical endpoint, preserving both
accumulators, every choice bit and all non-loop stacks. -/
theorem loop_segment (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (last : Bool) {t q acc bits s q' v rest out}
    (hr : StackRuns (replay (loopCode P lib weights)) t ((q,acc),bits) s ((q',v),rest) out)
    (base : Stacks (Endpoint.Port r k (m*g))) (ready : base ∘ Endpoint.Port.site = s) :
    StackRuns (replay (endpointCode P lib weights)) t ((.loop last q,acc),bits) base
      ((.loop last q',v),rest) (installStacks Endpoint.Port.site base out) := by
  let label := fun z : FieldStack.ProductState (Loop.Label P Q m g) F => (Endpoint.Label.loop last z.1,z.2)
  have r := TeamLink.replay_lift hr (endpointCode P lib weights) Endpoint.Port.site (fun _ _ he => Endpoint.Port.site.inj he)
    label base (by
    rintro ⟨z,i⟩ hz
    have eq : Endpoint.code P lib (.loop last z) = (Loop.code P lib z).rename Endpoint.Port.site (.loop last) := by
      cases z <;> first | rfl | simp [loopCode,FieldStack.productCode,Loop.code,StackOp.returns] at hz
    simp only [label,endpointCode,loopCode,FieldStack.productCode,endpointFactor,eq]
    cases Loop.code P lib z <;> rfl)
  rwa [installStacks_eq (fun _ _ he => Endpoint.Port.site.inj he) base s (congrFun ready)] at r

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorEndpointLive.lean
section

/-! # End-to-end field endpoint replay on a live incoming frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamSite TeamSite.Endpoint
open TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g : ℕ} {Q Γ : Type} {F : Type*} [Field F] [Fintype F]

/-- An actual field-weighted loop replay on the just-decoded live bank gives an end-to-end
physical endpoint execution on the original incoming and outgoing streams. Its terminal
sign includes the outgoing frame test and its complete record-emission bank is exposed
to the sorter. -/
theorem live_block (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc accOut : F) (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start z : TeamOpcode.State w p r)
    (H limit elapsed max block' left' elapsed' : Word w) (safe : elapsed ≤ limit)
    (suffix script rest stamp : List Bool) (base : Stacks (Endpoint.Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (payload : base .payload = []) (steps : ℕ) (sg : Option Bool) (live : Option (Fin p))
    (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (loopCode P lib weights)) steps
      ((.clock (some false) (.enter start.pc),Fintype.equivFin F acc), script)
      (installStacks TeamSite.Port.clock (base ∘ Endpoint.Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max))
      ((.close sg live,Fintype.equivFin F accOut), rest) final)
    (finalClock : ∀ i, final (.clock i) = banks pub z.logged (chargeRegisters block' left' elapsed' 0) max stamp i) :
    ∃ t ≤ Startup.budget r w + 1 + steps + (7*r+40)*(w+1), ∃ out,
      StackRuns (replay (endpointCode P lib weights)) t ((.startup last (Startup.entry p r),Fintype.equivFin F acc),script) base
        ((finishLabel sg (valid (closeMode live) last z.reg elapsed' (base .outgoing)),Fintype.equivFin F accOut),rest) out ∧
      ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t, ht, first⟩  := FieldProcessor.predecessor_run P lib weights acc last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl,
    afterStartup, Startup.remaining, hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := FieldProcessor.loop_segment P lib weights last run mid hmid
  let endBank := installStacks Endpoint.Port.site mid final
  have aux (i : Endpoint.Port r k (m*g)) (h : ∀ u, Endpoint.Port.site u ≠ i) : endBank i = mid i :=
    installStacks_outside mid final h
  have temp : endBank .tmp = [] := (aux _ (fun _ => by simp)).trans
    (installStacks_at startup_injective base decoded Startup.Port.tmp)
  have stream : endBank .outgoing = base .outgoing := (aux _ (fun _ => by simp)).trans
    (installStacks_outside base decoded (fun u => by cases u <;> simp [startup]))
  have empty : endBank .payload = [] := (aux _ (fun _ => by simp)).trans
    ((installStacks_outside base decoded (fun u => by cases u <;> simp [startup])).trans payload)
  have site (i : TeamSite.Port r k (m*g)) : endBank (.site i) = final i :=
    installStacks_at (fun _ _ h => Endpoint.Port.site.inj h) mid final i
  obtain ⟨time, hb, out, endRun, preserve⟩ := close_run P lib sg live last pub z.logged block' left'
    elapsed' max stamp rest endBank (fun i => (site (.clock i)).trans (finalClock i)) empty temp
  rw [stream] at endRun
  exact ⟨t+steps+time, by omega, out, (first.trans body).trans (close_lift P lib weights accOut endRun), fun i => (preserve i).trans (site i)⟩

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorRow.lean
section

/-! # Exact physical replay of a processor row

A row starts at the raw input. Its fixed prefix has run to the frame decoder, its
initializer has produced the specified word records, and its local sorter sees the
two streams cut from that input. Every RAM replay that reaches a tested outgoing
frame then has a complete physical terminal witness, including legitimate zero
weights and arbitrary proposed successor and sorting messages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeSorting TeamTapeHandoff
open scoped Classical

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}

/-- The prepared row, together with its actual deterministic execution from the raw input.
The input layout construction supplies these data and proofs for every interior assignment. -/
structure Context (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (n d e w : ℕ) where
  /-- The complete physical processor input, including its own program prefix. -/
  raw : List Bool
  /-- All physical stacks after the deterministic prefix. -/
  base : Stacks (Layout.Port r k (m*g))
  /-- Whether this processor must check the final halt. -/
  last : Bool
  /-- Exact source-stack steps spent before decoding the incoming frame. -/
  preludeTicks : ℕ
  prelude : StackRuns (code P lib) preludeTicks start (StackCompiler.labeledInput input raw) (beginBlock last) base
  /-- Public operands of the fixed RAM template. -/
  pub : Fin k → Word w
  /-- The logical tick allocation for this block. -/
  block : Word w
  /-- The global tick limit for the whole team. -/
  limit : Word w
  /-- The maximum length of a private read. -/
  cap : Word w
  /-- The typed incoming register frame supplied by the predecessor or first literal. -/
  frame : Frame w r
  startup : base ∘ endpoint ∘ Endpoint.startup = TeamLocalClock.Startup.input pub block limit cap frame.bits
  payload : base .payload = []
  /-- The actual assignment to physical sorting and boundary wires. -/
  fields : Fields d e (w+1)
  /-- The real virtual-sorter block owned by the processor. -/
  primary : Word d
  /-- The optional padding block checked by the same physical processor. -/
  secondary : Option (Word d)
  distinct : ∀ u, secondary = some u → u ≠ primary
  /-- Time-zero records emitted from this processor’s own initialized memory segment. -/
  initial : List (WordRecord (w+1))
  hw₂ : 2 ≤ w+1
  capacity : 2^d*2^e < 2^(w+1)
  hd : d ≤ n
  hw : w+1 ≤ n
  hB : 2^e ≤ n
  hL : TeamTapeInputRoute.comparisonSize d e (w+1) ≤ n
  work : Work.Ready hw₂ (2^e) initial (base ∘ site)
  space : initial.length+2*block.val ≤ 4*(2^e)
  fits : p ≤ 2^w
  route : RouteReady n fields primary secondary base

variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Word records for the real sorting lane of this row. -/
def Context.slots (es : List (TeamRAM.Event w)) :=
  X.initial ++ chunkSlots (X.frame.elapsed.val+1) es

/-- Virtual padding owners have empty rows. Only the primary lane consumes the records
of this RAM block. -/
def Context.rows (es : List (TeamRAM.Event w)) (v : Word d) : List (WordRecord (w+1)) :=
  if v = X.primary then X.slots es else []

@[simp] theorem Context.rows_primary (es : List (TeamRAM.Event w)) : X.rows es X.primary = X.slots es := by
  simp [Context.rows]

/-- All physical comparisons and boundary checks on the owner's occupied lanes. -/
def Context.sorted (es : List (TeamRAM.Event w)) : Prop :=
  TeamTapeInputRoute.Verify.ownerValid X.hw₂ X.capacity X.fields (rowInput e (X.rows es)) X.primary X.secondary

/-- Required final halt, or exact equality of all proposed bits of the successor. -/
def Context.guard (output : Frame w r) : Bool :=
  if X.last then output.halted else decide (output.bits=X.base .outgoing)

/-- A concrete whole-processor time envelope using this prefix's actual elapsed time. -/
def Context.cost (body : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  X.preludeTicks + Budget.endpoint r w body + Budget.close w (2^e) (X.slots es).length + Budget.sort n d e w

/-- A physically checked terminal carries the original sorter accept bit even when
the coefficient machine assigns that path weight zero. -/
def Checked (q : Label P Q m g) (sg : Option Bool) : Prop :=
  ∃ z, q = .sort sg (some z) ∧ TeamTapeInputRoute.Verify.processor.body.code z = .halt true

/-- Complete replay from the sole input stack, with its physical and unmasked terminal
outcomes. The recorded finite bit list is exactly the consumed choice prefix. -/
def Context.Model (bits : List Bool) (sg : Option Bool) (pass : Prop) (clock : ℕ) : Prop :=
  ∃ t < clock, ∃ q out b, StackRuns (replay (code P lib)) t (start,bits)
    (StackCompiler.labeledInput input X.raw) (q,[]) out ∧ code P lib q = .halt b ∧
    (b = true ↔ pass ∧ sg.isSome = true) ∧
    (∀ z, Checked q z ↔ pass ∧ z = sg) ∧ (b = true → negative q = sg.getD false)

/-- A full endpoint replay is extended through the real physical record close and sorter.
Incorrect successor bits reject before sorting. Valid zero-weight endpoints still undergo
the complete memory validation and retain its verdict in their terminal label. -/
theorem Context.finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Stacks (Endpoint.Port r k (m*g))}
    (bound : ticks ≤ TeamLocalClock.Startup.budget r w+1+body+(7*r+45)*(w+1))
    (ep : StackRuns (replay (Endpoint.code P lib)) ticks (.startup X.last (TeamLocalClock.Startup.entry p r),chunkBits es)
      (X.base ∘ endpoint) (Endpoint.finishLabel sg ok,[]) out)
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es)
      (out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer)) :
    X.Model (chunkBits es) sg (ok=true ∧ X.sorted es) (X.cost body es) := by
  let full := installStacks endpoint X.base out
  have pre := replay_segment X.prelude (chunkBits es)
  have mid := endpoint_replay P lib ep X.base rfl
  have whole := pre.trans mid
  have budget : X.preludeTicks + ticks + 1 ≤ X.preludeTicks + Budget.endpoint r w body := by
    unfold Budget.endpoint; omega
  cases ok with
  | false =>
    refine ⟨_, ?_, _,_,false,whole,rfl,by simp,?_,by simp⟩
    · have hpos : 0 < Budget.sort n d e w := by unfold Budget.sort; omega
      unfold Context.cost; omega
    · intro z; simp [Checked,Endpoint.finishLabel]
  | true =>
    have eq (i : RecordBuffer.Port) :
        full (buffer i) = out (.site (probe (.buffer i))) := installStacks_at endpoint_injective X.base out (.site (probe (.buffer i)))
    have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.rows es X.primary) (full ∘ buffer) := by
      rw [X.rows_primary]
      have hv : full ∘ buffer = out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer := funext eq
      rw [hv]; exact buffered
    obtain ⟨t,ht,q,b,srt,finishRun,sortRow,check,row⟩ := closeSort_replay P lib sg n X.hw₂ X.capacity
      X.fields X.primary X.secondary (X.rows es) (fun u h => by simp [Context.rows,X.distinct u h])
      full (X.route.installEndpoint _) X.hd X.hw X.hB X.hL hb (Budget.sort n d e w) (by rfl)
    have fin := (whole.trans (endpoint_done P lib sg full [])).trans (finishRun [])
    refine ⟨_, ?_, _,_,_,fin,row,?_,?_,?_,⟩
    · change t < Budget.sort n d e w + Budget.close w (2^e) (X.rows es X.primary).length at ht
      rw [X.rows_primary] at ht
      unfold Context.cost; omega
    · simp only [Bool.and_eq_true_iff,true_and,Context.sorted]
      exact and_congr_left (fun _ => check)
    · intro z
      constructor
      · rintro ⟨z',e,h⟩
        have h' := Label.sort.inj e
        obtain ⟨rfl,he⟩ := h'
        obtain rfl := Option.some.inj he
        exact ⟨⟨rfl,check.mp (StackOp.halt.inj (sortRow.symm.trans h))⟩,rfl⟩
      · rintro ⟨⟨_,pass⟩,rfl⟩
        exact ⟨q,rfl,check.mpr pass ▸ sortRow⟩
    · intro _; rfl

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorRegions.lean
section

/-! # Neutral raw-input and final-sorting phases of the finite-field processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open FieldStack (AllNext allNext_rename)
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

private theorem allNext_map {K L S T : Type} (op : StackOp K S) (ports : K → L) (labels : S → T) (A : T → Prop) :
    AllNext A (op.rename ports labels) ↔ AllNext (A ∘ labels) op := by cases op <;> rfl

private def startupRegion {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.startup ..) => True
  | .block _ | .close .. | .sort .. | .reject => False
  | _ => True

private theorem startup_closed (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Processor.Label P Q m g) (h : ¬ startupRegion q) :
    AllNext (fun z => ¬startupRegion z) (Processor.code P lib q) := by
  cases q with
  | block q =>
    cases q with
    | startup _ _ => exact (h trivial).elim
    | loop last q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => id)
        | exact id
    | finish sg q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => id)
        | (rename_i ok; cases ok <;> exact id)
    | done _ => exact id
    | invalid => trivial
  | close _ _ => apply allNext_rename; intro z; cases z <;> exact id
  | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => id)
  | reject => trivial
  | _ => exact (h trivial).elim

/-- The raw-input prelude cannot visit a private call before reaching the
startup decoder. Its original concrete run has the very same accumulator. -/
theorem prelude_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) {last s out n}
    (h : StackRuns (Processor.code P lib) n Processor.start s (Processor.beginBlock last) out) (bits : List Bool) :
    StackRuns (replay (code P lib weights)) n ((Processor.start,Fintype.equivFin F acc),bits) s
      ((Processor.beginBlock last,Fintype.equivFin F acc),bits) out := by
  apply FieldStack.neutral_backward _ _ startupRegion acc _ (startup_closed P lib) (replay_segment h bits) trivial
  intro q hq
  cases q with
  | block q => cases q <;> first | rfl | exact hq.elim
  | _ => rfl

private def sortRegion {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.done _) | .close .. | .sort .. | .reject => True
  | _ => False

/-- Once the endpoint has returned, the complete physical record closure and both
sorting lanes keep their actual elapsed time, checks and field element. -/
theorem sorter_lift (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (acc : F) {sg s q out bits rest n}
    (h : StackRuns (replay (Processor.code P lib)) n (.block (.done sg),bits) s (q,rest) out) :
    StackRuns (replay (code P lib weights)) n ((.block (.done sg),Fintype.equivFin F acc),bits) s
      ((q,Fintype.equivFin F acc),rest) out := by
  apply FieldStack.neutral_forward _ _ sortRegion acc _ _ h trivial
  · intro z hz
    cases z with
    | block z => cases z <;> first | rfl | exact hz.elim
    | _ => rfl
  · intro z hz
    cases z with
    | block z => cases z <;> first | exact hz.elim | trivial
    | close _ _ => apply allNext_rename; intro b; cases b <;> trivial
    | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => trivial)
    | reject => trivial
    | _ => exact hz.elim

/-- Install the field-weighted endpoint at the real frame and site ports, preserving
the field product through its physical ingress and egress. -/
theorem endpoint_replay (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    {t q acc bits localBank q' acc' rest out}
    (h : StackRuns (replay (endpointCode P lib weights)) t ((q,acc),bits) localBank ((q',acc'),rest) out)
    (s : Stacks (TeamSite.Layout.Port r k (m*g))) (ready : s ∘ Processor.endpoint = localBank) :
    StackRuns (replay (code P lib weights)) t ((.block q,acc),bits) s ((.block q',acc'),rest)
      (installStacks Processor.endpoint s out) := by
  let label := fun z : FieldStack.ProductState (Endpoint.Label P Q m g) F => (Processor.Label.block z.1,z.2)
  have lift := TeamLink.replay_lift h (code P lib weights) Processor.endpoint Processor.endpoint_injective label s (by
    rintro ⟨z,i⟩ hz
    have eq : Processor.code P lib (.block z) = (Endpoint.code P lib z).rename Processor.endpoint .block := by
      cases z <;> first | rfl | simp [endpointCode,FieldStack.productCode,Endpoint.code,StackOp.returns] at hz
    have hf : factor lib weights (Processor.Label.block z) = endpointFactor lib weights z := by
      cases z with
      | loop _ z => cases z <;> rfl
      | _ => rfl
    simp only [label,code,endpointCode,FieldStack.productCode,hf,eq]
    cases Endpoint.code P lib z <;> rfl)
  rwa [installStacks_eq Processor.endpoint_injective s localBank (congrFun ready)] at lift

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorRowHalt.lean
section

/-! # Physical processor rows after the native RAM has accepted

A canonical halted predecessor consumes no branch choices. The local clock, physical
successor comparison and occupied sort lanes are still checked on each such row. Its
initialization records are the entire row presented to the sorter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape Layout TeamTapeHandoff TeamPrivateFragment

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Exact terminal execution after a prior acceptance, including on wrong successor
bits, an excessive global tick, or malformed comparison messages. -/
theorem Context.halted_model (elapsed : Word w) (frame : X.frame = .accepted elapsed) :
    X.Model [] (some false)
      (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted [])
      (X.cost 0 []) := by
  have ready : (X.base ∘ endpoint) ∘ Endpoint.startup = TeamLocalClock.Startup.input
      X.pub X.block X.limit X.cap ((Frame.accepted elapsed : Frame w r).bits ++ []) := by
    simpa only [frame, List.append_nil, Function.comp_assoc] using X.startup
  obtain ⟨t,ht,out,ep,_,preserve⟩ := Endpoint.halted_run P lib X.last P.base.entry X.fits X.pub
    X.block X.limit elapsed X.cap [] [] (X.base ∘ endpoint) ready X.payload
  have bufferEq : out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer =
      (X.base ∘ site) ∘ probe ∘ TeamProbeEmit.Port.buffer :=
    funext fun j => preserve (probe (.buffer j))
  apply X.finish [] (some false) _ 0 (by omega) ep
  have noEvents : X.slots [] = X.initial := List.append_nil _
  rw [bufferEq,noEvents]
  exact X.work.buffer

/-- The logical endpoint relation for this branch names the single empty event list
and the propagated time. The frame guard compares the same bits as the actual tape. -/
theorem Context.halt_pass_iff (elapsed : Word w) (frame : X.frame = .accepted elapsed)
    (macros : TeamOpcode.Macros w a) :
    (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted []) ↔
      ∃ output, EndpointRow P X.pub macros X.block X.limit X.cap X.frame [] output ∧
        X.guard output = true ∧ X.sorted [] := by
  cases last : X.last <;> simp [Endpoint.haltValid,Context.guard,EndpointRow,frame,last,Frame.halted,
    and_assoc]


/-- On the actual bounded signed machine the only possible accepting leaf after a
prior halt is the empty choice word with positive sign. It occurs exactly when the
clock, successor frame, and local sorter all accept. -/
theorem Context.halted_leaf_iff (elapsed : Word w) (frame : X.frame = .accepted elapsed)
    (clock : ℕ) (fits : X.cost 0 [] ≤ clock) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ TeamContraction.Replay.leaves (code P lib) negative clock start
      (StackCompiler.labeledInput input X.raw) ↔
      bits = [] ∧ z = false ∧ Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧
        X.sorted [] := by
  rw [TeamContraction.Replay.mem_leaves_iff]
  obtain ⟨t,ht,q,out,b,run,halt,valid,_,sign⟩ := X.halted_model elapsed frame
  constructor
  · rintro ⟨t',_,q',s',other,accept,sg⟩
    have withBits := TeamSiteWitness.append_choices run bits
    simp only [List.nil_append] at withBits
    have accept' : replay (code P lib) (q',[]) = .halt true := by simp [replay,accept]
    have halt' : replay (code P lib) (q,bits) = .halt b := by simp [replay,halt]
    obtain ⟨_,same,_⟩ := TeamContraction.Replay.terminal_unique other withBits accept' halt'
    obtain ⟨rfl,empty⟩ := Prod.mk.inj same
    have yes := StackOp.halt.inj (halt.symm.trans accept)
    exact ⟨empty.symm,sg.symm.trans (sign yes),(valid.mp yes).1⟩
  · rintro ⟨rfl,rfl,pass,sorted⟩
    have yes := valid.mpr ⟨⟨pass,sorted⟩,rfl⟩
    exact ⟨t,ht.trans_le fits,q,out,run,yes ▸ halt,sign yes⟩

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorRowReadout.lean
section

/-! # Reading exact signed witnesses from a physical team processor

The physical replay reads one finite string of branch choices. Extending that
string to a supply determines the same terminal on the native row and on the
physical processor. The underlying sorter verdict also identifies valid rows
whose accumulated sign is zero and whose physical coefficient is therefore zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamPrivateFragment TeamTapeHandoff
open TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- A physically valid sorter halt at its exact consumed branch string. It retains
the sign, including zero, before the accepting bit is masked by that sign. -/
def Context.checkedRun (clock : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ t < clock, ∃ q bank, StackRuns (replay (code P lib)) t (start,bits)
    (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank ∧ Checked q sg

/-- The physical inputs certify a native event sequence with this exact spelling
and accumulated sign. Both the frame test and the memory tests are required. -/
def Context.certified (fuel : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
    X.guard out = true ∧ X.sorted es ∧ bits = chunkBits es ∧ chunkSign (some false) es = sg

/-- The unmasked sorter verdict fixes both the actual masked halt and the
reported negative bit for every physically checked terminal label. -/
theorem checked_halt {q : Label P Q m g} {sg : Option Bool} (h : Checked q sg) :
    code P lib q = .halt sg.isSome ∧ negative q = sg.getD false := by
  obtain ⟨z,rfl,row⟩ := h
  exact ⟨by simp [code,withWeight,Routine.standalone,Routine.close,row,StackOp.rename],rfl⟩

/-- The native and physical row have the same terminal and exact spelling on
any common extension of their finite choice strings. -/
private theorem compare {u : Supply} {bits bs : List Bool} {weight : Option Bool} {pass : Prop} {clock t : ℕ}
    (h : X.Model bs weight pass clock) (left : Prefix u bits) (right : Prefix u bs)
    {q bank b} (run : StackRuns (replay (code P lib)) t (start,bits)
      (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank) (halt : code P lib q = .halt b) :
    bits = bs ∧ (b = true ↔ pass ∧ weight.isSome = true) ∧
      (∀ z, Checked q z ↔ pass ∧ z = weight) ∧ (b = true → negative q = weight.getD false) := by
  obtain ⟨t',_,q',bank',b',model,terminal,accepted,checked,sign⟩ := h
  obtain ⟨spelling,_,rfl,_⟩ := TeamSiteWitness.prefix_unique u left right run model halt terminal
  obtain rfl := StackOp.halt.inj (halt.symm.trans terminal)
  exact ⟨spelling,accepted,checked,sign⟩

/-- Every choice supply follows either a genuinely rejected physical row or an exact
native event sequence whose checked frame and sort tests determine its contribution. -/
def Context.coverage (fuel : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ u : Supply,
    (∃ bs sg T, Prefix u bs ∧ X.Model bs sg False T) ∨
    (∃ es out, Prefix u (chunkBits es) ∧
      EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
      X.Model (chunkBits es) (chunkSign (some false) es)
        (X.guard out = true ∧ X.sorted es) (envelope es))

private theorem some_getD (s : Option Bool) (alive : s.isSome = true) : s = some (s.getD false) := by
  cases s <;> first | rfl | contradiction

private theorem terminal_certified {fuel : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (covers : X.coverage fuel envelope) {bits : List Bool} {t q bank b}
    (run : StackRuns (replay (code P lib)) t (start,bits) (StackCompiler.labeledInput Layout.input X.raw) (q,[]) bank)
    (halt : code P lib q = .halt b) :
    (b = true → X.certified fuel bits (some (negative q))) ∧
      (∀ sg, Checked q sg → X.certified fuel bits sg) := by
  let u := extend bits
  have hpBits : Prefix u bits := prefix_extend _
  rcases covers u with ⟨bs,weight,T,hp,model⟩ | ⟨es,out,hp,cert,model⟩
  · obtain ⟨_,accept,check,_⟩ := compare X model hpBits hp run halt
    exact ⟨fun hb => ((accept.mp hb).1).elim,fun sg h => (((check sg).mp h).1).elim⟩
  · obtain ⟨eq,accept,check,sign⟩ := compare X model hpBits hp run halt
    constructor
    · intro hb
      obtain ⟨⟨guard,sorted⟩,alive⟩ := accept.mp hb
      refine ⟨es,out,cert,guard,sorted,eq,?_⟩
      rw [sign hb]
      exact some_getD _ alive
    · intro sg h
      obtain ⟨⟨guard,sorted⟩,hs⟩ := (check sg).mp h
      exact ⟨es,out,cert,guard,sorted,eq,hs.symm⟩

/-- Every native endpoint replays on the same input within its event-specific
cost. The finite branch string and native signed weight are preserved. -/
def Context.forwardModels (fuel : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (envelope es)

/-- A uniform processor clock covers every proposed endpoint's measured cost. -/
def Context.coversClock (fuel T : ℕ) (envelope : List (TeamRAM.Event w) → ℕ) : Prop :=
  ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out → envelope es ≤ T

/-- The unmasked terminal dictionary contains exactly the certified native rows,
including valid paths of zero weight. -/
theorem Context.checked_iff_of_models {fuel clock : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (forward : X.forwardModels fuel envelope) (covers : X.coverage fuel envelope)
    (time : X.coversClock fuel clock envelope) (bits : List Bool) (sg : Option Bool) :
    X.checkedRun clock bits sg ↔ X.certified fuel bits sg := by
  constructor
  · rintro ⟨t,_,q,b,run,hq⟩
    exact (terminal_certified X covers run (checked_halt hq).1).2 sg hq
  · rintro ⟨es,out,cert,frame,sort,rfl,rfl⟩
    obtain ⟨t,ht,q,b,_,run,_,_,check,_⟩ := forward es out cert
    exact ⟨t,ht.trans_le (time es out cert),q,b,run,(check _).mpr ⟨⟨frame,sort⟩,rfl⟩⟩

/-- An actual accepting leaf has the certified event spelling and its exact
positive or negative sign. The proof compares the terminal of the full physical
processor with the native row on an extension of that same choice string. -/
theorem Context.leaf_iff_of_models {fuel clock : ℕ} {envelope : List (TeamRAM.Event w) → ℕ}
    (forward : X.forwardModels fuel envelope) (covers : X.coverage fuel envelope)
    (time : X.coversClock fuel clock envelope) (bits : List Bool) (z : Bool) :
    (bits,z) ∈ leaves (code P lib) negative clock start (StackCompiler.labeledInput Layout.input X.raw) ↔
      X.certified fuel bits (some z) := by
  rw [mem_leaves_iff]
  constructor
  · rintro ⟨t,_,q,b,run,halt,sg⟩
    exact sg ▸ (terminal_certified X covers run halt).1 rfl
  · rintro ⟨es,out,cert,frame,sort,rfl,hs⟩
    obtain ⟨t,ht,q,b,ok,run,halt,valid,_,sign⟩ := forward es out cert
    have yes := valid.mpr ⟨⟨frame,sort⟩,hs ▸ rfl⟩
    exact ⟨t,ht.trans_le (time es out cert),q,b,run,yes ▸ halt,(sign yes).trans (by rw [hs]; rfl)⟩

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorRowLive.lean
section

/-! # From a guarded live RAM row to a complete physical processor replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Clock window after successful reception of a live predecessor. -/
abbrev Context.window (elapsed : Word w) := blockWindow X.block X.limit elapsed X.cap

/-- Canonical actual register/clock installation inside the full endpoint's work bank. -/
noncomputable def Context.loopBank (s : TeamOpcode.State w p r) (elapsed : Word w) :=
  installStacks TeamSite.Port.clock (X.base ∘ site) ((X.window elapsed).bank X.pub s)

theorem Context.windowSafe (elapsed : Word w) (ok : elapsed ≤ X.limit) : (X.window elapsed).Safe := by
  unfold Window.Safe
  rw [← blockWindow_total X.block X.limit elapsed X.cap ok]
  exact X.limit.isLt

/-- Actual starting RAM clock bank at the beginning of the live row. -/
theorem Context.loopBank_clock (s : TeamOpcode.State w p r) (elapsed : Word w) :
    X.loopBank s elapsed ∘ TeamSite.Port.clock = (X.window elapsed).bank X.pub s :=
  funext fun i => installStacks_at (fun _ _ he => TeamSite.Port.clock.inj he) _ _ i

/-- Initialized chronological records and all private scratch survive the startup decoder. -/
theorem Context.loopBank_work (s : TeamOpcode.State w p r) (elapsed : Word w) :
    Work.Ready X.hw₂ (2^e) X.initial (X.loopBank s elapsed) := X.work.installClock _

/-- The physical ending-frame test on a live block is exactly the row's transmitted
candidate (or the final halt test). -/
theorem Context.guard_frame (live : Option (Fin p)) (regs : Fin r → Word w) (elapsed : Word w) :
    X.guard (Finish.frame (Endpoint.closeMode live) regs elapsed) =
      Endpoint.valid (Endpoint.closeMode live) X.last regs elapsed (X.base .outgoing) := by
  cases hl : X.last <;> cases live <;> simp [Context.guard,Endpoint.valid,hl,Endpoint.closeMode,Finish.frame,Finish.Mode.halted,Frame.halted]

/-- Time envelope of one complete physical instruction loop, including its terminal fetch. -/
abbrev nativeCost (w m g fuel : ℕ) (es : List (TeamRAM.Event w)) :=
  Work.chunkBudget w m g fuel es + Work.closeBudget w

/-- An exact guarded native chunk gives a true physical terminal. Its transmitted frame
and memory sorting tests determine whether that terminal validates the chunk. -/
theorem Context.live_model (fuel : ℕ) (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (inputFrame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (macros lib fuel)) s (X.window elapsed) es z fin)
    (closed : Closed P X.pub z fin live) :
    X.Model (chunkBits es) (chunkSign (some false) es)
      (X.guard (Finish.frame (Endpoint.closeMode live) z.reg fin.elapsed) = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  let sg := chunkSign (some false) es
  let decoded := X.loopBank s elapsed
  have sc := X.windowSafe elapsed safe
  obtain ⟨t,b,ht,run,wr,cr⟩ := close_complete P X.pub lib fuel chunk live closed (some false) X.initial
    decoded [] sc (X.loopBank_clock ..) (X.loopBank_work ..) X.space
  rw [List.append_nil] at run
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  have view := X.startup
  rw [inputFrame] at view
  obtain ⟨tt,htt,out,hfull,hsites⟩ := Endpoint.live_block P lib X.last X.fits X.pub s z X.block X.limit
    elapsed X.cap fin.block fin.global fin.elapsed safe [] (chunkBits es) [] [] (X.base ∘ endpoint)
    (by simpa only [List.append_nil,Function.comp_assoc] using view) X.payload t sg live b run (fun i => by
      rw [← fc]; exact congrFun cr i)
  have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer) := by
    have same : out ∘ Endpoint.Port.site ∘ probe ∘ TeamProbeEmit.Port.buffer = b ∘ probe ∘ TeamProbeEmit.Port.buffer :=
      funext fun i => hsites _
    rw [same,Context.slots,inputFrame]
    exact wr.buffer
  rw [X.guard_frame]
  apply X.finish es sg _ (nativeCost w m g fuel es) _ hfull hb
  change t ≤ nativeCost w m g fuel es at ht
  nlinarith

/-- From a typed live exit certificate, recover the exact native chunk and close mode. -/
theorem Context.forward_live (fuel : ℕ) (word elapsed : Word w) (regs : Fin r → Word w)
    (inputFrame : X.frame = .live word regs elapsed) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (certificate : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  rw [inputFrame] at certificate
  obtain ⟨ok,pc,z,fin,hpc,chunk,endMode⟩ := certificate
  subst word
  let s : TeamOpcode.State w p r := ⟨pc,regs⟩
  rcases endMode with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
  · exact X.live_model fuel s z elapsed inputFrame ok es fin none chunk (Or.inl ⟨rfl,congrArg Prod.fst guard⟩)
  · exact X.live_model fuel s z elapsed inputFrame ok es fin (some z.pc) chunk (Or.inr ⟨rfl,congrArg Prod.fst guard⟩)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorRowSupply.lean
section

/-! # Complete physical processor models for all branch supplies

Every infinite supply determines a finite physical prefix. It either rejects before
reaching a consistent typed block, or is the exact bit spelling of a genuine native
row. Its outgoing frame and physical sorter still test their arbitrary proposed bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment Layout TeamTapeHandoff TeamLocalClock
open TeamSiteChoices TeamSiteEvents SupplyRun RAMTape.PublicExprMachine

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

private theorem model_cast {bits sg pass pass' T T'} (h : X.Model bits sg pass T)
    (he : pass ↔ pass') (ht : T ≤ T') : X.Model bits sg pass' T' := by
  have h' := propext he
  subst pass'
  obtain ⟨t,time,q,out,b,rest⟩ := h
  exact ⟨t,time.trans_le ht,q,out,b,rest⟩

/-- A genuine typed endpoint row has the full physical model, whether live or propagated. -/
theorem Context.forward (fuel : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r)
    (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es) := by
  cases hf : X.frame with
  | live pc regs elapsed => exact X.forward_live fuel pc elapsed regs hf cert
  | accepted elapsed =>
    rw [hf] at cert
    obtain ⟨rfl,safe,rfl⟩ := cert
    apply model_cast X (X.halted_model elapsed hf)
    · cases h : X.last <;> simp [Endpoint.haltValid,Context.guard,h,safe,Frame.halted]
    · unfold Context.cost Budget.endpoint; omega

/-- One of the two genuine alternatives for a physical branch supply. -/
def Context.Supplied (fuel : ℕ) (u : Supply) : Prop :=
  (∃ bits sg clock, Prefix u bits ∧ X.Model bits sg False clock) ∨
  ∃ es out, Prefix u (chunkBits es) ∧ EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out ∧
    X.Model (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es)
      (X.cost (nativeCost w m g fuel es) es)

private theorem invalid (bits : List Bool) (q : Endpoint.Label P Q m g) {t out}
    (hr : StackRuns (replay (Endpoint.code P lib)) t (.startup X.last (Startup.entry p r),bits)
      (X.base ∘ endpoint) (q,[]) out)
    (bad : Endpoint.code P lib q = .halt false) (away : ∀ sg, q ≠ .done sg) :
    X.Model bits none False (X.preludeTicks+t+1) := by
  have pre := replay_segment X.prelude bits
  have endRun := endpoint_replay P lib hr X.base rfl
  have eq : code P lib (.block q) = .halt false := by
    cases q with
    | done sg => exact (away sg rfl).elim
    | _ => simp only [code,bad,StackOp.rename]
  exact ⟨_,by omega,_,_,false,pre.trans endRun,eq,by simp,fun z => by simp [Checked],by simp⟩

private theorem invalidStartup (fuel : ℕ) (u : Supply) (bad : Startup.result p X.frame X.limit = .reject) :
    X.Supplied fuel u := by
  obtain ⟨t,_,pre⟩ := Endpoint.predecessor_run P lib X.last X.fits X.pub X.frame X.block X.limit X.cap
    [] [] (X.base ∘ endpoint) (by simpa only [List.append_nil,Function.comp_assoc] using X.startup)
  rw [bad] at pre
  exact Or.inl ⟨[],none,_,prefix_nil _,invalid X [] .invalid pre rfl (by simp)⟩

private theorem suppliedLive (fuel : ℕ) (bound : ∀ j vs, vs.length ≤ X.cap.val →
    (lib j).bounded fuel (vs : List (Word w))) (u : Supply)
    (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit) :
    X.Supplied fuel u := by
  let c := X.window elapsed
  let base := X.loopBank s elapsed
  have safety := X.windowSafe elapsed safe
  obtain ⟨es,z,fin,v,h⟩ := exists_run P X.pub lib fuel s c u safety bound
  have ch := h.chunk
  have stopped := h.stopped
  have pre := h.prefix
  have finish (out : Frame w r) (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
      X.Supplied fuel u := Or.inr ⟨es,out,pre,cert,X.forward fuel es out cert⟩
  cases v with
  | accepted =>
    have guard : exit P X.pub z fin = .accepted := by cases stopped; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.accepted fin.elapsed)
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inl ⟨Prod.ext guard hb,rfl⟩⟩
  | handoff =>
    have guard : exit P X.pub z fin = .handoff z.pc := by cases stopped; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.live (packed w z.pc.val) z.reg fin.elapsed)
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inr ⟨Prod.ext guard hb,rfl⟩⟩
  | reject =>
    obtain ⟨t,q,b,_,run,bad,_⟩ := h.replay P X.pub lib fuel (some false) X.initial base []
      safety (X.loopBank_clock ..) (X.loopBank_work ..) X.space
    rw [List.append_nil] at run
    obtain ⟨time,_,z',out,hend,halt,away,_⟩ := Endpoint.live_reject P lib X.last X.fits X.pub s
      X.block X.limit elapsed X.cap safe [] (chunkBits es) [] (X.base ∘ endpoint)
      (by simpa only [List.append_nil,Function.comp_assoc,frame] using X.startup) t q b run bad.1 bad.2
    exact Or.inl ⟨chunkBits es,none,_,pre,invalid X _ z' hend halt away⟩

/-- Complete supply interpretation for arbitrary typed predecessor frames, including
word-PC values outside the fixed instruction table and already halted predecessors. -/
theorem Context.supply (fuel : ℕ) (bound : ∀ j vs, vs.length ≤ X.cap.val →
    (lib j).bounded fuel (vs : List (Word w))) (u : Supply) : X.Supplied fuel u := by
  by_cases safe : X.frame.elapsed ≤ X.limit
  · cases hf : X.frame with
    | live word regs elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [hf,Frame.elapsed] using safe
      by_cases valid : word.val < p
      · let pc : Fin p := ⟨word.val,valid⟩
        have eq : packed w pc.val = word := Fin.ext (packed_val word.isLt)
        exact suppliedLive X fuel bound u ⟨pc,regs⟩ elapsed (by simpa only [eq] using hf) ok
      · apply invalidStartup X fuel u
        simp [Startup.result,hf,Frame.elapsed,ok,(TeamLocalClockPC.lookup_reject_iff ..).mpr (Nat.le_of_not_gt valid)]
    | accepted elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [hf,Frame.elapsed] using safe
      have cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame [] (.accepted elapsed) := by
        rw [hf]; exact ⟨rfl,ok,rfl⟩
      exact Or.inr ⟨[],.accepted elapsed,prefix_nil _,cert,X.forward fuel [] _ cert⟩
  · apply invalidStartup X fuel u
    simp [Startup.result,safe]

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorAccepted.lean
section

/-! # Field output after all checks of a successful real processor row

The exact signed row model already runs the final frame and physical sort tests.
Its deterministic suffix is recovered after the supplied weighted replay reaches
a retired block, and all of those remaining rows preserve the field accumulator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateFragment
open FieldStack (AllNext allNext_rename)
open private step_unique from OAI.Computability.BorderVNP.PackedScanSpec


variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {F : Type*} [Field F] [Fintype F]

/-- After its live loop, a processor can only verify its frame and sorting fields. -/
def retired {P : TeamOpcode.Program p r k a} : Processor.Label P Q m g → Prop
  | .block (.finish ..) | .block (.done _) | .block .invalid | .close .. | .sort .. | .reject => True
  | _ => False

private theorem retired_closed (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (q : Processor.Label P Q m g) (h : retired q) : AllNext retired (Processor.code P lib q) := by
  cases q with
  | block q =>
    cases q with
    | finish sg q =>
      simp only [Processor.code,allNext_map]
      cases q <;> simp only [Endpoint.code] <;> first
        | exact allNext_rename _ _ _ _ (fun _ => trivial)
        | (rename_i ok; cases ok <;> trivial)
    | _ => first | exact h.elim | trivial
  | close _ _ => apply allNext_rename; intro z; cases z <;> trivial
  | sort _ _ => exact allNext_rename _ _ _ _ (fun _ => trivial)
  | reject => trivial
  | _ => exact h.elim

private theorem completion {K S : Type} [DecidableEq K] {C : StackCode K S}
    {k t q s mid b endQ out ok} (h : StackRuns C k q s mid b) (full : StackRuns C t q s endQ out)
    (halt : C endQ = .halt ok) : ∃ u, k+u=t ∧ StackRuns C u mid b endQ out := by
  induction h generalizing t with
  | nil => exact ⟨_,by simp,full⟩
  | cons step _ ih =>
    cases full with
    | nil => cases step <;> simp_all
    | cons step' next =>
      obtain ⟨rfl,rfl⟩ := step_unique step step'
      obtain ⟨u,hu,run⟩ := ih next
      exact ⟨u,by omega,run⟩

/-- A passing signed row model and the actual weighted prefix to its retired block
give a complete accepting leaf of the full field validator. Its final scalar is
the accumulated field element times the original sorter sign. -/
theorem accepted_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (bits : List Bool) (sg : Option Bool) (pass : Prop)
    (clock : ℕ) (model : X.Model bits sg pass clock) (ok : pass) (hnz : sg.isSome = true)
    {k mid bank} (endAcc : F) (done : retired mid)
    (prefixRun : StackRuns (replay (code P lib weights)) k
      ((Processor.start,Fintype.equivFin F 1),bits) (StackCompiler.labeledInput Layout.input X.raw)
      ((mid,Fintype.equivFin F endAcc),[]) bank) :
    (bits, endAcc * (if sg.getD false then -1 else 1)) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) clock (Processor.start,Fintype.equivFin F 1)
      (StackCompiler.labeledInput Layout.input X.raw) := by
  obtain ⟨t,ht,q,out,b,full,halt,accept,check,_⟩ := model
  obtain rfl := accept.mpr ⟨ok,hnz⟩
  obtain ⟨z,rfl,_⟩ := (check sg).mpr ⟨ok,rfl⟩
  have pre := FieldStack.replay_project (Processor.code P lib) (factor lib weights) prefixRun
  have termRow : replay (Processor.code P lib) (.sort sg (some z),[]) = .halt true := by simp [replay,halt]
  obtain ⟨u,he,tail⟩ := completion pre full termRow
  have ending := FieldStack.neutral_forward (Processor.code P lib) (factor lib weights) retired endAcc
    (fun q h => by cases q with
                   | block q => cases q <;> first | rfl | exact h.elim
                   | _ => rfl) (retired_closed P lib) tail done
  apply (FieldReplay.mem_leaves_iff ..).mpr
  refine ⟨_,he ▸ ht,_,_,prefixRun.trans ending,?_,?_⟩
  · simp [code,FieldStack.productCode,halt,StackOp.rename]
  · cases hs : sg.getD false <;> simp [FieldStack.productOutput,factor,terminal,Processor.negative,hs]

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorRowValue.lean
section

/-! # Field values of actual passing processor rows

A typed live row produces precisely its adaptive source field product after
frame and sorting verification. A propagated halted frame contributes one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM RAMSerialization TeamSite TeamPrivateFragment TeamSiteEvents
open TeamTapeHandoff TeamLocalClock RAMTape.PublicExprMachine TeamSite.SupplyRun
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private theorem chunk_product (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es z fin) :
    pathProduct P pub lib weights fuel s es =
      (TeamContraction.pathWeight es : F) * foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es := by
  induction chunk with
  | nil => simp [pathProduct,foldEvents,TeamContraction.pathWeight]
  | @cons s c e next es z fin act adv fits cap tail ih =>
    simp only [pathProduct,foldEvents,adv,TeamContraction.pathWeight,List.map_cons,List.prod_cons,Function.comp_apply,Int.cast_mul]
    rw [event_eq P pub lib weights fuel s next e adv]
    change foldEvents P pub lib fuel (eventWeight lib weights fuel) next es = _ at ih
    rw [ih]
    unfold TeamContraction.pathWeight
    ring

omit [Fintype F] in
private theorem signed_product (es : List (TeamRAM.Event w)) (nonzero : (chunkSign (some false) es).isSome = true) :
    (if (chunkSign (some false) es).getD false then -1 else 1 : F) = (TeamContraction.pathWeight es : F) := by
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp nonzero
  have eq := chunkSign_value (some false) es
  change (TeamPrivateCall.sign (chunkSign (some false) es)).value = 1 * TeamContraction.pathWeight es at eq
  rw [hb,one_mul] at eq
  rw [hb,← eq]
  cases b <;> simp [TeamPrivateCall.sign,TeamRAM.Sign.value]

/-- At a live input the real field processor's accepted leaf is the original
source field product. Every private and word-probe choice is exactly that row's
choice string. The bound is the signed processor's proved clock envelope. -/
theorem live_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel : ℕ) (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (macros lib fuel)) s (X.window elapsed) es z fin) (closed : Closed P X.pub z fin live)
    (guard : X.guard (Finish.frame (Endpoint.closeMode live) z.reg fin.elapsed) = true) (sorted : X.sorted es)
    (nonzero : (chunkSign (some false) es).isSome = true) :
    (chunkBits es,pathProduct P X.pub lib weights fuel s es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) (X.cost (Processor.Row.nativeCost w m g fuel es) es)
      (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
  let delta := foldEvents P X.pub lib fuel (eventAdjustment lib weights fuel) s es
  let sg := chunkSign (some false) es
  have sc := X.windowSafe elapsed safe
  obtain ⟨t,b,_,run,_,clock⟩ := close_complete P X.pub lib weights fuel chunk live closed (some false) 1 X.initial
    (X.loopBank s elapsed) [] sc (X.loopBank_clock ..) (X.loopBank_work ..) X.space
  rw [one_mul,List.append_nil] at run
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  have view := X.startup
  rw [frame] at view
  obtain ⟨tt,_,out,ep,_⟩ := live_block P lib weights 1 delta X.last X.fits X.pub s z X.block X.limit
    elapsed X.cap fin.block fin.global fin.elapsed safe [] (chunkBits es) [] [] (X.base ∘ Processor.endpoint)
    (by simpa only [List.append_nil,Function.comp_assoc] using view) X.payload t sg live b run (fun i => by
      rw [← fc]; exact congrFun clock i)
  rw [X.guard_frame] at guard
  change Endpoint.valid (Endpoint.closeMode live) X.last z.reg fin.elapsed ((X.base ∘ Processor.endpoint) Endpoint.Port.outgoing) = true at guard
  rw [guard] at ep
  have full := (prelude_lift P lib weights 1 X.prelude (chunkBits es)).trans (endpoint_replay P lib weights ep X.base rfl)
  have model := X.live_model fuel s z elapsed frame safe es fin live chunk closed
  rw [X.guard_frame] at model
  have leaf := accepted_leaf P lib weights X (chunkBits es) sg _ _ model ⟨guard,sorted⟩ nonzero delta (by trivial) full
  have eq : delta * (if sg.getD false then -1 else 1) = pathProduct P X.pub lib weights fuel s es := by
    rw [signed_product es nonzero,chunk_product P X.pub lib weights fuel chunk]; exact mul_comm ..
  rwa [eq] at leaf

/-- The exact accepted leaf on a propagated halt has empty tape and unit field weight. -/
theorem halted_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel : ℕ) (elapsed : Word w)
    (frame : X.frame = .accepted elapsed) (safe : elapsed ≤ X.limit) (guard : X.guard (.accepted elapsed) = true)
    (sorted : X.sorted []) :
    ([],(1:F)) ∈ FieldReplay.leaves (code P lib weights) (FieldStack.productOutput (factor lib weights) terminal)
      (X.cost (Processor.Row.nativeCost w m g fuel []) []) (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
  have pre := prelude_lift P lib weights 1 X.prelude []
  have start := X.startup
  rw [frame] at start
  obtain ⟨_,_,ep⟩ := FieldProcessor.predecessor_run P lib weights 1 X.last X.fits X.pub (.accepted elapsed)
    X.block X.limit X.cap [] [] (X.base ∘ Processor.endpoint) (by simpa only [List.append_nil,Function.comp_assoc] using start)
  simp only [Startup.result,Frame.elapsed,safe,ite_true,Endpoint.afterStartup] at ep
  have full := pre.trans (endpoint_replay P lib weights ep X.base rfl)
  have cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame [] (.accepted elapsed) := by
    rw [frame]; exact ⟨rfl,safe,rfl⟩
  have model := X.forward fuel [] (.accepted elapsed) cert
  have leaf := accepted_leaf P lib weights X [] (some false) _ _ model ⟨guard,sorted⟩ rfl 1 (by trivial) full
  simpa using leaf

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorRowIff.lean
section

/-! # Native certificates for the complete signed physical processor

At a clock covering the measured row costs, an actual accepting leaf has exactly the
native bit spelling and weight. The unmasked physical consistency check also certifies
zero-weight native paths, after validating every proposed handoff and sorting bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamSiteEvents TeamContraction.Replay

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Every accepting leaf of the signed raw input is exactly a native guarded row
with the supplied incident frame, consistent memory records and the same sign. -/
theorem Context.row_iff (fuel clock : ℕ)
    (bound : ∀ j vs, vs.length ≤ X.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (time : ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
      X.cost (nativeCost w m g fuel es) es ≤ clock) (bits : List Bool) (negativeBit : Bool) :
    (bits,negativeBit) ∈ leaves (code P lib) negative clock start (StackCompiler.labeledInput Layout.input X.raw) ↔
      X.certified fuel bits (some negativeBit) :=
  X.leaf_iff_of_models (envelope := fun es => X.cost (nativeCost w m g fuel es) es) (X.forward fuel)
    (X.supply fuel bound) time bits negativeBit

/-- The terminal consistency witness includes paths whose private sign is zero.
It always reaches the actual unmasked successful sorter row. -/
theorem Context.checked_row_iff (fuel clock : ℕ)
    (bound : ∀ j vs, vs.length ≤ X.cap.val → (lib j).bounded fuel (vs : List (Word w)))
    (time : ∀ es out, EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out →
      X.cost (nativeCost w m g fuel es) es ≤ clock) (bits : List Bool) (sg : Option Bool) :
    X.checkedRun clock bits sg ↔ X.certified fuel bits sg :=
  X.checked_iff_of_models (envelope := fun es => X.cost (nativeCost w m g fuel es) es) (X.forward fuel)
    (X.supply fuel bound) time bits sg

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteProcessorRowClock.lean
section

/-! # The measured clock for a native certificate on the physical input row

A native row cannot charge more than its initial block countdown. The parser
cost and the physical geometry therefore bound the replay on every choice
string at this row, including zero-weight private computations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor.Row

open VPVNP BurstRAM RAMTape TeamSiteEvents TeamTapeHandoff Filter

variable {Q Γ : Type} {p r k a m g n d e w : ℕ}
variable {P : TeamOpcode.Program p r k a} {lib : Fin a → Macro Q Γ m g}
variable (X : Context P lib n d e w)

/-- Native endpoint validation bounds the charged events by this row's actual
initial local countdown, including already halted predecessor frames. -/
theorem Context.charge_le (fuel : ℕ) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (certificate : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out) :
    TeamTapeHandoff.cost es ≤ X.block.val := by
  cases frame : X.frame with
  | accepted elapsed =>
    rw [frame] at certificate
    obtain ⟨rfl,_,_⟩ := certificate
    exact Nat.zero_le _
  | live word regs elapsed =>
    rw [frame] at certificate
    obtain ⟨ok,pc,z,fin,_,chunk,_⟩ := certificate
    exact (chunk.clock (X.windowSafe elapsed ok)).1

/-- The total physical budget covers the row cost when its executed prefix is
bounded by the input parser and word/frame loader costs. -/
theorem Context.cost_le_total (dataLength : ℕ) (prefixBound : X.preludeTicks ≤
      Budget.inputCost n w (2^e) dataLength + Budget.prefixCost r k w X.last)
    (body : ℕ) (es : List (TeamRAM.Event w)) :
    X.cost body es ≤ Budget.total r k n d e w dataLength body (X.slots es).length X.last := by
  unfold Context.cost Budget.total
  omega

/-- At every sufficiently large length, one clock covers all measured physical
rows and every endpoint certificate. The threshold depends on the fixed machine
architecture. The words, processor roles, inputs, and histories may all vary. -/
theorem eventually_row_clock (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w : ℕ} (X : Context P lib n d e w) (fuel dataLength : ℕ),
      X.block.val ≤ n → 2+e+d ≤ n → dataLength ≤ n → fuel ≤ n^25+1 →
      X.preludeTicks ≤ Budget.inputCost n w (2^e) dataLength + Budget.prefixCost r k w X.last →
      X.coversClock fuel (n^36) (fun es => X.cost (nativeCost w m g fuel es) es) := by
  filter_upwards [Budget.eventually_chunk_clock r k m g] with n clock
  intro d e w X fuel dataLength block dim data native front es out certificate
  have ticks := (X.charge_le fuel certificate).trans block
  exact (X.cost_le_total dataLength front _ es).trans
    (clock es (X.slots es).length X.last X.hw X.hB dim data native ticks)

end TeamSite.Processor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteProcessorFrames.lean
section

/-! # Joining adaptive field products at the actual handoff frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM TeamSite TeamSiteEvents TeamSiteConsistency TeamTapeHandoff
open RAMTape.PublicExprMachine TeamLocalClock
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w teams : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Source field value of a processor block from its transmitted incoming state.
The halted branch reads no native events. -/
noncomputable def rowProduct (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (f : Frame w r) (es : List (TeamRAM.Event w)) : F :=
  match f with
  | .accepted _ => 1
  | .live word regs _ => if h : word.val < p then pathProduct P pub lib weights fuel ⟨⟨word.val,h⟩,regs⟩ es else 0

omit [Fintype F] in
theorem rowProduct_live (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (s : TeamOpcode.State w p r) (elapsed : Word w)
    (fits : p ≤ 2^w) (es : List (TeamRAM.Event w)) :
    rowProduct P pub lib weights fuel (.live (packed w s.pc.val) s.reg elapsed) es =
      pathProduct P pub lib weights fuel s es := by
  have he := packed_val (s.pc.isLt.trans_le fits)
  have hp : (packed w s.pc.val).val < p := by rw [he]; exact s.pc.isLt
  simp only [rowProduct,hp,dite_true]
  congr 1
  have eq : (⟨(packed w s.pc.val).val,hp⟩ : Fin p) = s.pc := Fin.ext he
  rw [eq]

/-- The physically checked leaf of any passing typed block, at its actual chosen
clock, is the adaptive field product from the received state. -/
theorem row_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel clock : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r)
    (cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame es out)
    (pass : X.guard out = true) (sorted : X.sorted es) (nonzero : (chunkSign (some false) es).isSome = true)
    (budget : X.cost (Processor.Row.nativeCost w m g fuel es) es ≤ clock) :
    (chunkBits es,rowProduct P X.pub lib weights fuel X.frame es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) clock (Processor.start,Fintype.equivFin F 1)
      (StackCompiler.labeledInput Layout.input X.raw) := by
  have here : (chunkBits es,rowProduct P X.pub lib weights fuel X.frame es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) (X.cost (Processor.Row.nativeCost w m g fuel es) es)
      (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
    cases fr : X.frame with
    | accepted elapsed =>
      rw [fr] at cert
      obtain ⟨rfl,safe,rfl⟩ := cert
      exact halted_leaf P lib weights X fuel elapsed fr safe pass sorted
    | live word regs elapsed =>
      rw [fr] at cert
      obtain ⟨safe,pc,z,fin,rfl,ch,ending⟩ := cert
      let s : TeamOpcode.State w p r := ⟨pc,regs⟩
      rw [rowProduct_live P X.pub lib weights fuel s elapsed X.fits es]
      rcases ending with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
      · exact live_leaf P lib weights X fuel s z elapsed fr safe es fin none ch
          (Or.inl ⟨rfl,congrArg Prod.fst guard⟩) pass sorted nonzero
      · exact live_leaf P lib weights X fuel s z elapsed fr safe es fin (some z.pc) ch
          (Or.inr ⟨rfl,congrArg Prod.fst guard⟩) pass sorted nonzero
  obtain ⟨t,ht,z,b,run,halt,val⟩ := (FieldReplay.mem_leaves_iff ..).mp here
  exact (FieldReplay.mem_leaves_iff ..).mpr ⟨t,ht.trans_le budget,z,b,run,halt,val⟩

omit [Fintype F] in
private theorem chunk_append (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (ch : Chunk (P.fetch pub (macros lib fuel)) s c es z fin) (suffix : List (TeamRAM.Event w)) :
    pathProduct P pub lib weights fuel s (es++suffix) =
      pathProduct P pub lib weights fuel s es * pathProduct P pub lib weights fuel z suffix := by
  induction ch with
  | nil => simp [pathProduct,foldEvents]
  | cons _ adv _ _ _ ih =>
    simpa only [List.cons_append,pathProduct,foldEvents,adv,mul_assoc] using congrArg (eventWeight lib weights fuel _ _ * ·) ih

private theorem accepted_tail {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {lib : TeamOpcode.Macros w a}
    {H limit cap elapsed : Word w} {rows : List (List (TeamRAM.Event w))} {frames : List (Frame w r)}
    (check : EndpointRows P pub lib H limit cap (.accepted elapsed) rows frames) : rows.flatten = [] := by
  induction rows generalizing frames with
  | nil => rfl
  | cons es rows ih =>
    cases frames with
    | nil => exact check.elim
    | cons f fs =>
      obtain ⟨⟨rfl,_,rfl⟩,rest⟩ := check
      exact ih rest

omit [Fintype F] in
/-- Across all true incoming frames, multiplying the local field products is the
field product of the complete chronological event list on the original registers. -/
theorem product_rows (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) (fits : p ≤ 2^w) (H limit cap : Word w)
    (start : TeamOpcode.State w p r) (blocks : Fin teams → List (TeamRAM.Event w)) (outs : Fin teams → Frame w r)
    (checked : EndpointRows P pub (macros lib fuel) H limit cap (initial (packed w start.pc.val) start.reg)
      (List.ofFn blocks) (List.ofFn outs)) :
    (∏ j : Fin teams, rowProduct P pub lib weights fuel (predecessor (initial (packed w start.pc.val) start.reg) outs j) (blocks j)) =
      pathProduct P pub lib weights fuel start (List.ofFn blocks).flatten := by
  have aux (N : ℕ) (first : Frame w r) (rows : Fin N → List (TeamRAM.Event w)) (fs ins : Fin N → Frame w r)
      (hd : ∀ j, j.val = 0 → ins j = first) (adj : ∀ i j, j.val = i.val+1 → ins j = fs i)
      (rowsOK : EndpointRows P pub (macros lib fuel) H limit cap first (List.ofFn rows) (List.ofFn fs))
      (firstFits : ∀ word regs elapsed, first = .live word regs elapsed → word.val < p) :
      (∏ j : Fin N, rowProduct P pub lib weights fuel (ins j) (rows j)) =
        rowProduct P pub lib weights fuel first (List.ofFn rows).flatten := by
    induction N generalizing first with
    | zero =>
      cases first with
      | accepted => simp [rowProduct]
      | live word regs elapsed => simp [rowProduct,firstFits word regs elapsed rfl,pathProduct,foldEvents]
    | succ N ih =>
      rw [List.ofFn_succ,List.ofFn_succ] at rowsOK
      obtain ⟨here,later⟩ := rowsOK
      have nextFits : ∀ word regs elapsed, fs 0 = .live word regs elapsed → word.val < p := by
        intro word regs elapsed outEq
        cases first with
        | accepted t =>
          have he := here.2.2
          rw [outEq] at he; contradiction
        | live word₀ regs₀ t =>
          obtain ⟨_,_,z,fin,_,_,he⟩ := here
          rcases he with ⟨_,h⟩ | ⟨_,h⟩
          · rw [outEq] at h; contradiction
          · rw [outEq] at h
            have eq := (Frame.live.inj h).1
            rw [eq,packed_val (z.pc.isLt.trans_le fits)]
            exact z.pc.isLt
      have sub := ih (fs 0) (fun j => rows j.succ) (fun j => fs j.succ) (fun j => ins j.succ)
        (fun j h => adj 0 j.succ (by simp [h])) (fun i j h => adj i.succ j.succ (by simp [h])) later nextFits
      rw [Fin.prod_univ_succ,hd 0 rfl,sub,List.ofFn_succ,List.flatten_cons]
      cases first with
      | accepted t =>
        obtain ⟨he,_,h⟩ := here
        simp [h,rowProduct]
      | live word regs elapsed =>
        obtain ⟨_,pc,z,fin,hword,ch,he⟩ := here
        rw [hword]
        let s : TeamOpcode.State w p r := ⟨pc,regs⟩
        rw [rowProduct_live P pub lib weights fuel s elapsed fits, rowProduct_live P pub lib weights fuel s elapsed fits,
          chunk_append P pub lib weights fuel ch]
        rcases he with ⟨_,h⟩ | ⟨_,h⟩
        · rw [h] at later ⊢
          simp [s,accepted_tail later,rowProduct,pathProduct,foldEvents]
        · rw [h,rowProduct_live P pub lib weights fuel z fin.elapsed fits]
  let first := initial (packed w start.pc.val) start.reg
  have frames := native_frame_checks first outs
  have hf : ∀ word regs elapsed, first = .live word regs elapsed → word.val < p := by
    intro word regs elapsed h
    have he := (Frame.live.inj h).1
    rw [← he,packed_val (start.pc.isLt.trans_le fits)]
    exact start.pc.isLt
  exact (aux teams first blocks outs (predecessor first outs) frames.initial frames.adjacent checked hf).trans
    (rowProduct_live P pub lib weights fuel start 0 fits _)

end FieldProcessor

end BorderVNP
end Computability
end OAI

end
