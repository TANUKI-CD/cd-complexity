-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.TeamSiteTimedRowStart
import OAI.Computability.BorderVNP.BranchIncidenceCount
import OAI.Computability.BorderVNP.ParseBatchPrewireBudget
import OAI.Computability.BorderVNP.FiniteProcessorFrames
import OAI.Computability.BorderVNP.TeamNativeNonzeroCongr
import OAI.Computability.BorderVNP.TeamBurstCallbackReplay
import OAI.Computability.BorderVNP.TeamSiteSupplyGuard
import OAI.Computability.BorderVNP.TeamSiteSupplyBank
import OAI.Computability.BorderVNP.ParseBooleanPhysical
import OAI.Computability.BorderVNP.FiniteCellEvaluation
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.TransmissionImageReturns
import Mathlib.SetTheory.Cardinal.Finite

-- OAI/Computability/BorderVNP/TeamSiteTimedDictionary.lean
section

/-! # Installing the timed row dictionary on the sewn physical words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "body" => code P lib mark
local notation "input" => Layout.input (r:=reg) (k:=k) (d:=(m+1)*g)

/-- The actual signed leaf set after the independent trusted startup has been
charged against the fixed source site clock. -/
noncomputable def installedLeaves (n : ℕ) (raw : List Bool) :=
  TeamContraction.Replay.leaves body (negative P) (n^36-TeamClocked.prepSteps 25 n)
    (.site Processor.start) (TrustedClock.installed input raw)

omit [Fintype Q] in
/-- A true processor row for any fixed interpreter on the RAM site geometry.
Its time-zero record base is the chronological address in the flattened input. -/
theorem installedContext (physical : UniversalMachine.Program) {R r w a d link e n : ℕ}
    (S : SiteData R r reg k w a) (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
    (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e) (hw : w+1 ≤ n)
    (hd : 2+e+Nat.clog 2 r ≤ n) (hL : TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (links : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) (f : Frame w reg) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
      let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
        ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
      Reads (Wires.edgeEquiv links).1 M.first j f →
      ∃ X : Row.Site P lib mark n (Nat.clog 2 r) e w,
        RowInstalled S u j links f (List.ofFn (G.word pin ext links u j)) (F.row j)
          (TeamTapeInputEmit.rowStart F.row j) X := by
  intro G F own M received
  let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
  have offset (j : Fin r) : j.val*stride = TeamTapeInputEmit.rowStart F.row j := by
    apply Eq.trans _ (processor_rowStart F j).symm
    apply congrArg (j.val * ·)
    let lit := entryLiteral physical (w+1) n (prefixCapacity r k reg w n+1+a)
    change 2*lit + R*link = (lit + ((R+1)-1)*link)+lit
    rw [Nat.add_sub_cancel,Nat.two_mul]; ac_rfl
  have ingressEq := (ingress_eq_iff (S.start P u) f links j).mpr received
  have room := row_input_size F.row M.header j
  rw [← offset j] at room
  have space : 2*(F.row j).length+2*S.block.val ≤ 4*2^e := by
    have := own j; have := geo.rowCapacity; omega
  obtain ⟨X,installed⟩ := siteRowContextWith physical P (fun j => extend (lib j) (mark j)) S d link n e fit
    (by have := geo.width; omega) geo.localSort (by omega) hw hL geo.sorter geo.pcs u j pin ext links
    ibase hbase starbase f ingressEq room space
  exact ⟨X,offset j ▸ installed⟩

/-- Installing the two complete physical row models supplies the timed local
dictionary on the same true wiring used by the integer contraction. -/
theorem eventually_installed_rows_of_models
    (allModels : ∀ {n d e w} (X : Row.Site P lib mark n d e w),
      Row.forward X (X.raw.length^25) ∧ Row.supplied X (X.raw.length^25))
    (physical : UniversalMachine.Program := machine P lib mark) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          ∀ links j f, Reads (Wires.edgeEquiv links).1 M.first j f → ∀ (bits : List Bool) (sg : Option Bool),
            let raw := List.ofFn (G.word pin ext links u j)
            let observed := ∃ es out, EndpointRow M.program M.pub M.lib M.block M.limit M.cap f es out ∧
              Writes (Wires.edgeEquiv links).1 j out ∧ sorted M.width M.sorter M.input links j f es ∧
              bits = chunkBits es ∧ chunkSign (some false) es = sg
            ((∃ t < n^36-TeamClocked.prepSteps 25 n, ∃ q bank, StackRuns (TeamPrivateFragment.replay body) t
                (.site Processor.start,bits) (TrustedClock.installed input raw) (q,[]) bank ∧ Row.Checked q sg) ↔ observed) ∧
              (∀ z, sg = some z → ((bits,z) ∈ installedLeaves P lib mark n raw ↔ observed)) := by
  filter_upwards [Row.eventually_budget P lib mark] with n costs
  intro R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase G F own M links j f received bits sg raw observed
  obtain ⟨X,installed⟩ := installedContext P lib mark physical S fit hr geo hw hd hL u pin ext
    ibase hbase starbase links j f own received
  have len : X.raw.length = n := installed.rawEq ▸ List.length_ofFn
  obtain ⟨emit,coverage⟩ := allModels X
  rw [len] at emit coverage
  have clock := costs X (F.row j).length (installed.blockEq ▸ hH) hd installed.dataWithin installed.prefix_le
  have rhs : Row.certified X (n^25) bits sg ↔ observed := by
    unfold Row.certified Row.Endpoint
    simp only [installed.pubEq,installed.blockEq,installed.limitEq,installed.capEq,installed.frameEq,
      installed.guard_iff,installed.sorted_iff F.row rfl rfl]
    rfl
  constructor
  · have h := Row.checked_iff X emit coverage clock bits sg
    unfold Row.checkedRun at h
    rw [installed.rawEq] at h
    exact h.trans rhs
  · rintro z rfl
    have h := Row.leaf_iff X emit coverage clock bits z
    rw [installed.rawEq] at h
    exact h.trans rhs

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedRowCoverage.lean
section

/-! # Complete timed processor coverage on arbitrary physical supplies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP BurstRAM RAMTape TeamTapeHandoff TeamLocalClock TeamSiteChoices TeamSiteEvents SupplyRun
open RAMTape.PublicExprMachine
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "N" => X.raw.length^25

private theorem supplied_live (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (emit : forward X N)
    (u : Supply) (s : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit) :
    (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
    ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
      Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es) := by
  obtain ⟨_,_,_,read,meter⟩ := start_live X s elapsed frame safe []
  let c := X.window elapsed
  have clock : (startBank X ∘ loopPort) ∘ Port.clock = c.bank X.pub s := by rw [read]; exact X.loopBank_clock ..
  have work : Work.Ready X.hw₂ (2^e) X.initial (startBank X ∘ loopPort) := by rw [read]; exact X.loopBank_work ..
  obtain ⟨es,z,fin,v,ch,pre,stop,t,q,out,_,run,ok,_⟩ := supplied_run P X.pub lib mark hm N X.last s c u
    (some false) X.initial (startBank X) [] (X.windowSafe elapsed safe) clock work meter X.space
  have finish (f : Frame w r) (cert : Endpoint X N es f) :
      (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
      ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
        Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es) :=
    Or.inr ⟨es,f,pre,cert,emit es f cert⟩
  cases v with
  | accepted =>
    have guard : exit P X.pub z fin = .accepted := by cases stop; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.accepted fin.elapsed)
    unfold Endpoint
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inl ⟨Prod.ext guard hb,rfl⟩⟩
  | handoff =>
    have guard : exit P X.pub z fin = .handoff z.pc := by cases stop; assumption
    have hb := noncallback_bank P X.pub z fin (fun _ => by simp [guard])
    apply finish (.live (packed w z.pc.val) z.reg fin.elapsed)
    unfold Endpoint
    rw [frame]
    exact ⟨safe,s.pc,z,fin,rfl,ch,Or.inr ⟨Prod.ext guard hb,rfl⟩⟩
  | reject =>
    rw [List.append_nil] at run
    obtain ⟨T,model⟩ := rejected_loop_model X s z elapsed frame safe _ _ run ok
    exact Or.inl ⟨chunkBits es,none,T,pre,model⟩

/-- Genuine endpoint emission and the timed site on every branch supply together
cover malformed predecessors, invalid fetches, overlarge burst addresses and native
timeouts. -/
theorem supplied_of_forward (hm : ∀ j, (lib j).alphabet.blank ≠ mark j) (emit : forward X N) :
    supplied X N := by
  intro u
  have bad (h : Startup.result p X.frame X.limit = .reject) :
      ∃ bits sg T, Prefix u bits ∧ Model X bits sg False T := by
    obtain ⟨T,m⟩ := invalid_startup X h
    exact ⟨[],none,T,prefix_nil u,m⟩
  by_cases safe : X.frame.elapsed ≤ X.limit
  · cases frame : X.frame with
    | live word regs elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [frame,Frame.elapsed] using safe
      by_cases valid : word.val < p
      · let pc : Fin p := ⟨word.val,valid⟩
        have eq : packed w pc.val = word := Fin.ext (packed_val word.isLt)
        exact supplied_live X hm emit u ⟨pc,regs⟩ elapsed (by simpa only [eq] using frame) ok
      · apply Or.inl (bad ?_)
        simp [Startup.result,frame,Frame.elapsed,ok,(TeamLocalClockPC.lookup_reject_iff ..).mpr (Nat.le_of_not_gt valid)]
    | accepted elapsed =>
      have ok : elapsed ≤ X.limit := by simpa only [frame,Frame.elapsed] using safe
      have cert : Endpoint X N [] (.accepted elapsed) := by
        unfold Endpoint; rw [frame]; exact ⟨rfl,ok,rfl⟩
      exact Or.inr ⟨[],.accepted elapsed,prefix_nil _,cert,emit [] _ cert⟩
  · apply Or.inl (bad ?_)
    simp [Startup.result,safe]

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedRowFinish.lean
section

/-! # Checked physical closure and sorting of a native timed row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff Layout
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "oldLib" => fun j => extend (lib j) (mark j)
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Extending a real timed run through the physical sorter retains its actual sign,
including a valid row whose native private table returned zero. -/
theorem finish (es : List (TeamRAM.Event w)) (sg : Option Bool) (ok : Bool) (body : ℕ)
    {ticks : ℕ} {out : Full} (bound : ticks+1 ≤ X.preludeTicks+Processor.Budget.endpoint r w body)
    (path : StackRuns (replay (code P lib mark)) ticks (.site Processor.start,chunkBits es) initial
      (.site (.block (TeamSite.Endpoint.finishLabel sg ok)),[]) out)
    (route : Processor.RouteReady n X.fields X.primary X.secondary (out ∘ TeamClocked.Port.user))
    (buffered : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (out ∘ TeamClocked.Port.user ∘ buffer)) :
    Model X (chunkBits es) sg (ok = true ∧ X.sorted es) (X.cost body es) := by
  cases ok with
  | false =>
    refine ⟨ticks,?_,_,_,false,path,rfl,by simp,fun z => by simp [Checked,TeamSite.Endpoint.finishLabel],by simp⟩
    unfold Processor.Row.Context.cost
    have pos : 0 < Processor.Budget.sort n d e w := by unfold Processor.Budget.sort; omega
    omega
  | true =>
    let view := out ∘ TeamClocked.Port.user
    have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.rows es X.primary) (view ∘ buffer) := X.rows_primary es ▸ buffered
    obtain ⟨t,ht,q,b,sorted,go,unmasked,check,row⟩ := Processor.closeSort_replay P oldLib sg n X.hw₂ X.capacity
      X.fields X.primary X.secondary (X.rows es) (fun u h => by simp [Processor.Row.Context.rows,X.distinct u h])
      view route X.hd X.hw X.hB X.hL hb (Processor.Budget.sort n d e w) (by rfl)
    have run := postlude_run P lib mark ((Processor.endpoint_done P oldLib sg view []).trans (go [])) (by trivial) out
    rw [installStacks_eq (fun _ _ => TeamClocked.Port.user.inj) out view (fun _ => rfl)] at run
    have physical : code P lib mark (.site (.sort sg (some q))) = .halt (sorted && sg.isSome) := by
      change (Processor.code P _ _).rename _ _ = _
      rw [row]; rfl
    refine ⟨_,?_,_,_,_,path.trans run,physical,?_,?_,?_⟩
    · change t < Processor.Budget.sort n d e w+Processor.Budget.close w (2^e) (X.rows es X.primary).length at ht
      rw [X.rows_primary] at ht
      unfold Processor.Row.Context.cost; omega
    · simp only [Bool.and_eq_true_iff,true_and,Processor.Row.Context.sorted]
      exact and_congr_left (fun _ => check)
    · intro z
      constructor
      · rintro ⟨st,e,yes⟩
        obtain ⟨rfl,h⟩ := Processor.Label.sort.inj (Label.site.inj e)
        obtain rfl := Option.some.inj h
        exact ⟨⟨rfl,check.mp (StackOp.halt.inj (unmasked.symm.trans yes))⟩,rfl⟩
      · rintro ⟨⟨_,good⟩,rfl⟩
        exact ⟨q,rfl,check.mpr good ▸ unmasked⟩
    · intro _; rfl

/-- Outside the endpoint every physical stack still agrees with the literal
prelude after a complete native block, including every proposed sorter stream. -/
theorem endpoint_frame {out : Full} (fr : Framed (startBank X) out) :
    installStacks Processor.endpoint X.base (out ∘ TeamClocked.Port.user ∘ Processor.endpoint) =
      out ∘ TeamClocked.Port.user := by
  apply installStacks_frame (target:=out ∘ TeamClocked.Port.user) Processor.endpoint_injective (fun _ => rfl)
  intro j absent
  have outside : ∀ i, loopPort i ≠ TeamClocked.Port.user j := fun i eq =>
    absent (.site i) (TeamClocked.Port.user.inj eq)
  exact (fr _ outside).trans ((installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) j).trans
    (installStacks_outside X.base _ absent))

/-- The RAM block cannot alter the outgoing stream or the empty frame-generation
scratch prepared by the real predecessor decoder. -/
theorem endpoint_streams {out : Full} (fr : Framed (startBank X) out) :
    out (.user .outgoing) = X.base .outgoing ∧ out (.user .payload) = [] ∧ out (.user .tmp) = [] := by
  let ep := X.base ∘ Processor.endpoint
  let desc := Startup.decoded X.pub X.frame X.block (Startup.remaining p X.frame X.limit) X.cap []
  let mid := installStacks TeamSite.Endpoint.startup ep desc
  have get (i : TeamSite.Endpoint.Port r k ((m+1)*g)) (apart : ∀ j, TeamSite.Endpoint.Port.site j ≠ i) :
      out (.user (Processor.endpoint i)) = mid i := by
    have absent : ∀ j, loopPort j ≠ TeamClocked.Port.user (Processor.endpoint i) := fun j eq =>
      apart j (Processor.endpoint_injective (TeamClocked.Port.user.inj eq))
    exact (fr _ absent).trans ((installStacks_at (fun _ _ => TeamClocked.Port.user.inj) initial (decodedSite X) _).trans
      (installStacks_at Processor.endpoint_injective X.base mid i))
  exact ⟨(get .outgoing (by simp)).trans (installStacks_outside ep desc (fun j => by cases j <;> simp [TeamSite.Endpoint.startup])),
    (get .payload (by simp)).trans ((installStacks_outside ep desc (fun j => by cases j <;> simp [TeamSite.Endpoint.startup])).trans X.payload),
    (get .tmp (by simp)).trans (installStacks_at TeamSite.Endpoint.startup_injective ep desc Startup.Port.tmp)⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedRowLive.lean
section

/-! # From a timed native live chunk to the actual physical sorter verdict -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
open TeamSiteChoices TeamSiteEvents SupplyRun

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "oldLib" => fun j => extend (lib j) (mark j)
local notation "N" => X.raw.length^25

/-- A closed chronological row is realized by the trusted processor from its
actual initialized bank through every signed private call, successor comparison,
record closure and both possible physical sorter lanes. -/
theorem live_model (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (inputFrame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (fun j => (lib j).timedEval (mark j) N)) s (X.window elapsed) es z fin)
    (closed : Closed P X.pub z fin live) :
    Model X (chunkBits es) (chunkSign (some false) es)
      (X.guard (Finish.frame (TeamSite.Endpoint.closeMode live) z.reg fin.elapsed) = true ∧ X.sorted es)
      (budget X N es) := by
  let sg := chunkSign (some false) es
  let body := TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es
  obtain ⟨t,ht,pre,read,meter⟩ := start_live X s elapsed inputFrame safe (chunkBits es)
  have sc := X.windowSafe elapsed safe
  have cr : startBank X ∘ loopPort ∘ TeamSite.Port.clock = (X.window elapsed).bank X.pub s := by
    rw [← Function.comp_assoc,read]; exact X.loopBank_clock ..
  obtain ⟨t',out,ht',ch,wr,cb,fr⟩ := TimedProcessor.close_complete P X.pub lib mark N X.last chunk live closed
    (some false) X.initial (startBank X) [] sc cr (read ▸ X.loopBank_work s elapsed) meter X.space
  rw [List.append_nil] at ch
  let ordinary := out ∘ TeamClocked.Port.user
  let localBank := ordinary ∘ Processor.endpoint
  obtain ⟨stream,payload,tmp⟩ := endpoint_streams X fr
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  obtain ⟨time,htime,b,endRun,preserve⟩ := TeamSite.Endpoint.close_run P oldLib sg live X.last X.pub z.logged
    fin.block fin.global fin.elapsed X.cap [] [] localBank (fun i => by rw [← fc]; exact congrFun cb i) payload tmp
  rw [show localBank .outgoing = X.base .outgoing from stream] at endRun
  let after := installStacks Processor.endpoint ordinary b
  let full := installStacks TeamClocked.Port.user out after
  have ep := Processor.endpoint_replay P oldLib endRun ordinary rfl
  have post := postlude_run P lib mark ep (by trivial) out
  rw [installStacks_eq (fun _ _ => TeamClocked.Port.user.inj) out ordinary (fun _ => rfl)] at post
  have underlying : full ∘ TeamClocked.Port.user = after :=
    funext fun i => installStacks_at (fun _ _ => TeamClocked.Port.user.inj) out after i
  have route : Processor.RouteReady n X.fields X.primary X.secondary ordinary := by
    dsimp only [ordinary]
    rw [← endpoint_frame X fr]
    exact X.route.installEndpoint localBank
  have hb : RecordBuffer.Holds X.hw₂ (2^e) (X.slots es) (full ∘ TeamClocked.Port.user ∘ Layout.buffer) := by
    have same : full ∘ TeamClocked.Port.user ∘ Layout.buffer = (out ∘ loopPort) ∘ probe ∘ TeamProbeEmit.Port.buffer := by
      funext i
      exact (congrFun underlying (Layout.buffer i)).trans ((installStacks_at Processor.endpoint_injective ordinary b
        (.site (probe (.buffer i)))).trans (preserve (probe (.buffer i))))
    rw [same,Processor.Row.Context.slots,inputFrame]
    exact wr.buffer
  rw [X.guard_frame]
  apply finish X es sg _ body _ ((pre.trans ch).trans post) (underlying ▸ route.installEndpoint b) hb
  change t' ≤ body at ht'
  unfold Processor.Budget.endpoint
  have hc := Nat.mul_le_mul_right (w+1) (show 7*r+40 ≤ 7*r+45 by omega)
  omega

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedRowHalt.lean
section

/-! # The timed physical processor row after its predecessor has halted -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
open private step_unique from OAI.Computability.BorderVNP.PackedScanSpec
open private step_next from OAI.Computability.BorderVNP.RoutingISACallInversion
open private post_step replay_successors from OAI.Computability.BorderVNP.TeamSiteTimedRowStart

/-- Remove a deterministic prefix from a longer trace ending at a halt. -/
private theorem suffix_to_halt {K Q : Type*} [DecidableEq K] {C : StackCode K Q}
    {p n : ℕ} {q a start b last c sign}
    (head : StackRuns C p q a start b) (full : StackRuns C n q a last c) (halt : C last = .halt sign) :
    ∃ t, p+t = n ∧ StackRuns C t start b last c := by
  induction head generalizing n with
  | nil => exact ⟨n,Nat.zero_add _,full⟩
  | cons first _ ih =>
    cases full with
    | nil => cases first <;> simp_all
    | cons second rest =>
      obtain ⟨rfl,rfl⟩ := step_unique first second
      obtain ⟨t,ht,run⟩ := ih rest
      exact ⟨t,by omega,run⟩

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw

private theorem ends_in_postlude {t s s' z z'}
    (run : StackRuns (replay old) t z s z' s') (start : postlude P z.1) : postlude P z'.1 := by
  induction run with
  | nil => exact start
  | @cons q s q' s' _ _ _ step _ ih =>
    apply ih
    exact step_next step (replay_successors (postlude P) (old q.1) q.2 (post_step P lib mark q.1 start))

/-- A halted incoming frame is propagated and checked on the real metered machine,
including bad elapsed clocks, incorrect outgoing frames and failed sorter checks.
The physical prefix and postlude have exactly the original combined tick count. -/
theorem halted_model (elapsed : Word w) (frame : X.frame = .accepted elapsed) :
    Model X [] (some false)
      (Endpoint.haltValid X.last r elapsed X.limit (X.base .outgoing) = true ∧ X.sorted [])
      (X.cost 0 []) := by
  obtain ⟨t,ht,q,out,b,full,halt,valid,checked,sign⟩ := X.halted_model elapsed frame
  obtain ⟨_,_,oldStart,newStart⟩ := decoded_start X []
  have stop : replay old (q,[]) = .halt b := by simp [replay,halt]
  obtain ⟨length,add,tail⟩ := suffix_to_halt oldStart full stop
  have beginPost : postlude P (Processor.Label.block (Q:=Q) (m:=m+1) (g:=g)
      (Endpoint.afterStartup X.last (Startup.result p X.frame X.limit))) := by
    rw [frame]
    by_cases ok : elapsed ≤ X.limit <;> simp [Startup.result,Frame.elapsed,ok,Endpoint.afterStartup,postlude]
  have terminal := ends_in_postlude tail beginPost
  have suffix := postlude_run P lib mark tail beginPost initial
  refine ⟨_,add ▸ ht,.site q,_,b,newStart.trans suffix,?_,valid,?_,sign⟩
  · rw [site_row P lib mark q (fun last sg j pc eq => by subst q; exact terminal),halt]
    rfl
  · intro z
    simpa only [Checked,Processor.Row.Checked,Label.site.injEq] using checked z

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedRowLaw.lean
section

/-! # The timed processor realizes the complete signed endpoint relation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamTapeHandoff TeamLocalClock
open RAMTape.PublicExprMachine
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)
local notation "N" => X.raw.length^25

private theorem cast_model {bits sg pass pass' T T'} (model : Model X bits sg pass T) (eq : pass ↔ pass') (le : T ≤ T') :
    Model X bits sg pass' T' := by
  obtain rfl := propext eq
  obtain ⟨t,ht,q,out,b,rest⟩ := model
  exact ⟨t,ht.trans_le le,q,out,b,rest⟩

/-- The finite physical processor replays every source endpoint on its exact choice
word, starting with its true private timer and checking the entire outgoing frame
and sorter data. -/
theorem forward_all : forward X N := by
  intro es out cert
  unfold Endpoint at cert
  cases hf : X.frame with
  | live word regs elapsed =>
    rw [hf] at cert
    obtain ⟨ok,pc,z,fin,hpc,chunk,finish⟩ := cert
    subst word
    let s : TeamOpcode.State w p r := ⟨pc,regs⟩
    rcases finish with ⟨guard,rfl⟩ | ⟨guard,rfl⟩
    · exact live_model X s z elapsed hf ok es fin none chunk (Or.inl ⟨rfl,congrArg Prod.fst guard⟩)
    · exact live_model X s z elapsed hf ok es fin (some z.pc) chunk (Or.inr ⟨rfl,congrArg Prod.fst guard⟩)
  | accepted elapsed =>
    rw [hf] at cert
    obtain ⟨rfl,safe,rfl⟩ := cert
    apply cast_model X (halted_model X elapsed hf)
    · cases h : X.last <;> simp [TeamSite.Endpoint.haltValid,Processor.Row.Context.guard,h,safe,Frame.halted]
    · unfold budget Processor.Row.Context.cost Processor.Budget.endpoint
      omega

/-- Both directions of the complete physical timed row model hold on arbitrary
raw private data with the timer constructed from the actual site input. -/
theorem models (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    forward X N ∧ supplied X N :=
  ⟨forward_all X,supplied_of_forward X distinct (forward_all X)⟩

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedNativeValue.lean
section

/-! # Equality of the metered and original signed RAM values on every initialized header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP BurstRAM TeamRAM TeamContraction
variable {w p r k a m g : ℕ} {Q Γ : Type}

/-- Substituting the trusted timed library in the actual ISA fetch preserves every
nonzero advance, including on old words guessed from a malformed interval. -/
theorem timedFetch_agreement (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ) (s : TeamOpcode.State w p r) :
    (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).NonzeroAgreement
      (P.fetch pub (TeamSiteEvents.macros lib (N+1)) s) := by
  rw [← TeamOpcode.prepare_action,← TeamOpcode.prepare_action]
  cases (TeamOpcode.prepare P pub s).1 with
  | native cb | sign b pc => exact ⟨Iff.rfl,rfl,fun _ _ _ _ _ => Iff.rfl⟩
  | call j addr len pc =>
    refine ⟨by simp [TeamOpcode.Exit.action],rfl,?_⟩
    intro bs vs next sign hn
    simp only [TeamOpcode.Exit.action,Instr.advance]
    split
    · simp only [Option.map_eq_some_iff,Prod.mk.injEq]
      constructor <;> rintro ⟨sg,hval,hnext,rfl⟩
      · exact ⟨sg,((lib j).timedEval_signed (mark j) (hmark j) N vs bs sg hn).mp hval,hnext,rfl⟩
      · exact ⟨sg,((lib j).timedEval_signed (mark j) (hmark j) N vs bs sg hn).mpr hval,hnext,rfl⟩
    · rfl

/-- For every common input, initial state and chronological resource cutoff, the actual
timed library has the original native value at the inclusive private deadline. -/
theorem nativeValue_timed (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (start : TeamOpcode.State w p r) (size : ℕ) (header : ℕ → Word w) (ticks burst clock : ℕ) :
    nativeValue ⟨P.fetch pub (fun j => (lib j).timedEval (mark j) N),start,size,header⟩ ticks burst clock =
      nativeValue ⟨P.fetch pub (TeamSiteEvents.macros lib (N+1)),start,size,header⟩ ticks burst clock := by
  apply nativeValue_congr_nonzero <;> try rfl
  exact timedFetch_agreement P pub lib mark hmark N

/-- Applied to the actual processor memory image, both sides use the same flattened
input rows and the same generated header, logical ticks, burst cap and private-choice bound. -/
theorem nativeValue_setup_timed {teams e : ℕ} (G : TeamSiteConsistency.Setup teams w p r k a e)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (hlib : G.lib = fun j => (lib j).timedEval (mark j) N) :
    nativeValue G.machine G.limit.val G.cap.val G.privateClock =
      nativeValue {G.machine with program := G.program.fetch G.pub (TeamSiteEvents.macros lib (N+1))}
        G.limit.val G.cap.val G.privateClock := by
  apply nativeValue_congr_nonzero <;> try rfl
  intro s
  change (G.program.fetch G.pub G.lib s).NonzeroAgreement _
  rw [hlib]
  exact timedFetch_agreement G.program G.pub lib mark hmark N s

end TeamSite.Macro

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedScalar.lean
section

/-! # Integer contraction of physical timed teams from their local row laws -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal TeamSiteEvents
open scoped Classical BigOperators

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "physical" => machine P lib mark

/-- The concrete local coefficient expansion and link dictionary yield the original
bounded RAM's exact signed value. At no point must the original private table halt
on an arbitrary string. -/
theorem eventually_installed_value_of_models (hm : ∀ j, (lib j).alphabet.blank ≠ mark j)
    (models : ∀ {n d e w} (X : Row.Site P lib mark n d e w),
      Row.forward X (X.raw.length^25) ∧ Row.supplied X (X.raw.length^25)) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d link e : ℕ) (S : SiteData R r reg k w a)
      (fit : fitsWith physical reg k r w a R link n e) (hr : 0 < r)
      (geo : Geometry r n pc w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ n → 2+e+Nat.clog 2 r ≤ n →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ n → S.block.val ≤ n →
      ∀ (u : Fin (R+1)) pin ext (ibase hbase starbase : ℕ),
        let G := wiringWith physical P S d link n e fit
        let F := G.processorFields u pin ext ibase hbase starbase
        ∀ own : ∀ j, (F.row j).length ≤ 3*S.block.val,
          let M := geo.setup hr P (S.publicWords u) (macros lib (n^25+1))
            ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
          G.value pin ext u = nativeValue M.machine M.limit.val M.cap.val M.privateClock := by
  filter_upwards [eventually_installed_rows_of_models P lib mark models,eventually_wired_value P lib mark,
    eventually_ge_atTop 1] with n rows word positive
  intro R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase G F own M
  let E := Wires.Edge r reg w e (w+1)
  let L := fun (int : E → Bool) (j : Fin r) => installedLeaves P lib mark n (List.ofFn (G.word pin ext int u j))
  let T := geo.setup hr P (S.publicWords u) (fun j => (lib j).timedEval (mark j) (n^25))
    ⟨P.base.entry,S.registers u⟩ (n^25) F.row own
  have dict : LeafDictionary T L := by
    intro int j f reads bs neg
    exact (rows R r w a d link e S fit hr geo hw hd hL hH u pin ext ibase hbase starbase own
      int j f reads bs (some neg)).2 neg rfl
  have hlib : T.lib = macros (fun j => TimedSupply.shadow (n^25) (lib j)) (n^25+1) :=
    (TimedSupply.macros_eq lib mark hm (n^25)).symm
  have budget : max 1 (n^25+1-1) ≤ T.privateClock := by
    change max 1 (n^25+1-1) ≤ n^25
    rw [Nat.add_sub_cancel]
    exact max_le (Nat.pow_pos positive) le_rfl
  have signed := nativeValue_of_leaf_dictionary T L (fun j => TimedSupply.shadow (n^25) (lib j)) (n^25+1) hlib budget dict
  have transfer := Macro.nativeValue_setup_timed T lib mark hm (n^25) rfl
  apply Eq.trans _ (signed.trans transfer)
  unfold Wiring.value
  apply Finset.sum_congr (by ext; simp)
  intro int _
  apply Finset.prod_congr rfl
  intro j _
  have val := word S fit u j pin ext int
  apply val.trans
  rw [TeamContraction.Replay.paths_eq_sum]
  change ∑ z ∈ L int j, TeamTape.haltWeight true z.2 = _
  exact (Finset.sum_attach (L int j) (fun z => TeamTape.haltWeight true z.2)).symm

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteScalarMacro.lean
section

/-! # Native field output from binary multiplicity reports

A single symbol tape scans little-endian exponents for the fixed list of field
elements. Each exponent digit is preceded by a one bit and each exponent ends
with a zero bit. The finite control squares its current base and accumulates
the product. Thus a single deterministic team private call can return the
field value even outside its prime subfield.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open TeamPrivateTape TeamPrivateValue
open scoped BigOperators

/-- Control label for dispatching a fixed field position or scanning its exponent. -/
inductive State (k : ℕ) where
  | visit (remaining : Fin (k+1)) (acc : Fin k)
  | tag (idx base acc : Fin k)
  | bit (idx base acc : Fin k)
  deriving DecidableEq, Fintype

variable (F : Type*) [Field F] [Fintype F]
/-- An ordinal in the fixed enumeration of the coefficient field. -/
abbrev Index (F : Type*) [Fintype F] := Fin (Fintype.card F)
private noncomputable abbrev index (v : F) : Index F := Fintype.equivFin F v
private noncomputable abbrev val (i : Index F) : F := (Fintype.equivFin F).symm i

private def step (next : State (Fintype.card F)) (sym : Fin 1 → Option Bool) (right : Bool) :
    TapeChoice (State (Fintype.card F)) (Option Bool) 1 :=
  .one ⟨next,sym,fun _ => if right then some true else none⟩

/-- The finite native symbol table, with no private guesses. -/
noncomputable def table : TapeTable (State (Fintype.card F)) (Option Bool) 1
  | .visit j a, sym => if h : j.val = 0 then .halt true false else
      let i : Index F := ⟨j.val-1,by have := j.isLt; omega⟩
      step F (.tag i i a) sym false
  | .tag i b a, sym => match sym 0 with
    | none => .halt false false
    | some false => step F (.visit i.castSucc a) sym true
    | some true => step F (.bit i b a) sym true
  | .bit i b a, sym => match sym 0 with
    | none => .halt false false
    | some use => step F (.tag i (index F ((val F b)^2))
        (if use then index F (val F a * val F b) else a)) sym true

/-- Only a successful end of the field-position loop returns its accumulated scalar. -/
noncomputable def output : FieldSelect.Return (State (Fintype.card F)) (Option Bool) F 1
  | .visit _ a, _, _ => val F a
  | _, _, _ => 0

/-- The common fixed team private routine, with one input tape and three symbol tracks. -/
noncomputable def routine : TeamSite.Macro (State (Fintype.card F)) (Option Bool) 1 (Fintype.card (Option Bool)) :=
  ⟨Alphabet.ofFintype none,some,0,table F,.visit (Fin.last _) (index F 1)⟩

/-- Delimit all the digits of a single exponent; the resulting bits can be
concatenated and padded to whole addressed RAM words. -/
def encode : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: encode bs

/-- Exactly two payload bits per digit and one end marker. -/
theorem encode_length (bs : List Bool) : (encode bs).length = 2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encode,ih]; omega

/-- Tape contents at the current input head. All already-scanned cells stay behind it. -/
private def view (left : List (Option Bool)) (xs : List Bool) : Fin 1 → SymbolTape (Option Bool) :=
  fun _ => ⟨left,(xs.map some).head?.getD none,(xs.map some).tail⟩

omit [Field F] in
private theorem stay_view (q : State (Fintype.card F)) (left : List (Option Bool)) (xs : List Bool) :
    (⟨q,fun i => (view left xs i).head,fun _ => none⟩ : TapeCommand _ _ _).apply none (view left xs) =
      view left xs := rfl

private theorem read_value (i : Index F) (bs extra : List Bool) (left : List (Option Bool))
    (a b : F) (fuel : ℕ) (choices : List Bool) :
    FieldSelect.nativeReturn (table F) none (output F) (2*bs.length+1+fuel) (.tag i (index F b) (index F a))
      (view left (encode bs ++ extra)) choices =
    FieldSelect.nativeReturn (table F) none (output F) fuel (.visit i.castSucc (index F (a*b^FieldPowers.digits bs)))
      (view ((encode bs).reverse.map some ++ left) extra) choices := by
  induction bs generalizing a b left with
  | nil =>
    rw [show 2*List.length ([] : List Bool)+1+fuel = fuel+1 by simp; omega]
    simp only [encode,List.cons_append,List.nil_append,FieldSelect.nativeReturn,table,view,step,List.map_cons,
      List.head?_cons,Option.getD_some,ite_true,FieldPowers.digits,pow_zero,mul_one,List.reverse_cons,
      List.reverse_nil,List.map_nil,List.nil_append]
    rfl
  | cons use bs ih =>
    rw [show 2*(use::bs).length+1+fuel = (2*bs.length+1+fuel)+1+1 by simp; omega]
    simp only [encode,List.cons_append,FieldSelect.nativeReturn,table,step,view,List.map_cons,List.head?_cons,
      Option.getD_some,ite_true,Equiv.symm_apply_apply]
    change FieldSelect.nativeReturn (table F) none (output F) (2*bs.length+1+fuel) (.tag i (index F (b^2)) (if use then index F (a*b) else index F a))
      (view (some use::some true::left) (encode bs++extra)) choices = _
    have power : (if use then a*b else a)*(b^2)^FieldPowers.digits bs = a*b^FieldPowers.digits (use::bs) := by
      cases use <;> simp [FieldPowers.digits,pow_add,pow_mul,mul_assoc]
    have lab : (if use then index F (a*b) else index F a) = index F (if use then a*b else a) := by cases use <;> rfl
    rw [lab,ih,power]
    simp only [List.reverse_cons,List.map_append,List.append_assoc]
    rfl

/-- Data and exact native time for a finite prefix of the field-position loop,
enumerated from the highest numbered position down. -/
def packet (counts : Index F → List Bool) : (j : ℕ) → j ≤ Fintype.card F → List Bool
  | 0, _ => []
  | j+1, h => encode (counts ⟨j,by omega⟩) ++ packet counts j (by omega)

private theorem visit_value (counts : Index F → List Bool) (j : ℕ) (hj : j ≤ Fintype.card F)
    (left : List (Option Bool)) (pad : List Bool) (a : F) (slack : ℕ) (choices : List Bool) :
    FieldSelect.nativeReturn (table F) none (output F) ((packet F counts j hj).length+j+1+slack)
      (.visit ⟨j,by omega⟩ (index F a)) (view left (packet F counts j hj ++ pad)) choices =
      if choices.isEmpty then some (a * ∏ i : Fin j, val F (i.castLE hj)^FieldPowers.digits (counts (i.castLE hj))) else none := by
  induction j generalizing a left with
  | zero =>
    simp only [packet,List.length_nil,zero_add,List.nil_append]
    rw [show 1+slack=slack+1 by omega]
    simp [FieldSelect.nativeReturn,table,output,index,val]
  | succ j ih =>
    let i : Index F := ⟨j,by omega⟩
    let prev : j ≤ Fintype.card F := by omega
    let bs := counts i
    let rest := packet F counts j prev
    let fuel := rest.length+j+1+slack
    change FieldSelect.nativeReturn (table F) none (output F) ((encode bs ++ rest).length+(j+1)+1+slack)
      (.visit i.succ (index F a)) (view left ((encode bs ++ rest)++pad)) choices = _
    rw [show (encode bs++rest).length+(j+1)+1+slack = (2*bs.length+1+fuel)+1 by rw [List.length_append,encode_length]; dsimp [fuel]; omega]
    simp only [FieldSelect.nativeReturn,table,Fin.val_succ,Nat.succ_ne_zero,dite_false,Nat.add_sub_cancel,
      step,Bool.false_eq_true,ite_false,stay_view,List.append_assoc,Fin.eta]
    rw [show i = index F (val F i) from ((Fintype.equivFin F).apply_symm_apply i).symm] at ⊢
    rw [read_value]
    simp only [index,val,Equiv.apply_symm_apply]
    change FieldSelect.nativeReturn (table F) none (output F) ((packet F counts j prev).length+j+1+slack)
      (.visit ⟨j,by omega⟩ (index F (a*val F i^FieldPowers.digits bs))) (view _ (packet F counts j prev++pad)) choices = _
    rw [ih,Fin.prod_univ_castSucc]
    by_cases hh : choices.isEmpty
    · simp only [hh,ite_true,Option.some.injEq]
      let z := ∏ k : Fin j, val F (k.castLE prev)^FieldPowers.digits (counts (k.castLE prev))
      change a * val F i ^ FieldPowers.digits bs * z = a * (z * val F i ^ FieldPowers.digits bs)
      rw [mul_assoc,mul_comm (val F i^FieldPowers.digits bs) z]
    · simp [hh]

/-- On its literal, whole-word-padded private input the field routine has one
choice string and returns the true product, in time linear in the payload. -/
theorem native_value (counts : Index F → List Bool) (pad : List Bool) (slack : ℕ) (choices : List Bool) :
    let raw := packet F counts (Fintype.card F) le_rfl
    FieldSelect.nativeReturn (routine F).table (routine F).alphabet.blank (output F)
      (raw.length+Fintype.card F+1+slack) (routine F).start (input none some 0 (raw++pad)) choices =
      if choices.isEmpty then some (∏ i, val F i ^ FieldPowers.digits (counts i)) else none := by
  intro raw
  have he : input none some (0 : Fin 1) (raw++pad) = view [] (raw++pad) := by
    funext i
    have hi : i=0 := Subsingleton.elim ..
    simp [input,view,hi]
  rw [he]
  have h := visit_value F counts (Fintype.card F) le_rfl [] pad 1 slack choices
  have idx : (⟨Fintype.card F,by omega⟩ : Fin (Fintype.card F+1)) = Fin.last _ := Fin.ext rfl
  rw [idx] at h
  simpa only [routine,Alphabet.ofFintype,raw,one_mul,Fin.castLE_refl] using h

/-- Number of class dispatch steps still possible. Each non-dispatch step
consumes one input bit or stops immediately at the blank. -/
def remaining {k : ℕ} : State k → ℕ
  | .visit j _ => j.val
  | .tag i _ _ | .bit i _ _ => i.val

private theorem bounded_view (fuel : ℕ) (q : State (Fintype.card F))
    (left : List (Option Bool)) (xs : List Bool) (budget : xs.length + remaining q < fuel) :
    TapeStops (table F) none fuel q (view left xs) := by
  induction fuel generalizing q left xs with
  | zero => omega
  | succ fuel ih =>
    cases q with
    | visit j a =>
      by_cases h : j.val = 0
      · simp [TapeStops,table,h]
      · simp only [TapeStops,table,h,dite_false,step,Bool.false_eq_true,ite_false,stay_view]
        apply ih
        simp only [remaining] at budget ⊢
        omega
    | tag i b a =>
      cases xs with
      | nil => simp [TapeStops,table,view]
      | cons x xs =>
        cases x <;> simp only [TapeStops,table,view,List.map_cons,List.head?_cons,Option.getD_some,
          step,ite_true] <;> apply ih _ (some _::left) xs <;> simp only [List.length_cons,remaining,Fin.val_castSucc] at budget ⊢ <;> omega
    | bit i b a =>
      cases xs with
      | nil => simp [TapeStops,table,view]
      | cons x xs =>
        simp only [TapeStops,table,view,List.map_cons,List.head?_cons,Option.getD_some,step,ite_true]
        apply ih _ (some x::left) xs
        simp only [List.length_cons,remaining] at budget ⊢
        omega

/-- Every raw input burst, including a malformed exponent record, halts within
one transition per input bit plus a fixed number of class dispatches. -/
theorem bounded {w : ℕ} (vs : List (VPVNP.BurstRAM.Word w)) (fuel : ℕ)
    (fits : (TeamPrivateCall.inputBits vs).length + Fintype.card F < fuel) :
    (routine F).bounded fuel vs := by
  let xs := TeamPrivateCall.inputBits vs
  have he : input none some (0 : Fin 1) xs = view [] xs := by
    funext i
    have hi : i=0 := Subsingleton.elim ..
    simp [input,view,hi]
  change TapeStops (table F) none fuel (.visit (Fin.last _) (index F 1)) (input none some 0 xs)
  rw [he]
  exact bounded_view F fuel _ [] xs fits

omit [Field F] in
/-- If every reported scalar count has the same bit width, the entire encoded
argument length is linear in that width at fixed field, even with zero scalars. -/
theorem packet_length (counts : Index F → List Bool) (w : ℕ) (h : ∀ i, (counts i).length = w) :
    ∀ j (hj : j ≤ Fintype.card F), (packet F counts j hj).length = j*(2*w+1) := by
  intro j
  induction j with
  | zero => intro _; simp [packet]
  | succ j ih => intro hj; rw [packet,List.length_append,encode_length,h,ih]; ring

end FieldScalar

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALengthColumns.lean
section

/-! # Reading every public column sum without modular overflow

A checked column starts with the supplied total as its residual. Each row
deducts its actual declared word, rejecting an underflow before subtraction.
At the end the residual must be zero. This checks even adversarial declarations
whose mathematical column sums exceed the representable word range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

/-- Load the declared-row base and derive the number of rows from the table shape. -/
def columnSetup : Code := .block [field 58 1, field 59 2, field 57 4,
  .binary .div 59 59 57, .constant 56 0]

/-- Initialize the current row and read the claimed total for this column. -/
def columnStart : Code := .block [field 62 3, .binary .add 62 62 56, .load 61 62,
  .constant 60 0, .constant 63 1]

/-- Deduct a row word from the residual only after checking underflow. -/
def debit : Code := .ifLt 61 62 (.seq (.constant 61 0) .reject) (.binary .sub 61 61 62)

/-- Load a row-major entry and decrement the residual. -/
def columnEntry : Code := .block [.binary .mul 62 60 57, .binary .add 62 62 56,
  .binary .add 62 58 62, .load 62 62, debit, .binary .add 60 60 63]

/-- Require the final residual to vanish, then proceed to the next column. -/
def columnEnd : Code := .block [.constant 62 0, requireEq 61 62, .binary .add 56 56 63]

/-- Check one column from the public declaration. -/
def columnBody : Code := .seq columnStart (.seq (.whileLt 60 59 columnEntry) columnEnd)

/-- Check the public totals against all the declared row entries. -/
def columns : Code := .seq columnSetup (.whileLt 56 57 columnBody)

/-- Sum of the first rows in one column of a physical row-major array. -/
def columnPrefix (l : Layout) (mem : ℕ → ℕ) (j k : ℕ) : ℕ :=
  ∑ r ∈ range k, mem (l.claimed + (r*l.coordinates+j))

/-- Each supplied total is the ordinary natural sum of the declared column. -/
def ColumnsAgree (l : Layout) (mem : ℕ → ℕ) (R : ℕ) : Prop :=
  ∀ j < l.coordinates, mem (l.totals+j) = columnPrefix l mem j R

/-- Register values retained while checking successive columns. -/
structure ColumnState (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j : ℕ) (z : NatState) : Prop where
  /-- Input memory and caller registers survive. -/
  kept : Kept regs mem z
  /-- Column counter. -/
  column : z.reg 56 = j
  /-- Number of columns. -/
  dim : z.reg 57 = l.coordinates
  /-- Beginning of the declared row array. -/
  base : z.reg 58 = l.claimed
  /-- Number of rows. -/
  rows : z.reg 59 = R

private structure Residual (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j k : ℕ) (z : NatState) : Prop where
  state : ColumnState regs mem l R j z
  row : z.reg 60 = k
  remaining : z.reg 61 = mem (l.totals+j) - columnPrefix l mem j k
  one : z.reg 63 = 1

private theorem debit_eval (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.evalNat p mem reg = Function.update reg 61 (reg 61-reg 62) := by
  by_cases h : reg 61 < reg 62
  · simp [debit,Code.evalNat,h,Nat.sub_eq_zero_of_le h.le]
  · simp [debit,Code.evalNat,addressOp,h]

private theorem debit_safe {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.safeReadOnly w p mem reg ↔ reg 62 ≤ reg 61 := by
  by_cases h : reg 61 < reg 62 <;> simp [debit,Code.safeReadOnly,addressOpFits,h]

private theorem debit_fit {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ) :
    debit.relaxReject.safeReadOnly w p mem reg := by
  by_cases h : reg 61 < reg 62 <;> simp [debit,Code.relaxReject,Code.safeReadOnly,addressOpFits,h]
  omega

private theorem columnPrefix_succ (l : Layout) (mem : ℕ → ℕ) (j k : ℕ) :
    columnPrefix l mem j (k+1) = columnPrefix l mem j k + mem (l.claimed+(k*l.coordinates+j)) :=
  sum_range_succ ..

private theorem residual_exact (l : Layout) (mem : ℕ → ℕ) (j R : ℕ) :
    ((∀ k < R, mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k) ∧
     mem (l.totals+j)-columnPrefix l mem j R = 0) ↔
    mem (l.totals+j) = columnPrefix l mem j R := by
  have mono {k r : ℕ} (h : k ≤ r) : columnPrefix l mem j k ≤ columnPrefix l mem j r :=
    Finset.sum_le_sum_of_subset (range_mono h)
  constructor
  · rintro ⟨ok,zero⟩
    have bound (k : ℕ) (hk : k ≤ R) : columnPrefix l mem j k ≤ mem (l.totals+j) := by
      induction k with
      | zero => simp [columnPrefix]
      | succ k ih =>
        have b := ih (by omega)
        have e := ok k (by omega)
        rw [columnPrefix_succ]
        omega
    have := bound R le_rfl
    omega
  · intro eq
    refine ⟨fun k hk => ?_, by omega⟩
    have b := mono (show k+1 ≤ R from hk)
    rw [columnPrefix_succ] at b
    omega

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem column_entry_test (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j k : ℕ)
    (t : Bank w) (mt : Memory w) (hs : Residual regs mem l R j k (.ofWords t mt))
    (hj : j < l.coordinates) (hk : k < R) (area : l.claimed+R*l.coordinates ≤ 2^w) :
    TestRun pub mac columnEntry t mt columnEntry.slots
      (mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k)
      (Residual regs mem l R j (k+1)) := by
  have indexLt : k*l.coordinates+j < R*l.coordinates := by
    calc _ < (k+1)*l.coordinates := by rw [Nat.add_mul]; omega
         _ ≤ _ := Nat.mul_le_mul_right _ hk
  have ptr : l.claimed+(k*l.coordinates+j) < 2^w := by omega
  have key : k*l.coordinates+j < 2^w := by omega
  have mul : k*l.coordinates < 2^w := by omega
  have h56 : readings t 56 = j := hs.state.column
  have h57 : readings t 57 = l.coordinates := hs.state.dim
  have h58 : readings t 58 = l.claimed := hs.state.base
  have h59 : readings t 59 = R := hs.state.rows
  have h60 : readings t 60 = k := hs.row
  have h61 : readings t 61 = mem (l.totals+j)-columnPrefix l mem j k := hs.remaining
  have h63 : readings t 63 = 1 := hs.one
  have hm : readings mt = mem := hs.state.kept.1
  have inc : k+1 < 2^w := lt_of_le_of_lt hk (by rw [← h59]; exact (t 59).isLt)
  apply readTest _ t mt _ _ (by decide)
  · change (Code.block [.binary .mul 62 60 57, .binary .add 62 62 56, .binary .add 62 58 62,
      .load 62 62, debit.relaxReject, .binary .add 60 60 63]).safeReadOnly _ _ _ _
    simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,debit_fit,
      debit_eval,Code.evalNat,addressOp,addressOpFits,h56,h57,h58,h60,h63,ptr,key,mul,inc]
  · simp (config := {decide := true}) [columnEntry,Code.block,Code.safeReadOnly,debit_safe,debit_eval,
      Code.evalNat,addressOp,addressOpFits,h56,h57,h58,h60,h61,h63,hm,ptr,key,mul,inc]
  · refine ⟨⟨keptEval _ _ (by decide) hs.state.kept,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [columnEntry,Code.block,debit_eval,Code.evalNat,addressOp,
        h56,h57,h58,h59,h60,h61,h63,hm,columnPrefix_succ,Nat.sub_sub]

/-- Physical ticks allowed for the setup, entry loop and final comparison of one column. -/
def columnCost (R : ℕ) := columnStart.slots + (R*(columnEntry.slots+1)+1) + columnEnd.slots

private theorem column_test (regs : Reg → ℕ) (mem : ℕ → ℕ) (l : Layout) (R j : ℕ)
    (t : Bank w) (mt : Memory w) (hs : ColumnState regs mem l R j (.ofWords t mt))
    (hf : Fits w (readings pub) mem) (layoutEq : l = layout (readings pub) mem)
    (shape : l.entries = R*l.coordinates) (hj : j < l.coordinates) :
    TestRun pub mac columnBody t mt (columnCost R)
      (mem (l.totals+j) = columnPrefix l mem j R) (ColumnState regs mem l R (j+1)) := by
  let I := Residual regs mem l R j
  let good k := mem (l.claimed+(k*l.coordinates+j)) ≤ mem (l.totals+j)-columnPrefix l mem j k
  have hm : readings mt = mem := hs.kept.1
  have h56 : readings t 56 = j := hs.column
  have h57 : readings t 57 = l.coordinates := hs.dim
  have h58 : readings t 58 = l.claimed := hs.base
  have h59 : readings t 59 = R := hs.rows
  have fw := hf.primary
  have hw : 1 < 2^w := by omega
  have fitTotal := hf.totals
  rw [← layoutEq] at fitTotal
  have addr : l.totals+j < 2^w := by omega
  have ptr : mem (frameField (readings pub) mem 63+3) = l.totals := by rw [layoutEq]; rfl
  have read (z : Reg → ℕ) := fieldSafe 62 (3 : Word 8) (readings pub) mem z hf.primary
    (by change frameField (readings pub) mem 63+3 < 2^w; have := hf.header; omega)
  have start : TestRun pub mac columnStart t mt columnStart.slots True (I 0) := by
    apply readTest _ t mt _ _ (by decide)
    · change columnStart.safeReadOnly _ _ _ _
      simp (config := {decide := true}) [columnStart,Code.block,Code.safeReadOnly,fieldValue,
        hm,read,addressOpFits,ptr,h56,addr,hw]
    · simp (config := {decide := true}) [columnStart,Code.block,Code.safeReadOnly,fieldValue,
        hm,read,addressOpFits,ptr,h56,addr,hw]
    · refine ⟨⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnStart,Code.block,Code.evalNat,fieldValue,hm,ptr,addressOp,
          h56,h57,h58,h59,columnPrefix]
  have area := hf.claimed
  rw [← layoutEq,shape] at area
  have loop (u : Bank w) (mu : Memory w) (hi : I 0 (.ofWords u mu)) :
      TestRun pub mac (.whileLt 60 59 columnEntry) u mu (R*(columnEntry.slots+1)+1)
        (∀ k < R, good k) (I R) := by
    apply (test_counted_loop 60 59 columnEntry R (fun _ => columnEntry.slots) good I
      (fun _ _ hz => ⟨hz.row,hz.state.rows⟩)
      (fun k hk u mu h => column_entry_test regs mem l R j k u mu h hj hk area) 0 (Nat.zero_le _)
      u mu hi).mono (by simp) (by simp) (fun _ hz => hz)
  have finish (u : Bank w) (mu : Memory w) (hi : I R (.ofWords u mu)) :
      TestRun pub mac columnEnd u mu columnEnd.slots (mem (l.totals+j)-columnPrefix l mem j R = 0)
        (ColumnState regs mem l R (j+1)) := by
    have q56 : readings u 56 = j := hi.state.column
    have q61 : readings u 61 = mem (l.totals+j)-columnPrefix l mem j R := hi.remaining
    have q63 : readings u 63 = 1 := hi.one
    have inc : j+1 < 2^w := lt_of_le_of_lt hj (by rw [← h57]; exact (t 57).isLt)
    have ev (z : Reg → ℕ) : (requireEq 61 62).evalNat (readings pub) (readings mu) z = z := by
      simp [requireEq,Code.evalNat]
    have req (z : Reg → ℕ) :
        (requireEq 61 62).safeReadOnly w (readings pub) (readings mu) z ↔ z 61 = z 62 := by
      simp [requireEq,Code.safeReadOnly]
    have relax (z : Reg → ℕ) : (requireEq 61 62).relaxReject.safeReadOnly w (readings pub) (readings mu) z := by
      simp [requireEq,Code.relaxReject,Code.safeReadOnly]
    apply readTest _ u mu _ _ (by decide)
    · change (Code.block [.constant 62 0, (requireEq 61 62).relaxReject, .binary .add 56 56 63]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,relax,Code.evalNat_relaxReject,ev,
        Code.evalNat,addressOpFits,q56,q63,inc]
    · simp (config := {decide := true}) [columnEnd,Code.block,Code.safeReadOnly,req,ev,Code.evalNat,
        addressOpFits,q56,q61,q63,inc]
    · refine ⟨keptEval _ _ (by decide) hi.state.kept,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnEnd,Code.block,ev,Code.evalNat,addressOp,q56,q63] <;>
          first | exact hi.state.dim | exact hi.state.base | exact hi.state.rows
  apply (start.seq fun u mu hi => (loop u mu hi).seq finish).mono
  · simp [columnCost,Nat.add_assoc]
  · simpa only [true_and] using residual_exact l mem j R
  · exact fun _ hp => hp

/-- The actual nested native loop recomputes and verifies every declared column
total. The address and shape hypotheses concern public lengths only. No fit bound
is assumed on the natural sum of adversarial row words. -/
theorem columns_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) (R : ℕ)
    (shape : (layout (readings pub) (readings m)).entries = R*(layout (readings pub) (readings m)).coordinates)
    (positive : 0 < (layout (readings pub) (readings m)).coordinates) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac columns s m (columnSetup.slots+l.coordinates*(columnCost R+1)+1)
      (ColumnsAgree l (readings m) R) (Kept (readings s) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let l := layout p mem
  let I := ColumnState (readings s) mem l R
  let ok j := mem (l.totals+j) = columnPrefix l mem j R
  have fieldOk (d : Reg) (f : Word 8) (hf : f.val ≤ 5) (z : Reg → ℕ) :=
    fieldSafe d f p mem z fit.primary (by have := fit.header; change frameField p mem 63+5 < _ at this; omega)
  have f1 := fieldOk 58 1 (by decide)
  have f2 := fieldOk 59 2 (by decide)
  have f4 := fieldOk 57 4 (by decide)
  have p1 : mem (frameField p mem 63+1) = l.claimed := rfl
  have p2 : mem (frameField p mem 63+2) = l.entries := rfl
  have p4 : mem (frameField p mem 63+4) = l.coordinates := rfl
  have pos : 0 < l.coordinates := positive
  have div : l.entries/l.coordinates = R := by rw [shape]; exact Nat.mul_div_left _ pos
  have keep : Kept (readings s) mem (.ofWords s m) := ⟨rfl,fun _ _ => rfl⟩
  have setup : TestRun pub mac columnSetup s m columnSetup.slots True (I 0) := by
    apply readTest _ s m _ _ (by decide)
    · change columnSetup.safeReadOnly w p mem (readings s)
      simp (config := {decide := true}) [columnSetup,Code.block,Code.safeReadOnly,f1,f2,f4,fieldValue,p4,
        addressOpFits,pos]
    · change columnSetup.safeReadOnly w p mem (readings s) ↔ True
      simp (config := {decide := true}) [columnSetup,Code.block,Code.safeReadOnly,f1,f2,f4,fieldValue,p4,
        addressOpFits,pos]
    · change I 0 ⟨columnSetup.evalNat p mem (readings s), mem⟩
      refine ⟨keptEval _ _ (by decide) keep,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [columnSetup,Code.block,Code.evalNat,fieldValue,p1,p2,p4,addressOp,div]
  apply (setup.seq fun t mt hi => test_counted_loop 56 57 columnBody l.coordinates (fun _ => columnCost R)
    ok I (fun _ _ h => ⟨h.column,h.dim⟩)
    (fun j hj t mt h => column_test (readings s) mem l R j t mt h fit rfl shape hj)
    0 (Nat.zero_le _) t mt hi).mono
  · simp [l,p,mem,Nat.add_assoc]
  · simp [ColumnsAgree,l,p,mem,ok]
  · exact fun _ hz => hz.kept

/-- Public global checks used independently of a team's local row comparisons. -/
def publicMinimum : Code := .seq columns minimum

/-- Both loops run on arbitrary declaration words, checking exact natural totals
and the least minimizing coordinate without trusting any supplied total. -/
theorem publicMinimum_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) (R : ℕ)
    (shape : (layout (readings pub) (readings m)).entries = R*(layout (readings pub) (readings m)).coordinates)
    (positive : 0 < (layout (readings pub) (readings m)).coordinates) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac publicMinimum s m
      (columnSetup.slots+l.coordinates*(columnCost R+1)+1 +
       (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2))
      (ColumnsAgree l (readings m) R ∧ Least l (readings m)) (Kept (readings s) (readings m)) := by
  apply (columns_run s m fit R shape positive).seq
  intro t mt kept
  have hm : readings mt = readings m := kept.1
  apply (minimum_run (mac := mac) t mt (hm ▸ fit)).mono (by rw [hm]) (by rw [hm]) ?_
  intro z hz
  exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReturningRange.lean
section

/-! # Overflow rejection implies natural bounds on each actually returned operand stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM RoutingISA
open private recordsAt_congr from OAI.Computability.BorderVNP.GeometryAdvicePrepareGather

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Every intermediate addition in a returning scatter passed its actual overflow
check. Consequently even a guessed stream that has not been authenticated elsewhere
has a genuinely bounded natural subtotal at every address whenever the loop returns. -/
theorem loop_return_guards (rs : List (ℕ × ℕ)) {s t : Bank w} {m mt : Memory w} {es}
    {base dim p stop : ℕ} (loaded : Loaded s base dim p stop)
    (span : p+2*rs.length=stop) (separate : Separate base dim p stop) (records : RecordsAt m p rs)
    (run : Runs pub mac (.whileLt 50 51 body) s m es t mt) :
    (∀ r ∈ rs, r.1<dim) ∧ ∀ a, (m a).val+incrementAt base a rs < 2^w := by
  induction rs generalizing s m p es with
  | nil => simp [incrementAt]
  | cons r rs ih =>
    rcases r with ⟨i,v⟩
    obtain ⟨coord,inc,tail⟩ := records
    obtain ⟨hb,hd,hp,he,one⟩ := loaded
    have hs : stop < 2^w := he ▸ (s 51).isLt
    have more : s 50 < s 51 := by
      change (s 50).val < (s 51).val
      simp only [List.length_cons] at span
      omega
    cases run with
    | atom bad _ _ => cases bad
    | whileDone done => exact (done more).elim
    | whileStep _ first rest =>
      have guards := body_guards first
      have ptr : (s 50+s 63).val=p+1 := by
        rw [Fin.val_add,hp,one,Nat.mod_eq_of_lt]
        simp only [List.length_cons] at span
        omega
      have bounded : base+i < 2^w := by simpa only [hb,hp,coord] using guards.2.2.1
      have addr : (s 48 + m (s 50).val).val=base+i := by rw [Fin.val_add,hp,hb,coord,Nat.mod_eq_of_lt bounded]
      have noWrap : (m (base+i)).val+v < 2^w := by simpa only [ptr,addr,inc] using guards.2.2.2
      have hi : i<dim := by
        have test : (m (s 50).val).val < (s 49).val := guards.2.1
        rwa [hp,hd,coord] at test
      have len : p+2+2*rs.length=stop := by simp only [List.length_cons] at span; omega
      obtain ⟨_,u,step,next,_,_⟩ := body_runs pub mac s m ⟨hb,hd,hp,he,one⟩ (by omega) hi bounded noWrap coord inc
      obtain ⟨_,eq,bank⟩ := first.unique_of_deterministic (by decide) step
      rw [eq,bank] at rest
      let m' := Function.update m (base+i) (m (base+i)+m (p+1))
      have intact : RecordsAt m' (p+2) rs := recordsAt_congr m m' rs _ tail (fun a lo top => by
        have off := separate i hi
        have other : a≠base+i := by omega
        simp [m',other])
      have continued : Separate base dim (p+2) stop := by
        intro j hj
        have off := separate j hj
        omega
      obtain ⟨remaining,total⟩ := ih next len continued intact rest
      refine ⟨?_,?_⟩
      · intro r mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact hi
        · exact remaining r later
      intro a
      by_cases same : a=base+i
      · subst a
        have add : (m (base+i)+m (p+1)).val=(m (base+i)).val+v := by
          rw [Fin.val_add,inc,Nat.mod_eq_of_lt noWrap]
        simpa [m',incrementAt,add,Nat.add_assoc] using total (base+i)
      · simpa [m',incrementAt,same,Ne.symm same] using total a

/-- Returning through the whole scatter includes a returning guarded loop. -/
theorem scatter_return_guards (rs : List (ℕ × ℕ)) {s t : Bank w} {m mt : Memory w} {es}
    {base dim p stop : ℕ} (loaded : Loaded s base dim p stop)
    (span : p+2*rs.length=stop) (separate : Separate base dim p stop) (records : RecordsAt m p rs)
    (run : Runs pub mac scatter s m es t mt) :
    (∀ r ∈ rs, r.1<dim) ∧ ∀ a, (m a).val+incrementAt base a rs < 2^w := by
  cases run with
  | atom bad _ _ => cases bad
  | seq first _ => exact loop_return_guards rs loaded span separate records first

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TransmissionSenderCount.lean
section

/-! # Counting histories when the physical sender words are read-only -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ}

/-- A protected origin and exterior region make the acceptance of the sender comparisons
independent of the locally guessed slots. Hence either all fixed-width words return,
one history per word, or the physical source/link comparison rejects them all. -/
theorem senderWords_card {f : BroadcastFrame} (rows : ℕ → Range w) (pub : Arg → Word w)
    (m : Memory w) (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (sep : ∀ i < (directoryFrame pub m 13).val, (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (peer : ∀ i < (directoryFrame pub m 13).val, (rows i).teamB.val < f.teams)
    (protectedReads : ∀ k < (directoryFrame pub m 13).val,
      (rows k).selected (directoryFrame pub m 0) = some (some .sendData) → ∀ j < (rows k).width.val,
        ∀ i < k, (rows i).protectsCell (directoryFrame pub m 0) ((rows k).source.val+j) ∧
          (rows i).protectsCell (directoryFrame pub m 0) ((rows k).senderAddress pub m j)) :
    let team := directoryFrame pub m 0
    let count := (directoryFrame pub m 13).val
    Nat.card (SenderWords rows pub m) =
      if ∀ i < count, (rows i).senderMatches team pub m then 2 ^ choiceOffset rows team count else 0 := by
  let team := directoryFrame pub m 0
  let count := (directoryFrame pub m 13).val
  let WordBits := Fin (choiceOffset rows team count) → Bool
  have ht : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using frame.1
  have iffCheck (b : WordBits) (i : ℕ) (hi : i < count) :
      (rows i).senderMatches team pub
        (tableMemory rows team pub m (decodeChoices rows team (List.ofFn b)) i) ↔
        (rows i).senderMatches team pub m :=
    table_senderMatches_stable rows team pub m _ i frame fit ht
      (fun j hj => sep j (hj.trans hi)) (peer i hi) (protectedReads i hi)
  dsimp only
  by_cases ok : ∀ i < count, (rows i).senderMatches team pub m
  · rw [ite_eq_left ok]
    let allWords : WordBits ≃ SenderWords rows pub m := {
      toFun := fun b => ⟨b, fun i hi => (iffCheck b i hi).mpr (ok i hi)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [← Nat.card_congr allWords, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [ite_eq_right ok]
    exact Nat.card_eq_zero.mpr (.inl ⟨fun b => ok (fun i hi => (iffCheck b.val i hi).mp (b.property i hi))⟩)

/-- The same all-or-none count on native returning traces of the constructed schedule.
In the passing case every history has positive sign and its private slot assignment is
recorded exactly once by `image_sender_equiv`. -/
theorem image_return_card {l : TableLayout} {row : ℕ → TableRow}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m))
    (al : l.Allocated w) (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (directory : ∀ i < l.count, (tableRange l m i).directorySeparated (directoryFrame pub m 0) l)
    (sep : ∀ i < l.count, (tableRange l m i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (sourceFit : ∀ i < l.count, (tableRange l m i).selected (directoryFrame pub m 0) = some (some .sendData) →
      (tableRange l m i).source.val+(tableRange l m i).width.val ≤ 2^w)
    (protectedReads : ∀ k < l.count,
      (tableRange l m k).selected (directoryFrame pub m 0) = some (some .sendData) →
      ∀ j < (tableRange l m k).width.val, ∀ i < k,
        (tableRange l m i).protectsCell (directoryFrame pub m 0) ((tableRange l m k).source.val+j) ∧
        (tableRange l m i).protectsCell (directoryFrame pub m 0) ((tableRange l m k).senderAddress pub m j)) :
    let team := directoryFrame pub m 0
    let rows := tableRange l m
    Nat.card (TableReturn pub macros s m) =
      if ∀ i < l.count, (rows i).senderMatches team pub m then 2 ^ choiceOffset rows team l.count else 0 := by
  obtain ⟨E, _⟩ := image_sender_equiv image al rowsFit initial pub macros s hf loaded f frame fit teams capacity
    directory sep sourceFit
  rw [← Nat.card_congr E]
  have count := image_count image al pub hf loaded
  have inside {i : ℕ} (hi : i < (directoryFrame pub m 13).val) : i < l.count := count ▸ hi
  simpa only [count] using senderWords_card (tableRange l m) pub m frame fit
    (fun i hi => sep i (inside hi))
    (fun _ hi => (ScheduledRange.of_table image al rowsFit initial f teams (inside hi)).second)
    (fun i hi => protectedReads i (inside hi))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end
