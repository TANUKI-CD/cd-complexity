-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TransmissionISA
import OAI.Computability.BorderVNP.TeamLocalClockStartupExact

-- OAI/Computability/BorderVNP/TeamSiteEndpointRuns.lean
section

/-!
# Exact physical endpoint bounds and record-buffer preservation

A computed processor exit uses its actual register words and the candidate
already present on its incident successor port. Validation preserves every
stack of the signed instruction loop, including the records still to be sorted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamLocalClock TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

private theorem finish_ready (base : Stacks (Port r k d)) (core : Stacks (TeamLocalClock.Port r k))
    (hclock : ∀ i, base (.site (.clock i)) = core i) (payload : base .payload = [])
    (tmp : base .tmp = []) :
    base ∘ finish = Finish.bank core [] (base .outgoing) := by
  funext u
  cases u <;> first | rfl | exact hclock _ | exact payload | exact tmp

private theorem finish_site (base : Stacks (Port r k d)) (next : Stacks (Finish.Port r k))
    (clock : ∀ i, next (.clock i) = base (.site (.clock i))) (u : TeamSite.Port r k d) :
    installStacks finish base next (.site u) = base (.site u) := by
  cases u with
  | clock i => exact (installStacks_at finish_injective base next (.clock i)).trans (clock i)
  | _ => apply installStacks_outside; intro x; cases x <;> simp [finish]

/-- The Boolean condition tested by the endpoint's physical rows for the actual successor stream. -/
def valid (mode : Finish.Mode p) (last : Bool) (regs : Fin r → Word w) (elapsed : Word w)
    (candidate : List Bool) : Bool :=
  if last then mode.halted else decide ((Finish.frame mode regs elapsed).bits = candidate)

/-- At any inner-loop exit the physical sender compares its computed frame or checks finality.
It preserves *all* of the instruction loop's stacks for record closure and sorting. Its runtime
is bounded independently of the length and contents of a malformed successor guess. -/
theorem close_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (live : Option (Fin p)) (last : Bool)
    (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (block left elapsed max : Word w)
    (stamp bits : List Bool) (base : Stacks (Port r k (m*g)))
    (hclock : ∀ i, base (.site (.clock i)) = banks pub s (TeamTapeHandoff.chargeRegisters block left elapsed 0) max stamp i)
    (payload : base .payload = []) (tmp : base .tmp = []) :
    ∃ t ≤ (7*r+40)*(w+1), ∃ out, StackRuns (replay (code P lib)) t
      (.loop last (.close sg live),bits) base
      (finishLabel sg (valid (closeMode live) last s.reg elapsed (base .outgoing)),bits) out ∧
      ∀ i, out (.site i) = base (.site i) := by
  let mode := closeMode live
  let core := banks pub s (TeamTapeHandoff.chargeRegisters block left elapsed 0) max stamp
  have enter : StackRuns (code P lib) 1 (.loop last (.close sg live)) base (.finish sg (.enter mode last)) base :=
    .cons (.goto rfl) (.nil ..)
  have ready := finish_ready base core hclock payload tmp
  cases last with
  | true =>
    have hf := finish_run P lib sg (Finish.last_run mode (Finish.bank core [] (base .outgoing))) base ready bits
    rw [installStacks_eq finish_injective base _ (congrFun ready)] at hf
    refine ⟨_, ?_, _, (replay_segment enter bits).trans hf, fun _ => rfl⟩
    nlinarith [Nat.zero_le r, Nat.zero_le w]
  | false =>
    obtain ⟨st, hr, preserves⟩ := Finish.successor_run mode pub s block left elapsed max stamp (base .outgoing)
    have hf := finish_run P lib sg hr base ready bits
    refine ⟨_, ?_, _, (replay_segment enter bits).trans hf, fun i =>
      finish_site base st (fun u => (preserves u).trans (hclock u).symm) i⟩
    have hm := min_le_left (1+(r+2)*w) (base .outgoing).length
    nlinarith [Nat.zero_le r, Nat.zero_le w]

/-- Installed startup for any verified incoming frame gives its precise physical bank, exit and
time bound. Incoming frame decoding and dispatch do not consume any signed choice. -/
theorem predecessor_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (f : TeamTapeHandoff.Frame w r)
    (H limit max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup = Startup.input pub H limit max (f.bits ++ suffix)) :
    ∃ t ≤ Startup.budget r w + 1, StackRuns (replay (code P lib)) t
      (.startup last (Startup.entry p r),bits) base (afterStartup last (Startup.result p f limit),bits)
      (installStacks startup base (Startup.decoded pub f H (Startup.remaining p f limit) max suffix)) := by
  obtain ⟨t, ht, hr⟩ := Startup.run p fits pub f H limit max suffix
  exact ⟨_, by omega, startup_run P lib last hr base ready bits⟩

/-- The public first processor enters the same signed loop at the public PC in two elementary
steps. The public register bank and incident suffix are preserved. -/
theorem first_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.decoded pub (TeamTapeHandoff.initial (packed w pc.val) regs) H limit max suffix) :
    StackRuns (replay (code P lib)) 2 (.startup last (.first pc),bits) base
      (.loop last (.clock (some false) (.enter pc)),bits) base := by
  have run := Startup.first_run pub pc regs H limit max suffix
  have installed := startup_run P lib last run base ready bits
  rw [installStacks_eq startup_injective base _ (congrFun ready)] at installed
  exact installed

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteEndpointLive.lean
section

/-!
# A complete processor block on a live incoming frame

The actual predecessor decoder installs the public words and received registers
directly into the signed-loop bank. Its retained successor candidate and fresh
workspace then serve the physical closing check. A replay of the guarded inner
loop composes with both endpoints using the identical sequence of choice bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- Installing a decoded live frame changes just the clock and architectural registers
inside the signed-loop bank. In particular the initialized record buffer is preserved. -/
theorem startup_site (base : Stacks (Port r k d)) (pub : Fin k → Word w)
    (pc : Fin p) (word : Word w) (regs : Fin r → Word w) (H left elapsed max : Word w) (suffix : List Bool) :
    let decoded := Startup.decoded pub (.live word regs elapsed) H left max suffix
    (installStacks startup base decoded) ∘ Port.site =
      installStacks TeamSite.Port.clock (base ∘ Port.site) (TeamLocalClock.bank pub ⟨pc,regs⟩ H left elapsed max) := by
  intro decoded
  funext i
  cases i with
  | clock j =>
    exact ((installStacks_at startup_injective base decoded (.clock j)).trans
      (Startup.decoded_clock pub pc word elapsed regs H left max suffix j)).trans
      (installStacks_at (fun _ _ he => TeamSite.Port.clock.inj he) _ _ j).symm
  | _ =>
    change installStacks startup base decoded _ = _
    rw [installStacks_outside (hl := fun u => by cases u <;> simp [startup])]
    rw [installStacks_outside (hl := fun _ => by simp)]
    rfl

/-- An actual signed-loop replay on the just-decoded live bank gives an end-to-end
physical endpoint execution on the original incoming and outgoing streams. Its terminal
sign includes the outgoing frame test and its complete record-emission bank is exposed
to the sorter. -/
theorem live_block (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start z : TeamOpcode.State w p r)
    (H limit elapsed max block' left' elapsed' : Word w) (safe : elapsed ≤ limit)
    (suffix script rest stamp : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (payload : base .payload = []) (steps : ℕ) (sg : Option Bool) (live : Option (Fin p))
    (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (TeamSite.Loop.code P lib)) steps
      (.clock (some false) (.enter start.pc), script)
      (installStacks TeamSite.Port.clock (base ∘ Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max))
      (.close sg live, rest) final)
    (finalClock : ∀ i, final (.clock i) = banks pub z.logged (chargeRegisters block' left' elapsed' 0) max stamp i) :
    ∃ t ≤ Startup.budget r w + 1 + steps + (7*r+40)*(w+1), ∃ out,
      StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r),script) base
        (finishLabel sg (valid (closeMode live) last z.reg elapsed' (base .outgoing)),rest) out ∧
      ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t, ht, first⟩ := predecessor_run P lib last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl,
    afterStartup, Startup.remaining, hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := loop_segment P lib last run mid hmid
  let endBank := installStacks Port.site mid final
  have aux (i : Port r k (m*g)) (h : ∀ u, Port.site u ≠ i) : endBank i = mid i :=
    installStacks_outside mid final h
  have temp : endBank .tmp = [] := (aux _ (fun _ => by simp)).trans
    (installStacks_at startup_injective base decoded Startup.Port.tmp)
  have stream : endBank .outgoing = base .outgoing := (aux _ (fun _ => by simp)).trans
    (installStacks_outside base decoded (fun u => by cases u <;> simp [startup]))
  have empty : endBank .payload = [] := (aux _ (fun _ => by simp)).trans
    ((installStacks_outside base decoded (fun u => by cases u <;> simp [startup])).trans payload)
  have site (i : TeamSite.Port r k (m*g)) : endBank (.site i) = final i :=
    installStacks_at (fun _ _ h => Port.site.inj h) mid final i
  obtain ⟨time, hb, out, endRun, preserve⟩ := close_run P lib sg live last pub z.logged block' left'
    elapsed' max stamp rest endBank (fun i => (site (.clock i)).trans (finalClock i)) empty temp
  rw [stream] at endRun
  exact ⟨t+steps+time, by omega, out, (first.trans body).trans endRun, fun i => (preserve i).trans (site i)⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteEndpointReject.lean
section

/-!
# Actual rejecting instruction-loop paths at a live processor

An explicit loop rejection is redirected to the invalid endpoint. An internal
callback may halt and reject at its own label. Both cases consume precisely the
loop's choice prefix, and neither can reach a verified zero-weight endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g : ℕ} {Q Γ : Type}

/-- Redirect the explicit reject label, or retain an internal rejecting callback halt.
A verified zero-weight close is excluded by its observable close label. -/
theorem loop_terminal (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (q : TeamSite.Loop.Label P Q m g) (h : TeamSite.Loop.code P lib q = .halt false)
    (bad : ∀ sg live, q ≠ .close sg live) (base : Stacks (Port r k (m*g))) (bits : List Bool) :
    ∃ t ≤ 1, ∃ z, StackRuns (replay (code P lib)) t (.loop last q,bits) base (z,bits) base ∧
      code P lib z = .halt false ∧ ∀ sg, z ≠ .done sg := by
  by_cases reject : q = .reject
  · subst q
    exact ⟨1,le_rfl,.invalid,loop_reject P lib last base bits,rfl,fun _ he => by contradiction⟩
  · refine ⟨0,Nat.zero_le _,.loop last q,.nil ..,?_,fun _ he => by contradiction⟩
    have row : code P lib (.loop last q) = (TeamSite.Loop.code P lib q).rename Port.site (Label.loop last) := by
      cases q with
      | reject => contradiction
      | close sg live => exact False.elim (bad sg live rfl)
      | _ => rfl
    rw [row,h]; rfl

/-- Decode the actual live incoming frame, replay the complete rejecting instruction
prefix and retain exactly its unused choices. The terminal is distinct from every
successful finish, including a zero-weight private return. -/
theorem live_reject (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start : TeamOpcode.State w p r)
    (H limit elapsed max : Word w) (safe : elapsed ≤ limit) (suffix script rest : List Bool)
    (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (steps : ℕ) (q : TeamSite.Loop.Label P Q m g) (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (TeamSite.Loop.code P lib)) steps
      (.clock (some false) (.enter start.pc),script)
      (installStacks TeamSite.Port.clock (base ∘ Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max)) (q,rest) final)
    (halt : TeamSite.Loop.code P lib q = .halt false) (bad : ∀ sg live, q ≠ .close sg live) :
    ∃ t ≤ Startup.budget r w + 1 + steps + 1, ∃ z out, StackRuns (replay (code P lib)) t
      (.startup last (Startup.entry p r),script) base (z,rest) out ∧ code P lib z = .halt false ∧
      (∀ sg, z ≠ .done sg) ∧ ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t,ht,first⟩ := predecessor_run P lib last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl, afterStartup, Startup.remaining,
    hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := loop_segment P lib last run mid hmid
  obtain ⟨u,hu,z,hr,hz,distinct⟩ := loop_terminal P lib last q halt bad (installStacks Port.site mid final) rest
  exact ⟨t+steps+u,by omega,z,_,(first.trans body).trans hr,hz,distinct,
    fun i => installStacks_at (fun _ _ he => Port.site.inj he) mid final i⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteEndpointHalt.lean
section

/-!
# Propagating an already accepted processor through its physical endpoint

The predecessor decoder installs the canonical halt, checks its elapsed time
and bypasses the signed instruction loop. The final processor accepts with
positive sign. An interior processor writes the canonical halted frame and
compares it with the outgoing candidate. Neither path consumes choice bits
or touches the record buffer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamTapeHandoff TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- Acceptance of a propagated halt, including the global clock check. The last processor
has no successor link to test. -/
def haltValid (last : Bool) (r : ℕ) (elapsed limit : Word w) (candidate : List Bool) : Bool :=
  decide (elapsed ≤ limit ∧ (last = true ∨ (Frame.accepted elapsed : Frame w r).bits = candidate))

/-- The final in-budget halt has signed value +1 for every outgoing candidate. -/
theorem final_halt_weight (P : TeamOpcode.Program p r k a) (elapsed limit : Word w)
    (safe : elapsed ≤ limit) (candidate : List Bool) :
    weight (finishLabel (P := P) (Q := Q) (m := m) (g := g) (some false)
      (haltValid true r elapsed limit candidate)) = 1 := by
  simp only [haltValid, safe, true_or, and_self, decide_true, weight_finishLabel, ite_true]
  rfl

private theorem decoded_site (pub : Fin k → Word w) (pc : Fin p) (H limit elapsed max : Word w)
    (suffix : List Bool) (base : Stacks (Port r k d)) (u : TeamSite.Port r k d) :
    let core := TeamLocalClock.bank pub ⟨pc, fun _ => 0⟩ H limit elapsed max
    let mid := installStacks startup base
      (Startup.decoded pub (.accepted elapsed) H limit max suffix)
    mid (.site u) = match u with
      | .clock j => core j
      | _ => base (.site u) := by
  intro core mid
  cases u with
  | clock j =>
    have h := installStacks_at startup_injective base
      (Startup.decoded pub (.accepted elapsed) H limit max suffix) (.clock j)
    cases j <;> exact h
  | _ =>
    apply installStacks_outside
    intro j
    cases j <;> simp [startup]

/-- Complete installed path for an already accepted predecessor on an arbitrary processor.
An excessive elapsed time rejects immediately. Otherwise the final processor returns +1,
and an interior processor returns +1 exactly for the identical successor frame. The incident
suffix, all record-buffer stacks and all other non-clock site ports retain their contents. -/
theorem halted_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (entryPC : Fin p) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (H limit elapsed max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m * g)))
    (ready : base ∘ startup = Startup.input pub H limit max
      ((Frame.accepted elapsed : Frame w r).bits ++ suffix)) (payload : base .payload = []) :
    ∃ t ≤ Startup.budget r w + (7 * r + 45) * (w + 1), ∃ out,
      StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r), bits) base
        (finishLabel (some false) (haltValid last r elapsed limit (base .outgoing)), bits) out ∧
      out .incoming = suffix ∧ ∀ u, out (.site u) = match u with
        | .clock j => TeamLocalClock.bank pub ⟨entryPC, fun _ => 0⟩ H limit elapsed max j
        | _ => base (.site u) := by
  let f : Frame w r := .accepted elapsed
  let decoded := Startup.decoded pub f H limit max suffix
  let mid := installStacks startup base decoded
  let st : TeamOpcode.State w p r := ⟨entryPC, fun _ => 0⟩
  let core := TeamLocalClock.bank pub st H limit elapsed max
  obtain ⟨t, ht, pre⟩ := predecessor_run P lib last fits pub f H limit max suffix bits base ready
  change StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r), bits) base
    (afterStartup last (if elapsed ≤ limit then .accepted else .reject), bits) mid at pre
  have inc : mid .incoming = suffix := installStacks_at startup_injective base decoded .wire
  have sites := decoded_site pub entryPC H limit elapsed max suffix base
  by_cases safe : elapsed ≤ limit
  · rw [ite_eq_left safe] at pre
    have raw : mid .outgoing = base .outgoing :=
      installStacks_outside base decoded (fun u => by cases u <;> simp [startup])
    have readyFinish : mid ∘ finish = Finish.bank core [] (base .outgoing) := by
      funext u
      cases u with
      | clock j => exact sites (.clock j)
      | candidate => exact raw
      | tmp => exact installStacks_at startup_injective base decoded .tmp
      | payload =>
        exact (installStacks_outside (l := Port.payload) base decoded
          (fun u => by cases u <;> simp [startup])).trans payload
    cases last with
    | true =>
      have fin := finish_run P lib (some false) (Finish.last_run (.accepted : Finish.Mode p)
        (Finish.bank core [] (base .outgoing))) mid readyFinish bits
      rw [installStacks_eq finish_injective mid _ (congrFun readyFinish)] at fin
      refine ⟨t + 2, ?_, mid, ?_, inc, fun u => by cases u <;> exact sites _⟩
      · nlinarith [Nat.zero_le (r * w)]
      · simpa only [haltValid, safe, true_or, and_self, decide_true, Finish.Mode.halted]
          using pre.trans fin
    | false =>
      obtain ⟨next, finishRun, preserved⟩ :=
        Finish.successor_run .accepted pub st.logged H limit elapsed max [] (base .outgoing)
      have fin := finish_run P lib (some false) finishRun mid readyFinish bits
      let out := installStacks finish mid next
      let cost := 2 * (8 * w + 3) + (r + 2) * (5 * w + 2) + 2 +
        (2 * min (1 + (r + 2) * w) (base .outgoing).length + 2) + 1 + 1
      refine ⟨t + cost, ?_, out, ?_, ?_, ?_⟩
      · have hmin := min_le_left (1 + (r + 2) * w) (base .outgoing).length
        dsimp only [cost]
        nlinarith [Nat.zero_le (r * w)]
      · by_cases he : (Frame.accepted elapsed : Frame w r).bits = base .outgoing <;>
          simpa only [haltValid, safe, Bool.false_eq_true, false_or, true_and, Finish.frame,
            he, decide_true, decide_false, ite_false, ite_true] using pre.trans fin
      · exact (installStacks_outside mid next (fun u => by cases u <;> simp [finish])).trans inc
      · intro u
        cases u with
        | clock j =>
          exact (installStacks_at finish_injective mid next (.clock j)).trans (preserved j)
        | _ =>
          exact (installStacks_outside mid next (fun u => by cases u <;> simp [finish])).trans
            (sites _)
  · rw [ite_eq_right safe] at pre
    refine ⟨t, ?_, mid, ?_, inc, fun u => by cases u <;> exact sites _⟩
    · nlinarith [Nat.zero_le (r * w)]
    · simpa only [haltValid, safe, false_and, decide_false, finishLabel, Bool.false_eq_true,
        ite_false, afterStartup] using pre

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end
