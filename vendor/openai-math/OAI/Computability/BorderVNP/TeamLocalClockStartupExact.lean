-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.Computability.VPVNP.LinearNormalizationDirection
import Mathlib.Data.Nat.Size
import OAI.Computability.BorderVNP.TransmissionISA

-- OAI/Computability/BorderVNP/FiniteWideBoot.lean
section

/-! # Deinterleaving the first finite-field startup frame for any batch size

The small-batch proof needs the 81 extended-frame words even when there is
only one processor in a team. Three initialized boot-frame fields suffice to
read the occupied bits in consecutive literal stripes. The width is computed
from the actual bit count and processor count by one division.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of occupied positions per processor, allowing a final partial stripe. -/
def width (count processors : ℕ) := (count-1)/processors + 1

/-- At every positive team size, all bits fit, including the entire frame
on the single processor when the batch size is one. -/
theorem capacity (count processors : ℕ) (hp : 0 < processors) : count ≤ processors * width count processors := by
  have h : (count-1)/processors < width count processors := Nat.lt_succ_self _
  have hh := (Nat.div_lt_iff_lt_mul hp).mp h
  rw [Nat.mul_comm] at hh
  omega

/-- Any interval large enough in aggregate also fits the rounded local stripe. -/
theorem width_le {count processors bound : ℕ} (hc : 0 < count) (hp : 0 < processors)
    (h : count ≤ processors*bound) : width count processors ≤ bound := by
  unfold width
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.mul_comm]
  omega

/-- The literal address, bit count, and dense destination from the original
31-word boot frame. The memory word length fixes the serialized field length. -/
def bootStripe (a : AdviceLayout) (f : BroadcastFrame) (words : ℕ) : Stripe :=
  ⟨a.offset,width a.count f.processors,a.dst,words⟩

/-- Compute the real stripe width, processor stride, and loop bounds solely
from initial frame fields 1–4 and 26–28. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 26,readFrame 12 62 63 27,readFrame 8 62 63 28,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .sub 7 12 1,.binary .div 7 7 3,.binary .add 7 7 1,.copy 13 0]

/-- The fixed all-batch startup loop uses the same native bit-copy table as the
later geometry reader, at its own initialized frame addresses. -/
def readWideLiteralAdvice : Code := .seq setup (.whileLt 13 12 copyStripeBit)

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Actual startup instructions set the bit-copy loop registers. The computation
needs no previously installed extended-frame word. -/
theorem setup_run {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (layout : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (hc : 0 < a.count) (bound : a.dst + a.count < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 1 = 1 ∧ readings t 6 = a.offset ∧ readings t 7 = width a.count f.processors ∧
      readings t 8 = a.dst ∧ readings t 11 = f.stride ∧ readings t 12 = a.count ∧ readings t 13 = 0 := by
  obtain ⟨_,R,procs,lit,link,_,_⟩ := frame
  obtain ⟨o,count,dest⟩ := layout
  have room : readings pub 0 + 31 < 2^w := fit.frame.trans_lt ((Nat.le_add_right f.dst f.header).trans_lt fit.out)
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at room
  have widthFit : (a.count-1)/f.processors + 1 < 2^w := by
    have h := Nat.div_le_self (a.count-1) f.processors
    omega
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,procs,lit,link,count,hw]
    have := fit.three
    have := fit.procs
    omega
  obtain ⟨es,z,run,ct,hz⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,z,run,ct,?_⟩
  rw [hz]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,
    BroadcastFrame.stride,width,R,procs,lit,link,o,dest,count,Nat.mul_comm]

end FiniteBoot

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueEntryCircuitPower.lean
section

/-! # Shared arithmetic gates for powers with an input exponent

The exponent in a residue entry varies with the two pin indices. Its bits are
input operands. Horner's rule in base two squares the preceding result and
uses the current bit to select multiplication by the original base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize MvPolynomial

/-- Binary powering on little-endian ring-valued bit inputs. -/
def binaryPower {R : Type*} [Ring R] (x : R) : (w : ℕ) → (Fin w → R) → R
  | 0, _ => 1
  | w+1, b => (binaryPower x w (b ∘ Fin.succ)) ^ 2 * (1 + b 0 * (x - 1))

/-- Evaluating the powering polynomial at the bits of an integer gives the specified power. -/
theorem binaryPower_testBit {R : Type*} [Ring R] (x : R) (w n : ℕ) (hn : n < 2 ^ w) :
    binaryPower x w (fun j => if n.testBit j.val then 1 else 0) = x ^ n := by
  induction w generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [binaryPower, h]
  | succ w ih =>
    let m := n >>> 1
    have hm : m < 2^w := by
      rw [pow_succ] at hn
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn
    have hbits : (fun (j : Fin (w+1)) => if n.testBit j.val then (1:R) else 0) ∘ Fin.succ =
        fun j => if m.testBit j.val then 1 else 0 := by
      funext j
      simp [m, Nat.testBit_shiftRight, Nat.add_comm]
    have h := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) m = n at h
    rw [binaryPower, hbits, ih _ hm, ← pow_mul]
    cases hb : n.testBit 0 <;> simp [hb, Nat.bit, Nat.mul_comm] at h ⊢
    · rw [h]
    · rw [← pow_succ, h]

/-- Binary powering commutes with evaluating all input wires. -/
theorem map_binaryPower {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (x : R) (w : ℕ) (b : Fin w → R) :
    φ (binaryPower x w b) = binaryPower (φ x) w (φ ∘ b) := by
  induction w with
  | zero => simp [binaryPower]
  | succ w ih => simp [binaryPower, ih, Function.comp_assoc]

variable {R σ : Type*} [CommRing R]

/-- The shared binary powering circuit needs five additional gates per exponent bit,
regardless of the cost of the original base and bit operands. -/
theorem binaryPower_wires {n : ℕ} (p : Program R σ n) (x : MvPolynomial σ R)
    (hx : HasWire p x) (w : ℕ) (b : Fin w → MvPolynomial σ R) (hb : ∀ i, HasWire p (b i)) :
    ∃ q : Program R σ (n+5*w), Preserves p q ∧ HasWire q (binaryPower x w b) := by
  induction w with
  | zero =>
    exact ⟨p, fun _ h => h, by simpa [binaryPower] using hasWire_const p 1⟩
  | succ w ih =>
    obtain ⟨q, hpq, hacc⟩ := ih (b ∘ Fin.succ) (fun i => hb _)
    obtain ⟨q₁, h₁, hs⟩ := append_binary q .mul hacc hacc
    obtain ⟨q₂, h₂, hd⟩ := append_binary q₁ .sub (h₁ _ (hpq _ hx)) (hasWire_const q₁ 1)
    obtain ⟨q₃, h₃, hm⟩ := append_binary q₂ .mul (h₂ _ (h₁ _ (hpq _ (hb 0)))) hd
    obtain ⟨q₄, h₄, ht⟩ := append_binary q₃ .add (hasWire_const q₃ 1) hm
    obtain ⟨q₅, h₅, hr⟩ := append_binary q₄ .mul (h₄ _ (h₃ _ (h₂ _ hs))) ht
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨q₅, fun f hf => h₅ f (h₄ f (h₃ f (h₂ f (h₁ f (hpq f hf))))),
      by simpa [binaryPower, BinOp.apply, pow_two] using hr⟩

/-- A fixed exponent uses the bit constants in the same bounded circuit. -/
theorem circuitSize_power_le (x : MvPolynomial σ R) (n : ℕ) :
    circuitSize (x ^ n) ≤ circuitSize x + 5*n.size := by
  obtain ⟨c, hc⟩ := circuitSize_spec x
  have hx : HasWire c.program x := ⟨c.output, hc⟩
  let b (j : Fin n.size) : MvPolynomial σ R := if n.testBit j.val then 1 else 0
  obtain ⟨q, _, v, hv⟩ := binaryPower_wires c.program x hx n.size b (by
    intro i
    dsimp [b]
    split
    · simpa only [map_one] using hasWire_const c.program (1 : R)
    · simpa only [map_zero] using hasWire_const c.program (0 : R))
  refine circuitSize_le_iff.mpr ⟨_, le_rfl, ⟨q,v⟩, hv.trans ?_⟩
  exact binaryPower_testBit x n.size n (Nat.lt_size_self n)

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamLocalClockStartupExact.lean
section

/-!
# Exact physical startup on a verified shared message

The accepting sender fixes the raw bits even if an arbitrary witness supplies
its execution time and final bank. The receiving program then has a unique
terminal outcome, bank and instruction count. This covers bad PC values, clock
overruns, accepting halts and live continuations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Terminal dispatch outcome for the local predecessor's actual frame. -/
def result (p : ℕ) (f : Frame w r) (limit : Word w) : Outcome p :=
  if f.elapsed ≤ limit then
    match f with
    | .live pc _ _ => TeamLocalClockPC.lookup p pc.val
    | .accepted _ => .accepted
  else .reject

/-- Only a valid, continuing instruction table entry consumes the startup subtraction. -/
def remaining (p : ℕ) (f : Frame w r) (limit : Word w) : Word w :=
  match f with
  | .live pc _ t => if pc.val < p ∧ t ≤ limit then packed w (limit.val - t.val) else limit
  | .accepted _ => limit

/-- One width-quadratic clock for all startup branches of a fixed register count. -/
def budget (r w : ℕ) : ℕ := (8 * r + 200) * (w + 1) ^ 2

private theorem budget_bound (r w : ℕ) :
    (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2) ≤
      budget r w := by
  unfold budget
  nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * w ^ 2), Nat.zero_le (w ^ 2)]

/-- Every canonical candidate has a concrete terminal run at the asserted bank.
The shared bound covers all live and propagated-halt cases. -/
theorem run (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) := by
  have cap := budget_bound r w
  cases f with
  | accepted t =>
    exact ⟨_, by omega, halted_run p pub H limit t max suffix⟩
  | live z regs t =>
    by_cases valid : z.val < p
    · let pc : Fin p := ⟨z.val, valid⟩
      have hz : packed w pc.val = z := Fin.ext (packed_val z.isLt)
      have lookup := TeamLocalClockPC.lookup_packed pc fits
      rw [hz] at lookup
      obtain ⟨time, htime, hr⟩ := live_run pub pc fits regs H limit t max suffix
      rw [hz] at hr
      refine ⟨time, htime.trans cap, ?_⟩
      simpa only [result, remaining, Frame.elapsed, valid, true_and, lookup] using hr
    · have bad := Nat.not_lt.mp valid
      have hr := invalidPC_run pub z t regs H limit max suffix bad
      refine ⟨(r + 2) * (6 * w + 2) + 3 + (4 * w + 4), by omega, ?_⟩
      simpa only [result, remaining, valid, false_and, ite_false, Frame.elapsed,
        (TeamLocalClockPC.lookup_reject_iff ..).mpr bad, ite_self] using hr

private theorem step_continues {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q q' : Q} {s s' : Stacks K} (h : StackStep c q s q' s') : (c q).returns = false := by
  cases h <;> simp_all

private theorem step_unique {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q a b : Q} {s x y : Stacks K} (left : StackStep c q s a x) (right : StackStep c q s b y) :
    a = b ∧ x = y := by
  cases left <;> cases right <;> simp_all

private theorem terminal_unique {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q a b : Q} {s x y : Stacks K} {m n : ℕ}
    (first : StackRuns c m q s a x) (hf : (c a).returns = true)
    (second : StackRuns c n q s b y) (hs : (c b).returns = true) : m = n ∧ a = b ∧ x = y := by
  induction first generalizing n b y with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons h _ => exact Bool.noConfusion (hf.symm.trans (step_continues h))
  | cons l _ ih =>
    cases second with
    | nil => exact Bool.noConfusion (hs.symm.trans (step_continues l))
    | cons r rest =>
      obtain ⟨rfl, rfl⟩ := step_unique l r
      obtain ⟨rfl, rfl, rfl⟩ := ih hf rest hs
      exact ⟨rfl, rfl, rfl⟩

/-- The physical candidate admits one typed interpretation and one timed startup result.
The full output bank includes all word fields and the untouched incident suffix. -/
def ExactReception (p : ℕ) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (raw suffix : List Bool) : Prop :=
    (∀ g : Frame w r, g.bits = raw ↔ g = f) ∧
      ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r) (input pub H limit max (raw ++ suffix))
          (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) ∧
        ∀ (t' : ℕ) (o : Outcome p) (s' : Stacks (Port r k)),
          StackRuns (code p r k) t' (entry p r) (input pub H limit max (raw ++ suffix))
            (.done o) s' →
          t' = t ∧ o = result p f limit ∧
            s' = decoded pub f H (remaining p f limit) max suffix

private theorem exact_of_bits (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit max : Word w) (raw suffix : List Bool) (bits : f.bits = raw) :
    ExactReception p pub f H limit max raw suffix := by
  subst raw
  refine ⟨fun g => Frame.bits_injective.eq_iff, ?_⟩
  obtain ⟨t, ht, hr⟩ := run p fits pub f H limit max suffix
  refine ⟨t, ht, hr, ?_⟩
  intro t' o s' other
  have done (v : Outcome p) : (code p r k (.done v)).returns = true := by cases v <;> rfl
  obtain ⟨ht', hv, hs⟩ := terminal_unique other (done _) hr (done _)
  exact ⟨ht', State.done.inj hv, hs⟩

/-- For any accepting sender witness and any receiver witness starting on the same raw
link, all terminal fields, dispatch outcome and elapsed physical runtime agree. -/
theorem verified_receiver_exact (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit max : Word w) (raw suffix : List Bool) {tSend : ℕ}
    {sSend : Stacks (Link.Port r)} (sender : StackRuns (Link.sender r) tSend (Link.entry r)
      (Link.senderBank f raw) (.inr (.done true)) sSend) :
    ExactReception p pub f H limit max raw suffix :=
  exact_of_bits p fits pub f H limit max raw suffix
    ((Link.sender_accept_iff f raw).mp ⟨tSend, sSend, sender⟩)

/-- An accepting execution of the actual clocked finisher fixes the next processor's startup.
The outgoing register bank supplies its PC and elapsed tick. An over-limit halt consequently
has the unique rejecting receiver result even when its outgoing bits are canonical. -/
theorem verified_finish_receiver_exact (mode : Finish.Mode p) (fits : p ≤ 2 ^ w)
    (senderPub pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (left global elapsed max H limit : Word w) (stamp raw suffix : List Bool) {tSend : ℕ}
    {sSend : Stacks (Finish.Port r k)}
    (sender : StackRuns Finish.rows tSend (.enter mode false)
      (Finish.bank (banks senderPub s (chargeRegisters left global elapsed 0) max stamp) [] raw)
      (.done true) sSend) :
    ExactReception p pub (Finish.frame mode s.reg elapsed) H limit max raw suffix :=
  exact_of_bits p fits pub _ H limit max raw suffix
    ((Finish.successor_accept_iff mode senderPub s left global elapsed max stamp raw).mp
      ⟨tSend, sSend, sender⟩)

/-- Processor zero has the same uniform clock bound and only its canonical time-zero exit. -/
theorem first_exact (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) :
    let f := initial (packed w pc.val) regs
    let s := decoded pub f H limit max suffix
    1 ≤ budget r w ∧ StackRuns (code p r k) 1 (.first pc) s (.done (.live pc)) s ∧
      ∀ t o s', StackRuns (code p r k) t (.first pc) s (.done o) s' →
        t = 1 ∧ o = .live pc ∧ s' = s := by
  intro f s
  have h := first_run pub pc regs H limit max suffix
  refine ⟨by have := budget_bound r w; omega, h, ?_⟩
  intro t o s' other
  have hd : (code p r k (.done o)).returns = true := by cases o <;> rfl
  obtain ⟨ht, ho, hs⟩ := terminal_unique other hd h rfl
  exact ⟨ht, State.done.inj ho, hs⟩

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end
