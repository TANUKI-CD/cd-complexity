-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.RoutingISAAddress
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.RoutingISACallInversion
import Mathlib.Algebra.BigOperators.Intervals

-- OAI/Computability/BorderVNP/RoutingISATableState.lean
section

/-! # Straight-line natural semantics for the scheduling table

The scheduler writes memory in its loop bodies. The pair of register and memory
functions here records the result of every store. The guard for each arithmetic
instruction checks its actual operands before using the unsigned word operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Unbounded natural readings of a register bank and its addressed shared memory. -/
structure NatState where
  /-- All 64 register values. -/
  reg : Reg → ℕ
  /-- Value at each shared-memory address. -/
  mem : ℕ → ℕ

/-- Read the physical words into the natural state. -/
def NatState.ofWords {w : ℕ} (s : Bank w) (m : Memory w) : NatState :=
  ⟨readings s, readings m⟩

/-- Natural state returned by a straight-line block with conditional branches and stores. -/
def Code.fixedEval (pub : Arg → ℕ) : Code → NatState → NatState
  | .seq a b, s => b.fixedEval pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .store a v, s => ⟨s.reg, Function.update s.mem (s.reg a) (s.reg v)⟩
  | c, s => ⟨c.evalNat pub s.mem s.reg, s.mem⟩

/-- Every register below the protected boundary survives all conditional paths, including
paths with writes to shared memory. -/
theorem Code.fixedEval_protected (c : Code) (pub : Arg → ℕ) (z : NatState) {lo : ℕ}
    (hc : c.protects lo = true) (j : Reg) (hj : j.val < lo) :
    (c.fixedEval pub z).reg j = z.reg j := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha z ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.fixedEval]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | store => rfl
  | _ => exact Code.evalNat_protected _ pub z.mem z.reg hc j hj

/-- No rejection, overflow or unsupported instruction on the taken straight-line path. -/
def Code.fixedSafe (w : ℕ) (pub : Arg → ℕ) : Code → NatState → Prop
  | .seq a b, s => a.fixedSafe w pub s ∧ b.fixedSafe w pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .store .., _ => True
  | c, s => c.safeReadOnly w pub s.mem s.reg

/-- Bounded native execution reaching a postcondition on the full physical state. -/
def BoundedRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bound : ℕ) (post : NatState → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ traceCost es ≤ bound ∧ post (.ofWords t mt)

private theorem ofWords_update_mem {w : ℕ} (s : Bank w) (m : Memory w) (a : ℕ) (v : Word w) :
    NatState.ofWords s (Function.update m a v) =
      ⟨readings s, Function.update (readings m) a v.val⟩ := by
  apply congrArg (NatState.mk (readings s))
  funext i
  by_cases h : i = a <;> simp [readings, h]

/-- Every safe straight-line path of the natural evaluator executes at word width
`w` with the exact final register and memory readings. -/
theorem Code.runFixed {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : c.fixedSafe w (readings pub) (.ofWords s m)) :
    BoundedRun pub macros c s m c.slots (· = c.fixedEval (readings pub) (.ofWords s m)) := by
  induction c generalizing s m with
  | seq a b iha ihb =>
    obtain ⟨es,t,mt,ra,ha,he⟩ := iha s m safe.1
    obtain ⟨fs,u,mu,rb,hb,hf⟩ := ihb t mt (he ▸ safe.2)
    refine ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha hb),?_⟩
    simpa only [Code.fixedEval, ← he] using hf
  | ifLt x y a b iha ihb =>
    by_cases h : s x < s y
    · have h' : (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : ¬ (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | ifEq x y a b iha ihb =>
    by_cases h : s x = s y
    · have h' : (NatState.ofWords s m).reg x = (NatState.ofWords s m).reg y := congrArg Fin.val h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : (NatState.ofWords s m).reg x ≠ (NatState.ofWords s m).reg y := fun e => h (Fin.ext e)
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | store a v => exact ⟨_,_,_,Runs.store pub macros a v s m,le_rfl,ofWords_update_mem ..⟩
  | nop | constant | publicWord | copy | binary | load =>
    obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
    exact ⟨es,t,m,r,hc,congrArg (fun z => NatState.mk z (readings m)) he⟩
  | _ => exact safe.elim

/-- Sequencing bounded executions adds the two time allowances. -/
theorem BoundedRun.seq {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (first : BoundedRun pub macros a s m v P)
    (next : ∀ u mu, P (.ofWords u mu) → BoundedRun pub macros b u mu t Q) :
    BoundedRun pub macros (.seq a b) s m (v+t) Q := by
  obtain ⟨es,u,mu,r,hr,hp⟩ := first
  obtain ⟨fs,z,mz,r',hr',hq⟩ := next u mu hp
  exact ⟨_,z,mz,r.seq r',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hr'),hq⟩

/-- Weaken a postcondition or enlarge the allowed tick budget. -/
theorem BoundedRun.mono {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (run : BoundedRun pub macros c s m v P) (hb : v ≤ t) (hq : ∀ z, P z → Q z) :
    BoundedRun pub macros c s m t Q := by
  obtain ⟨es,u,mu,r,hc,hp⟩ := run
  exact ⟨es,u,mu,r,hc.trans hb,hq _ hp⟩

/-- A native counted loop consumes one guard tick per iteration and one final guard tick.
The supplied invariant includes the actual counter and bound registers at every stage. -/
theorem run_counted_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (x y : Reg) (body : Code) (N cost : ℕ) (P : ℕ → NatState → Prop)
    (regs : ∀ i z, P i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ s m, P i (.ofWords s m) → BoundedRun pub macros body s m cost (P (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hp : P i (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m ((N-i)*(cost+1)+1) (P N) := by
  obtain ⟨hx,hy⟩ := regs i _ hp
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hp ⊢
    exact ⟨_,s,m,Runs.whileDone (show ¬ (s x).val < (s y).val by omega),by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],hp⟩
  · have hlt : i < N := by omega
    obtain ⟨es,u,mu,r,hc,hq⟩ := step i hlt s m hp
    obtain ⟨fs,z,mz,r',hc',hp'⟩ := run_counted_loop pub macros x y body N cost P regs step
      (i+1) hlt u mu hq
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r r',?_,hp'⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he, Nat.add_mul, one_mul]
    omega
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAAdvice.lean
section

/-! # Copying one literal advice bit per processor to a consecutive array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Read the literal geometry and the destination directory from the true
scratch frame. One word at the designated offset is consumed per processor. -/
def literalAdviceSetup : Code := .block [
  readFrame 30 62 63 1, readFrame 31 62 63 2, readFrame 32 62 63 3, readFrame 33 62 63 4,
  readFrame 34 62 63 26, readFrame 35 62 63 27, readFrame 36 62 63 28,
  .constant 39 0, .constant 40 1, .constant 41 2, requireLt 34 32, .ifLt 31 35 .reject .nop,
  .binary .sub 38 30 40, .binary .mul 38 38 33, .binary .mul 37 32 41, .binary .add 38 38 37]

/-- Read the selected literal bit of the current processor, test its Boolean
word encoding and store the word at its consecutive advice-array address. -/
def literalAdviceBit : Code := .block [
  .binary .mul 42 39 38, .binary .add 42 42 34, .load 43 42, requireLt 43 41,
  .binary .add 44 36 39, .store 44 43, .binary .add 39 39 40]

/-- The finite startup fragment that copies strided program advice into
contiguous addressed memory for the entry-circuit reader. -/
def readLiteralAdvice : Code := .seq literalAdviceSetup (.whileLt 39 35 literalAdviceBit)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACheckLoop.lean
section

/-! # Exact tests with nonuniform per-iteration costs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- A checked fragment returns precisely when its stated test succeeds. Every
returned path satisfies the postcondition, and successful tests have a path
within the specified tick allowance. -/
structure TestRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (cost : ℕ) (ok : Prop)
    (post : NatState → Prop) : Prop where
  /-- Completeness with the actual traced cost. -/
  complete : ok → BoundedRun pub macros c s m cost post
  /-- Converse on arbitrary returning runs. -/
  sound {es t mt} : Runs pub macros c s m es t mt → ok ∧ post (.ofWords t mt)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

/-- A bounded deterministic return can be used as an unconditional stage. -/
theorem BoundedRun.asTest (run : BoundedRun pub macros c s m cost P) (hd : c.deterministic = true) :
    TestRun pub macros c s m cost True P := by
  refine ⟨fun _ => run, ?_⟩
  obtain ⟨gs,u,mu,actual,_,hp⟩ := run
  intro es t mt other
  obtain ⟨_,rfl,rfl⟩ := other.unique_of_deterministic hd actual
  exact ⟨trivial,hp⟩

/-- Join two consecutive tests and add their physical costs. -/
theorem TestRun.seq (first : TestRun pub macros a s m ca oa P)
    (second : ∀ t mt, P (.ofWords t mt) → TestRun pub macros b t mt cb ob Q) :
    TestRun pub macros (.seq a b) s m (ca+cb) (oa ∧ ob) Q := by
  refine ⟨fun ho => (first.complete ho.1).seq (fun t mt h => (second t mt h).complete ho.2),?_⟩
  intro es t mt run
  cases run with
  | atom ha _ _ => cases ha
  | seq r r' =>
    obtain ⟨left,h⟩ := first.sound r
    obtain ⟨right,h'⟩ := (second _ _ h).sound r'
    exact ⟨⟨left,right⟩,h'⟩

/-- Relax the budget, identify the success predicate, and weaken the final state. -/
theorem TestRun.mono {cost' : ℕ} {ok' : Prop} (h : TestRun pub macros c s m cost ok P)
    (fit : cost ≤ cost') (test : ok ↔ ok') (weaken : ∀ z, P z → Q z) :
    TestRun pub macros c s m cost' ok' Q :=
  ⟨fun good => (h.complete (test.mpr good)).mono fit weaken, fun r =>
    ⟨test.mp (h.sound r).1, weaken _ (h.sound r).2⟩⟩

/-- A counted loop with rejecting body tests validates every index in its
half-open interval. Its allowance sums the individual index costs. -/
theorem test_counted_loop (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (good : ℕ → Prop) (I : ℕ → NatState → Prop)
    (regs : ∀ i z, I i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros body t mt (cost i) (good i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hs : I i (.ofWords s m)) :
    TestRun pub macros (.whileLt x y body) s m ((∑ j ∈ Ico i N, (cost j + 1)) + 1)
      (∀ j, i ≤ j → j < N → good j) (I N) := by
  obtain ⟨hx,hy⟩ := regs _ _ hs
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hs hx ⊢
    have hg : ¬ s x < s y := show ¬ (s x).val < (s y).val by omega
    refine ⟨fun _ => ⟨_,s,m,Runs.whileDone hg,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra],hs⟩,?_⟩
    intro es t mt run
    obtain ⟨_,rfl,rfl⟩ := CellDispatch.while_last run hg
    exact ⟨fun j lo high => (not_lt.mpr lo high).elim,hs⟩
  · have lt : i < N := by omega
    have hg : s x < s y := show (s x).val < (s y).val by omega
    have first := step i lt s m hs
    have next t mt (hn : I (i+1) (.ofWords t mt)) := test_counted_loop x y body N cost good I
      regs step (i+1) lt t mt hn
    constructor
    · intro checks
      obtain ⟨es,t,mt,run,cap,hn⟩ := first.complete (checks i le_rfl lt)
      obtain ⟨fs,z,mz,tail,cap',post⟩ := (next t mt hn).complete (fun j lo hi => checks j (by omega) hi)
      refine ⟨_,z,mz,Runs.whileStep hg run tail,?_,post⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Finset.sum_eq_sum_Ico_succ_bot lt]
      omega
    · intro es t mt run
      obtain ⟨gs,z,mz,fs,_,r,r'⟩ := CellDispatch.while_next run hg
      obtain ⟨pass,hn⟩ := first.sound r
      obtain ⟨rest,post⟩ := (next z mz hn).sound r'
      exact ⟨fun j lo hi => (Nat.eq_or_lt_of_le lo).elim (fun he => he ▸ pass) (fun h' => rest j h' hi),post⟩
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAAdviceProof.lean
section

/-! # Exact memory image of the literal advice copy -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The address directory for one bit of advice in each of the first processors. -/
structure AdviceLayout where
  /-- Offset from the start of each source processor's literal. -/
  offset : ℕ
  /-- Number of actual copied words. -/
  count : ℕ
  /-- Start of the consecutive output array. -/
  dst : ℕ

/-- The three directory entries are loaded from the original shared-memory frame. -/
def AdviceLayout.At (a : AdviceLayout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 26 = a.offset ∧ frameField pub mem 27 = a.count ∧ frameField pub mem 28 = a.dst

/-- Address of the advice bit in the literal field of the specified processor. -/
def AdviceLayout.src (a : AdviceLayout) (f : BroadcastFrame) (i : ℕ) := i*f.stride+a.offset

/-- The physical source and destination intervals are addressable and disjoint. -/
structure AdviceLayout.Fits (a : AdviceLayout) (f : BroadcastFrame) (w base : ℕ) : Prop where
  /-- The source offset belongs to the first literal, before the exterior bits. -/
  literal : a.offset < f.literal
  /-- There is an initialized processor segment for every requested advice bit. -/
  count : a.count ≤ f.processors
  /-- Every destination word fits. -/
  dest : a.dst + a.count ≤ 2^w
  /-- Stores cannot overwrite any part of an initialized processor tape. -/
  sourceDisjoint : ∀ x < f.processors*f.stride, ¬ (a.dst ≤ x ∧ x-a.dst < a.count)
  /-- Stores cannot overwrite any of the 31 boot-frame fields. -/
  frameDisjoint : ∀ j < 31, ¬ (a.dst ≤ base+j ∧ base+j-a.dst < a.count)

/-- The array after processing the first `n` source processors. -/
def AdviceLayout.copied (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (n x : ℕ) : ℕ :=
  if a.dst ≤ x ∧ x-a.dst < n then original (a.src f (x-a.dst)) else original x

/-- Every addressed output word is exactly the processor's original literal word. -/
theorem AdviceLayout.copied_at (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) {i n : ℕ}
    (hi : i < n) : a.copied f original n (a.dst+i) = original (a.src f i) := by simp [copied,hi]

/-- Any physical address outside the output interval retains its original word. -/
theorem AdviceLayout.copied_outside (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ)
    {x n : ℕ} (hx : ¬ (a.dst ≤ x ∧ x-a.dst < n)) : a.copied f original n x = original x := by
  simp [copied,hx]

private theorem copied_next (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (i : ℕ) :
    Function.update (a.copied f original i) (a.dst+i) (original (a.src f i)) = a.copied f original (i+1) := by
  funext x
  by_cases hx : x = a.dst+i
  · subst x; simp [AdviceLayout.copied]
  · rw [Function.update_of_ne hx]
    unfold AdviceLayout.copied
    split_ifs <;> first | rfl | omega

/-- A requested literal slot is inside the corresponding processor's input segment. -/
theorem AdviceLayout.src_lt_input {a : AdviceLayout} {f : BroadcastFrame} {w base : ℕ}
    (fit : a.Fits f w base) {i : ℕ} (hi : i < a.count) : a.src f i < f.processors*f.stride := by
  have h₁ : a.offset < f.stride := by unfold BroadcastFrame.stride; have := fit.literal; omega
  have h₂ := Nat.mul_le_mul_right f.stride (hi.trans_le fit.count : i < f.processors)
  rw [Nat.succ_mul] at h₂
  unfold src; omega

private structure AdviceState (a : AdviceLayout) (f : BroadcastFrame) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (i : ℕ) (z : NatState) : Prop where
  off : z.reg 34 = a.offset
  count : z.reg 35 = a.count
  dst : z.reg 36 = a.dst
  stride : z.reg 38 = f.stride
  cursor : z.reg 39 = i
  one : z.reg 40 = 1
  two : z.reg 41 = 2
  memory : z.mem = a.copied f original i
  keep : ∀ j : Reg, j.val < 30 → z.reg j = bank j

private theorem advice_setup {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val) :
    BoundedRun pub macros literalAdviceSetup s m literalAdviceSetup.slots
      (AdviceState a f (readings m) (readings s) 0) := by
  obtain ⟨_,r,p,lit,link,_,_⟩ := image
  obtain ⟨off,count,dst⟩ := fields
  have hs : f.stride < 2^w := by
    have hh := Nat.le_mul_of_pos_left f.stride fit.procs
    exact hh.trans_lt (fit.input.trans_lt (pub 0).isLt)
  have size : (pub 0).val + 28 < 2^w := by have := fit.frame; have := fit.out; omega
  have nonzero : w ≠ 0 := by rintro rfl; simp at size
  have read (d : Reg) (k : Word 8) (hk : k.val ≤ 28) (t : Reg → ℕ) :
      (readFrame d 62 63 k).safeReadOnly w (readings pub) (readings m) t := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,readings]
    omega
  have guard : ¬ f.processors < a.count := Nat.not_lt.mpr room.count
  have safe : literalAdviceSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,readFrameFixed,requireLt,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r,p,lit,link,off,count,dst,guard,
      room.literal,read _ _ (by decide : (1:Word 8).val ≤ 28),
      read _ _ (by decide : (2:Word 8).val ≤ 28), read _ _ (by decide : (3:Word 8).val ≤ 28),
      read _ _ (by decide : (4:Word 8).val ≤ 28), read _ _ (by decide : (26:Word 8).val ≤ 28),
      read _ _ (by decide : (27:Word 8).val ≤ 28), read _ _ (by decide : (28:Word 8).val ≤ 28)]
    have := fit.three
    unfold BroadcastFrame.stride at hs
    omega
  obtain ⟨es,t,run,cap,val⟩ := literalAdviceSetup.runReadOnly pub macros m s safe
  refine ⟨es,t,m,run,cap,?_⟩
  constructor
  case keep =>
    intro j hj
    exact (congrFun val j).trans (literalAdviceSetup.evalNat_protected _ _ _
      (by decide : literalAdviceSetup.protects 30 = true) j hj)
  case memory => funext x; simp [AdviceLayout.copied,NatState.ofWords]
  all_goals
    change readings t _ = _
    rw [val]
    simp (config := {decide := true}) [literalAdviceSetup,Code.block,
      Code.evalNat,readFrameFixed,addressOp,requireLt,r,p,lit,link,off,count,dst,guard,
      room.literal,BroadcastFrame.stride,Nat.add_comm,Nat.mul_comm]

private theorem advice_bit {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bank : Reg → ℕ)
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, original (a.src f i) < 2)
    (i : ℕ) (hi : i < a.count) (s : Bank w) (m : Memory w)
    (hs : AdviceState a f original bank i (.ofWords s m)) :
    BoundedRun pub macros literalAdviceBit s m literalAdviceBit.slots (AdviceState a f original bank (i+1)) := by
  let st := NatState.ofWords s m
  have off : st.reg 34 = a.offset := hs.off
  have count : st.reg 35 = a.count := hs.count
  have dest : st.reg 36 = a.dst := hs.dst
  have stride : st.reg 38 = f.stride := hs.stride
  have cur : st.reg 39 = i := hs.cursor
  have one : st.reg 40 = 1 := hs.one
  have two : st.reg 41 = 2 := hs.two
  have addr := AdviceLayout.src_lt_input room hi
  have inside : i*f.stride+a.offset < 2^w := addr.trans_le (fit.input.trans (pub 0).isLt.le)
  have outside : ¬ (a.dst ≤ a.src f i ∧ a.src f i - a.dst < i) :=
    fun h => room.sourceDisjoint _ addr ⟨h.1,h.2.trans hi⟩
  have originalBit : st.mem (i*f.stride+a.offset) = original (a.src f i) :=
    (congrFun hs.memory _).trans (a.copied_outside f original outside)
  have bit := boolean i hi
  have stridePos : 0 < f.stride := by unfold BroadcastFrame.stride; have := room.literal; omega
  have procFits : f.processors < 2^w :=
    (Nat.le_mul_of_pos_right _ stridePos).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have safe : literalAdviceBit.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedSafe,Code.fixedEval,
      requireLt,Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,cur,stride,off,dest,one,two,originalBit,bit]
    have := room.dest
    have := room.count
    omega
  apply (literalAdviceBit.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  case keep =>
    intro j hj
    exact (literalAdviceBit.fixedEval_protected (readings pub) st
      (by decide : literalAdviceBit.protects 30 = true) j hj).trans (hs.keep j hj)
  case memory =>
    change (literalAdviceBit.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,stride,off,dest,two,originalBit,bit,← copied_next]
    exact congrArg (fun b => Function.update b (a.dst+i) (original (a.src f i))) hs.memory
  all_goals
    change (literalAdviceBit.fixedEval (readings pub) st).reg _ = _
    simp (config := {decide := true}) [literalAdviceBit,Code.block,Code.fixedEval,Code.evalNat,
      requireLt,addressOp,cur,one,off,dest,two,stride,originalBit,bit,count]

/-- A fitted finite word table copies exactly the declared physical literal bits.
The formula for the memory image covers every address, including untouched
input tapes and frame slots. Each copied bit uses a constant number of ticks. -/
theorem readLiteralAdvice_run {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    BoundedRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) := by
  have start := advice_setup f a pub macros s m image fields fit room
  let I := AdviceState a f (readings m) (readings s)
  have loop t mt (h : I 0 (.ofWords t mt)) := run_counted_loop pub macros 39 35 literalAdviceBit
    a.count literalAdviceBit.slots I (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi => advice_bit f a pub macros (readings m) (readings s) fit room boolean i hi)
    0 (Nat.zero_le _) t mt h
  apply (start.seq loop).mono
  · simp [Nat.add_assoc]
  · exact fun _ h => ⟨h.memory,h.keep⟩

/-- Arbitrary successful native returns have the identical memory image and
preserve the same low registers. -/
theorem readLiteralAdvice_test {w : ℕ} (f : BroadcastFrame) (a : AdviceLayout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fields : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (room : a.Fits f w (pub 0).val)
    (boolean : ∀ i < a.count, readings m (a.src f i) < 2) :
    TestRun pub macros readLiteralAdvice s m (literalAdviceSetup.slots+a.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = a.copied f (readings m) a.count ∧ ∀ j : Reg, j.val < 30 → z.reg j = (s j).val) :=
  (readLiteralAdvice_run f a pub macros s m image fields fit room boolean).asTest (by decide)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableEvents.lean
section

/-! # Choice-free, positive traces of the native scheduling instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An ordinary unsigned fragment has no private calls, binary choices, or sign operations. -/
def Code.unsigned : Code → Bool
  | .sign .. | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.unsigned && b.unsigned
  | .whileLt _ _ a => a.unsigned
  | _ => true

private theorem atom_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (hc : c.unsigned = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) :
    bs = [] ∧ z = .plus := by
  cases c with
  | binary op d x y =>
    by_cases h : (op = .div ∨ op = .mod) ∧ s y = 0
    · simp only [Code.atom, ite_eq_left h, TeamRAM.Instr.advance, reduceCtorEq] at ha
    · simp only [Code.atom, ite_eq_right h] at ha
      cases bs <;> cases v <;> simp_all [TeamRAM.Instr.advance]
  | load | store =>
    cases bs <;> cases v with
    | nil => simp_all [Code.atom, TeamRAM.Instr.advance]
    | cons v vs => cases vs <;> simp_all [Code.atom, TeamRAM.Instr.advance]
  | _ => cases bs <;> cases v <;> simp_all [Code.unsigned, Code.atom, TeamRAM.Instr.advance]

/-- Every recorded event in a successfully executed unsigned program consumes no
choices and contributes positive sign. This includes all loop guards. -/
theorem Runs.unsigned_events {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.unsigned = true) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  induction r with
  | atom _ _ ha =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact atom_positive hc ha
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih hl e) (ih' hr e)
  | ifLt _ ih | ifEq _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨rfl,rfl⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hc e) (ih' hc e)

/-- The scheduling program has only deterministic unsigned opcodes. -/
theorem scheduleTable_unsigned : scheduleTable.unsigned = true := by decide

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactWriteModel.lean
section

/-! # Fixed native instructions for packing a private descriptor

The caller supplies the machine width, source base, payload length and destination base
in registers two through five. Each pair of payload instructions emits a one marker
followed by the actual Boolean word read from the source. Register nine accumulates
the current word, with register ten holding its next binary place value. The final store
writes the partially filled word containing the mandatory zero terminator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

/-- Zero the cursor and accumulator and initialize the binary place and word address. -/
def setup : Code := .block [.constant 0 0, .constant 1 1, .copy 6 0, .copy 7 5,
  .copy 8 0, .copy 9 0, .copy 10 1]

/-- Write a completed word, advance the output address and reset the binary place. -/
def flush : Code := .block [.store 7 9, .binary .add 7 7 1, .copy 8 0, .copy 9 0, .copy 10 1]

/-- Append a bit to the current little-endian word. Only the last bit triggers a store. -/
def emit (bit : Reg) : Code := .block [.ifEq bit 0 .nop (.binary .add 9 9 10),
  .binary .add 8 8 1, .ifEq 8 2 flush (.binary .add 10 10 10)]

/-- Read and check a Boolean payload word, emit the marker and digit, and advance the input cursor. -/
def step : Code := .block [.binary .add 12 3 6, .load 11 12,
  .ifEq 11 0 .nop (requireEq 11 1), emit 1, emit 11, .binary .add 6 6 1]

/-- The packed descriptor writer, including the single store for the terminator and padding. -/
def writer : Code := .seq setup (.seq (.whileLt 6 4 step) (.store 7 9))

/-- Original memory outside the completed prefix, target word values inside it. -/
def image (words original : ℕ → ℕ) (dst k a : ℕ) : ℕ :=
  if dst ≤ a ∧ a-dst < k then words (a-dst) else original a

/-- The numerical accumulator and actual memory image after emitting exactly `j` bits. -/
structure At (w dst : ℕ) (words original : ℕ → ℕ) (j : ℕ) (z : NatState) : Prop where
  /-- Current output address. -/
  address : z.reg 7 = dst+j/w
  /-- Bits filled in the current word. -/
  used : z.reg 8 = j%w
  /-- Low-order bits already written into the accumulator. -/
  value : z.reg 9 = words (j/w) % 2^(j%w)
  /-- Place value of the next bit in the current word. -/
  place : z.reg 10 = 2^(j%w)
  /-- Exact completed-word prefix and unchanged remainder of memory. -/
  memory : z.mem = image words original dst (j/w)

/-- Register values retained across all iterations of the payload scan. -/
structure Ready (w src n dst i : ℕ) (z : NatState) : Prop where
  /-- Zero. -/
  zero : z.reg 0 = 0
  /-- One. -/
  one : z.reg 1 = 1
  /-- Machine word width. -/
  width : z.reg 2 = w
  /-- Input base. -/
  source : z.reg 3 = src
  /-- Input word count. -/
  length : z.reg 4 = n
  /-- Output base. -/
  destination : z.reg 5 = dst
  /-- Current input index. -/
  index : z.reg 6 = i

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactWriteStep.lean
section

/-! # Safe native emission of a single packed bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactWrite

open VPVNP.BurstRAM

/-- Storing the next completed word extends the exact output prefix by one. -/
theorem image_succ (words original : ℕ → ℕ) (dst k : ℕ) :
    Function.update (image words original dst k) (dst+k) (words k) = image words original dst (k+1) := by
  funext a
  by_cases h : a = dst+k
  · subst a
    simp [image]
  · rw [Function.update_of_ne h]
    unfold image
    split_ifs <;> first | rfl | omega

private theorem low_succ (x p : ℕ) : x % 2^(p+1) =
    if x.testBit p then x % 2^p + 2^p else x % 2^p := by
  rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2^p % 2 = 1
  · simp [h]
  · have h0 : x / 2^p % 2 = 0 := by omega
    simp [h0]

private def put (d : Reg) : Code := .ifEq d 0 .nop (.binary .add 9 9 10)
private def next : Code := .seq (.binary .add 8 8 1) (.ifEq 8 2 flush (.binary .add 10 10 10))

/-- Append a bit read from the declared register. The register bank and memory agree with
the next bit position of the true target word; a full word is stored and the place resets. -/
theorem emit_run {w src n dst i j : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (d : Reg) (words original : ℕ → ℕ)
    (hw : 0 < w) (wordFit : words (j/w) < 2^w) (room : dst + (j+1)/w < 2^w)
    (h : Ready w src n dst i (.ofWords s m)) (before : At w dst words original j (.ofWords s m))
    (digit : (s d).val = ((words (j/w)).testBit (j%w)).toNat) :
    BoundedRun pub macros (emit d) s m (emit d).slots (fun z =>
      Ready w src n dst i z ∧ At w dst words original (j+1) z ∧ z.reg 11 = (s 11).val) := by
  let z := NatState.ofWords s m
  let env := readings pub
  let p := j%w
  let q := j/w
  let x := words q
  let u : NatState := ⟨Function.update z.reg 9 (x % 2^(p+1)), z.mem⟩
  have hbit : z.reg d = (x.testBit p).toNat := digit
  have hwidth : w < 2^w := h.width.symm.trans_lt (s 2).isLt
  have hp : p < w := Nat.mod_lt j hw
  have hlo : x % 2^p + 2^p < 2^w := by
    have hm := Nat.mod_lt x (Nat.two_pow_pos p)
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show p+1 ≤ w by omega)
    rw [pow_succ] at he
    omega
  have v : z.reg 9 = x % 2^p := before.value
  have pl : z.reg 10 = 2^p := before.place
  have hz : z.reg 0 = 0 := h.zero
  have prep : (put d).fixedSafe w env z ∧ (put d).fixedEval env z = u := by
    cases hb : x.testBit p with
    | false =>
      have low : x % 2^(p+1) = x % 2^p := by rw [low_succ, hb]; rfl
      simp [put, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
        hbit, hb, hz, u, low, ← v, Function.update_eq_self]
    | true =>
      have low : x % 2^(p+1) = x % 2^p + 2^p := by rw [low_succ, hb]; rfl
      simp [put, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
        hbit, hb, hz, u, low, v, pl, addressOp, addressOpFits, hlo]
  have ur (k : Reg) (hk : k ≠ 9) : u.reg k = z.reg k := Function.update_of_ne hk ..
  have up : u.reg 8 = p := (ur 8 (by decide)).trans before.used
  have uq : u.reg 7 = dst+q := (ur 7 (by decide)).trans before.address
  have u1 : u.reg 1 = 1 := (ur 1 (by decide)).trans h.one
  have u0 : u.reg 0 = 0 := (ur 0 (by decide)).trans h.zero
  have uw : u.reg 2 = w := (ur 2 (by decide)).trans h.width
  have upow : u.reg 10 = 2^p := (ur 10 (by decide)).trans pl
  have uv : u.reg 9 = x % 2^(p+1) := by simp [u]
  have um : u.mem = image words original dst q := before.memory
  have hinc : p+1 < 2^w := by omega
  let y := next.fixedEval env u
  have finish : next.fixedSafe w env u ∧ At w dst words original (j+1) y := by
    by_cases last : p+1 = w
    · have mr : (j+1)%w = 0 := by rw [← Nat.mod_add_mod j w 1, show j%w+1 = w from last, Nat.mod_self]
      have qr : (j+1)/w = q+1 := Nat.succ_div_of_mod_eq_zero mr
      have full : words q % 2^w = words q := Nat.mod_eq_of_lt wordFit
      have addrFit : dst+q+1 < 2^w := by rw [qr] at room; omega
      constructor
      · simp (config := {decide := true}) [next, flush, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits, up, u1, uw, uq, last, addrFit, hwidth]
      · constructor <;> simp (config := {decide := true}) [y, next, flush, Code.block, Code.fixedEval,
          Code.evalNat, addressOp, up, u1, u0, uw, uq, uv, um, mr, qr, last, full, Nat.add_assoc, x, image_succ, Nat.mod_one]
    · have hp' : p+1 < w := by omega
      have mr : (j+1)%w = p+1 := by
        rw [← Nat.mod_add_mod j w 1, Nat.mod_eq_of_lt hp']
      have qr : (j+1)/w = q := Nat.succ_div_of_mod_ne_zero (by rw [mr]; omega)
      have grow : 2^p+2^p < 2^w := by
        have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) hp'
        rw [pow_succ] at hh
        omega
      constructor
      · simp (config := {decide := true}) [next, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits, up, u1, uw, upow, last, hinc, grow]
      · constructor <;> simp (config := {decide := true}) [y, next, Code.fixedEval, Code.evalNat,
          addressOp, up, u1, uw, uq, uv, um, mr, qr, upow, last, pow_succ, Nat.mul_two, x]
  have safe : (emit d).fixedSafe w env z := by
    change (put d).fixedSafe w env z ∧ next.fixedSafe w env ((put d).fixedEval env z)
    exact ⟨prep.1,prep.2 ▸ finish.1⟩
  apply (Code.runFixed (emit d) pub macros s m safe).mono le_rfl
  rintro _ rfl
  have protect (k : Reg) (hk : k.val < 7) :
      ((emit d).fixedEval env z).reg k = z.reg k :=
    (emit d).fixedEval_protected env z (lo := 7) (by rfl) k hk
  refine ⟨⟨(protect 0 (by decide)).trans h.zero, (protect 1 (by decide)).trans h.one,
    (protect 2 (by decide)).trans h.width, (protect 3 (by decide)).trans h.source,
    (protect 4 (by decide)).trans h.length, (protect 5 (by decide)).trans h.destination,
    (protect 6 (by decide)).trans h.index⟩,?_,?_⟩
  · change At w dst words original (j+1) (next.fixedEval env ((put d).fixedEval env z))
    rw [prep.2]
    exact finish.2
  · change (next.fixedEval env ((put d).fixedEval env z)).reg 11 = (s 11).val
    rw [prep.2]
    have keep : u.reg 11 = (s 11).val := ur 11 (by decide)
    by_cases last : p+1=w <;>
      simp (config := {decide := true}) [next, flush, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, up, u1, uw, last, keep]

end RoutingISA.CompactWrite

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableModel.lean
section

/-! # Allocated arrays and their mathematical scheduling image

The input frame names all six disjoint address intervals. Transmission records use seven
words. The scheduler reads their kind, endpoints, and width. The remaining fields describe
payload locations and are left untouched. The output width table is upper triangular and
the ordinal of a record is the prefix width of its endpoint pair.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory intervals occupied by the scheduler. -/
inductive TableArray where
  | frame | records | widths | offsets | used | ordinals
  deriving DecidableEq

/-- Addresses and dimensions carried by the packed scheduling frame. -/
structure TableLayout where
  /-- Base of the public frame. -/
  frame : ℕ
  /-- Number of physical teams. -/
  teams : ℕ
  /-- Number of transmission records. -/
  count : ℕ
  /-- Base of the array of seven-word transmission records. -/
  records : ℕ
  /-- Base of the square table of pair widths. -/
  widths : ℕ
  /-- Base of the cubic table of partner offsets. -/
  offsets : ℕ
  /-- Base of the square table of oriented leg totals. -/
  used : ℕ
  /-- Base of the transmission record prefix ordinals. -/
  ordinals : ℕ

/-- Initial address of an allocated interval. -/
def TableLayout.base (l : TableLayout) : TableArray → ℕ
  | .frame => l.frame
  | .records => l.records
  | .widths => l.widths
  | .offsets => l.offsets
  | .used => l.used
  | .ordinals => l.ordinals

/-- Number of words occupied by the corresponding interval. -/
def TableLayout.length (l : TableLayout) : TableArray → ℕ
  | .frame => 21
  | .records => 7*l.count
  | .widths | .used => l.teams^2
  | .offsets => l.teams^3
  | .ordinals => l.count

/-- Membership in the allocated half-open interval, using ordinary word addresses. -/
def TableLayout.contains (l : TableLayout) (a : TableArray) (i : ℕ) : Prop :=
  l.base a ≤ i ∧ i < l.base a+l.length a

/-- The six intervals are disjoint and addressable, including the square loop bound
stored as a word and the positive relay period `teams-2`. -/
structure TableLayout.Allocated (l : TableLayout) (w : ℕ) : Prop where
  /-- At least three teams are available. -/
  teamCount : 2 < l.teams
  /-- The squared team count itself fits a register. -/
  square : l.teams^2 < 2^w
  /-- Every occupied address fits an unsigned word. -/
  fits : ∀ a, l.base a + l.length a ≤ 2^w
  /-- Distinct arrays occupy disjoint intervals. -/
  separate : ∀ a b i, a ≠ b → l.contains a i → ¬ l.contains b i

/-- Public transmission columns accessed during schedule construction. -/
structure TableRow where
  /-- Kind zero or one. -/
  kind : ℕ
  /-- First team endpoint. -/
  first : ℕ
  /-- Second team endpoint. -/
  second : ℕ
  /-- The number of wire bits carried by this record. -/
  width : ℕ

/-- Register values shared by the setup and the scheduling loops. -/
def TableLayout.regValue (l : TableLayout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.teams | 4 => l.teams*l.teams | 5 => l.teams-2
  | 6 => l.records | 7 => l.count | 8 => l.widths | 9 => l.offsets | 10 => l.used
  | 11 => l.ordinals | 12 => 7 | _ => 0

/-- The thirteen persistent configuration registers have their declared contents. -/
def TableLayout.ready (l : TableLayout) (s : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → s.reg j = l.regValue j.val

/-- Straight-line code writing only scratch registers preserves the scheduling configuration. -/
theorem TableLayout.ready_fixed {l : TableLayout} {z : NatState} (h : l.ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.ready (c.fixedEval pub z) := by
  intro j hj
  exact (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- The frame slot values loaded by the scheduler. -/
def TableLayout.frameFields (l : TableLayout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+1) = l.teams ∧ mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.count ∧
  mem (l.frame+16) = l.widths ∧ mem (l.frame+17) = l.offsets ∧ mem (l.frame+18) = l.used ∧
  mem (l.frame+20) = l.ordinals

/-- Contents of the four columns of the transmission record used by the public pass. -/
def TableLayout.recordsMatch (l : TableLayout) (row : ℕ → TableRow) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.count, let b := 7*i+l.records
    mem b = (row i).kind ∧ mem (b+1) = (row i).first ∧
      mem (b+2) = (row i).second ∧ mem (b+3) = (row i).width

/-- Row-major unordered pair key, always in the upper triangle. -/
def TableLayout.pairKey (l : TableLayout) (u v : ℕ) : ℕ := min u v*l.teams+max u v

/-- Width contributed to a specific pair by a prefix of the descriptor table. -/
def TableLayout.pairWidth (l : TableLayout) (row : ℕ → TableRow) (i key : ℕ) : ℕ :=
  ∑ j ∈ range i, if (row j).first ≠ (row j).second ∧ l.pairKey (row j).first (row j).second = key
    then (row j).width else 0

/-- The starting ordinal assigned to a transmission interval by the public pass. -/
def TableLayout.ordinal (l : TableLayout) (row : ℕ → TableRow) (i : ℕ) : ℕ :=
  if (row i).first = (row i).second then 0 else l.pairWidth row i (l.pairKey (row i).first (row i).second)

/-- One partner's length on an oriented leg, from the actual round-robin schedule. -/
def TableLayout.partnerLength (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  if h : u < l.teams ∧ v < l.teams ∧ j < l.teams then
    Routing.scheduledLength ⟨u,h.1⟩ ⟨j,h.2.2⟩ ⟨v,h.2.1⟩ (l.pairWidth row l.count (l.pairKey u j))
  else 0

/-- Offset of partner `j`, or total length at the terminal index `j=teams`. -/
def TableLayout.legPrefix (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  ∑ k ∈ range j, l.partnerLength row u v k

/-- Well-formed public endpoint descriptors with addressable total widths. -/
structure TableLayout.RowsFit (l : TableLayout) (w : ℕ) (row : ℕ → TableRow) : Prop where
  /-- All records have a valid kind and two in-range endpoints. -/
  labels : ∀ i < l.count, (row i).kind < 2 ∧ (row i).first < l.teams ∧ (row i).second < l.teams
  /-- Sum of every recorded width fits in one word. -/
  widths : (∑ i ∈ range l.count, (row i).width) < 2^w

/-- A stored index has the form base plus an offset within the corresponding array. -/
theorem TableLayout.contains_offset (l : TableLayout) {a : TableArray} {i : ℕ} (hi : i < l.length a) :
    l.contains a (l.base a+i) := ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _⟩

/-- Prefix pair width is at most the sum of the original widths, independent of the number
of represented bits. -/
theorem TableLayout.pairWidth_le_sum (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i ≤ l.count) (key : ℕ) : l.pairWidth row i key ≤ ∑ j ∈ range l.count, (row j).width :=
  (Finset.sum_le_sum fun j _ => by split <;> omega).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISATableBounds.lean
section

/-! # Address and width bounds of the physical scheduling arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

variable {l : TableLayout} {w : ℕ}

/-- Row-major addresses below a pair of in-range team indices fit in the square table. -/
theorem pairKey_bound {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    u*l.teams+v < l.teams^2 := by
  calc
    u*l.teams+v < (u+1)*l.teams := by rw [Nat.add_mul]; omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hu

/-- A row-major triple address lies below the cubic table length. -/
theorem tripleKey_bound {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams) :
    (u*l.teams+v)*l.teams+j < l.teams^3 := by
  calc
    _ < (u*l.teams+v+1)*l.teams := by rw [Nat.add_mul (u*l.teams+v) 1 l.teams, one_mul]; omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (pairKey_bound hu hv)

/-- Unordered pair addresses occupy the declared square table. -/
theorem TableLayout.pairKey_lt {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    l.pairKey u v < l.teams^2 := pairKey_bound ((min_le_left ..).trans_lt hu) (max_lt hu hv)

/-- Every interval member represents an actual word address. -/
theorem TableLayout.Allocated.address {a : TableArray} {i : ℕ} (al : l.Allocated w) (hi : l.contains a i) :
    i < 2^w := hi.2.trans_le (al.fits a)

/-- The record count itself fits, since each actual record occupies seven words. -/
theorem TableLayout.Allocated.countFits (al : l.Allocated w) : l.count < 2^w := by
  have h : l.records+7*l.count ≤ 2^w := al.fits .records
  have : 0 < 2^w := by positivity
  omega

/-- The one-word squared loop bound covers the team count. -/
theorem TableLayout.Allocated.teamsFit (al : l.Allocated w) : l.teams < 2^w :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt al.square

/-- Every proper prefix of the oriented leg table is bounded by its terminal total. -/
theorem TableLayout.legPrefix_mono (l : TableLayout) (row : ℕ → TableRow) (u v : ℕ)
    {j k : ℕ} (h : j ≤ k) : l.legPrefix row u v j ≤ l.legPrefix row u v k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- Cumulative pair width is monotone as more transmission records are scanned. -/
theorem TableLayout.pairWidth_mono (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    {i j : ℕ} (h : i ≤ j) : l.pairWidth row i key ≤ l.pairWidth row j key :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- A nonlocal record's whole interval fits in the unordered-pair table entry
at the end of the scheduling pass. -/
theorem TableLayout.ordinal_add_width_le (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.ordinal row i + (row i).width ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hi
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

/-- Distinct nonlocal intervals on the same unordered pair occupy disjoint ordinal ranges. -/
theorem TableLayout.ordinal_order (l : TableLayout) (row : ℕ → TableRow) {i j : ℕ}
    (hij : i < j) (hi : (row i).first ≠ (row i).second) (hj : (row j).first ≠ (row j).second)
    (he : l.pairKey (row i).first (row i).second = l.pairKey (row j).first (row j).second) :
    l.ordinal row i + (row i).width ≤ l.ordinal row j := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hij
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hi, hj, ← he] using h

private theorem stride_le (period start width : ℕ) : Routing.strideCount period start width ≤ width := by
  unfold Routing.strideCount
  split
  · omega
  · have h := Nat.div_le_self (width-1-start) period
    omega

private theorem length_le (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) :
    l.partnerLength row u v j ≤ l.pairWidth row l.count (l.pairKey u j) := by
  unfold TableLayout.partnerLength
  split
  · rw [Routing.scheduledLength_formula]
    split
    · exact stride_le ..
    · omega
  · omega

private theorem key_injective {u : ℕ} (hu : u < l.teams) {j k : ℕ} (hj : j < l.teams)
    (hk : k < l.teams) (h : l.pairKey u j = l.pairKey u k) : j = k := by
  have hq := congrArg (· / l.teams) h
  have hr := congrArg (· % l.teams) h
  have pos : 0 < l.teams := by omega
  change (min u j*l.teams+max u j)/l.teams = (min u k*l.teams+max u k)/l.teams at hq
  change (min u j*l.teams+max u j)%l.teams = (min u k*l.teams+max u k)%l.teams at hr
  rw [Nat.mul_comm (min u j), Nat.mul_comm (min u k)] at hq
  simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt (max_lt hu hj),
    Nat.div_eq_of_lt (max_lt hu hk), Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (max_lt hu hj),
    Nat.mod_eq_of_lt (max_lt hu hk)] at hr
  omega

/-- An oriented leg never carries more bits than the sum of all transmission widths.
For a fixed endpoint, a record can contribute to at most one partner's length. -/
theorem TableLayout.legPrefix_le_sum (l : TableLayout) (row : ℕ → TableRow) {u : ℕ}
    (hu : u < l.teams) (v : ℕ) :
    l.legPrefix row u v l.teams ≤ ∑ j ∈ range l.count, (row j).width := by
  apply (Finset.sum_le_sum fun j (_ : j ∈ range l.teams) => length_le l row u v j).trans
  simp only [TableLayout.pairWidth]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : ∃ j ∈ range l.teams, (row i).first ≠ (row i).second ∧
      l.pairKey (row i).first (row i).second = l.pairKey u j
  · obtain ⟨j,hj,hq⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [hq]
    · intro k hk hkj
      split
      next h => exact (hkj (key_injective hu (Finset.mem_range.mp hk) (Finset.mem_range.mp hj) (h.2.symm.trans hq.2))).elim
      next => rfl
  · have hz : ∀ j ∈ range l.teams, ¬ ((row i).first ≠ (row i).second ∧
        l.pairKey (row i).first (row i).second = l.pairKey u j) := fun j hj hcond => h ⟨j,hj,hcond⟩
    rw [Finset.sum_eq_zero fun j hj => ite_eq_right (hz j hj)]
    exact Nat.zero_le _

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduledLength.lean
section

/-! # Reading the scheduled partner length with unsigned word instructions

The two conditional decrements count the omitted endpoints below the relay.
The quotient counts the residue positions of that relay among the pair's
transmissions. The division branch runs only when its numerator is nonnegative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A syntactic check that a named register is not written by a read-only fragment. -/
def Code.leaves (j : Reg) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (j ≠ d)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.leaves j && b.leaves j
  | _ => true

/-- Natural evaluation preserves every syntactically untouched register. -/
theorem Code.evalNat_leaves (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (j : Reg) (h : c.leaves j = true) : c.evalNat pub mem s j = s j := by
  induction c generalizing s with
  | seq a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact (ih₂ _ hb).trans (ih₁ _ ha)
  | ifLt x y a b ih₁ ih₂ | ifEq x y a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Code.evalNat]
    split
    · exact ih₁ _ ha
    · exact ih₂ _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    exact Function.update_of_ne (of_decide_eq_true h) ..
  | _ => rfl

/-- The word-level rank obtained by the two conditional decrements. -/
private def rankWord (a b v : ℕ) : ℕ :=
  let z := if a < v then v-1 else v
  if b < v then z-1 else z

private theorem rankWord_eq {a b v : ℕ} (hab : a < b) :
    rankWord a b v = Routing.unskip a (Routing.unskip b v) := by
  simp only [rankWord, Routing.unskip]
  split_ifs <;> omega

private def quotientWord : Code := .block [
  .binary .sub 28 18 1, .binary .sub 28 28 29, .binary .div 28 28 5, .binary .add 28 28 1]

private def rankTail : Code := .block [
  .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
  .ifLt 27 22 (.binary .sub 29 29 1) .nop, .ifLt 29 18 quotientWord .nop]

private theorem rankTail_spec {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a b v W period : ℕ) (hab : a < b) (hper : 0 < period) (hW : W < 2^w)
    (h1 : s 1 = 1) (h5 : s 5 = period) (h18 : s 18 = W) (h22 : s 22 = v)
    (h26 : s 26 = a) (h27 : s 27 = b) (h28 : s 28 = 0) :
    rankTail.safeReadOnly w pub mem s ∧
      rankTail.evalNat pub mem s 28 = Routing.strideCount period (rankWord a b v) W := by
  have bound (k : ℕ) (hk : k < W) : (W-1-k)/period+1 < 2^w := by
    have := Nat.div_le_self (W-1-k) period
    omega
  by_cases h₁ : a < v <;> by_cases h₂ : b < v <;> by_cases h₃ : rankWord a b v < W
  all_goals
    simp only [rankWord,h₁,h₂,↓reduceIte] at h₃
    simp (config := {decide := true}) [rankTail, quotientWord, Code.block, Code.evalNat,
      Code.safeReadOnly, addressOp, addressOpFits, Routing.strideCount, rankWord,
      h1,h5,h18,h22,h26,h27,h28,h₁,h₂,h₃,not_le_of_gt,hper, bound] <;> omega

private def sortedLength : Code := .block [
  orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19, rankTail]

private theorem sorted_spec {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (R base u v j W : ℕ) (hR : 2 < R) (hu : u ≠ j)
    (haddr : min u j*R+max u j+base < 2^w) (hW : W < 2^w)
    (hread : mem (min u j*R+max u j+base) = W)
    (h1 : s 1 = 1) (h3 : s 3 = R) (h5 : s 5 = R-2) (h8 : s 8 = base)
    (h21 : s 21 = u) (h22 : s 22 = v) (h23 : s 23 = j) (h28 : s 28 = 0) :
    sortedLength.safeReadOnly w pub mem s ∧ sortedLength.evalNat pub mem s 28 =
      Routing.strideCount (R-2) (rankWord (min u j) (max u j) v) W := by
  let a := min u j
  let b := max u j
  let o := (orderPair 21 23 26 27).evalNat pub mem s
  let p := (pairAddress 19 26 27 3 8).evalNat pub mem o
  let t := Function.update p (18 : Reg) (mem (p 19))
  have ho : o = Function.update (Function.update s 26 a) 27 b := by
    rcases lt_or_gt_of_ne hu with hij | hji
    · simp (config := {decide := true}) [o,a,b,orderPair,Code.evalNat,Code.block,h21,h23,hij,
        min_eq_left hij.le,max_eq_right hij.le]
    · simp (config := {decide := true}) [o,a,b,orderPair,Code.evalNat,Code.block,h21,h23,hji.not_gt,
        min_eq_right hji.le,max_eq_left hji.le]
  have hp : p = Function.update o 19 (a*R+b+base) := by
    simp (config := {decide := true}) [p,pairAddress,Code.block,Code.evalNat,addressOp,ho,h3,h8]
  have ht : t = Function.update p 18 W := by
    simp [t,hp,a,b,hread]
  have hab : a < b := by dsimp [a,b]; omega
  have tail := rankTail_spec pub mem t a b v W (R-2) hab (by omega) hW
    (by simp (config := {decide := true}) [ht,hp,ho,h1])
    (by simp (config := {decide := true}) [ht,hp,ho,h5])
    (by simp [ht])
    (by simp (config := {decide := true}) [ht,hp,ho,h22])
    (by simp (config := {decide := true}) [ht,hp,ho])
    (by simp (config := {decide := true}) [ht,hp,ho])
    (by simp (config := {decide := true}) [ht,hp,ho,h28])
  constructor
  · change (orderPair 21 23 26 27).safeReadOnly w pub mem s ∧
      (pairAddress 19 26 27 3 8).safeReadOnly w pub mem o ∧ True ∧ rankTail.safeReadOnly w pub mem t
    refine ⟨?_,?_, trivial,tail.1⟩
    · simp [orderPair,Code.block,Code.safeReadOnly]
    · simp (config := {decide := true}) [pairAddress, Code.block, Code.safeReadOnly, Code.evalNat,
        addressOpFits,addressOp,ho,h3,h8,a,b]
      omega
  · exact tail.2

/-- The scheduled length fragment is safe and reads exactly the partner's scheduled length. -/
theorem scheduledLengthWord_spec {w : ℕ} {l : TableLayout} (row : ℕ → TableRow)
    (pub : Arg → ℕ) (s : NatState) (al : l.Allocated w) (fit : l.RowsFit w row)
    (hr : l.ready s) {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : s.reg 21 = u) (h22 : s.reg 22 = v) (h23 : s.reg 23 = j)
    (hw : ∀ i < l.teams^2, s.mem (l.widths+i) = l.pairWidth row l.count i) :
    scheduledLengthWord.safeReadOnly w pub s.mem s.reg ∧
      scheduledLengthWord.evalNat pub s.mem s.reg 28 = l.partnerLength row u v j := by
  let t := Function.update s.reg (28 : Reg) (s.reg 0)
  have h0 : s.reg 0 = 0 := hr 0 (by decide)
  have regs (i : Reg) (hi : i ≠ 28) : t i = s.reg i := Function.update_of_ne hi ..
  have h21' := (regs 21 (by decide)).trans h21
  have h22' := (regs 22 (by decide)).trans h22
  have h23' := (regs 23 (by decide)).trans h23
  have h28' : t 28 = 0 := (Function.update_self ..).trans h0
  have he : l.partnerLength row u v j =
      if u ≠ j ∧ v ≠ u ∧ v ≠ j then
        Routing.strideCount (l.teams-2) (Routing.unskip (min u j) (Routing.unskip (max u j) v))
          (l.pairWidth row l.count (l.pairKey u j)) else 0 := by
    simp only [TableLayout.partnerLength, hu,hv,hj,true_and,↓reduceDIte,Routing.scheduledLength_formula,
      ne_eq, Fin.mk.injEq, Fin.coe_min, Fin.coe_max]
  let guard := Code.ifEq 21 22 .nop (.ifEq 21 23 .nop (.ifEq 22 23 .nop sortedLength))
  change (True ∧ guard.safeReadOnly w pub s.mem t) ∧ guard.evalNat pub s.mem t 28 = _
  rw [he]
  by_cases h₁ : u = v
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h₁,h28']
  by_cases h₂ : u = j
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₂,h28']
  by_cases h₃ : v = j
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₂,h₃,h28']
  have hread := hw _ (l.pairKey_lt hu hj)
  have Wfit := (l.pairWidth_le_sum row (i := l.count) le_rfl (l.pairKey u j)).trans_lt fit.widths
  have addr := al.address (l.contains_offset (a := .widths) (l.pairKey_lt hu hj))
  have hs := sorted_spec pub s.mem t l.teams l.widths u v j _ al.teamCount h₂
    (by simpa [TableLayout.base,TableLayout.pairKey,Nat.add_comm l.widths] using addr) Wfit
    (by simpa [TableLayout.pairKey,Nat.add_comm l.widths] using hread)
    ((regs 1 (by decide)).trans (hr 1 (by decide))) ((regs 3 (by decide)).trans (hr 3 (by decide)))
    ((regs 5 (by decide)).trans (hr 5 (by decide))) ((regs 8 (by decide)).trans (hr 8 (by decide)))
    h21' h22' h23' h28'
  rw [ite_eq_left (show u ≠ j ∧ v ≠ u ∧ v ≠ j from ⟨h₂,Ne.symm h₁,h₃⟩)]
  simpa only [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₁,h₂,h₃,↓reduceIte,
    true_and, rankWord_eq (show min u j < max u j by omega)] using hs

/-- Actual native scheduled-length execution, preserving the physical memory and every
register outside the instruction fragment's scratch destinations. -/
theorem scheduledLengthWord_run {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (fit : l.RowsFit w row) (hr : l.ready (.ofWords s m))
    {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : readings s 21 = u) (h22 : readings s 22 = v) (h23 : readings s 23 = j)
    (hw : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) :
    ∃ es t, Runs pub macros scheduledLengthWord s m es t m ∧ traceCost es ≤ scheduledLengthWord.slots ∧
      l.ready (.ofWords t m) ∧ readings t 28 = l.partnerLength row u v j ∧
      ∀ i : Reg, scheduledLengthWord.leaves i = true → readings t i = readings s i := by
  obtain ⟨safe, eval⟩ := scheduledLengthWord_spec row (readings pub) (.ofWords s m) al fit hr
    hu hv hj h21 h22 h23 hw
  obtain ⟨es,t,r,cost,he⟩ := scheduledLengthWord.runReadOnly (w := w) pub macros m s safe
  refine ⟨es,t,r,cost,?_,(congrFun he 28).trans eval,fun i hi => (congrFun he i).trans
    (scheduledLengthWord.evalNat_leaves _ _ _ i hi)⟩
  intro i hi
  exact (congrFun he i).trans ((scheduledLengthWord.evalNat_protected _ _ _
    (lo := 13) (by decide) i (by omega)).trans (hr i hi))

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAOffsetMemory.lean
section

/-! # Partial memory images for the nested offset-table scan

Two row-major cursors count the completed triple offsets and pair totals.
Stores never change addresses outside these two arrays. The width table is
therefore readable throughout the nested pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The computed triple and pair prefixes, together with frame preservation. -/
structure OffsetMemory (l : TableLayout) (row : ℕ → TableRow) (old mem : ℕ → ℕ)
    (off used : ℕ) : Prop where
  /-- All earlier partner offsets have been written. -/
  front : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams, (u*l.teams+v)*l.teams+j < off →
    mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All earlier oriented leg totals have been written. -/
  total : ∀ u < l.teams, ∀ v < l.teams, u*l.teams+v < used →
    mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- Every address outside the two output arrays retains its original word. -/
  other : ∀ i, ¬ l.contains .offsets i → ¬ l.contains .used i → mem i = old i

variable {l : TableLayout} {row : ℕ → TableRow} {old mem : ℕ → ℕ} {off used w : ℕ}

theorem OffsetMemory.empty : OffsetMemory l row old old 0 0 := by
  constructor <;> intros <;> omega

private theorem unpack {R u v i j : ℕ} (hv : v < R) (hj : j < R)
    (h : u*R+v=i*R+j) : u=i ∧ v=j := by
  have hR : 0 < R := by omega
  have hq := congrArg (· / R) h
  have hr := congrArg (· % R) h
  change (u*R+v)/R=(i*R+j)/R at hq
  change (u*R+v)%R=(i*R+j)%R at hr
  simp only [Nat.mul_comm u R, Nat.mul_comm i R, Nat.mul_add_div hR, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hj, Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hj] at hr
  exact ⟨hq,hr⟩

theorem offset_contains {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams) :
    l.contains .offsets (tripleIndex l.offsets l.teams u v j) := by
  simpa only [TableLayout.base, TableLayout.length, tripleIndex, Nat.add_comm l.offsets] using
    l.contains_offset (a := .offsets) (tripleKey_bound hu hv hj)

theorem used_contains {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    l.contains .used (pairIndex l.used l.teams u v) := by
  simpa only [TableLayout.base, TableLayout.length, pairIndex, Nat.add_comm l.used] using
    l.contains_offset (a := .used) (pairKey_bound hu hv)

/-- The width array is disjoint from both outputs throughout the pass. -/
theorem OffsetMemory.width {i : ℕ} (h : OffsetMemory l row old mem off used)
    (ha : l.Allocated w) (hi : i < l.teams^2) : mem (l.widths+i) = old (l.widths+i) := by
  have hmem : l.contains .widths (l.widths+i) := l.contains_offset hi
  exact h.other _ (ha.separate _ _ _ (by decide) hmem) (ha.separate _ _ _ (by decide) hmem)

/-- Storing the next partner prefix advances exactly the triple cursor. -/
theorem OffsetMemory.store_front {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (hj : j < l.teams) (ha : l.Allocated w)
    (h : OffsetMemory l row old mem ((u*l.teams+v)*l.teams+j) used) :
    OffsetMemory l row old
      (Function.update mem (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))
      ((u*l.teams+v)*l.teams+j+1) used := by
  have here := offset_contains hu hv hj
  constructor
  · intro a ha' b hb c hc hlt
    by_cases he : (a*l.teams+b)*l.teams+c = (u*l.teams+v)*l.teams+j
    · obtain ⟨hp,rfl⟩ := unpack hc hj he
      obtain ⟨rfl,rfl⟩ := unpack hb hv hp
      exact Function.update_self ..
    · rw [Function.update_of_ne (by unfold tripleIndex; omega)]
      exact h.front a ha' b hb c hc (by omega)
  · intro a ha' b hb hp
    have hn := ha.separate _ _ _ (show TableArray.offsets ≠ .used by decide) here
    have hne : pairIndex l.used l.teams a b ≠ tripleIndex l.offsets l.teams u v j :=
      fun he => hn (he ▸ used_contains ha' hb)
    rw [Function.update_of_ne hne]
    exact h.total a ha' b hb hp
  · intro i h₁ h₂
    have hne : i ≠ tripleIndex l.offsets l.teams u v j := fun he => h₁ (he.symm ▸ here)
    rw [Function.update_of_ne hne]
    exact h.other i h₁ h₂

/-- Storing the terminal oriented leg total advances exactly the pair cursor. -/
theorem OffsetMemory.store_total {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (ha : l.Allocated w) (h : OffsetMemory l row old mem off (u*l.teams+v)) :
    OffsetMemory l row old
      (Function.update mem (pairIndex l.used l.teams u v) (l.legPrefix row u v l.teams))
      off (u*l.teams+v+1) := by
  have here := used_contains hu hv
  constructor
  · intro a ha' b hb c hc hp
    have hn := ha.separate _ _ _ (show TableArray.used ≠ .offsets by decide) here
    have hne : tripleIndex l.offsets l.teams a b c ≠ pairIndex l.used l.teams u v :=
      fun he => hn (he ▸ offset_contains ha' hb hc)
    rw [Function.update_of_ne hne]
    exact h.front a ha' b hb c hc hp
  · intro a ha' b hb hlt
    by_cases he : a*l.teams+b=u*l.teams+v
    · obtain ⟨rfl,rfl⟩ := unpack hb hv he
      exact Function.update_self ..
    · rw [Function.update_of_ne (by unfold pairIndex; omega)]
      exact h.total a ha' b hb (by omega)
  · intro i h₁ h₂
    have hne : i ≠ pairIndex l.used l.teams u v := fun he => h₂ (he.symm ▸ here)
    rw [Function.update_of_ne hne]
    exact h.other i h₁ h₂

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISANativeTags.lean
section

/-! # Recognizing native opcode tables of parametrized assembly fragments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Syntactic test for a program containing only native tags, allowing both alternatives of
a binary guess and excluding the separate sign and private-call tags. -/
def Code.nativeOnly : Code → Bool
  | .call .. | .sign .. => false
  | .seq a b | .choose a b | .ifLt _ _ a b | .ifEq _ _ a b => a.nativeOnly && b.nativeOnly
  | .whileLt _ _ a => a.nativeOnly
  | _ => true

/-- Every unsigned choice-free program consists of native tags. -/
theorem Code.nativeOnly_of_unsigned (c : Code) (h : c.unsigned = true) : c.nativeOnly = true := by
  induction c <;> simp_all [Code.unsigned,Code.nativeOnly,Bool.and_eq_true]

private theorem emit_tag (c : Code) (ok : c.nativeOnly = true) {p : ℕ} (lab : ℕ → Fin p) (pc a b : ℕ) :
    (c.emit lab pc a b).2 = .native := by
  induction c generalizing a b with
  | seq l r ih ih' | ifEq _ _ l r ih ih' | ifLt _ _ l r ih ih' | choose l r ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Code.emit]
    repeat' split
    all_goals first | rfl | exact ih hl .. | exact ih' hr ..
  | whileLt _ _ body ih =>
    simp only [Code.emit]
    split
    · rfl
    · exact ih ok ..
  | _ => first | rfl | contradiction

/-- Every emitted PC, including the fall-through halt, has the ordinary native tag. -/
theorem Code.program_tag_native (c : Code) (ok : c.nativeOnly = true) (pc : Fin (c.slots+1)) :
    c.program.tag pc = .native := by
  change (c.row pc).2 = _
  rw [Code.row]
  split
  · exact emit_tag c ok ..
  · rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end
