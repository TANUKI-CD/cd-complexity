-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.ProjectionDegree
import OAI.Computability.VPVNP.PerronSimplex
import OAI.Computability.VPVNP.QueryProgram
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.RAMTapeCeilLog
import OAI.Computability.VPVNP.ParseEvents
import Mathlib.Data.Finset.Lattice.Fold
import OAI.Computability.VPVNP.ParseIncidenceDefs
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.VPVNP.SmallPrime
import Mathlib.Data.ZMod.Defs
import OAI.Computability.VPVNP.StructuredStackClock
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

-- OAI/Computability/VPVNP/RAMTapeInputParameters.lean
section

/-!
# Preparing the physical reader's field lengths

Copy the unary input length before computing the address width and the live
bucket on separate passes. The incident width calculation reads both results,
after which the bucket tally can be erased. The raw input and the reader's data
fields are carried through every pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputParameters

/-- Work ports for the saved length, unary bucket, and the separate bucket and incident-width
computations. -/
inductive Work (K L : Type) where
  | lengthCopy | bucket | bucketWork (k : K) | widthWork (l : L)
  deriving DecidableEq, Fintype

private abbrev Registers (K L : Type) := InputPort ⊕ Work K L
private abbrev ones (k : ℕ) := List.replicate k true

variable {K L : Type} [DecidableEq K] [DecidableEq L]

private def frame (base : Stacks InputPort) (size copy address bucket incident : ℕ) :
    Stacks (Registers K L)
  | .inl .size => ones size
  | .inl .addressCount => ones address
  | .inl .incidentCount => ones incident
  | .inl .tmp => []
  | .inl i => base i
  | .inr .lengthCopy => ones copy
  | .inr .bucket => ones bucket
  | .inr (.bucketWork _) | .inr (.widthWork _) => []

private def copyPort : CeilLog.Port → Registers K L
  | .src => .inl .size
  | .tmp => .inl .tmp
  | .out => .inr .lengthCopy

private def addressPort : CeilLog.Port → Registers K L
  | .src => .inr .lengthCopy
  | .tmp => .inl .tmp
  | .out => .inl .addressCount

private def copyLength : FiniteRoutine (Registers K L) :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd CeilLog.Port.src .out .tmp)).onPorts copyPort

private def addressWidth (B : ℕ) : FiniteRoutine (Registers K L) :=
  FiniteRoutine.ofStackCode (CeilLog.code B) addressPort .scan (· == .done)

private theorem copy_run (base : Stacks InputPort) (n : ℕ) :
    (copyLength (K := K) (L := L)).Runs (5*n+2) (frame base n 0 0 0 0) (frame base n n 0 0 0) := by
  let s : Tally.State CeilLog.Port := fun i => if i = .src then n else 0
  have run := Tally.copyAdd_runs CeilLog.Port.src .out .tmp (by decide) (by decide) (by decide) s rfl
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [copyPort]) run
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [frame, copyPort, Tally.encode, s, Function.update]
  · rintro (i | u) h
    · cases i <;> rfl
    · cases u <;> first | rfl | exact (h .out rfl).elim

private theorem address_run (B n : ℕ) (base : Stacks InputPort) :
    (addressWidth (K := K) (L := L) B).Runs (CeilLog.cost B n)
      (frame base n n 0 0 0) (frame base n 0 (B * Nat.clog 2 n) 0 0) := by
  apply FiniteRoutine.runs_ofStackCode_framed
    (by intro a b h; cases a <;> cases b <;> simp_all [addressPort])
    rfl rfl (fun z hz => by simp only [beq_iff_eq] at hz; subst z; rfl) (CeilLog.runs B n [])
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [frame, CeilLog.store, addressPort]
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .out rfl).elim
    · cases u <;> first | rfl | exact (h .src rfl).elim

private def clearCode : StackCode Unit Bool
  | false => .pop () (fun b => b.isNone)
  | true => .halt true

private def clearBucket : FiniteRoutine (Registers K L) :=
  FiniteRoutine.ofStackCode clearCode (fun _ => .inr .bucket) false id

private theorem clear_run (base : Stacks InputPort) (d H width : ℕ) :
    (clearBucket (K := K) (L := L)).Runs (H+1) (frame base 0 0 d H width) (frame base 0 0 d 0 width) := by
  have hh (h : ℕ) : StackRuns clearCode (h+1) false (fun _ => ones h) true (fun _ => []) := by
    induction h with
    | zero => exact .cons (.pop rfl) (.nil ..)
    | succ h ih =>
      refine .cons (.pop rfl) ?_
      convert ih using 1
      · simp [ones, List.replicate_succ]
      · funext j; cases j; simp [ones, List.replicate_succ]
  apply FiniteRoutine.runs_ofStackCode_framed (fun _ _ _ => Subsingleton.elim ..) rfl rfl
    (by intro z hz; cases z <;> simp_all [clearCode]) (hh H)
  · intro i; cases i; rfl
  · intro i; cases i; rfl
  · rintro (i | u) h
    · cases i <;> rfl
    · cases u <;> first | rfl | exact (h () rfl).elim

private def bucketPort : InputBucketFromSize.Port → Registers InputBucketFromSize.Port L
  | .size => .inl .size
  | .bucket => .inr .bucket
  | r => .inr (.bucketWork r)

private def computeBucket (p q : ℕ) (hq : 0 < q) :
    FiniteRoutine (Registers InputBucketFromSize.Port L) :=
  (InputBucketFromSize.routine p q hq).onPorts bucketPort

private theorem computeBucket_run (base : Stacks InputPort) (d p q n : ℕ)
    (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    ∃ t ≤ InputBucketFromSize.clockCoefficient p q * (n+1)^2,
      (computeBucket (L := L) p q hq).Runs t (frame base n 0 d 0 0)
        (frame base 0 0 d (2^BurstRAM.roundedUp p q n) 0) := by
  obtain ⟨t, ht, run⟩ := InputBucketFromSize.runs p q n hq hpq hn
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [bucketPort]) run
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .size rfl).elim
    · cases u <;> first | rfl | exact (h .bucket rfl).elim

/-- Scratch bank for preparing the physical input fields with the bucket and width subroutines. -/
abbrev Scratch := Work InputBucketFromSize.Port InputWidth.Port

private def widthPort : InputWidth.Port → InputPort ⊕ Scratch
  | .address => .inl .addressCount
  | .bucket => .inr .bucket
  | .incident => .inl .incidentCount
  | r => .inr (.widthWork r)

private def incidentWidth : FiniteRoutine (InputPort ⊕ Scratch) :=
  (FiniteRoutine.ofRoutine InputWidth.program.code).onPorts widthPort

private theorem incident_run (base : Stacks InputPort) (d H : ℕ) :
    incidentWidth.Runs (InputWidth.program.work (InputWidth.initial d H))
      (frame base 0 0 d H 0) (frame base 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [widthPort])
    (InputWidth.runs d H)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .incident rfl).elim
    · cases u <;> rfl

/-- The only length-dependent data are on stacks. The finite control depends
on the fixed address multiplier and rational exponent. -/
def routineKeep (B p q : ℕ) (hq : 0 < q) : FiniteRoutine (InputPort ⊕ Scratch) :=
  ((copyLength.followedBy (addressWidth B)).followedBy (computeBucket p q hq)).followedBy incidentWidth

/-- A parser-only run erases the bucket tally after preparing the two lengths. -/
def routine (B p q : ℕ) (hq : 0 < q) : FiniteRoutine (InputPort ⊕ Scratch) :=
  (routineKeep B p q hq).followedBy clearBucket

/-- The parameter stage preserves all reader stacks outside its working registers. -/
def readerFrame (base : Stacks InputPort) (size copy d H width : ℕ) : Stacks (InputPort ⊕ Scratch) :=
  frame base size copy d H width

/-- Parser stacks with their literal input and the unary counters. -/
def bank (raw : List Bool) (size copy d H width : ℕ) : Stacks (InputPort ⊕ Scratch) :=
  readerFrame (InputReader.prepared raw 0 0 []) size copy d H width

theorem bank_inl (raw : List Bool) (size copy d H width : ℕ) (i : InputPort) :
    bank raw size copy d H width (.inl i) =
      InputReader.prepared raw d width (List.replicate size true) i := by cases i <;> rfl

@[simp] theorem bank_bucket (raw : List Bool) (size copy d H width : ℕ) :
    bank raw size copy d H width (.inr .bucket) = List.replicate H true := rfl

theorem bank_inr_other (raw : List Bool) (size d H width : ℕ) (i : Scratch) (hi : i ≠ .bucket) :
    bank raw size 0 d H width (.inr i) = [] := by cases i <;> first | rfl | contradiction

theorem bank_inr_empty (raw : List Bool) (size d width : ℕ) (i : Scratch) :
    bank raw size 0 d 0 width (.inr i) = [] := by cases i <;> rfl

/-- Sum of instruction bounds for the five passes. -/
private def prepBudget (B p q n : ℕ) : ℕ :=
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  5*n+2 + CeilLog.cost B n + InputBucketFromSize.clockCoefficient p q * (n+1)^2 +
    InputWidth.program.work (InputWidth.initial d H)

/-- Step budget for preparing field widths, including erasure of the unary bucket copy. -/
def budget (B p q n : ℕ) := prepBudget B p q n + (2^BurstRAM.roundedUp p q n + 1)

set_option maxHeartbeats 1000000 in
private theorem keep_framed (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n)
    (base : Stacks InputPort) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ prepBudget B p q n, (routineKeep B p q hq).Runs t (readerFrame base n 0 0 0 0)
      (readerFrame base 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  obtain ⟨t, ht, hb⟩ := computeBucket_run (L := InputWidth.Port) base d p q n hq hpq hn
  have copy := copy_run (K := InputBucketFromSize.Port) (L := InputWidth.Port) base n
  have addr := address_run (K := InputBucketFromSize.Port) (L := InputWidth.Port) B n base
  have first := FiniteRoutine.Runs.followedBy copy addr
  have second := FiniteRoutine.Runs.followedBy first hb
  have third := FiniteRoutine.Runs.followedBy second (incident_run base d H)
  refine ⟨_, ?_, third⟩
  unfold prepBudget
  exact Nat.add_le_add_right (Nat.add_le_add_left ht _) _

/-- Keep the bucket tally for subsequent validation after parsing the address and incident fields. -/
theorem runs_keep (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) (raw : List Bool) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routineKeep B p q hq).Runs t (bank raw n 0 0 0 0)
      (bank raw 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  obtain ⟨t, ht, h⟩ := keep_framed B p q n hq hpq hn (InputReader.prepared raw 0 0 [])
  exact ⟨t, ht.trans (Nat.le_add_right ..), h⟩

theorem runs_framed (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n)
    (base : Stacks InputPort) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routine B p q hq).Runs t (readerFrame base n 0 0 0 0)
      (readerFrame base 0 0 d 0 (RAMLayout.width d H ((d+10)^4))) := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  obtain ⟨t, ht, h⟩ := keep_framed B p q n hq hpq hn base
  exact ⟨_, Nat.add_le_add_right ht _, FiniteRoutine.Runs.followedBy h
    (clear_run base d H (RAMLayout.width d H ((d+10)^4)))⟩

/-- On the physical input tape the address and incident counts become available
to the parser and all private scratch stacks finish empty. -/
theorem runs (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) (raw : List Bool) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routine B p q hq).Runs t (bank raw n 0 0 0 0)
      (bank raw 0 0 d 0 (RAMLayout.width d H ((d+10)^4))) :=
  runs_framed B p q n hq hpq hn _

/-- A constant depending only on the address multiplier and fixed exponent. -/
def clockCoefficient (B p q : ℕ) : ℕ :=
  7 + (B+32) + InputBucketFromSize.clockCoefficient p q + 917*(B+13)^7 + 3

/-- A polynomial clock for preparing both input fields, uniform in the tape length. -/
theorem budget_le (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    budget B p q n ≤ clockCoefficient B p q * (n+1)^7 := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hd : d ≤ B*n := Nat.mul_le_mul_left _ hc
  have hH : H ≤ 2*n := InputBucketFromSize.bucket_le hq hpq hn
  have hw : d+H+11 ≤ (B+13)*(n+1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have h₁ : n+1 ≤ (n+1)^7 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 7)
  have h₂ : (n+1)^2 ≤ (n+1)^7 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hcopy : 5*n+2 ≤ 7*(n+1)^7 := by
    apply (show 5*n+2 ≤ 7*(n+1) by omega).trans
    exact Nat.mul_le_mul_left _ h₁
  have hlog := (CeilLog.cost_le B n).trans (Nat.mul_le_mul_left _ h₁)
  have hwidth := (InputWidth.work_le_seventh d H).trans
    (Nat.mul_le_mul_left 917 (Nat.pow_le_pow_left hw 7))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hwidth
  have hclear : H+1 ≤ 3*(n+1)^7 := (show H+1 ≤ 3*(n+1) by omega).trans (Nat.mul_le_mul_left _ h₁)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hcopy hlog)
    (Nat.mul_le_mul_left (InputBucketFromSize.clockCoefficient p q) h₂)) hwidth) hclear
  simpa only [budget, prepBudget, clockCoefficient, d, H, Nat.add_mul] using hsum

end RAMTape.InputParameters

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineSimulation.lean
section

/-!
# Finite tape windows for the coefficient verifier

For a run of at most `r` steps, keep `2*r+1` cells of each tape centered at its
current head. A move shifts this array by one, reading a blank at the outside
edge. The cells with distance at most the remaining running time continue to
agree with the unbounded two-way tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- A cell of the finite tape window of radius `r`, numbered from the left edge. -/
abbrev WindowCell (r : ℕ) := Fin (2 * r + 1)
/-- The symbol stored at each cell of a finite head-centered tape window. -/
abbrev WindowTape (r : ℕ) := WindowCell r → Symbol

/-- The cell scanned by the head in a radius-`r` window. -/
def windowCenter (r : ℕ) : WindowCell r := ⟨r, by omega⟩

/-- The old cell which moves into a given position after a head motion. -/
def shiftSource {r : ℕ} (move : Fin 3) (i : WindowCell r) : Option (WindowCell r) :=
  match move.val with
  | 0 => some i
  | 1 => if i.val = 0 then none else some ⟨i.val - 1, by have := i.isLt; omega⟩
  | _ => if h : i.val + 1 < 2 * r + 1 then some ⟨i.val + 1, h⟩ else none

/-- Write the head cell, then move the head and shift the whole window. -/
def windowUpdate {r : ℕ} (old : WindowTape r) (write move : Fin 3) (i : WindowCell r) : Symbol :=
  match shiftSource move i with
  | none => 0
  | some j => if j = windowCenter r then write else old j

/-- A machine configuration restricted to the two tape windows used by the bounded verifier. -/
structure WindowConfig (extra r : ℕ) where
  /-- Current running or halting state in the window simulation. -/
  state : Fin (extra + 2)
  /-- The head-centered window of the input tape. -/
  firstTape : WindowTape r
  /-- The head-centered window of the work tape. -/
  secondTape : WindowTape r

/-- State bits, followed by the symbol bits of the two finite tape windows. -/
abbrev WindowRegister (n r : ℕ) := Fin (n + 2) ⊕ (Bool × WindowCell r × Symbol)

/-- Boolean tests for the current state at each candidate state index and for each candidate
symbol at every represented cell of either tape. -/
def registerEncoding {n e r : ℕ} (c : WindowConfig e r) : WindowRegister n r → Bool
  | .inl q => decide (c.state.val = q.val)
  | .inr (false, i, s) => decide (c.firstTape i = s)
  | .inr (true, i, s) => decide (c.secondTape i = s)

/-- Look up the literal transition row using the current state and the symbols at both window
centers. -/
def windowBranches {r : ℕ} (p : Program) (c : WindowConfig p.extra r) : Branches p.extra :=
  p.rows[(c.state.val - 2) * 9 + (c.firstTape (windowCenter r)).val * 3 +
    (c.secondTape (windowCenter r)).val]?.getD .stop

/-- Select a branch using the path bit. A deterministic row accepts only the false choice bit. -/
def chosenInstruction {extra : ℕ} (row : Branches extra) (bit : Bool) :
    Option (Instruction extra) :=
  match row with
  | .stop => none
  | .one a => if bit then none else some a
  | .two a b => some (if bit then b else a)

/-- Select the next instruction of a running configuration from the literal table and path bit. -/
def windowInstruction {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bit : Bool) :
    Option (Instruction p.extra) :=
  if 2 ≤ c.state.val then chosenInstruction (windowBranches p c) bit else none

/-- Apply one instruction, updating the state and recentering both finite tape windows after
their head moves. -/
def windowAdvance {extra r : ℕ} (c : WindowConfig extra r) (a : Instruction extra) :
    WindowConfig extra r where
  state := a.target
  firstTape := windowUpdate c.firstTape a.firstSymbol a.firstMove
  secondTape := windowUpdate c.secondTape a.secondSymbol a.secondMove

/-- One deterministic step, including rejection of invalid choices and nonzero padding. -/
def windowStep {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bit : Bool) :
    WindowConfig p.extra r :=
  match windowInstruction p c bit with
  | some a => windowAdvance c a
  | none => { c with state := if c.state.val = 1 ∧ bit = false then 1 else 0 }

/-- Signed displacement of a window cell from the head. -/
def windowOffset {r : ℕ} (i : WindowCell r) : ℤ := (i.val : ℤ) - r

/-- Agreement on all cells reachable in the remaining `t` transitions. -/
def TapeAgrees {r : ℕ} (t : ℕ) (w : WindowTape r) (c : Turing.Tape Symbol) : Prop :=
  ∀ i, -(t : ℤ) ≤ windowOffset i → windowOffset i ≤ t → w i = c.nth (windowOffset i)

/-- The finite and unbounded configurations have the same state, and their two tapes agree at
every represented offset between minus t and t, inclusive. -/
structure WindowAgrees {extra r : ℕ} (t : ℕ) (w : WindowConfig extra r) (c : Config extra) :
    Prop where
  state : w.state = c.state
  first : TapeAgrees t w.firstTape c.firstTape
  second : TapeAgrees t w.secondTape c.secondTape

private theorem TapeAgrees.head {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees t w c) : w (windowCenter r) = c.head := by
  simpa [windowOffset, windowCenter] using h (windowCenter r) (by simp [windowOffset, windowCenter])
    (by simp [windowOffset, windowCenter])

private theorem TapeAgrees.mono {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees (t + 1) w c) : TapeAgrees t w c :=
  fun i hlo hhi => h i (by omega) (by omega)

private theorem shiftSource_inside {r t : ℕ} (hr : t + 1 ≤ r) (m : Fin 3) (i : WindowCell r)
    (hlo : -(t : ℤ) ≤ windowOffset i) (hhi : windowOffset i ≤ t) :
    ∃ j, shiftSource m i = some j ∧
      windowOffset j = windowOffset i + (if m.val = 0 then 0 else if m.val = 1 then -1 else 1) := by
  unfold windowOffset at *
  have hi := i.isLt
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => exact ⟨i, rfl, by simp⟩
  | 1 =>
    have hpos : i.val ≠ 0 := by omega
    exact ⟨⟨i.val - 1, by omega⟩, by simp [shiftSource, hpos], by simp; omega⟩
  | m + 2 =>
    have hlt : i.val + 1 < 2 * r + 1 := by omega
    exact ⟨⟨i.val + 1, hlt⟩, by simp [shiftSource, hlt], by simp; omega⟩

private theorem windowBranches_eq {r t : ℕ} (p : Program) {w : WindowConfig p.extra r}
    {c : Config p.extra} (h : WindowAgrees t w c) : windowBranches p w = branches p c := by
  simp [windowBranches, branches, h.state, h.first.head, h.second.head]


private theorem updateTape_nth (c : Turing.Tape Symbol) (b m : Fin 3) (i : ℤ) :
    (updateTape c b m).nth i =
      (c.write b).nth (i + (if m.val = 0 then 0 else if m.val = 1 then -1 else 1)) := by
  rcases m with ⟨m, hm⟩
  match m with
  | 0 => simp [updateTape]
  | 1 => simp [updateTape, sub_eq_add_neg]
  | m + 2 => simp [updateTape]

private theorem TapeAgrees.update {r t : ℕ} {w : WindowTape r} {c : Turing.Tape Symbol}
    (h : TapeAgrees (t + 1) w c) (hr : t + 1 ≤ r) (b m : Fin 3) :
    TapeAgrees t (windowUpdate w b m) (updateTape c b m) := by
  intro i hlo hhi
  obtain ⟨j, hj, hoff⟩ := shiftSource_inside hr m i hlo hhi
  have hlo' : -(↑(t + 1 : ℕ) : ℤ) ≤ windowOffset j := by
    rw [hoff]
    split_ifs <;> omega
  have hhi' : windowOffset j ≤ (t + 1 : ℕ) := by
    rw [hoff]
    split_ifs <;> omega
  have hc : j = windowCenter r ↔ windowOffset j = 0 := by
    rw [Fin.ext_iff]
    simp only [windowCenter, windowOffset]
    omega
  rw [updateTape_nth, ← hoff, Turing.Tape.write_nth]
  simp only [windowUpdate, hj, hc, h j hlo' hhi']

private theorem WindowAgrees.advance {r t extra : ℕ}
    {w : WindowConfig extra r} {c : Config extra}
    (h : WindowAgrees (t + 1) w c) (hr : t + 1 ≤ r) (a : Instruction extra) :
    WindowAgrees t (windowAdvance w a) (advance c a) :=
  ⟨rfl, h.first.update hr _ _, h.second.update hr _ _⟩

/-- One tick preserves agreement on the portion of the tape reachable by future ticks. -/
theorem windowStep_agrees {r t : ℕ} (p : Program) {w : WindowConfig p.extra r}
    {c : Config p.extra} (h : WindowAgrees (t + 1) w c) (hr : t + 1 ≤ r) (bit : Bool) :
    WindowAgrees t (windowStep p w bit) (choiceStep p c bit) := by
  have hw := windowBranches_eq p h
  by_cases ha : c.state.val = 1
  · cases bit <;> simp [windowStep, windowInstruction, choiceStep, h.state, ha] <;>
      exact ⟨by apply Fin.ext; simp [reject, ha], h.first.mono, h.second.mono⟩
  by_cases hz : c.state.val = 0
  · simp [windowStep, windowInstruction, choiceStep, h.state, hz]
    exact ⟨by apply Fin.ext; simp [hz], h.first.mono, h.second.mono⟩
  have hrun : 2 ≤ c.state.val := by omega
  simp only [windowStep, windowInstruction, choiceStep, h.state, hw, hrun, ha, hz, ite_true,
    ite_false, false_and]
  cases hb : branches p c with
  | stop => exact ⟨rfl, h.first.mono, h.second.mono⟩
  | one a =>
    cases bit
    · exact h.advance hr a
    · exact ⟨rfl, h.first.mono, h.second.mono⟩
  | two a b => exact h.advance hr _

/-- Run the machine on a finite window, consuming one bit per step. -/
def windowRun {r : ℕ} (p : Program) (c : WindowConfig p.extra r) (bits : List Bool) :
    WindowConfig p.extra r :=
  bits.foldl (windowStep p) c

theorem windowRun_agrees {r : ℕ} (p : Program) (bits : List Bool) (hr : bits.length ≤ r)
    (w : WindowConfig p.extra r) (c : Config p.extra) (h : WindowAgrees bits.length w c) :
    WindowAgrees 0 (windowRun p w bits) (bits.foldl (choiceStep p) c) := by
  induction bits generalizing w c with
  | nil => exact h
  | cons b bs ih =>
    exact ih (by simp at hr; omega) _ _ (windowStep_agrees p h hr b)

/-- Load input bits on and to the right of the first tape head. -/
def windowInitial {n : ℕ} (p : Program) (r : ℕ) (x : Fin n → Bool) :
    WindowConfig p.extra r where
  state := if h : p.extra = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  firstTape := fun i =>
    if h : r ≤ i.val ∧ i.val - r < n then if x ⟨i.val - r, h.2⟩ then 2 else 1 else 0
  secondTape := fun _ => 0

private theorem tape_nth_mk₁ (xs : List Symbol) (i : ℤ) :
    (Turing.Tape.mk₁ xs).nth i = if 0 ≤ i then xs[i.toNat]?.getD 0 else 0 := by
  cases i with
  | ofNat k =>
    change (Turing.Tape.mk' (Turing.ListBlank.mk []) (Turing.ListBlank.mk xs)).nth (k : ℤ) = _
    simp [Turing.ListBlank.nth_mk]
    rw [← List.getD_default_eq_getI, List.getD_eq_getElem?_getD]
    rfl
  | negSucc k =>
    change (Turing.ListBlank.mk ([] : List Symbol)).nth k = _
    simp [Turing.ListBlank.nth_mk]

theorem windowInitial_agrees {n : ℕ} (p : Program) (r t : ℕ) (x : Fin n → Bool) :
    WindowAgrees t (windowInitial p r x) (initial p (List.ofFn x)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i _ _
    change (if h : r ≤ i.val ∧ i.val - r < n then if x ⟨i.val - r, h.2⟩ then 2 else 1 else 0)
      = (Turing.Tape.mk₁ ((List.ofFn x).map fun b => if b then (2 : Symbol) else 1)).nth (windowOffset i)
    rw [tape_nth_mk₁]
    have hto : (windowOffset i).toNat = i.val - r := by unfold windowOffset; omega
    have hnonneg : 0 ≤ windowOffset i ↔ r ≤ i.val := by unfold windowOffset; omega
    simp only [hto, hnonneg]
    by_cases hlo : r ≤ i.val
    · by_cases hhi : i.val - r < n
      · simp [hlo, hhi]
      · simp [hlo, hhi]
    · simp [hlo]
  · intro i _ _
    change 0 = (Turing.Tape.mk₁ []).nth (windowOffset i)
    simp [tape_nth_mk₁]

/-- The bounded register machine computes the canonical witness predicate for the actual
two-way-tape program, including both halting states and all branch counts. -/
theorem windowRun_acceptsChoices {n : ℕ} (p : Program) (t r : ℕ) (ht : t ≤ r)
    (x : Fin n → Bool) (w : Fin t → Bool) :
    decide ((windowRun p (windowInitial p r x) (List.ofFn w)).state.val = 1) =
      acceptsChoices p t (initial p (List.ofFn x)) w := by
  rw [acceptsChoices_eq_foldl]
  have h := windowRun_agrees p (List.ofFn w) (by simpa using ht) _ _
    (windowInitial_agrees p r (List.ofFn w).length x)
  rw [h.state]

end UniversalMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseEventValidity.lean
section

/-! # Local incidence validity of an ordered parse tree

Each non-root occurrence is requested by its parent, and each binary occurrence
requests exactly the roots of its two ordered subtrees. Their disjoint leaf
intervals give uniqueness at every occupied interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar.OrderedParse

variable {V H : Type*}

private theorem node_unique [DecidableEq V] [DecidableEq H] {r : ParseEvent V H}
    {L R : Finset (ParseEvent V H)} {l d b : ℕ} {i j : H}
    (hl : IsParseTable L l b i) (hr : IsParseTable R (l + b + 1) (d - b) j)
    (hrl : r.layer = d + 1) (hb : b ≤ d)
    (boundsL : ∀ e ∈ L, e.start + e.layer ≤ l + b ∧ e.layer ≤ b)
    (boundsR : ∀ e ∈ R, l + b + 1 ≤ e.start ∧ e.layer ≤ d - b) :
    ∀ e ∈ insert r (L ∪ R), ∀ f ∈ insert r (L ∪ R),
      e.start = f.start → e.layer = f.layer → e = f := by
  intro e he f hf hs hd
  simp only [Finset.mem_insert, Finset.mem_union] at he hf
  rcases he with rfl | he | he <;> rcases hf with rfl | hf | hf
  · rfl
  · have := (boundsL f hf).2
    omega
  · have := (boundsR f hf).2
    omega
  · have := (boundsL e he).2
    omega
  · exact hl.unique e he f hf hs hd
  · have := (boundsL e he).1
    have := (boundsR f hf).1
    omega
  · have := (boundsR e he).2
    omega
  · have := (boundsR e he).1
    have := (boundsL f hf).1
    omega
  · exact hr.unique e he f hf hs hd

private theorem table_node {V H : Type*} [DecidableEq V] [DecidableEq H]
    {L R : Finset (ParseEvent V H)} {l d b : ℕ} {h i j : H}
    (hb : b ≤ d) (hl : IsParseTable L l b i) (hr : IsParseTable R (l + b + 1) (d - b) j)
    (boundsL : ∀ e ∈ L, e.start + e.layer ≤ l + b ∧ e.layer ≤ b)
    (boundsR : ∀ e ∈ R, l + b + 1 ≤ e.start ∧ e.layer ≤ d - b) :
    IsParseTable (insert ⟨l, d + 1, h, .inr (b, i, j)⟩ (L ∪ R)) l (d + 1) h := by
  let r : ParseEvent V H := ⟨l, d + 1, h, .inr (b, i, j)⟩
  let T := insert r (L ∪ R)
  have rootMem : r ∈ T := Finset.mem_insert_self _ _
  have leftSub : L ⊆ T := fun _ he => Finset.mem_insert_of_mem (Finset.mem_union_left _ he)
  have rightSub : R ⊆ T := fun _ he => Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
  have splitMem (e : ParseEvent V H) (he : e ∈ T) : e = r ∨ e ∈ L ∨ e ∈ R := by
    simpa only [T, Finset.mem_insert, Finset.mem_union] using he
  have req (x k : ℕ) (a : H) : r.Requests x k a ↔
      (x = l ∧ k = b ∧ a = i) ∨ (x = l + b + 1 ∧ k = d - b ∧ a = j) := by
    simp only [r, ParseEvent.Requests, show d + 1 - b - 1 = d - b by omega]
  refine ⟨⟨r, rootMem, ⟨rfl, rfl, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases splitMem e he with rfl | he | he
    · exact Nat.lt_succ_of_le hb
    · exact hl.typed e he
    · exact hr.typed e he
  · exact node_unique hl hr rfl hb boundsL boundsR
  · intro e he x k a ha
    rcases splitMem e he with rfl | he | he
    · rcases (req x k a).mp ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · obtain ⟨f, hf, hm⟩ := hl.root
        exact ⟨f, leftSub hf, hm⟩
      · obtain ⟨f, hf, hm⟩ := hr.root
        exact ⟨f, rightSub hf, hm⟩
    · obtain ⟨f, hf, hm⟩ := hl.children e he x k a ha
      exact ⟨f, leftSub hf, hm⟩
    · obtain ⟨f, hf, hm⟩ := hr.children e he x k a ha
      exact ⟨f, rightSub hf, hm⟩
  · intro e he
    rcases splitMem e he with rfl | he | he
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · right
      rcases hl.parent e he with hm | ⟨f, hf, hm⟩
      · exact ⟨r, rootMem, (req _ _ _).mpr (Or.inl hm)⟩
      · exact ⟨f, leftSub hf, hm⟩
    · right
      rcases hr.parent e he with hm | ⟨f, hf, hm⟩
      · exact ⟨r, rootMem, (req _ _ _).mpr (Or.inr hm)⟩
      · exact ⟨f, rightSub hf, hm⟩

/-- The interval occurrences of an ordered parse satisfy all local table conditions. -/
theorem events_isParseTable {V H : Type*} {d : ℕ} (t : OrderedParse V H d) (l : ℕ) (h : H) :
    IsParseTable (t.events l h) l d h := by
  classical
  induction t generalizing l h with
  | leaf v =>
    let r := (leaf v : OrderedParse V H 0).rootEvent l h
    have mem {e : ParseEvent V H} (he : e ∈ (leaf v).events l h) : e = r := by
      simpa only [events, Finset.mem_singleton] using he
    refine ⟨⟨r, rootEvent_mem _ _ _, rootEvent_matches _ _ _⟩, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [mem he]
      rfl
    · intro e he f hf _ _
      exact (mem he).trans (mem hf).symm
    · intro e he x k a ha
      rw [mem he] at ha
      exact False.elim ha
    · intro e he
      rw [mem he]
      exact Or.inl (rootEvent_matches _ _ _)
  | node b i j left right ih₁ ih₂ =>
    apply table_node (Nat.le_of_lt_succ b.isLt) (ih₁ l i) (ih₂ (l + b.val + 1) j)
    · intro e he
      have := left.event_bounds l i he
      omega
    · intro e he
      have := right.event_bounds (l + b.val + 1) j he
      omega

end ParseGrammar.OrderedParse

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseIncidence.lean
section

/-! # Reconstructing ordered parses from their incidence tables

Starting at a selected event, follow the two child requests to build a parse. Child
layers decrease strictly. Conversely, every selected event has a chain of parents
ending at the root. This rules out disconnected selections and makes the encoding
parsimonious.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

variable {V H : Type*}

private theorem exists_subtree {T : Finset (ParseEvent V H)}
    (htyped : ∀ e ∈ T, e.WellFormed)
    (hchildren : ∀ e ∈ T, ∀ l d h, e.Requests l d h → ∃ f ∈ T, f.Matches l d h)
    (d l : ℕ) (h : H) (hex : ∃ e ∈ T, e.Matches l d h) :
    ∃ t : OrderedParse V H d, t.events l h ⊆ T := by
  classical
  induction d using Nat.strong_induction_on generalizing l h with
  | h d ih =>
    obtain ⟨⟨l', d', h', rule⟩, he, hm⟩ := hex
    obtain ⟨rfl, rfl, rfl⟩ := hm
    have hform := htyped _ he
    rcases rule with v | ⟨b, i, j⟩
    · change d' = 0 at hform
      subst d'
      exact ⟨.leaf v, by simpa [OrderedParse.events, OrderedParse.rootEvent] using he⟩
    · change b < d' at hform
      cases d' with
      | zero => omega
      | succ k =>
        let left := hchildren _ he l' b i (Or.inl ⟨rfl, rfl, rfl⟩)
        have rlayer : k + 1 - b - 1 = k - b := by omega
        let right := hchildren _ he (l' + b + 1) (k - b) j (Or.inr ⟨rfl, rlayer.symm, rfl⟩)
        obtain ⟨t₁, ht₁⟩ := ih b hform l' i left
        obtain ⟨t₂, ht₂⟩ := ih (k - b) (by change k - b < k + 1; omega) (l' + b + 1) j right
        refine ⟨.node ⟨b, hform⟩ i j t₁ t₂, ?_⟩
        simpa [OrderedParse.events, OrderedParse.rootEvent] using
          (Finset.insert_subset_iff.mpr ⟨he, Finset.union_subset ht₁ ht₂⟩)

private theorem subtree_unique {T : Finset (ParseEvent V H)}
    (hunique : ∀ e ∈ T, ∀ f ∈ T, e.start = f.start → e.layer = f.layer → e = f)
    {d : ℕ} (t u : OrderedParse V H d) (l : ℕ) (h : H)
    (ht : t.events l h ⊆ T) (hu : u.events l h ⊆ T) : t = u := by
  classical
  induction t generalizing l h with
  | leaf v =>
    cases u with
    | leaf w =>
      have eq := hunique _ (ht (OrderedParse.rootEvent_mem _ _ _)) _
        (hu (OrderedParse.rootEvent_mem _ _ _)) rfl rfl
      have hv := congrArg ParseEvent.production eq
      simpa [OrderedParse.rootEvent] using hv
  | @node k b i j left right ih₁ ih₂ =>
    cases u with
    | node b' i' j' left' right' =>
      have eq := hunique _ (ht (OrderedParse.rootEvent_mem _ _ _)) _
        (hu (OrderedParse.rootEvent_mem _ _ _)) rfl rfl
      have hs := congrArg ParseEvent.production eq
      simp only [OrderedParse.rootEvent, Sum.inr.injEq, Prod.mk.injEq] at hs
      obtain ⟨hb, rfl, rfl⟩ := hs
      have hb' : b = b' := Fin.ext hb
      subst b'
      simp only [OrderedParse.events, Finset.insert_subset_iff, Finset.union_subset_iff] at ht hu
      rw [ih₁ left' l i ht.2.1 hu.2.1, ih₂ right' (l + b.val + 1) j ht.2.2 hu.2.2]

private theorem requested_layer_lt {e : ParseEvent V H} (hw : e.WellFormed)
    {l d : ℕ} {h : H} (hr : e.Requests l d h) : d < e.layer := by
  rcases e with ⟨l', d', h', v | ⟨b, i, j⟩⟩
  · exact hr.elim
  · change b < d' at hw
    obtain ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ := hr <;> dsimp <;> omega

/-- If two locally valid tables have the same root and one is contained in the other,
they coincide. Ascending parent links ends at the root because the table is finite. -/
private theorem eq_of_valid_subset {S T : Finset (ParseEvent V H)} {l d : ℕ} {h : H}
    (hS : IsParseTable S l d h) (hT : IsParseTable T l d h) (hst : S ⊆ T) : S = T := by
  classical
  apply Finset.Subset.antisymm hst
  intro e he
  induction e using (measure fun e : ParseEvent V H ↦ T.sup ParseEvent.layer - e.layer).wf.induction with
  | h e ih =>
    rcases hT.parent e he with hr | ⟨f, hf, hreq⟩
    · obtain ⟨g, hg, hgr⟩ := hS.root
      exact (hT.unique _ (hst hg) _ he (hgr.1.trans hr.1.symm) (hgr.2.1.trans hr.2.1.symm)) ▸ hg
    · have hlt := requested_layer_lt (hT.typed f hf) hreq
      have hmax := Finset.le_sup (f := ParseEvent.layer) hf
      have hparent : f ∈ S := ih f (by change T.sup ParseEvent.layer - f.layer < T.sup ParseEvent.layer - e.layer; omega) hf
      obtain ⟨g, hg, hgm⟩ := hS.children f hparent _ _ _ hreq
      exact (hT.unique _ (hst hg) _ he hgm.1 hgm.2.1) ▸ hg

/-- Local incidence tests give exactly one ordered parse, with one event for each
terminal or binary production occurrence. -/
theorem IsParseTable.existsUnique_parse {T : Finset (ParseEvent V H)} {l d : ℕ} {h : H}
    (hT : IsParseTable T l d h) : ∃! t : OrderedParse V H d, t.events l h = T := by
  obtain ⟨t, ht⟩ := exists_subtree hT.typed hT.children d l h hT.root
  have heq : t.events l h = T := eq_of_valid_subset (t.events_isParseTable l h) hT ht
  refine ⟨t, heq, fun u hu ↦ subtree_unique hT.unique u t l h ?_ ht⟩
  rw [hu]

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseTreeBits.lean
section

/-! # Parsimonious Boolean encoding of an ordered parse

The flags selected by a satisfying assignment are precisely the occurrences of
one tree. Conversely, the characteristic function of a tree's occurrences
satisfies every incidence clause. Thus summation over accepted Boolean witnesses
counts each ordered tree exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar.EventCode

variable (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) (d : Fin D) (h : H)

/-- The finite Boolean word recording exactly the occurrences of the parse. -/
noncomputable def treeBits (t : OrderedParse V H d.val) :
    Fin (Fintype.card (EventCode V H D)) → Bool :=
  (selectedEquiv V H D).symm ⟨t.events 0 h, fun e he => by
    have hb := t.event_bounds 0 h he
    have hd := d.isLt
    exact e.bounded_of_wellFormed ((t.events_isParseTable 0 h).typed e he) (by omega) (by omega)⟩

@[simp] theorem selected_treeBits (t : OrderedParse V H d.val) :
    selected V H D (treeBits V H D d h t) = t.events 0 h :=
  congrArg Subtype.val ((selectedEquiv V H D).apply_symm_apply _)

theorem treeBits_satisfies (t : OrderedParse V H d.val) :
    HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) (treeBits V H D d h t) := by
  apply (satisfies_incidenceCNF_iff ..).mpr
  change IsParseTable (selected V H D (treeBits V H D d h t)) 0 d.val h
  rw [selected_treeBits]
  exact t.events_isParseTable 0 h

private theorem unique_tree
    (x : {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x}) :
    ∃! t : OrderedParse V H d.val, t.events 0 h = selected V H D x.1 :=
  ((satisfies_incidenceCNF_iff ..).mp x.2).existsUnique_parse

/-- For a fixed root degree and state, the accepting words are in bijection
with the ordered parse trees. -/
noncomputable def satisfyingEquiv :
    {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x} ≃
      OrderedParse V H d.val where
  toFun x := (unique_tree V H D d h x).exists.choose
  invFun t := ⟨treeBits V H D d h t, treeBits_satisfies V H D d h t⟩
  left_inv x := by
    apply Subtype.ext
    apply (selectedEquiv V H D).injective
    apply Subtype.ext
    rw [selectedEquiv_apply, selectedEquiv_apply, selected_treeBits]
    exact (unique_tree V H D d h x).exists.choose_spec
  right_inv t := by
    let x := (⟨treeBits V H D d h t, treeBits_satisfies V H D d h t⟩ :
      {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x})
    exact (unique_tree V H D d h x).unique (unique_tree V H D d h x).exists.choose_spec
      (selected_treeBits V H D d h t).symm

theorem events_satisfyingEquiv
    (x : {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x}) :
    (satisfyingEquiv V H D d h x).events 0 h = selected V H D x.val :=
  (unique_tree V H D d h x).exists.choose_spec

end ParseGrammar.EventCode

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseEventWeights.lean
section

/-! # Weights of the interval events in an ordered parse

Each production occurrence contributes its grammar scalar. Each leaf also contributes
its input value. The interval coordinate distinguishes repeated occurrences of the same
production. Consequently a product over the finite event table counts these repetitions
with the same multiplicity as the recursive parse weight.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial OrderedParse

variable {R S V H : Type*} {n : ℕ} [CommSemiring R]

/-- Scalar of a terminal or binary production. A binary coordinate outside the
layer or split bounds of the grammar receives zero. -/
def eventScalar (G : ParseGrammar R V H n) (e : ParseEvent V H) : R :=
  match e.production with
  | .inl v => G.terminal e.state v
  | .inr (b, i, j) =>
    if hd : e.layer < n then
      if hb : b < e.layer then G.binary ⟨e.layer, hd⟩ e.state ⟨b, hb⟩ i j else 0
    else 0

/-- Optional variable supplied by a leaf production. -/
def ParseEvent.leafVariable? (e : ParseEvent V H) : Option V :=
  e.production.elim some (fun _ => none)

/-- A terminal contributes its input value, and a binary production contributes one. -/
def ParseEvent.leafValue [One S] (e : ParseEvent V H) (input : V → S) : S :=
  e.leafVariable?.elim 1 input

/-- Multiplying the selected production scalars recovers the recursively defined
parse weight, independently of the left endpoint of the root interval. -/
theorem prod_eventScalar (G : ParseGrammar R V H n) {d : ℕ} (t : OrderedParse V H d)
    (hd : d < n) (l : ℕ) (h : H) :
    ∏ e ∈ t.events l h, G.eventScalar e = G.weight ⟨d, hd⟩ h t := by
  classical
  induction t generalizing l h with
  | leaf v => simp [events, rootEvent, eventScalar]
  | @node k b i j left right ih₁ ih₂ =>
    rw [events, Finset.prod_insert (rootEvent_notMem_children b i j left right l h),
      Finset.prod_union (disjoint_childEvents b i j left right l), weight_node]
    have hleft := (leftDegree ⟨k + 1, hd⟩ b).isLt
    have hright := (rightDegree ⟨k + 1, hd⟩ b).isLt
    rw [ih₁ hleft, ih₂ hright]
    simp [eventScalar, rootEvent, hd, b.isLt, mul_assoc, leftDegree, rightDegree]

/-- The product of the leaf inputs over the event table is the product of the
parse's left-to-right list of leaves. -/
theorem prod_leafValue [CommMonoid S] (input : V → S) {d : ℕ} (t : OrderedParse V H d)
    (l : ℕ) (h : H) :
    ∏ e ∈ t.events l h, e.leafValue input = (t.leaves.map input).prod := by
  classical
  induction t generalizing l h with
  | leaf v => simp [events, rootEvent, ParseEvent.leafValue, ParseEvent.leafVariable?, leaves]
  | node b i j left right ih₁ ih₂ =>
    rw [events, Finset.prod_insert (rootEvent_notMem_children b i j left right l h),
      Finset.prod_union (disjoint_childEvents b i j left right l), ih₁, ih₂]
    simp [rootEvent, ParseEvent.leafValue, ParseEvent.leafVariable?, leaves]

variable [CommSemiring S]

/-- Local scalar and leaf factors can be multiplied at each selected event. -/
theorem prod_eventWeights (G : ParseGrammar R V H n) (scalar : R →+* S) (input : V → S)
    (d : Fin n) (h : H) (t : OrderedParse V H d.val) (l : ℕ) :
    ∏ e ∈ t.events l h, scalar (G.eventScalar e) * e.leafValue input =
      scalar (G.weight d h t) * (t.leaves.map input).prod := by
  rw [Finset.prod_mul_distrib, ← map_prod, prod_eventScalar G t d.isLt, prod_leafValue]

/-- Evaluating the grammar is a sum of products over canonical finite event tables. -/
theorem eval₂_eq_sum_eventWeights [Fintype V] [Fintype H] (G : ParseGrammar R V H n)
    (scalar : R →+* S) (input : V → S) (d : Fin n) (h : H) (l : ℕ) :
    eval₂Hom scalar input (G.eval d h) = ∑ t : OrderedParse V H d.val,
      ∏ e ∈ t.events l h, scalar (G.eventScalar e) * e.leafValue input := by
  rw [G.eval₂_eq_sum]
  simp only [G.prod_eventWeights]

/-- The formal state polynomial is the weighted sum of its finite event tables. -/
theorem eval_eq_sum_eventWeights [Fintype V] [Fintype H] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) (l : ℕ) :
    G.eval d h = ∑ t : OrderedParse V H d.val,
      ∏ e ∈ t.events l h, C (G.eventScalar e) * e.leafValue X := by
  rw [G.eval_eq_sum]
  simp only [G.prod_eventWeights]

/-- In the Boolean witness sum, an output variable remains formal and a witness
variable contributes its chosen bit as a field constant at each leaf. -/
theorem witnessValue_eval_eq_sum_eventWeights {F : Type*} [Field F] {X W : Type}
    [Fintype X] [Fintype W] [Fintype H] (G : ParseGrammar F (X ⊕ W) H n)
    (bits : W → Bool) (d : Fin n) (h : H) (l : ℕ) :
    witnessValue bits (G.eval d h) = ∑ t : OrderedParse (X ⊕ W) H d.val,
      ∏ e ∈ t.events l h, C (G.eventScalar e) *
        e.leafValue (Sum.elim MvPolynomial.X (fun w => C (if bits w then 1 else 0))) :=
  G.eval₂_eq_sum_eventWeights ..

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseOracleFlags.lean
section

/-!
# A fixed flag table for the integer label coefficient oracle

In §8.1 each coefficient of `Bₓ` counts ordered parses with the requested leaves
and production multiplicities. The same incidence clauses and the same two columns
of event tags work for every word `x` and every nominated exponent vector.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open OrderedParse HardnessCNF
open scoped Classical

variable {V H α : Type*} {D m k : ℕ}

/-- One unit of multiplicity for a tag, or zero for an absent tag. -/
noncomputable def tagUnit (tag : Option α) : α →₀ ℕ :=
  tag.elim 0 (fun a ↦ Finsupp.single a 1)

/-- Count occurrences by scanning the selected coordinates of a single tag column. -/
noncomputable def tallyFlags (tags : Fin k → Option α) (flags : Fin k → Bool) : α →₀ ℕ :=
  ∑ i, if flags i then tagUnit (tags i) else 0

/-- At each coordinate the tally is the number of selected flags carrying that tag. -/
theorem tallyFlags_apply [DecidableEq α] (tags : Fin k → Option α) (flags : Fin k → Bool) (a : α) :
    tallyFlags tags flags a = (Finset.univ.filter fun i ↦ flags i = true ∧ tags i = some a).card := by
  rw [tallyFlags, Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases flags i <;> cases tags i <;> simp [tagUnit, Finsupp.single_apply]

/-- Production label of an event in the finite rectangular table. A binary event
outside the degree or split range has no label. -/
def ParseEvent.grammarLabel? (D : ℕ) (event : ParseEvent V H) : Option (GrammarLabel V H D) :=
  match event.production with
  | .inl v => some (.inl (event.state, v))
  | .inr (b, i, j) =>
    if hd : event.layer < D then
      if hb : b < event.layer then some (.inr ⟨⟨event.layer, hd⟩, event.state, ⟨b, hb⟩, i, j⟩)
      else none
    else none

/-- The fixed advice used for the flag count. The two tag columns depend only on
the candidate event. The clauses additionally fix the root layer and state. -/
structure ParseOracleMetadata (V H : Type*) (D k : ℕ) where
  /-- The fixed CNF constraints on candidate event flags used to check parse incidence. -/
  clauses : CNF k
  /-- The optional terminal-variable tag counted when the flag at this address is selected. -/
  terminal : Fin k → Option V
  /-- The optional grammar production label counted when the flag at this address is selected. -/
  label : Fin k → Option (GrammarLabel V H D)

/-- Incidence plus the two queried multiplicities. No auxiliary Boolean witnesses
are introduced by the two counts. -/
def ParseOracleMetadata.Accepts (M : ParseOracleMetadata V H D k) (input : V →₀ ℕ)
    (e : GrammarLabel V H D →₀ ℕ) (flags : Fin k → Bool) : Prop :=
  Satisfies M.clauses flags ∧ tallyFlags M.terminal flags = input ∧ tallyFlags M.label flags = e

/-- Enumerate candidate events and attach their terminal and production tags, with incidence
clauses rooted at offset zero, layer `d` and state `h`. -/
noncomputable def parseOracleMetadata (V H : Type*) [Fintype V] [Fintype H] (D : ℕ)
    (d : Fin D) (h : H) : ParseOracleMetadata V H D (Fintype.card (EventCode V H D)) where
  clauses := incidenceCNF (EventCode.enumerate V H D) 0 d.val h
  terminal i := (EventCode.enumerate V H D i).leafVariable?
  label i := (EventCode.enumerate V H D i).grammarLabel? D

private theorem sum_terminal_events {t : ℕ} (p : OrderedParse V H t) (l : ℕ) (h : H) :
    ∑ e ∈ p.events l h, tagUnit e.leafVariable? = (p.leaves.map fun v ↦ Finsupp.single v 1).sum := by
  induction p generalizing l h with
  | leaf v => simp [events, rootEvent, leaves, ParseEvent.leafVariable?, tagUnit]
  | node b i j left right ih₁ ih₂ =>
    rw [events, Finset.sum_insert (rootEvent_notMem_children b i j left right l h),
      Finset.sum_union (disjoint_childEvents b i j left right l), ih₁, ih₂]
    simp [rootEvent, leaves, ParseEvent.leafVariable?, tagUnit]

private theorem sum_label_events {t : ℕ} (p : OrderedParse V H t) (hd : t < D) (l : ℕ) (h : H) :
    ∑ e ∈ p.events l h, tagUnit (e.grammarLabel? D) = histogram ⟨t, hd⟩ h p := by
  induction p generalizing l h with
  | leaf v => simp [events, rootEvent, histogram, ParseEvent.grammarLabel?, tagUnit]
  | @node t b i j left right ih₁ ih₂ =>
    rw [events, Finset.sum_insert (rootEvent_notMem_children b i j left right l h),
      Finset.sum_union (disjoint_childEvents b i j left right l), histogram]
    rw [ih₁ (leftDegree ⟨t+1, hd⟩ b).isLt, ih₂ (rightDegree ⟨t+1, hd⟩ b).isLt]
    simp [rootEvent, ParseEvent.grammarLabel?, tagUnit, hd, b.isLt, leftDegree, rightDegree,
      add_assoc]

variable [Fintype V] [Fintype H]

private theorem tally_enumerate (tags : ParseEvent V H → Option α)
    (z : Fin (Fintype.card (EventCode V H D)) → Bool) :
    tallyFlags (fun i ↦ tags (EventCode.enumerate V H D i)) z =
      ∑ e ∈ EventCode.selected V H D z, tagUnit (tags e) := by
  rw [EventCode.selected, Finset.sum_image (EventCode.enumerate_injective V H D).injOn,
    Finset.sum_filter]
  rfl

private theorem tally_satisfying (d : Fin D) (h : H)
    (z : {z // Satisfies (incidenceCNF (EventCode.enumerate V H D) 0 d.val h) z}) :
    let p := EventCode.satisfyingEquiv V H D d h z
    let M := parseOracleMetadata V H D d h
    tallyFlags M.terminal z.val = (p.leaves.map fun v ↦ Finsupp.single v 1).sum ∧
      tallyFlags M.label z.val = histogram d h p := by
  dsimp only [parseOracleMetadata]
  rw [tally_enumerate, tally_enumerate, ← EventCode.events_satisfyingEquiv V H D d h z]
  exact ⟨sum_terminal_events _ _ _, sum_label_events _ d.isLt _ _⟩

/-- The integer coefficient equals the count of passing flag words, with one such
word for each matching ordered parse. The metadata are fixed independently of both
arguments of the oracle, `x` and `e`. -/
theorem coeff_labelQuery_eq_flagCount (d : Fin D) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H D →₀ ℕ) :
    (labelQuery d h x).coeff e =
      ((Finset.univ.filter ((parseOracleMetadata (Fin m × Bool) H D d h).Accepts
        (pairedExponent x) e)).card : ℤ) := by
  let V := Fin m × Bool
  let E := EventCode.satisfyingEquiv V H D d h
  let M := parseOracleMetadata V H D d h
  have hcheck (z : {z // Satisfies M.clauses z}) : M.Accepts (pairedExponent x) e z.val ↔
      ((E z).leaves : Multiset V) = (List.ofFn (fun i ↦ (i, x i)) : Multiset V) ∧
        histogram d h (E z) = e := by
    obtain ⟨ht, hl⟩ := tally_satisfying d h z
    change (Satisfies M.clauses z.val ∧ tallyFlags M.terminal z.val = pairedExponent x ∧
      tallyFlags M.label z.val = e) ↔ _
    rw [ht, hl, pairedExponent, terminalExponents_eq_query_iff]
    exact and_iff_right z.property
  rw [coeff_labelQuery_eq_card]
  congr 1
  symm
  refine Finset.card_bij
    (fun z hz ↦ E ⟨z, (Finset.mem_filter.mp hz).2.1⟩) ?_ ?_ ?_
  · intro z hz
    have ha := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcheck ⟨z, ha.1⟩).mp ha⟩
  · intro z _ w _ heq
    exact congrArg Subtype.val (E.injective heq)
  · intro p hp
    let z := E.symm p
    have hpass : M.Accepts (pairedExponent x) e z.val := by
      apply (hcheck z).mpr
      simpa [z] using (Finset.mem_filter.mp hp).2
    exact ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass⟩, E.apply_symm_apply p⟩

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMOpcodeFields.lean
section

/-!
# Native word instructions for literals and header fields

The four header fields choose between a literal zero and an address derived from the
loaded parameters. A middle-cut bit is owned only by the outgoing endpoint of group
zero. All paths in these blocks update only the payload, fetch flag, and owner flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Opcodes

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Register output common to all field decisions. -/
def fieldResult (rs : Regs w 48) (d : RawCopy × Bool) : Regs w 48 :=
  let (value, fetch) := match d.1 with
    | .literal b => (encodeBit w b, (0 : Word w))
    | .fetch addr => ((addr : Word w), 1)
  Function.update (Function.update (Function.update rs (26 : Reg) value) 27 fetch) 28 (encodeBit w d.2)

@[simp] theorem fieldResult_payload (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 26 = match d.1 with
      | .literal b => encodeBit w b
      | .fetch addr => (addr : Word w) := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

@[simp] theorem fieldResult_fetch (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 27 = match d.1 with
      | .literal _ => 0
      | .fetch _ => 1 := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

@[simp] theorem fieldResult_owner (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 28 = encodeBit w d.2 := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

theorem fieldResult_other (rs : Regs w 48) (d : RawCopy × Bool) (i : Reg)
    (h26 : i ≠ 26) (h27 : i ≠ 27) (h28 : i ≠ 28) : fieldResult rs d i = rs i := by
  rcases d with ⟨src, own⟩
  cases src <;> simp [fieldResult, Function.update_of_ne, h26, h27, h28]

/-- The shift-and-mask implements the mathematical bit, including shifts beyond
the end of the word. -/
theorem readBit_word (hw : 0 < w) (x j : Word w) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval x j) 1 = encodeBit w (x.val.testBit j.val) := by
  have hone := Nat.one_lt_two_pow hw.ne'
  by_cases hj : j.val < w
  · have hshift : x.val / 2^j.val < 2^w := (Nat.div_le_self ..).trans_lt x.isLt
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2^j.val) with hb | hb <;>
      simp [BinaryOp.eval, hj, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hshift,
        Nat.mod_eq_of_lt hone, Nat.testBit_eq_decide_div_mod_eq, hb, encodeBit]
  · have ht := Nat.testBit_lt_two_pow (x := x.val) (i := j.val)
        (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)))
    simp [BinaryOp.eval, hj, ht, encodeBit]

theorem exec_literalZero (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w) :
    Flow.Exec pub state literalZero rs m (List.replicate 3 .tick)
      (fieldResult rs (.literal false, false)) m :=
  (Flow.once_sound pub state false literalZero rs m rfl).1

theorem exec_literalBit (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w)
    (hw : 0 < w) (hone : rs 1 = 1) (src amount : Reg) :
    Flow.Exec pub state (literalBit src amount) rs m (List.replicate 4 .tick)
      (fieldResult rs (.literal ((rs src).val.testBit (rs amount).val), false)) m := by
  apply (Flow.once_sound pub state false _ rs m ?_).1
  change some (_, Function.update (Function.update (Function.update (Function.update rs (26 : Reg) _)
    26 (BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (rs src) (rs amount)) (rs 1))) 27 0) 28 0, m) = _
  rw [Function.update_idem, hone, readBit_word hw]
  rfl

/-- Register values after loading the public dimensions and cut lengths and
decoding the current row's group, site, and header offset. -/
structure HeaderRegisters (rs : Regs w 48) (L : Lengths) (base n r P g v j : ℕ) : Prop where
  zero : (rs 0).val = 0
  one : (rs 1).val = 1
  two : (rs 2).val = 2
  three : (rs 3).val = 3
  rowWidth : (rs 6).val = n
  siteBits : (rs 8).val = r
  baseAddr : (rs 11).val = base
  prefixWidth : (rs 12).val = P
  indexWidth : (rs 14).val = L.index
  adviceWidth : (rs 15).val = L.advice
  cutCapacity : (rs 16).val = L.cutCapacity
  leftCut : (rs 18).val = L.leftCut
  middleCut : (rs 19).val = L.middleCut
  rightCut : (rs 20).val = L.rightCut
  group : (rs 22).val = g
  site : (rs 23).val = v
  offset : (rs 25).val = j

private theorem regCast {x : Word w} {v : ℕ} (h : x.val = v) : x = (v : Word w) := by
  rw [← h, Fin.cast_val_eq_self]

theorem once_headerFields (pub : Pub → Word w) (state : Word w) (bit : Bool)
    (rs : Regs w 48) (m : Memory w) {L : Lengths} {base n r P g v j : ℕ}
    (h : HeaderRegisters rs L base n r P g v j) (hj : j < 4) :
    ∃ t, Flow.once pub state bit headerFields rs m = some (List.replicate t .tick,
      fieldResult rs (dispatchHeader L base n r P g v j), m) := by
  have ej₀ : rs 25 = rs 0 ↔ j = 0 := by rw [Fin.ext_iff, h.offset, h.zero]
  have ej₁ : rs 25 = rs 1 ↔ j = 1 := by rw [Fin.ext_iff, h.offset, h.one]
  have ej₂ : rs 25 = rs 2 ↔ j = 2 := by rw [Fin.ext_iff, h.offset, h.two]
  have eg : rs 22 = rs 0 ↔ g = 0 := by rw [Fin.ext_iff, h.group, h.zero]
  have vi : rs 23 < rs 14 ↔ v < L.index := by rw [Fin.lt_def, h.site, h.indexWidth]
  have va : rs 23 < rs 15 ↔ v < L.advice := by rw [Fin.lt_def, h.site, h.adviceWidth]
  have vl : rs 23 < rs 18 ↔ v < L.leftCut := by rw [Fin.lt_def, h.site, h.leftCut]
  have vm : rs 23 < rs 19 ↔ v < L.middleCut := by rw [Fin.lt_def, h.site, h.middleCut]
  have vr : rs 23 < rs 20 ↔ v < L.rightCut := by rw [Fin.lt_def, h.site, h.rightCut]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  case' inl =>
    by_cases hv : v < L.index <;> refine ⟨if v < L.index then 7 else 5, ?_⟩
  case' inr.inl =>
    by_cases hv : v < L.advice <;> refine ⟨if v < L.advice then 8 else 6, ?_⟩
  case' inr.inr.inl =>
    refine ⟨if g = 0 then (if v < L.leftCut then 11 else 8)
      else (if v < L.middleCut then 12 else 8), ?_⟩
    by_cases hg : g = 0 <;> by_cases hv : v < (if g = 0 then L.leftCut else L.middleCut)
    all_goals simp only [hg, ↓reduceIte] at hv
  case' inr.inr.inr =>
    refine ⟨if g = 0 then (if v < L.middleCut then 12 else 8)
      else (if v < L.rightCut then 12 else 8), ?_⟩
    by_cases hg : g = 0 <;> by_cases hv : v < (if g = 0 then L.middleCut else L.rightCut)
    all_goals simp only [hg, ↓reduceIte] at hv
  all_goals
    simp (config := { decide := true }) only [headerFields, Flow.once, indexField, adviceField, leftField, middleField,
      rightField, dispatchHeader, ↓reduceIte, *]
  all_goals first | rfl |
    (simp [fetched, adviceBase, sequence, bin, set, line, Flow.once, Op.effect, BinaryOp.eval,
      fieldResult, rectangleAddress, encodeBit, Function.update_idem, regCast h.group,
      regCast h.indexWidth, regCast h.adviceWidth, regCast h.cutCapacity, regCast h.site,
      regCast h.baseAddr, regCast h.rowWidth, regCast h.prefixWidth, regCast h.siteBits,
      regCast h.two, regCast h.three, add_assoc, add_comm, add_left_comm]; rfl)

/-- Bounded, probe-free execution of all four supplied header fields. -/
theorem exec_headerFields (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w)
    {L : Lengths} {base n r P g v j : ℕ} (h : HeaderRegisters rs L base n r P g v j) (hj : j < 4) :
    ∃ t ≤ headerFields.length, Flow.Exec pub state headerFields rs m (List.replicate t .tick)
      (fieldResult rs (dispatchHeader L base n r P g v j)) m := by
  obtain ⟨t, ht⟩ := once_headerFields pub state false rs m h hj
  have hs := Flow.once_sound pub state false headerFields rs m ht
  exact ⟨t, by simpa only [List.length_replicate] using hs.2, hs.1⟩

end PrimedInputRAM.Opcodes

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LiveHeaderBits.lean
section

/-!
# Native reads of the distributed live header

One processor location stores its four local header bits in the low end of
one external word. A microcall addresses a single site, extracts a statically
chosen field, and stores one bit in a separate scratch array. The cursor and
the array base are words, independently of the distributed index length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeader

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem testBit_wordBits (x : Word w) (i : Fin w) :
    x.val.testBit i.val = RAMSerialization.wordBits w x i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (x.val / 2 ^ i.val % 2 = 1) = (finFunctionFinEquiv.symm x i == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

theorem extract_packed_bit (hw : 4 ≤ w) (h : ProcessorInput.Header) (slot : Fin 4) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (ProcessorInput.headerWord hw h)
      (Fin.ofNat _ slot.val)) 1 = PrimedInputRAM.encodeBit w (h slot) := by
  have hlt : slot.val < 2^w := slot.isLt.trans_le (show 4 ≤ 2^w from by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; norm_num at this; omega)
  rw [PrimedInputRAM.Opcodes.readBit_word (by omega), Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  rw [show slot.val = (slot.castLE hw).val from rfl, testBit_wordBits, ProcessorInput.headerWord_bit]

/-- A slot extractor. Register 0 holds the site address. Register 1 receives
the bit word. The scratch registers are 2 and 3. -/
def fetch (slot : Fin 4) {k : ℕ} : List (Op 12 k) :=
  [.read 1 0, .constant 2 slot, .binary .shiftRight 1 1 2, .constant 3 1, .binary .bitAnd 1 1 3]

/-- Copy one field of the processor at `state - pub 0` to the same offset in
the scratch array beginning at `pub 1`, and advance the persistent cursor.
This is a constant instruction list at every input length. -/
def copyCell (slot : Fin 4) : List (Op 12 2) :=
  [.stateWord 4, .publicWord 5 0, .binary .sub 0 4 5] ++ fetch slot ++
    [.publicWord 6 1, .binary .add 6 6 0, .write 6 1, .binary .add 7 4 3]

/-- The exact interpreter trace of a copy call, on arbitrary external memory. -/
theorem copyCell_trace (hw : 4 ≤ w) (slot : Fin 4) (pub : Fin 2 → Word w)
    (state : Word w) (rs : Regs w 12) (m : Memory w) :
    let addr := state - pub 0
    let dst := pub 1 + addr
    let v := m addr.val
    let b := PrimedInputRAM.encodeBit w (v.val.testBit slot.val)
    ∃ es rs', trace pub state (copyCell slot) rs m = some (es, rs', writeMemory m dst b) ∧
      rs' 7 = state + 1 ∧ es.length = 12 ∧ countProbes es = 2 ∧ choiceBits es = [] := by
  have hlt : slot.val < 2 ^ w := slot.isLt.trans_le (show 4 ≤ 2^w from by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; norm_num at this; omega)
  simp (config := { decide := true }) [copyCell, fetch, trace, Op.effect, Function.update,
    show BinaryOp.add.eval = (· + · : Word w → Word w → Word w) from rfl,
    show BinaryOp.sub.eval = (· - · : Word w → Word w → Word w) from rfl,
    PrimedInputRAM.Opcodes.readBit_word (by omega : 0 < w),
    Nat.mod_eq_of_lt hlt, countProbes, choiceBits]

/-- A correctly packed header is copied to the unpacked destination array as a
single bit. The native program takes two probes and returns the next cursor. -/
theorem copyCell_native (hw : 4 ≤ w) (slot : Fin 4) (pub : Fin 2 → Word w)
    (state : Word w) (m : Memory w) (h : ProcessorInput.Header)
    (hm : m (state - pub 0).val = ProcessorInput.headerWord hw h) :
    let dst := pub 1 + (state - pub 0)
    let machine := (template (copyCell slot) 7).instantiate w pub
    ∃ es, execute machine.program 13 (machine.program.start state) m [] = some ⟨es, some (state + 1)⟩ ∧
      after m es = writeMemory m dst (PrimedInputRAM.encodeBit w (h slot)) ∧
      es.length = 12 ∧ countProbes es = 2 ∧ choiceBits es = [] := by
  dsimp only
  let addr := state - pub 0
  obtain ⟨es, rs, ht, hr, hl, hp, hc⟩ := copyCell_trace hw slot pub state (fun _ => 0) m
  have hbit : (m addr.val).val.testBit slot.val = h slot := by
    change (m (state - pub 0).val).val.testBit (slot.castLE hw).val = h slot
    rw [hm, testBit_wordBits, ProcessorInput.headerWord_bit]
  refine ⟨es, ?_, ?_, hl, hp, hc⟩
  · change execute ((template (copyCell slot) 7).instantiate w pub).program (1 + (copyCell slot).length)
      ⟨_,state,fun _ => 0,fun _ => 0⟩ m [] = _
    rw [execute_template, run_eq_trace, ht]
    simp [hr]
  · have hd : after m es = writeMemory m (pub 1 + addr)
        (PrimedInputRAM.encodeBit w ((m addr.val).val.testBit slot.val)) := by
      simp (config := { decide := true }) [copyCell, fetch, trace, Op.effect, Function.update] at ht
      rw [← ht.1]
      exact ht.2.2
    rwa [hbit] at hd

end LiveHeader

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MonicGraphRelation.lean
section

/-!
# A bounded monic relation for the certificate graph

In the effective Nullstellensatz argument used for Section 8.2, a generic
linear normalization makes the distinguished coordinate integral over an
embedded polynomial ring. A bounded nonzero relation in all the normalized
coordinates is available by counting monomials. The minimal polynomial
divides that relation over the polynomial ring, so replacing it by a monic
relation does not increase its multivariate total degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

private theorem eval_split {E S : Type*} [Field E] [CommRing S] [Algebra E S] {m : ℕ}
    (Q : Fin m → S) (T : S) (W : MvPolynomial (Fin (m + 1)) E) :
    Polynomial.eval₂ (aeval Q).toRingHom T (finSuccEquiv E m W) = aeval (Fin.cons T Q) W := by
  have he : (Polynomial.eval₂RingHom (aeval Q).toRingHom T).comp (finSuccEquiv E m).toRingHom =
      (aeval (Fin.cons T Q)).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he W

/-- If `Q` are algebraically independent and `T` is integral over their image
algebra, every nonzero relation in `(T,Q)` has a monic divisor which is itself a
relation. The divisor has no larger total degree, including in positive characteristic. -/
theorem monic_relation_of_relation {E S : Type*} [Field E] [CommRing S] [IsDomain S]
    [Algebra E S] {m : ℕ} (Q : Fin m → S) (T : S)
    (hinj : Function.Injective (aeval Q : MvPolynomial (Fin m) E →ₐ[E] S))
    (hint : IsIntegral (aeval Q : MvPolynomial (Fin m) E →ₐ[E] S).range T)
    (W : MvPolynomial (Fin (m + 1)) E) (hW : W ≠ 0) (hzero : aeval (Fin.cons T Q) W = 0) :
    ∃ U : MvPolynomial (Fin (m + 1)) E, (finSuccEquiv E m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 ∧ U ∣ W ∧ U.totalDegree ≤ W.totalDegree := by
  let B := MvPolynomial (Fin m) E
  let φ : B →ₐ[E] S := aeval Q
  let : Algebra B S := φ.toRingHom.toAlgebra
  let : Module.IsTorsionFree B S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let e := AlgEquiv.ofInjective φ hinj
  have hInt : IsIntegral B T := (e.toRingEquiv.isIntegral_iff (by rfl) T).mpr hint
  let P := minpoly B T
  let split := finSuccEquiv E m
  have hroot : Polynomial.aeval T (split W) = 0 := (eval_split Q T W).trans hzero
  have hdiv : P ∣ split W := minpoly.isIntegrallyClosed_dvd hInt hroot
  have hmon : P.Monic := minpoly.monic hInt
  have hdvd : split.symm P ∣ W := by simpa using (map_dvd split.symm hdiv)
  refine ⟨split.symm P, ?_, ?_, hdvd, totalDegree_le_of_dvd_of_isDomain hdvd hW⟩
  · change (split (split.symm P)).Monic
    simpa using hmon
  · rw [← eval_split]
    change Polynomial.aeval T (split (split.symm P)) = 0
    rw [split.apply_symm_apply]
    exact minpoly.aeval B T

end RadicalCertificate

end VPVNP
end Computability
end OAI

end
