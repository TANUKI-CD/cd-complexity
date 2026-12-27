-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.ProjectionDegree
import OAI.Computability.VPVNP.MonicGraphRelation
import OAI.Computability.VPVNP.StructuredStackCount
import OAI.Computability.VPVNP.RAMTapeCeilLog
import OAI.Computability.VPVNP.ParseIncidenceDefs
import OAI.Computability.VPVNP.FlatteningKronecker

-- OAI/Computability/VPVNP/RAMTapePhysicalInput.lean
section

/-!
# Complete uniform finite-stack reader for a live site

The only initially occupied stack contains the physical input. This fixed
control measures its length, prepares the exact widths, and extracts the
literal data fields. It retains the public length, address width, and bucket
capacity in unary for the site's remaining computations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout UniversalMachine StackCompiler

/-- Retained unary length and address-width tallies of the physical site reader. -/
inductive Public where
  | length | address
  deriving DecidableEq

instance : Fintype Public := derive_fintype% _

/-- Complete reader bank combining parsing ports, parameter scratch, and the retained public
tallies. -/
abbrev Registers := InputPort ⊕ (InputParameters.Scratch ⊕ Public)

/-- Port holding the measured length of the full physical input in unary. -/
def lengthPort : Registers := .inr (.inr .length)
/-- Port holding the computed site address width in unary. -/
def addressWidthPort : Registers := .inr (.inr .address)
/-- Port holding the computed bucket capacity in unary. -/
def bucketPort : Registers := .inr (.inl .bucket)

private abbrev ones (n : ℕ) := List.replicate n true

private def corePort : InputPort ⊕ InputParameters.Scratch → Registers := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private theorem core_injective : Function.Injective corePort := by
  intro x y h
  cases x <;> cases y <;> simp_all [corePort]

private def decorate (core : Stacks (InputPort ⊕ InputParameters.Scratch)) (n d : ℕ) : Stacks Registers
  | .inl i => core (.inl i)
  | .inr (.inl i) => core (.inr i)
  | .inr (.inr .length) => ones n
  | .inr (.inr .address) => ones d

private theorem decorate_core (s : Stacks (InputPort ⊕ InputParameters.Scratch)) (n d : ℕ)
    (i : InputPort ⊕ InputParameters.Scratch) : decorate s n d (corePort i) = s i := by cases i <;> rfl

private def savePort (p : Public) : Registers := .inr (.inr p)
private def sourcePort : Public → InputPort
  | .length => .size
  | .address => .addressCount

private def copyPorts (p : Public) : CeilLog.Port → Registers
  | .src => .inl (sourcePort p)
  | .out => savePort p
  | .tmp => .inl .tmp

private def retain (p : Public) : FiniteRoutine Registers :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd CeilLog.Port.src .out .tmp)).onPorts (copyPorts p)

private theorem retain_run (p : Public) (s : Stacks Registers) (k : ℕ)
    (hs : s (.inl (sourcePort p)) = ones k) (ht : s (.inl .tmp) = []) (ho : s (savePort p) = []) :
    (retain p).Runs (5*k+2) s (Function.update s (savePort p) (ones k)) := by
  let vals : Tally.State CeilLog.Port := fun i => if i = .src then k else 0
  have run := Tally.copyAdd_runs CeilLog.Port.src .out .tmp (by decide) (by decide) (by decide) vals rfl
  apply FiniteRoutine.runs_onPorts_framed _ (by intro i j hij; cases p <;> cases i <;> cases j <;> simp_all [copyPorts, sourcePort, savePort]) run
  · intro i; cases i with
    | src => exact hs
    | tmp => exact ht
    | out => exact ho
  · intro i
    cases i with
    | src => simpa [copyPorts, savePort, vals, Tally.encode] using hs
    | tmp => simpa [copyPorts, savePort, vals, Tally.encode] using ht
    | out => simp [copyPorts, vals, Tally.encode, ones]
  · intro i hi
    exact Function.update_of_ne (Ne.symm (hi .out)) ..

private def measure : FiniteRoutine Registers := (FiniteRoutine.ofRoutine lengthRoutine).onPorts Sum.inl
private def fields : FiniteRoutine Registers := (FiniteRoutine.ofRoutine parse).onPorts Sum.inl

/-- Code independent of the length. The rational exponent of the live bucket
is `p/q` (in the paper, `1-δ`). -/
def physicalReader (B p q : ℕ) (hq : 0 < q) : FiniteRoutine Registers :=
  (((measure.followedBy (retain .length)).followedBy
    ((InputParameters.routineKeep B p q hq).onPorts corePort)).followedBy (retain .address)).followedBy fields

/-- All private scratch is empty at return. The length, address width and
bucket capacity are available alongside the actual prefix and data fields. -/
def physicalResult (n d H : ℕ) (pref addr hdr inc : List Bool) : Stacks Registers
  | .inl .prefix => pref
  | .inl .address => addr
  | .inl .header => hdr
  | .inl .incident => inc
  | .inr (.inl .bucket) => ones H
  | .inr (.inr .length) => ones n
  | .inr (.inr .address) => ones d
  | _ => []

/-- From just the original site tape, the fixed processor obtains its local
input with polynomially bounded bit-stack instructions. The public parameters
are computed on its branch path from the length. -/
theorem physicalReader_runs (B p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (prog : UniversalMachine.Program)
    (n : ℕ) (hn : 1 ≤ n) :
    let d := B * Nat.clog 2 n
    let H := 2^(roundedUp p q n)
    let w := (d+10)^4
    ∀ (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool),
      Fits prog n d H w →
      let raw := ProcessorInput.tape prog n v hdr inc
      ∃ steps ≤ (InputParameters.clockCoefficient B p q + 43)*(n+1)^7,
        (physicalReader B p q hq).Runs steps (labeledInput (.inl InputPort.input) raw)
          (physicalResult n d H (programPrefix prog) (List.ofFn (RAMSerialization.wordBits d v))
            (List.ofFn hdr) (List.ofFn inc)) := by
  intro d H w v hdr inc hf raw
  let D := width d H w
  let src := InputParameters.bank raw n 0 0 0 0
  let dest := InputParameters.bank raw 0 0 d H D
  have hlen : raw.length = n := ProcessorInput.length_tape prog v hdr inc hf
  have hsmall := lengthRoutine_runs (prepared raw 0 0 []) rfl
  change lengthRoutine.Runs (5*raw.length+2) _ (Function.update _ .size (ones raw.length ++ [])) at hsmall
  rw [hlen, List.append_nil] at hsmall
  have h₀ : measure.Runs (5*n+2) (labeledInput (.inl InputPort.input) raw) (decorate src 0 0) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hsmall
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i | j) hh
      · exact (hh i rfl).elim
      · cases j with
        | inl k => cases k <;> rfl
        | inr k => cases k <;> rfl
  have h₁ := retain_run .length (decorate src 0 0) n rfl rfl rfl
  have e₁ : Function.update (decorate src 0 0) (savePort .length) (ones n) = decorate src n 0 := by
    funext i; rcases i with i | (i | i) <;> first | rfl | cases i <;> rfl
  rw [e₁] at h₁
  obtain ⟨t, ht, hp⟩ := InputParameters.runs_keep B p q n hq hpq hn raw
  have h₂ : ((InputParameters.routineKeep B p q hq).onPorts corePort).Runs t (decorate src n 0)
      (decorate dest n 0) := by
    apply FiniteRoutine.runs_onPorts_framed _ core_injective hp (decorate_core src n 0) (decorate_core dest n 0)
    rintro (i | (i | i)) hh
    · exact (hh (.inl i) rfl).elim
    · exact (hh (.inr i) rfl).elim
    · cases i <;> rfl
  have h₃ := retain_run .address (decorate dest n 0) d rfl rfl rfl
  have e₃ : Function.update (decorate dest n 0) (savePort .address) (ones d) = decorate dest n d := by
    funext i; rcases i with i | (i | i) <;> first | rfl | cases i <;> rfl
  rw [e₃] at h₃
  obtain ⟨z, hz, hflds⟩ := parse_processorTape prog n v hdr inc [] hf
  let target := physicalResult n d H (programPrefix prog) (List.ofFn (RAMSerialization.wordBits d v))
    (List.ofFn hdr) (List.ofFn inc)
  have h₄ : fields.Runs z (decorate dest n d) target := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hflds
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i | (i | i)) hh
      · exact (hh i rfl).elim
      · cases i <;> rfl
      · cases i <;> rfl
  refine ⟨_, ?_, (((h₀.followedBy h₁).followedBy h₂).followedBy h₃).followedBy h₄⟩
  have hd : d ≤ n := by change (programPrefix prog).length + (d + 4 + D) ≤ n at hf; omega
  have hb := InputParameters.budget_le B p q n hq hpq hn
  have hrest := Nat.mul_le_mul_left 43 (Nat.le_self_pow (by decide : 7 ≠ 0) (n+1))
  rw [Nat.add_mul]
  omega

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeValidatorSetup.lean
section

/-! # Starting the local validator on its physical tape

The fixed input reader and width routines share the public address and bucket
registers. At their return the fields are in their original bit order. The record
emitter receives a writable slot counter and a zero-word template, while a
second slot count remains available for sorting and boundary checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteSetup

open BurstRAM ProcessorInput RAMLayout StackCompiler

/-- Working registers for computing the validator dimensions, remaining slot tally, zero
template, and temporary storage. -/
inductive Work
  | shape (p : InputWidth.Port)
  | remaining | zeros | tmp
  deriving DecidableEq

noncomputable instance : Fintype Work := derive_fintype% Work

/-- Combined register bank for the physical input reader and validator setup. -/
abbrev Port := InputReader.Registers ⊕ Work

/-- Port for the input reader's raw bit stream. -/
def rawPort : Port := .inl (.inl .input)
/-- Port for the unary RAM word width computed from the input dimensions. -/
def wordPort : Port := .inr (.shape .word)
/-- Port for the retained unary count of record slots. -/
def slotsPort : Port := .inr (.shape .blocks)
/-- Writable slot counter used by the record emitter. -/
def remainingPort : Port := .inr .remaining
/-- Port for the fixed-width all-zero word template. -/
def zerosPort : Port := .inr .zeros
private def tmpPort : Port := .inr .tmp

private def shapePort : InputWidth.Port → Port
  | .address => .inl InputReader.addressWidthPort
  | .bucket => .inl InputReader.bucketPort
  | p => .inr (.shape p)

private theorem shape_injective : Function.Injective shapePort := by
  intro a b h
  cases a <;> cases b <;> simp_all [shapePort, InputReader.addressWidthPort, InputReader.bucketPort]

private def sizes : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine InputWidth.siteSizeProgram.code).onPorts shapePort

private def shaped (s : Stacks InputReader.Registers) (d H : ℕ) : Stacks Port
  | .inl i => s i
  | .inr (.shape .word) => List.replicate ((d+10)^4) true
  | .inr (.shape .blocks) => List.replicate (4*H) true
  | .inr _ => []

/-- Extend the shaped bank with four times the bucket capacity in remaining slots and a zero
word of the computed width. -/
def prepared (s : Stacks InputReader.Registers) (d H : ℕ) : Stacks Port :=
  Function.update (Function.update (shaped s d H) remainingPort (List.replicate (4*H) true))
    zerosPort (List.replicate ((d+10)^4) false)

private theorem sizes_run (s : Stacks InputReader.Registers) (d H : ℕ)
    (hd : s InputReader.addressWidthPort = List.replicate d true)
    (hH : s InputReader.bucketPort = List.replicate H true) :
    sizes.Runs (InputWidth.siteSizeProgram.work (InputWidth.initial d H))
      (Sum.elim s (fun _ => [])) (shaped s d H) := by
  apply FiniteRoutine.runs_onPorts_framed _ shape_injective (InputWidth.siteSizes_runs d H)
  · intro p; cases p <;> first | rfl | exact hd | exact hH
  · intro p; cases p <;> first | rfl | exact hd | exact hH
  · rintro (i | w) hm
    · rfl
    · cases w with
      | shape p =>
        cases p <;> first | rfl | exact (hm .word rfl).elim | exact (hm .blocks rfl).elim
      | remaining | zeros | tmp => rfl

private def templates : FiniteRoutine Port :=
  (WordCopy.mapWord tmpPort remainingPort id slotsPort).followedBy
    (WordCopy.mapWord tmpPort zerosPort (fun _ => false) wordPort)

private theorem templates_run (s : Stacks InputReader.Registers) (d H : ℕ) :
    templates.Runs (5*(4*H)+2 + (5*(d+10)^4+2)) (shaped s d H) (prepared s d H) := by
  let u := shaped s d H
  let v := Function.update u remainingPort (List.replicate (4*H) true)
  have h₁ := WordCopy.mapWord_run tmpPort remainingPort id (src := slotsPort)
    (by decide) (by decide) (by decide) u rfl
  change (WordCopy.mapWord tmpPort remainingPort id slotsPort).Runs
    (5*(List.replicate (4*H) true).length+2) u
    (Function.update u remainingPort (((List.replicate (4*H) true).map id).reverse ++ [])) at h₁
  simp only [List.length_replicate, List.map_id_fun, id_eq, List.reverse_replicate, List.append_nil] at h₁
  have h₂ := WordCopy.zero_template tmpPort zerosPort (src := wordPort)
    (by decide) (by decide) (by decide) v rfl rfl
  change (WordCopy.mapWord tmpPort zerosPort (fun _ => false) wordPort).Runs
    (5*(List.replicate ((d+10)^4) true).length+2) v
    (Function.update v zerosPort (List.replicate (List.replicate ((d+10)^4) true).length false)) at h₂
  simp only [List.length_replicate] at h₂
  exact h₁.followedBy h₂

/-- Run the physical input reader, compute the dimensions, and prepare the slot counter and
zero-word template. -/
def routine (B p q : ℕ) (hq : 0 < q) : FiniteRoutine Port :=
  (((InputReader.physicalReader B p q hq).onPorts Sum.inl).followedBy sizes).followedBy templates

/-- The initialized local bank and polynomial clock depend only on the data read from
the original physical input, for every incident bit pattern. -/
theorem runs (B p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (prog : UniversalMachine.Program)
    (n : ℕ) (hn : 1 ≤ n) :
    let d := B * Nat.clog 2 n
    let H := 2 ^ roundedUp p q n
    let w := (d+10)^4
    ∀ (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool),
      Fits prog n d H w →
      ∃ steps ≤ (InputParameters.clockCoefficient B p q+43+1026*(B+13)^7)*(n+1)^7,
        (routine B p q hq).Runs steps (labeledInput rawPort (ProcessorInput.tape prog n v hdr inc))
          (prepared (InputReader.physicalResult n d H (UniversalMachine.programPrefix prog)
            (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)) d H) := by
  intro d H w v hdr inc hf
  let raw := ProcessorInput.tape prog n v hdr inc
  let out := InputReader.physicalResult n d H (UniversalMachine.programPrefix prog)
    (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)
  obtain ⟨t, ht, hr⟩ := InputReader.physicalReader_runs B p q hq hpq prog n hn v hdr inc hf
  have h₁ : ((InputReader.physicalReader B p q hq).onPorts Sum.inl).Runs t
      (labeledInput rawPort raw) (Sum.elim out (fun _ => [])) := by
    apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective hr
    · intro i; simp [labeledInput, rawPort, raw]
    · intro i; rfl
    · rintro (i | j) hi
      · exact (hi i rfl).elim
      · rfl
  have h₂ := sizes_run out d H rfl rfl
  have h₃ := templates_run out d H
  refine ⟨_, ?_, (h₁.followedBy h₂).followedBy h₃⟩
  let M := d+H+11
  have hm : 0 < M := Nat.add_pos_right _ (by decide)
  have hM : M ≤ M^7 := by simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 7)
  have hH : H ≤ M := by dsimp [M]; omega
  have hsmall : d+10 ≤ M := Nat.add_le_add (Nat.le_add_right d H) (by decide : 10 ≤ 11)
  have hw : (d+10)^4 ≤ M^7 :=
    (Nat.pow_le_pow_left hsmall 4).trans
      (Nat.pow_le_pow_right hm (by decide))
  have hprep := InputWidth.siteSizes_work_le d H
  change _ ≤ 1000*M^7 at hprep
  have htotal : InputWidth.siteSizeProgram.work (InputWidth.initial d H) +
      (5*(4*H)+2+(5*(d+10)^4+2)) ≤ 1026*M^7 := by omega
  have hd : d ≤ B*n := Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le)
  have hbucket : H ≤ 2*n := InputBucketFromSize.bucket_le hq hpq hn
  have hparam : M ≤ (B+13)*(n+1) := by
    dsimp [M]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hscaled := (Nat.mul_le_mul_left 1026 (Nat.pow_le_pow_left hparam 7))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hscaled
  rw [Nat.add_mul]
  omega

end RAMTape.SiteSetup

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSortStartup.lean
section

/-! # Preparing the bitonic sorter from the site's public registers

The initialized site already holds its word width and its number of slots,
`4H`, in unary. Copy the latter and halve the copy until only one mark remains.
This writes the row width `h = log₂(4H)`. The phase loop receives `h+d` marks
from the row and site widths. Both original dimensions remain available to the
record reader, and the temporary stacks finish empty.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStartup

/-- Registers for the site address width, slot count, logarithm calculation, row width, and
remaining phase count. -/
inductive Port where | address | slots | copy | tmp | rowWidth | remaining
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

private abbrev marks (n : ℕ) := List.replicate n true

private def counts (d N copy h rem : ℕ) : Tally.State Port
  | .address => d
  | .slots => N
  | .copy => copy
  | .rowWidth => h
  | .remaining => rem
  | .tmp => 0

/-- Encode the supplied dimensions, working copy, row width, and remaining phase count as unary
stacks. -/
def bank (d N copy h rem : ℕ) : Stacks Port := Tally.encode (counts d N copy h rem)

private def copyAdd (src dst : Port) : FiniteRoutine Port :=
  FiniteRoutine.ofRoutine (Tally.copyAdd src dst Port.tmp)

private def logPorts : CeilLog.Port → Port
  | .src => .copy
  | .tmp => .tmp
  | .out => .rowWidth

private def rowWidth : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (CeilLog.code 1) logPorts .scan (· == .done)

/-- A fixed control, with the slot count and both widths held on actual stacks. -/
def routine : FiniteRoutine Port :=
  (((copyAdd .slots .copy).followedBy rowWidth).followedBy
    (copyAdd .rowWidth .remaining)).followedBy (copyAdd .address .remaining)

/-- Number of startup steps for copying the slot count, computing its ceiling binary logarithm,
and assembling the phase count. -/
def cost (d N : ℕ) : ℕ := (5*N+2)+CeilLog.cost 1 N+(5*Nat.clog 2 N+2)+(5*d+2)

private theorem logarithm_run (d N : ℕ) :
    rowWidth.Runs (CeilLog.cost 1 N) (bank d N N 0 0) (bank d N 0 (Nat.clog 2 N) 0) := by
  apply FiniteRoutine.runs_ofStackCode_framed
    (by intro x y h; cases x <;> cases y <;> simp_all [logPorts]) rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) (CeilLog.runs 1 N [])
  · intro p; cases p <;> rfl
  · intro p; cases p <;> simp [logPorts, bank, Tally.encode, counts, CeilLog.store]
  · intro p hp; cases p <;> first | rfl | exact (hp .out rfl).elim | exact (hp .src rfl).elim

/-- Only the two new output registers change, even for a non-power-of-two slot count. -/
theorem runs (d N : ℕ) :
    routine.Runs (cost d N) (bank d N 0 0 0) (bank d N 0 (Nat.clog 2 N) (Nat.clog 2 N+d)) := by
  let h := Nat.clog 2 N
  have c₁ := Tally.copyAdd_runs Port.slots .copy .tmp (by decide) (by decide) (by decide)
    (counts d N 0 0 0) rfl
  have c₂ := Tally.copyAdd_runs Port.rowWidth .remaining .tmp (by decide) (by decide) (by decide)
    (counts d N 0 h 0) rfl
  have c₃ := Tally.copyAdd_runs Port.address .remaining .tmp (by decide) (by decide) (by decide)
    (counts d N 0 h h) rfl
  have e₁ : Function.update (counts d N 0 0 0) .copy (0+N) = counts d N N 0 0 := by
    funext p; cases p <;> simp [counts, Function.update]
  have e₂ : Function.update (counts d N 0 h 0) .remaining (0+h) = counts d N 0 h h := by
    funext p; cases p <;> simp [counts, Function.update]
  have e₃ : Function.update (counts d N 0 h h) .remaining (h+d) = counts d N 0 h (h+d) := by
    funext p; cases p <;> rfl
  change (copyAdd .slots .copy).Runs (5*N+2) _ (Tally.encode (Function.update (counts d N 0 0 0) .copy (0+N))) at c₁
  change (copyAdd .rowWidth .remaining).Runs (5*h+2) _ (Tally.encode (Function.update (counts d N 0 h 0) .remaining (0+h))) at c₂
  change (copyAdd .address .remaining).Runs (5*d+2) _ (Tally.encode (Function.update (counts d N 0 h h) .remaining (h+d))) at c₃
  rw [e₁] at c₁
  rw [e₂] at c₂
  rw [e₃] at c₃
  exact ((c₁.followedBy (logarithm_run d N)).followedBy c₂).followedBy c₃

theorem cost_le (d N : ℕ) : cost d N ≤ 43*N+5*d+39 := by
  have hc := CeilLog.cost_le 1 N
  have hw : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := N)).le
  unfold cost
  omega

/-- A caller can map the output registers directly to the stage counter and the row
enumerator. Every stack outside these two outputs is restored. -/
theorem runs_framed {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    (d N : ℕ) (s : Stacks K) (hin : ∀ p, s (ports p) = bank d N 0 0 0 p) :
    (routine.onPorts ports).Runs (cost d N) s
      (Function.update (Function.update s (ports .rowWidth) (marks (Nat.clog 2 N)))
        (ports .remaining) (marks (Nat.clog 2 N+d))) := by
  apply FiniteRoutine.runs_onPorts_framed _ hp (runs d N) hin
  · intro p; cases p <;> simp [Function.update, hp.eq_iff, hin, bank, Tally.encode, counts, marks]
  · intro k hk; simp [Function.update, Ne.symm (hk .rowWidth), Ne.symm (hk .remaining)]

/-- Two temporary sorter startup stacks for the slot-count copy and the logarithm calculation. -/
inductive Scratch where | copy | tmp
  deriving DecidableEq

instance : Fintype Scratch := derive_fintype% _

/-- Combined register bank for schedule control, site setup, startup scratch, and sorting
offsets. -/
abbrev Registers := SortSchedule.Port ((SiteSetup.Port ⊕ Scratch) ⊕ SortOffsets.Port)
set_option synthInstance.maxSize 1024

/-- Embed a site setup register into the combined sorter register bank. -/
def caller (p : SiteSetup.Port) : Registers := .inr (.inl (.inl p))

/-- Wire each startup port to its address-width, slot-count, scratch, row-width, or schedule
register. -/
def ports : Port → Registers
  | .address => caller (.inl InputReader.addressWidthPort)
  | .slots => caller SiteSetup.slotsPort
  | .rowWidth => .inr (.inr .width)
  | .remaining => .inl .remaining
  | .copy => .inr (.inl (.inr .copy))
  | .tmp => .inr (.inl (.inr .tmp))

private theorem ports_injective : Function.Injective ports := by
  intro x y he
  cases x <;> cases y <;> simp_all [ports, caller, SiteSetup.slotsPort]

/-- Install the prepared site stacks in the idle sorter with the given row width and remaining
phase count and zero phase and stride. -/
def ready (s : Stacks SiteSetup.Port) (h rem : ℕ) : Stacks Registers :=
  SortSchedule.bank (SortOffsets.idle (Sum.elim s (fun _ => [])) h) rem 0 0

/-- Preserve all bit fields, including the staged records, word width, and slot count.
Only the outer schedule and the inner row traversal receive new marks. -/
theorem startup_runs (d e : ℕ) (s : Stacks SiteSetup.Port)
    (hd : s (.inl InputReader.addressWidthPort) = marks d)
    (hs : s SiteSetup.slotsPort = marks (4*2^e)) :
    (routine.onPorts ports).Runs (cost d (4*2^e)) (ready s 0 0) (ready s (2+e) (2+e+d)) := by
  have hpow : 4*2^e = 2^(2+e) := by rw [pow_add]; rfl
  have hlog : Nat.clog 2 (4*2^e) = 2+e := hpow ▸ Nat.clog_pow 2 _ (by decide)
  apply FiniteRoutine.runs_onPorts_framed _ ports_injective (runs d (4*2^e))
  · intro p; cases p <;> first | rfl | exact hd | exact hs
  · intro p; cases p <;> first | rfl | exact hd | exact hs | simp [ready, ports, SortSchedule.bank,
      SortOffsets.idle, SortOffsets.store, SortOffsets.ones, bank, Tally.encode, counts, hlog]
  · rintro (c | (p | r)) hout
    · cases c <;> first | rfl | exact (hout .remaining rfl).elim
    · rfl
    · cases r <;> first | rfl | exact (hout .rowWidth rfl).elim

/-- On the initialized physical site, the sorter sees the same word and slot dimensions
as the record emitter, together with its own binary width and schedule length. -/
theorem from_prepared (d e : ℕ) (s : Stacks InputReader.Registers)
    (hd : s InputReader.addressWidthPort = marks d) :
    let state := SiteSetup.prepared s d (2^e)
    (routine.onPorts ports).Runs (cost d (4*2^e)) (ready state 0 0) (ready state (2+e) (2+e+d)) ∧
      ready state (2+e) (2+e+d) (caller SiteSetup.wordPort) = marks ((d+10)^4) ∧
      ready state (2+e) (2+e+d) (caller SiteSetup.slotsPort) = marks (4*2^e) :=
  ⟨startup_runs d e _ hd rfl, rfl, rfl⟩

end RAMTape.SortStartup

end VPVNP
end Computability
end OAI

end
