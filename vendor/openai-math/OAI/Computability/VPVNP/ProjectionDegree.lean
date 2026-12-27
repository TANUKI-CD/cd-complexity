-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeInputLength
import OAI.Computability.VPVNP.RAMTapeInputPrefix
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.FlatteningKronecker
import OAI.Computability.VPVNP.StructuredStackClock
import OAI.Computability.VPVNP.RAMTapeSuccessorEnds
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Sum
import OAI.Computability.VPVNP.RAMSortPulse
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.MvPolynomial.Eval
import OAI.Computability.VPVNP.GradedComponents
import Mathlib.Algebra.MvPolynomial.Degrees

-- OAI/Computability/VPVNP/RAMTapeInputRoutines.lean
section

/-! # Callable length and prefix passes of the physical input reader -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

/-- Callable length-measuring pass from scan entry to its successful return. -/
def lengthRoutine := Routine.ofCode lengthCode .scan .done
/-- Callable self-delimiting prefix reader from entry to its successful return. -/
def prefixRoutine := Routine.ofCode prefixCode .entry .done

theorem lengthRoutine_runs (s : Stacks InputPort) (ht : s .tmp = []) :
    lengthRoutine.Runs (5*(s .input).length+2) s
      (Function.update s .size (List.replicate (s .input).length true ++ s .size)) :=
  Routine.runs_ofCode (by decide) rfl (length_runs s ht)

theorem prefixRoutine_runs (s : Stacks InputPort) (t suffix : List Bool)
    (hin : s .input = (UniversalMachine.unary t.length ++ t) ++ suffix)
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = []) :
    prefixRoutine.Runs (10*t.length+6) s
      (Function.update (Function.update s .input suffix) .prefix (UniversalMachine.unary t.length ++ t)) :=
  Routine.runs_ofCode (by decide) rfl (prefix_runs s t suffix hin ht hc hp)

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInput.lean
section

/-!
# Uniform finite-stack parsing of the physical site tape

After the public field lengths are available as unary scratch counters, the
control copies the self-delimiting prefix, the site address, its four header
bits and the whole incident vector, then consumes the zero padding. The control
and its register set are fixed across all lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout RAMSerialization UniversalMachine

private def headerMarks :=
  let mark := Routine.push InputPort.count true
  ((mark.followedBy mark).followedBy mark).followedBy mark

private theorem headerMarks_runs (s : Stacks InputPort) :
    headerMarks.Runs 4 s (Function.update s .count (List.replicate 4 true ++ s .count)) := by
  let push := fun t : Stacks InputPort => Function.update t .count (true :: t .count)
  have one (t : Stacks InputPort) : (Routine.push .count true).Runs 1 t (push t) :=
    Routine.runs_push ..
  have h := (((one s).followedBy (one (push s))).followedBy (one (push (push s)))).followedBy
    (one (push (push (push s))))
  have he : push (push (push (push s))) = Function.update s .count (List.replicate 4 true ++ s .count) := by
    simp [push, Function.update_idem, List.replicate_succ]
  exact he ▸ h

/-- Sequential reader. The address and incident lengths are popped from their
own counters and the fixed four header marks are written by the control. -/
def parse := (((((prefixRoutine.followedBy (readField .address)).followedBy headerMarks).followedBy
  (readField .header)).followedBy (readField .incident)).followedBy padding)

/-- Bank after parsing, with the prefix, address, header, and incident bits on separate stacks
and the measured size preserved. -/
def result (s : Stacks InputPort) (pref addr hdr inc : List Bool) : Stacks InputPort
  | .input | .tmp | .count | .addressCount | .incidentCount => []
  | .prefix => pref
  | .address => addr
  | .header => hdr
  | .incident => inc
  | .size => s .size

/-- Correct on all data-field values and all lengths of zero padding. Unused
scratch data are cleared, while the full literal prefix is saved in order. -/
theorem parse_runs (s : Stacks InputPort) (table addr hdr inc : List Bool) (z : ℕ)
    (hlen : hdr.length = 4)
    (hin : s .input = (unary table.length ++ table) ++ (addr ++ hdr ++ inc ++ List.replicate z false))
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = [])
    (ha : s .address = []) (hh : s .header = []) (hi : s .incident = [])
    (hac : s .addressCount = List.replicate addr.length true)
    (hic : s .incidentCount = List.replicate inc.length true) :
    parse.Runs (10*table.length + 5*addr.length + 5*hdr.length + 5*inc.length + 2*z + 17) s
      (result s (unary table.length ++ table) addr hdr inc) := by
  let pref := unary table.length ++ table
  let pad := List.replicate z false
  let u := Function.update (Function.update s .input (addr ++ hdr ++ inc ++ pad)) .prefix pref
  let a := fieldResult u .address addr (hdr ++ inc ++ pad)
  let m := Function.update a .count (List.replicate 4 true ++ a .count)
  let b := fieldResult m .header hdr (inc ++ pad)
  let c := fieldResult b .incident inc pad
  have h₁ := prefixRoutine_runs s table (addr ++ hdr ++ inc ++ pad) hin ht hc hp
  change prefixRoutine.Runs _ s u at h₁
  have h₂ : (readField .address).Runs _ u a := readField_runs u .address addr (hdr ++ inc ++ pad)
    (by simp [u, List.append_assoc]) (by simpa [u, Field.counter] using hac) (by simpa [u] using ht)
  have h₃ := headerMarks_runs a
  change headerMarks.Runs 4 a m at h₃
  have h₄ : (readField .header).Runs _ m b := readField_runs m .header hdr (inc ++ pad)
    (by simp [m, a, fieldResult, Field.counter, Field.output, List.append_assoc])
    (by simp [m, a, u, fieldResult, Field.counter, Field.output, hc, hlen])
    (by simp [m, a, u, fieldResult, Field.counter, Field.output, ht])
  have h₅ : (readField .incident).Runs _ b c := readField_runs b .incident inc pad
    (by simp [b, fieldResult, Field.counter, Field.output])
    (by simp [b, m, a, u, fieldResult, Field.counter, Field.output, hic])
    (by simp [b, m, a, u, fieldResult, Field.counter, Field.output, ht])
  have h₆ := padding_runs c z (by simp [c, fieldResult, Field.counter, Field.output, pad])
  have he : Function.update c .input [] = result s pref addr hdr inc := by
    funext j
    cases j <;> simp [c, b, m, a, u, fieldResult, Field.counter, Field.output, result, ha, hh, hi, ht]
  rw [he] at h₆
  have run := ((((h₁.followedBy h₂).followedBy h₃).followedBy h₄).followedBy h₅).followedBy h₆
  exact (show 10*table.length+6 + (5*addr.length+2) + 4 + (5*hdr.length+2) + (5*inc.length+2) +
    (2*z+1) = 10*table.length + 5*addr.length + 5*hdr.length + 5*inc.length + 2*z + 17 by omega) ▸ run

/-- The local parser begins with its entire tape at the input head. The size
and field counts can have been produced by previous routines on these stacks. -/
def prepared (raw : List Bool) (d width : ℕ) (size : List Bool) : Stacks InputPort
  | .input => raw
  | .addressCount => List.replicate d true
  | .incidentCount => List.replicate width true
  | .size => size
  | _ => []

/-- A linear stack-instruction bound for parsing the literal physical tape.
The successful run exposes the exact incident vector used by the word machine. -/
theorem parse_processorTape {d H w : ℕ} (program : UniversalMachine.Program) (n : ℕ)
    (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) (size : List Bool)
    (hfit : Fits program n d H w) :
    let s := prepared (ProcessorInput.tape program n v hdr inc) d (width d H w) size
    ∃ t ≤ 5*n+17, parse.Runs t s (result s (programPrefix program)
      (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)) := by
  let s := prepared (ProcessorInput.tape program n v hdr inc) d (width d H w) size
  let t := tableBits program
  let a := List.ofFn (RAMSerialization.wordBits d v)
  let h := List.ofFn hdr
  let c := List.ofFn inc
  let z := n - ((programPrefix program).length + (d+4+width d H w))
  have run := parse_runs s t a h c z (List.length_ofFn)
    (by simp only [s, prepared, ProcessorInput.tape, ProcessorInput.payload, programPrefix, t, a, h, c, z,
      List.append_assoc]) rfl rfl rfl rfl rfl rfl (by simp [s, prepared, a]) (by simp [s, prepared, c])
  refine ⟨_, ?_, run⟩
  have hpre : (programPrefix program).length = 2*t.length+1 := by
    simp [programPrefix, unary, t]; omega
  have hf : (programPrefix program).length + (d+4+width d H w) ≤ n := hfit
  dsimp only [a, h, c, z]
  simp only [List.length_ofFn]
  omega

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInputStartup.lean
section

/-!
# Sequencing input measurement, public parameters and field parsing

The raw input starts on one stack and all remaining stacks start empty. The
fixed length pass restores the input, the parameter pass computes the two
field widths, and the fixed parsing pass extracts the four data stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout UniversalMachine StackCompiler

variable {K : Type} [DecidableEq K]

/-- The input registers together with the parameter routine's scratch bank. -/
def withScratch (s : Stacks InputPort) : Stacks (InputPort ⊕ K) := Sum.elim s (fun _ => [])

/-- The complete physical tape has been measured and restored. -/
def measured (raw : List Bool) (n : ℕ) : Stacks (InputPort ⊕ K) :=
  withScratch (prepared raw 0 0 (List.replicate n true))

/-- Measure and restore the raw input, prepare its field widths with the supplied routine, and
parse the site fields. -/
def startup (parameters : FiniteRoutine (InputPort ⊕ K)) :=
  (((FiniteRoutine.ofRoutine lengthRoutine).onPorts Sum.inl).followedBy parameters).followedBy
    ((FiniteRoutine.ofRoutine parse).onPorts Sum.inl)

omit [DecidableEq K] in
private theorem length_start (raw : List Bool) :
    lengthRoutine.Runs (5*raw.length+2) (prepared raw 0 0 [])
      (prepared raw 0 0 (List.replicate raw.length true)) := by
  have h := lengthRoutine_runs (prepared raw 0 0 []) rfl
  change lengthRoutine.Runs (5*raw.length+2) _ (Function.update _ .size (List.replicate raw.length true ++ [])) at h
  rw [List.append_nil] at h
  have he : Function.update (prepared raw 0 0 []) .size (List.replicate raw.length true) =
      prepared raw 0 0 (List.replicate raw.length true) := by funext j; cases j <;> rfl
  exact he ▸ h

/-- The raw site tape is the only populated stack at entry. Once the public
parameter pass has run on its measured size, parsing incurs at most another
`5n+17` stack instructions. -/
theorem startup_runs (params : FiniteRoutine (InputPort ⊕ K)) {d H w : ℕ}
    (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (hf : Fits p n d H w) (t : ℕ)
    (hp : params.Runs t (measured (ProcessorInput.tape p n v hdr inc) n)
      (withScratch (prepared (ProcessorInput.tape p n v hdr inc) d (width d H w) []))) :
    let raw := ProcessorInput.tape p n v hdr inc
    let small := prepared raw d (width d H w) []
    ∃ steps ≤ t + 10*n+19, (startup params).Runs steps (labeledInput (.inl InputPort.input) raw)
      (withScratch (result small (programPrefix p)
        (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc))) := by
  let raw := ProcessorInput.tape p n v hdr inc
  let small := prepared raw d (width d H w) []
  have hlen : raw.length = n := ProcessorInput.length_tape p v hdr inc hf
  have hm := length_start raw
  rw [hlen] at hm
  have hmeasure : ((FiniteRoutine.ofRoutine lengthRoutine).onPorts Sum.inl).Runs (5*n+2)
      (labeledInput (.inl InputPort.input) raw) (measured (K := K) raw n) :=
    (FiniteRoutine.ofRoutine lengthRoutine).runs_onPorts_framed Sum.inl_injective hm
      (fun i => by cases i <;> rfl) (fun _ => rfl) (fun j hj => by
        cases j with
        | inl i => exact (hj i rfl).elim
        | inr _ => rfl)
  obtain ⟨z, hz, hparse⟩ := parse_processorTape p n v hdr inc [] hf
  let done := result small (programPrefix p) (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)
  have hread : ((FiniteRoutine.ofRoutine parse).onPorts Sum.inl).Runs z
      (withScratch (K := K) small) (withScratch done) :=
    (FiniteRoutine.ofRoutine parse).runs_onPorts_framed Sum.inl_injective hparse
      (fun _ => rfl) (fun _ => rfl) (fun j hj => by
        cases j with
        | inl i => exact (hj i rfl).elim
        | inr _ => rfl)
  exact ⟨_, by omega, (hmeasure.followedBy hp).followedBy hread⟩

end RAMTape.InputReader

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSuccessorDispatch.lean
section

/-!
# Dispatch on the two end conditions of a site

A fixed finite routine first scans the site's address, preserving its bits.
The two resulting flags select one of four finite continuations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open BurstRAM

variable {K : Type}

private abbrev Labels (body : Bool → Bool → FiniteRoutine K) :=
  State ⊕ (Σ flags : Bool × Bool, (body flags.1 flags.2).State)

/-- Scan the address for outgoing and incoming edges, restore it, then enter the continuation
selected by the two flags. -/
def dispatch (src tmp : K) (body : Bool → Bool → FiniteRoutine K) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := .inl (.read false false)
    code
      | .inl (.done outgoing incoming) =>
        .goto (some (.inr ⟨(outgoing, incoming), (body outgoing incoming).body.entry⟩))
      | .inl q => (code src tmp q).rename id (some ∘ Sum.inl)
      | .inr ⟨f, q⟩ => (body f.1 f.2).body.install (fun q ↦ .inr ⟨f, q⟩) none q
    } : Routine K (Labels body))

theorem dispatch_runs [DecidableEq K] {d : ℕ} (src tmp : K) (hne : src ≠ tmp)
    (body : Bool → Bool → FiniteRoutine K) (s : Stacks K) (v : Word d)
    (hv : s src = BurstRAM.wordBits v) (ht : s tmp = []) {n : ℕ} {out : Stacks K}
    (hb : (body (decide (v.val + 1 < 2 ^ d)) (decide (0 < v.val))).Runs n s out) :
    (dispatch src tmp body).Runs (4 * d + 3 + n) s out := by
  let r := (dispatch src tmp body).body
  let f := (decide (v.val + 1 < 2 ^ d), decide (0 < v.val))
  have he := (word_run src tmp hne s v hv ht).lift id Function.injective_id
    (fun q ↦ some (Sum.inl q)) s (target := r.standalone)
    (by intro q h; cases q <;> first | rfl | contradiction)
  have hframe : installStacks id s s = s := funext fun i ↦ installStacks_at Function.injective_id s s i
  rw [hframe] at he
  have hj : StackStep r.standalone (some (.inl (.done f.1 f.2))) s
      (some (.inr ⟨f, (body f.1 f.2).body.entry⟩)) s := .goto rfl
  have hrun := hb.link r (fun q ↦ .inr ⟨f, q⟩) none (fun _ ↦ rfl)
  rw [show 4 * d + 3 + n = (4 * d + 2) + (n + 1) by omega]
  exact he.trans (.cons hj hrun)

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInputParametersTriangle.lean
section

/-!
# Computing the triangular sorting-layer count on unary stacks

The outer counter starts at the source value. After each pop, its remaining
value is copied to the destination and one additional mark is pushed. This
adds the successive integers from the source value down to one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

open Function Routine

variable {K : Type*} [DecidableEq K]

private def triangleBody (counter dst tmp : K) :=
  (copyAdd counter dst tmp).followedBy (push dst true)

private def triangleLoop (counter dst tmp : K) :=
  popLoop counter (fun _ => true) (halt false) (triangleBody counter dst tmp)

/-- Add the number of unordered pairs from `d+1` elements to the destination,
where `d` is the number of unary marks on the source stack. -/
def triangleAdd (src dst counter tmp : K) :=
  (copyAdd src counter tmp).followedBy (triangleLoop counter dst tmp)

private theorem triangleBody_runs (counter dst tmp : K) (hcd : counter ≠ dst)
    (hct : counter ≠ tmp) (hdt : dst ≠ tmp) (s : State K) (ht : s tmp = 0) :
    (triangleBody counter dst tmp).Runs (5 * s counter + 3) (encode s)
      (encode (update s dst (s dst + s counter + 1))) := by
  have hc := copyAdd_runs counter dst tmp hcd hct hdt s ht
  have hp := increment (update s dst (s dst + s counter)) dst
  simpa [triangleBody] using hc.followedBy hp

private theorem choose_succ_two (d : ℕ) : (d + 1).choose 2 = d + d.choose 2 := by
  rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]

private theorem triangleLoop_runs (counter dst tmp : K) (hcd : counter ≠ dst)
    (hct : counter ≠ tmp) (hdt : dst ≠ tmp) (d : ℕ) (s : State K)
    (hd : s counter = d) (ht : s tmp = 0) :
    (triangleLoop counter dst tmp).Runs (1 + 4 * d + 5 * d.choose 2) (encode s)
      (encode (update (update s counter 0) dst (s dst + (d+1).choose 2))) := by
  induction d generalizing s with
  | zero =>
    have he := Runs.popLoop_empty counter (fun _ => true) (halt false) (triangleBody counter dst tmp)
      (s := encode s) (by simp [encode, hd])
    have hreset : update s counter 0 = s := hd ▸ update_eq_self counter s
    simpa [triangleLoop, hreset, update_eq_self] using he
  | succ d ih =>
    let popped := update s counter d
    let mid := update popped dst (s dst + d + 1)
    have hp : popped counter = d := update_self ..
    have hp' : popped dst = s dst := update_of_ne hcd.symm _ _
    have htmp : popped tmp = 0 := (update_of_ne hct.symm _ _).trans ht
    have hmid : mid counter = d := (update_of_ne hcd _ _).trans hp
    have hmidt : mid tmp = 0 := (update_of_ne hdt.symm _ _).trans htmp
    have hpop : update (encode s) counter (List.replicate d true) = encode popped :=
      encode_update s counter d
    have hb : (triangleBody counter dst tmp).Runs (5 * d + 3)
        (update (encode s) counter (List.replicate d true)) (encode mid) := by
      rw [hpop]
      simpa only [hp, hp', mid] using triangleBody_runs counter dst tmp hcd hct hdt popped htmp
    have hr := Runs.popLoop_true_continue counter (fun _ => true) (halt false)
      (triangleBody counter dst tmp) (by simp [encode, hd, List.replicate_succ]) rfl hb
      (ih mid hmid hmidt)
    have hstate : update (update mid counter 0) dst (mid dst + (d + 1).choose 2) =
        update (update s counter 0) dst (s dst + (d + 1 + 1).choose 2) := by
      funext i
      by_cases he : i = dst
      · subst i
        simp only [update_self, mid, choose_succ_two]
        omega
      · by_cases hc : i = counter
        · subst i; simp [update_of_ne hcd]
        · simp [mid, popped, update_of_ne hc, update_of_ne he]
    rw [hstate] at hr
    have hcost : 1 + (5 * d + 3) + (1 + 4 * d + 5 * d.choose 2) =
        1 + 4 * (d + 1) + 5 * (d + 1).choose 2 := by rw [choose_succ_two d]; omega
    simpa only [triangleLoop, hcost] using hr

/-- Exact deterministic tick count. The output updates only the destination. -/
theorem triangleAdd_runs (src dst counter tmp : K)
    (hsc : src ≠ counter) (hst : src ≠ tmp) (hdc : dst ≠ counter) (hdt : dst ≠ tmp)
    (hct : counter ≠ tmp) (s : State K) (hc : s counter = 0) (ht : s tmp = 0) :
    (triangleAdd src dst counter tmp).Runs (3 + 9 * s src + 5 * (s src).choose 2) (encode s)
      (encode (update s dst (s dst + (s src + 1).choose 2))) := by
  let copied := update s counter (s counter + s src)
  have ha := copyAdd_runs src counter tmp hsc hst hct s ht
  have hc' : copied counter = s src := by simp [copied, hc]
  have ht' : copied tmp = 0 := (update_of_ne hct.symm _ _).trans ht
  have hreset : update copied counter 0 = s := by
    rw [show copied = _ from rfl, update_idem, ← hc, update_eq_self]
  have hd' : copied dst = s dst := update_of_ne hdc _ _
  have hb := triangleLoop_runs counter dst tmp hdc.symm hct hdt (s src) copied hc' ht'
  rw [hreset, hd'] at hb
  have hcost : 5 * s src + 2 + (1 + 4 * s src + 5 * (s src).choose 2) =
      3 + 9 * s src + 5 * (s src).choose 2 := by omega
  simpa only [triangleAdd, hcost] using ha.followedBy hb

/-- A quadratic bound for the fixed routine, valid also on a zero source. -/
theorem triangleAdd_cost_le (d : ℕ) : 3 + 9 * d + 5 * d.choose 2 ≤ 20 * (d + 1) ^ 2 := by
  have h : d.choose 2 ≤ d * d := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  nlinarith

end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TallyPrograms.lean
section

/-!
# Composing the fixed tally programs for the input widths

A program packages its finite control, tally update, exact instruction count and scratch
precondition. Sequential composition checks the second precondition on the first output and
counts both runs. The transition code consists of the previously verified stack routines.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

/-- A finite-control routine on unary registers together with its register update, exact
instruction count, and a proof that it realizes both on ready inputs. -/
structure Program (K : Type) [DecidableEq K] where
  /-- The finite type of local control labels of the tally routine. -/
  Q : Type
  [finite : Fintype Q]
  /-- The executable stack routine implementing the tally register update. -/
  code : Routine K Q
  /-- The final natural-number register state specified for each initial tally state. -/
  eval : State K → State K
  /-- The exact number of stack instructions used by the tally routine on a ready input. -/
  work : State K → ℕ
  /-- The precondition on the initial tally registers under which the specified update and
  instruction count hold. -/
  ready : State K → Prop
  spec : ∀ s, ready s → code.Runs (work s) (encode s) (encode (eval s))

attribute [instance] Program.finite

namespace Program

variable {K : Type} [DecidableEq K]

/-- Link the two finite controls at the normal-return boundary. -/
@[simps eval work ready]
def seq (a b : Program K) : Program K where
  Q := a.Q ⊕ b.Q
  code := a.code.followedBy b.code
  eval s := b.eval (a.eval s)
  work s := a.work s + b.work (a.eval s)
  ready s := a.ready s ∧ b.ready (a.eval s)
  spec s h := (a.spec s h.1).followedBy (b.spec _ h.2)

/-- Add a preserved source to the destination. -/
@[simps eval work ready]
def copy (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) : Program K where
  Q := _
  code := copyAdd src dst tmp
  eval s := Function.update s dst (s dst + s src)
  work s := 5 * s src + 2
  ready s := s tmp = 0
  spec s := copyAdd_runs src dst tmp hsd hst hdt s

/-- Add the product of the two preserved sources to the destination. -/
@[simps eval work ready]
def mul (lhs rhs dst outer tmp : K) (hd : [lhs, rhs, dst, outer, tmp].Nodup) : Program K where
  Q := _
  code := mulAdd lhs rhs dst outer tmp
  eval s := Function.update s dst (s dst + s lhs * s rhs)
  work s := s lhs * (5 * s rhs + 6) + 2
  ready s := s outer = 0 ∧ s tmp = 0
  spec s h := mulAdd_runs lhs rhs dst outer tmp hd s h.1 h.2

/-- Add the triangular number `1 + … + s src` to the destination. -/
@[simps eval work ready]
def triangle (src dst outer tmp : K) (hsc : src ≠ outer) (hst : src ≠ tmp)
    (hdc : dst ≠ outer) (hdt : dst ≠ tmp) (hct : outer ≠ tmp) : Program K where
  Q := _
  code := triangleAdd src dst outer tmp
  eval s := Function.update s dst (s dst + (s src + 1).choose 2)
  work s := 3 + 9 * s src + 5 * (s src).choose 2
  ready s := s outer = 0 ∧ s tmp = 0
  spec s h := triangleAdd_runs src dst outer tmp hsc hst hdc hdt hct s h.1 h.2

end Program
end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TallyConstantRoutines.lean
section

/-! # Fixed literal and clear instructions for unary parameters -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

variable {K : Type*} [DecidableEq K]

/-- The finite control itself specifies the literal number of marks to append. -/
def addConstant (k : K) (a : ℕ) : Routine K (Fin (a+1)) where
  entry := Fin.last a
  code i := if h : i.val = 0 then .goto none else
    .push k true (some ⟨i.val - 1, by have := i.isLt; omega⟩)

theorem addConstant_runs (k : K) (a : ℕ) (s : State K) :
    (addConstant k a).Runs (a+1) (encode s) (encode (Function.update s k (s k+a))) := by
  have aux (j : ℕ) (hj : j ≤ a) (u : State K) :
      StackRuns (addConstant k a).standalone (j+1) (some ⟨j, by omega⟩) (encode u)
        none (encode (Function.update u k (u k+j))) := by
    induction j generalizing u with
    | zero =>
      simp only [Nat.add_zero, Function.update_eq_self]
      exact .cons (.goto rfl) (.nil ..)
    | succ j ih =>
      let v := Function.update u k (u k+1)
      have later := ih (by omega) v
      have hstate : Function.update v k (v k+j) = Function.update u k (u k+(j+1)) := by
        simp only [v, Function.update_self, Function.update_idem]
        congr 1
        omega
      rw [hstate] at later
      have step : StackStep (addConstant k a).standalone (some ⟨j+1, by omega⟩)
          (encode u) (some ⟨j, by omega⟩) (encode v) := by
        rw [show encode v = Function.update (encode u) k (true :: encode u k) from by
          rw [← encode_update, List.replicate_succ]; rfl]
        exact .push (by simp [Routine.standalone, Routine.close, addConstant])
      exact .cons step later
  exact aux a le_rfl s

/-- Pop all marks, returning on the first empty pop. -/
abbrev clear (k : K) := Routine.popLoop k (fun _ => true) (Routine.ret : Routine K Unit) Routine.ret

theorem clear_runs (k : K) (s : State K) :
    (clear k).Runs (2*s k+1) (encode s) (encode (Function.update s k 0)) := by
  have h := drainRuns k Routine.ret (fun j => Function.update s k j) (fun _ => 1) (s k)
    (fun _ _ => by simp) (fun i _ => by
      simp only [Function.update_idem]
      exact Routine.runs_ret _)
  simpa [clear, Function.update_eq_self, Nat.mul_comm, Nat.add_comm] using h

end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/TallyConstants.lean
section

/-! # Constant writes and clearing for packaged tally programs -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally.Program

variable {K : Type} [DecidableEq K]

/-- Adds the fixed constant to one unary register in one push per mark followed by a return. -/
@[simps eval work ready]
def addConst (k : K) (a : ℕ) : Program K where
  Q := Fin (a+1)
  code := addConstant k a
  eval s := Function.update s k (s k+a)
  work _ := a+1
  ready _ := True
  spec s _ := addConstant_runs k a s

/-- Empties one unary register in twice its initial value plus one stack instructions. -/
@[simps eval work ready]
def clear (k : K) : Program K where
  Q := _
  code := Tally.clear k
  eval s := Function.update s k 0
  work s := 2*s k+1
  ready _ := True
  spec s _ := clear_runs k s

end RAMTape.Tally.Program

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInputParametersWidth.lean
section

/-! # Computing the incident-vector width on the validator's actual stacks

The address and bucket registers contain `d` and `H` in unary. The fixed program
forms `w = (d+10)^4`, counts the sorting layers, and writes the entire incident
width of equation (10.1). It returns both input registers and clears its scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputWidth

open Tally

/-- Unary counters for the address, bucket, incident width, and intermediate arithmetic in the
layout-width calculation. -/
inductive Port where
  | address | bucket | incident | base | duplicate | square | word | layers
  | blocks | payload | factor | outer | tmp
  deriving DecidableEq

noncomputable instance : Fintype Port := derive_fintype% Port

/-- Start width computation with address width and bucket size on their counters and zero
elsewhere. -/
def initial (d H : ℕ) : State Port
  | .address => d
  | .bucket => H
  | _ => 0

/-- Final width state containing the original address and bucket tallies and the complete
incident-vector width. -/
def result (d H : ℕ) : State Port :=
  Function.update (initial d H) .incident (RAMLayout.width d H ((d+10)^4))

/-- Two squarings of `d+10`. Each multiply reads disjoint input stacks. -/
def wordProgram : Program Port :=
  (Program.copy .address .base .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.addConst .base 10).seq <|
  (Program.copy .base .duplicate .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.mul .base .duplicate .square .outer .tmp (by decide)).seq <|
  (Program.clear .duplicate).seq <|
  (Program.copy .square .duplicate .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.mul .square .duplicate .word .outer .tmp (by decide)).seq <|
  Program.clear .duplicate

/-- Intermediate tallies for the address width plus ten, its square, and its fourth power,
which gives the word width. -/
def words (d H : ℕ) : State Port
  | .base => d+10
  | .square => (d+10)^2
  | .word => (d+10)^4
  | p => initial d H p

/-- Count `(d+1).choose 2` sorting layers and multiply by bucket and word widths. -/
def payloadProgram : Program Port :=
  (Program.triangle .address .layers .outer .tmp (by decide) (by decide) (by decide)
    (by decide) (by decide)).seq <|
  (Program.mul .bucket .layers .blocks .outer .tmp (by decide)).seq <|
  Program.mul .word .blocks .payload .outer .tmp (by decide)

/-- Intermediate counts for sorting layers, bucket slots across those layers, and their
word-width product. -/
def payloads (d H : ℕ) : State Port
  | .layers => (d+1).choose 2
  | .blocks => H*(d+1).choose 2
  | .payload => (d+10)^4*(H*(d+1).choose 2)
  | p => words d H p

/-- Add the successor-field width and the sorting-field width into the output register. -/
def countProgram : Program Port :=
  (Program.addConst .factor 16).seq <|
  (Program.mul .factor .word .incident .outer .tmp (by decide)).seq <|
  (Program.clear .factor).seq <|
  (Program.addConst .factor 40).seq <|
  (Program.mul .factor .payload .incident .outer .tmp (by decide)).seq <|
  Program.clear .factor

/-- State after writing the full incident width while the intermediate geometry tallies are
still present. -/
def counted (d H : ℕ) : State Port :=
  Function.update (payloads d H) .incident (RAMLayout.width d H ((d+10)^4))

/-- Erase the base, square, word, layers, blocks, and payload counters after storing the
incident width. -/
def cleanup : Program Port :=
  (Program.clear .base).seq <| (Program.clear .square).seq <| (Program.clear .word).seq <|
    (Program.clear .layers).seq <| (Program.clear .blocks).seq <| Program.clear .payload

/-- A single fixed finite control, independent of `d` and `H`. -/
def program : Program Port := wordProgram.seq (payloadProgram.seq (countProgram.seq cleanup))

private theorem eval_wordProgram (d H : ℕ) : wordProgram.eval (initial d H) = words d H := by
  funext p
  cases p <;> simp (config := { decide := true }) [wordProgram, initial, words] <;> ring

private theorem eval_payloadProgram (d H : ℕ) : payloadProgram.eval (words d H) = payloads d H := by
  funext p
  cases p <;> simp (config := { decide := true }) [payloadProgram, words, initial, payloads]

private theorem eval_countProgram (d H : ℕ) : countProgram.eval (payloads d H) = counted d H := by
  funext p
  cases p <;> simp (config := { decide := true }) [countProgram, counted, payloads, words, initial,
    RAMLayout.width_eq]
  ring

private theorem eval_cleanup (d H : ℕ) : cleanup.eval (counted d H) = result d H := by
  funext p
  cases p <;> simp (config := { decide := true }) [cleanup, result, counted, payloads, words, initial]

theorem eval_program (d H : ℕ) : program.eval (initial d H) = result d H := by
  change cleanup.eval (countProgram.eval (payloadProgram.eval (wordProgram.eval (initial d H)))) = _
  rw [eval_wordProgram, eval_payloadProgram, eval_countProgram, eval_cleanup]

theorem ready_program (d H : ℕ) : program.ready (initial d H) := by
  simp only [program, Program.seq_ready, eval_wordProgram, eval_payloadProgram, eval_countProgram]
  simp (config := { decide := true }) [wordProgram, payloadProgram, countProgram, cleanup,
    initial, words, payloads]

/-- The subroutines' exact instruction counts add across the four stages. -/
theorem work_program (d H : ℕ) : program.work (initial d H) =
    wordProgram.work (initial d H) + (payloadProgram.work (words d H) +
      (countProgram.work (payloads d H) + cleanup.work (counted d H))) := by
  simp only [program, Program.seq_work, eval_wordProgram, eval_payloadProgram, eval_countProgram]

theorem runs (d H : ℕ) : program.code.Runs (program.work (initial d H))
    (encode (initial d H)) (encode (result d H)) :=
  eval_program d H ▸ program.spec (initial d H) (ready_program d H)

end RAMTape.InputWidth

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInputParametersWidthCost.lean
section

/-!
# Cost of computing the incident width

The exact instruction count includes every copy, multiplication and scratch clear. The
largest term is proportional to the payload `(d+10)^4 * H * (d+1).choose 2`, which gives
a degree-seven bound in the combined address and bucket sizes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputWidth

open Tally

/-- Total instruction count of the four stages, grouped by the intermediate register values. -/
theorem work_eq (d H : ℕ) :
    program.work (initial d H) =
      548 + 14*d + 15*(d+10) + 20*(d+10)^2 + 93*(d+10)^4 + 5*d.choose 2 +
        7*(H*(d+1).choose 2) + 6*H + 207*((d+10)^4*(H*(d+1).choose 2)) + 2*(d+1).choose 2 := by
  rw [work_program]
  simp (config := { decide := true }) [wordProgram, payloadProgram, countProgram, cleanup,
    words, initial, payloads, counted]
  ring

private theorem choose_two_le_square (n : ℕ) : n.choose 2 ≤ n^2 := by
  rw [Nat.choose_two_right, pow_two]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem work_le_seventh (d H : ℕ) : program.work (initial d H) ≤ 917*(d+H+11)^7 := by
  let B := d + H + 11
  have hB : 0 < B := by dsimp [B]; omega
  have mono {i j : ℕ} (h : i ≤ j) : B^i ≤ B^j := Nat.pow_le_pow_right hB h
  have ht : d + 10 ≤ B := by dsimp [B]; omega
  have hh : H ≤ B := by dsimp [B]; omega
  have hs : (d+10)^2 ≤ B^2 := Nat.pow_le_pow_left ht _
  have hw : (d+10)^4 ≤ B^4 := Nat.pow_le_pow_left ht _
  have hL : (d+1).choose 2 ≤ B^2 :=
    (choose_two_le_square _).trans (Nat.pow_le_pow_left (by omega) _)
  have hJ : d.choose 2 ≤ B^2 :=
    (choose_two_le_square _).trans (Nat.pow_le_pow_left (by omega) _)
  have hblocks : H * (d+1).choose 2 ≤ B^3 := by
    calc
      _ ≤ B * B^2 := Nat.mul_le_mul hh hL
      _ = B^3 := by ring
  have hpayload : (d+10)^4 * (H*(d+1).choose 2) ≤ B^7 := by
    calc
      _ ≤ B^4 * B^3 := Nat.mul_le_mul hw hblocks
      _ = B^7 := by ring
  have h1 : 1 ≤ B^7 := (by simpa using mono (by decide : 0 ≤ 7))
  have h2 : B ≤ B^7 := by simpa using mono (by decide : 1 ≤ 7)
  have h3 := mono (by decide : 2 ≤ 7)
  have h4 := mono (by decide : 3 ≤ 7)
  have h5 := mono (by decide : 4 ≤ 7)
  rw [work_eq]
  change _ ≤ 917 * B^7
  omega

/-- Bound used by the fixed live-validator clock. -/
theorem work_le (d H : ℕ) : program.work (initial d H) ≤ 10^12 * (d+H+11)^12 :=
  (work_le_seventh d H).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))

end RAMTape.InputWidth

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSiteSizes.lean
section

/-!
# Preparing the word width and sorting block length after parsing

The validator retains the public address count `d` and bucket size `H`. The
following fixed pass gives the successor reader its word width and the sorter
its block length. The input and the two output counts occupy distinct stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputWidth

open Tally

private def blockProgram : Program Port :=
  let add := Program.copy Port.bucket Port.blocks Port.tmp (by decide) (by decide) (by decide)
  add.seq <| add.seq <| add.seq <| add.seq <| (Program.clear .base).seq (Program.clear .square)

/-- Write the word width and the number of five-word sorting slots. -/
def siteSizeProgram : Program Port := wordProgram.seq blockProgram

/-- Prepared site-size tallies with word width `(d + 10)^4` and sorting block length `4*H`. -/
def siteSizes (d H : ℕ) : State Port
  | .word => (d+10)^4
  | .blocks => 4*H
  | p => initial d H p

theorem siteSizes_runs (d H : ℕ) : siteSizeProgram.code.Runs (siteSizeProgram.work (initial d H))
    (encode (initial d H)) (encode (siteSizes d H)) := by
  have he : siteSizeProgram.eval (initial d H) = siteSizes d H := by
    funext p
    cases p <;> simp (config := { decide := true }) [siteSizeProgram, blockProgram, wordProgram,
      initial, siteSizes] <;> ring
  apply he ▸ siteSizeProgram.spec (initial d H)
  simp (config := { decide := true }) [siteSizeProgram, blockProgram, wordProgram, initial]

theorem siteSizes_work_le (d H : ℕ) :
    siteSizeProgram.work (initial d H) ≤ 1000*(d+H+11)^7 := by
  have h₁ : wordProgram.work (initial d H) ≤ 917*(d+H+11)^7 := by
    exact (show _ ≤ program.work (initial d H) by rw [work_program]; omega).trans (work_le_seventh d H)
  have he : siteSizeProgram.work (initial d H) =
      wordProgram.work (initial d H) + (20*H + 10 + 2*(d+10) + 2*(d+10)^2) := by
    simp only [siteSizeProgram, Program.seq_work, Nat.add_left_cancel_iff]
    simp (config := { decide := true }) [blockProgram, wordProgram, initial]
    ring
  rw [he]
  let B := d+H+11
  have hpos : 0 < B := by dsimp [B]; omega
  have hsmall : d+10 ≤ B := by dsimp [B]; omega
  have hH : H ≤ B := by dsimp [B]; omega
  have hB : B ≤ B^7 := by simpa using Nat.pow_le_pow_right hpos (by decide : 1 ≤ 7)
  have hs : (d+10)^2 ≤ B^7 :=
    (Nat.pow_le_pow_left hsmall _).trans (Nat.pow_le_pow_right hpos (by decide))
  change wordProgram.work (initial d H) ≤ 917*B^7 at h₁
  change _ ≤ 1000*B^7
  omega

end RAMTape.InputWidth

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeSiteFuel.lean
section

/-! # Preparing the private fuel and choice bound on a finite stack machine

At input length `n` each call uses at most `n^u` private instructions. The
site uses a unary stack for this bound, one for its `2H-1` call credits and one
for the maximum `2H*(n^u+w)` bits in the canonical choice string. The fixed
parameter `u` affects only the finite control.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteFuel

open Tally

/-- Unary tallies for input length, bucket size, word width, instruction fuel, call credits,
choice bits, and arithmetic scratch. -/
inductive Port where
  | length | bucket | word | fuel | credit | choice | acc | sum | outer | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- Initial allowance-computation state containing only the input length, bucket capacity, and
word width. -/
def initial (n H w : ℕ) : State Port
  | .length => n
  | .bucket => H
  | .word => w
  | _ => 0

/-- Intermediate state with the input length raised to the fixed exponent on the fuel counter. -/
def powered (n H w u : ℕ) : State Port :=
  Function.update (initial n H w) .fuel (n^u)

/-- State with fuel `n^u`, call credits `2*H - 1`, and choice-string bound `2*H*(n^u + w)` in
unary. -/
def result (n H w u : ℕ) : State Port :=
  Function.update (Function.update (powered n H w u) .credit (2*H-1)) .choice (2*H*(n^u+w))

private def round : Program Port :=
  (Program.mul .fuel .length .acc .outer .tmp (by decide)).seq <|
  (Program.clear .fuel).seq <|
  (Program.copy .acc .fuel .tmp (by decide) (by decide) (by decide)).seq <|
  Program.clear .acc

/-- Unary program computing the fixed power of the input length by starting with one and
multiplying in each round. -/
def power : ℕ → Program Port
  | 0 => Program.addConst .fuel 1
  | u+1 => (power u).seq round

private theorem round_eval (n H w u : ℕ) : round.eval (powered n H w u) = powered n H w (u+1) := by
  funext i
  cases i <;> simp (config := { decide := true }) [round, powered, initial, pow_succ]

theorem power_eval (n H w u : ℕ) : (power u).eval (initial n H w) = powered n H w u := by
  induction u with
  | zero => funext i; cases i <;> simp (config := { decide := true }) [power, powered, initial]
  | succ u ih => change round.eval ((power u).eval _) = _; rw [ih, round_eval]

private theorem power_ready (n H w u : ℕ) : (power u).ready (initial n H w) := by
  induction u with
  | zero => trivial
  | succ u ih =>
    simp only [power, Program.seq_ready, ih, true_and, power_eval]
    simp (config := { decide := true }) [round, powered, initial]

private theorem round_work (n H w u : ℕ) :
    round.work (powered n H w u) = 12*n^u*n + 8*n^u + 6 := by
  simp (config := { decide := true }) [round, powered, initial]
  ring

theorem power_work_le (n H w u : ℕ) :
    (power u).work (initial n H w) ≤ (26*u+2)*(n+1)^u := by
  induction u with
  | zero => simp [power]
  | succ u ih =>
    rw [power, Program.seq_work, power_eval, round_work]
    have hpow : n^u ≤ (n+1)^u := Nat.pow_le_pow_left (Nat.le_succ n) u
    have hstep : (n+1)^u ≤ (n+1)^(u+1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ u)
    have hmul : n^u*n ≤ (n+1)^(u+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hpow (Nat.le_succ n)
    have h₁ : 1 ≤ (n+1)^(u+1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hprev := ih.trans (Nat.mul_le_mul_left _ hstep)
    have hfu := hpow.trans hstep
    rw [Nat.mul_succ, show 26*u+26+2 = (26*u+2)+26 by omega, Nat.add_mul]
    rw [Nat.mul_assoc 12]
    omega

private def decrement (src : Port) : Program Port where
  Q := _
  code := Routine.popCase src Routine.ret Routine.ret Routine.ret
  eval s := Function.update s src (s src - 1)
  work _ := 2
  ready _ := True
  spec s _ := by
    cases h : s src with
    | zero =>
      have hs := Routine.runs_popCase_empty src Routine.ret Routine.ret Routine.ret
        (s := encode s) (by simp [encode, h]) (Routine.runs_ret _)
      have he : Function.update s src (s src-1) = s := by
        rw [show s src-1 = s src by omega, Function.update_eq_self]
      rw [h] at he
      rw [he]
      exact hs
    | succ k =>
      have hs := Routine.runs_popCase_true src Routine.ret Routine.ret Routine.ret
        (s := encode s) (tail := List.replicate k true) (by simp [encode, h, List.replicate_succ])
        (Routine.runs_ret _)
      simpa only [h, Nat.add_sub_cancel, encode_update] using hs

private def bounds : Program Port :=
  let addBucket := Program.copy Port.bucket Port.credit Port.tmp (by decide) (by decide) (by decide)
  addBucket.seq <| addBucket.seq <|
  (Program.copy .fuel .sum .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.copy .word .sum .tmp (by decide) (by decide) (by decide)).seq <|
  (Program.mul .credit .sum .choice .outer .tmp (by decide)).seq <|
  (decrement .credit).seq <| Program.clear .sum

/-- Compute private instruction fuel and use it to prepare the call-credit and choice-string
tallies. -/
def program (u : ℕ) : Program Port := (power u).seq bounds

theorem eval_program (n H w u : ℕ) : (program u).eval (initial n H w) = result n H w u := by
  change bounds.eval ((power u).eval (initial n H w)) = _
  rw [power_eval]
  funext i
  cases i <;> simp (config := { decide := true }) [result, bounds, powered, initial, decrement, two_mul]

theorem runs (n H w u : ℕ) : (program u).code.Runs ((program u).work (initial n H w))
    (encode (initial n H w)) (encode (result n H w u)) := by
  apply eval_program n H w u ▸ (program u).spec _
  simp only [program, Program.seq_ready, power_ready, true_and, power_eval]
  simp (config := { decide := true }) [bounds, powered, initial, decrement]

theorem bounds_work (n H w u : ℕ) :
    (program u).work (initial n H w) = (power u).work (initial n H w) +
      (22*H + 7*n^u + 7*w + 10*H*(n^u+w) + 13) := by
  simp only [program, Program.seq_work, power_eval, Nat.add_left_cancel_iff]
  simp (config := { decide := true }) [bounds, powered, initial, decrement]
  ring

/-- Under the live transcript bounds, constructing all three tallies takes
a fixed polynomial number of stack instructions. -/
theorem work_le (n H w u : ℕ) (hu : 1 ≤ u) (hH : H ≤ 2*n) (hw : w ≤ n) :
    (program u).work (initial n H w) ≤ (26*u+113)*(n+1)^(u+1) := by
  let B := (n+1)^(u+1)
  have one : 1 ≤ B := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : n+1 ≤ (n+1)^u := Nat.le_self_pow (by omega) _
  have hp : (n+1)^u ≤ B := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ u)
  have hn : n ≤ (n+1)^u := (Nat.le_succ n).trans hbase
  have hf : n^u ≤ (n+1)^u := Nat.pow_le_pow_left (Nat.le_succ n) u
  have hmul : H*(n^u+w) ≤ 4*B := by
    calc
      _ ≤ (2*(n+1)) * (2*(n+1)^u) := Nat.mul_le_mul (hH.trans (by omega)) (by omega)
      _ = _ := by dsimp [B]; rw [pow_succ]; ring
  have hpower := (power_work_le n H w u).trans (Nat.mul_le_mul_left _ hp)
  rw [bounds_work, show 26*u+113 = (26*u+2)+111 by omega, Nat.add_mul]
  change _ ≤ (26*u+2)*B + 111*B
  rw [Nat.mul_assoc 10 H]
  omega

end RAMTape.SiteFuel

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/Circuits.lean
section

/-! # Exact arithmetic circuits and projections

Gates are listed in topological order. Each operand may use any earlier gate, a variable,
or any scalar in the coefficient ring. Only binary operations count toward the size.
The designated output is evaluated in the ring of formal multivariate polynomials.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- A binary addition, subtraction, or multiplication gate in an exact arithmetic circuit. -/
inductive BinOp where
  | add | sub | mul

/-- Interpret a gate's operation on its two ordered inputs in the target ring. -/
def BinOp.apply {A : Type*} [Ring A] : BinOp → A → A → A
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- A reference available after exactly `n` gates have been computed. -/
inductive Ref (R σ : Type*) (n : ℕ) where
  | var : σ → Ref R σ n
  | const : R → Ref R σ n
  | gate : Fin n → Ref R σ n

/-- A topologically ordered list of arithmetic gates. The index counts the gates already
available to subsequent operands. -/
inductive Program (R σ : Type*) : ℕ → Type _ where
  | nil : Program R σ 0
  | snoc {n : ℕ} (prev : Program R σ n) (op : BinOp) (a b : Ref R σ n) : Program R σ (n+1)

/-- An arithmetic program with one designated output. Its size index counts binary operations. -/
structure Circuit (R σ : Type*) (n : ℕ) where
  /-- The sequence of binary gates available to the output reference. -/
  program : Program R σ n
  /-- The input variable, ring constant, or previously computed gate selected as the output. -/
  output : Ref R σ n

variable {R S σ τ A B : Type*} {n : ℕ}

/-- Resolve an operand using the supplied interpretation of constants, inputs, and earlier gate
values. -/
def Ref.read (scalar : R → A) (input : σ → A) (wires : Fin n → A) : Ref R σ n → A
  | .const r => scalar r
  | .var i => input i
  | .gate i => wires i

/-- Evaluate the gates in topological order and return the value at every gate index. -/
def Program.run [Ring A] (scalar : R → A) (input : σ → A) :
    {n : ℕ} → Program R σ n → Fin n → A
  | _, .nil => Fin.elim0
  | _, .snoc p op a b =>
    let wires := p.run scalar input
    Fin.lastCases (op.apply (a.read scalar input wires) (b.read scalar input wires)) wires

/-- Read the designated output after evaluating the circuit with the supplied scalar and
variable assignments. -/
def Circuit.eval [Ring A] (c : Circuit R σ n) (scalar : R → A) (input : σ → A) : A :=
  c.output.read scalar input (c.program.run scalar input)

/-- The formal polynomial computed when each input is its corresponding indeterminate and each
scalar is a constant polynomial. -/
noncomputable def Circuit.polynomial [CommRing R] (c : Circuit R σ n) : MvPolynomial σ R :=
  c.eval MvPolynomial.C MvPolynomial.X

/-- Substitutions allowed in a projection. A variable may become a variable or a scalar. -/
abbrev Projection (R σ τ : Type*) := σ → τ ⊕ R

/-- Apply a projection to a variable operand and the supplied scalar map to a constant operand.
A gate reference keeps its index. -/
def Ref.subst (φ : Projection S σ τ) (f : R → S) : Ref R σ n → Ref S τ n
  | .var i => (φ i).elim Ref.var Ref.const
  | .const r => .const (f r)
  | .gate i => .gate i

/-- Project the variable operands and map the constants of every gate in the program. -/
def Program.subst (φ : Projection S σ τ) (f : R → S) :
    {n : ℕ} → Program R σ n → Program S τ n
  | _, .nil => .nil
  | _, .snoc p op a b => .snoc (p.subst φ f) op (a.subst φ f) (b.subst φ f)

/-- Apply the same variable projection and scalar map to the program and its designated output
reference. -/
def Circuit.subst (c : Circuit R σ n) (φ : Projection S σ τ) (f : R → S) : Circuit S τ n :=
  ⟨c.program.subst φ f, c.output.subst φ f⟩

/-- Specialize each scalar operand along the given map while retaining the circuit's input
variables. -/
def Circuit.mapConstants (c : Circuit R σ n) (f : R → S) : Circuit S σ n :=
  c.subst Sum.inl f

private theorem Ref.read_subst (φ : Projection S σ τ) (f : R → S)
    (s : S → A) (x : τ → A) (w : Fin n → A) (r : Ref R σ n) :
    (r.subst φ f).read s x w = r.read (s ∘ f) (fun i => (φ i).elim x s) w := by
  cases r with
  | var i => cases h : φ i <;> simp [Ref.subst, Ref.read, h]
  | const | gate => rfl

private theorem Program.run_subst [Ring A] (φ : Projection S σ τ) (f : R → S)
    (s : S → A) (x : τ → A) (p : Program R σ n) :
    (p.subst φ f).run s x = p.run (s ∘ f) (fun i => (φ i).elim x s) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, Program.run, ih, Ref.read_subst]

theorem Circuit.eval_subst [Ring A] (c : Circuit R σ n) (φ : Projection S σ τ)
    (f : R → S) (s : S → A) (x : τ → A) :
    (c.subst φ f).eval s x = c.eval (s ∘ f) (fun i => (φ i).elim x s) := by
  simp only [Circuit.eval, Circuit.subst, Program.run_subst, Ref.read_subst]

private theorem Ref.read_hom [Ring A] [Ring B] (h : A →+* B) (s : R → A) (x : σ → A)
    (w : Fin n → A) (r : Ref R σ n) :
    h (r.read s x w) = r.read (h ∘ s) (h ∘ x) (h ∘ w) := by cases r <;> rfl

private theorem Program.run_hom [Ring A] [Ring B] (h : A →+* B) (s : R → A) (x : σ → A)
    (p : Program R σ n) : h ∘ p.run s x = p.run (h ∘ s) (h ∘ x) := by
  induction p with
  | nil => funext j; exact j.elim0
  | snoc p op a b ih =>
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Function.comp_apply, Program.run, Fin.lastCases_last]
      cases op <;> simp [BinOp.apply, Ref.read_hom, ih]
    · simpa [Program.run, Function.comp_def] using congrFun ih i

theorem Circuit.eval_hom [Ring A] [Ring B] (c : Circuit R σ n) (h : A →+* B)
    (s : R → A) (x : σ → A) : h (c.eval s x) = c.eval (h ∘ s) (h ∘ x) := by
  simp only [Circuit.eval, Ref.read_hom, Program.run_hom]

/-- Scalar specialization preserves every binary gate of the circuit. -/
theorem Circuit.map_polynomial [CommRing R] [CommRing S] (c : Circuit R σ n) (f : R →+* S) :
    (c.mapConstants f).polynomial = MvPolynomial.map f c.polynomial := by
  rw [Circuit.mapConstants, Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial,
    Circuit.eval_hom]
  congr 1 <;> funext i <;> simp

/-- The coefficient-preserving polynomial semiring homomorphism substituting each source
variable by its prescribed target variable or scalar. -/
noncomputable def Projection.hom [CommSemiring R] (φ : Projection R σ τ) :
    MvPolynomial σ R →+* MvPolynomial τ R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => (φ i).elim MvPolynomial.X MvPolynomial.C)

/-- Projecting a formal polynomial computed with `n` gates gives an `n`-gate circuit. -/
theorem Circuit.project_polynomial [CommRing R] (c : Circuit R σ n) (φ : Projection R σ τ) :
    (c.subst φ id).polynomial = φ.hom c.polynomial := by
  rw [Circuit.polynomial, Circuit.eval_subst, Circuit.polynomial, Circuit.eval_hom]
  congr 1 <;> funext i <;> simp [Projection.hom]

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CircuitComposition.lean
section

/-! # Composition of exact arithmetic circuits

Concatenating two topologically ordered programs preserves their internal wires. A final
binary gate then computes the chosen operation on the two designated outputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ A : Type*} {n m : ℕ}

/-- Renumber the gate references while preserving scalar and variable inputs. -/
def Ref.reindex (f : Fin n → Fin m) : Ref R σ n → Ref R σ m
  | .var x => .var x
  | .const r => .const r
  | .gate i => .gate (f i)

private theorem Ref.read_reindex (f : Fin n → Fin m) (s : R → A) (x : σ → A)
    (w : Fin m → A) (r : Ref R σ n) :
    (r.reindex f).read s x w = r.read s x (w ∘ f) := by cases r <;> rfl

/-- Append the gates of the second program after those of the first program. -/
def Program.append (p : Program R σ n) : {m : ℕ} → Program R σ m → Program R σ (n + m)
  | _, .nil => p
  | _, .snoc q op a b =>
    .snoc (p.append q) op (a.reindex (Fin.natAdd n)) (b.reindex (Fin.natAdd n))

private theorem Program.run_append_left [Ring A] (s : R → A) (x : σ → A)
    (p : Program R σ n) (q : Program R σ m) :
    (p.append q).run s x ∘ Fin.castAdd m = p.run s x := by
  funext i
  induction q with
  | nil => rfl
  | snoc q op a b ih =>
    simp only [Function.comp_apply, Program.append, Program.run, ← Fin.castSucc_castAdd,
      Fin.lastCases_castSucc]
    exact ih

private theorem Program.run_append_right [Ring A] (s : R → A) (x : σ → A)
    (p : Program R σ n) (q : Program R σ m) :
    (p.append q).run s x ∘ Fin.natAdd n = q.run s x := by
  induction q with
  | nil => funext i; exact i.elim0
  | snoc q op a b ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Program.append, Program.run, Fin.natAdd_last,
        Fin.lastCases_last, Ref.read_reindex, ih]
      exact Fin.lastCases_last
    · simpa only [Function.comp_apply, Program.append, Program.run, Fin.natAdd_castSucc,
        Fin.lastCases_castSucc] using congrFun ih j

/-- Combine the outputs of two circuits using one additional binary gate. -/
def Circuit.combine (op : BinOp) (c : Circuit R σ n) (d : Circuit R σ m) :
    Circuit R σ (n + m + 1) where
  program := .snoc (c.program.append d.program) op
    (c.output.reindex (Fin.castAdd m)) (d.output.reindex (Fin.natAdd n))
  output := .gate (Fin.last (n + m))

theorem Circuit.eval_combine [Ring A] (op : BinOp) (c : Circuit R σ n)
    (d : Circuit R σ m) (s : R → A) (x : σ → A) :
    (Circuit.combine op c d).eval s x = op.apply (c.eval s x) (d.eval s x) := by
  change Program.run s x (.snoc (c.program.append d.program) op _ _) (Fin.last _) = _
  simp only [Program.run, Fin.lastCases_last, Ref.read_reindex, Program.run_append_left,
    Program.run_append_right, Circuit.eval]

theorem Circuit.polynomial_combine [CommRing R] (op : BinOp) (c : Circuit R σ n)
    (d : Circuit R σ m) :
    (Circuit.combine op c d).polynomial = op.apply c.polynomial d.polynomial :=
  Circuit.eval_combine op c d MvPolynomial.C MvPolynomial.X

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CircuitDescent.lean
section

/-!
# Descent without changing the circuit topology

A circuit for a polynomial defined over a base field `k` can replace every scalar
label with a new value in an algebraically closed extension of `k`. This applies
when the original labels belong to an arbitrary extension of `k`. Binary gate
types, wiring, reuse, the designated output and the gate count all persist.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S T σ : Type*} {n : ℕ}

private def Ref.scalarLabels : Ref R σ n → List R
  | .const c => [c]
  | .var _ | .gate _ => []

private def Program.scalarLabels : {n : ℕ} → Program R σ n → List R
  | _, .nil => []
  | _, .snoc p _ a b => p.scalarLabels ++ a.scalarLabels ++ b.scalarLabels

/-- All scalar occurrences in a circuit, including an output that is a scalar. -/
def Circuit.scalarLabels (c : Circuit R σ n) : List R :=
  c.program.scalarLabels ++ c.output.scalarLabels

private theorem Ref.subst_inl_comp (r : Ref R σ n) (f : R → S) (g : S → T) :
    (r.subst Sum.inl f).subst Sum.inl g = r.subst Sum.inl (g ∘ f) := by cases r <;> rfl

private theorem Program.subst_inl_comp (p : Program R σ n) (f : R → S) (g : S → T) :
    (p.subst Sum.inl f).subst Sum.inl g = p.subst Sum.inl (g ∘ f) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp only [Program.subst, ih, Ref.subst_inl_comp]

theorem Circuit.mapConstants_comp (c : Circuit R σ n) (f : R → S) (g : S → T) :
    (c.mapConstants f).mapConstants g = c.mapConstants (g ∘ f) := by
  simp only [Circuit.mapConstants, Circuit.subst, Ref.subst_inl_comp, Program.subst_inl_comp]

private theorem Ref.subst_inl_self (r : Ref R σ n) (f : R → R)
    (hf : ∀ x ∈ r.scalarLabels, f x = x) : r.subst Sum.inl f = r := by
  cases r with
  | const x => simp [Ref.subst, hf x (by simp [Ref.scalarLabels])]
  | var | gate => rfl

private theorem Program.subst_inl_self (p : Program R σ n) (f : R → R)
    (hf : ∀ x ∈ p.scalarLabels, f x = x) : p.subst Sum.inl f = p := by
  induction p with
  | nil => rfl
  | snoc p op a b ih =>
    rw [Program.subst, ih (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      a.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx])),
      b.subst_inl_self f (fun x hx ↦ hf x (by simp [Program.scalarLabels, hx]))]

theorem Circuit.mapConstants_self (c : Circuit R σ n) (f : R → R)
    (hf : ∀ x ∈ c.scalarLabels, f x = x) : c.mapConstants f = c := by
  simp only [Circuit.mapConstants, Circuit.subst,
    c.program.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx])),
    c.output.subst_inl_self f (fun x hx ↦ hf x (by simp [Circuit.scalarLabels, hx]))]

/-- Descent of an exact circuit by changing only its scalar labels. The formal target
polynomial is interpreted in the two fields by their respective algebra maps. -/
theorem Circuit.exists_scalar_relabeling {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [IsAlgClosed K] (c : Circuit F σ n) (p : MvPolynomial σ k)
    (hc : c.polynomial = map (algebraMap k F) p) :
    ∃ relabel : F → K, (c.mapConstants relabel).polynomial = map (algebraMap k K) p := by
  classical
  let labels := c.scalarLabels.toFinset
  let param (v : F) : MvPolynomial (↥labels) k :=
    if h : v ∈ labels then X ⟨v, h⟩ else 0
  let generic := c.mapConstants param
  let values : (↥labels) → F := Subtype.val
  have recover : generic.mapConstants (aeval values).toRingHom = c := by
    rw [Circuit.mapConstants_comp]
    apply Circuit.mapConstants_self
    intro v hv
    have hv' : v ∈ labels := List.mem_toFinset.mpr hv
    simp [param, values, hv']
  have hs : map (aeval values).toRingHom generic.polynomial = map (algebraMap k F) p := by
    rw [← Circuit.map_polynomial, recover, hc]
  obtain ⟨b, hb⟩ := formalOutput_descent (K := K) generic.polynomial p values hs
  exact ⟨(aeval b).toRingHom ∘ param, by
    rw [← Circuit.mapConstants_comp, Circuit.map_polynomial]
    exact hb⟩

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ProjectionDegree.lean
section

/-! # Total degree under variable-or-scalar projections -/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- A p-projection preserves the total-degree upper bound, even when it identifies
variables or specializes them to arbitrary constants. -/
theorem Projection.totalDegree_hom_le {R σ τ : Type*} [CommSemiring R]
    (φ : Projection R σ τ) (p : MvPolynomial σ R) : (φ.hom p).totalDegree ≤ p.totalDegree := by
  classical
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim (φ.hom p) 0, totalDegree_zero]
    exact Nat.zero_le _
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [Projection.hom, eval₂Hom_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd m.support _).trans (le_trans ?_ (le_totalDegree hm))
  apply Finset.sum_le_sum
  intro i hi
  cases hφ : φ i with
  | inl j => simp [hφ]
  | inr r =>
    simp only [hφ, Sum.elim_inr]
    change (C r ^ m i : MvPolynomial τ R).totalDegree ≤ m i
    rw [← map_pow, totalDegree_C]
    exact Nat.zero_le _

end VPVNP
end Computability
end OAI

end
