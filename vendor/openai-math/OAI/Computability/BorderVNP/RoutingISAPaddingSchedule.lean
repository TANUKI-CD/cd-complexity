-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedScanSpec
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.FiniteEvaluatorHistories
import OAI.Computability.BorderVNP.CellLiteralLoops
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.GeometryAdvicePrepare

-- OAI/Computability/BorderVNP/TeamPrivateClock.lean
section

/-! # The processor clock for compiled private tape calls

Each private call starts from the bits of its actual read words. Its loader, native steps,
and final cleanup together cost a fixed multiple of the private time bound. Summing these
costs over the calls of one processor and adding the local record operations gives the
elementary time used by the two-tape compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateClock

open Filter TeamPrivateTape
open VPVNP.BurstRAM (Word)

variable {Q Γ : Type} {m g w n k : ℕ}

/-- One native path on the fixed-width words read by the team RAM. The table and its
entry may vary between calls on the same processor. -/
structure Path (Q Γ : Type) (m g w : ℕ) where
  /-- Native alphabet and its fixed bit-plane width. -/
  alphabet : Alphabet Γ g
  /-- Native symbol for each supplied binary digit. -/
  digit : Bool → Γ
  /-- Tape receiving the word interval. -/
  inputTape : Fin m
  /-- The private machine selected at this call. -/
  table : TapeTable Q Γ m
  /-- Entry state of the native call. -/
  start : Q
  /-- Words read from the burst interval in increasing address order. -/
  words : List (Word w)
  /-- Number of continuing native transitions on this path. -/
  time : ℕ
  /-- Choices taken at native nondeterministic branches. -/
  choices : List Bool
  /-- Signed terminal result. -/
  sign : Option Bool
  /-- The occupied tape cells at return, before cleanup. -/
  finalTapes : Fin (m*g) → Track
  /-- The actual path of the machine starting from these read words. -/
  run : TeamPrivateFragment.Run (trackTable alphabet table) time start
    (tracks alphabet (input alphabet.blank digit inputTape (TeamPrivateCall.inputBits words)))
    choices sign finalTapes

/-- Exact stack instructions in the compiled replay from raw input to clean signed return. -/
def Path.cost (p : Path Q Γ m g w) : ℕ :=
  TeamPrivateInput.steps g (TeamPrivateCall.inputBits p.words) +
    (p.time * (2*(m*g)+2) + 1 + TeamPrivateCleanup.steps (bank p.finalTapes))

/-- Machine-dependent constant for a private call, uniform in the binary input and clock. -/
def coefficient (m g : ℕ) : ℕ := (2*g+4) + (3*(m*g)+2) + (2*(m*g)+5)

/-- The cost counts an actual deterministic replay of the original branch choices. -/
theorem Path.replay (p : Path Q Γ m g w) (suffix : List Bool) :
    VPVNP.RAMTape.StackRuns (TeamPrivateFragment.replay
      (TeamPrivateCompiler.code p.alphabet p.digit p.inputTape p.table p.start)) p.cost
      (.load .start, p.choices ++ suffix) (TeamPrivateInput.initial (TeamPrivateCall.inputBits p.words))
      (.result p.sign, suffix) (fun _ => []) :=
  TeamPrivateCompiler.run_input p.alphabet p.digit p.inputTape p.table p.start _ p.run suffix

/-- A private call reading at most the rounded square-root burst of words and running
for at most the native time bound fits a fixed multiple of that bound in stack instructions. -/
theorem Path.cost_le (p : Path Q Γ m g w) (hn : 1 ≤ n) (hw : w ≤ n)
    (hq : p.words.length ≤ TeamScales.width n (1/2)) (ht : p.time ≤ n^25) :
    p.cost ≤ coefficient m g * n^25 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hwidth : TeamScales.width n (1/2) ≤ n := by
    have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2 : ℝ) ≤ 1))
    simpa only [TeamScales.width, Real.rpow_one, Nat.floor_natCast] using h
  have hlen : (TeamPrivateCall.inputBits p.words).length ≤ n^25 := by
    rw [TeamPrivateCall.inputBits_length]
    calc
      _ ≤ n*n := Nat.mul_le_mul (hq.trans hwidth) hw
      _ = n^2 := (sq n).symm
      _ ≤ _ := Nat.pow_le_pow_right hn (by decide)
  have hc := TeamPrivateCompiler.run_input_cost_le p.alphabet p.digit p.inputTape p.table p.start _ p.run
  have h1 : 1 ≤ n^25 := one_le_pow₀ hn
  calc
    _ ≤ (2*g+4)*(TeamPrivateCall.inputBits p.words).length + p.time*(3*(m*g)+2) + 2*(m*g)+5 := hc
    _ ≤ (2*g+4)*n^25 + n^25*(3*(m*g)+2) + (2*(m*g)+5)*n^25 := by
      have hconst := Nat.mul_le_mul_left (2*(m*g)+5) h1
      have hinput := Nat.mul_le_mul_left (2*g+4) hlen
      have htime := Nat.mul_le_mul_right (3*(m*g)+2) ht
      omega
    _ = _ := by unfold coefficient; ring

/-- The sum of the exact private-path costs of a processor with at most one call per
local step is bounded by a fixed multiple of the twenty-sixth power of its length. -/
theorem private_sum_le (paths : Fin k → Path Q Γ m g w) (hn : 1 ≤ n) (hw : w ≤ n)
    (hk : k ≤ n) (hq : ∀ j, (paths j).words.length ≤ TeamScales.width n (1/2))
    (ht : ∀ j, (paths j).time ≤ n^25) :
    ∑ j, (paths j).cost ≤ coefficient m g * n^26 := by
  calc
    _ ≤ ∑ _ : Fin k, coefficient m g * n^25 := Finset.sum_le_sum fun j _ =>
      (paths j).cost_le hn hw (hq j) (ht j)
    _ = k * (coefficient m g * n^25) := by simp
    _ ≤ n * (coefficient m g * n^25) := Nat.mul_le_mul_right _ hk
    _ = _ := by ring

/-- Uniform physical clock for all processors of a fixed tape count and alphabet width.
The additional local work consists of at most a quadratic number of operations, each
using at most a fixed multiple of the fourth power of the processor length. -/
theorem eventually_processor_clock (m g ports c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {w k records : ℕ} (paths : Fin k → Path Q Γ m g w)
      (other : Fin records → ℕ), w ≤ n → k ≤ n →
      (∀ j, (paths j).words.length ≤ TeamScales.width n (1/2)) →
      (∀ j, (paths j).time ≤ n^25) → records ≤ n^2 → (∀ j, other j ≤ c*n^4) →
      let T := (∑ j, (paths j).cost) + ∑ j, other j
      T * (6*(n+ports+T)+4) ≤ n^100 := by
  filter_upwards [eventually_ge_atTop 1, TeamStack.eventually_physical_clock
    (max (coefficient m g) c) ports] with n hn clock
  intro w k records paths other hw hk hq ht hr ho
  have hprivate := private_sum_le paths hn hw hk hq ht
  have hother : ∑ j, other j ≤ n^2*(c*n^4) := calc
    _ ≤ ∑ _ : Fin records, c*n^4 := Finset.sum_le_sum fun j _ => ho j
    _ = records*(c*n^4) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hr
  apply clock
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · exact hprivate.trans (by
      rw [← Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (le_max_left ..))
  · exact hother.trans (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ (le_max_right ..))

end TeamPrivateClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACallPrivate.lean
section

/-!
# Private cell bytecode at directory call sites

Slot zero runs the three-stack bytecode interpreter on the little-endian bits of
the words fetched at the owned row. Its finite multitape table uses two native
transitions per continuing stack instruction. A directory return retains a
bounded path of this table for every owned row, including zero-weight halts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment

namespace PrivateCell

/-- One symbol tape per stack of the cell bytecode interpreter. -/
abbrev tapeCount := Fintype.card CellMacro.Port

/-- One bit plane for each of blank, zero and one in the one-hot encoding. -/
abbrev symbolWidth := Fintype.card (Option Bool)

/-- The physical tape numbers of the three stack ports. -/
noncomputable def ports := Fintype.equivFin CellMacro.Port

/-- Blank is distinct from both input digits. -/
noncomputable def alphabet : Alphabet (Option Bool) symbolWidth := Alphabet.ofFintype none

/-- The fixed native table decoding the signed bytecode. -/
noncomputable def table := CellMacro.StackTape.table ports CellMacro.code CellMacro.negative

/-- The interpreter starts at fetch with all guards passing and positive sign. -/
def start : CellMacro.StackTape.Control CellMacro.State tapeCount :=
  .ready (⟨true, false⟩, .fetch)

/-- The native clock pays twice the stack budget bound on the serialized word interval. -/
def fuel (w len : ℕ) := 2 * (5 * (len * w) + 2)

/-- A path accepted by the private compiler with these fixed tape dimensions. -/
abbrev CompilerPath (w : ℕ) :=
  TeamPrivateClock.Path (CellMacro.StackTape.Control CellMacro.State tapeCount)
    (Option Bool) tapeCount symbolWidth w

/-- The bit planes installed at native entry for a given RAM burst. -/
noncomputable def initial {w : ℕ} (words : List (Word w)) :=
  tracks alphabet (input alphabet.blank some (ports .stream) (TeamPrivateCall.inputBits words))

/-- Signed replay of the private routine on the words delivered by the call opcode. -/
noncomputable def interpret {w : ℕ} (words : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (TeamPrivateCall.evaluate (trackTable alphabet table) (fuel w words.length) start
    (initial words) bits).map fun result => TeamPrivateCall.sign result.1

/-- Install the cell validator in slot zero of the RAM's private routines. -/
noncomputable def install {w : ℕ} (routines : TeamOpcode.Macros w 8) : TeamOpcode.Macros w 8 :=
  Function.update routines 0 interpret

/-- On a burst of its declared length, the installed opcode is precisely the
finite-alphabet call with the clock computed from the actual width and length. -/
theorem advance {w : ℕ} {S : Type*} (a : Word w) (len : ℕ) (next : S)
    (words : List (Word w)) (bits : List Bool) :
    (TeamRAM.Instr.call a len interpret next).advance bits words =
      (TeamPrivateCall.call alphabet some (ports .stream) table start (fuel w len)
        a len next).advance bits words := by
  by_cases h : words.length = len <;>
    simp [TeamRAM.Instr.advance, TeamPrivateCall.call, interpret, initial, h]

/-- Slot zero returns exactly the sign of a native path on the supplied words. -/
theorem interpret_iff {w : ℕ} (words : List (Word w)) (bits : List Bool) (s : TeamRAM.Sign) :
    interpret words bits = some s ↔ ∃ t < fuel w words.length, ∃ o u,
      TeamPrivateFragment.Run (trackTable alphabet table) t start (initial words) bits o u ∧
        TeamPrivateCall.sign o = s := by
  have spec := TeamPrivateCall.call_advance_iff alphabet some (ports .stream) table start
    (fuel w words.length) (0 : Word w) words.length () words bits s
  rw [← advance] at spec
  simpa [TeamRAM.Instr.advance, initial] using spec

/-- On a burst containing a complete bytecode stream the native clock suffices
for all branches and the native signed multiplicity is the bytecode value. -/
theorem bytecode_value {w : ℕ} (words : List (Word w)) (ops : List CellMacro.Op)
    (encoding : TeamPrivateCall.inputBits words = CellMacro.stream ops) :
    TeamPrivateValue.Stops (trackTable alphabet table) (fuel w words.length) start (initial words) ∧
      paths (trackTable alphabet table) (fuel w words.length) start (initial words) =
        CellMacro.value ops ⟨true, false⟩ [] := by
  let clock := 5 * (words.length * w) + 2
  have budget : CellMacro.budget ops ≤ clock := by
    simpa only [← encoding, TeamPrivateCall.inputBits_length] using CellMacro.budget_le ops
  have vm := CellMacro.execute ops ⟨true, false⟩ [] clock budget
  let ts := input (none : Option Bool) some (ports .stream) (TeamPrivateCall.inputBits words)
  have stack : CellMacro.StackTape.values ports ts = CellMacro.bank (CellMacro.stream ops) [] [] := by
    rw [CellMacro.StackTape.values_input, encoding]
    funext k
    cases k <;> simp [CellMacro.bank]
  have sim := CellMacro.StackTape.simulation ports CellMacro.code CellMacro.negative clock
    (⟨true, false⟩, .fetch) ts
  rw [stack] at sim
  exact ⟨(TeamPrivateValue.track_stops_iff ..).2 (sim.1.2 vm.1),
    (track_paths alphabet table _ start ts).trans (sim.2.trans vm.2)⟩

end PrivateCell

variable {w : ℕ}

/-- A path starts on the increasing-address burst of its own directory row. -/
structure Frame.PrivatePath (f : Frame) (m : Memory w) (i : ℕ) where
  /-- Native transitions before the final halt check. -/
  time : ℕ
  /-- Time must leave one clock tick for that check. -/
  within : time < PrivateCell.fuel w (m (f.address i + 2)).val
  /-- Exact choices of this path, including guesses with equal successor states. -/
  choices : List Bool
  /-- Rejection or a signed accepting halt. -/
  sign : Option Bool
  /-- The binary tracks at the halt. -/
  finalTapes : Fin (PrivateCell.tapeCount * PrivateCell.symbolWidth) → Track
  /-- Execution of the fixed cell table on this row's live argument words. -/
  run : TeamPrivateFragment.Run (trackTable PrivateCell.alphabet PrivateCell.table) time
    PrivateCell.start (PrivateCell.initial (TeamRAM.previous m (f.burst m i))) choices sign finalTapes

/-- A native choice string fixes the running time, return sign and final tape state. -/
theorem unique_run {Q : Type*} {d : ℕ} {P : Table Q d} {t n q bs o u}
    (a : Run P n q t bs o u) {n' o' u'} (b : Run P n' q t bs o' u') :
    n = n' ∧ o = o' ∧ u = u' := by
  induction a generalizing n' o' u' with
  | stop h =>
    cases b <;> rename_i h' <;> simp_all
  | one h _ ih =>
    cases b with
    | stop h' => simp_all
    | one h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)
    | two _ h' _ => simp_all
  | two bit h _ ih =>
    cases b with
    | one h' _ => simp_all
    | two _ h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)

/-- Fixing the private choice string fixes the native time, signed halt and final tapes. -/
theorem Frame.PrivatePath.eq_of_choices {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ}
    (a b : f.PrivatePath m i) (h : a.choices = b.choices) : a = b := by
  obtain ⟨n, hn, bs, o, u, ha⟩ := a
  obtain ⟨n', hn', bs', o', u', hb⟩ := b
  change bs = bs' at h
  subst bs'
  obtain ⟨rfl, rfl, rfl⟩ := unique_run ha hb
  rfl

/-- The exact private event payload recorded by the outer RAM. -/
def Frame.PrivatePath.outcome {f : Frame} {m : Memory w} {i : ℕ} (p : f.PrivatePath m i) : Outcome :=
  (p.choices, TeamPrivateCall.sign p.sign)

/-- The native path, with its read words, is also a replayable path of the
private two-tape compiler and carries its elementary replay cost. -/
noncomputable def Frame.PrivatePath.toPath {f : Frame} {m : Memory w} {i : ℕ}
    (p : f.PrivatePath m i) : PrivateCell.CompilerPath w :=
  ⟨PrivateCell.alphabet, some, PrivateCell.ports .stream, PrivateCell.table, PrivateCell.start,
    TeamRAM.previous m (f.burst m i), p.time, p.choices, p.sign, p.finalTapes, p.run⟩

/-- An owned row needs a fitting interval and a typed private execution on precisely
that interval. A nonowner skips the row. -/
theorem Frame.valid_private_iff (f : Frame) (m : Memory w) (routines : TeamOpcode.Macros w 8)
    (i : ℕ) (x : Option Outcome) :
    f.Valid m (PrivateCell.install routines) i x ↔
      if (m (f.address i)).val = f.team then
        (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
          ∃ p : f.PrivatePath m i, x = some p.outcome
      else x = none := by
  unfold Valid
  split
  · have len : (TeamRAM.previous m (f.burst m i)).length = (m (f.address i + 2)).val := by
      simp [burst, TeamRAM.previous]
    simp only [PrivateCell.install, Function.update_self, PrivateCell.interpret_iff, len]
    constructor
    · rintro ⟨⟨bits, s⟩, rfl, fits, t, ht, o, u, hr, hs⟩
      exact ⟨fits, ⟨t, ht, bits, o, u, hr⟩, congrArg (fun z => some (bits, z)) hs.symm⟩
    · rintro ⟨fits, p, rfl⟩
      exact ⟨p.outcome, rfl, fits, p.time, p.within, p.sign, p.finalTapes, p.run, rfl⟩
  · rfl

/-- Consecutive rows carry their own path types. Only the owning team can
construct a call, and a skipped row carries no private choices. -/
inductive Frame.PrivatePaths (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → Type
  | nil (i : ℕ) : f.PrivatePaths m i []
  | skip {i xs} (other : (m (f.address i)).val ≠ f.team) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (none :: xs)
  | call {i xs} (owner : (m (f.address i)).val = f.team)
      (fits : (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w)
      (path : f.PrivatePath m i) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (some path.outcome :: xs)

private theorem privatePaths_heq {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs ys}
    (p : f.PrivatePaths m i xs) (q : f.PrivatePaths m i ys) (h : xs = ys) : HEq p q := by
  induction p generalizing ys with
  | nil =>
    cases q with
    | nil => rfl
    | skip | call => cases h
  | skip other tail ih =>
    cases q with
    | nil | call => cases h
    | skip _ tail' =>
      obtain ⟨_, he⟩ := List.cons.inj h
      cases he
      cases eq_of_heq (ih tail' rfl)
      rfl
  | call owner fits p tail ih =>
    cases q with
    | nil | skip => cases h
    | call _ _ p' tail' =>
      obtain ⟨he, htail⟩ := List.cons.inj h
      have hp := p.eq_of_choices p' (congrArg Prod.fst (Option.some.inj he))
      subst p'
      cases htail
      cases eq_of_heq (ih tail' rfl)
      rfl

/-- An outcome list fixes every private path, so typed replay introduces no multiplicity. -/
instance {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs} : Subsingleton (f.PrivatePaths m i xs) :=
  ⟨fun p q => eq_of_heq (privatePaths_heq p q rfl)⟩

/-- The owned rows yield the list of private compiler paths in call order. -/
noncomputable def Frame.PrivatePaths.calls {f : Frame} {m : Memory w} {i : ℕ} {xs} :
    f.PrivatePaths m i xs → List (PrivateCell.CompilerPath w)
  | .nil _ => []
  | .skip _ tail => tail.calls
  | .call _ _ p tail => p.toPath :: tail.calls

/-- The replayable paths have exactly the payloads of the owned rows. -/
theorem Frame.PrivatePaths.calls_outcomes {f : Frame} {m : Memory w} {i : ℕ} {xs}
    (ps : f.PrivatePaths m i xs) :
    ps.calls.map (fun p => (p.choices, TeamPrivateCall.sign p.sign)) = xs.filterMap id := by
  induction ps with
  | nil => rfl
  | skip _ _ ih => exact ih
  | call _ _ p _ ih => exact congrArg (List.cons p.outcome) ih

/-- Directory admission at any starting index is equivalent to a row-indexed
list of paths of the actual native table. -/
theorem Frame.admitted_private_iff (f : Frame) (m : Memory w) (routines : TeamOpcode.Macros w 8)
    (i : ℕ) (xs : List (Option Outcome)) :
    f.Admitted m (PrivateCell.install routines) i xs ↔ Nonempty (f.PrivatePaths m i xs) := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => ⟨.nil i⟩, fun _ => trivial⟩
  | cons x xs ih =>
    rw [Admitted, f.valid_private_iff, ih]
    constructor
    · rintro ⟨valid, ⟨tail⟩⟩
      split at valid
      · rename_i owner
        obtain ⟨fits, p, rfl⟩ := valid
        exact ⟨.call owner fits p tail⟩
      · rename_i other
        subst x
        exact ⟨.skip other tail⟩
    · rintro ⟨ps⟩
      cases ps with
      | skip other tail => exact ⟨by simp [other], ⟨tail⟩⟩
      | call owner fits p tail => exact ⟨by simpa only [owner, ite_true] using And.intro fits ⟨p, rfl⟩, ⟨tail⟩⟩

/-- The native directory executable returns exactly the event histories of these
row-indexed paths on the live argument words. -/
theorem execute_private_directory_iff {pub : Arg → Word w} (routines : TeamOpcode.Macros w 8)
    {s : Bank w} {m : Memory w} (frameFit : (pub 0).val + 15 < 2^w)
    (space : (Frame.ofMemory pub m).base + 3*(Frame.ofMemory pub m).count ≤ 2^w) {bits es} :
    TeamRAM.execute (callOwnedCells.program.fetch pub (PrivateCell.install routines)) ⟨0,s⟩ m bits = some es ↔
      es.map TeamRAM.Event.choices = bits ∧ ∃! xs : List (Option Outcome),
        xs.length = (Frame.ofMemory pub m).count ∧ Nonempty ((Frame.ofMemory pub m).PrivatePaths m 0 xs) ∧
        es = setupTrace pub m ++ (Frame.ofMemory pub m).scanTrace m 0 xs := by
  simpa only [Frame.admitted_private_iff] using
    (execute_directory_iff (s := s) (macros := PrivateCell.install routines) (bits := bits) (es := es) frameFit space)

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACompactOutcomes.lean
section

/-!
# Exact finite outcomes of a clocked private tape call

Each terminating choice sequence occurs once, including a rejecting halt with
weight zero. The two slots of a binary instruction have different first bits
even when they run the same command.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape
open scoped BigOperators

variable {Q : Type*} {d : ℕ}

private def prepend (b : Bool) :
    (List Bool × TeamRAM.Sign) ↪ List Bool × TeamRAM.Sign where
  toFun x := (b :: x.1, x.2)
  inj' := by rintro ⟨xs, s⟩ ⟨ys, t⟩ h; simpa using h

private theorem prefix_disjoint (s t : Finset (List Bool × TeamRAM.Sign)) :
    Disjoint (s.map (prepend false)) (t.map (prepend true)) := by
  apply Finset.disjoint_left.mpr
  rintro _ hs ht
  obtain ⟨⟨xs, a⟩, _, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨⟨ys, b⟩, _, he⟩ := Finset.mem_map.mp ht
  change (true :: ys, b) = (false :: xs, a) at he
  simp at he

private theorem mem_prefix (b c : Bool) (xs : List Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) :
    (c :: xs, v) ∈ s.map (prepend b) ↔ b = c ∧ (xs, v) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨ys, u⟩, hm, he⟩ := Finset.mem_map.mp h
    change (b :: ys, u) = (c :: xs, v) at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (b = c ∧ ys = xs) ∧ u = v := by simpa using he
    exact ⟨rfl, hm⟩
  · rintro ⟨rfl, hm⟩
    exact Finset.mem_map.mpr ⟨(xs, v), hm, rfl⟩

private theorem nil_not_mem_prefix (b : Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) : ([], v) ∉ s.map (prepend b) := by
  intro h
  obtain ⟨⟨xs, u⟩, _, he⟩ := Finset.mem_map.mp h
  change (b :: xs, u) = ([], v) at he
  simp at he

/-- The consumed choice strings and their terminal signs within the native clock. -/
def outcomes (P : Table Q d) : ℕ → Q → (Fin d → Track) → Finset (List Bool × TeamRAM.Sign)
  | 0, _, _ => ∅
  | f + 1, q, t => match P q (heads t) with
    | .halt accept neg => {([], sign (if accept then some neg else none))}
    | .one c => outcomes P f c.next (c.apply t)
    | .two l r => (outcomes P f l.next (l.apply t)).map (prepend false) ∪
        (outcomes P f r.next (r.apply t)).map (prepend true)

/-- A choice string and sign occur precisely when replay consumes that string and
returns the indicated sign. -/
theorem mem_outcomes_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (bits : List Bool) (v : TeamRAM.Sign) :
    (bits, v) ∈ outcomes P fuel q t ↔
      (evaluate P fuel q t bits).map (fun x => sign x.1) = some v := by
  induction fuel generalizing q t bits with
  | zero => simp [outcomes, evaluate]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s => cases bits <;> simp [outcomes, evaluate, op, eq_comm]
    | one c => simpa [outcomes, evaluate, op] using ih c.next (c.apply t) bits
    | two l r =>
      cases bits with
      | nil =>
        simp only [outcomes, evaluate, op, Finset.mem_union, nil_not_mem_prefix]
        simp
      | cons b bits =>
        simp only [outcomes, evaluate, op, Finset.mem_union, mem_prefix]
        cases b <;> simp [ih]

/-- The finite sum of the signed terminal weights is the native tape's path sum. -/
theorem sum_outcomes (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    ∑ x ∈ outcomes P fuel q t, x.2.value = TeamPrivateTape.paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [outcomes, TeamPrivateTape.paths]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s =>
      cases a <;> cases s <;>
        simp [outcomes, TeamPrivateTape.paths, op, sign, TeamRAM.Sign.value, TeamTape.haltWeight]
    | one c => simpa [outcomes, TeamPrivateTape.paths, op] using ih c.next (c.apply t)
    | two l r =>
      simp only [outcomes, TeamPrivateTape.paths, op]
      rw [Finset.sum_union (prefix_disjoint _ _), Finset.sum_map, Finset.sum_map]
      exact congrArg₂ Int.add (ih _ _) (ih _ _)

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAPaddingOffsets.lean
section

/-! # The first unused position of an incident routing block

The padding scan begins after the broadcast header and the two directed legs.
Its initialization reads the occupied lengths from two row-major table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The ten statements preceding the inner padding scan in the non-self branch. -/
def paddingStartSteps : List Code := [
  pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
  .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
  .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop]

/-- Execute the two table reads and all three capacity checks. -/
def paddingStartBlock : Code := .block paddingStartSteps

/-- Header length followed by the forward and reverse leg lengths at this partner. -/
def paddingOffset (mem : ℕ → ℕ) (s : Reg → ℕ) : ℕ :=
  s 6 + mem (pairIndex (s 19) (s 3) (s 2) (s 11)) +
    mem (pairIndex (s 19) (s 3) (s 11) (s 2))

/-- The table lookups and arithmetic all fit in the word, and every rejection
test falls through, when the two legs fit in the incident block. -/
theorem paddingStart_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (forwardRoom : pairIndex (s 19) (s 3) (s 2) (s 11) < 2^w)
    (reverseRoom : pairIndex (s 19) (s 3) (s 11) (s 2) < 2^w)
    (fits : paddingOffset mem s ≤ s 7) (blockRoom : s 7 < 2^w) :
    paddingStartBlock.safeReadOnly w pub mem s := by
  simp only [paddingOffset, pairIndex] at forwardRoom reverseRoom fits
  simp (config := { decide := true }) [paddingStartBlock, paddingStartSteps, Code.block, pairAddress,
    Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits]
  omega

private theorem guard_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (a b : Reg) :
    (Code.ifLt a b .reject .nop).evalNat pub mem s = s := by
  by_cases h : s a < s b <;> simp [Code.evalNat, h]

/-- The resulting cursor points to the first position outside the header and both legs. -/
theorem paddingStart_cursor (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    paddingStartBlock.evalNat pub mem s 10 = paddingOffset mem s := by
  simp only [paddingStartBlock, paddingStartSteps, Code.block, pairAddress, Code.evalNat.eq_7, guard_eval]
  simp (config := { decide := true }) [Code.evalNat, addressOp, paddingOffset, pairIndex]

/-- Every register other than the address, two loaded widths, cursor, and temporary
sum retains its incoming value. -/
theorem paddingStart_preserves (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (i : Reg)
    (h10 : i ≠ 10) (h13 : i ≠ 13) (h16 : i ≠ 16) (h17 : i ≠ 17) (h18 : i ≠ 18) :
    paddingStartBlock.evalNat pub mem s i = s i := by
  simp only [paddingStartBlock, paddingStartSteps, Code.block, pairAddress, Code.evalNat.eq_7, guard_eval]
  simp (config := { decide := true }) [Code.evalNat, h10, h13, h16, h17, h18]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAPaddingScan.lean
section

/-! # Native zero checks on the unused suffix of a physical block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Inspect one physical word, reject a nonzero value, and advance the position. -/
def zeroScanBody : Code := .block [
  .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
  .binary .add 10 10 1]

/-- Inspect the interval from register 10 up to the bound in register 7. -/
def zeroScan : Code := .whileLt 10 7 zeroScanBody

/-- Literal memory address of one physical position of the specified partner. -/
def zeroScanAddr (pub : Arg → ℕ) (mem : ℕ → ℕ) (partner pos : ℕ) : ℕ :=
  physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
    (frameField pub mem 3) (frameField pub mem 4) partner pos

/-- Bounds needed for unsigned address computation throughout the scanned interval. -/
structure ZeroScanRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (partner start limit : ℕ) : Prop where
  /-- Address of the last frame word used by physical addressing. -/
  frame : pub 0 + 4 < 2 ^ w
  /-- Positive number of teams. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive width of the exterior field. -/
  linkPos : 0 < frameField pub mem 4
  /-- The scanned partner is distinct from the scanning team. -/
  distinct : partner ≠ frameField pub mem 0
  /-- The complete processor input stride fits. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2 ^ w
  /-- Each addressed input word lies within the word address space. -/
  address (j : ℕ) : start ≤ j → j < limit → zeroScanAddr pub mem partner j < 2 ^ w

private def protectedRegs {w : ℕ} (s t : Bank w) : Prop :=
  ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

/-- The scan returns at the limit and preserves every low register except the
cursor and the register receiving the loaded bit. -/
def ZeroScanResult {w : ℕ} (s t : Bank w) : Prop :=
  (t 10).val = (s 7).val ∧ ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterFirst {a b : Code} {s m fs t mt} (first : Runs pub macros a s m fs t mt)
    (hd : a.deterministic = true) {es u mu} (all : Runs pub macros (.seq a b) s m es u mu) :
    ∃ gs, Runs pub macros b t mt gs u mu := by
  cases all with
  | atom h _ _ => cases h
  | seq left right =>
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic hd left
    exact ⟨_,right⟩

private theorem requireEq_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  cases r with
  | atom h _ _ => cases h
  | ifEq h =>
    by_contra hn
    simp only [hn, ite_false] at h
    cases h with | atom h _ _ => cases h

private theorem zeroStep (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (start limit : ℕ) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (lo : start ≤ (s 10).val) (hi : (s 10).val < limit) (fit : limit < 2 ^ w)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val start limit) :
    let addr := zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val
    ∃ t, (t 10).val = (s 10).val + 1 ∧ protectedRegs s t ∧
      ((m addr).val = 0 → ∃ es, Runs pub macros zeroScanBody s m es t m ∧
        traceCost es ≤ zeroScanBody.slots) ∧
      ∀ es u mu, Runs pub macros zeroScanBody s m es u mu →
        u = t ∧ mu = m ∧ (m addr).val = 0 := by
  dsimp only
  let a := Function.update s (30 : Reg) (s 11)
  let b := Function.update a (31 : Reg) (a 10)
  have ca : Runs pub macros (.copy 30 11) s m [tick w] a m := .localStep m rfl rfl
  have cb : Runs pub macros (.copy 31 10) a m [tick w] b m := .localStep m rfl rfl
  have left : (b 30).val = (s 11).val := by simp (config := { decide := true }) [a,b]
  have right : (b 31).val = (s 10).val := by simp (config := { decide := true }) [a,b]
  have safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    refine physicalAddress_safe _ _ _ room.frame room.teamsPos room.linkPos ?_ room.stride ?_
    · simpa only [readings, left] using room.distinct
    · simpa only [readings, left, right, zeroScanAddr] using room.address _ lo hi
  obtain ⟨es,u,ru,cu,au,pu,_⟩ := physicalAddress_run pub macros m b safe
  rw [left,right] at au
  change (u 48).val = zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val at au
  have low (i : Reg) (h : i.val < 30) : u i = s i := by
    rw [pu _ h]
    have h₃₀ : i ≠ 30 := by rintro rfl; exact (by decide : ¬ (30 : Reg).val < 30) h
    have h₃₁ : i ≠ 31 := by rintro rfl; exact (by decide : ¬ (31 : Reg).val < 30) h
    simp [b,a,h₃₀,h₃₁]
  let l := Function.update u (12 : Reg) (m (u 48).val)
  have rl := Runs.load pub macros 12 48 u m
  have lowL (i : Reg) (h : i.val < 30) (h' : i ≠ 12) : l i = s i := by
    simpa only [l, Function.update_of_ne h'] using low i h
  have l₀ := lowL 0 (by decide) (by decide)
  have l₁ := lowL 1 (by decide) (by decide)
  have l₁₀ := lowL 10 (by decide) (by decide)
  let inc : Code := .binary .add 10 10 1
  have safeInc : inc.safeReadOnly w (readings pub) (readings m) (readings l) := by
    change (l 10).val + (l 1).val < 2 ^ w
    rw [l₁₀,l₁,h₁]
    omega
  obtain ⟨ts,t,rt,ct,ht⟩ := inc.runReadOnly pub macros m l safeInc
  have check : l 12 = l 0 ↔ (m (zeroScanAddr (readings pub) (readings m)
      (s 11).val (s 10).val)).val = 0 := by
    rw [l₀, ← Fin.val_inj, h₀, show l 12 = m (u 48).val by simp [l], au]
  have toc : (t 10).val = (s 10).val + 1 := by
    simpa [inc, Code.evalNat, readings, addressOp, l₁₀, l₁, h₁] using congrFun ht 10
  have kept : protectedRegs s t := by
    intro i hi h₁₀ h₁₂
    apply Fin.ext
    simpa only [inc, Code.evalNat, Function.update_of_ne h₁₀, readings, lowL i hi h₁₂]
      using congrFun ht i
  have execute (zero : (m (zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val)).val = 0) :
      ∃ gs, Runs pub macros zeroScanBody s m gs t m ∧ traceCost gs ≤ zeroScanBody.slots := by
    have nop : Runs pub macros .nop l m [tick w] l m := .localStep m rfl rfl
    have cmp : Runs pub macros (requireEq 12 0) l m [tick w,tick w] l m :=
      .ifEq (by simpa only [check.mpr zero, ite_true] using nop)
    refine ⟨_, ca.seq (cb.seq (ru.seq (rl.seq (cmp.seq rt)))), ?_⟩
    simp only [zeroScanBody, Code.block, Code.slots, requireEq] at *
    simp only [traceCost, VPVNP.RAMBuckets.cost_append, VPVNP.RAMBuckets.cost, tick,
      TeamTranscript.Action.extra] at *
    change traceCost es ≤ physicalAddress.slots at cu
    change traceCost ts ≤ 1 at ct
    change 1 + (1 + (traceCost es + (1 + (2 + traceCost ts)))) ≤ 1 + (1 + (physicalAddress.slots + (1 + ((1+1+1)+1))))
    omega
  refine ⟨t,toc,kept,execute,?_⟩
  intro fs z mz r
  obtain ⟨_,r₁⟩ := afterFirst ca rfl r
  obtain ⟨_,r₂⟩ := afterFirst cb rfl r₁
  obtain ⟨_,r₃⟩ := afterFirst ru (by decide) r₂
  obtain ⟨_,r₄⟩ := afterFirst rl rfl r₃
  have he : l 12 = l 0 := by
    cases r₄ with
    | atom ha _ _ => cases ha
    | seq first _ => exact requireEq_return first
  obtain ⟨gs,rg,_⟩ := execute (check.mp he)
  exact ⟨(r.unique_of_deterministic (by decide) rg).2.1,
    (r.unique_of_deterministic (by decide) rg).2.2, check.mp he⟩

private def zeroRange {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) : Prop :=
  ∀ j, (s 10).val ≤ j → j < (s 7).val →
    (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0

private theorem scanPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val) :
    (zeroRange pub m s → ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t) ∧
    ∀ es t mt, Runs pub macros zeroScan s m es t mt →
      mt = m ∧ ZeroScanResult s t ∧ zeroRange pub m s := by
  by_cases guard : (s 10).val < (s 7).val
  · obtain ⟨u,cursor,keep,forward,backward⟩ :=
      zeroStep pub macros m s (s 10).val (s 7).val h₀ h₁ le_rfl guard (s 7).isLt room
    have boundReg := keep 7 (by decide) (by decide) (by decide)
    have partner := keep 11 (by decide) (by decide) (by decide)
    have nextBound : (u 10).val ≤ (u 7).val := by rw [cursor,boundReg]; exact guard
    have nextRoom : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [partner,boundReg]
      exact {room with address := fun j hj hk => room.address j (by omega) hk}
    have z := congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))
    have o := congrArg Fin.val (keep 1 (by decide) (by decide) (by decide))
    obtain ⟨nextYes,nextSound⟩ := scanPaths pub macros m u (z.trans h₀) (o.trans h₁) nextBound nextRoom
    have post (t : Bank w) (res : ZeroScanResult u t) : ZeroScanResult s t :=
      ⟨res.1.trans (congrArg Fin.val boundReg),
        fun i hi h₁₀ h₁₂ => (res.2 i hi h₁₀ h₁₂).trans (keep i hi h₁₀ h₁₂)⟩
    constructor
    · intro allZero
      obtain ⟨es,re,ce⟩ := forward (allZero _ le_rfl guard)
      have tailZero : zeroRange pub m u := by
        intro j hj hk
        rw [partner]
        rw [boundReg] at hk
        exact allZero j (by omega) hk
      obtain ⟨fs,t,rf,cf,ht⟩ := nextYes tailZero
      refine ⟨_,t,Runs.whileStep guard re rf,?_,post t ht⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      rw [boundReg,cursor] at cf
      have len : (s 7).val - (s 10).val = ((s 7).val - ((s 10).val + 1)) + 1 := by omega
      rw [len, Nat.add_mul, one_mul]
      omega
    · intro es t mt r
      cases r with
      | atom h _ _ => cases h
      | whileDone hg => exact (hg guard).elim
      | whileStep _ first tail =>
        obtain ⟨rfl,rfl,zero⟩ := backward _ _ _ first
        obtain ⟨mem,res,rem⟩ := nextSound _ _ _ tail
        refine ⟨mem,post _ res,?_⟩
        intro j hj hk
        rcases eq_or_lt_of_le hj with h | h
        · simpa only [← h] using zero
        · have hz := rem j (by omega) (boundReg.symm ▸ hk)
          simpa only [partner] using hz
  · have same : (s 10).val = (s 7).val := by omega
    have ret : Runs pub macros zeroScan s m [tick w] s m := Runs.whileDone guard
    have cost : traceCost [tick w] ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 := by
      rw [same,Nat.sub_self,zero_mul,zero_add]
      exact le_rfl
    have result : ZeroScanResult s s := ⟨same,fun _ _ _ _ => rfl⟩
    constructor
    · exact fun _ => ⟨_,s,ret,cost,result⟩
    · intro es t mt r
      obtain ⟨_,rfl,rfl⟩ := ret.unique_of_deterministic (by decide) r
      exact ⟨rfl,result,fun j hj hk => by omega⟩
termination_by (s 7).val - (s 10).val
decreasing_by rw [boundReg,cursor]; omega

/-- If every position in the unused interval is zero, the scan returns after
one guard tick and at most one body plus a guard tick per physical position. -/
theorem zeroScan_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    (zero : ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0) :
    ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t :=
  (scanPaths pub macros m s h₀ h₁ bounds room).1 zero

/-- Every normal return of the actual signed assembly certifies zero at all
positions in the scanned interval and returns with the original memory. -/
theorem zeroScan_sound (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    {es t mt} (run : Runs pub macros zeroScan s m es t mt) :
    mt = m ∧ ZeroScanResult s t ∧ ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0 :=
  (scanPaths pub macros m s h₀ h₁ bounds room).2 es t mt run

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAPaddingCommon.lean
section

/-! # Memory conditions for incident padding and unit-branch scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Registers held across the scan of incident partner blocks. -/
def partnerInv {w : ℕ} (f : BroadcastFrame) (base : ℕ) (s : Bank w) : Prop :=
  f.Stable (readings s) ∧ (s 19).val = base

/-- First padding position, computed from both oriented loads at the actual table base. -/
def BroadcastFrame.paddingFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (base i : ℕ) : ℕ :=
  f.header + mem (pairIndex base f.teams f.team i) + mem (pairIndex base f.teams i f.team)

/-- All physical words in the suffix of the designated partner block are zero. -/
def BroadcastFrame.ZeroFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (start i : ℕ) : Prop :=
  ∀ j, start ≤ j → j < f.capacity → mem (f.addr i j) = 0

/-- Preserving the header and table-base registers preserves the invariant. -/
theorem partnerInv_of_preserves {w : ℕ} {f : BroadcastFrame} {base : ℕ} {s t : Bank w}
    (h : partnerInv f base s) (pres : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 ∨ i = 19 →
      (t i).val = (s i).val) : partnerInv f base t := by
  rcases h with ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩,h19⟩
  exact ⟨⟨(pres 0 (by decide)).trans h0, (pres 1 (by decide)).trans h1,
    (pres 2 (by decide)).trans h2,(pres 3 (by decide)).trans h3,
    (pres 4 (by decide)).trans h4,(pres 5 (by decide)).trans h5,
    (pres 6 (by decide)).trans h6,(pres 7 (by decide)).trans h7,
    (pres 8 (by decide)).trans h8,(pres 9 (by decide)).trans h9,
    (pres 14 (by decide)).trans h14⟩,(pres 19 (by decide)).trans h19⟩

/-- Changing the partner register preserves the loaded header and table data. -/
theorem partnerRegs {w : ℕ} (f : BroadcastFrame) (base : ℕ) :
    PartnerRegs f.teams f.team (partnerInv (w := w) f base) where
  values s h := ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2.1⟩
  counter s h v := partnerInv_of_preserves h fun i hi => by
    have hn : i ≠ 11 := by rintro rfl; rcases hi with hi | hi | hi <;> norm_num at hi
    rw [Function.update_of_ne hn]

/-- A scan uses the same input addresses as the initialized broadcast frame. -/
theorem scanAddr_eq {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (i j : ℕ) : zeroScanAddr pub mem i j = f.addr i j := by
  rcases image with ⟨h0,h1,_,h3,h4,_,_⟩
  simp only [zeroScanAddr,BroadcastFrame.addr,h0,h1,h3,h4]

/-- The fitted allocation bounds all scratch operands and physical input addresses
throughout one suffix scan, for every incident partner. -/
theorem scanRoom {w : ℕ} {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (fit : f.Fits w (pub 0)) {i : ℕ}
    (hi : i < f.teams) (hne : i ≠ f.team) (start : ℕ) :
    ZeroScanRoom w pub mem i start f.capacity := by
  have img := image
  rcases img with ⟨h0,h1,_,h3,h4,_,_⟩
  have hpow : pub 0+4 < 2^w := by have := fit.frame; have := fit.out; omega
  have hstride : f.stride ≤ f.processors*f.stride := Nat.le_mul_of_pos_left _ fit.procs
  constructor
  · exact hpow
  · rw [h1]; have := fit.three; omega
  · rw [h4]; exact fit.width
  · rw [h0]; exact hne
  · rw [h3,h1,h4]
    change f.stride < _
    have := fit.input
    omega
  · intro j _ hj
    rw [scanAddr_eq image]
    exact (f.addr_lt_input fit hi hne hj).trans_le (fit.input.trans (by omega))

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAPaddingPartner.lean
section

/-! # Checking the padding on one physical incident block

The non-self branch uses the two leg-total addresses in the initialized frame.
After both reads it scans the remaining interval through the native memory-load opcode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The literal non-self branch of the partner loop in `checkPadding`. -/
def paddingPartner : Code := .block (paddingStartSteps ++ [zeroScan])

private theorem paddingPartner_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} : Runs pub macros paddingPartner s m es t mt ↔
      Runs pub macros (.seq paddingStartBlock zeroScan) s m es t mt :=
  Runs.block_append_iff (a := paddingStartSteps) (b := [zeroScan])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private theorem scan_keeps {w : ℕ} {s t : Bank w} {f : BroadcastFrame} {base : ℕ}
    (inv : partnerInv f base s) (result : ZeroScanResult s t) :
    partnerInv f base t ∧ t 11 = s 11 := by
  refine ⟨partnerInv_of_preserves inv fun j hj => congrArg Fin.val (result.2 j ?_ ?_ ?_),
    result.2 11 (by decide) (by decide) (by decide)⟩
  · rcases hj with low | rfl | rfl
    · omega
    · decide
    · decide
  all_goals rintro rfl; revert hj; decide

/-- A normal native return of the padding branch is equivalent to all words in
the unoccupied suffix being zero. The time bound charges every probe and loop test. -/
theorem paddingPartner_check {w : ℕ} (f : BroadcastFrame) (base : ℕ)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (pairs : ∀ i < f.teams, i ≠ f.team →
      pairIndex base f.teams f.team i < 2^w ∧ pairIndex base f.teams i f.team < 2^w)
    (space : ∀ i < f.teams, i ≠ f.team → f.paddingFrom (readings m) base i ≤ f.capacity) :
    PartnerCheck pub macros m f.teams f.team
      (paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1) paddingPartner
      (partnerInv f base) (fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) := by
  let ok := fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i
  let cost := paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1
  have both (i : ℕ) (hi : i < f.teams) (hn : i ≠ f.team) (s : Bank w)
      (inv : partnerInv f base s) (partner : (s 11).val = i) :
      (ok i → ∃ es t, Runs pub macros paddingPartner s m es t m ∧ traceCost es ≤ cost ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros paddingPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ ok i) := by
    have fields := inv
    obtain ⟨⟨_,_,team,teams,_,_,head,cap,_,_,_⟩,baseReg⟩ := fields
    have tableBase : readings s 19 = base := baseReg
    have partner' : readings s 11 = i := partner
    have offset : paddingOffset (readings m) (readings s) = f.paddingFrom (readings m) base i := by
      simp only [paddingOffset, BroadcastFrame.paddingFrom, head, tableBase, teams, team, partner']
    obtain ⟨forward,reverse⟩ := pairs i hi hn
    have safe := paddingStart_safe (readings pub) (readings m) (readings s)
      (by simpa only [tableBase,teams,team,partner'] using forward)
      (by simpa only [tableBase,teams,team,partner'] using reverse)
      (by simpa only [offset,cap] using space i hi hn) (s 7).isLt
    obtain ⟨fs,u,first,cost₁,value⟩ := paddingStartBlock.runReadOnly pub macros m s safe
    have preserve (j : Reg) (h₁ : j ≠ 10) (h₂ : j ≠ 13) (h₃ : j ≠ 16)
        (h₄ : j ≠ 17) (h₅ : j ≠ 18) : u j = s j :=
      Fin.ext ((congrFun value j).trans (paddingStart_preserves _ _ _ j h₁ h₂ h₃ h₄ h₅))
    have mid : partnerInv f base u := by
      apply partnerInv_of_preserves inv
      intro j hj
      apply congrArg Fin.val (preserve j ?_ ?_ ?_ ?_ ?_)
      all_goals rintro rfl; revert hj; decide
    have p₁₁ := preserve 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    have u₁₁ : (u 11).val = i := p₁₁ ▸ partner
    have u₇ : (u 7).val = f.capacity :=
      (congrArg Fin.val (preserve 7 (by decide) (by decide) (by decide) (by decide) (by decide))).trans cap
    have u₁₀ : (u 10).val = f.paddingFrom (readings m) base i :=
      (congrFun value 10).trans ((paddingStart_cursor _ _ _).trans offset)
    have bounds : (u 10).val ≤ (u 7).val := by simpa only [u₁₀,u₇] using space i hi hn
    have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [u₁₁,u₇]
      exact scanRoom image fit hi hn _
    have zeros : ok i ↔ ∀ j, (u 10).val ≤ j → j < (u 7).val →
        (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0 := by
      simp only [ok, BroadcastFrame.ZeroFrom, readings, u₁₁, u₁₀, u₇, scanAddr_eq image]
    constructor
    · intro good
      obtain ⟨gs,t,second,cost₂,result⟩ := zeroScan_run pub macros m u mid.1.1 mid.1.2.1
        bounds room (zeros.mp good)
      obtain ⟨post,p₁₁'⟩ := scan_keeps mid result
      refine ⟨_,t,paddingPartner_iff.mpr (first.seq second),?_,post,p₁₁'.trans p₁₁⟩
      rw [u₇] at cost₂
      have bound := Nat.mul_le_mul_right (zeroScanBody.slots + 1) (Nat.sub_le f.capacity (u 10).val)
      change traceCost (fs ++ gs) ≤ paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1
      rw [traceCost, VPVNP.RAMBuckets.cost_append]
      change traceCost fs + traceCost gs ≤ _
      omega
    · intro es t mt run
      obtain ⟨v,mv,_,_,_,init,tail⟩ := Runs.seq_iff.mp (paddingPartner_iff.mp run)
      obtain ⟨_,hu,hm⟩ := first.unique_of_deterministic (by decide) init
      rw [← hu, ← hm] at tail
      obtain ⟨memory,result,good⟩ := zeroScan_sound pub macros m u mid.1.1 mid.1.2.1 bounds room tail
      obtain ⟨post,p₁₁'⟩ := scan_keeps mid result
      exact ⟨memory,post,p₁₁'.trans p₁₁,zeros.mpr good⟩
  exact ⟨fun i hi hn s inv h => (both i hi hn s inv h).1,
    fun i hi hn s inv h => (both i hi hn s inv h).2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAUnitPartner.lean
section

/-! # Checking a complete zero block on the unit branch

The cursor is copied from the persistent zero register, so the scan includes
the first physical position as well as the entire remaining block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Initialize the position to zero and scan every physical word of this partner. -/
def unitPartner : Code := .seq (.copy 10 0) zeroScan

/-- The unit-branch check returns precisely on all-zero incident blocks, preserves
the setup registers and costs at most one cursor copy and one complete scan. -/
theorem unitPartner_check {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (base : ℕ)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (1 + f.capacity * (zeroScanBody.slots + 1) + 1)
      unitPartner (partnerInv f base) (f.ZeroFrom (readings m) 0) := by
  suffices paths : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w,
      partnerInv f base s → (s 11).val = i →
      (f.ZeroFrom (readings m) 0 i → ∃ es t, Runs pub macros unitPartner s m es t m ∧
        traceCost es ≤ 1 + f.capacity * (zeroScanBody.slots + 1) + 1 ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros unitPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ f.ZeroFrom (readings m) 0 i) from
    ⟨fun i hi hd s hs h11 => (paths i hi hd s hs h11).1,
     fun i hi hd s hs h11 => (paths i hi hd s hs h11).2⟩
  intro i hi hd s hs h11
  let u := Function.update s (10 : Reg) (s 0)
  have copy : Runs pub macros (.copy 10 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have inv : partnerInv f base u := partnerInv_of_preserves hs fun k hk => by
    have hne : k ≠ 10 := by
      rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    simp only [u, Function.update_of_ne hne]
  have start : (u 10).val = 0 := by simpa only [u, Function.update_self, readings] using hs.1.1
  have limit : (u 7).val = f.capacity := inv.1.2.2.2.2.2.2.2.1
  have partner : u 11 = s 11 := Function.update_of_ne (by decide) ..
  have index : (u 11).val = i := (congrArg Fin.val partner).trans h11
  have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
    rw [index, start, limit]
    exact scanRoom image fit hi hd 0
  have bounds : (u 10).val ≤ (u 7).val := start ▸ Nat.zero_le _
  have good : (∀ j, (u 10).val ≤ j → j < (u 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0) ↔
      f.ZeroFrom (readings m) 0 i := by
    simp only [start, limit, index, scanAddr_eq image, BroadcastFrame.ZeroFrom, readings]
  have post {t : Bank w} (hr : ZeroScanResult u t) : partnerInv f base t ∧ t 11 = s 11 := by
    refine ⟨partnerInv_of_preserves inv fun k hk => congrArg Fin.val (hr.2 k ?_ ?_ ?_),
      (hr.2 11 (by decide) (by decide) (by decide)).trans partner⟩
    · rcases hk with hk | rfl | rfl
      · omega
      · decide
      · decide
    · rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    · rintro rfl
      exact (by decide : ¬ ((12 : Reg).val ≤ 9 ∨ (12 : Reg) = 14 ∨ (12 : Reg) = 19)) hk
  constructor
  · intro hz
    obtain ⟨es, t, run, cost, res⟩ :=
      zeroScan_run pub macros m u inv.1.1 inv.1.2.1 bounds room (good.mpr hz)
    refine ⟨_, t, copy.seq run, ?_, post res⟩
    change 1 + traceCost es ≤ _
    rw [start, limit, Nat.sub_zero] at cost
    omega
  · intro es t mt run
    obtain ⟨v, mv, _, _, _, init, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, hv, hm⟩ := init.unique_of_deterministic rfl copy
    subst v
    subst mv
    obtain ⟨mem, res, hz⟩ := zeroScan_sound pub macros m u inv.1.1 inv.1.2.1 bounds room tail
    exact ⟨mem, (post res).1, (post res).2, good.mp hz⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAPaddingTicks.lean
section

/-! # Linear time for all incident zero scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Guard and setup ticks for the outer loop and one complete physical scan per partner. -/
def BroadcastFrame.linkCheckTicks (f : BroadcastFrame) (setup extra : ℕ) : ℕ :=
  setup + f.teams * (extra + f.capacity * (zeroScanBody.slots + 1) + 5) + 1

/-- All partner scans together take time linear in the local physical input
length and the number of teams. The estimate charges even the skipped self block. -/
theorem BroadcastFrame.linkCheckTicks_le (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (setup extra : ℕ) :
    f.linkCheckTicks setup extra ≤ (setup + extra + 2 * (zeroScanBody.slots + 1) + 6) *
      (f.processors * f.stride + f.teams + 1) := by
  let input := f.processors * f.stride
  let length := input + f.teams + 1
  let tickCost := zeroScanBody.slots + 1
  have partners : f.teams ≤ 2 * (f.teams - 1) := by have := fit.three; omega
  have exterior : (f.teams - 1) * f.link ≤ f.stride := Nat.le_add_left ..
  have capacity : f.teams * f.capacity ≤ 2 * input := by
    calc
      _ ≤ (2 * (f.teams - 1)) * f.capacity := Nat.mul_le_mul_right _ partners
      _ = 2 * (f.processors * ((f.teams - 1) * f.link)) := by unfold capacity; ring
      _ ≤ 2 * input := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ exterior)
  have one : setup + 1 ≤ (setup + 1) * length :=
    Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have perTeam : (extra + 5) * f.teams ≤ (extra + 5) * length :=
    Nat.mul_le_mul_left _ (by dsimp [length]; omega)
  have scan : (f.teams * f.capacity) * tickCost ≤ (2 * tickCost) * length := by
    calc
      _ ≤ (2 * input) * tickCost := Nat.mul_le_mul_right _ capacity
      _ = (2 * tickCost) * input := by ring
      _ ≤ (2 * tickCost) * length := Nat.mul_le_mul_left _ (by dsimp [length]; omega)
  calc
    f.linkCheckTicks setup extra =
        (setup + 1) + (extra + 5) * f.teams + (f.teams * f.capacity) * tickCost := by
      unfold linkCheckTicks
      dsimp only [tickCost]
      ring
    _ ≤ (setup + 1) * length + (extra + 5) * length + (2 * tickCost) * length :=
      Nat.add_le_add (Nat.add_le_add one perTeam) scan
    _ = _ := by change _ = (setup + extra + 2 * tickCost + 6) * length; ring

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAPaddingProof.lean
section

/-! # Execution of the physical unit-link and padding checks

The complete physical input of each incident block is checked on the unit branch. On the
evaluation branch the loop starts after the prefix and both oriented scheduled leg loads.
Every returning execution reads zero at each required address, leaves memory unchanged, and
fits the native tick allowance. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Native completeness and soundness of a read-only physical link check. -/
structure NativeLinkCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (budget : ℕ) (condition : Prop) : Prop where
  /-- A valid physical image returns with unchanged memory within the tick bound. -/
  complete : condition → ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ budget
  /-- Every returning trace validates the image and preserves memory. -/
  sound : ∀ {es t mt}, Runs pub macros c s m es t mt → mt = m ∧ condition

/-- At the assembled program's actual accepting continuation, a physical check
accepts precisely the images satisfying the declared condition. -/
theorem NativeLinkCheck.execute_iff {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m budget condition} (h : NativeLinkCheck pub macros c s m budget condition)
    (fallThrough : c.withoutAccept = true) :
    (∃ bits es, TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es) ↔ condition := by
  constructor
  · rintro ⟨bits,es,he⟩
    obtain ⟨⟨t,mt,hr⟩,_⟩ := (Code.execute_iff_runs fallThrough).mp he
    exact (h.sound hr).2
  · intro hc
    obtain ⟨es,t,r,_⟩ := h.complete hc
    exact ⟨_,es,r.execute⟩

/-- All returning traces of the deterministic physical check obey the computed time bound. -/
theorem NativeLinkCheck.cost {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m budget condition} (h : NativeLinkCheck pub macros c s m budget condition)
    (det : c.deterministic = true) {es t mt} (run : Runs pub macros c s m es t mt) :
    traceCost es ≤ budget := by
  obtain ⟨fs,u,r,hr⟩ := h.complete (h.sound run).2
  rw [(run.unique_of_deterministic det r).1]
  exact hr

private theorem checkAll {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
    (f : BroadcastFrame) (start : List Code) (hne : start ≠ []) (s : Bank w) (base extra : ℕ)
    (c : Code) (ok : ℕ → Prop) (det : (Code.block start).deterministic = true)
    (setup : ∃ es t, Runs pub macros (.block start) s m es t m ∧
      traceCost es ≤ (Code.block start).slots ∧ partnerInv f base t ∧ (t 11).val = 0)
    (check : PartnerCheck pub macros m f.teams f.team (extra+f.capacity*(zeroScanBody.slots+1)+1)
      c (partnerInv f base) ok) :
    NativeLinkCheck pub macros (.block (start ++ [partnerLoop c])) s m
      (f.linkCheckTicks (Code.block start).slots extra) (∀ i < f.teams, i ≠ f.team → ok i) := by
  obtain ⟨hs,t,init,hc,hinv,hzero⟩ := setup
  have split {es z mz} :
      Runs pub macros (.block (start ++ [partnerLoop c])) s m es z mz ↔
      Runs pub macros (.seq (.block start) (partnerLoop c)) s m es z mz :=
    Runs.block_append_iff hne (by simp)
  constructor
  · intro good
    obtain ⟨fs,z,rl,hl,_,_⟩ := partnerLoop_complete (partnerRegs f base) check good t hinv
      (by rw [hzero]; exact Nat.zero_le _)
    rw [hzero, Nat.sub_zero] at hl
    refine ⟨_,z,split.mpr (init.seq rl),?_⟩
    rw [show traceCost (hs ++ fs) = traceCost hs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    unfold BroadcastFrame.linkCheckTicks
    change traceCost fs ≤ f.teams * (extra + f.capacity * (zeroScanBody.slots+1) + 5) + 1 at hl
    omega
  · intro es z mz r
    obtain ⟨v,mv,gs,fs,_,head,tail⟩ := Runs.seq_iff.mp (split.mp r)
    obtain ⟨_,ht,hm⟩ := head.unique_of_deterministic det init
    subst v
    subst mv
    obtain ⟨hm,_,_,ha⟩ := partnerLoop_sound (partnerRegs f base) check hinv hzero tail
    exact ⟨hm,ha⟩

private theorem initCounter {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (m : Memory w) (base : ℕ) (s : Bank w) (h : partnerInv f base s) :
    ∃ t, Runs pub macros (.copy 11 0) s m [tick w] t m ∧ partnerInv f base t ∧ (t 11).val = 0 := by
  refine ⟨_,Runs.localStep m rfl rfl,(partnerRegs f base).counter s h (s 0),?_⟩
  simp only [Function.update_self]
  exact h.1.1

/-- On the unit branch, the exact instruction fragment checks every word in every incident
block, with a common time bound linear in the physical exterior and number of partners. -/
theorem unitLinks_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) :
    NativeLinkCheck pub macros unitLinks s m (f.linkCheckTicks (headerSetup.slots+1) 1)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  let base := (t 19).val
  obtain ⟨z,rc,hv,h0⟩ := initCounter (pub := pub) (macros := macros) f m base t ⟨st,rfl⟩
  apply checkAll f [headerSetup,.copy 11 0] (by decide) s base 1 unitPartner
    (f.ZeroFrom (readings m) 0) (by decide) _ (unitPartner_check f pub macros m base image fit)
  refine ⟨_,z,init.seq rc,?_,hv,h0⟩
  rw [show traceCost (es ++ [tick w]) = traceCost es + 1 from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add_right hi 1

/-- At the evaluation branch's padding pass, register 19 contains the base of the two-way
load table, as read from field 18. All low header registers survive that read. -/
private theorem loadPaddingBase (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (hs : f.Stable (readings s)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros (readFrame 19 62 63 18) s m es t m ∧
      traceCost es ≤ (readFrame 19 62 63 18).slots ∧
      partnerInv f (frameField (readings pub) (readings m) 18) t := by
  have haddr : readings pub 0+18 < 2^w := by
    change (pub 0).val+18 < _
    have := fit.frame
    have := fit.out
    omega
  have safe : (readFrame 19 62 63 18).safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
    omega
  obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
  rw [readFrameFixed] at he
  refine ⟨es,t,r,hc,?_,?_⟩
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩
    simp (config := {decide := true}) [BroadcastFrame.Stable,he,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14]
  · change readings t 19 = _
    simp [he]

/-- The physical padding checker accepts exactly the zero suffixes after the common
header and the two actual table loads at every incident partner. -/
theorem checkPadding_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (base : ℕ) (field : frameField (readings pub) (readings m) 18 = base)
    (room : ∀ i < f.teams, i ≠ f.team →
      pairIndex base f.teams f.team i < 2^w ∧ pairIndex base f.teams i f.team < 2^w)
    (widths : ∀ i < f.teams, i ≠ f.team → f.paddingFrom (readings m) base i ≤ f.capacity) :
    NativeLinkCheck pub macros checkPadding s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  obtain ⟨fs,v,read,hr,hv⟩ := loadPaddingBase f pub macros t m st fit
  rw [field] at hv
  obtain ⟨z,rc,hz,h0⟩ := initCounter (pub := pub) (macros := macros) f m base v hv
  have h := checkAll f [headerSetup, readFrame 19 62 63 18, .copy 11 0] (by decide) s base
    paddingStartBlock.slots paddingPartner
    (fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) (by decide) ?_
    (paddingPartner_check f base pub macros m image fit room widths)
  · exact h
  · refine ⟨_,z,init.seq (read.seq rc),?_,hz,h0⟩
    simp only [traceCost,VPVNP.RAMBuckets.cost_append]
    change traceCost es + (traceCost fs + 1) ≤ headerSetup.slots + ((readFrame 19 62 63 18).slots+1)
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAPaddingSchedule.lean
section

/-! # The zero suffix after both scheduled legs

The native suffix starts after the oriented leg loads of the round-robin allocation. Equation
(7.2) bounds the total length of all scans using just the exterior budget of the current team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Sum of the common header and the two round-robin leg lengths in this physical block. -/
def BroadcastFrame.usedPrefix (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (width : Fin f.teams → Fin f.teams → ℕ) (v : Fin f.teams) : ℕ :=
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  f.header + Routing.legLoad fit.three width u v + Routing.legLoad fit.three width v u

private theorem pairIndex_lt {u v R base w : ℕ} (hu : u < R) (hv : v < R)
    (fit : base+R^2 ≤ 2^w) : pairIndex base R u v < 2^w := by
  have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  unfold pairIndex
  rw [pow_two] at fit
  omega

/-- The table-driven padding start is the ordinary load formula when the prefix table
contains the round-robin schedule of the public transmission list. -/
theorem BroadcastFrame.paddingFrom_eq_usedPrefix {w b : ℕ} (f : BroadcastFrame) (fit : f.Fits w b)
    {width : Fin f.teams → Fin f.teams → ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (tab : AddressTables fit.three width pub mem) (v : Fin f.teams) :
    f.paddingFrom mem (frameField pub mem 18) v = f.usedPrefix fit width v := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  exact congrArg₂ (· + ·) (congrArg (f.header + ·) (tab.total u v)) (tab.total v u)

/-- Correctness of the actual padding instructions on the mathematical routing table:
every position after the header and both oriented legs is zero. -/
theorem checkPadding_schedule {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (width : Fin f.teams → Fin f.teams → ℕ)
    (tables : AddressTables fit.three width (readings pub) (readings m))
    (pairRoom : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w)
    (allocated : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity) :
    NativeLinkCheck pub macros checkPadding s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ v : Fin f.teams, v.val ≠ f.team → f.ZeroFrom (readings m) (f.usedPrefix fit width v) v) := by
  let base := frameField (readings pub) (readings m) 18
  have spec (v : Fin f.teams) : f.paddingFrom (readings m) base v = f.usedPrefix fit width v :=
    f.paddingFrom_eq_usedPrefix fit tables v
  have h := checkPadding_check f pub macros s m image fit base rfl
    (fun _ hi _ => ⟨pairIndex_lt fit.own hi pairRoom,pairIndex_lt hi fit.own pairRoom⟩)
    (fun i hi hne => (spec ⟨i,hi⟩).le.trans (allocated ⟨i,hi⟩ hne))
  constructor
  · intro valid
    exact h.complete fun i hi hne => (spec ⟨i,hi⟩).symm ▸ valid ⟨i,hi⟩ hne
  · intro es t mt run
    obtain ⟨hm,ho⟩ := h.sound run
    exact ⟨hm,fun v hne => spec v ▸ ho v v.isLt hne⟩

/-- With the actual rounded per-partner field width, the number of scan ticks is linear in
the exterior budget of (7.2) and the team count, independently of literal or pin lengths. -/
theorem BroadcastFrame.linkCheckTicks_le_exterior (f : BroadcastFrame) (ξ : ℝ) (n setup extra : ℕ)
    (hlink : f.link = TeamScales.link ξ f.teams n) :
    f.linkCheckTicks setup extra ≤ (setup+extra+(zeroScanBody.slots+1)+6) *
      (TeamScales.exterior ξ f.processors n + f.teams+1) := by
  let X := TeamScales.exterior ξ f.processors n
  let nbits := TeamScales.width n (1-ξ)
  let total := X+f.teams+1
  let perBit := zeroScanBody.slots+1
  have hcap : f.teams*f.capacity ≤ X := by
    change f.teams*(f.link*f.processors) ≤ f.processors*nbits
    have h := Nat.div_mul_le_self nbits f.teams
    change f.link = nbits/f.teams at hlink
    rw [hlink]
    calc
      _ = f.processors * (nbits/f.teams*f.teams) := by ring
      _ ≤ f.processors * nbits := Nat.mul_le_mul_left _ h
  have hsetup := Nat.le_mul_of_pos_right (setup+1) (Nat.zero_lt_succ (X+f.teams))
  have hteam : (extra+5)*f.teams ≤ (extra+5)*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  have hbits : perBit*(f.teams*f.capacity) ≤ perBit*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  calc
    f.linkCheckTicks setup extra = (setup+1) + (extra+5)*f.teams + perBit*(f.teams*f.capacity) := by
      simp only [BroadcastFrame.linkCheckTicks,perBit]
      ring
    _ ≤ (setup+1)*total + (extra+5)*total + perBit*total :=
      Nat.add_le_add (Nat.add_le_add hsetup hteam) hbits
    _ = _ := by change _ = (setup+extra+perBit+6)*total; ring

end RoutingISA

end BorderVNP
end Computability
end OAI

end
