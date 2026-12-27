-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.MachineLookup
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals

-- OAI/LinearAlgebra/SpectralBooks/SignedWitness.lean
section

/-! # The signed universal witness polynomial

Section 2 of *An explicit VNP family requires superpolynomial border circuit size over
every field* leaves the choice of a self-delimiting binary encoding of multitape programs
open. Here the header `1^k 0` gives the length of the program body. Within the body, all
natural numbers use unary notation with a zero terminator. The body gives the number of
work tapes, the number of transition rules, and the rules themselves. An instruction
contains precisely one work-tape entry per tape. This is a finite transition table that a
universal machine can scan at each simulated step.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SignedMachine

namespace ProgramCode

private abbrev Parser := StateT (List Bool) Option

/-- The code for a natural number is a run of ones followed by a zero. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

private def readNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: tail => some (0, tail)
  | true :: tail => do
    let (n, rest) ← readNat tail
    pure (n + 1, rest)

private def natField : Parser ℕ := readNat

private def readFields {α : Type} (field : Parser α) : ℕ → Parser (List α)
  | 0 => pure []
  | n + 1 => do
    let a ← field
    let rest ← readFields field n
    pure (a :: rest)

private def three {α : Type} (a b c : α) : Parser α := do
  match ← natField with
  | 0 => pure a
  | 1 => pure b
  | 2 => pure c
  | _ => failure

private def symbol : Parser Symbol := three .blank .zero .one
private def direction : Parser Direction := three .left .stay .right

private def transition (tapes : ℕ) : Parser Transition := do
  let state ← natField
  let move ← direction
  let tapeMoves ← readFields (Prod.mk <$> symbol <*> direction) tapes
  pure ⟨state, move, tapeMoves⟩

private def action (tapes : ℕ) : Parser Action := do
  match ← natField with
  | 0 => return .halt (← three .zero .pos .neg)
  | 1 => return .step (← transition tapes)
  | 2 => return .branch (← transition tapes) (← transition tapes)
  | _ => failure

private def rule (tapes : ℕ) : Parser Rule := do
  return ⟨← natField, ← symbol, ← readFields symbol tapes, ← action tapes⟩

private def table (tapes : ℕ) : Parser (List Rule) := do
  let count ← natField
  let rules ← readFields (rule tapes) count
  guard (rules.map (fun r => (r.state, r.inputSymbol, r.workSymbols))).Nodup
  pure rules

/-- Check that the entire program body is one well-formed table. -/
def decodeBody (body : List Bool) : Option Program := do
  let (tapes, fields) ← readNat body
  let (rules, rest) ← (table tapes).run fields
  guard rest.isEmpty
  pure ⟨tapes, rules⟩

/-- Read the initial program while retaining all bits as input to the simulation. -/
def decode (bits : List Bool) : Option Program := do
  let (k, rest) ← readNat bits
  guard (k ≤ rest.length)
  decodeBody (rest.take k)

private theorem readNat_unary_append (n : ℕ) (tail : List Bool) :
    readNat (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readNat (true :: (unary n ++ tail)) = _
    simp [readNat, ih]

/-- Appending any data after a framed program preserves the decoded program. -/
theorem decode_frame_append (body data : List Bool) :
    decode (unary body.length ++ (body ++ data)) = decodeBody body := by
  simp [decode, readNat_unary_append]

private def symbolBits : Symbol → List Bool
  | .blank => unary 0
  | .zero => unary 1
  | .one => unary 2

private def directionBits : Direction → List Bool
  | .left => unary 0
  | .stay => unary 1
  | .right => unary 2

private def outputBits : Output → List Bool
  | .zero => unary 0
  | .pos => unary 1
  | .neg => unary 2

private def moveBits (m : Symbol × Direction) : List Bool := symbolBits m.1 ++ directionBits m.2

private def transitionBits (t : Transition) : List Bool :=
  unary t.state ++ directionBits t.inputMove ++ t.workMoves.flatMap moveBits

private def actionBits : Action → List Bool
  | .halt out => unary 0 ++ outputBits out
  | .step t => unary 1 ++ transitionBits t
  | .branch s t => unary 2 ++ transitionBits s ++ transitionBits t

private def ruleBits (r : Rule) : List Bool :=
  unary r.state ++ symbolBits r.inputSymbol ++ r.workSymbols.flatMap symbolBits ++ actionBits r.action

private def bodyBits (p : Program) : List Bool :=
  unary p.workTapes ++ unary p.table.length ++ p.table.flatMap ruleBits

/-- Write a self-delimiting program prefix. -/
def encode (p : Program) : List Bool := unary (bodyBits p).length ++ bodyBits p

/-- Each transition acts on exactly the specified number of work tapes. -/
def ActionArity (k : ℕ) : Action → Prop
  | .halt _ => True
  | .step t => t.workMoves.length = k
  | .branch s t => s.workMoves.length = k ∧ t.workMoves.length = k

/-- A deterministic transition-table lookup, with one test and one update per work tape. -/
def WellFormed (p : Program) : Prop :=
  (p.table.map (fun r => (r.state, r.inputSymbol, r.workSymbols))).Nodup ∧
  ∀ r ∈ p.table, r.workSymbols.length = p.workTapes ∧ ActionArity p.workTapes r.action

private abbrev Reads {α : Type} (f : Parser α) (bits : List Bool) (a : α) : Prop :=
  ∀ rest, f.run (bits ++ rest) = some (a, rest)

private theorem reads_nat (n : ℕ) (rest : List Bool) :
    natField.run (unary n ++ rest) = some (n, rest) := readNat_unary_append n rest

private theorem reads_symbol (s : Symbol) : Reads symbol (symbolBits s) s := by
  cases s <;> exact fun _ => rfl

private theorem reads_direction (d : Direction) : Reads direction (directionBits d) d := by
  cases d <;> exact fun _ => rfl

private theorem reads_output (o : Output) : Reads (three .zero .pos .neg) (outputBits o) o := by
  cases o <;> exact fun _ => rfl

private theorem reads_fields {α : Type} {field : Parser α} {bits : α → List Bool} (xs : List α)
    (h : ∀ x ∈ xs, Reads field (bits x) x) :
    Reads (readFields field xs.length) (xs.flatMap bits) xs := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro rest
    simp [readFields, List.append_assoc, StateT.run_bind, h x (by simp),
      ih (fun a ha => h a (by simp [ha]))]

private theorem reads_move (m : Symbol × Direction) :
    Reads (Prod.mk <$> symbol <*> direction) (moveBits m) m := by
  intro rest
  simp [moveBits, List.append_assoc, StateT.run_seq, StateT.run_map, reads_symbol,
    reads_direction]

private theorem reads_transition {k : ℕ} (t : Transition) (ht : t.workMoves.length = k) :
    Reads (transition k) (transitionBits t) t := by
  subst k
  intro rest
  simp [transition, transitionBits, List.append_assoc, StateT.run_bind, reads_nat,
    reads_direction, reads_fields _ (fun x _ => reads_move x)]

private theorem reads_action {k : ℕ} (a : Action) (ha : ActionArity k a) :
    Reads (action k) (actionBits a) a := by
  intro rest
  cases a with
  | halt o =>
    simp [action, actionBits, List.append_assoc, StateT.run_bind, reads_nat,
      reads_output]
  | step t =>
    simp [action, actionBits, List.append_assoc, StateT.run_bind, reads_nat,
      reads_transition t ha]
  | branch s t =>
    simp [action, actionBits, List.append_assoc, StateT.run_bind, reads_nat,
      reads_transition s ha.1, reads_transition t ha.2]

private theorem reads_rule {k : ℕ} (r : Rule)
    (hr : r.workSymbols.length = k ∧ ActionArity k r.action) :
    Reads (rule k) (ruleBits r) r := by
  obtain ⟨rfl, ha⟩ := hr
  intro rest
  simp [rule, ruleBits, List.append_assoc, StateT.run_bind, reads_nat,
    reads_symbol, reads_fields _ (fun x _ => reads_symbol x), reads_action r.action ha]

/-- Every well-formed program is represented and can be followed by arbitrary input data. -/
theorem decode_encode_append (p : Program) (hp : WellFormed p) (data : List Bool) :
    decode (encode p ++ data) = some p := by
  have ht := reads_fields p.table (fun r hr => reads_rule r (hp.2 r hr)) []
  simp only [List.append_nil] at ht
  rw [encode, List.append_assoc, decode_frame_append]
  simp [decodeBody, bodyBits, List.append_assoc, readNat_unary_append, table, reads_nat,
    StateT.run_bind, ht, hp.1]

private theorem readNat_length {bits rest : List Bool} {k : ℕ}
    (h : readNat bits = some (k, rest)) : k + 1 + rest.length = bits.length := by
  induction bits generalizing k rest with
  | nil => simp [readNat] at h
  | cons b bs ih =>
    cases b with
    | false =>
      obtain ⟨rfl, rfl⟩ := (by simpa [readNat] using h : 0 = k ∧ bs = rest)
      simp [Nat.add_comm]
    | true =>
      cases h' : readNat bs with
      | none => simp [readNat, h'] at h
      | some pair =>
        obtain ⟨m, tail⟩ := pair
        simp [readNat, h'] at h
        have := ih h'
        obtain ⟨rfl, rfl⟩ := h
        simp
        omega

private theorem readFields_length {α : Type} (field : Parser α) {n : ℕ}
    {bits rest : List Bool} {xs : List α}
    (h : (readFields field n).run bits = some (xs, rest)) : xs.length = n := by
  induction n generalizing bits xs with
  | zero =>
    change some ([], bits) = some (xs, rest) at h
    cases h
    rfl
  | succ n ih =>
    change (do
      let (a, mid) ← field.run bits
      let (ys, tail) ← (readFields field n).run mid
      return (a :: ys, tail)) = _ at h
    cases he : field.run bits with
    | none => simp [he] at h
    | some pair =>
      obtain ⟨a, mid⟩ := pair
      cases hy : (readFields field n).run mid with
      | none => simp [he, hy] at h
      | some pair =>
        obtain ⟨ys, tail⟩ := pair
        simp [he, hy] at h
        rcases h with ⟨rfl, rfl⟩
        simp [ih hy]

private theorem table_bound {k : ℕ} {bits rest : List Bool} {rs : List Rule}
    (h : (table k).run bits = some (rs, rest)) : rs.length ≤ bits.length := by
  simp only [table, natField, StateT.run_bind] at h
  change (do
    let p ← readNat bits
    let q ← (readFields (rule k) p.1).run p.2
    let u ← (guard (q.1.map (fun (r : Rule) => (r.state, r.inputSymbol, r.workSymbols))).Nodup :
      Parser Unit).run q.2
    pure (q.1, u.2)) = _ at h
  cases he : readNat bits with
  | none => simp [he] at h
  | some pair =>
    obtain ⟨m, mid⟩ := pair
    cases hr : (readFields (rule k) m).run mid with
    | none => simp [he, hr] at h
    | some pair =>
      obtain ⟨rows, tail⟩ := pair
      have hlen := readFields_length _ hr
      have hbound := readNat_length he
      by_cases hv : (rows.map (fun r => (r.state, r.inputSymbol, r.workSymbols))).Nodup
      · simp [he, hr, guard, hv] at h
        obtain ⟨rfl, rfl⟩ := h
        omega
      · simp [he, hr, guard, hv] at h

/-- The tape count and the number of transition rules of a decoded program are both
bounded by the whole input length. -/
theorem decode_size_bounds {bits : List Bool} {p : Program} (h : decode bits = some p) :
    p.workTapes ≤ bits.length ∧ p.table.length ≤ bits.length := by
  cases hn : readNat bits with
  | none => simp [decode, hn] at h
  | some frame =>
    obtain ⟨len, rest⟩ := frame
    by_cases hlen : len ≤ rest.length
    · simp [decode, hn, hlen] at h
      cases ht : readNat (rest.take len) with
      | none => simp [decodeBody, ht] at h
      | some fields =>
        obtain ⟨k, data⟩ := fields
        cases hr : (table k).run data with
        | none => simp [decodeBody, ht, hr] at h
        | some result =>
          obtain ⟨rs, rem⟩ := result
          cases rem with
          | nil =>
            simp [decodeBody, ht, hr] at h
            subst p
            have hk := readNat_length ht
            have hrule := table_bound hr
            have hl := readNat_length hn
            simp at hk
            change k ≤ bits.length ∧ rs.length ≤ bits.length
            omega
          | cons => simp [decodeBody, ht, hr] at h
    · simp [decode, hn, hlen] at h

/-- Every configuration reached before the signed-witness clock expires occupies only
polynomially many tape cells, also when the program and its tape count vary with its input. -/
theorem reachable_cells_le {bits : List Bool} {p : Program} {t : ℕ} {c : Config}
    (hp : decode bits = some p) (h : p.Reachable bits t c) (ht : t ≤ bits.length ^ 100) :
    c.cells ≤ max 1 bits.length + bits.length ^ 100 + bits.length * (1 + bits.length ^ 100) :=
  h.cells_le.trans (Nat.add_le_add (Nat.add_le_add_left ht _) (Nat.mul_le_mul
    (decode_size_bounds hp).1 (Nat.add_le_add_left ht 1)))

/-- A single interpreted transition checks at most quadratically many work symbols. -/
theorem lookup_comparisons_le {bits : List Bool} {p : Program} {t : ℕ} {c : Config}
    (hp : decode bits = some p) (h : p.Reachable bits t c) :
    (scanRules c p.table).2 ≤ bits.length ^ 2 := by
  rw [pow_two]
  obtain ⟨hk, hr⟩ := decode_size_bounds hp
  exact (scanRules_spec _ _).2.trans (Nat.mul_le_mul hr (h.tape_bounds.1.le.trans hk))

/-- All successor states fit the indicated bound. Halting programs have no successors. -/
def ActionStateBound (bound : ℕ) : Action → Prop
  | .halt _ => True
  | .step t => t.state ≤ bound
  | .branch s t => s.state ≤ bound ∧ t.state ≤ bound

private theorem flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h _ (by simp)) (ih (fun b hb => h _ (by simp [hb])))).trans_eq
      (Nat.add_comm ..)

private theorem symbolBits_length_le (s : Symbol) : (symbolBits s).length ≤ 3 := by
  cases s <;> decide

private theorem directionBits_length_le (d : Direction) : (directionBits d).length ≤ 3 := by
  cases d <;> decide

private theorem transitionBits_length_oneTape {bound : ℕ} (t : Transition)
    (h : t.workMoves.length = 1) (hs : t.state ≤ bound) : (transitionBits t).length ≤ bound + 10 := by
  have hm := flatMap_length_le t.workMoves moveBits 6 (fun m _ => by
    have hd := directionBits_length_le m.2
    have hw := symbolBits_length_le m.1
    simpa only [moveBits, List.length_append] using Nat.add_le_add hw hd)
  rw [h, one_mul] at hm
  have hd := directionBits_length_le t.inputMove
  simp only [transitionBits, List.length_append, unary, List.length_replicate,
    List.length_cons, List.length_nil] at *
  omega

private theorem actionBits_length_oneTape {bound : ℕ} (a : Action)
    (h : ActionArity 1 a) (hs : ActionStateBound bound a) :
    (actionBits a).length ≤ 2 * bound + 23 := by
  cases a with
  | halt o =>
    cases o <;> simp [actionBits, outputBits, unary]
  | step t =>
    have := transitionBits_length_oneTape t h hs
    simp [actionBits, unary]
    omega
  | branch s t =>
    have := transitionBits_length_oneTape s h.1 hs.1
    have := transitionBits_length_oneTape t h.2 hs.2
    simp [actionBits, unary]
    omega

/-- The unary encoding of a one-work-tape program is linear in the table length for a
fixed bound on state names. The bound includes both the rules and their destinations. -/
theorem encode_length_oneTape_le (p : Program) (bound : ℕ) (hk : p.workTapes = 1)
    (hp : WellFormed p) (h : ∀ r ∈ p.table, r.state ≤ bound ∧ ActionStateBound bound r.action) :
    (encode p).length ≤ (p.table.length + 1) * (8 * bound + 100) := by
  have hrows := flatMap_length_le p.table ruleBits (3 * bound + 30) (by
    intro r hr
    obtain ⟨hw, ha⟩ := hp.2 r hr
    rw [hk] at hw ha
    obtain ⟨hs, hu⟩ := h r hr
    have hhead := symbolBits_length_le r.inputSymbol
    have hwork := flatMap_length_le r.workSymbols symbolBits 3 (fun s _ => symbolBits_length_le s)
    rw [hw, one_mul] at hwork
    have hact := actionBits_length_oneTape r.action ha hu
    simp only [ruleBits, unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega)
  simp only [encode, bodyBits, unary, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, hk]
  rw [Nat.mul_add] at hrows ⊢
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm p.table.length] at hrows ⊢
  omega

end ProgramCode

/-- The integer path sum of the program at the start of `x`, with the clock `n^100`. -/
def signedWitness {n : ℕ} (x : Fin n → Bool) : ℤ :=
  let bits := List.ofFn x
  match ProgramCode.decode bits with
  | none => 0
  | some p => pathSum p bits (n ^ 100)

theorem abs_signedWitness_le {n : ℕ} (x : Fin n → Bool) :
    |signedWitness x| ≤ (2 : ℤ) ^ (n ^ 100) := by
  simp only [signedWitness]
  split
  · simp
  · apply abs_pathSum_le

/-- Deterministic signed verifier, with exactly as many guess bits as clock steps. -/
def signedVerifier {n : ℕ} (x : Fin n → Bool) (guesses : Fin (n ^ 100) → Bool) : Output :=
  let bits := List.ofFn x
  match ProgramCode.decode bits with
  | none => .zero
  | some p => paddedOutput p.next (n ^ 100) (p.initial bits) guesses

/-- Unused guesses are required to be zero, so padding does not change the multiplicity of paths. -/
theorem signedWitness_eq_sum_verifier {n : ℕ} (x : Fin n → Bool) :
    signedWitness x = ∑ guesses, (signedVerifier x guesses).value := by
  unfold signedWitness signedVerifier
  dsimp only
  cases h : ProgramCode.decode (List.ofFn x) with
  | none => simp [Output.value]
  | some p => exact (sum_paddedRun p.next (n ^ 100) (p.initial _) (le_refl _)).symm

/-- The explicit comparison family `P_n^*`, with its integral coefficients mapped to `R`. -/
noncomputable def signedWitnessPolynomial (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n × Bool) R :=
  ∑ x : Fin n → Bool, MvPolynomial.C (signedWitness x : R) *
    ∏ i, MvPolynomial.X (i, x i)

theorem signedWitnessPolynomial_isHomogeneous (R : Type*) [CommRing R] (n : ℕ) :
    (signedWitnessPolynomial R n).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro x _
  apply MvPolynomial.IsHomogeneous.C_mul
  simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
    (fun i => MvPolynomial.X (R := R) (i, x i)) (fun _ => 1)
    (fun i _ => MvPolynomial.isHomogeneous_X R (i, x i))

/-- Selecting one variable in each pair recovers the associated signed path sum. -/
theorem eval_signedWitnessPolynomial (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → Bool) :
    MvPolynomial.eval (fun p : Fin n × Bool => if p.2 = x p.1 then 1 else 0)
      (signedWitnessPolynomial R n) = (signedWitness x : R) := by
  classical
  rw [signedWitnessPolynomial, map_sum, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    have h : (∏ i, (if y i = x i then (1 : R) else 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
    rw [h, mul_zero]
  · simp

/-- Specialization to a field (or ring) takes the coefficient-wise image of the integral family. -/
theorem map_signedWitnessPolynomial (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (signedWitnessPolynomial ℤ n) =
    signedWitnessPolynomial R n := by
  simp [signedWitnessPolynomial]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramTable.lean
section

/-! # Bounded transition tables for the signed universal machine -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

/-- One candidate transition, padded to the input length. -/
structure Move (n : ℕ) where
  state : Fin (n+1)
  inputMove : Direction
  work : Fin n → Symbol × Direction

/-- Kind zero halts, kind one steps, kind two branches. -/
structure Row (n : ℕ) where
  state : Fin (n+1)
  input : Symbol
  reads : Fin n → Symbol
  kind : Fin 3
  out : Output
  next : Bool → Move n

structure Table (n : ℕ) where
  tapes : Fin (n+1)
  rows : Fin (n+1)
  row : Fin n → Row n

/-- Read the active prefix of a padded array. -/
def activeList {α : Type*} {n : ℕ} (k : Fin (n+1)) (v : Fin n → α) : List α :=
  List.ofFn fun i : Fin k.val ↦ v (i.castLE (Nat.le_of_lt_succ k.isLt))

def Move.transition {n : ℕ} (m : Move n) (tapes : Fin (n+1)) : Transition :=
  ⟨m.state, m.inputMove, activeList tapes m.work⟩

def Row.action {n : ℕ} (r : Row n) (tapes : Fin (n+1)) : Action :=
  if r.kind = 0 then .halt r.out
  else if r.kind = 1 then .step ((r.next false).transition tapes)
  else .branch ((r.next false).transition tapes) ((r.next true).transition tapes)

def Row.rule {n : ℕ} (r : Row n) (tapes : Fin (n+1)) : Rule :=
  ⟨r.state, r.input, activeList tapes r.reads, r.action tapes⟩

def Table.program {n : ℕ} (t : Table n) : Program :=
  ⟨t.tapes, activeList t.rows fun i ↦ (t.row i).rule t.tapes⟩

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramLookupSpec.lean
section

/-! # Priority semantics of a bounded transition table -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram
open SignedMachine

private instance : LawfulBEq Symbol where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by intro a b; cases a <;> cases b <;> decide

def keyMatch {n : ℕ} (t : Table n) (q : Fin (n+1)) (a : Symbol) (w : Fin n → Symbol)
    (i : Fin n) : Bool :=
  decide (i.val < t.rows.val ∧ (t.row i).state = q ∧ (t.row i).input = a ∧
    ∀ j : Fin n, j.val < t.tapes.val → (t.row i).reads j = w j)

/-- First active row agreeing with every active head read. -/
def firstRow {n : ℕ} (t : Table n) (q : Fin (n+1)) (a : Symbol) (w : Fin n → Symbol) :
    Option (Fin n) := (List.ofFn (id : Fin n → Fin n)).find? (keyMatch t q a w)

private theorem find_masked {k n : ℕ} (h : k ≤ n) (f : Fin n → Bool) :
    (List.ofFn (id : Fin n → Fin n)).find? (fun i => decide (i.val < k) && f i) =
      (List.ofFn (fun i : Fin k => i.castLE h)).find? f := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.ofFn_add, List.find?_append]
  have hnone : (List.ofFn fun i : Fin s => i.natAdd k).find?
      (fun i => decide (i.val < k) && f i) = none := by
    rw [List.find?_eq_none]
    intro i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    simp
  simp only [id_eq, hnone, Option.or_none]
  apply List.find?_congr
  intro i hi
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
  simp

private theorem activeList_eq_iff {n : ℕ} {α : Type*} (k : Fin (n+1)) (f g : Fin n → α) :
    activeList k f = activeList k g ↔ ∀ j, j.val < k.val → f j = g j := by
  rw [activeList, activeList, List.ofFn_inj, funext_iff]
  constructor
  · intro h j hj
    exact h ⟨j.val, hj⟩
  · intro h j
    exact h (j.castLE (Nat.le_of_lt_succ k.isLt)) j.isLt

/-- The index search reproduces the machine interpreter's first matching action.
No distinct-key assumption is needed. -/
theorem firstRow_action {n : ℕ} (t : Table n) (q : Fin (n+1)) (a : Symbol) (w : Fin n → Symbol) :
    (t.program.table.find? (fun r => r.state == q.val && r.inputSymbol == a &&
      r.workSymbols == activeList t.tapes w)).map Rule.action =
    (firstRow t q a w).map (fun i => (t.row i).action t.tapes) := by
  let f (i : Fin n) := (t.row i).state == q && (t.row i).input == a &&
    activeList t.tapes (t.row i).reads == activeList t.tapes w
  have hm (i : Fin n) : keyMatch t q a w i = (decide (i.val < t.rows.val) && f i) := by
    apply Bool.eq_iff_iff.mpr
    simp [keyMatch, f, activeList_eq_iff, and_assoc]
  let ids := activeList t.rows (id : Fin n → Fin n)
  have hrows : t.program.table = ids.map (fun i => (t.row i).rule t.tapes) := by
    simp [ids, Table.program, activeList, List.map_ofFn, Function.comp_def]
  have hid : firstRow t q a w = ids.find? f := by
    unfold firstRow
    simp_rw [hm]
    exact find_masked (Nat.le_of_lt_succ t.rows.isLt) f
  rw [hrows, List.find?_map, Option.map_map, hid]
  have hkey (i : Fin n) : (((t.row i).rule t.tapes).state == q.val &&
      ((t.row i).rule t.tapes).inputSymbol == a &&
      ((t.row i).rule t.tapes).workSymbols == activeList t.tapes w) = f i := by
    apply Bool.eq_iff_iff.mpr
    simp [Row.rule, f, Fin.ext_iff]
  simp only [Function.comp_def, hkey]
  rfl

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedProgram/SignedProgramUnary.lean
section

/-! # Unique prefix witnesses for a padded sequence of unary fields

Each enabled slot consumes a run of ones and its terminating zero. Disabled
slots leave the input cursor fixed. The last cursor is the first payload bit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Unary

variable {n s : ℕ}

abbrev Slot (n : ℕ) := Option (Fin (n+1))

def emit : Slot n → List Bool
  | none => []
  | some v => ProgramCode.unary v.val

def serialize (f : Fin s → Slot n) := (List.ofFn f).flatMap emit

/-- One enabled or disabled field at the cursor. -/
def Step (x : Fin n → Bool) (b e : Fin (n+1)) (f : Slot n) : Prop :=
  e.val = b.val + (emit f).length ∧ emit f <+: (List.ofFn x).drop b.val

/-- One local cursor transition for each slot and a prescribed first cursor. -/
def Trace (x : Fin n → Bool) (b : Fin (n+1)) (f : Fin s → Slot n)
    (e : Fin (s+1) → Fin (n+1)) : Prop :=
  e 0 = b ∧ ∀ i, Step x (e i.castSucc) (e i.succ) (f i)

private theorem prefix_append {α : Type*} {l m x : List α} :
    l ++ m <+: x ↔ l <+: x ∧ m <+: x.drop l.length := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [List.append_assoc, List.drop_left]
    exact ⟨List.prefix_append _ _, List.prefix_append _ _⟩
  · rintro ⟨⟨t,rfl⟩, ht⟩
    rw [List.drop_left] at ht
    obtain ⟨u,rfl⟩ := ht
    exact ⟨u, List.append_assoc _ _ _⟩

private theorem split_trace (x : Fin n → Bool) (b : Fin (n+1)) (f : Fin (s+1) → Slot n)
    (e : Fin (s+2) → Fin (n+1)) :
    Trace x b f e ↔ e 0 = b ∧ Step x b (Fin.tail e 0) (f 0) ∧
      Trace x (Fin.tail e 0) (Fin.tail f) (Fin.tail e) := by
  constructor
  · rintro ⟨h,hs⟩
    exact ⟨h, by simpa [Fin.tail, ← h] using hs 0, rfl, fun i => hs i.succ⟩
  · rintro ⟨h,hs,ht⟩
    refine ⟨h, Fin.cases ?_ (fun i => ht.2 i)⟩
    simpa [h, Fin.tail] using hs

theorem serialize_succ (f : Fin (s+1) → Slot n) :
    serialize f = emit (f 0) ++ serialize (Fin.tail f) := by
  unfold serialize
  rw [List.ofFn_succ (f := f), List.flatMap_cons]
  rfl

/-- The final cursor records the header and body length consumed so far. -/
theorem last_cursor {x : Fin n → Bool} {b : Fin (n+1)} {f : Fin s → Slot n}
    {e : Fin (s+1) → Fin (n+1)} (h : Trace x b f e) :
    (e (Fin.last s)).val = b.val + (serialize f).length := by
  induction s generalizing b with
  | zero => simpa [serialize] using congrArg Fin.val h.1
  | succ s ih =>
    obtain ⟨_, hf, ht⟩ := (split_trace x b f e).mp h
    have hh := ih ht
    change (e (Fin.last (s+1))).val = _ at hh
    rw [serialize_succ, List.length_append, ← Nat.add_assoc, ← hf.1]
    exact hh

theorem trace_unique {x : Fin n → Bool} {b : Fin (n+1)} {f : Fin s → Slot n}
    {e e' : Fin (s+1) → Fin (n+1)} (h : Trace x b f e) (h' : Trace x b f e') : e = e' := by
  induction s generalizing b with
  | zero => funext i; simpa [Fin.eq_zero i] using h.1.trans h'.1.symm
  | succ s ih =>
    obtain ⟨e0,hf,ht⟩ := (split_trace x b f e).mp h
    obtain ⟨e0',hf',ht'⟩ := (split_trace x b f e').mp h'
    have hstep : Fin.tail e' 0 = Fin.tail e 0 := Fin.ext (hf'.1.trans hf.1.symm)
    rw [hstep] at ht'
    have hh := ih ht ht'
    funext j
    exact Fin.cases (e0.trans e0'.symm) (fun i => congrFun hh i) j

theorem exists_trace_iff (x : Fin n → Bool) (b : Fin (n+1)) (f : Fin s → Slot n) :
    (∃ e, Trace x b f e) ↔ serialize f <+: (List.ofFn x).drop b.val := by
  induction s generalizing b with
  | zero => exact ⟨fun _ => by simp [serialize], fun _ => ⟨fun _ => b, rfl, fun i => i.elim0⟩⟩
  | succ s ih =>
    rw [serialize_succ, prefix_append]
    constructor
    · rintro ⟨e,he⟩
      obtain ⟨_, ⟨hlen,hpre⟩, htail⟩ := (split_trace x b f e).mp he
      refine ⟨hpre, ?_⟩
      rw [List.drop_drop, ← hlen]
      exact (ih _ _).mp ⟨_, htail⟩
    · rintro ⟨hpre,ht⟩
      have hbound := hpre.length_le
      simp only [List.length_drop, List.length_ofFn] at hbound
      let nxt : Fin (n+1) := ⟨b.val + (emit (f 0)).length, by have := b.isLt; omega⟩
      rw [List.drop_drop] at ht
      obtain ⟨es,hes⟩ := (ih nxt (Fin.tail f)).mpr ht
      refine ⟨Fin.cons b es, (split_trace x b f _).mpr ?_⟩
      simp only [Fin.tail_cons, Fin.cons_zero, hes.1]
      exact ⟨trivial, ⟨rfl,hpre⟩, hes⟩

/-- For any initial offset the cursor witnesses exist exactly when the serialization
is a prefix of the remaining input. When they exist every cursor is determined. -/
theorem existsUnique_trace_iff (x : Fin n → Bool) (b : Fin (n+1)) (f : Fin s → Slot n) :
    (∃! e, Trace x b f e) ↔ serialize f <+: (List.ofFn x).drop b.val := by
  rw [← exists_trace_iff]
  exact ⟨ExistsUnique.exists, fun ⟨e,he⟩ => ⟨e,he,fun _ h' => trace_unique h' he⟩⟩

theorem existsUnique_prefix (x : Fin n → Bool) (f : Fin s → Slot n) :
    (∃! e, Trace x 0 f e) ↔ serialize f <+: List.ofFn x := by
  simpa only [Fin.val_zero, List.drop_zero] using existsUnique_trace_iff x 0 f

/-- A one-hot cursor row starts at zero. An active current cursor reads a
matching field and forces every bit of its successor row. -/
def LocalCheck (x : Fin n → Bool) (f : Fin s → Slot n)
    (mark : Fin (s+1) → Fin (n+1) → Prop) : Prop :=
  (∀ j, mark 0 j ↔ j = 0) ∧ ∀ i, ∃ b e, mark i.castSucc b ∧ Step x b e (f i) ∧
    ∀ j, mark i.succ j ↔ j = e

theorem localCheck_iff (x : Fin n → Bool) (f : Fin s → Slot n)
    (mark : Fin (s+1) → Fin (n+1) → Prop) :
    LocalCheck x f mark ↔ ∃ e, Trace x 0 f e ∧ ∀ i j, mark i j ↔ j = e i := by
  constructor
  · rintro ⟨hz, hs⟩
    have h : ∀ i, ∃ b, ∀ j, mark i j ↔ j = b := by
      refine Fin.cases ⟨0,hz⟩ (fun i => ?_)
      obtain ⟨_,e,_,_,he⟩ := hs i
      exact ⟨e,he⟩
    choose e he using h
    refine ⟨e, ⟨?_, fun i => ?_⟩, he⟩
    · exact ((he 0 0).mp ((hz 0).mpr rfl)).symm
    · obtain ⟨b,e',hb,hstep,he'⟩ := hs i
      rwa [← (he _ b).mp hb, ← (he _ e').mp ((he' e').mpr rfl)]
  · rintro ⟨e,ht,he⟩
    refine ⟨fun j => by simpa only [ht.1] using he 0 j, fun i =>
      ⟨_, _, (he _ _).mpr rfl, ht.2 i, he _⟩⟩

/-- Among all Boolean endpoint arrays, precisely the canonical one can pass. -/
theorem existsUnique_marks_iff (x : Fin n → Bool) (f : Fin s → Slot n) :
    (∃! m : Fin (s+1) → Fin (n+1) → Bool, LocalCheck x f (fun i j => m i j = true)) ↔
      serialize f <+: List.ofFn x := by
  constructor
  · rintro ⟨m,hm,_⟩
    obtain ⟨e,he,_⟩ := (localCheck_iff _ _ _).mp hm
    simpa only [Fin.val_zero, List.drop_zero] using (exists_trace_iff x 0 f).mp ⟨e,he⟩
  · intro hp
    obtain ⟨e,he,hu⟩ := (existsUnique_prefix x f).mpr hp
    refine ⟨fun i j => decide (j = e i), (localCheck_iff _ _ _).mpr ⟨e,he,by simp⟩, ?_⟩
    intro m hm
    obtain ⟨e',he',hh⟩ := (localCheck_iff _ _ _).mp hm
    obtain rfl := hu _ he'
    funext i j
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hh i j

end SignedProgram.Unary

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchPruneAlgebra.lean
section

/-!
# Contractions of one- and two-input tables

These identities implement pruning a labelled tree by summing a constant branch and
absorbing linear maps into a neighbouring vertex. All dimensions may vary independently.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

abbrev LinTable (K : Type*) (q i : ℕ) := Fin q → Fin i → K
abbrev TriTable (K : Type*) (q i j : ℕ) := Fin q → Fin i → Fin j → K

variable {K : Type*} [CommSemiring K] {q i j k l p : ℕ}

def linEval (M : LinTable K q i) (v : Fin i → K) (o : Fin q) : K :=
  ∑ a, M o a * v a

def triEval (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) (o : Fin q) : K :=
  ∑ a, ∑ b, B o a b * v a * w b

def linComp (M : LinTable K q i) (N : LinTable K i j) : LinTable K q j :=
  fun o a ↦ ∑ c, M o c * N c a

def linId (q : ℕ) : LinTable K q q :=
  fun o a ↦ if a = o then 1 else 0

def triLeftScalar (B : TriTable K q i j) (v : Fin i → K) : LinTable K q j :=
  fun o b ↦ ∑ a, B o a b * v a

def triRightScalar (B : TriTable K q i j) (w : Fin j → K) : LinTable K q i :=
  fun o a ↦ ∑ b, B o a b * w b

def triPrecomp (B : TriTable K q i j) (M : LinTable K i k) (N : LinTable K j l) :
    TriTable K q k l :=
  fun o a b ↦ ∑ c, ∑ d, B o c d * M c a * N d b

def triPostcomp (M : LinTable K p q) (B : TriTable K q i j) : TriTable K p i j :=
  fun o a b ↦ ∑ t, M o t * B t a b

theorem linEval_comp (M : LinTable K q i) (N : LinTable K i j) (v : Fin j → K) :
    linEval (linComp M N) v = linEval M (linEval N v) := by
  funext o
  simp only [linEval, linComp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[simp] theorem linEval_id (v : Fin q → K) : linEval (linId q) v = v := by
  funext o
  simp [linEval, linId, ite_mul]

theorem triEval_leftScalar (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) :
    linEval (triLeftScalar B v) w = triEval B v w := by
  funext o
  simp only [linEval, triLeftScalar, triEval, Finset.sum_mul]
  exact Finset.sum_comm

theorem triEval_rightScalar (B : TriTable K q i j) (v : Fin i → K) (w : Fin j → K) :
    linEval (triRightScalar B w) v = triEval B v w := by
  funext o
  simp only [linEval, triRightScalar, triEval, Finset.sum_mul, mul_right_comm]

theorem triEval_precomp (B : TriTable K q i j) (M : LinTable K i k) (N : LinTable K j l)
    (v : Fin k → K) (w : Fin l → K) :
    triEval (triPrecomp B M N) v w = triEval B (linEval M v) (linEval N w) := by
  funext o
  simp only [triEval, triPrecomp, linEval, Finset.sum_mul, Finset.mul_sum]
  let coeff (ab : Fin k × Fin l) (cd : Fin i × Fin j) :=
    B o cd.1 cd.2 * M cd.1 ab.1 * N cd.2 ab.2 * v ab.1 * w ab.2
  calc
    _ = ∑ ab, ∑ cd, coeff ab cd := by simp only [Fintype.sum_prod_type, coeff]
    _ = ∑ cd, ∑ ab, coeff ab cd := Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, coeff]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      simp only [mul_comm, mul_left_comm]

theorem triEval_postcomp (M : LinTable K p q) (B : TriTable K q i j)
    (v : Fin i → K) (w : Fin j → K) :
    triEval (triPostcomp M B) v w = linEval M (triEval B v w) := by
  funext o
  simp only [triEval, triPostcomp, linEval, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  let coeff (ab : Fin i × Fin j) (t : Fin q) := M o t * (B t ab.1 ab.2 * (v ab.1 * w ab.2))
  calc
    _ = ∑ ab, ∑ t, coeff ab t := by simp only [Fintype.sum_prod_type, coeff]
    _ = ∑ t, ∑ ab, coeff ab t := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type, coeff]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchPrune.lean
section

/-! # Trivalent pruning of ordered patch tensor trees

Rooting at a distinguished boundary stub orders the children at each vertex.
A scalar subtree can be summed out. A unary table can be composed with the
adjacent table. The surviving branches retain their left-to-right boundary
labels, with one trivalent vertex for each binary branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} [CommSemiring K] {d : V → ℕ}

/-- A rooted ordered tensor tree with a free output wire of dimension `q`.
Each named stub exposes an input index of dimension `d v`. -/
inductive OrderedTensorTree (K : Type*) {V : Type*} (d : V → ℕ) : ℕ → Type _
  | scalar {q} (v : Fin q → K) : OrderedTensorTree K d q
  | stub {q} (v : V) (M : LinTable K q (d v)) : OrderedTensorTree K d q
  | unary {q i} (M : LinTable K q i) (left : OrderedTensorTree K d i) : OrderedTensorTree K d q
  | branch {q i j} (B : TriTable K q i j) (left : OrderedTensorTree K d i)
      (right : OrderedTensorTree K d j) : OrderedTensorTree K d q

/-- A stub has no internal table. Every table in the normalized representation has
three ports, including the output port at the root. -/
inductive TrivalentTree (K : Type*) {V : Type*} (d : V → ℕ) : ℕ → Type _
  | port (v : V) : TrivalentTree K d (d v)
  | branch {q i j} (B : TriTable K q i j) (left : TrivalentTree K d i)
      (right : TrivalentTree K d j) : TrivalentTree K d q

def boundaryValue (x : ∀ v, Fin (d v)) (v : V) (i : Fin (d v)) : K :=
  if i = x v then 1 else 0

namespace OrderedTensorTree

def labels : {q : ℕ} → OrderedTensorTree K d q → List V
  | _, .scalar _ => []
  | _, .stub v _ => [v]
  | _, .unary _ t => t.labels
  | _, .branch _ t u => t.labels ++ u.labels

def eval (x : ∀ v, Fin (d v)) : {q : ℕ} → OrderedTensorTree K d q → Fin q → K
  | _, .scalar v => v
  | _, .stub v M => linEval M (boundaryValue x v)
  | _, .unary M t => linEval M (t.eval x)
  | _, .branch B t u => triEval B (t.eval x) (u.eval x)

/-- A common dimension cap on all edge and stub indices. -/
def Bounded (m : ℕ) : {q : ℕ} → OrderedTensorTree K d q → Prop
  | q, .scalar _ => q ≤ m
  | q, .stub v _ => q ≤ m ∧ d v ≤ m
  | q, .unary _ t => q ≤ m ∧ t.Bounded m
  | q, .branch _ t u => q ≤ m ∧ t.Bounded m ∧ u.Bounded m

end OrderedTensorTree

namespace TrivalentTree

def labels : {q : ℕ} → TrivalentTree K d q → List V
  | _, .port v => [v]
  | _, .branch _ t u => t.labels ++ u.labels

def eval (x : ∀ v, Fin (d v)) : {q : ℕ} → TrivalentTree K d q → Fin q → K
  | _, .port v => boundaryValue x v
  | _, .branch B t u => triEval B (t.eval x) (u.eval x)

def vertices : {q : ℕ} → TrivalentTree K d q → ℕ
  | _, .port _ => 0
  | _, .branch _ t u => t.vertices + u.vertices + 1

def Bounded (m : ℕ) : {q : ℕ} → TrivalentTree K d q → Prop
  | _, .port v => d v ≤ m
  | q, .branch _ t u => q ≤ m ∧ t.Bounded m ∧ u.Bounded m

omit [CommSemiring K] in
theorem vertices_add_one_eq_length {q : ℕ} (t : TrivalentTree K d q) :
    t.vertices + 1 = t.labels.length := by
  induction t with
  | port v => rfl
  | branch B t u ht hu => simp only [vertices, labels, List.length_append]; omega

end TrivalentTree

/-- Intermediate normalization with one unapplied matrix at the root. -/
inductive Pruned (K : Type*) {V : Type*} (d : V → ℕ) (q : ℕ) : Type _
  | scalar (v : Fin q → K) : Pruned K d q
  | tree {i} (M : LinTable K q i) (t : TrivalentTree K d i) : Pruned K d q

namespace Pruned

def labels {q : ℕ} : Pruned K d q → List V
  | .scalar _ => []
  | .tree _ t => t.labels

def eval {q : ℕ} (x : ∀ v, Fin (d v)) : Pruned K d q → Fin q → K
  | .scalar v => v
  | .tree M t => linEval M (t.eval x)

def Bounded {q : ℕ} (m : ℕ) : Pruned K d q → Prop
  | .scalar _ => True
  | .tree _ t => t.Bounded m

def post {q i : ℕ} (M : LinTable K q i) : Pruned K d i → Pruned K d q
  | .scalar v => .scalar (linEval M v)
  | .tree A t => .tree (linComp M A) t

def fuse {q i j : ℕ} (B : TriTable K q i j) : Pruned K d i → Pruned K d j → Pruned K d q
  | .scalar v, .scalar w => .scalar (triEval B v w)
  | .scalar v, .tree A u => .tree (linComp (triLeftScalar B v) A) u
  | .tree A t, .scalar w => .tree (linComp (triRightScalar B w) A) t
  | .tree A t, .tree D u => .tree (linId q) (.branch (triPrecomp B A D) t u)

theorem labels_post {q i : ℕ} (M : LinTable K q i) (t : Pruned K d i) :
    (post M t).labels = t.labels := by cases t <;> rfl

theorem labels_fuse {q i j : ℕ} (B : TriTable K q i j) (t : Pruned K d i) (u : Pruned K d j) :
    (fuse B t u).labels = t.labels ++ u.labels := by
  cases t <;> cases u <;> simp [fuse, labels, TrivalentTree.labels]

theorem eval_post {q i : ℕ} (x : ∀ v, Fin (d v)) (M : LinTable K q i) (t : Pruned K d i) :
    (post M t).eval x = linEval M (t.eval x) := by
  cases t <;> simp [post, eval, linEval_comp]

theorem eval_fuse {q i j : ℕ} (x : ∀ v, Fin (d v)) (B : TriTable K q i j)
    (t : Pruned K d i) (u : Pruned K d j) :
    (fuse B t u).eval x = triEval B (t.eval x) (u.eval x) := by
  cases t <;> cases u <;> simp [fuse, eval, TrivalentTree.eval, linEval_comp,
    linEval_id, triEval_leftScalar, triEval_rightScalar, triEval_precomp]

theorem bounded_post {q i m : ℕ} (M : LinTable K q i) (t : Pruned K d i) :
    t.Bounded m → (post M t).Bounded m := by cases t <;> exact id

theorem bounded_fuse {q i j m : ℕ} (B : TriTable K q i j) (t : Pruned K d i) (u : Pruned K d j)
    (hq : q ≤ m) : t.Bounded m → u.Bounded m → (fuse B t u).Bounded m := by
  cases t <;> cases u <;> simp [fuse, Bounded, TrivalentTree.Bounded, hq]
  exact And.intro

end Pruned

namespace OrderedTensorTree

def prune : {q : ℕ} → OrderedTensorTree K d q → Pruned K d q
  | _, .scalar v => .scalar v
  | _, .stub v M => .tree M (.port v)
  | _, .unary M t => Pruned.post M (prune t)
  | _, .branch B t u => Pruned.fuse B (prune t) (prune u)

theorem labels_prune {q : ℕ} (t : OrderedTensorTree K d q) : (prune t).labels = t.labels := by
  induction t with
  | scalar | stub => rfl
  | unary _ _ ih => exact (Pruned.labels_post ..).trans ih
  | branch _ _ _ ih jh => exact (Pruned.labels_fuse ..).trans (congrArg₂ _ ih jh)

theorem eval_prune {q : ℕ} (t : OrderedTensorTree K d q) (x : ∀ v, Fin (d v)) :
    (prune t).eval x = t.eval x := by
  induction t with
  | scalar | stub => rfl
  | unary _ _ ih => exact (Pruned.eval_post ..).trans (congrArg _ ih)
  | branch _ _ _ ih jh => exact (Pruned.eval_fuse ..).trans (congrArg₂ _ ih jh)

theorem bounded_prune {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) :
    (prune t).Bounded m := by
  induction t with
  | scalar => trivial
  | stub v M => exact h.2
  | unary M t ih => exact Pruned.bounded_post _ _ (ih h.2)
  | branch B t u ih jh => exact Pruned.bounded_fuse _ _ _ h.1 (ih h.2.1) (jh h.2.2)

omit [CommSemiring K] in
theorem root_bounded {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) : q ≤ m := by
  cases t with
  | scalar => exact h
  | _ => exact h.1

/-- Contract every inactive subtree and suppress every unary vertex. Including the
distinguished output stub, the number of trivalent vertices is the number of
boundary stubs minus two. The same boundary assignment works before and after pruning. -/
theorem trivalent_pruning {q m : ℕ} (t : OrderedTensorTree K d q)
    (h : t.Bounded m) (hports : 2 ≤ t.labels.length) :
    ∃ u : TrivalentTree K d q, u.labels = t.labels ∧ u.Bounded m ∧
      u.vertices + 2 = t.labels.length + 1 ∧ ∀ x, u.eval x = t.eval x := by
  have hl := t.labels_prune
  have he := t.eval_prune
  have hb := t.bounded_prune h
  cases ht : prune t with
  | scalar v =>
    rw [ht] at hl
    change [] = t.labels at hl
    simp [← hl] at hports
  | tree M u =>
    rw [ht] at hl hb
    cases u with
    | port v =>
      change [v] = t.labels at hl
      simp [← hl] at hports
    | branch B l r =>
      let v := TrivalentTree.branch (triPostcomp M B) l r
      have hv : v.labels = t.labels := hl
      refine ⟨v, hv, ⟨t.root_bounded h, hb.2⟩, ?_, ?_⟩
      · have := v.vertices_add_one_eq_length
        rw [hv] at this
        omega
      · intro x
        specialize he x
        rw [ht] at he
        exact (triEval_postcomp M B _ _).trans he

end OrderedTensorTree
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchEntries.lean
section

/-! # The table entries of a trivalent patch

Each entry has an address identifying its vertex and the values at the three
incident ports. A common dimension bound gives at most its cube per vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} {d : V → ℕ}

namespace TrivalentTree

/-- Addresses of scalar table entries at the internal vertices. -/
def Entry : {q : ℕ} → TrivalentTree K d q → Type
  | _, .port _ => Empty
  | q, .branch (i := i) (j := j) _ t u =>
    (Fin q × Fin i × Fin j) ⊕ (Entry t ⊕ Entry u)

instance instFintypeEntry : {q : ℕ} → (t : TrivalentTree K d q) → Fintype t.Entry
  | _, .port _ => inferInstanceAs (Fintype Empty)
  | q, .branch (i := i) (j := j) _ t u => by
    letI := instFintypeEntry t
    letI := instFintypeEntry u
    exact inferInstanceAs (Fintype ((Fin q × Fin i × Fin j) ⊕ (Entry t ⊕ Entry u)))

/-- Read the three-index table at a given address. -/
def entry : {q : ℕ} → (t : TrivalentTree K d q) → t.Entry → K
  | _, .port _ => Empty.elim
  | _, .branch B t u => Sum.elim (fun p ↦ B p.1 p.2.1 p.2.2) (Sum.elim t.entry u.entry)

theorem output_bounded {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) : q ≤ D := by
  cases t with
  | port => exact h
  | branch => exact h.1

/-- A uniform cost estimate for enumerating all entries is cubic in the
maximum bond dimension, irrespective of the shape of the tree. -/
theorem card_entry_le {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) :
    Fintype.card t.Entry ≤ t.vertices * D ^ 3 := by
  induction t with
  | port =>
    change @Fintype.card Empty _ ≤ 0 * D ^ 3
    rw [Fintype.card_of_isEmpty, Nat.zero_mul]
  | @branch q i j B t u ih jh =>
    obtain ⟨hq, ht, hu⟩ := h
    have hroot := Nat.mul_le_mul hq (Nat.mul_le_mul (t.output_bounded ht) (u.output_bounded hu))
    change Fintype.card ((Fin q × Fin i × Fin j) ⊕ (t.Entry ⊕ u.Entry)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, vertices, Nat.add_mul,
      one_mul]
    have hc : q * (i * j) ≤ D ^ 3 := by simpa [pow_succ, Nat.mul_assoc] using hroot
    have hl := ih ht
    have hr := jh hu
    omega

end TrivalentTree

namespace OrderedTensorTree

/-- The number of contraction levels bounds the number of successive
coefficient-table operations on any path in the pruning algorithm. -/
def height : {q : ℕ} → OrderedTensorTree K d q → ℕ
  | _, .scalar _ | _, .stub _ _ => 0
  | _, .unary _ t => t.height + 1
  | _, .branch _ t u => max t.height u.height + 1

end OrderedTensorTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchPruneMap.lean
section

/-! # Specializing table entries in a single ordered pruning

The tree and all its edge dimensions are shared across evaluations of the input tables.
Specializing a table by a homomorphism commutes with contraction at every boundary assignment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K R : Type*} {d : V → ℕ}

namespace OrderedTensorTree

/-- Apply a scalar map to each table entry, preserving the ordered tree. -/
def map (f : K → R) : {q : ℕ} → OrderedTensorTree K d q → OrderedTensorTree R d q
  | _, .scalar v => .scalar (fun o => f (v o))
  | _, .stub j M => .stub j (fun o a => f (M o a))
  | _, .unary M t => .unary (fun o a => f (M o a)) (t.map f)
  | _, .branch B t u => .branch (fun o a b => f (B o a b)) (t.map f) (u.map f)

theorem eval_map [CommSemiring K] [CommSemiring R] (f : K →+* R) {q : ℕ}
    (t : OrderedTensorTree K d q) (x : ∀ j, Fin (d j)) (o : Fin q) :
    (t.map f).eval x o = f (t.eval x o) := by
  induction t with
  | scalar => rfl
  | stub => simp [map, eval, linEval, boundaryValue, apply_ite]
  | unary _ _ ih => simp [map, eval, linEval, ih]
  | branch _ _ _ ih jh => simp [map, eval, triEval, ih, jh]

end OrderedTensorTree

namespace TrivalentTree

/-- Apply a scalar map to every trivalent table. The ports retain their labels and dimensions. -/
def map (f : K → R) : {q : ℕ} → TrivalentTree K d q → TrivalentTree R d q
  | _, .port j => .port j
  | _, .branch B t u => .branch (fun o a b => f (B o a b)) (t.map f) (u.map f)

@[simp] theorem labels_map (f : K → R) {q : ℕ} (t : TrivalentTree K d q) :
    (t.map f).labels = t.labels := by induction t <;> simp [map, labels, *]

@[simp] theorem vertices_map (f : K → R) {q : ℕ} (t : TrivalentTree K d q) :
    (t.map f).vertices = t.vertices := by induction t <;> simp [map, vertices, *]

@[simp] theorem bounded_map (f : K → R) {q m : ℕ} (t : TrivalentTree K d q) :
    (t.map f).Bounded m ↔ t.Bounded m := by induction t <;> simp [map, Bounded, *]

theorem eval_map [CommSemiring K] [CommSemiring R] (f : K →+* R) {q : ℕ}
    (t : TrivalentTree K d q) (x : ∀ j, Fin (d j)) (o : Fin q) :
    (t.map f).eval x o = f (t.eval x o) := by
  induction t with
  | port v => by_cases h : o = x v <;> simp [map, eval, boundaryValue, h]
  | branch _ _ _ ih jh => simp [map, eval, triEval, ih, jh]

end TrivalentTree

/-- A pruning obtained with symbolic entries specializes simultaneously over all
homomorphisms into a commutative semiring. -/
theorem OrderedTensorTree.trivalent_pruning_specializes [CommSemiring K] [CommSemiring R]
    {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) (hports : 2 ≤ t.labels.length) :
    ∃ u : TrivalentTree K d q, u.labels = t.labels ∧ u.Bounded m ∧
      u.vertices + 2 = t.labels.length + 1 ∧ ∀ (f : K →+* R) x,
        (u.map f).eval x = (t.map f).eval x := by
  obtain ⟨u, hl, hb, hv, he⟩ := t.trivalent_pruning h hports
  refine ⟨u, hl, hb, hv, fun f x => ?_⟩
  funext o
  rw [TrivalentTree.eval_map, OrderedTensorTree.eval_map, he]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchCertificates.lean
section

/-!
# Vertex certificates for simultaneous planar patch removal

Each vertex reports its one-based removal round and the least vertex name of
its patch. In round `t + 1` the verifier uses all vertices reporting a round
strictly greater than `t`. The checks force these reported residual sets to
coincide with the true residuals, even before exhaustion is known.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [DecidableEq V]
variable (key : V ↪ ℕ) (candidates : Finset V → Finset (Finset V))

/-- The label carried by all vertices removed in a given patch. -/
def leastName (P : Finset V) : ℕ :=
  if h : P.Nonempty then (P.map key).min' (h.map) else 0

/-- The vertex set that the reported removal times give after `t` rounds. -/
def reportedRemaining (R : Finset V) (record : V → ℕ × ℕ) (t : ℕ) : Finset V :=
  R.filter fun v => t < (record v).1

/-- A vertex performs its membership and minimum-name checks in each round up
to and including the round it reports. -/
def RecordsValid (R : Finset V) (N : ℕ) (record : V → ℕ × ℕ) : Prop :=
  (∀ v ∈ R, 0 < (record v).1 ∧ (record v).1 ≤ N) ∧
  ∀ v ∈ R, ∀ t < (record v).1,
    let B := roundSelected key candidates (reportedRemaining R record t)
    ((record v).1 = t + 1 ↔ ∃ P ∈ B, v ∈ P) ∧
      ∀ P ∈ B, v ∈ P → (record v).2 = leastName key P

variable {R : Finset V} {N : ℕ} {record : V → ℕ × ℕ}

/-- Induction on rounds recovers the actual remaining graph from accepted records. -/
theorem reportedRemaining_eq_of_valid (hc : RecordsValid key candidates R N record) (t : ℕ) :
    reportedRemaining R record t = residual key candidates R t := by
  induction t with
  | zero =>
    ext v
    exact Finset.mem_filter.trans ⟨And.left, fun hv => ⟨hv, (hc.1 v hv).1⟩⟩
  | succ t ih =>
    rw [residual_succ, ← ih, nextRemaining]
    ext v
    simp only [reportedRemaining, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨hv, ht⟩
      have ht' : t < (record v).1 := by omega
      exact ⟨⟨hv, ht'⟩, fun h => (by omega : (record v).1 ≠ t + 1) ((hc.2 v hv t ht').1.2 h)⟩
    · rintro ⟨⟨hv, ht⟩, hm⟩
      have hne : (record v).1 ≠ t + 1 := fun h => hm ((hc.2 v hv t ht).1.1 h)
      exact ⟨hv, by omega⟩

variable (hsound : ∀ ⦃S P⦄, P ∈ candidates S → P.Nonempty ∧ P ⊆ S)
    (hexists : ∀ ⦃S⦄, S.Nonempty → (candidates S).Nonempty)

include hsound in
/-- For every selected patch the checks force the two reported integers at each vertex. -/
theorem record_eq_of_valid (hc : RecordsValid key candidates R N record)
    {t : ℕ} {P : Finset V} {v : V}
    (hP : P ∈ roundSelected key candidates (residual key candidates R t)) (hvP : v ∈ P) :
    record v = (t + 1, leastName key P) := by
  have hvr := (roundSelected_sound key candidates hsound hP).2 hvP
  rw [← reportedRemaining_eq_of_valid key candidates hc t] at hP hvr
  obtain ⟨hvR, ht⟩ := Finset.mem_filter.mp hvr
  have h := hc.2 v hvR t ht
  exact Prod.ext (h.1.2 ⟨P,hP,hvP⟩) (h.2 P hP hvP)

include hsound hexists in
/-- Two valid certificates agree on every vertex of the input. -/
theorem recordsValid_unique {a b : V → ℕ × ℕ}
    (ha : RecordsValid key candidates R N a) (hb : RecordsValid key candidates R N b)
    (v : V) (hv : v ∈ R) : a v = b v := by
  obtain ⟨⟨t, P⟩, ⟨_, hP, hvP⟩, _⟩ := existsUnique_removal key candidates hsound hexists hv
  exact (record_eq_of_valid key candidates hsound ha hP hvP).trans
    (record_eq_of_valid key candidates hsound hb hP hvP).symm

include hsound in
private theorem mem_residual_until {v : V} {P : Finset V} {s : ℕ}
    (hP : P ∈ roundSelected key candidates (residual key candidates R s))
    (hvP : v ∈ P) (t : ℕ) : v ∈ residual key candidates R t ↔ t ≤ s := by
  refine ⟨fun hv => le_of_not_gt fun hst => ?_, fun hts => ?_⟩
  · exact Finset.disjoint_left.mp (disjoint_later_residual key candidates hst hP) hvP hv
  · exact residual_antitone key candidates R hts ((roundSelected_sound key candidates hsound hP).2 hvP)

include hsound hexists in
/-- The true removal time and least patch name give a valid certificate whenever
the allowed number of rounds is at least the initial number of vertices. -/
theorem exists_recordsValid (hN : R.card ≤ N) :
    ∃ record : V → ℕ × ℕ, RecordsValid key candidates R N record := by
  classical
  choose b hb using fun v : R => (existsUnique_removal key candidates hsound hexists v.property).exists
  let record (v : V) : ℕ × ℕ :=
    if h : v ∈ R then ((b ⟨v,h⟩).1 + 1, leastName key (b ⟨v,h⟩).2) else (0,0)
  have hrecord (v : V) (hv : v ∈ R) :
      record v = ((b ⟨v,hv⟩).1 + 1, leastName key (b ⟨v,hv⟩).2) := by simp [record, hv]
  have hsets (t : ℕ) : reportedRemaining R record t = residual key candidates R t := by
    ext v
    rw [reportedRemaining, Finset.mem_filter]
    by_cases hv : v ∈ R
    · obtain ⟨_, hP, hvP⟩ := hb ⟨v,hv⟩
      rw [hrecord v hv, mem_residual_until key candidates hsound hP hvP]
      exact (and_iff_right hv).trans Nat.lt_succ_iff
    · simp only [hv, false_and, false_iff]
      exact fun h => hv (residual_antitone key candidates R (Nat.zero_le t) h)
  refine ⟨record, ?_, ?_⟩
  · intro v hv
    rw [hrecord v hv]
    exact ⟨Nat.succ_pos _, (hb ⟨v,hv⟩).1.trans_le hN⟩
  · intro v hv t _
    dsimp only
    rw [hsets, hrecord v hv]
    let i : R := ⟨v,hv⟩
    obtain ⟨_, hP, hvP⟩ := hb i
    constructor
    · constructor
      · intro ht
        have h : (b i).1 = t := Nat.succ.inj ht
        exact ⟨(b i).2, h ▸ hP, hvP⟩
      · rintro ⟨Q, hQ, hvQ⟩
        have h := removal_unique key candidates hsound hP hvP hQ hvQ
        exact congrArg Nat.succ (congrArg Prod.fst h).symm
    · intro Q hQ hvQ
      have h := removal_unique key candidates hsound hP hvP hQ hvQ
      exact congrArg (leastName key) (congrArg Prod.snd h).symm

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/CompleteMapLabelsPatchTransport.lean
section

/-! # Round priorities under injective vertex naming -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V : Type*} [DecidableEq V] (key : V ↪ ℕ)

omit [DecidableEq V] in
theorem nameList_map (P : Finset V) :
    nameList (Function.Embedding.refl ℕ) (P.map key) = nameList key P := by
  simp [nameList]

omit [DecidableEq V] in
theorem leastName_map (P : Finset V) :
    leastName (Function.Embedding.refl ℕ) (P.map key) = leastName key P := by
  classical
  by_cases h : P.Nonempty
  · simp [leastName,h,h.map]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, leastName]

theorem mem_selected_map_iff {C : Finset (Finset V)} {P : Finset V} :
    P.map key ∈ selected (Function.Embedding.refl ℕ) (C.image (Finset.map key)) ↔
      P ∈ selected key C := by
  have hmem {Q : Finset V} : Q.map key ∈ C.image (Finset.map key) ↔ Q ∈ C := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨w,hw,h⟩ => Finset.map_injective key h ▸ hw, fun h => ⟨_,h,rfl⟩⟩
  rw [mem_selected,mem_selected,hmem]
  apply and_congr_right
  intro _
  constructor
  · intro h Q hQ hd
    simpa only [nameList_map] using h (Q.map key) (hmem.mpr hQ)
      (fun hd' => hd ((Finset.disjoint_map key).mp hd'))
  · intro h Q hQ hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hQ
    simpa only [nameList_map] using h q hq (fun hd' => hd ((Finset.disjoint_map key).mpr hd'))

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end
