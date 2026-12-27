-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.RAMTapeInputParametersLog
import OAI.Computability.VPVNP.RAMTapeInputParametersPower
import OAI.Computability.VPVNP.GradedComponents
import OAI.Computability.VPVNP.RAMTapeUnaryWord
import OAI.Computability.VPVNP.QueryProgram
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import OAI.Computability.VPVNP.ParseIncidenceDefs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

-- OAI/Computability/VPVNP/RAMTapeInputParametersFromSize.lean
section

/-!
# Computing the live bucket from the unary input length

The fixed rational exponent has numerator `p` and positive denominator `q`.
The potentially large integer `n^p` stays in a padded binary word. Only its
binary logarithm and the final bucket size are expanded as unary tallies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputBucketFromSize

open BurstRAM

/-- Stack labels for converting unary size to a padded word, exponentiating, taking its
logarithm, and producing the unary bucket. -/
inductive Port
  | size | bucket | base | acc | log | tmp | pending | factor | product | shifted | sum
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Initialize the named size, base, power accumulator, logarithm, and bucket stacks with empty
arithmetic scratch. -/
def store (size base acc log bucket : List Bool) : Stacks Port
  | .size => size
  | .base => base
  | .acc => acc
  | .log => log
  | .bucket => bucket
  | _ => []

/-- Connect unary-to-word conversion to the size, pending marks, base, initial unit, and
temporary stack of bucket preparation. -/
def unaryPort : UnaryWord.Port → Port
  | .src => .size
  | .pending => .pending
  | .number => .base
  | .unit => .acc
  | .tmp => .tmp

/-- Connect repeated multiplication to the base, accumulator, factor, product, shifted factor,
sum, and temporary stack. -/
def powerPort : InputPower.Port → Port
  | .base => .base
  | .tmp => .tmp
  | .mul .multiplier => .acc
  | .mul .multiplicand => .factor
  | .mul .accumulator => .product
  | .mul .shifted => .shifted
  | .mul .sum => .sum

/-- Feed the power accumulator to the word ceiling-log scan and collect its marks on the
logarithm stack. -/
def logPort : WordCeilLog.Port → Port
  | .word => .acc
  | .tmp => .tmp
  | .out => .log

/-- Feed logarithm marks into the block-doubling routine and collect the resulting unary
bucket. -/
def bucketPort : InputBucket.Port → Port
  | .src => .log
  | .out => .bucket
  | .tmp => .tmp

private def unary (p : ℕ) := FiniteRoutine.ofStackCode (UnaryWord.code p) unaryPort
  (.alloc (Fin.last (p+1))) (· == .done)
private def power (p : ℕ) := FiniteRoutine.ofStackCode (InputPower.code p) powerPort
  (.round (Fin.last p) .test) (· == .done)
private def logarithm := FiniteRoutine.ofStackCode WordCeilLog.code logPort .reverse (· == .done)
private def bucket (q : ℕ) (hq : 0 < q) := FiniteRoutine.ofStackCode (InputBucket.code q hq)
  bucketPort .init (· == .done)

private def clearCode : StackCode Unit Bool
  | false => .pop () Option.isNone
  | true => .halt true

private def clearBase := FiniteRoutine.ofStackCode clearCode (fun _ => Port.base) false id

/-- One finite control per fixed rational parameter, independent of input length. -/
def routine (p q : ℕ) (hq : 0 < q) : FiniteRoutine Port :=
  ((((unary p).followedBy (power p)).followedBy clearBase).followedBy logarithm).followedBy (bucket q hq)

private theorem unary_run (p n : ℕ) :
    (unary p).Runs (UnaryWord.work p n) (store (List.replicate n true) [] [] [] [])
      (store [] (wordBits (UnaryWord.inputWord p n)) (wordBits (UnaryWord.unitWord p n)) [] []) := by
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z h => by simp only [beq_iff_eq] at h; subst z; rfl)
    (UnaryWord.runs p n)
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi
    cases i <;> first | rfl | exact (hi .src rfl).elim | exact (hi .number rfl).elim | exact (hi .unit rfl).elim

/-- The allocated width suffices even when the rational numerator is large. -/
theorem power_fits (p n : ℕ) : n^p < 2^(UnaryWord.width p n) := by
  have h : n ≤ 2^(n+1) := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  calc
    n^p ≤ (2^(n+1))^p := Nat.pow_le_pow_left h p
    _ = 2^(p*(n+1)) := by rw [← pow_mul, Nat.mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by simp [UnaryWord.width, Nat.succ_mul])

private def powerWord (p n : ℕ) : Word (UnaryWord.width p n) := ⟨n^p, power_fits p n⟩

private theorem power_run (p n : ℕ) :
    let w := UnaryWord.width p n
    let x := wordBits (UnaryWord.inputWord p n)
    (power p).Runs (p*(8*w^2+18*w+10)+1) (store [] x (wordBits (UnaryWord.unitWord p n)) [] [])
      (store [] x (wordBits (powerWord p n)) [] []) := by
  have h := InputPower.power_run (Fin.last p) (UnaryWord.inputWord p n) (UnaryWord.unitWord p n)
  simp only [Fin.val_last, UnaryWord.inputWord_val, UnaryWord.unitWord_val, Nat.mul_one] at h
  have he : Fin.ofNat (2 ^ UnaryWord.width p n) (n^p) = powerWord p n :=
    Fin.ext (Nat.mod_eq_of_lt (power_fits p n))
  rw [he] at h
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k with
    | base | tmp => rfl
    | mul r => cases r <;> rfl
  · intro k; cases k with
    | base | tmp => rfl
    | mul r => cases r <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi (.mul .multiplier) rfl).elim

private theorem clear_run (x a : List Bool) :
    clearBase.Runs (x.length+1) (store [] x a [] []) (store [] [] a [] []) := by
  have loop (l : List Bool) : StackRuns clearCode (l.length+1) false (fun _ => l) true (fun _ => []) := by
    induction l with
    | nil => exact .cons (.pop rfl) (.nil ..)
    | cons b l ih =>
      refine .cons (.pop rfl) ?_
      convert ih using 1
      · rfl
      · funext u; cases u; simp
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (by intro b h; cases b <;> simp_all [clearCode]) (loop x)
  · intro u; cases u; rfl
  · intro u; cases u; rfl
  · intro i hi; cases i <;> first | rfl | exact (hi () rfl).elim

private theorem log_run (p n : ℕ) :
    ∃ t ≤ 4*(UnaryWord.width p n)+3, logarithm.Runs t (store [] [] (wordBits (powerWord p n)) [] [])
      (store [] [] [] (List.replicate (Nat.clog 2 (n^p)) true) []) := by
  obtain ⟨t, ht, h⟩ := WordCeilLog.runs (wordBits (powerWord p n)) []
  simp only [length_wordBits, TapeWord.value_wordBits, powerWord, List.append_nil] at ht h
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi .word rfl).elim | exact (hi .out rfl).elim

private theorem bucket_run (p q n : ℕ) (hq : 0 < q) :
    let k := Nat.clog 2 (n^p)
    let H := 2^(roundedUp p q n)
    ∃ t ≤ (k+1)*(q+10)*(H+1)+1, (bucket q hq).Runs t (store [] [] [] (List.replicate k true) [])
      (store [] [] [] [] (List.replicate H true)) := by
  obtain ⟨t, ht, h⟩ := InputBucket.bucket_run q (Nat.clog 2 (n^p)) hq
  dsimp only
  rw [roundedUp, Nat.clog_pow_left]
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_ofStackCode_framed (by decide) rfl rfl (fun z hh => by simp only [beq_iff_eq] at hh; subst z; rfl) h
  · intro k; cases k <;> rfl
  · intro k; cases k <;> rfl
  · intro i hi; cases i <;> first | rfl | exact (hi .src rfl).elim | exact (hi .out rfl).elim

/-- With exponent at most one, rounding to a binary power costs at most a
factor of two in the live bucket size. -/
theorem bucket_le {p q n : ℕ} (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    2^(roundedUp p q n) ≤ 2*n := by
  have e : roundedUp p q n ≤ Nat.clog 2 n := by
    rw [roundedUp, Nat.clog_le_iff_le_pow (Nat.one_lt_pow hq.ne' (by decide))]
    calc
      n^p ≤ n^q := Nat.pow_le_pow_right (by omega) hpq
      _ ≤ (2^(Nat.clog 2 n))^q := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
  by_cases h : 1 < n
  · have he := Nat.clog_pos (by decide : 1 < 2) h
    have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    calc
      2^(Nat.clog 2 n) = 2^(Nat.clog 2 n).pred*2 := by
        rw [← pow_succ]
        exact congrArg (2^·) (Nat.succ_pred_eq_of_pos he).symm
      _ ≤ 2*n := by omega
  · have : n = 1 := by omega
    subst n
    decide

/-- The clock's coefficient depends on the fixed rational. Its degree in
the input length is two for all numerators and denominators. -/
def clockCoefficient (p q : ℕ) : ℕ :=
  12*(p+1) + (36*p+1)*(p+1)^2 + 9*(p+1) + (6*(p+1)*(q+10)+1)

theorem runs (p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    ∃ t ≤ clockCoefficient p q * (n+1)^2,
      (routine p q hq).Runs t (store (List.replicate n true) [] [] [] [])
        (store [] [] [] [] (List.replicate (2^(roundedUp p q n)) true)) := by
  let w := UnaryWord.width p n
  let H := 2^(roundedUp p q n)
  let k := Nat.clog 2 (n^p)
  obtain ⟨t₁, ht₁, hlog⟩ := log_run p n
  obtain ⟨t₂, ht₂, hbucket⟩ := bucket_run p q n hq
  have hclear := clear_run (wordBits (UnaryWord.inputWord p n)) (wordBits (powerWord p n))
  rw [length_wordBits] at hclear
  have hrun := ((((unary_run p n).followedBy (power_run p n)).followedBy hclear).followedBy hlog).followedBy hbucket
  refine ⟨_, ?_, hrun⟩
  have hw : 1 ≤ w := UnaryWord.width_pos p n
  have hsq : w ≤ w^2 := by nlinarith
  have hnsq : n+1 ≤ (n+1)^2 := by nlinarith
  have ha := UnaryWord.work_le p n
  have hb : p*(8*w^2+18*w+10)+1 ≤ (36*p+1)*(p+1)^2*(n+1)^2 := calc
    _ ≤ p*(36*w^2)+w^2 := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = _ := by simp only [w, UnaryWord.width]; ring
  have hc : (w+1)+t₁ ≤ 9*(p+1)*(n+1)^2 := calc
    _ ≤ 9*w := by change t₁ ≤ 4*w+3 at ht₁; omega
    _ ≤ 9*((p+1)*(n+1)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnsq)
    _ = _ := by ring
  have hk : k ≤ w := Nat.clog_le_of_le_pow (power_fits p n).le
  have hH : H+1 ≤ 3*(n+1) := by have := bucket_le hq hpq hn; dsimp [H]; omega
  have hd : t₂ ≤ (6*(p+1)*(q+10)+1)*(n+1)^2 := calc
    _ ≤ (k+1)*(q+10)*(H+1)+1 := ht₂
    _ ≤ (2*w)*(q+10)*(3*(n+1))+(n+1)^2 :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hH) (by omega)
    _ = _ := by simp only [w, UnaryWord.width]; ring
  change UnaryWord.work p n + (p*(8*w^2+18*w+10)+1) + (w+1) + t₁ + t₂ ≤ _
  rw [clockCoefficient, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

end RAMTape.InputBucketFromSize

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineDecodeWire.lean
section

/-!
# The output wires of the coefficient machine's table decoder

A wire can test validity, recognize the empty program, or request a specific instruction at a
specific row and branch. A request records both tape updates and the target state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine

/-- The target state and the two symbol-and-motion pairs tested by an instruction query at
input length `n`. -/
abbrev InstructionKey (n : ℕ) := Fin (n + 2) × Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- A decoder output testing validity, the empty program, or the instruction in a specific
transition slot. -/
inductive DecoderWire (n : ℕ)
  | valid
  | empty
  | slot (row : Fin (9 * n)) (branch : Bool) (key : InstructionKey n)
  deriving DecidableEq, Fintype

theorem decoderWire_card (n : ℕ) :
    Fintype.card (DecoderWire n) = 2 + 9 * n * 2 * (n + 2) * 81 := by
  let e : DecoderWire n ≃ Unit ⊕ Unit ⊕ (Fin (9 * n) × Bool × InstructionKey n) :=
    { toFun := fun | .valid => .inl () | .empty => .inr (.inl ())
                   | .slot i c k => .inr (.inr (i, c, k))
      invFun := fun | .inl _ => .valid | .inr (.inl _) => .empty
                    | .inr (.inr (i, c, k)) => .slot i c k
      left_inv := by intro q; cases q <;> rfl
      right_inv := by rintro (_ | (_ | ⟨i,c,k⟩)) <;> rfl }
  rw [Fintype.card_congr e]
  simp [InstructionKey]
  ring

/-- Read one branch slot of a row. A one-branch row uses the false slot. -/
def rowInstruction {extra : ℕ} : Branches extra → Bool → Option (Instruction extra)
  | .stop, _ => none
  | .one a, false => some a
  | .one _, true => none
  | .two a _, false => some a
  | .two _ b, true => some b

/-- The queried target, writes, and movements all agree with the literal instruction, comparing
target indices by value. -/
def KeyMatches {n extra : ℕ} (k : InstructionKey n) (a : Instruction extra) : Prop :=
  a.target.val = k.1.val ∧ a.firstSymbol = k.2.1 ∧ a.firstMove = k.2.2.1 ∧
    a.secondSymbol = k.2.2.2.1 ∧ a.secondMove = k.2.2.2.2

instance {n extra : ℕ} (k : InstructionKey n) (a : Instruction extra) :
    Decidable (KeyMatches k a) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The predicate on a decoded program expressed by a particular decoder output wire. -/
def wireHolds {n : ℕ} (p : UniversalMachine.Program) : DecoderWire n → Prop
  | .valid => True
  | .empty => p.extra = 0
  | .slot i c k =>
    ∃ row a, p.rows[i.val]? = some row ∧ rowInstruction row c = some a ∧ KeyMatches k a

/-- The global check on the running state count for the requested output. -/
def queryAllowed {n : ℕ} : DecoderWire n → ℕ → Prop
  | .valid, _ => True
  | .empty, extra => extra = 0
  | .slot i _ _, extra => i.val < 9 * extra

instance {n : ℕ} (q : DecoderWire n) (extra : ℕ) : Decidable (queryAllowed q extra) := by
  cases q <;> unfold queryAllowed <;> infer_instance

/-- Local constraint at the indexed row. -/
def keepRow {n extra : ℕ} : DecoderWire n → ℕ → Branches extra → Bool
  | .valid, _, _ | .empty, _, _ => true
  | .slot i c k, j, b => if j = i.val then
      (rowInstruction b c).any fun a => decide (KeyMatches k a)
    else true

/-- Every indexed row passes the requested decoder test, including the queried branch when its
row is reached. -/
def RowsKeep {n extra : ℕ} (q : DecoderWire n) (rows : List (Branches extra)) : Prop :=
  ∀ (i : ℕ) (b : Branches extra), rows[i]? = some b → keepRow q i b = true

theorem query_iff {n : ℕ} (q : DecoderWire n) (p : UniversalMachine.Program) :
    wireHolds p q ↔ queryAllowed q p.extra ∧ RowsKeep q p.rows := by
  cases q with
  | valid | empty => simp [wireHolds, queryAllowed, RowsKeep, keepRow]
  | slot i c k =>
    constructor
    · rintro ⟨b, a, hrow, ha, hk⟩
      have hi : i.val < p.rows.length := (List.getElem?_eq_some_iff.mp hrow).1
      refine ⟨by simpa [queryAllowed, p.rows_length, Nat.mul_comm] using hi, ?_⟩
      intro j b' hb'
      by_cases hj : j = i.val
      · subst j
        rw [hrow] at hb'
        cases hb'
        simp [keepRow, ha, hk]
      · simp [keepRow, hj]
    · rintro ⟨hi, h⟩
      have hlen : i.val < p.rows.length := by simpa [queryAllowed, p.rows_length, Nat.mul_comm] using hi
      let b := p.rows[i.val]
      have hb : p.rows[i.val]? = some b := List.getElem?_eq_getElem hlen
      have ha := h i.val b hb
      cases hx : rowInstruction b c with
      | none => simp [keepRow, hx] at ha
      | some a =>
        exact ⟨b, a, hb, hx, by simpa [keepRow, hx] using ha⟩

end VerifierMachineDecode

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineDecodeCanonical.lean
section

/-!
# Recognizing the program prefix

A successful decode consumes exactly the canonical prefix of the returned machine. The length of
that prefix bounds the state space to be represented by a verifier on a fixed input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open private readUnary readFields decodeTable readRows
  readInstruction readBranch checkFin from OAI.Computability.VPVNP.QueryProgram

private theorem readUnary_canonical {input rest : Word} {k : ℕ}
    (h : readUnary input = some (k, rest)) : input = unary k ++ rest := by
  induction input generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b xs ih =>
    cases b with
    | false =>
      simp [readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      obtain ⟨⟨j, ys⟩, hj, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [ih hj]
      rfl

private theorem readFields_canonical {input : Word} {fields : List ℕ}
    (h : readFields input = some fields) : input = fields.flatMap unary := by
  induction input generalizing fields with
  | nil =>
    simp [readFields] at h
    subst fields
    rfl
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih hy]
      rfl
    | true =>
      simp only [readFields] at h
      obtain ⟨ks, hk, heq⟩ := Option.bind_eq_some_iff.mp h
      cases ks with
      | nil => contradiction
      | cons j ys =>
        change some ((j + 1) :: ys) = some fields at heq
        obtain rfl := Option.some.inj heq
        rw [ih hk]
        rfl

private theorem checkFin_canonical {m k : ℕ} {a : Fin m} (h : checkFin m k = some a) :
    k = a.val := by
  unfold checkFin at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · contradiction

private theorem readInstruction_canonical {extra : ℕ} {xs tail : List ℕ} {a : Instruction extra}
    (h : readInstruction extra xs = some (a, tail)) : xs = instructionFields a ++ tail := by
  unfold readInstruction at h
  split at h
  · obtain ⟨target, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨first, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨move₁, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨second, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨move₂, hv, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    simp [instructionFields, checkFin_canonical hq, checkFin_canonical hx,
      checkFin_canonical hu, checkFin_canonical hy, checkFin_canonical hv]
  · contradiction

private theorem readBranch_canonical {extra : ℕ} {xs tail : List ℕ} {b : Branches extra}
    (h : readBranch extra xs = some (b, tail)) : xs = branchFields b ++ tail := by
  unfold readBranch at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  · obtain ⟨⟨a, rest⟩, ha, heq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readInstruction_canonical ha]
    rfl
  · obtain ⟨⟨a, rest⟩, ha, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨c, last⟩, hc, heq⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readInstruction_canonical ha, readInstruction_canonical hc]
    simp [branchFields, List.append_assoc]
  · contradiction

private theorem readRows_canonical {extra count : ℕ} {xs tail : List ℕ} {bs : List (Branches extra)}
    (h : readRows extra count xs = some (bs, tail)) : xs = bs.flatMap branchFields ++ tail := by
  induction count generalizing xs bs with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | succ count ih =>
    obtain ⟨⟨b, rest⟩, hb, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rows, last⟩, hr, heq⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    rw [readBranch_canonical hb, ih hr]
    simp [List.flatMap_cons, List.append_assoc]


private theorem decodeTable_canonical {bits : Word} {p : Program}
    (h : decodeTable bits = some p) : bits = tableBits p := by
  obtain ⟨fields, hfields, heq⟩ := Option.bind_eq_some_iff.mp h
  rw [readFields_canonical hfields]
  cases fields with
  | nil =>
    change some emptyProgram = some p at heq
    obtain rfl := Option.some.inj heq
    rfl
  | cons k xs =>
    obtain ⟨⟨rows, tail⟩, hrows, hp⟩ := Option.bind_eq_some_iff.mp heq
    cases tail with
    | cons _ _ => contradiction
    | nil =>
      change (if h : rows.length = (k + 1) * 9 then some ⟨k + 1, rows, h⟩ else none) =
        some p at hp
      split at hp
      · obtain rfl := Option.some.inj hp
        simpa [tableBits] using congrArg (fun ns => (k :: ns).flatMap unary)
          (readRows_canonical hrows)
      · contradiction

/-- An input successfully decodes to a given program exactly when it begins with that program's
self-delimiting code. -/
theorem decode_eq_some_iff {input : Word} {p : Program} :
    decode input = some p ↔ ∃ payload, input = programPrefix p ++ payload := by
  constructor
  · intro h
    obtain ⟨⟨len, rest⟩, hlen, hp⟩ := Option.bind_eq_some_iff.mp h
    change (if len ≤ rest.length then decodeTable (rest.take len) else none) = some p at hp
    split at hp
    next hle =>
      have ht := decodeTable_canonical hp
      have hl : (tableBits p).length = len := by simp [← ht, hle]
      refine ⟨rest.drop len, ?_⟩
      rw [readUnary_canonical hlen, programPrefix, hl, List.append_assoc, ← ht,
        List.take_append_drop]
    next => contradiction
  · rintro ⟨payload, rfl⟩
    exact decode_programPrefix p payload

private theorem row_fields_length {extra : ℕ} (rows : List (Branches extra)) :
    rows.length ≤ (rows.flatMap branchFields).length := by
  induction rows with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hb : 1 ≤ (branchFields b).length := by cases b <;> simp [branchFields]
    omega

private theorem unary_fields_length (fields : List ℕ) :
    fields.length ≤ (fields.flatMap unary).length := by
  induction fields with
  | nil => rfl
  | cons k fields ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, unary,
      List.length_replicate]
    change _ ≤ k + 1 + _
    omega

/-- A nonempty table spends one unary bit per running state in its header and at least nine bits
per running state on its rows. The empty table satisfies the same bound. -/
theorem tableBits_length_ge (p : Program) : 10 * p.extra ≤ (tableBits p).length := by
  by_cases h : p.extra = 0
  · simp [h]
  · have h₁ := row_fields_length p.rows
    have h₂ := unary_fields_length (p.rows.flatMap branchFields)
    rw [p.rows_length] at h₁
    simp only [tableBits, ite_eq_right h, List.flatMap_cons, List.length_append, unary,
      List.length_replicate]
    change _ ≤ p.extra - 1 + 1 + _
    omega

/-- A decoded program occupies a unary-framed prefix of length at least twenty bits per running
state, plus the terminator. -/
theorem decoded_state_bound {p : Program} {input : Word} (h : decode input = some p) :
    20 * p.extra + 1 ≤ input.length := by
  obtain ⟨payload, rfl⟩ := decode_eq_some_iff.mp h
  have htable := tableBits_length_ge p
  simp only [List.length_append, programPrefix, unary, List.length_replicate]
  change _ ≤ (tableBits p).length + 1 + (tableBits p).length + payload.length
  omega

theorem decoded_extra_le_length {p : Program} {input : Word} (h : decode input = some p) :
    p.extra ≤ input.length := by
  have := decoded_state_bound h
  omega

end UniversalMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseEventBounds.lean
section

/-! # Finite Boolean coordinates for ordered parse occurrences

The coordinates bound the start, layer and binary split independently. This rectangular
index set includes candidate productions which may be ruled out by the local grammar
conditions. Its cardinality is polynomial in the degree cutoff and the alphabet sizes.
A Boolean word specifies a finite table by its characteristic function on these coordinates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- An occurrence fits the coordinate table if all its numerical fields are below `D`. -/
def ParseEvent.Bounded {V H : Type*} (e : ParseEvent V H) (D : ℕ) : Prop :=
  e.start < D ∧ e.layer < D ∧ match e.production with
    | .inl _ => True
    | .inr (b, _, _) => b < D

theorem ParseEvent.bounded_of_wellFormed {V H : Type*} (e : ParseEvent V H)
    (h : e.WellFormed) {D : ℕ} (hs : e.start < D) (hl : e.layer < D) : e.Bounded D := by
  refine ⟨hs, hl, ?_⟩
  cases hp : e.production with
  | inl v => trivial
  | inr s =>
    rcases s with ⟨b, i, j⟩
    have hb : b < e.layer := by simpa [ParseEvent.WellFormed, hp] using h
    exact hb.trans hl

/-- A candidate event has an interval, parent state and either a terminal or a split
together with the two ordered child states. -/
abbrev EventCode (V H : Type*) (D : ℕ) :=
  Fin D × Fin D × H × (V ⊕ (Fin D × H × H))

namespace EventCode

variable {V H : Type*} {D : ℕ}

/-- Decode a candidate event by taking the natural values of its start, layer and binary split
indices. -/
def event (c : EventCode V H D) : ParseEvent V H :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.map id (fun (b, i, j) => (b.val, i, j))⟩

theorem event_bounded (c : EventCode V H D) : c.event.Bounded D := by
  rcases c with ⟨l, d, h, v | ⟨b, i, j⟩⟩
  · exact ⟨l.isLt, d.isLt, trivial⟩
  · exact ⟨l.isLt, d.isLt, b.isLt⟩

/-- The coordinate tuple is recovered from the natural-valued event and its bounds. -/
def ofEvent (e : ParseEvent V H) (he : e.Bounded D) : EventCode V H D :=
  (⟨e.start, he.1⟩, ⟨e.layer, he.2.1⟩, e.state, match hp : e.production with
    | .inl v => .inl v
    | .inr (b, i, j) => .inr (⟨b, by simpa [hp] using he.2.2⟩, i, j))

@[simp] theorem event_ofEvent (e : ParseEvent V H) (he : e.Bounded D) :
    (ofEvent e he).event = e := by
  rcases e with ⟨l, d, h, v | ⟨b, i, j⟩⟩ <;> rfl

@[simp] theorem ofEvent_event (c : EventCode V H D) : ofEvent c.event (event_bounded c) = c := by
  rcases c with ⟨l, d, h, v | ⟨b, i, j⟩⟩ <;> rfl

/-- The bijection between event codes with indices in `Fin D` and parse events whose start,
layer and binary split are below `D`. -/
def boundedEquiv : EventCode V H D ≃ {e : ParseEvent V H // e.Bounded D} where
  toFun c := ⟨c.event, c.event_bounded⟩
  invFun e := ofEvent e.1 e.2
  left_inv := ofEvent_event
  right_inv e := Subtype.ext (event_ofEvent e.1 e.2)

theorem event_injective : Function.Injective (event (V := V) (H := H) (D := D)) :=
  fun _ _ h => boundedEquiv.injective (Subtype.ext h)

variable (V H) [Fintype V] [Fintype H] (D : ℕ)

theorem card : Fintype.card (EventCode V H D) =
    D * D * Fintype.card H * (Fintype.card V + D * Fintype.card H * Fintype.card H) := by
  simp [EventCode, Nat.mul_assoc]

/-- Enumerate the rectangular coordinate set with a single finite address. -/
noncomputable def enumerate (i : Fin (Fintype.card (EventCode V H D))) : ParseEvent V H :=
  event ((Fintype.equivFin (EventCode V H D)).symm i)

theorem enumerate_injective : Function.Injective (enumerate V H D) :=
  event_injective.comp (Fintype.equivFin _).symm.injective

theorem enumerate_bounded (i : Fin (Fintype.card (EventCode V H D))) :
    (enumerate V H D i).Bounded D := event_bounded _

theorem exists_enumerate_iff (e : ParseEvent V H) :
    (∃ i, enumerate V H D i = e) ↔ e.Bounded D := by
  constructor
  · rintro ⟨i, rfl⟩
    exact enumerate_bounded V H D i
  · intro he
    refine ⟨Fintype.equivFin _ (ofEvent e he), ?_⟩
    simp [enumerate]

/-- Table of all occurrences whose enumerated Boolean flags are set. -/
noncomputable def selected (x : Fin (Fintype.card (EventCode V H D)) → Bool) :
    Finset (ParseEvent V H) := by
  classical
  exact (Finset.univ.filter (fun i => x i = true)).image (enumerate V H D)

theorem mem_selected (x : Fin (Fintype.card (EventCode V H D)) → Bool) (e : ParseEvent V H) :
    e ∈ selected V H D x ↔ ∃ i, x i = true ∧ enumerate V H D i = e := by
  classical
  simp [selected]

@[simp] theorem enumerate_mem_selected (x : Fin (Fintype.card (EventCode V H D)) → Bool)
    (i : Fin (Fintype.card (EventCode V H D))) :
    enumerate V H D i ∈ selected V H D x ↔ x i = true := by
  rw [mem_selected]
  constructor
  · rintro ⟨j, hj, h⟩
    exact (enumerate_injective V H D h) ▸ hj
  · exact fun hi => ⟨i, hi, rfl⟩

/-- Boolean words and bounded occurrence tables are in bijection, without additional
bits for unused events or auxiliary witnesses. -/
noncomputable def selectedEquiv : (Fin (Fintype.card (EventCode V H D)) → Bool) ≃
    {T : Finset (ParseEvent V H) // ∀ e ∈ T, e.Bounded D} := by
  classical
  exact {
    toFun := fun x => ⟨selected V H D x, fun e he =>
      let ⟨i, _, hi⟩ := (mem_selected V H D x e).mp he
      hi ▸ enumerate_bounded V H D i⟩
    invFun := fun T i => decide (enumerate V H D i ∈ T.1)
    left_inv := fun x => by
      funext i
      simp
    right_inv := fun T => by
      apply Subtype.ext
      ext e
      rw [mem_selected]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simpa using hi
      · intro he
        obtain ⟨i, hi⟩ := (exists_enumerate_iff V H D e).mpr (T.2 e he)
        exact ⟨i, by simpa [hi] using he, hi⟩ }

@[simp] theorem selectedEquiv_apply (x : Fin (Fintype.card (EventCode V H D)) → Bool) :
    (selectedEquiv V H D x).1 = selected V H D x := rfl

end EventCode
end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HardnessCNF.lean
section

/-!
# Compiling a CNF test into a finite query program

The payload assigns one bit to each Boolean variable. Each occurrence of a literal
becomes one read state. A matching literal skips the rest of its clause, and an
exhausted clause goes directly to the rejecting halt.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

/-- The bit must equal the indicated polarity for this literal to hold. -/
abbrev Literal (k : ℕ) := Fin k × Bool

/-- A list of clauses over `k` Boolean variables. Each clause is a disjunction of signed
literals. -/
abbrev CNF (k : ℕ) := List (List (Literal k))

/-- Number of literal occurrences, counting repetitions within or across clauses. -/
def literalCount {k : ℕ} (φ : CNF k) : ℕ := (φ.map List.length).sum

/-- An assignment satisfies the formula when every clause contains a literal whose required bit
matches the assignment. -/
def Satisfies {k : ℕ} (φ : CNF k) (x : Fin k → Bool) : Prop :=
  ∀ clause ∈ φ, ∃ l ∈ clause, x l.1 = l.2

variable {k n : ℕ}

/-- The compiler reserves two halting states, then adds one state per literal. -/
def stateCount : CNF k → ℕ
  | [] => 2
  | clause :: φ => stateCount φ + clause.length

/-- The query evaluator has one control state per literal occurrence, in addition to its two
terminal states. -/
abbrev State (φ : CNF k) := Fin (stateCount φ)

theorem card_state (φ : CNF k) : Fintype.card (State φ) = 2 + literalCount φ := by
  rw [Fintype.card_fin]
  induction φ with
  | nil => rfl
  | cons c φ ih => simp [stateCount, literalCount] at ih ⊢; omega

/-- During assembly of a clause, the first matching literal jumps to `pass`
(the start of the remaining clauses), and exhaustion jumps to `reject`. -/
private structure Block (k n : ℕ) extends QueryProgram k (Fin n) where
  pass : Fin n
  reject : Fin n

private def liftStep : QueryStep k (Fin n) → QueryStep k (Fin (n + 1))
  | .halt b => .halt b
  | .read i lo hi => .read i lo.succ hi.succ

private def push (l : Literal k) (b : Block k n) : Block k (n + 1) where
  start := 0
  pass := b.pass.succ
  reject := b.reject.succ
  step := Fin.cases
    (.read l.1 (if l.2 then b.start.succ else b.pass.succ)
      (if l.2 then b.pass.succ else b.start.succ))
    (fun q => liftStep (b.step q))

/-- Existing states keep their behavior when a new literal is prepended. -/
private theorem eval_push_succ (l : Literal k) (b : Block k n) (x : Fin k → Bool)
    (f : ℕ) (q : Fin n) :
    (push l b).eval x f q.succ = b.eval x f q := by
  induction f generalizing q with
  | zero => cases h : b.step q <;> simp [QueryProgram.eval, push, h, liftStep]
  | succ f ih =>
    cases h : b.step q with
    | halt v => simp [QueryProgram.eval, push, h, liftStep]
    | read i lo hi =>
      cases hv : x i <;> simpa [QueryProgram.eval, push, h, liftStep, hv] using
        ih (if x i then hi else lo)

private def compileClause (b : Block k n) : (c : List (Literal k)) → Block k (n + c.length)
  | [] => { b with start := b.reject, pass := b.start }
  | l :: c => push l (compileClause b c)

private def compile : (φ : CNF k) → Block k (stateCount φ)
  | [] => (⟨⟨1, fun q => .halt (q == 1)⟩, 1, 0⟩ : Block k 2)
  | c :: φ => compileClause (compile φ) c

/-- A query program deciding whether the payload satisfies a CNF. -/
def query (φ : CNF k) : QueryProgram k (State φ) := (compile φ).toQueryProgram

private structure Correct (b : Block k n) (x : Fin k → Bool) (budget : ℕ)
    (pass start : Bool) : Prop where
  reject_ok : ∀ f, budget ≤ f → b.eval x f b.reject = false
  pass_ok : ∀ f, budget ≤ f → b.eval x f b.pass = pass
  start_ok : ∀ f, budget ≤ f → b.eval x f b.start = start

private theorem correct_push {b : Block k n} {x : Fin k → Bool} {budget : ℕ}
    {pass start : Bool} (h : Correct b x budget pass start) (l : Literal k) :
    Correct (push l b) x (budget + 1) pass (if x l.1 = l.2 then pass else start) := by
  constructor
  · intro f hf
    exact (eval_push_succ l b x f b.reject).trans (h.reject_ok f (by omega))
  · intro f hf
    exact (eval_push_succ l b x f b.pass).trans (h.pass_ok f (by omega))
  · intro f hf
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
    change (push l b).eval x (f + 1) 0 = _
    rw [QueryProgram.eval]
    have hp := (eval_push_succ l b x f b.pass).trans (h.pass_ok f (by omega))
    have hs := (eval_push_succ l b x f b.start).trans (h.start_ok f (by omega))
    cases h₁ : x l.1 <;> cases h₂ : l.2 <;> simp [push, h₁, h₂] at hp hs ⊢ <;> assumption

private def clauseValue (x : Fin k → Bool) (c : List (Literal k)) : Bool :=
  c.any (fun l => x l.1 == l.2)

private theorem eval_step_congr {Q : Type*} (p p' : QueryProgram k Q)
    (h : p.step = p'.step) (x : Fin k → Bool) (f : ℕ) (q : Q) :
    p.eval x f q = p'.eval x f q := by
  induction f generalizing q with
  | zero => simp only [QueryProgram.eval, h]
  | succ f ih =>
    simp only [QueryProgram.eval, h]
    cases p'.step q with
    | halt v => rfl
    | read i lo hi => exact ih _

private theorem correct_clause {b : Block k n} {x : Fin k → Bool} {budget : ℕ}
    {oldPass next : Bool} (h : Correct b x budget oldPass next) (c : List (Literal k)) :
    Correct (compileClause b c) x (budget + c.length) next (clauseValue x c && next) := by
  induction c with
  | nil =>
    have he (f : ℕ) (q : Fin n) :=
      eval_step_congr (compileClause b []).toQueryProgram b.toQueryProgram rfl x f q
    exact ⟨fun f hf => (he f b.reject).trans (h.reject_ok f hf),
      fun f hf => (he f b.start).trans (h.start_ok f hf),
      fun f hf => (he f b.reject).trans (h.reject_ok f hf)⟩
  | cons l c ih =>
    have h' := correct_push ih l
    change Correct (push l (compileClause b c)) x (budget + c.length + 1) next _
    convert h' using 1
    cases hb : x l.1 <;> cases hl : l.2 <;> simp [clauseValue, hb, hl]

private theorem correct_compile (φ : CNF k) (x : Fin k → Bool) :
    ∃ pass, Correct (compile φ) x (literalCount φ) pass (φ.all (clauseValue x)) := by
  induction φ with
  | nil =>
    refine ⟨true, ?_⟩
    constructor <;> intro f _ <;> cases f <;> rfl
  | cons c φ ih =>
    obtain ⟨pass, h⟩ := ih
    refine ⟨φ.all (clauseValue x), ?_⟩
    have hc := correct_clause h c
    simpa [compile, stateCount, literalCount, Nat.add_comm] using hc

/-- At most one query per literal is sufficient, including for formulas with
empty clauses and the empty conjunction. -/
theorem query_eval_iff (φ : CNF k) (x : Fin k → Bool) {fuel : ℕ}
    (hf : literalCount φ ≤ fuel) :
    (query φ).eval x fuel (query φ).start = true ↔ Satisfies φ x := by
  obtain ⟨_, h⟩ := correct_compile φ x
  rw [show (query φ).eval x fuel (query φ).start = φ.all (clauseValue x) from h.start_ok _ hf]
  simp [List.all_eq_true, clauseValue, Satisfies]

end HardnessCNF

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseIncidenceCNF.lean
section

/-! # Boolean clauses for the local incidence of an ordered parse

Each candidate production has one selection bit. Clauses require a root and both children
of each selected split, exclude ill-typed or conflicting events, and give every nonroot
production a parent. The clauses refer only to selection bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open HardnessCNF

variable {k : ℕ} {V H : Type*}

private noncomputable def positives (p : Fin k → Prop) : List (Literal k) := by
  classical exact ((List.finRange k).filter (fun i => decide (p i))).map (fun i => (i, true))

private noncomputable def whenClause (p : Prop) (c : List (Literal k)) : CNF k := by
  classical exact if p then [c] else []

private def targets (e : ParseEvent V H) : List (ℕ × ℕ × H) :=
  match e.production with
  | .inl _ => []
  | .inr (b, i, j) => [(e.start, b, i), (e.start + b + 1, e.layer - b - 1, j)]

private theorem mem_targets (e : ParseEvent V H) (l d : ℕ) (h : H) :
    (l, d, h) ∈ targets e ↔ e.Requests l d h := by
  rcases e with ⟨a, t, s, v | ⟨b,i,j⟩⟩ <;> simp [targets, ParseEvent.Requests]

/-- Clauses for a designated root and a finite enumeration of candidate productions. -/
noncomputable def incidenceCNF (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) : CNF k :=
  [positives (fun i => (event i).Matches l d h)] ++
    (List.finRange k).flatMap fun i =>
      whenClause (¬ (event i).WellFormed) [(i, false)] ++
      ((List.finRange k).flatMap fun j =>
        whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
          event i ≠ event j) [(i, false), (j, false)]) ++
      ((targets (event i)).map fun t =>
        (i, false) :: positives fun j => (event j).Matches t.1 t.2.1 t.2.2) ++
      whenClause (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
        (event j).Requests (event i).start (event i).layer (event i).state)

/-- The table whose events have selected flags. -/
noncomputable def selectedEvents (event : Fin k → ParseEvent V H) (x : Fin k → Bool) :
    Finset (ParseEvent V H) := by
  classical exact (Finset.univ.filter fun i => x i = true).image event

@[simp] theorem mem_selectedEvents (event : Fin k → ParseEvent V H) (x : Fin k → Bool)
    (e : ParseEvent V H) : e ∈ selectedEvents event x ↔ ∃ i, x i = true ∧ event i = e := by
  classical simp [selectedEvents]

private def satClause (x : Fin k → Bool) (c : List (Literal k)) : Prop :=
  ∃ a ∈ c, x a.1 = a.2

private theorem sat_positives (p : Fin k → Prop) (x : Fin k → Bool) :
    satClause x (positives p) ↔ ∃ i, p i ∧ x i = true := by
  classical simp [satClause, positives]

private theorem sat_cons_neg (i : Fin k) (c : List (Literal k)) (x : Fin k → Bool) :
    satClause x ((i, false) :: c) ↔ (x i = true → satClause x c) := by
  cases h : x i <;> simp [satClause, h]

private theorem sat_append (p q : CNF k) (x : Fin k → Bool) :
    Satisfies (p ++ q) x ↔ Satisfies p x ∧ Satisfies q x := by
  simp [Satisfies]; aesop

private theorem sat_flatMap {α : Type*} (s : List α) (f : α → CNF k) (x : Fin k → Bool) :
    Satisfies (s.flatMap f) x ↔ ∀ a ∈ s, Satisfies (f a) x := by
  simp [Satisfies]; aesop

private theorem sat_map {α : Type*} (s : List α) (f : α → List (Literal k))
    (x : Fin k → Bool) : Satisfies (s.map f) x ↔ ∀ a ∈ s, satClause x (f a) := by
  simp [Satisfies, satClause]

private theorem sat_single (c : List (Literal k)) (x : Fin k → Bool) :
    Satisfies [c] x ↔ satClause x c := by simp [Satisfies, satClause]

private theorem sat_when (p : Prop) (c : List (Literal k)) (x : Fin k → Bool) :
    Satisfies (whenClause p c) x ↔ (p → satClause x c) := by
  classical by_cases h : p <;> simp [whenClause, h, Satisfies, satClause]

/-- The satisfying assignments select exactly the locally valid tables with the given root. -/
theorem satisfies_incidenceCNF_iff (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H)
    (x : Fin k → Bool) :
    Satisfies (incidenceCNF event l d h) x ↔ IsParseTable (selectedEvents event x) l d h := by
  classical
  simp only [incidenceCNF, sat_append, sat_flatMap, sat_map, sat_single, sat_when,
    sat_cons_neg, sat_positives, List.mem_finRange, true_implies]
  have empty : ¬ satClause x [] := by simp [satClause]
  constructor
  · rintro ⟨⟨r, hr, xr⟩, hy⟩
    constructor
    · exact ⟨event r, (mem_selectedEvents ..).mpr ⟨r, xr, rfl⟩, hr⟩
    · intro e he
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      exact Classical.byContradiction fun hn => empty ((hy i).1.1.1 hn xi)
    · intro e he f hf hs ht
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact Classical.byContradiction fun hn => empty ((hy i).1.1.2 j ⟨hs, ht, hn⟩ xi xj)
    · intro e he a t v req
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      obtain ⟨j, hj, xj⟩ := (hy i).1.2 (a,t,v) ((mem_targets ..).mpr req) xi
      exact ⟨event j, (mem_selectedEvents ..).mpr ⟨j, xj, rfl⟩, hj⟩
    · intro e he
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      by_cases hr : (event i).Matches l d h
      · exact Or.inl hr
      · obtain ⟨j, hj, xj⟩ := (hy i).2 hr xi
        exact Or.inr ⟨event j, (mem_selectedEvents ..).mpr ⟨j, xj, rfl⟩, hj⟩
  · intro table
    obtain ⟨e, he, hr⟩ := table.root
    obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
    refine ⟨⟨i, hr, xi⟩, fun i => ?_⟩
    have mem (j : Fin k) (xj : x j = true) := (mem_selectedEvents event x (event j)).mpr ⟨j, xj, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro hn xi
      exact (hn (table.typed _ (mem _ xi))).elim
    · rintro j ⟨hs, ht, hn⟩ xi xj
      exact (hn (table.unique _ (mem _ xi) _ (mem _ xj) hs ht)).elim
    · rintro ⟨a,t,v⟩ hreq xi
      obtain ⟨f, hf, hm⟩ := table.children _ (mem _ xi) a t v ((mem_targets ..).mp hreq)
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact ⟨j, hm, xj⟩
    · intro hn xi
      obtain ⟨f, hf, hr⟩ := (table.parent _ (mem _ xi)).resolve_left hn
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact ⟨j, hr, xj⟩



@[simp] private theorem literalCount_zero : literalCount ([] : CNF k) = 0 := rfl

@[simp] private theorem literalCount_singleton (c : List (Literal k)) : literalCount [c] = c.length := by
  simp [literalCount]

private theorem literalCount_append (p q : CNF k) :
    literalCount (p ++ q) = literalCount p + literalCount q := by
  simp [literalCount]

private theorem literalCount_flatMap_le {α : Type*} (xs : List α) (f : α → CNF k) (M : ℕ)
    (h : ∀ a ∈ xs, literalCount (f a) ≤ M) :
    literalCount (xs.flatMap f) ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hx := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simpa [literalCount_append, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha hx

private theorem positives_length_le (p : Fin k → Prop) : (positives p).length ≤ k := by
  classical
  simp only [positives, List.length_map]
  simpa using List.length_filter_le (fun i => decide (p i)) (List.finRange k)

private theorem when_count_le (p : Prop) (c : List (Literal k)) :
    literalCount (whenClause p c) ≤ c.length := by
  classical by_cases h : p <;> simp [whenClause, h]

private theorem child_count_le (e : ParseEvent V H) (i : Fin k)
    (p : ℕ × ℕ × H → Fin k → Prop) :
    literalCount ((targets e).map fun t => (i, false) :: positives (p t)) ≤ 2 * (k + 1) := by
  cases he : e.production with
  | inl _ => simp [targets, he]
  | inr v =>
    obtain ⟨b, j, j'⟩ := v
    simp only [targets, he, List.map_cons, List.map_nil, literalCount, List.length_cons,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have h₁ := positives_length_le (p (e.start, b, j))
    have h₂ := positives_length_le (p (e.start + b + 1, e.layer - b - 1, j'))
    omega

/-- Quadratic bound on the number of literal occurrences read by the query program. -/
theorem literalCount_incidenceCNF_le (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) :
    literalCount (incidenceCNF event l d h) ≤ k + k * (5 * k + 4) := by
  classical
  rw [incidenceCNF, literalCount_append, literalCount_singleton]
  apply Nat.add_le_add (positives_length_le _)
  refine (literalCount_flatMap_le _ _ (5 * k + 4) ?_).trans (by simp)
  intro i _
  simp only [literalCount_append]
  have h₁ := when_count_le (¬ (event i).WellFormed) [(i, false)]
  have h₂ := literalCount_flatMap_le (List.finRange k) (fun j =>
    whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
      event i ≠ event j) [(i, false), (j, false)]) 2
      (fun j _ => when_count_le _ _)
  have h₃ := child_count_le (event i) i (fun t j => (event j).Matches t.1 t.2.1 t.2.2)
  have h₄ := when_count_le (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
    (event j).Requests (event i).start (event i).layer (event i).state)
  have h₅ := positives_length_le (fun j => (event j).Requests (event i).start
    (event i).layer (event i).state)
  simp only [List.length_cons, List.length_nil, List.length_finRange] at h₁ h₂ h₄
  omega

private theorem length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (M : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ M) : (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hx := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h a List.mem_cons_self) hx

private theorem when_length_le (p : Prop) (c : List (Literal k)) : (whenClause p c).length ≤ 1 := by
  classical by_cases h : p <;> simp [whenClause, h]

/-- Guarding each clause costs at most this many extra literals. -/
theorem length_incidenceCNF_le (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) :
    (incidenceCNF event l d h).length ≤ 1 + k * (k + 4) := by
  classical
  rw [incidenceCNF, List.length_append]
  apply Nat.add_le_add_left
  refine (length_flatMap_le _ _ (k + 4) ?_).trans (by simp)
  intro i _
  simp only [List.length_append, List.length_map]
  have h₁ := when_length_le (¬ (event i).WellFormed) [(i, false)]
  have h₂ := length_flatMap_le (List.finRange k) (fun j =>
    whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
      event i ≠ event j) [(i, false), (j, false)]) 1
      (fun j _ => when_length_le _ _)
  have h₃ : (targets (event i)).length ≤ 2 := by
    cases he : (event i).production with
    | inl _ => simp [targets, he]
    | inr v => obtain ⟨b,u,v⟩ := v; simp [targets, he]
  have h₄ := when_length_le (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
    (event j).Requests (event i).start (event i).layer (event i).state)
  simp only [List.length_finRange, Nat.mul_one] at h₂
  omega

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MatchClauses.lean
section

/-! # Boolean flags for matching finite words

Each match flag is equivalent to a conjunction of prescribed bit values.
There is one binary implication per bit and one clause for the converse.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open scoped Classical

variable {k : ℕ} {I : Type*} [Fintype I]

private noncomputable def indices (I : Type*) [Fintype I] : List I :=
  (List.finRange _).map (Fintype.equivFin I).symm

@[simp] private theorem mem_indices (i : I) : i ∈ indices I := by
  simp [indices]
  exact (Fintype.equivFin I).symm.surjective i

@[simp] private theorem length_indices : (indices I).length = Fintype.card I := by
  simp [indices]

/-- Conjunction over a finite index type. -/
noncomputable def meetCNF (c : I → CNF k) : CNF k := (indices I).flatMap c

theorem satisfies_meetCNF (c : I → CNF k) (x : Fin k → Bool) :
    Satisfies (meetCNF c) x ↔ ∀ i, Satisfies (c i) x := by
  simp [Satisfies, meetCNF]
  aesop

theorem literalCount_meetCNF_const (c : I → CNF k) (n : ℕ) (hc : ∀ i, literalCount (c i) = n) :
    literalCount (meetCNF c) = Fintype.card I * n := by
  have h (s : List I) : literalCount (s.flatMap c) = s.length * n := by
    induction s with
    | nil => simp [literalCount]
    | cons i s ih =>
      change literalCount (c i ++ s.flatMap c) = (s.length + 1) * n
      rw [Nat.add_mul, Nat.one_mul, ← ih, ← hc i]
      simp [literalCount, Nat.add_comm]
  simpa [meetCNF] using h (indices I)

/-- A flag is set exactly when the payload bits match the specified word. -/
noncomputable def matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool) : CNF k :=
  ((flag, true) :: (indices I).map (fun i => (bit i, !(target i)))) ::
    (indices I).map (fun i => [(flag, false), (bit i, target i)])

theorem satisfies_matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool)
    (x : Fin k → Bool) :
    Satisfies (matchClauses flag bit target) x ↔ (x flag = true ↔ ∀ i, x (bit i) = target i) := by
  have hneg (i : I) : (x (bit i) = !target i) ↔ x (bit i) ≠ target i := by
    cases x (bit i) <;> cases target i <;> decide
  simp only [Satisfies, matchClauses, List.forall_mem_cons, List.forall_mem_map,
    List.exists_mem_cons_iff, mem_indices, forall_const, List.not_mem_nil, false_and,
    exists_false, or_false]
  have hreverse : (∃ l ∈ (indices I).map (fun i => (bit i, !target i)), x l.1 = l.2) ↔
      ∃ i, x (bit i) ≠ target i := by
    constructor
    · rintro ⟨_, hm, hx⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨i, (hneg i).mp hx⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, List.mem_map.mpr ⟨i, mem_indices _, rfl⟩, (hneg i).mpr hi⟩
  rw [hreverse]
  cases x flag <;> simp

theorem literalCount_matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool) :
    literalCount (matchClauses flag bit target) = 3 * Fintype.card I + 1 := by
  simp [literalCount, matchClauses, Function.comp_def, Nat.mul_comm]
  omega

end HardnessCNF

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExactOneClauses.lean
section

/-!
# Exact-one clauses for a CNF verifier

Each clause selects one literal occurrence. Its selector requires that occurrence
to be true and all earlier occurrences to be false. Each implication uses one
filler bit in an exact-one triple. Pairs outside the triangular part of the table
receive a singleton constraint fixing their filler to false.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF
variable {k : ℕ}

/-- An exact-one constraint counts literal occurrences, including repetitions. -/
def Holds (φ : CNF k) (x : Fin k → Bool) : Prop :=
  ∀ c ∈ φ, c.countP (fun l => x l.1 == l.2) = 1

/-- A literal occurrence identified by its clause and its position within that clause. -/
abbrev Occ (φ : CNF k) := Σ c : Fin φ.length, Fin (φ[c].length)

/-- An ordered pair of literal occurrences in the same clause, including pairs with equal
positions. -/
abbrev PairOcc (φ : CNF k) := Σ c : Fin φ.length, Fin (φ[c].length) × Fin (φ[c].length)

/-- Variables of the exact-one encoding, partitioned into original data bits, occurrence
selectors, and pair fillers. -/
abbrev Slot (φ : CNF k) := Fin k ⊕ (Occ φ ⊕ PairOcc φ)

/-- Total number of Boolean variables in the exact-one encoding of the formula. -/
def width (φ : CNF k) := Fintype.card (Slot φ)

/-- Number the three kinds of exact-one variables by finite ordinals. -/
noncomputable def index (φ : CNF k) : Slot φ ≃ Fin (width φ) := Fintype.equivFin _

/-- Variable index in the exact-one encoding that carries the original Boolean variable `v`. -/
noncomputable def data (φ : CNF k) (v : Fin k) : Fin (width φ) := index φ (.inl v)

/-- Variable index marking occurrence `i` as the selected literal in clause `c`. -/
noncomputable def selector (φ : CNF k) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    Fin (width φ) := index φ (.inr (.inl ⟨c,i⟩))

/-- Variable index for the filler attached to ordered positions `i,j` in clause `c`. -/
noncomputable def filler (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    Fin (width φ) := index φ (.inr (.inr ⟨c,i,j⟩))

/-- Recover the original assignment from an assignment to the enlarged exact-one variable set. -/
noncomputable def original (φ : CNF k) (x : Fin (width φ) → Bool) : Fin k → Bool :=
  x ∘ data φ

/-- Bit required by selector `i` when testing occurrence `j ≤ i`. -/
def needed (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    Bool :=
  let l := φ[c][j]
  if j = i then y l.1 == l.2 else !(y l.1 == l.2)

/-- Clause of positive occurrence selectors requiring exactly one selected position in the
original clause. -/
noncomputable def selectorClause (φ : CNF k) (c : Fin φ.length) : List (Literal (width φ)) :=
  (List.finRange (φ[c].length)).map fun i => (selector φ c i, true)

/-- Exact-one constraint comparing a candidate selector at `i` with occurrence `j`, with a
filler bit making the choice canonical. -/
noncomputable def pairClause (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    List (Literal (width φ)) :=
  let l := φ[c][j]
  if j ≤ i then [(selector φ c i, true), (data φ l.1, if j = i then !l.2 else l.2),
    (filler φ c i j, true)]
  else [(filler φ c i j, false)]

/-- The selector clause and all ordered-pair constraints for one clause of the original
formula. -/
noncomputable def rows (φ : CNF k) (c : Fin φ.length) : CNF (width φ) :=
  selectorClause φ c :: (List.finRange (φ[c].length)).flatMap fun i =>
    (List.finRange (φ[c].length)).map (pairClause φ c i)

/-- Polynomial-size exact-one CNF with original, selector and filler variables. -/
noncomputable def augment (φ : CNF k) : CNF (width φ) :=
  (List.finRange φ.length).flatMap (rows φ)

/-- Exactly one occurrence selector in clause `c` is true under assignment `x`. -/
noncomputable def selectedOnce (φ : CNF k) (x : Fin (width φ) → Bool) (c : Fin φ.length) : Prop :=
  (List.finRange (φ[c].length)).countP (fun i => x (selector φ c i)) = 1

private def exactlyOne {n : ℕ} (x : Fin n → Bool) (c : List (Literal n)) : Prop :=
  c.countP (fun l => x l.1 == l.2) = 1

private theorem exactlyOne_selector (φ : CNF k) (x : Fin (width φ) → Bool)
    (c : Fin φ.length) : exactlyOne x (selectorClause φ c) ↔ selectedOnce φ x c := by
  simp [exactlyOne, selectorClause, selectedOnce, List.countP_map, Function.comp_def]

private theorem triple (a b f : Bool) :
    ((if f then 1 else 0) + (if !b then 1 else 0) + (if a then 1 else 0) = 1) ↔
      (a = true → b = true) ∧ f = (b && !a) := by
  cases a <;> cases b <;> cases f <;> decide

private theorem exactlyOne_pair (φ : CNF k) (x : Fin (width φ) → Bool)
    (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    exactlyOne x (pairClause φ c i j) ↔
      if j ≤ i then
        (x (selector φ c i) = true → needed φ (original φ x) c i j = true) ∧
        x (filler φ c i j) = (needed φ (original φ x) c i j && !(x (selector φ c i)))
      else x (filler φ c i j) = false := by
  by_cases hji : j ≤ i
  · have complement :
        (x (data φ (φ[c][j]).1) == (if j = i then !(φ[c][j]).2 else (φ[c][j]).2)) =
          !(needed φ (original φ x) c i j) := by
      unfold needed original
      simp only [Function.comp_apply]
      split <;> cases h : x (data φ (φ[c][j]).1) <;> cases hp : (φ[c][j]).2 <;> rfl
    simp only [exactlyOne, pairClause, ite_eq_left hji, List.countP_cons, List.countP_nil,
      Nat.zero_add, complement, beq_iff_eq]
    exact triple _ _ _
  · cases hx : x (filler φ c i j) <;> simp [exactlyOne, pairClause, hji, hx]

/-- Exact-one satisfaction determines one selector per clause, forces the tested
literal or its negation when that selector is true, and determines every filler bit. -/
theorem holds_augment_iff (φ : CNF k) (x : Fin (width φ) → Bool) :
    Holds (augment φ) x ↔ (∀ c, selectedOnce φ x c) ∧ ∀ c i j,
      if j ≤ i then
        (x (selector φ c i) = true → needed φ (original φ x) c i j = true) ∧
        x (filler φ c i j) = (needed φ (original φ x) c i j && !(x (selector φ c i)))
      else x (filler φ c i j) = false := by
  change (∀ row ∈ augment φ, exactlyOne x row) ↔ _
  have hh : (∀ row ∈ augment φ, exactlyOne x row) ↔
      ∀ c, exactlyOne x (selectorClause φ c) ∧ ∀ i j, exactlyOne x (pairClause φ c i j) := by
    simp only [augment, rows, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_map, forall_exists_index, or_imp, forall_and]
    aesop
  rw [hh]
  simp only [exactlyOne_selector, exactlyOne_pair, forall_and]

end ExactOne

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PerronSimplex.lean
section

/-!
# Counting monomials of bounded total degree for Perron's theorem

Bound the exponent of the first input variable by `B` and the sum of the
remaining `m` exponents by `B`. Substituting polynomials of degree at most
`D` gives output monomials of total degree at most `2 * B * D`.
Dividing each output exponent by `2 * (D + 1)` places the quotients in the
simplex of degree `B`. The remainders account for at most `B` possibilities
when `B = (2 * (D + 1)) ^ m`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- Exponents of the monomials of total degree at most `d` in `m` variables. -/
abbrev Simplex (m d : ℕ) := {e : Fin m → Fin (d + 1) // ∑ i, (e i).val ≤ d}

/-- Degree bound on each of the two input blocks. -/
def perronRadius (m D : ℕ) : ℕ := (2 * (D + 1)) ^ m

/-- Total degree bound on the resulting polynomial relation. -/
def perronSimplexBound (m D : ℕ) : ℕ := 2 * perronRadius m D

/-- Divide each exponent by `q`, keeping both quotient and remainder. -/
private def divideSimplex {m d B q : ℕ} (hq : 0 < q) (hd : d ≤ B * q) :
    Simplex m d ↪ Simplex m B × (Fin m → Fin q) where
  toFun e := by
    have hsum : (∑ i, (e.val i).val / q) ≤ B := by
      apply Nat.le_of_mul_le_mul_right _ hq
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (e.val i).val q).trans
        (e.prop.trans hd)
    let quotient (i : Fin m) : Fin (B + 1) := ⟨(e.val i).val / q, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((e.val j).val / q))
        (Finset.mem_univ i)).trans hsum)⟩
    exact (⟨quotient, hsum⟩, fun i ↦ ⟨(e.val i).val % q, Nat.mod_lt _ hq⟩)
  inj' := by
    intro e f h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hdiv : (e.val i).val / q = (f.val i).val / q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.1.val i).val) h
    have hmod : (e.val i).val % q = (f.val i).val % q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.2 i).val) h
    calc
      _ = (e.val i).val % q + q * ((e.val i).val / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hmod, hdiv, Nat.mod_add_div]

/-- There are strictly more input monomials in the two blocks than there are
output monomials of the possible substituted degrees. -/
theorem perron_simplex_card_lt (m D : ℕ) :
    Fintype.card (Simplex m (perronSimplexBound m D * D)) <
      Fintype.card (Fin (perronRadius m D + 1) × Simplex m (perronRadius m D)) := by
  let B := perronRadius m D
  let q := 2 * (D + 1)
  have hq : 0 < q := Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos D)
  have hd : perronSimplexBound m D * D ≤ B * q := by
    change 2 * B * D ≤ B * (2 * (D + 1))
    rw [Nat.mul_comm 2 B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hle := Fintype.card_le_of_embedding (divideSimplex (m := m) hq hd)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hle ⊢
  change _ ≤ Fintype.card (Simplex m B) * B at hle
  have : Nonempty (Simplex m B) := ⟨⟨fun _ ↦ 0, by simp⟩⟩
  exact hle.trans_lt (by rw [Nat.mul_comm]; exact
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) Fintype.card_pos)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end
