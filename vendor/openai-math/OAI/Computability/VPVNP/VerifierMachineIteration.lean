-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.VerifierMachineSelector
import Mathlib.Data.Nat.Bitwise
import OAI.Computability.VPVNP.MonicGraphRelation
import OAI.Computability.BinPacking.CookLevin.ConfigIndex

-- OAI/Computability/VPVNP/OracleBinaryTarget.lean
section

/-!
# Comparing a queried exponent against a count register

One static Boolean expression per possible count compares the query's binary
digits with the fixed count. Values exceeding the number of available flags
therefore produce a zero target row and are rejected by the row-count circuit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleBinaryTarget

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {V : Type*} {w : ℕ}

private def mismatch (wire : Fin w → V) (j : ℕ) (i : Fin w) : Expr V :=
  if j.testBit i.val then .not (.input (wire i)) else .input (wire i)

/-- Boolean equality test between the wired binary word and the natural-number target,
returning false when the target exceeds the word's range. -/
def expr (wire : Fin w → V) (j : ℕ) : Expr V :=
  if j < 2 ^ w then .not (Expr.disjoin ((List.finRange w).map (mismatch wire j)))
  else .const false

private theorem mismatch_eval (wire : Fin w → V) (j : ℕ) (i : Fin w) (x : V → Bool) :
    (mismatch wire j i).eval x = true ↔ x (wire i) ≠ j.testBit i.val := by
  cases h : j.testBit i.val <;> cases h' : x (wire i) <;> simp [mismatch, Expr.eval, h, h']

theorem expr_eval (wire : Fin w → V) (j z : ℕ) (hz : z < 2 ^ w) (x : V → Bool)
    (hx : ∀ i, x (wire i) = z.testBit i.val) : (expr wire j).eval x = decide (z = j) := by
  apply Bool.eq_iff_iff.mpr
  by_cases hj : j < 2 ^ w
  · simp only [expr, hj, ite_true, Expr.eval, Bool.not_eq_true', decide_eq_true_eq]
    rw [Bool.eq_false_iff]
    simp only [ne_eq, Expr.eval_disjoin_true, List.mem_map, List.mem_finRange, true_and,
      exists_exists_eq_and, mismatch_eval, not_exists, not_not, hx]
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < w
      · exact h ⟨t, ht⟩
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt ht)
        rw [Nat.testBit_eq_false_of_lt (hz.trans_le hp), Nat.testBit_eq_false_of_lt (hj.trans_le hp)]
    · rintro rfl
      exact fun _ ↦ rfl
  · have hne : z ≠ j := by omega
    simp [expr, hj, hne, Expr.eval]

theorem expr_size_le (wire : Fin w → V) (j : ℕ) : (expr wire j).size ≤ w * 3 + 2 := by
  unfold expr
  split
  · have h := Expr.size_disjoin_le ((List.finRange w).map (mismatch wire j)) 2 (by
      intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      unfold mismatch
      split <;> simp [Expr.size])
    simp only [List.length_map, List.length_finRange] at h
    change _ + 1 ≤ _
    omega
  · change 1 ≤ _
    omega

end OracleBinaryTarget

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseOracleCircuit.lean
section

/-!
# A polynomial-size Boolean checker for coefficient queries

The query contains the input word and a fixed-width binary exponent at each
label address. Guess bits select events. Static advice supplies the incidence
clauses and the terminal and label tags of each event. The circuit accepts
exactly those flags whose leaf and production tallies match the query.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar VerifierNetwork HardnessCNF
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)
open scoped Classical

variable {m D k L W : ℕ} {H : Type} [Fintype H]
/-- A paired input variable indexed by a word position and one of its two Boolean values. -/
abbrev Var (m : ℕ) := Fin m × Bool
/-- A terminal or binary production label for the grammar on the paired input variables through
degree `D`. -/
abbrev Label (m D : ℕ) (H : Type) := GrammarLabel (Var m) H D
/-- A tally row indexed by either a paired input variable or a grammar production label. -/
abbrev Row (m D : ℕ) (H : Type) := Var m ⊕ Label m D H
/-- The checker input addresses for the public word and packed label exponents, followed by a
separate address space for the guessed event flags. -/
abbrev Input (m L W k : ℕ) := Fin (m + L * W) ⊕ Fin k

/-- Public query layout, with the word first and little-endian label exponents next. -/
def query (x : Fin m → Bool) (z : Fin L → ℕ) (W : ℕ) : Fin (m + L * W) → Bool :=
  Fin.append x fun j ↦ let ij := finProdFinEquiv.symm j; (z ij.1).testBit ij.2.val

/-- Test whether the candidate event at a flag address carries the terminal or production tag
counted by the given row. -/
noncomputable def mask (M : ParseOracleMetadata (Var m) H D k) :
    Row m D H → Fin k → Bool
  | .inl v, i => decide (M.terminal i = some v)
  | .inr l, i => decide (M.label i = some l)

/-- The queried count at each terminal and production. -/
noncomputable def wanted (addr : Label m D H → Fin L) (x : Fin m → Bool)
    (z : Fin L → ℕ) : Row m D H → ℕ :=
  Sum.elim (pairedExponent x) (z ∘ addr)

private def targetExpr (addr : Label m D H → Fin L) (r : Row m D H) (j : Fin (k+1)) :
    Expr (Input m L W k) :=
  match r with
  | .inl (i, b) =>
    let x : Expr (Input m L W k) := .input (.inl (Fin.castAdd (L*W) i))
    let matchingBit := if b then x else .not x
    if j.val = 0 then .not matchingBit else if j.val = 1 then matchingBit else .const false
  | .inr l =>
    OracleBinaryTarget.expr (fun t : Fin W ↦ .inl (Fin.natAdd m (finProdFinEquiv (addr l, t)))) j.val

omit [Fintype H] in
private theorem target_eval (addr : Label m D H → Fin L) (x : Fin m → Bool) (z : Fin L → ℕ)
    (hz : ∀ l, z (addr l) < 2^W) (flags : Fin k → Bool) (r : Row m D H) (j : Fin (k+1)) :
    (targetExpr addr r j).eval (Sum.elim (query x z W) flags) = decide (wanted addr x z r = j.val) := by
  rcases r with ⟨i,b⟩ | l
  · cases b <;> cases hx : x i <;> by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;>
      simp [targetExpr, wanted, pairedExponent_apply, query, Expr.eval, hx, h₀, h₁] <;> omega
  · apply OracleBinaryTarget.expr_eval _ _ _ (hz l)
    intro i
    simp only [Sum.elim_inl, query, Fin.append_right, Equiv.symm_apply_apply]

private def initExpr (addr : Label m D H → Fin L) :
    OracleTally.Input (Row m D H) k → Expr (Input m L W k)
  | .inl i => .input (.inr i)
  | .inr (r,j) => targetExpr addr r j

private noncomputable def tallyInput (addr : Label m D H → Fin L) (W k : ℕ) :
    Frame (Input m L W k) (OracleTally.Input (Row m D H) k) :=
  (Frame.initial id).step (initExpr addr)

private noncomputable def tallyFrame (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) : Frame (Input m L W k) Unit :=
  (OracleTally.frame (mask M)).subst (tallyInput addr W k)

private def finish (M : ParseOracleMetadata (Var m) H D k) (_ : Unit) :
    Expr (Input m L W k ⊕ Unit) :=
  .and (.input (.inr ())) (OracleCNFExpr.formula (fun i ↦ .inl (.inr i)) M.clauses)

/-- The query evaluator is independent of all actual queried exponent and word values. -/
noncomputable def frame (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) : Frame (Input m L W k) Unit :=
  (tallyFrame M addr W).withInput.step (finish M)

omit [Fintype H] in
private theorem rowCount_mask (M : ParseOracleMetadata (Var m) H D k)
    (flags : Fin k → Bool) (r : Row m D H) :
    OracleTally.rowCount (mask M) flags r =
      Sum.elim (tallyFlags M.terminal flags) (tallyFlags M.label flags) r := by
  cases r <;> simp only [OracleTally.rowCount, mask, Sum.elim_inl, Sum.elim_inr,
    tallyFlags_apply, Finset.card_filter, Bool.and_eq_true, decide_eq_true_eq, and_comm]

theorem frame_eval_iff (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) (flags : Fin k → Bool) :
    (frame M addr W).eval (Sum.elim (query x z W) flags) () = true ↔
      M.Accepts (pairedExponent x) e flags := by
  let bits := Sum.elim (query x z W) flags
  have hi : (tallyInput addr W k).eval bits =
      Sum.elim flags (Function.uncurry fun r j ↦ decide (wanted addr x z r = j.val)) := by
    funext i
    cases i with
    | inl i => simp [tallyInput, initExpr, Expr.eval, bits]
    | inr ij =>
      have hi0 : (Frame.initial (id : Input m L W k → _)).eval bits = bits :=
        funext fun _ ↦ Frame.initial_eval ..
      rw [tallyInput, Frame.step_eval, hi0]
      exact target_eval addr x z hz flags ij.1 ij.2
  change (frame M addr W).eval bits () = true ↔ _
  rw [frame, Frame.step_eval]
  simp only [finish, Expr.eval, Bool.and_eq_true, Frame.withInput_eval_inr, OracleCNFExpr.formula_eval_iff]
  have hflags : (tallyFrame M addr W).withInput.eval bits ∘ (fun i : Fin k ↦ .inl (.inr i)) = flags := by
    funext i
    simp [bits]
  rw [hflags, tallyFrame, Frame.subst_eval, hi, OracleTally.frame_eval_iff,
    OracleTally.rowCountsOK_oneHot_iff]
  simp only [rowCount_mask, wanted, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, he, ParseOracleMetadata.Accepts, DFunLike.ext_iff]
  tauto

omit [Fintype H] in
private theorem init_size_le (addr : Label m D H → Fin L) (u : OracleTally.Input (Row m D H) k) :
    (initExpr (W := W) addr u).size ≤ W*3 + 3 := by
  rcases u with i | ⟨r,j⟩
  · change 1 ≤ _; omega
  · cases r with
    | inl v =>
      rcases v with ⟨i,b⟩
      cases b <;> by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;>
        simp [initExpr, targetExpr, h₀, h₁, Expr.size]
    | inr l => exact (OracleBinaryTarget.expr_size_le _ _).trans (by omega)

/-- The frame size is polynomial in the static flag count, row count, exponent
word width, and length of the incidence formula. -/
theorem frame_size_le (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) :
    let r := Fintype.card (Row m D H)
    (frame M addr W).size ≤
      ((k + r*(k+1))*(W*3+3) + (k + r*(k+1)) + k*((k+r*(k+1))*8) +
        (r*(k+1)*10+2) + (3*literalCount M.clauses + 3*M.clauses.length+4)) := by
  have hinit := Frame.step_size_le (Frame.initial (id : Input m L W k → _)) (initExpr addr)
    (W*3+3) (fun u ↦ init_size_le addr u)
  have hin : Fintype.card (OracleTally.Input (Row m D H) k) =
      k + Fintype.card (Row m D H)*(k+1) := by
    change Fintype.card (Fin k ⊕ Row m D H × Fin (k+1)) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [Frame.initial_size, zero_add, hin] at hinit
  change (tallyInput addr W k).size ≤ _ at hinit
  have hscan := OracleTally.frame_size_le (mask M)
  have hfinish := Frame.step_size_le (tallyFrame M addr W).withInput (finish M)
    (3*literalCount M.clauses+3*M.clauses.length+4) (by
      intro i
      have h := OracleCNFExpr.formula_size_le (W := Input m L W k ⊕ Unit) (fun j ↦ .inl (.inr j)) M.clauses
      change 1 + _ + 1 ≤ _
      omega)
  simp only [Frame.withInput_size, tallyFrame, Frame.subst_size,
    Fintype.card_unit, one_mul] at hfinish
  change (frame M addr W).size ≤ _ at hfinish
  omega

/-- The circuit size is polynomial in the static flag count, row count, exponent
word width, and length of the incidence formula. -/
theorem circuitSize_le (M : ParseOracleMetadata (Var m) H D k)
    (addr : Label m D H → Fin L) (W : ℕ) :
    let r := Fintype.card (Row m D H)
    (frame M addr W).circuitSize () ≤ 4 *
      ((k + r*(k+1))*(W*3+3) + (k + r*(k+1)) + k*((k+r*(k+1))*8) +
        (r*(k+1)*10+2) + (3*literalCount M.clauses + 3*M.clauses.length+4)) :=
  ((frame M addr W).circuitSize_le ()).trans (Nat.mul_le_mul_left _ (frame_size_le M addr W))

end ParseOracle

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineInitial.lean
section

/-!
# Loading the coefficient machine's Boolean registers

An initial state bit reads the decoder's empty-program flag or its complement.
At a first-tape input position the symbol-two register reads the input bit, and
the symbol-one register reads its complement.
All other cells initially contain the blank symbol.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {n r : ℕ}

/-- Initialize each one-hot register using at most a single input and a negation. -/
def initialRegisterExpr (input : Fin n → ι) (empty : ι) : WindowRegister n r → Expr ι
  | .inl q =>
    if 1 = q.val then .input empty else if 2 = q.val then .not (.input empty) else .const false
  | .inr (true, _, s) => .const (decide ((0 : Symbol) = s))
  | .inr (false, i, s) =>
    if h : r ≤ i.val ∧ i.val - r < n then
      let j : Fin n := ⟨i.val - r, h.2⟩
      if (2 : Symbol) = s then .input (input j) else if (1 : Symbol) = s then .not (.input (input j)) else .const false
    else .const (decide ((0 : Symbol) = s))

theorem initialRegisterExpr_eval (input : Fin n → ι) (empty : ι) (v : ι → Bool) (x : Fin n → Bool)
    (p : Program) (hx : ∀ i, v (input i) = x i) (he : v empty = decide (p.extra = 0))
    (j : WindowRegister n r) :
    (initialRegisterExpr input empty j).eval v = registerEncoding (windowInitial p r x) j := by
  cases j with
  | inl q =>
    have hs : (windowInitial p r x).state.val = if p.extra = 0 then 1 else 2 := by
      unfold windowInitial
      split <;> rfl
    simp only [registerEncoding, hs]
    by_cases h : p.extra = 0 <;> by_cases h₁ : 1 = q.val <;> by_cases h₂ : 2 = q.val <;>
      simp [initialRegisterExpr, h, h₁, h₂, Expr.eval, he]
    omega
  | inr reg =>
    rcases reg with ⟨b,i,s⟩
    cases b with
    | true => rfl
    | false =>
      by_cases h : r ≤ i.val ∧ i.val - r < n
      · cases hb : x ⟨i.val - r, h.2⟩ <;> by_cases h₁ : (1 : Symbol) = s <;> by_cases h₂ : (2 : Symbol) = s <;>
          simp [initialRegisterExpr, registerEncoding, windowInitial, h, h₁, h₂, Expr.eval, hx,
            hb]
        exact (by decide : (1 : Symbol) ≠ 2) (h₁.trans h₂.symm)
      · simp [initialRegisterExpr, registerEncoding, windowInitial, h, Expr.eval]

theorem initialRegisterExpr_size_le (input : Fin n → ι) (empty : ι) (j : WindowRegister n r) :
    (initialRegisterExpr input empty j).size ≤ 2 := by
  rcases j with q | ⟨b,i,s⟩
  · simp only [initialRegisterExpr]
    split_ifs <;> simp [Expr.size]
  · cases b <;> simp only [initialRegisterExpr]
    · split_ifs <;> simp [Expr.size]
    · simp [Expr.size]

end UniversalMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineCell.lean
section

/-!
# One tape cell in the Boolean coefficient verifier

For a fixed candidate move, the destination reads a blank at the boundary, the written
symbol at the old head, and the old symbol at every other source. A disjunction over the
three moves selects this candidate, and a multiplexer preserves the tape on halted branches.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {r : ℕ}

/-- The symbol bit at a destination for a fixed candidate move. -/
private def movedCell (old : WindowCell r → Symbol → Expr ι) (write : Symbol → Expr ι)
    (d : Fin 3) (i : WindowCell r) (s : Symbol) : Expr ι :=
  match shiftSource d i with
  | none => .const (decide ((0 : Symbol) = s))
  | some j => if j = windowCenter r then write s else old j s

/-- The new one-hot bit for symbol `s` at tape cell `i`. -/
def cellNext (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) : Expr ι :=
  Expr.mux present
    (Expr.disjoin (List.ofFn fun d => Expr.and (move d) (movedCell old write d i s)))
    (old i s)

theorem cellNext_eval_none (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (x : ι → Bool)
    (hp : present.eval x = false) :
    (cellNext old present write move i s).eval x = (old i s).eval x := by
  simp [cellNext, hp]

private theorem movedCell_eval (old : WindowCell r → Symbol → Expr ι)
    (write : Symbol → Expr ι) (d : Fin 3) (i : WindowCell r) (s : Symbol)
    (x : ι → Bool) (tape : WindowTape r) (w : Symbol)
    (ho : ∀ j a, (old j a).eval x = decide (tape j = a))
    (hw : ∀ a, (write a).eval x = decide (w = a)) :
    (movedCell old write d i s).eval x = decide (windowUpdate tape w d i = s) := by
  cases h : shiftSource d i with
  | none => simp [movedCell, windowUpdate, h, Expr.eval]
  | some j =>
    by_cases hc : j = windowCenter r <;> simp [movedCell, windowUpdate, h, hc, ho, hw]

theorem cellNext_eval_some (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (x : ι → Bool)
    (tape : WindowTape r) (w d : Fin 3)
    (hp : present.eval x = true)
    (ho : ∀ j a, (old j a).eval x = decide (tape j = a))
    (hw : ∀ a, (write a).eval x = decide (w = a))
    (hm : ∀ k, (move k).eval x = decide (d = k)) :
    (cellNext old present write move i s).eval x = decide (windowUpdate tape w d i = s) := by
  simp only [cellNext, Expr.eval_mux, hp, ite_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and, Expr.eval,
    Bool.and_eq_true, hm, decide_eq_true_eq, movedCell_eval old write _ i s x tape w ho hw]
  simp

theorem cellNext_size_le (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (C : ℕ)
    (ho : ∀ j a, (old j a).size ≤ C) (hp : present.size ≤ C)
    (hw : ∀ a, (write a).size ≤ C) (hm : ∀ k, (move k).size ≤ C) :
    (cellNext old present write move i s).size ≤ 12 * (C + 1) := by
  have hpos := present.size_pos
  have hcell (d : Fin 3) : (movedCell old write d i s).size ≤ C := by
    unfold movedCell
    split
    · simp only [Expr.size]
      omega
    · split <;> first | exact hw s | exact ho _ s
  have hall := Expr.size_disjoin_le
    (List.ofFn fun d => Expr.and (move d) (movedCell old write d i s)) (2 * C + 1) (by
      intro e he
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size]
      have := hcell d
      have := hm d
      omega)
  simp only [List.length_ofFn] at hall
  simp only [cellNext, Expr.mux, Expr.size]
  have := ho i s
  omega

end UniversalMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineRegisters.lean
section

/-!
# Boolean register transitions for the coefficient machine

Each register tests one state or one symbol in a cell of one of the two tapes.
The decoder supplies one bit per transition record. A Boolean choice selects the
branch of the current row, including its write and motion fields. A missing
branch rejects, except for canonical zero padding after an accepting halt.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

variable {ι : Type*} {n r : ℕ}

private def fallbackState (accept choice : Expr ι) (q : Fin (n + 2)) : Expr ι :=
  Expr.mux (.and accept (.not choice)) (.const (decide (1 = q.val))) (.const (decide (0 = q.val)))

private theorem fallbackState_eval (input : ι → Bool) {e : ℕ} (c : WindowConfig e r) (bit : Bool)
    (accept choice : Expr ι) (ha : accept.eval input = decide (c.state.val = 1))
    (hb : choice.eval input = bit) (q : Fin (n + 2)) :
    (fallbackState accept choice q).eval input =
      decide ((if c.state.val = 1 ∧ bit = false then (1 : Fin (e + 2)) else 0).val = q.val) := by
  by_cases h : c.state.val = 1 <;> cases bit <;>
    simp [fallbackState, Expr.eval_mux, Expr.eval, ha, hb, h]

private def keyWrite (tape : Bool) (k : InstructionKey n) : Symbol :=
  if tape then k.2.2.2.1 else k.2.1

private def keyMove (tape : Bool) (k : InstructionKey n) : Fin 3 :=
  if tape then k.2.2.2.2 else k.2.2.1

/-- Formula for one output register, using shared input wires for the decoded table
and the previous configuration. -/
noncomputable def registerStepExpr
    (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) :
    WindowRegister n r → Expr ι
  | .inl q =>
    let sel := selectedExpr slots reg choice
    Expr.mux (sel fun _ => true) (sel fun k => decide (k.1 = q))
      (fallbackState (reg (.inl ⟨1, by omega⟩)) choice q)
  | .inr (t, i, s) =>
    let sel := selectedExpr slots reg choice
    cellNext (fun j a => reg (.inr (t, j, a))) (sel fun _ => true)
      (fun a => sel fun k => decide (keyWrite t k = a))
      (fun d => sel fun k => decide (keyMove t k = d)) i s

/-- Evaluating the next Boolean register gives the corresponding bit of the machine step. -/
theorem registerStepExpr_eval (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (input : ι → Bool)
    (p : Program) (h : p.extra ≤ n) (c : WindowConfig p.extra r) (bit : Bool)
    (hs : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hr : ∀ i, (reg i).eval input = registerEncoding c i)
    (hb : choice.eval input = bit) (j : WindowRegister n r) :
    (registerStepExpr slots reg choice j).eval input = registerEncoding (windowStep p c bit) j := by
  have sel (f : InstructionKey n → Bool) :=
    eval_selectedExpr slots reg choice f input p h c bit hs hr hb
  rcases j with q | ⟨t, i, s⟩
  · cases ha : windowInstruction p c bit with
    | none =>
      simp only [registerStepExpr, Expr.eval_mux, sel, ha, Option.any_none, Bool.false_eq_true,
        ite_false, windowStep, registerEncoding]
      exact fallbackState_eval input c bit _ _ (hr _) hb q
    | some a =>
      simp only [registerStepExpr, Expr.eval_mux, sel, ha, Option.any_some, ite_true, windowStep,
        windowAdvance, registerEncoding]
      simp [Fin.ext_iff, instructionKey]
  · cases ha : windowInstruction p c bit with
    | none =>
      rw [registerStepExpr, cellNext_eval_none _ _ _ _ _ _ _ (by simp [sel, ha]), hr]
      cases t <;> simp [windowStep, ha, registerEncoding]
    | some a =>
      cases t <;>
        simp only [registerStepExpr, windowStep, ha, windowAdvance, registerEncoding] <;>
        apply cellNext_eval_some <;> first
          | exact fun j b => hr _
          | intro k; rw [sel, ha]; rfl
          | simp only [sel, ha, Option.any_some]

/-- One step has quadratic formula size per register in the bound on the number of
states. Its cost is independent of the tape radius, since each destination uses at most
three neighboring cells. -/
theorem registerStepExpr_size_le (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (C : ℕ)
    (hs : ∀ i b k, (slots i b k).size ≤ C) (hr : ∀ j, (reg j).size ≤ C)
    (hb : choice.size ≤ C) (j : WindowRegister n r) :
    (registerStepExpr slots reg choice j).size ≤ 500000 * (n + 2) ^ 2 * (C + 1) := by
  let B := 20000 * (n + 2) ^ 2 * (C + 1)
  have sel (f : InstructionKey n → Bool) : (selectedExpr slots reg choice f).size ≤ B :=
    size_selectedExpr slots reg choice f C hs hr hb
  have hbase : C + 1 ≤ (n + 2) ^ 2 * (C + 1) := by
    have hn : 0 < (n + 2) ^ 2 := by positivity
    simpa using Nat.mul_le_mul_right (C + 1) hn
  have hlarge : C ≤ B := by
    dsimp [B]
    rw [Nat.mul_assoc]
    omega
  rcases j with q | ⟨t, i, s⟩
  · have h₁ := sel fun _ => true
    have h₂ := sel fun k => decide (k.1 = q)
    have h₃ := hr (.inl ⟨1, by omega⟩)
    simp only [registerStepExpr, Expr.mux, fallbackState, Expr.size]
    dsimp [B] at h₁ h₂
    rw [Nat.mul_assoc] at h₁ h₂ ⊢
    omega
  · have hc := cellNext_size_le (fun j a => reg (.inr (t, j, a))) _ _ _ i s B
        (fun j a => (hr _).trans hlarge) (sel fun _ => true)
        (fun a => sel fun k => decide (keyWrite t k = a))
        (fun d => sel fun k => decide (keyMove t k = d))
    apply hc.trans
    dsimp [B]
    rw [Nat.mul_assoc, Nat.mul_assoc 500000]
    omega

end UniversalMachine

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/VerifierMachineIteration.lean
section

/-!
# Iterating the universal verifier on its bounded tape window

One circuit layer consumes the next choice bit and computes the next configuration.
The decoded table and the input and choice bits remain accessible by wire references
at every layer. After exactly `T` layers the circuit tests validity and the accepting state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineIteration

open UniversalMachine VerifierMachineDecode
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Inputs and choices, decoded table flags, and configuration registers for a radius-`r` window. -/
abbrev Slice (n T r : ℕ) := (Fin n ⊕ Fin T) ⊕ (DecoderWire n ⊕ WindowRegister n r)

theorem card_slice (n T r : ℕ) : Fintype.card (Slice n T r) =
    n + T + (2 + 9 * n * 2 * (n + 2) * 81 + (n + 2 + 2 * ((2 * r + 1) * 3))) := by
  simp [Slice, decoderWire_card, WindowRegister, WindowCell, UniversalMachine.Symbol]

variable {n T r : ℕ} {σ : Type*} [Fintype σ]

private def choiceAt (t : ℕ) : Expr (Slice n T r) :=
  if h : t < T then .input (.inl (.inr ⟨t, h⟩)) else .const false

private def slotWire (i : Fin (9 * n)) (b : Bool) (k : InstructionKey n) : Expr (Slice n T r) :=
  .input (.inr (.inl (.slot i b k)))

private def regWire (j : WindowRegister n r) : Expr (Slice n T r) := .input (.inr (.inr j))

private noncomputable def layer (t : ℕ) : Slice n T r → Expr (Slice n T r)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr (.inl d))
  | .inr (.inr j) => registerStepExpr slotWire regWire (choiceAt t) j

/-- Append exactly one Boolean circuit layer per choice bit, in order. -/
noncomputable def simulate (f : Frame σ (Slice n T r)) : Frame σ (Slice n T r) := f.steps layer T

private theorem steps_eval_input (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (i : Fin n ⊕ Fin T) (t : ℕ) : (f.steps layer t).eval input (.inl i) = f.eval input (.inl i) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Frame.steps_succ, layer, Expr.eval] using ih

private theorem steps_eval_decoder (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (d : DecoderWire n) (t : ℕ) :
    (f.steps layer t).eval input (.inr (.inl d)) = f.eval input (.inr (.inl d)) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Frame.steps_succ, layer, Expr.eval] using ih

/-- All bounded configuration bits after `T` layers encode the run on the supplied choices. -/
theorem simulate_eval_register (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (p : UniversalMachine.Program) (hp : p.extra ≤ n) (c : WindowConfig p.extra r) (w : Fin T → Bool)
    (hslots : ∀ i b k, f.eval input (.inr (.inl (.slot i b k))) = true ↔
      wireHolds p (.slot i b k))
    (hreg : ∀ j, f.eval input (.inr (.inr j)) = registerEncoding c j)
    (hw : ∀ i, f.eval input (.inl (.inr i)) = w i) (j : WindowRegister n r) :
    (simulate f).eval input (.inr (.inr j)) = registerEncoding (windowRun p c (List.ofFn w)) j := by
  have run (t : ℕ) (ht : t ≤ T) (a : WindowRegister n r) :
      (f.steps layer t).eval input (.inr (.inr a)) =
        registerEncoding (windowRun p c ((List.ofFn w).take t)) a := by
    induction t generalizing a with
    | zero => simpa [windowRun] using hreg a
    | succ t ih =>
      have hlt : t < T := ht
      have hlen : t < (List.ofFn w).length := by simpa using hlt
      rw [Frame.steps_succ, Frame.step_eval, List.take_succ_eq_append_getElem hlen]
      simp only [layer, windowRun, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn]
      refine registerStepExpr_eval _ _ _ _ p hp _ _ ?_ ?_ ?_ a
      · intro i b k
        simpa only [slotWire, Expr.eval, steps_eval_decoder] using hslots i b k
      · intro i
        exact ih (by omega) i
      · simpa [choiceAt, hlt, Expr.eval, steps_eval_input] using hw ⟨t, hlt⟩
  have hfull : (List.ofFn w).take T = List.ofFn w := List.take_of_length_le (by simp)
  simpa only [simulate, hfull] using run T le_rfl j

private def acceptanceBit : Fin (n + 2) := ⟨1, by omega⟩

private def outputExpr (_ : Unit) : Expr (Slice n T r) :=
  .and (.input (.inr (.inl .valid))) (.input (.inr (.inr (.inl acceptanceBit))))

/-- Circuit output after executing the entire witness and checking that its table was valid. -/
noncomputable def accept (f : Frame σ (Slice n T r)) : Frame σ Unit := (simulate f).step outputExpr

theorem accept_eval_invalid (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (hv : f.eval input (.inr (.inl .valid)) = false) : (accept f).eval input () = false := by
  simp [accept, outputExpr, Expr.eval, simulate, steps_eval_decoder, hv]

theorem accept_eval_valid (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (p : UniversalMachine.Program) (hp : p.extra ≤ n) (c : WindowConfig p.extra r) (w : Fin T → Bool)
    (hv : f.eval input (.inr (.inl .valid)) = true)
    (hslots : ∀ i b k, f.eval input (.inr (.inl (.slot i b k))) = true ↔
      wireHolds p (.slot i b k))
    (hreg : ∀ j, f.eval input (.inr (.inr j)) = registerEncoding c j)
    (hw : ∀ i, f.eval input (.inl (.inr i)) = w i) :
    (accept f).eval input () = decide ((windowRun p c (List.ofFn w)).state.val = 1) := by
  have hv' : (simulate f).eval input (.inr (.inl .valid)) = true :=
    (steps_eval_decoder f input .valid T).trans hv
  simp only [accept, Frame.step_eval, outputExpr, Expr.eval, hv', Bool.true_and]
  exact simulate_eval_register f input p hp c w hslots hreg hw (.inl acceptanceBit)

private theorem layer_size_le (t : ℕ) (a : Slice n T r) :
    (layer t a).size ≤ 1000000 * (n + 2) ^ 2 := by
  rcases a with i | d | j
  · change 1 ≤ 1000000 * (n + 2) ^ 2
    exact Nat.succ_le_of_lt (by positivity)
  · change 1 ≤ 1000000 * (n + 2) ^ 2
    exact Nat.succ_le_of_lt (by positivity)
  · have hc : (choiceAt (n := n) (T := T) (r := r) t).size ≤ 1 := by
      unfold choiceAt
      split <;> rfl
    have h := registerStepExpr_size_le slotWire regWire (choiceAt (T := T) t) 1
      (fun _ _ _ => le_rfl) (fun _ => le_rfl) hc j
    calc
      (layer t (.inr (.inr j))).size ≤ _ := h
      _ = _ := by ring

/-- The simulation has a fixed width, and the output test uses three more circuit nodes. -/
theorem accept_size_le (f : Frame σ (Slice n T r)) :
    (accept f).size ≤ f.size + T * (Fintype.card (Slice n T r) * (1000000 * (n + 2) ^ 2)) + 3 := by
  have hs := Frame.steps_size_le f layer T (1000000 * (n + 2) ^ 2)
    (fun t _ a => layer_size_le t a)
  have ho := Frame.step_size_le (simulate f) outputExpr 3 (fun _ => le_rfl)
  simp only [Fintype.card_unit, Nat.one_mul] at ho
  exact ho.trans (Nat.add_le_add_right hs 3)

end VerifierMachineIteration

end VPVNP
end Computability
end OAI

end
