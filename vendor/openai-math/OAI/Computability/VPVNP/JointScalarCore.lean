-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.UniversalCountAdvice
import OAI.Computability.VPVNP.SpectralRealizable
import OAI.Computability.VPVNP.VerifierMachineIteration
import OAI.Computability.VPVNP.LinearNormalizationDimension
import OAI.Computability.VPVNP.SpectralPolynomialBound
import OAI.Computability.VPVNP.MonicGraphRelation

-- OAI/Computability/VPVNP/UniversalCountQuery.lean
section

/-!
# Executable coefficient queries for the universal path-count family

The coefficient query uses one fixed finite bit-stack control for all lengths.
Its only circuit-specific input is the unary-addressed gate stream. The final
binary count includes all and only accepting canonical choices. Both its width
and the maximum height of every intermediate stack are polynomial in the
length for the concrete coefficient verifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

open RAMTape VerifierMachine
open AdviceCountAdapter (AuxPort verify)

/-- A fixed stack routine that enumerates all witnesses of the advised Boolean circuit and
returns their accepting count in binary. -/
abbrev countCircuit := enumerate verify.body

variable {u w g : ℕ}

/-- Instruction budget per candidate witness, including the ripple counters. -/
def perChoice (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) : ℕ :=
  32 * ((AdviceCircuit.encode (AdviceCircuit.compile c)).length + (AdviceCircuit.compile c).length +
    u + w + 1) + 8*w + 9

/-- Space per stack, measured at every instruction of the full count. -/
def stackLimit (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) : ℕ :=
  max (max u (AdviceCircuit.encode (AdviceCircuit.compile c)).length) (w+1) + perChoice c

/-- Install the advice and query, leaving the verifier's work ports empty. -/
def scalarInputs (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) (x : Fin u → Bool) : Stacks AuxPort :=
  AdviceCountAdapter.inputs (List.ofFn x) (AdviceCircuit.encode (AdviceCircuit.compile c))

/-- One uniform machine counts satisfying witnesses of any topologically ordered
Boolean circuit supplied on its advice port. Its control and number of stacks
are independent of all circuit parameters. -/
theorem countCircuit_runs (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) (x : Fin u → Bool) :
    ∃ t ≤ 2^w * perChoice c, SpaceRun countCircuit.standalone (stackLimit c) t
      (some countCircuit.entry) (bank (scalarInputs c x) (digits w 0) (digits (w+1) 0) [] []) none
      (bank (scalarInputs c x) (digits w 0) (digits (w+1) (∑ bits, (c.eval (Sum.elim x bits)).toNat)) [] []) := by
  let p := AdviceCircuit.compile c
  let a := AdviceCircuit.encode p
  let B := 32 * (a.length + p.length + u + w + 1)
  apply enumerate_runs (B := B) (A := max u a.length)
  · intro k
    cases k with
    | query => change (List.ofFn x).length ≤ max u a.length; simp
    | advice => exact le_max_right ..
    | vmStream | vmValues | vmScratch | vmResult | copyTmp => exact Nat.zero_le _
  · intro bits count _
    obtain ⟨tail, h⟩ := AdviceCircuit.compile_run c x bits
    obtain ⟨t, ht, hr⟩ := AdviceCountAdapter.verify_runs p (List.ofFn x) (List.ofFn bits) count h
    exact ⟨t, by simpa only [B, a, List.length_ofFn] using ht, hr⟩

private theorem sum_verifier_eval {n : ℕ} (x : Fin n → Bool) :
    (∑ bits, ((verifierCircuit n).eval (Sum.elim x bits)).toNat) = acceptingCount x := by
  have h := acceptingCount_eq_sum_witnesses (R := ℕ) x
  simp only [Nat.cast_id] at h
  rw [h]
  refine Finset.sum_congr rfl fun bits _ => ?_
  rw [verifierCircuit_eval]
  cases verifiesInput x bits <;> rfl

/-- The §8.1 constant-term oracle for the polynomial family (1.1), including
malformed input prefixes and early accepting halts. No interpreter assumptions
are required. The exact integer output is read by `count_digits_value`. -/
theorem coefficient_query_runs {n : ℕ} (x : Fin n → Bool) :
    ∃ t ≤ 2^(n^clockExponent) * perChoice (verifierCircuit n),
      SpaceRun countCircuit.standalone (stackLimit (verifierCircuit n)) t (some countCircuit.entry)
        (bank (scalarInputs (verifierCircuit n) x) (digits (n^clockExponent) 0)
          (digits (n^clockExponent+1) 0) [] []) none
        (bank (scalarInputs (verifierCircuit n) x) (digits (n^clockExponent) 0)
          (digits (n^clockExponent+1) (acceptingCount x)) [] []) := by
  simpa only [sum_verifier_eval] using countCircuit_runs (verifierCircuit n) x

private theorem perChoice_polynomial :
    PolynomiallyBounded (fun n => perChoice (verifierCircuit n)) := by
  have hsize := verifierProgram_advice_polynomial
  have ht := PolynomiallyBounded.id.pow clockExponent
  have hp := verifierSize_polynomiallyBounded.add (.const 2)
  simp only [perChoice, AdviceCircuit.compile_length]
  exact (((PolynomiallyBounded.const 32).mul
    ((((hsize.add hp).add .id).add ht).add (.const 1))).add ((PolynomiallyBounded.const 8).mul ht)).add (.const 9)

/-- The entire physical bit-stack bank uses polynomial space, since the
program has a fixed finite number of ports. -/
theorem coefficient_query_space :
    PolynomiallyBounded (fun n => stackLimit (verifierCircuit n)) := by
  have ht := PolynomiallyBounded.id.pow clockExponent
  have hsize := verifierProgram_advice_polynomial
  refine ((((PolynomiallyBounded.id.add hsize).add (ht.add (.const 1))).add perChoice_polynomial)).of_le ?_
  intro n
  dsimp only [stackLimit, verifierProgram]
  omega

/-- A single polynomial exponent bounds the entire running time over all query words. -/
theorem coefficient_query_time : ∃ e : ℕ → ℕ, PolynomiallyBounded e ∧ ∀ n,
    2^(n^clockExponent) * perChoice (verifierCircuit n) ≤ 2^(e n) := by
  refine ⟨_, (PolynomiallyBounded.id.pow clockExponent).add perChoice_polynomial, fun n => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by decide : 1 < 2)).le

end UniversalCountStack

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseOracleRun.lean
section

/-!
# Deterministic stack execution of the grammar coefficient query

One fixed bit-stack control enumerates event flags and evaluates the advised circuit
on the word and binary histogram coordinates. The output stack contains the full
integer coefficient in little-endian binary. The supplied advice depends on the
table dimensions, root and coordinate ordering, independently of the queried values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar UniversalCountStack RAMTape

variable {m D L W : ℕ} {H : Type} [Fintype H]
open scoped Classical

/-- The number of candidate event flags, one for each bounded event code on the paired
variables and grammar states. -/
abbrev Flags (m D : ℕ) (H : Type) [Fintype H] := Fintype.card (EventCode (Var m) H D)

/-- Circuit supplied as advice. Its ordered gate stream is independent of both
the input word and the queried monomial. -/
noncomputable def checker (d : Fin D) (h : H) (addr : Label m D H → Fin L) (W : ℕ) :=
  (frame (parseOracleMetadata (Var m) H D d h) addr W).circuit ()

theorem count_checker (d : Fin D) (h : H) (addr : Label m D H → Fin L)
    (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) :
    (∑ flags, ((checker d h addr W).eval (Sum.elim (query x z W) flags)).toNat) =
      ((labelQuery d h x).coeff e).toNat := by
  let M := parseOracleMetadata (Var m) H D d h
  rw [coeff_labelQuery_eq_flagCount, Int.toNat_natCast, Finset.card_filter]
  refine Finset.sum_congr rfl fun flags _ ↦ ?_
  have ok : (checker d h addr W).eval (Sum.elim (query x z W) flags) = true ↔
      M.Accepts (pairedExponent x) e flags := by
    rw [checker, VerifierNetwork.Frame.circuit_eval]
    exact frame_eval_iff M addr x z hz e he flags
  cases hb : (checker d h addr W).eval (Sum.elim (query x z W) flags) <;> simp [hb] at ok
  · simp only [M] at ok; simp [ok]
  · simp only [M] at ok; simp [ok]

/-- Space and per-candidate time hold along every intermediate machine step.
The accepting flags are counted once each, including when several have the
same histogram. -/
theorem coefficient_query_runs (d : Fin D) (h : H) (addr : Label m D H → Fin L)
    (x : Fin m → Bool) (z : Fin L → ℕ) (hz : ∀ l, z (addr l) < 2^W)
    (e : Label m D H →₀ ℕ) (he : ∀ l, z (addr l) = e l) :
    let c := checker d h addr W
    let k := Flags m D H
    let aux := scalarInputs c (query x z W)
    ∃ t ≤ 2^k * perChoice c,
      SpaceRun countCircuit.standalone (stackLimit c) t (some countCircuit.entry)
        (bank aux (digits k 0) (digits (k+1) 0) [] []) none
        (bank aux (digits k 0) (digits (k+1) ((labelQuery d h x).coeff e).toNat) [] []) := by
  simpa only [count_checker d h addr x z hz e he] using
    countCircuit_runs (checker d h addr W) (query x z W)

/-- The result bits represent the full integer, since the number of satisfying flag
words is at most two to the width of the enumeration. -/
theorem coefficient_query_value (d : Fin D) (h : H) (x : Fin m → Bool) (e : Label m D H →₀ ℕ) :
    (TapeWord.value (digits (Flags m D H+1) ((labelQuery d h x).coeff e).toNat) : ℤ) =
      (labelQuery d h x).coeff e := by
  classical
  rw [coeff_labelQuery_eq_flagCount, Int.toNat_natCast, value_digits, Nat.mod_eq_of_lt]
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin (Flags m D H) → Bool))
    ((parseOracleMetadata (Var m) H D d h).Accepts (pairedExponent x) e)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact h.trans_lt (by rw [pow_succ]; have := Nat.pow_pos (n := Flags m D H) (by decide : 0 < 2); omega)

end ParseOracle

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseOracleResources.lean
section

/-!
# Resource bounds for the grammar coefficient checker

At length `n` the grammar of §8.1 has `n^(C+5)` states at each positive degree.
The bounds below are uniform over the root state and layer and over the placement
of grammar labels in the joint parameter list. The word and exponent values are
runtime inputs. They do not contribute to the advice length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseOracle

open ParseGrammar UniversalCountStack

/-- The `n^(C+5)` states available at each positive degree of the length-`n` parse grammar. -/
abbrev States (C n : ℕ) := Fin (n ^ (C + 5))

/-- Number of independently enumerated event flags, including invalid events that
the fixed incidence clauses force to zero. -/
def flagCount (C n : ℕ) : ℕ :=
  let S := n ^ (C + 5)
  n * n * S * (n * 2 + n * S * S)

theorem flags_eq_flagCount (C n : ℕ) : Flags n n (States C n) = flagCount C n := by
  simpa only [States, Var, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, flagCount] using
    EventCode.card (Var n) (States C n) n

/-- There is one tally row for each terminal variable and each grammar label. -/
def rowBound (C n : ℕ) : ℕ :=
  let S := n ^ (C + 5)
  n * 2 + (S * (n * 2) + n ^ 2 * S ^ 3)

theorem card_row_le (C n : ℕ) : Fintype.card (Row n n (States C n)) ≤ rowBound C n := by
  change Fintype.card (Var n ⊕ Label n n (States C n)) ≤ _
  rw [Fintype.card_sum]
  apply Nat.add_le_add
  · simp [Var]
  · simpa only [States, Var, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
      card_grammarLabel_le (Var n) (States C n) n

/-- Bound on the AND/NOT circuit gates for the queried exponent width. -/
def gateBound (C n W : ℕ) : ℕ :=
  let k := flagCount C n
  let r := rowBound C n
  let wires := k + r * (k+1)
  4 * (wires * (W*3+3) + wires + k*(wires*8) + (r*(k+1)*10+2) +
    (3*(k+k*(5*k+4)) + 3*(1+k*(k+4)) + 4))

/-- Length of the compiled gate stream, including its unary addresses. -/
def adviceBound (C n L W : ℕ) : ℕ :=
  let g := gateBound C n W
  (g+2) * (2*(g+(n+L*W)+flagCount C n+2)+3)

/-- Uniform instruction budget for one choice of the event flags. -/
def choiceBound (C n L W : ℕ) : ℕ :=
  let k := flagCount C n
  32 * (adviceBound C n L W + (gateBound C n W+2) + (n+L*W) + k + 1) + 8*k + 9

/-- Bounds the height of every stack throughout enumeration. -/
def stackBound (C n L W : ℕ) : ℕ :=
  (n+L*W) + adviceBound C n L W + (flagCount C n+1) + choiceBound C n L W

/-- A polynomial exponent bounding the time to enumerate all flags. -/
def timeExponent (C n L W : ℕ) : ℕ := flagCount C n + choiceBound C n L W

variable {C n L : ℕ} (d : Fin n) (h : States C n)
  (addr : Label n n (States C n) → Fin L) (W : ℕ)

theorem checker_frame_size_le :
    4 * (frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).size ≤
      gateBound C n W := by
  let M := parseOracleMetadata (Var n) (States C n) n d h
  apply (Nat.mul_le_mul_left 4 (frame_size_le M addr W)).trans
  have hl : HardnessCNF.literalCount M.clauses ≤
      flagCount C n + flagCount C n * (5 * flagCount C n + 4) := by
    rw [← flags_eq_flagCount]
    exact literalCount_incidenceCNF_le _ _ _ _
  have hc : M.clauses.length ≤ 1 + flagCount C n * (flagCount C n + 4) := by
    rw [← flags_eq_flagCount]
    exact length_incidenceCNF_le _ _ _ _
  dsimp only [gateBound]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  gcongr <;> exact card_row_le ..

theorem checker_gates_le :
    (frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).circuitSize () ≤
      gateBound C n W :=
  ((frame (parseOracleMetadata (Var n) (States C n) n d h) addr W).circuitSize_le ()).trans
    (checker_frame_size_le d h addr W)

theorem checker_advice_le : (AdviceCircuit.encode (AdviceCircuit.compile (checker d h addr W))).length ≤
    adviceBound C n L W := by
  apply (AdviceCircuit.compile_size _).trans
  dsimp only [adviceBound]
  change (_+2) * (2*(_+(n+L*W)+Flags n n (States C n)+2)+3) ≤ _
  rw [flags_eq_flagCount]
  gcongr <;> exact checker_gates_le d h addr W

theorem checker_perChoice_le : perChoice (checker d h addr W) ≤ choiceBound C n L W := by
  dsimp only [perChoice, choiceBound]
  rw [AdviceCircuit.compile_length]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  have ha := checker_advice_le d h addr W
  have hg := checker_gates_le d h addr W
  omega

theorem checker_stackLimit_le : stackLimit (checker d h addr W) ≤ stackBound C n L W := by
  have ha := checker_advice_le d h addr W
  have hc := checker_perChoice_le d h addr W
  dsimp only [stackLimit, stackBound]
  have hk : Fintype.card (EventCode (Var n) (States C n) n) ≤ flagCount C n := (flags_eq_flagCount ..).le
  omega

theorem checker_time_le :
    2^(Flags n n (States C n)) * perChoice (checker d h addr W) ≤ 2^(timeExponent C n L W) := by
  conv_rhs => rw [timeExponent, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (flags_eq_flagCount C n).le)
    ((checker_perChoice_le d h addr W).trans Nat.lt_two_pow_self.le)

/-- Run the actual checker on the joint query, with bounds independent of the
choice of layer, root state, address map, and queried values. -/
theorem coefficient_query_runs_bounded (x : Fin n → Bool) (z : Fin L → ℕ)
    (hz : ∀ l, z (addr l) < 2^W) (e : Label n n (States C n) →₀ ℕ)
    (he : ∀ l, z (addr l) = e l) :
    let c := checker d h addr W
    let k := Flags n n (States C n)
    let aux := scalarInputs c (query x z W)
    ∃ t ≤ 2^(timeExponent C n L W),
      SpaceRun countCircuit.standalone (stackBound C n L W) t (some countCircuit.entry)
        (bank aux (digits k 0) (digits (k+1) 0) [] []) none
        (bank aux (digits k 0) (digits (k+1) ((labelQuery d h x).coeff e).toNat) [] []) := by
  obtain ⟨t, ht, hr⟩ := coefficient_query_runs d h addr x z hz e he
  exact ⟨t, ht.trans (checker_time_le d h addr W), hr.mono_cap (checker_stackLimit_le d h addr W)⟩

theorem flagCount_polynomial (C : ℕ) : PolynomiallyBounded (flagCount C) := by
  let hn := PolynomiallyBounded.id
  let hS := hn.pow (C+5)
  exact ((hn.mul hn).mul hS).mul ((hn.mul (.const 2)).add ((hn.mul hS).mul hS))

theorem rowBound_polynomial (C : ℕ) : PolynomiallyBounded (rowBound C) := by
  let hn := PolynomiallyBounded.id
  let hS := hn.pow (C+5)
  let hV := hn.mul (.const 2)
  exact hV.add ((hS.mul hV).add ((hn.pow 2).mul (hS.pow 3)))

variable {width labels : ℕ → ℕ}

theorem gateBound_polynomial (C : ℕ) (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ gateBound C n (width n)) := by
  let hk := flagCount_polynomial C
  let hr := rowBound_polynomial C
  let cells := hr.mul (hk.add (.const 1))
  let wires := hk.add cells
  let hLit := hk.add (hk.mul (((PolynomiallyBounded.const 5).mul hk).add (.const 4)))
  let hLen := (PolynomiallyBounded.const 1).add (hk.mul (hk.add (.const 4)))
  let hCNF := (((PolynomiallyBounded.const 3).mul hLit).add
    ((PolynomiallyBounded.const 3).mul hLen)).add (.const 4)
  exact (PolynomiallyBounded.const 4).mul
    (((((wires.mul ((hW.mul (.const 3)).add (.const 3))).add wires).add
      (hk.mul (wires.mul (.const 8)))).add ((cells.mul (.const 10)).add (.const 2))).add hCNF)

theorem adviceBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ adviceBound C n (labels n) (width n)) := by
  let hg := gateBound_polynomial C hW
  let hu := PolynomiallyBounded.id.add (hL.mul hW)
  let total := ((hg.add hu).add (flagCount_polynomial C)).add (.const 2)
  exact (hg.add (.const 2)).mul (((PolynomiallyBounded.const 2).mul total).add (.const 3))

theorem choiceBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ choiceBound C n (labels n) (width n)) := by
  let hk := flagCount_polynomial C
  let hu := PolynomiallyBounded.id.add (hL.mul hW)
  let ha := adviceBound_polynomial C hL hW
  let hg := (gateBound_polynomial C hW).add (.const 2)
  exact (((PolynomiallyBounded.const 32).mul ((((ha.add hg).add hu).add hk).add (.const 1))).add
    ((PolynomiallyBounded.const 8).mul hk)).add (.const 9)

theorem stackBound_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ stackBound C n (labels n) (width n)) :=
  (((PolynomiallyBounded.id.add (hL.mul hW)).add (adviceBound_polynomial C hL hW)).add
    ((flagCount_polynomial C).add (.const 1))).add (choiceBound_polynomial C hL hW)

theorem timeExponent_polynomial (C : ℕ) (hL : PolynomiallyBounded labels)
    (hW : PolynomiallyBounded width) :
    PolynomiallyBounded (fun n ↦ timeExponent C n (labels n) (width n)) :=
  (flagCount_polynomial C).add (choiceBound_polynomial C hL hW)

end ParseOracle

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/JointScalarCore.lean
section

/-!
# Gates and bit addresses of the joint scalar query

The input contains the sign selector, the unsigned equation address, and one
fixed-width exponent per formal coordinate. Witnesses for the parse, the
clocked computation, and the fixed motif comparison occupy separate banks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace JointScalar

open VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin Expr.eval_disjoin_true Expr.size_disjoin_le Expr.input)

/-- Evaluate two verifier frames on a shared input and expose both sets of outputs, indexed by
their disjoint union. -/
noncomputable def parallel {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) : Frame X (A ⊕ B) :=
  let retained := (q.subst (Frame.initial (Sum.inl : X → X ⊕ A))).withInput.subst p.withInput
  retained.select (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr)

@[simp] theorem parallel_eval {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) (x : X → Bool) (i : A ⊕ B) :
    (parallel p q).eval x i = Sum.elim (p.eval x) (q.eval x) i := by
  cases i with
  | inl i => simp [parallel]
  | inr i =>
    simp only [parallel, Frame.select_eval, Sum.elim_inr, Frame.subst_eval, Frame.withInput_eval_inr]
    congr 1
    funext j
    simp

@[simp] theorem parallel_size {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (p : Frame X A) (q : Frame X B) : (parallel p q).size = p.size + q.size := by simp [parallel]

/-- A linear-size conjunction checking that every specified bit is zero. -/
def allZero {X : Type*} {k : ℕ} (wire : Fin k → X) : Expr X :=
  .not (Expr.disjoin (List.ofFn fun j => .input (wire j)))

theorem allZero_eval {X : Type*} {k : ℕ} (wire : Fin k → X) (x : X → Bool) :
    (allZero wire).eval x = decide (∀ j, x (wire j) = false) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  rw [allZero, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬(_ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, Expr.eval, not_exists, Bool.not_eq_true]

theorem allZero_size {X : Type*} {k : ℕ} (wire : Fin k → X) :
    (allZero wire).size ≤ 2*k + 2 := by
  have h := Expr.size_disjoin_le (List.ofFn fun j => Expr.input (wire j)) 1 (by
    intro e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
    rfl)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  omega

/-- Number of bits for the sign selector, equation address and fixed-width array of formal
exponents. -/
abbrev queryWidth (n high t W : ℕ) := 1 + ((n + high) + t * W)
/-- Combined width of the parse flags, clocked computation choices and motif coefficient
witness. -/
abbrev witnessWidth (flags clock motif : ℕ) := flags + (clock + motif)
/-- Input addresses of the signed coefficient checker, divided between the coefficient query
and its witness. -/
abbrev Input (n high t W flags clock motif : ℕ) :=
  Fin (queryWidth n high t W) ⊕ Fin (witnessWidth flags clock motif)

section

variable {n high t W flags clock motif : ℕ}

/-- First query wire, which selects the positive or negative part of the requested coefficient. -/
def polarity : Input n high t W flags clock motif := .inl 0

/-- Query wire carrying a specified little-endian bit of the joint equation address. -/
def rowWire (j : Fin (n + high)) : Input n high t W flags clock motif :=
  .inl ((j.castAdd (t*W)).natAdd 1)

/-- Query wire carrying bit `b` of the fixed-width exponent of formal label `j`. -/
def exponentWire (j : Fin t) (b : Fin W) : Input n high t W flags clock motif :=
  .inl (((finProdFinEquiv (j,b)).natAdd (n+high)).natAdd 1)

/-- Witness wire carrying one parse-event flag at the start of the witness array. -/
def flagWire (j : Fin flags) : Input n high t W flags clock motif := .inr (j.castAdd (clock+motif))
/-- Witness wire carrying one clocked machine choice after the parse-event flags. -/
def choiceWire (j : Fin clock) : Input n high t W flags clock motif := .inr ((j.castAdd motif).natAdd flags)
/-- Witness wire carrying one bit of the motif coefficient witness after the parse and
clocked-choice fields. -/
def motifWire (j : Fin motif) : Input n high t W flags clock motif := .inr ((j.natAdd clock).natAdd flags)

/-- Physical little-endian row and exponent words. The sign bit is the head. -/
def query (negative : Bool) (row : ℕ) (a : Fin t → ℕ) : Fin (queryWidth n high t W) → Bool :=
  Fin.append (fun _ : Fin 1 => negative)
    (Fin.append (fun j : Fin (n + high) => row.testBit j.val)
      (fun j : Fin (t*W) => (a (finProdFinEquiv.symm j).1).testBit (finProdFinEquiv.symm j).2.val))

/-- The physical witness bit string has the three banks in this order. -/
def witnesses (f : Fin flags → Bool) (u : Fin clock → Bool) (m : Fin motif → Bool) :
    Fin (witnessWidth flags clock motif) → Bool := Fin.append f (Fin.append u m)

/-- Supply the signed row and exponent query together with the parse, clock and motif witness
bits to the checker. -/
def assignment (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
    (u : Fin clock → Bool) (m : Fin motif → Bool) : Input n high t W flags clock motif → Bool :=
  Sum.elim (query negative row a) (witnesses f u m)

variable (negative : Bool) (row : ℕ) (a : Fin t → ℕ) (f : Fin flags → Bool)
  (u : Fin clock → Bool) (m : Fin motif → Bool)

@[simp] theorem assignment_polarity :
    assignment (n := n) (high := high) (W := W) negative row a f u m polarity = negative := rfl

@[simp] theorem assignment_rowWire (j : Fin (n+high)) :
    assignment (W := W) negative row a f u m (rowWire j) = row.testBit j.val := by
  simp [assignment, query, rowWire]

@[simp] theorem assignment_exponentWire (j : Fin t) (b : Fin W) :
    assignment (n := n) (high := high) negative row a f u m (exponentWire j b) = (a j).testBit b.val := by
  simp only [assignment, exponentWire, query, Sum.elim_inl, Fin.append_right, Equiv.symm_apply_apply]

@[simp] theorem assignment_flagWire (j : Fin flags) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (flagWire j) = f j := by
  simp [assignment, witnesses, flagWire]

@[simp] theorem assignment_choiceWire (j : Fin clock) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (choiceWire j) = u j := by
  simp [assignment, witnesses, choiceWire]

@[simp] theorem assignment_motifWire (j : Fin motif) :
    assignment (n := n) (high := high) (W := W) negative row a f u m (motifWire j) = m j := by
  simp [assignment, witnesses, motifWire]

end

/-- Split a sum over joint witnesses into three independent sums in physical
bit order. This permits zero padding on every inactive bank without changing
the number of accepted witnesses. -/
theorem sum_witnesses {a b c : ℕ} (p : (Fin (witnessWidth a b c) → Bool) → ℕ) :
    (∑ w, p w) = ∑ f : Fin a → Bool, ∑ u : Fin b → Bool, ∑ m : Fin c → Bool, p (witnesses f u m) := by
  let join (a b : ℕ) : ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a+b) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm.trans (finSumFinEquiv.arrowCongr (Equiv.refl _))
  have h (a b : ℕ) (f : Fin a → Bool) (u : Fin b → Bool) : join a b (f,u) = Fin.append f u := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [join]
  rw [← (join a (b+c)).sum_comp p, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  rw [← (join b c).sum_comp (fun w => p (join a (b+c) (f,w))), Fintype.sum_prod_type]
  simp only [h, witnesses]

end JointScalar

end VPVNP
end Computability
end OAI

end
