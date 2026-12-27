-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Init

-- OAI/Computability/VPVNP/CompressionParameters.lean
section

/-!
# Rounded compression and bucket exponents

Section 9.1 of *VP and VNP differ over every field* chooses the number of
compressor blocks and the sizes of the live and virtual transcript buckets
by rounding multiples of the binary logarithm of the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Number of compressor blocks used in §12. -/
noncomputable def blockCount (θ : ℝ) (n : ℕ) : ℕ := ⌊θ * Real.logb 2 n⌋₊

/-- Binary exponent of a transcript bucket. -/
noncomputable def bucketExponent (x : ℝ) (n : ℕ) : ℕ := ⌈x * Real.logb 2 n⌉₊

/-- The live group uses buckets of size `K`. -/
noncomputable def liveBucket (δ : ℝ) (n : ℕ) : ℕ := 2 ^ bucketExponent (1 - δ) n

/-- The virtual network uses buckets of size `K′`. -/
noncomputable def virtualBucket (n : ℕ) : ℕ := 2 ^ bucketExponent (1 / 4) n

/-- Comparing a rounded-down rational exponent requires only an integer power comparison. -/
theorem le_blockCount_ratio_iff {a b n k : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    k ≤ blockCount ((a : ℝ) / b) n ↔ 2 ^ (k * b) ≤ n ^ a := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ a := pow_pos (zero_lt_one.trans_le hn') _
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  rw [blockCount, Nat.le_floor_iff (mul_nonneg (by positivity) hlog), div_mul_eq_mul_div,
    le_div_iff₀ hb', ← Real.logb_pow, ← Nat.cast_mul,
    Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast]
  norm_cast

/-- Comparing a rounded-up rational exponent requires only an integer power comparison. -/
theorem bucketExponent_ratio_le_iff {a b n k : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    bucketExponent ((a : ℝ) / b) n ≤ k ↔ n ^ a ≤ 2 ^ (k * b) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) ^ a := pow_pos (zero_lt_one.trans_le hn') _
  rw [bucketExponent, Nat.ceil_le, div_mul_eq_mul_div, div_le_iff₀ hb',
    ← Real.logb_pow, ← Nat.cast_mul, Real.logb_le_iff_le_rpow (by norm_num) hpos,
    Real.rpow_natCast]
  norm_cast

/-- An executable integer formula for the number of compressor blocks. -/
theorem blockCount_ratio_eq {a b n : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    blockCount ((a : ℝ) / b) n = Nat.log 2 (n ^ a) / b := by
  apply eq_of_forall_le_iff
  intro k
  rw [le_blockCount_ratio_iff hb hn, Nat.le_div_iff_mul_le hb,
    Nat.le_log_iff_pow_le Nat.one_lt_two (pow_ne_zero _ (by omega))]

/-- An executable integer formula for the binary exponent of a transcript bucket. -/
theorem bucketExponent_ratio_eq {a b n : ℕ} (hb : 0 < b) (hn : 1 ≤ n) :
    bucketExponent ((a : ℝ) / b) n = (Nat.clog 2 (n ^ a) + b - 1) / b := by
  apply eq_of_forall_ge_iff
  intro k
  rw [bucketExponent_ratio_le_iff hb hn, ← Nat.ceilDiv_eq_add_pred_div,
    ceilDiv_le_iff_le_mul hb, Nat.clog_le_iff_le_pow Nat.one_lt_two, Nat.mul_comm b k]

private theorem two_rpow_mul_logb (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ (x * Real.logb 2 y) = y ^ x := by
  rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_logb (by norm_num) (by norm_num) hy]

/-- Rounding a nonnegative bucket exponent upwards costs at most a factor of two. -/
theorem bucketExponent_bounds {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 1 ≤ n) :
    (n : ℝ) ^ x ≤ (2 : ℝ) ^ bucketExponent x n ∧
      (2 : ℝ) ^ bucketExponent x n ≤ 2 * (n : ℝ) ^ x := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hnonneg := mul_nonneg hx (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn')
  rw [← two_rpow_mul_logb x hnpos, bucketExponent, ← Real.rpow_natCast]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  · calc
      _ ≤ (2 : ℝ) ^ (x * Real.logb 2 n + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hnonneg).le
      _ = _ := by rw [Real.rpow_add_one (by norm_num), mul_comm]

theorem liveBucket_bounds {δ : ℝ} {n : ℕ} (hδ : δ ≤ 1) (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 - δ) ≤ (liveBucket δ n : ℝ) ∧
      (liveBucket δ n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - δ) := by
  simpa [liveBucket] using bucketExponent_bounds (sub_nonneg.mpr hδ) hn

theorem virtualBucket_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (virtualBucket n : ℝ) ∧
      (virtualBucket n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  simpa [virtualBucket] using bucketExponent_bounds (by norm_num : 0 ≤ (1 / 4 : ℝ)) hn

/-- Rounding the number of blocks down costs at most a factor of two in
the compression estimate. -/
theorem inv_two_pow_blockCount (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 : ℝ) ^ blockCount θ n ≤ 2 * (n : ℝ) ^ (-θ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfloor := (Nat.lt_floor_add_one (θ * Real.logb 2 n)).le
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) hfloor
  rw [two_rpow_mul_logb θ hn', Real.rpow_add_one (by norm_num), Real.rpow_natCast] at h
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
    (Real.rpow_pos_of_pos hn' θ), one_mul, mul_comm]
  exact h

/-- The growth of histories through all blocks fits the power slack fixed in §9.1. -/
theorem history_pow_blockCount_le {C₂ θ : ℝ} {n : ℕ} (hC : 1 ≤ C₂) (hθ : 0 ≤ θ)
    (hn : 1 ≤ n) (hexp : θ * Real.logb 2 C₂ ≤ 1 / 100) :
    C₂ ^ blockCount θ n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnonneg := mul_nonneg hθ (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn')
  rw [blockCount, ← Real.rpow_natCast]
  calc
    _ ≤ C₂ ^ (θ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le hC (Nat.floor_le hnonneg)
    _ = (2 : ℝ) ^ (Real.logb 2 C₂ * (θ * Real.logb 2 n)) := by
      rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hC)]
    _ = (n : ℝ) ^ (θ * Real.logb 2 C₂) := by
      rw [mul_left_comm, ← mul_assoc, two_rpow_mul_logb _ hnpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hexp

/-- The rational exponents of §9.1 can be chosen for every fixed per-block
growth constant from Theorem 7.1. -/
theorem exists_compression_exponents (C₂ : ℝ) (hC : 1 ≤ C₂) :
    ∃ θ δ : ℚ, 0 < θ ∧ θ < 1 / 100 ∧ 0 < δ ∧ δ < θ / 10 ∧
      (θ : ℝ) * Real.logb 2 C₂ ≤ 1 / 100 := by
  have hlog := Real.logb_nonneg (b := 2) (by norm_num) hC
  have hpos : 0 < 1 + Real.logb 2 C₂ := by linarith
  have hb : 0 < min (1 / 100 : ℝ) ((1 / 100) / (1 + Real.logb 2 C₂)) :=
    lt_min (by norm_num) (div_pos (by norm_num) hpos)
  obtain ⟨θ, hθ, hθb⟩ := exists_rat_btwn hb
  obtain ⟨hsmall, hbudget⟩ := lt_min_iff.mp hθb
  have hθq : 0 < θ := Rat.cast_pos.mp hθ
  refine ⟨θ, θ / 20, hθq, ?_, div_pos hθq (by norm_num), ?_, ?_⟩
  · apply (Rat.cast_lt (K := ℝ)).mp
    simpa using hsmall
  · linarith
  · have hprod := (lt_div_iff₀ hpos).mp hbudget
    linarith

/-- The same fixed pair of rationals gives the required history bound at
every positive input length. -/
theorem exists_compression_budgets (C₂ : ℝ) (hC : 1 ≤ C₂) :
    ∃ θ δ : ℚ, 0 < θ ∧ θ < 1 / 100 ∧ 0 < δ ∧ δ < θ / 10 ∧
      ∀ n : ℕ, 1 ≤ n → C₂ ^ blockCount (θ : ℝ) n ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
  obtain ⟨θ, δ, hθ, hθ', hδ, hδ', hlog⟩ := exists_compression_exponents C₂ hC
  exact ⟨θ, δ, hθ, hθ', hδ, hδ', fun _ hn =>
    history_pow_blockCount_le hC (Rat.cast_nonneg.mpr hθ.le) hn hlog⟩

/-- Every positive choice of the block exponent yields arbitrarily many blocks
at sufficiently large input lengths. -/
theorem tendsto_blockCount {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (blockCount θ) Filter.atTop Filter.atTop :=
  tendsto_nat_floor_atTop.comp (Filter.Tendsto.const_mul_atTop hθ
    ((Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).comp tendsto_natCast_atTop_atTop))

/-- An address multiplier at least the rounded lane demand per binary
logarithm supplies all lane bits required by the compressor blocks. -/
theorem laneBits_le_addressWidth {θ : ℝ} {b₀ B n : ℕ} (hθ : 0 ≤ θ) (hn : 1 ≤ n)
    (hB : ⌈(b₀ : ℝ) * θ⌉₊ ≤ B) :
    b₀ * blockCount θ n ≤ B * Nat.clog 2 n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  have hB' : (b₀ : ℝ) * θ ≤ B := (Nat.le_ceil _).trans (by exact_mod_cast hB)
  have hclog : Real.logb 2 n ≤ (Nat.clog 2 n : ℝ) := by
    rw [← Real.natCeil_logb_natCast 2 n]
    exact Nat.le_ceil _
  have hfloor : (blockCount θ n : ℝ) ≤ θ * Real.logb 2 n := Nat.floor_le (mul_nonneg hθ hlog)
  have h : (b₀ : ℝ) * (blockCount θ n : ℝ) ≤ (B : ℝ) * (Nat.clog 2 n : ℝ) := calc
    _ ≤ (b₀ : ℝ) * (θ * Real.logb 2 n) := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg _)
    _ = ((b₀ : ℝ) * θ) * Real.logb 2 n := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul hB' hclog hlog (Nat.cast_nonneg _)
  exact_mod_cast h

/-- Choosing the multiplier of the address width at least five ensures the
processor count dominates the fifth power used in the counter budget. -/
theorem pow_five_le_processorCount (n : ℕ) {B : ℕ} (hB : 5 ≤ B) :
    n ^ 5 ≤ 2 ^ (B * Nat.clog 2 n) := by
  calc
    n ^ 5 ≤ (2 ^ Nat.clog 2 n) ^ 5 := Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two n) _
    _ = 2 ^ (5 * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hB)

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/OrderedParse.lean
section

/-!
# Finite ordered parses

A parse of layer `d` has `d + 1` terminal occurrences. At a binary production, the
split records the layer of the left child, and the two state labels specify the roots
of the child parses. The root state of the entire parse is supplied by the grammar.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

universe u v

/-- Ordered binary parse with terminal variables, child states and fixed leaf count. -/
inductive OrderedParse (V : Type u) (H : Type v) : ℕ → Type (max u v) where
  | leaf (v : V) : OrderedParse V H 0
  | node {d : ℕ} (b : Fin (d + 1)) (i j : H)
      (left : OrderedParse V H b.val) (right : OrderedParse V H (d - b.val)) :
      OrderedParse V H (d + 1)

namespace OrderedParse

variable {V : Type u} {H : Type v}

/-- A parse in degree one is determined by its sole terminal. -/
def leafEquiv : OrderedParse V H 0 ≃ V where
  toFun | leaf v => v
  invFun := leaf
  left_inv t := by cases t; rfl
  right_inv _ := rfl

/-- Decompose a binary parse into its split, child states and ordered subtrees. -/
def nodeEquiv (d : ℕ) : OrderedParse V H (d + 1) ≃
    Σ b : Fin (d + 1), H × H × OrderedParse V H b.val × OrderedParse V H (d - b.val) where
  toFun | node b i j left right => ⟨b, i, j, left, right⟩
  invFun | ⟨b, i, j, left, right⟩ => node b i j left right
  left_inv t := by cases t; rfl
  right_inv _ := rfl

instance instFintype [Fintype V] [Fintype H] : (d : ℕ) → Fintype (OrderedParse V H d)
  | 0 => Fintype.ofEquiv _ leafEquiv.symm
  | d + 1 => by
    letI (b : Fin (d + 1)) : Fintype (OrderedParse V H b.val) := instFintype b.val
    letI (b : Fin (d + 1)) : Fintype (OrderedParse V H (d - b.val)) := instFintype (d - b.val)
    exact Fintype.ofEquiv _ (nodeEquiv d).symm
termination_by d => d
decreasing_by
  · exact b.isLt
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)

/-- Terminal word, read from left to right with multiplicity. -/
def leaves {d : ℕ} : OrderedParse V H d → List V
  | leaf v => [v]
  | node _ _ _ left right => leaves left ++ leaves right

@[simp] theorem length_leaves {d : ℕ} (t : OrderedParse V H d) :
    t.leaves.length = d + 1 := by
  induction t with
  | leaf => rfl
  | node b _ _ _ _ ih₁ ih₂ =>
    rw [leaves, List.length_append, ih₁, ih₂]
    have := b.isLt
    omega

end OrderedParse
end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseGrammar.lean
section

/-!
# Graded parse tables for arithmetic circuits

Section 8.1 of *VP and VNP differ over every field* uses an ordered binary grammar to
record a homogeneous component of a circuit output. Here the layer index `d : Fin n`
represents degree `d.val + 1`. Each production has its own scalar, including a separate
scalar for each choice of terminal variable.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

/-- Scalar labels on all terminals and ordered binary productions through degree `n`. -/
structure ParseGrammar (R V H : Type*) (n : ℕ) where
  /-- The scalar weight for emitting terminal variable `v` from state `h` in degree one. -/
  terminal : H → V → R
  /-- The scalar weight for a binary production at layer `d`, given its parent state, split and
  ordered child states. -/
  binary : (d : Fin n) → H → Fin d.val → H → H → R

namespace ParseGrammar

variable {R V H : Type*} {n : ℕ}

/-- Layer of the left child at split `b`. Its degree is `b.val + 1`. -/
def leftDegree (d : Fin n) (b : Fin d.val) : Fin n :=
  ⟨b.val, b.isLt.trans d.isLt⟩

/-- Layer of the right child. Its degree is the remaining `d.val - b.val`. -/
def rightDegree (d : Fin n) (b : Fin d.val) : Fin n :=
  ⟨d.val - 1 - b.val, by have := b.isLt; have := d.isLt; omega⟩

theorem leftDegree_lt (d : Fin n) (b : Fin d.val) : (leftDegree d b).val < d.val :=
  b.isLt

theorem rightDegree_lt (d : Fin n) (b : Fin d.val) : (rightDegree d b).val < d.val := by
  change d.val - 1 - b.val < d.val
  have := b.isLt
  omega

theorem split_degrees (d : Fin n) (b : Fin d.val) :
    ((leftDegree d b).val + 1) + ((rightDegree d b).val + 1) = d.val + 1 := by
  change b.val + 1 + (d.val - 1 - b.val + 1) = d.val + 1
  have := b.isLt
  omega

variable [Fintype V] [Fintype H] [CommSemiring R]

/-- Evaluate a grammar state as a formal polynomial by multiplying the two ordered
children of each binary production and summing over all productions. -/
noncomputable def eval (G : ParseGrammar R V H n) (d : Fin n) (h : H) : MvPolynomial V R :=
  if d.val = 0 then ∑ v, C (G.terminal h v) * X v
  else ∑ b, ∑ i, ∑ j,
    C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

theorem eval_terminal (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val = 0) (h : H) :
    G.eval d h = ∑ v, C (G.terminal h v) * X v := by
  rw [eval]; simp [hd]

theorem eval_binary (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val ≠ 0) (h : H) :
    G.eval d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j := by
  rw [eval]; simp [hd]

/-- The recursive evaluation agrees with every state table that satisfies the grammar
equations, simultaneously for all states and positive degrees through `n`. -/
theorem eval_eq_of_recurrence (G : ParseGrammar R V H n) (f : Fin n → H → MvPolynomial V R)
    (hterminal : ∀ d h, d.val = 0 → f d h = ∑ v, C (G.terminal h v) * X v)
    (hbinary : ∀ d h, d.val ≠ 0 → f d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * f (leftDegree d b) i * f (rightDegree d b) j)
    (d : Fin n) (h : H) : G.eval d h = f d h := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hterminal _ _ hd]
    · rw [eval_binary _ hd, hbinary _ _ hd]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih _ (leftDegree_lt d b) i, ih _ (rightDegree_lt d b) j]

/-- Every state polynomial is homogeneous in the input variables of its declared degree. -/
theorem eval_isHomogeneous (G : ParseGrammar R V H n) (d : Fin n) (h : H) :
    (G.eval d h).IsHomogeneous (d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hd]
      refine IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
      simpa using (isHomogeneous_C V (G.terminal h v)).mul (isHomogeneous_X R v)
    · rw [eval_binary _ hd]
      refine IsHomogeneous.sum _ _ _ fun b _ ↦ IsHomogeneous.sum _ _ _ fun i _ ↦
        IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
      simpa [split_degrees] using
        ((isHomogeneous_C V (G.binary d h b i j)).mul (ih _ (leftDegree_lt d b) i)).mul
          (ih _ (rightDegree_lt d b) j)


variable (G : ParseGrammar R V H n)

/-- Multiply the terminal and internal scalar labels occurring in this ordered parse. -/
def weight (G : ParseGrammar R V H n) (d : Fin n) (h : H) (p : OrderedParse V H d.val) : R :=
  match d, p with
  | ⟨0, _⟩, .leaf v => G.terminal h v
  | ⟨k + 1, hk⟩, .node b i j l r =>
    G.binary ⟨k + 1, hk⟩ h b i j *
      G.weight (leftDegree ⟨k + 1, hk⟩ b) i l *
      G.weight (rightDegree ⟨k + 1, hk⟩ b) j r
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

omit [Fintype V] [Fintype H] in
@[simp] theorem weight_leaf (hn : 0 < n) (h : H) (v : V) :
    G.weight ⟨0, hn⟩ h (.leaf v) = G.terminal h v := by
  rw [weight]

omit [Fintype V] [Fintype H] in
@[simp] theorem weight_node {k : ℕ} (hk : k + 1 < n) (h : H) (b : Fin (k + 1))
    (i j : H) (l : OrderedParse V H b.val) (r : OrderedParse V H (k - b.val)) :
    G.weight ⟨k + 1, hk⟩ h (.node b i j l r) =
      G.binary ⟨k + 1, hk⟩ h b i j *
      G.weight (leftDegree ⟨k + 1, hk⟩ b) i l *
      G.weight (rightDegree ⟨k + 1, hk⟩ b) j r := by
  rw [weight]

/-- Expansion of the state polynomial as a sum over the actual ordered parse trees.
The multiplicative terminal monomial reads the leaves in their left-to-right order. -/
theorem eval_eq_sum (d : Fin n) (h : H) :
    G.eval d h = ∑ p : OrderedParse V H d.val,
      C (G.weight d h p) * (p.leaves.map (X (R := R))).prod := by
  classical
  apply G.eval_eq_of_recurrence
    (fun d h ↦ ∑ p : OrderedParse V H d.val, C (G.weight d h p) * (p.leaves.map X).prod)
  · rintro ⟨d, hd⟩ h rfl
    rw [← (OrderedParse.leafEquiv (V := V) (H := H)).symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change C (G.weight ⟨0, hd⟩ h (.leaf v)) * (List.map X [v]).prod = _
    simp
  · rintro ⟨k, hk⟩ h hpos
    cases k with
    | zero => exact (hpos rfl).elim
    | succ k =>
      rw [← (OrderedParse.nodeEquiv (V := V) (H := H) k).symm.sum_comp]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change C (G.weight ⟨k+1, hk⟩ h (.node b i j l r)) *
        (List.map X (l.leaves ++ r.leaves)).prod = _
      simp only [weight_node, map_mul, List.map_append, List.prod_append]
      ac_rfl

/-- Evaluate the parse expansion with arbitrary terminal values and a change of scalars. -/
theorem eval₂_eq_sum {S : Type*} [CommSemiring S] (scalar : R →+* S) (input : V → S)
    (d : Fin n) (h : H) :
    eval₂Hom scalar input (G.eval d h) = ∑ p : OrderedParse V H d.val,
      scalar (G.weight d h p) * (p.leaves.map input).prod := by
  rw [G.eval_eq_sum]
  simp only [map_sum, map_mul, eval₂Hom_C, map_list_prod, List.map_map]
  simp [Function.comp_def]

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/UniversalMachine.lean
section

/-!
# The coefficient machine of “VP and VNP differ over every field”, §1.1

We fix two two-way tapes over the alphabet blank, zero, one (codes 0, 1, 2). States 0 and 1
halt with rejection and acceptance. The running states start at 2. Every transition writes
one symbol on each tape, moves each head by at most one cell and enters its target state.

The prefix is the table's bit length in unary (`1^k 0`) followed by exactly `k` bits. Inside
that table each natural-number field is also unary. The empty table has no running states and
starts in the accepting state. Otherwise the first field is the number of running states minus
one. The remaining fields give all nine rows for each running state, ordered by state, first
head and second head. Each row is a branch count (0, 1 or 2) followed by that many records.
A record lists target, first symbol, first move, second symbol, second move. Moves 0, 1 and 2
mean stay, left and right. All fields are literal. Both tapes start with the head at cell 0,
and the first tape carries the complete input, including the program prefix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- The tape alphabet encodes blank, binary zero and binary one as 0, 1 and 2. -/
abbrev Symbol := Fin 3
/-- A finite binary input, including its literal program prefix. -/
abbrev Word := List Bool

/-- `target = 0` rejects, `target = 1` accepts, and `target = 2 + i` enters running state `i`. -/
structure Instruction (extra : ℕ) where
  /-- The state entered after the writes and head movements. -/
  target : Fin (extra + 2)
  /-- Symbol written under the first head. -/
  firstSymbol : Symbol
  /-- First-head movement, in the order stay, left, right. -/
  firstMove : Fin 3
  /-- Symbol written under the second head. -/
  secondSymbol : Symbol
  /-- Second-head movement, in the order stay, left, right. -/
  secondMove : Fin 3

/-- Each branch occupies its own slot, even if two transitions are identical. -/
inductive Branches (extra : ℕ)
  | stop
  | one (a : Instruction extra)
  | two (a b : Instruction extra)

/-- A finite nondeterministic table with a row for each running state and symbol pair. -/
structure Program where
  /-- Number of states besides the two halting states. -/
  extra : ℕ
  /-- Transition lists ordered by state, first-head symbol, then second-head symbol. -/
  rows : List (Branches extra)
  rows_length : rows.length = extra * 9

/-- The state and both head-centered tapes at one instant of a computation. -/
structure Config (extra : ℕ) where
  /-- The current running or halting state. -/
  state : Fin (extra + 2)
  /-- The tape that initially holds the input word. -/
  firstTape : Turing.Tape Symbol
  /-- The initially blank work tape. -/
  secondTape : Turing.Tape Symbol

/-- The empty table is the machine that starts already halted in acceptance. -/
def emptyProgram : Program := ⟨0, [], rfl⟩

/-- Start at the first running state with the complete input on the first tape.
The empty table starts in the accepting state. -/
def initial (p : Program) (input : Word) : Config p.extra where
  state := if h : p.extra = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  firstTape := Turing.Tape.mk₁ (input.map fun b => if b then 2 else 1)
  secondTape := Turing.Tape.mk₁ []

/-- Look up the transition slots for the current running state and the two scanned symbols. -/
def branches (p : Program) (c : Config p.extra) : Branches p.extra :=
  p.rows[(c.state.val - 2) * 9 + c.firstTape.head.val * 3 + c.secondTape.head.val]?.getD .stop

/-- Write at the head and then carry out its specified movement. -/
def updateTape (t : Turing.Tape Symbol) (write : Symbol) (move : Fin 3) :=
  let t' := t.write write
  match move.val with
  | 0 => t'
  | 1 => t'.move .left
  | _ => t'.move .right

/-- Apply one chosen transition to both tapes and enter its target state. -/
def advance {extra : ℕ} (c : Config extra) (a : Instruction extra) : Config extra where
  state := a.target
  firstTape := updateTape c.firstTape a.firstSymbol a.firstMove
  secondTape := updateTape c.secondTape a.secondSymbol a.secondMove

/-- Accepting leaves within `fuel` transitions of the encoded machine, including time zero. -/
def paths (p : Program) : ℕ → Config p.extra → ℕ
  | 0, c => if c.state.val = 1 then 1 else 0
  | fuel + 1, c =>
    if c.state.val = 1 then 1 else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => paths p fuel (advance c a)
      | .two a b => paths p fuel (advance c a) + paths p fuel (advance c b)

theorem paths_accept (p : Program) (c : Config p.extra) (hc : c.state.val = 1) (fuel : ℕ) :
    paths p fuel c = 1 := by cases fuel <;> simp [paths, hc]

theorem paths_reject (p : Program) (c : Config p.extra) (hc : c.state.val = 0) (fuel : ℕ) :
    paths p fuel c = 0 := by cases fuel <;> simp [paths, hc]

/-- The unary field for a number, including the terminating zero. -/
def unary (k : ℕ) : Word := List.replicate k true ++ [false]

private def readUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (fun (k, rest) => (k + 1, rest)) <$> readUnary xs

private theorem readUnary_append (k : ℕ) (xs : Word) :
    readUnary (unary k ++ xs) = some (k, xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (fun (j, rest) => (j + 1, rest)) <$> readUnary (unary k ++ xs) = _
    rw [ih]
    rfl

/-- Read all unary fields in the table. A last field with no terminator fails. -/
private def readFields : Word → Option (List ℕ)
  | [] => some []
  | false :: xs => (0 :: ·) <$> readFields xs
  | true :: xs => do
    let k :: rest ← readFields xs | none
    return (k + 1) :: rest

private def checkFin (m k : ℕ) : Option (Fin m) :=
  if h : k < m then some ⟨k, h⟩ else none

private def readInstruction (extra : ℕ) : List ℕ → Option (Instruction extra × List ℕ)
  | q :: x :: u :: y :: v :: rest => do
    let target ← checkFin (extra + 2) q
    let firstSymbol ← checkFin 3 x
    let firstMove ← checkFin 3 u
    let secondSymbol ← checkFin 3 y
    let secondMove ← checkFin 3 v
    return (⟨target, firstSymbol, firstMove, secondSymbol, secondMove⟩, rest)
  | _ => none

private def readBranch (extra : ℕ) : List ℕ → Option (Branches extra × List ℕ)
  | 0 :: xs => some (.stop, xs)
  | 1 :: xs => do
    let (a, rest) ← readInstruction extra xs
    return (.one a, rest)
  | 2 :: xs => do
    let (a, rest) ← readInstruction extra xs
    let (b, tail) ← readInstruction extra rest
    return (.two a b, tail)
  | _ => none

private def readRows (extra : ℕ) : ℕ → List ℕ → Option (List (Branches extra) × List ℕ)
  | 0, xs => some ([], xs)
  | count + 1, xs => do
    let (b, rest) ← readBranch extra xs
    let (bs, tail) ← readRows extra count rest
    return (b :: bs, tail)

private def decodeTable (table : Word) : Option Program := do
  match ← readFields table with
  | [] => return emptyProgram
  | k :: xs =>
    let extra := k + 1
    let (rows, []) ← readRows extra (extra * 9) xs | none
    if h : rows.length = extra * 9 then return ⟨extra, rows, h⟩ else none

/-- Decode just the program prefix. The payload is unrestricted. -/
def decode (input : Word) : Option Program := do
  let (len, rest) ← readUnary input
  if len ≤ rest.length then decodeTable (rest.take len) else none

/-- The five integer fields that encode a single instruction. -/
def instructionFields {extra : ℕ} (a : Instruction extra) : List ℕ :=
  [a.target, a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove]

/-- Encode the number of branches followed by their instructions in slot order. -/
def branchFields {extra : ℕ} : Branches extra → List ℕ
  | .stop => [0]
  | .one a => 1 :: instructionFields a
  | .two a b => 2 :: (instructionFields a ++ instructionFields b)

/-- Serialize the table with no implicit rows or unbounded instructions. -/
def tableBits (p : Program) : Word :=
  if p.extra = 0 then [] else ((p.extra - 1) :: p.rows.flatMap branchFields).flatMap unary

/-- A literal prefix, independent of the subsequent payload. -/
def programPrefix (p : Program) : Word := unary (tableBits p).length ++ tableBits p

private theorem readFields_unary (k : ℕ) (xs : Word) :
    readFields (unary k ++ xs) = (k :: ·) <$> readFields xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (do
      let j :: rest ← readFields (unary k ++ xs) | none
      return (j + 1) :: rest) = _
    rw [ih]
    cases readFields xs <;> rfl

private theorem readFields_encode (xs : List ℕ) : readFields (xs.flatMap unary) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, readFields_unary, ih]

private theorem readInstruction_encode {extra : ℕ} (a : Instruction extra) (xs : List ℕ) :
    readInstruction extra (instructionFields a ++ xs) = some (a, xs) := by
  cases a
  simp [instructionFields, readInstruction, checkFin]

private theorem readBranch_encode {extra : ℕ} (b : Branches extra) (xs : List ℕ) :
    readBranch extra (branchFields b ++ xs) = some (b, xs) := by
  cases b <;> simp [branchFields, readBranch, List.append_assoc, readInstruction_encode]

private theorem readRows_encode {extra : ℕ} (bs : List (Branches extra)) (xs : List ℕ) :
    readRows extra bs.length (bs.flatMap branchFields ++ xs) = some (bs, xs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, List.append_assoc, readRows, readBranch_encode, ih]

private theorem decodeTable_encode (p : Program) : decodeTable (tableBits p) = some p := by
  rcases p with ⟨extra, rows, hrows⟩
  cases extra with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by simpa using hrows)
    subst rows
    rfl
  | succ k =>
    have h := readRows_encode rows []
    simp only [List.append_nil, hrows] at h
    simp [tableBits, decodeTable, readFields_unary, readFields_encode, h, hrows]

/-- Decoding the self-delimiting prefix recovers the exact machine, on every payload. -/
theorem decode_programPrefix (p : Program) (payload : Word) :
    decode (programPrefix p ++ payload) = some p := by
  simp [decode, programPrefix, List.append_assoc, readUnary_append, decodeTable_encode]

theorem decode_false_cons (payload : Word) : decode (false :: payload) = some emptyProgram := by
  simp [decode, readUnary, decodeTable, readFields]

end UniversalMachine

section

open UniversalMachine

/-- The exponent `K_*` from §1.1. -/
def clockExponent : ℕ := 10 ^ 9

/-- The integer coefficient `U_n(x)` of equation (1.1), prior to casting to a field. -/
def acceptingCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  let input := List.ofFn x
  match decode input with
  | none => 0
  | some p => paths p (n ^ clockExponent) (initial p input)

theorem acceptingCount_of_malformed {n : ℕ} (x : Fin n → Bool) (h : decode (List.ofFn x) = none) :
    acceptingCount x = 0 := by simp [acceptingCount, h]

theorem acceptingCount_allFalse {n : ℕ} (hn : 0 < n) :
    acceptingCount (fun _ : Fin n => false) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [acceptingCount, List.ofFn_succ, decode_false_cons]
  apply paths_accept
  rfl

end

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ChoiceWitness.lean
section

/-!
# Canonical accepting-path witnesses

For the counting polynomial in §1.1 of *VP and VNP differ over every field*, we use
one Boolean choice for every machine step. This is the combinatorial counting identity
that lets the VNP summand verify one candidate path deterministically.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- One choice bit per step. A single transition consumes zero, and an early halt
accepts only the all-zero unused suffix. The two instructions in a branch have
separate bits even when they induce the same successor configuration. -/
def acceptsChoices (p : Program) : (t : ℕ) → Config p.extra → (Fin t → Bool) → Bool
  | 0, c, _ => decide (c.state.val = 1)
  | t + 1, c, w =>
    if c.state.val = 1 then decide (w = fun _ => false) else if c.state.val = 0 then false else
      match branches p c with
      | .stop => false
      | .one a => !w 0 && acceptsChoices p t (advance c a) (Fin.tail w)
      | .two a b => acceptsChoices p t (advance c (if w 0 then b else a)) (Fin.tail w)

/-- Enter rejection without further tape operations. -/
def reject {extra : ℕ} (c : Config extra) : Config extra := { c with state := 0 }

/-- Consume a single witness bit. Invalid choices enter the rejecting state, which is
absorbing. An accepting halt survives precisely the zero padding of a canonical witness. -/
def choiceStep (p : Program) (c : Config p.extra) (bit : Bool) : Config p.extra :=
  if c.state.val = 1 then if bit then reject c else c
  else if c.state.val = 0 then c
  else match branches p c with
    | .stop => reject c
    | .one a => if bit then reject c else advance c a
    | .two a b => advance c (if bit then b else a)

private theorem acceptsChoices_of_accept (p : Program) (t : ℕ) (c : Config p.extra)
    (ha : c.state.val = 1) (w : Fin t → Bool) :
    acceptsChoices p t c w = decide (w = fun _ => false) := by
  cases t with
  | zero => simp [acceptsChoices, ha, Subsingleton.elim w (fun _ => false)]
  | succ t => simp [acceptsChoices, ha]

private theorem acceptsChoices_of_reject (p : Program) (t : ℕ) (c : Config p.extra)
    (hr : c.state.val = 0) (w : Fin t → Bool) : acceptsChoices p t c w = false := by
  cases t <;> simp [acceptsChoices, hr]

private theorem all_zero_succ {t : ℕ} (w : Fin (t + 1) → Bool) :
    (w = fun _ => false) ↔ w 0 = false ∧ Fin.tail w = fun _ => false := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, ht⟩
    funext i
    refine Fin.cases h₀ (fun j => ?_) i
    exact congrFun ht j

/-- Consuming the leading bit agrees with one deterministic machine transition. -/
theorem acceptsChoices_succ (p : Program) (t : ℕ) (c : Config p.extra) (w : Fin (t + 1) → Bool) :
    acceptsChoices p (t + 1) c w = acceptsChoices p t (choiceStep p c (w 0)) (Fin.tail w) := by
  have reject_bit := acceptsChoices_of_reject p t (reject c) rfl (Fin.tail w)
  by_cases ha : c.state.val = 1
  · cases hb : w 0 <;>
      simp [acceptsChoices, choiceStep, ha, hb, all_zero_succ, acceptsChoices_of_accept p t c ha,
        reject_bit]
  by_cases hr : c.state.val = 0
  · simp [acceptsChoices, choiceStep, hr, acceptsChoices_of_reject p t c hr]
  cases h : branches p c with
  | stop => simp [acceptsChoices, choiceStep, ha, hr, h, reject_bit]
  | one a => cases hb : w 0 <;> simp [acceptsChoices, choiceStep, ha, hr, h, hb, reject_bit]
  | two a b => simp [acceptsChoices, choiceStep, ha, hr, h]

/-- The final state of the fixed-length simulation determines the verifier's answer. -/
theorem acceptsChoices_eq_foldl (p : Program) (t : ℕ) (c : Config p.extra) (w : Fin t → Bool) :
    acceptsChoices p t c w = decide (((List.ofFn w).foldl (choiceStep p) c).state.val = 1) := by
  induction t generalizing c with
  | zero => simp [acceptsChoices]
  | succ t ih =>
    rw [acceptsChoices_succ, List.ofFn_succ, List.foldl_cons]
    exact ih _ _

private theorem sum_choice_succ {t : ℕ} (f : (Fin (t + 1) → Bool) → ℕ) :
    ∑ w, f w = (∑ v, f (Fin.cons false v)) + ∑ v, f (Fin.cons true v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- Counting accepting strings of fixed length recovers the number of accepting paths
of the encoded machine within the step bound, with each halted path counted once. -/
theorem paths_eq_sum_choices (p : Program) (t : ℕ) (c : Config p.extra) :
    paths p t c = ∑ w, if acceptsChoices p t c w then 1 else 0 := by
  induction t generalizing c with
  | zero => simp [paths, acceptsChoices]
  | succ t ih =>
    rw [paths]
    by_cases ha : c.state.val = 1
    · simp [ha, acceptsChoices]
    by_cases hr : c.state.val = 0
    · simp [hr, acceptsChoices]
    simp only [ha, hr, ite_false]
    cases h : branches p c with
    | stop => simp [ha, hr, h, acceptsChoices]
    | one a => rw [sum_choice_succ]; simp [acceptsChoices, ha, hr, h, ih]
    | two a b => rw [sum_choice_succ]; simp [acceptsChoices, ha, hr, h, ih]

/-- The cardinality form of the fixed-length witness identity. -/
theorem paths_eq_card_choices (p : Program) (t : ℕ) (c : Config p.extra) :
    paths p t c = (Finset.univ.filter (fun w => acceptsChoices p t c w)).card := by
  rw [paths_eq_sum_choices]
  simpa only [Nat.cast_id] using
    (Finset.sum_boole (R := ℕ) (fun w => acceptsChoices p t c w = true) Finset.univ)

end UniversalMachine

section

open UniversalMachine

/-- A candidate for the coefficient indexed by `x` consists of one bit per clock tick. -/
def verifiesInput {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ clockExponent) → Bool) : Bool :=
  let input := List.ofFn x
  match decode input with
  | none => false
  | some p => acceptsChoices p (n ^ clockExponent) (initial p input) w

/-- The number of canonical witnesses is the coefficient `U_n(x)` from equation (1.1). -/
theorem acceptingCount_eq_card_witnesses {n : ℕ} (x : Fin n → Bool) :
    acceptingCount x = (Finset.univ.filter (fun w => verifiesInput x w)).card := by
  cases h : decode (List.ofFn x) with
  | none => simp [acceptingCount, verifiesInput, h]
  | some p => simp [acceptingCount, verifiesInput, h, paths_eq_card_choices]

/-- The Boolean witness sum gives the same coefficient in every target semiring. -/
theorem acceptingCount_eq_sum_witnesses {R : Type*} [Semiring R] {n : ℕ}
    (x : Fin n → Bool) :
    (acceptingCount x : R) = ∑ w, if verifiesInput x w then 1 else 0 := by
  rw [acceptingCount_eq_card_witnesses]
  exact Finset.natCast_card_filter _ _

end

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PairedFamily.lean
section

/-!
# Paired variables for the universal counting polynomial

In equation (1.1) of *VP and VNP differ over every field*, the monomial for a word
`x` takes precisely one variable from each pair, with the second index recording its bit.
The coefficient and degree calculations hold for every coefficient function over a
commutative semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- The exponent vector for the word `x` in the paired variables. -/
noncomputable def pairedExponent (x : Fin n → Bool) : (Fin n × Bool) →₀ ℕ :=
  ∑ j, Finsupp.single (j, x j) 1

@[simp] theorem pairedExponent_apply (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    pairedExponent x (i, b) = if x i = b then 1 else 0 := by
  classical
  rw [pairedExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro j _ hji
    simp [hji]
  · simp

theorem pairedExponent_injective : Function.Injective (@pairedExponent n) := by
  intro x y h
  funext i
  have e := DFunLike.congr_fun h (i, y i)
  simpa [pairedExponent_apply] using e

/-- The polynomial in (1.1), with `u` providing its coefficients. -/
noncomputable def pairedPolynomial (u : (Fin n → Bool) → R) : MvPolynomial (Fin n × Bool) R :=
  ∑ x, C (u x) * ∏ j, X (j, x j)

theorem pairedPolynomial_eq_sum_monomial (u : (Fin n → Bool) → R) :
    pairedPolynomial u = ∑ x, monomial (pairedExponent x) (u x) := by
  simp only [pairedPolynomial, pairedExponent, monomial_sum_index, X]

/-- The coefficient of the monomial indexed by `x` recovers the value at `x`. -/
@[simp] theorem coeff_pairedPolynomial (u : (Fin n → Bool) → R) (x : Fin n → Bool) :
    (pairedPolynomial u).coeff (pairedExponent x) = u x := by
  classical
  simp [pairedPolynomial_eq_sum_monomial, coeff_monomial,
    pairedExponent_injective.eq_iff]

theorem pairedPolynomial_isHomogeneous (u : (Fin n → Bool) → R) :
    (pairedPolynomial u).IsHomogeneous n := by
  rw [pairedPolynomial_eq_sum_monomial]
  apply IsHomogeneous.sum
  intro x _
  apply isHomogeneous_monomial
  simp [pairedExponent, Finsupp.degree_single]

/-- Each individual variable has degree at most one, including in positive characteristic. -/
theorem pairedPolynomial_multilinear (u : (Fin n → Bool) → R) (z : Fin n × Bool) :
    (pairedPolynomial u).degreeOf z ≤ 1 := by
  classical
  rw [pairedPolynomial_eq_sum_monomial]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ ↦ ?_)
  by_cases h : u x = 0
  · simp [h]
  · rcases z with ⟨i, b⟩
    rw [degreeOf_monomial_eq _ _ h, pairedExponent_apply]
    split <;> decide

theorem map_pairedPolynomial {S : Type*} [CommSemiring S] (f : R →+* S)
    (u : (Fin n → Bool) → R) :
    MvPolynomial.map f (pairedPolynomial u) = pairedPolynomial (f ∘ u) := by
  simp [pairedPolynomial]

theorem pairedPolynomial_totalDegree (u : (Fin n → Bool) → R) (x : Fin n → Bool)
    (hx : u x ≠ 0) : (pairedPolynomial u).totalDegree = n := by
  apply (pairedPolynomial_isHomogeneous u).totalDegree
  intro h
  apply hx
  rw [← coeff_pairedPolynomial u x, h]
  rfl

/-- Equation (1.1) over the integers, using the clocked table encoding from §1.1. -/
noncomputable def P (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  pairedPolynomial (fun x ↦ (acceptingCount x : ℤ))

/-- Interpretation of the integer polynomial in a commutative ring. -/
theorem map_P {S : Type*} [CommRing S] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom S) (P n) =
      pairedPolynomial (fun x ↦ (acceptingCount x : S)) := by
  rw [P, map_pairedPolynomial]
  simp [Function.comp_def]

/-- Expansion over input words and their canonical machine-choice strings. The verifier
in this identity is the deterministic Boolean function `verifiesInput`. -/
theorem map_P_eq_sum_witnesses {S : Type*} [CommRing S] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom S) (P n) =
      ∑ x : Fin n → Bool, ∑ w : Fin (n ^ clockExponent) → Bool,
        (if verifiesInput x w then 1 else 0) *
          ∏ j, (X (j, x j) : MvPolynomial (Fin n × Bool) S) := by
  rw [map_P, pairedPolynomial]
  apply Finset.sum_congr rfl
  intro x _
  rw [acceptingCount_eq_sum_witnesses, map_sum, Finset.sum_mul]
  simp [apply_ite C]

@[simp] theorem coeff_P (x : Fin n → Bool) :
    (P n).coeff (pairedExponent x) = (acceptingCount x : ℤ) :=
  coeff_pairedPolynomial _ _

theorem P_isHomogeneous (n : ℕ) : (P n).IsHomogeneous n :=
  pairedPolynomial_isHomogeneous _

theorem P_multilinear (n : ℕ) (z : Fin n × Bool) : (P n).degreeOf z ≤ 1 :=
  pairedPolynomial_multilinear _ _

/-- The formal total degree remains exactly `n` after base change, including in positive
characteristic. For positive lengths, the all-zero input has exactly one accepting path. -/
theorem totalDegree_map_P {S : Type*} [CommRing S] [Nontrivial S] (n : ℕ) :
    (MvPolynomial.map (Int.castRingHom S) (P n)).totalDegree = n := by
  rw [map_P]
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (pairedPolynomial_isHomogeneous _).totalDegree_le
  · apply pairedPolynomial_totalDegree _ (fun _ ↦ false)
    simp [acceptingCount_allFalse (Nat.pos_of_ne_zero hn)]

theorem P_totalDegree (n : ℕ) : (P n).totalDegree = n := by
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (P_isHomogeneous 0).totalDegree_le
  · apply pairedPolynomial_totalDegree _ (fun _ ↦ false)
    simp [acceptingCount_allFalse (Nat.pos_of_ne_zero hn)]

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GrammarLabels.lean
section

/-!
# Integer polynomials in the grammar labels

In §8.1 of *VP and VNP differ over every field*, the label equations (8.1) use
one indeterminate per terminal or ordered binary production. Here `labelQuery`
is the polynomial `Bₓ` read at a specified state. Every parse with `a` leaves
contributes exactly `2a - 1` label factors.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

/-- A terminal production is indexed by its state and variable. A binary production
records the parent layer and state, the split, and the two ordered child states. -/
abbrev GrammarLabel (V H : Type*) (n : ℕ) := (H × V) ⊕ (Σ d : Fin n, H × Fin d.val × H × H)

/-- The state table over the integer polynomial ring with distinct indeterminate labels. -/
noncomputable def universalGrammar (V H : Type*) (n : ℕ) :
    ParseGrammar (MvPolynomial (GrammarLabel V H n) ℤ) V H n where
  terminal h v := X (.inl (h, v))
  binary d h b i j := X (.inr ⟨d, h, b, i, j⟩)

variable {V H R : Type*} {n m : ℕ}

/-- The scalar assigned to each production label by a given grammar. -/
def ParseGrammar.labelValue (G : ParseGrammar R V H n) : GrammarLabel V H n → R
  | .inl (h, v) => G.terminal h v
  | .inr ⟨d, h, b, i, j⟩ => G.binary d h b i j

/-- Specialize the universal integer labels to the entries of `G`. -/
noncomputable def ParseGrammar.specializeLabels [CommRing R] (G : ParseGrammar R V H n) :
    MvPolynomial (GrammarLabel V H n) ℤ →+* R := eval₂Hom (Int.castRingHom R) G.labelValue

variable [Fintype V] [Fintype H]

/-- Count all scalar labels, keeping the split index of each layer explicit. -/
theorem card_grammarLabel (n : ℕ) : Fintype.card (GrammarLabel V H n) =
    Fintype.card H * Fintype.card V + (∑ d : Fin n, d.val) * Fintype.card H ^ 3 := by
  simp only [GrammarLabel, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Substituting the scalar labels commutes with evaluation at each state. -/
theorem ParseGrammar.specialize_universalGrammar [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) :
    MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h) = G.eval d h := by
  symm
  apply G.eval_eq_of_recurrence
    (fun d h ↦ MvPolynomial.map G.specializeLabels ((universalGrammar V H n).eval d h))
  · intro d h hd
    rw [eval_terminal _ hd]
    simp [universalGrammar, specializeLabels, labelValue]
  · intro d h hd
    rw [eval_binary _ hd]
    simp [universalGrammar, specializeLabels, labelValue]

/-- Specialization of every formal coefficient of the universal grammar. -/
theorem ParseGrammar.specialize_coefficient [CommRing R] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) (e : V →₀ ℕ) :
    G.specializeLabels (((universalGrammar V H n).eval d h).coeff e) = (G.eval d h).coeff e := by
  rw [← coeff_map, G.specialize_universalGrammar]

/-- The integer coefficient query `Bₓ` of (8.1). At the start state the layer has
value `m - 1`, and the queried polynomial has degree `m` in the paired variables. -/
noncomputable def labelQuery (d : Fin n) (h : H) (x : Fin m → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) H n) ℤ :=
  ((universalGrammar (Fin m × Bool) H n).eval d h).coeff (pairedExponent x)

theorem ParseGrammar.specialize_labelQuery [CommRing R] (G : ParseGrammar R (Fin m × Bool) H n)
    (d : Fin n) (h : H) (x : Fin m → Bool) :
    G.specializeLabels (labelQuery d h x) = (G.eval d h).coeff (pairedExponent x) :=
  G.specialize_coefficient d h (pairedExponent x)

omit [Fintype V] [Fintype H] in
/-- Each tree uses one label per terminal leaf and one per binary internal vertex. -/
theorem universalGrammar_weight_isHomogeneous (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((universalGrammar V H n).weight d h p).IsHomogeneous (2 * d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [weight_leaf]
        exact isHomogeneous_X ℤ (.inl (h, v) : GrammarLabel V H n)
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [weight_node]
        have hl := ih (leftDegree d b) (leftDegree_lt d b) i l
        have hr := ih (rightDegree d b) (rightDegree_lt d b) j r
        have hb := isHomogeneous_X ℤ (.inr ⟨d, h, b, i, j⟩ : GrammarLabel V H n)
        convert (hb.mul hl).mul hr using 1
        · rfl
        · have := split_degrees d b
          change 2 * d.val + 1 = _
          omega

/-- Reading any coefficient in the input variables leaves a homogeneous polynomial
in the production labels. -/
theorem universalGrammar_coeff_isHomogeneous (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (((universalGrammar V H n).eval d h).coeff e).IsHomogeneous (2 * d.val + 1) := by
  rw [eval_eq_sum, coeff_sum]
  refine IsHomogeneous.sum _ _ _ fun p _ ↦ ?_
  rw [coeff_C_mul]
  let P : MvPolynomial V ℤ := (p.leaves.map X).prod
  have hcoeff : ((p.leaves.map (X (R := MvPolynomial (GrammarLabel V H n) ℤ))).prod).coeff e =
      C (P.coeff e) := by
    rw [← coeff_map]
    simp only [P, map_list_prod, List.map_map, Function.comp_def, MvPolynomial.map_X]
  rw [hcoeff]
  simpa using (universalGrammar_weight_isHomogeneous d h p).mul
    (isHomogeneous_C (GrammarLabel V H n) (P.coeff e))

theorem labelQuery_isHomogeneous (d : Fin n) (h : H) (x : Fin m → Bool) :
    (labelQuery d h x).IsHomogeneous (2 * d.val + 1) :=
  universalGrammar_coeff_isHomogeneous d h (pairedExponent x)

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTape.lean
section

/-!
# Writable nondeterministic controls for the coefficient machine

A named finite control can inspect both head symbols, write and move both tapes,
and make a binary choice. The compiler emits the nine literal rows for each state.
Each occupied branch slot contributes its own path count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine

/-- Halting or two-head transition with a named successor state. -/
inductive Command (Q : Type*) where
  | halt (accept : Bool)
  | next (state : Q) (firstSymbol firstMove secondSymbol secondMove : Fin 3)

/-- The occupied nondeterministic branch slots of one table row. -/
inductive Choices (Q : Type*) where
  | stop
  | one (a : Command Q)
  | two (a b : Command Q)

/-- The commands available at each state and pair of scanned symbols. -/
abbrev Control (Q : Type*) := Q → Symbol → Symbol → Choices Q

variable {Q : Type*} [Fintype Q]

private theorem card_pos (start : Q) : 0 < Fintype.card Q :=
  Fintype.card_pos_iff.mpr ⟨start⟩

private noncomputable def number (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start) ⟨0, card_pos start⟩)

private noncomputable def target (start q : Q) : Fin (Fintype.card Q + 2) :=
  ⟨(number start q).val + 2, by have := (number start q).isLt; omega⟩

/-- Encode one named command as a universal-machine instruction. -/
noncomputable def instruction (start : Q) : Command Q → Instruction (Fintype.card Q)
  | .halt b => ⟨⟨if b then 1 else 0, by split <;> omega⟩, 0, 0, 0, 0⟩
  | .next q a d b e => ⟨target start q, a, d, b, e⟩

/-- Encode the occupied branch slots, preserving their multiplicities. -/
noncomputable def records (start : Q) : Choices Q → Branches (Fintype.card Q)
  | .stop => .stop
  | .one a => .one (instruction start a)
  | .two a b => .two (instruction start a) (instruction start b)

private noncomputable def row (start : Q) (code : Control Q)
    (i : Fin (Fintype.card Q * 9)) : Branches (Fintype.card Q) :=
  records start (code ((number start).symm ⟨i.val / 9, by omega⟩)
    ⟨i.val % 9 / 3, by omega⟩ ⟨i.val % 3, by omega⟩)

/-- The physical table for a fixed finite control. -/
noncomputable abbrev compile (start : Q) (code : Control Q) : Program :=
  ⟨Fintype.card Q, List.ofFn (row start code), List.length_ofFn⟩

/-- Physical configuration of a named nonhalting state and its two tapes. -/
noncomputable def running (start q : Q) (t u : Turing.Tape Symbol) : Config (Fintype.card Q) :=
  ⟨target start q, t, u⟩

/-- The two halting states precede every encoded control state. -/
theorem running_state_ge_two (start q : Q) (t u : Turing.Tape Symbol) :
    2 ≤ (running start q t u).state.val := by
  change 2 ≤ (number start q).val + 2
  omega

theorem initial_eq_running (start : Q) (code : Control Q) (input : Word) :
    initial (compile start code) input =
      running start start (Turing.Tape.mk₁ (input.map fun b => if b then 2 else 1))
        (Turing.Tape.mk₁ []) := by
  unfold initial running
  congr 1
  apply Fin.ext
  simp [compile, (card_pos start).ne', target, number]

theorem lookup (start : Q) (code : Control Q) (q : Q) (t u : Turing.Tape Symbol) :
    branches (compile start code) (running start q t u) = records start (code q t.head u.head) := by
  let j := (number start q).val * 9 + t.head.val * 3 + u.head.val
  have hq := (number start q).isLt
  have ha := t.head.isLt
  have hb := u.head.isLt
  have hj : j < Fintype.card Q * 9 := by dsimp [j]; omega
  unfold branches compile running target
  simp only [Nat.add_sub_cancel]
  change (List.ofFn (row start code))[j]?.getD .stop = _
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [Option.getD_some, List.getElem_ofFn, row]
  have h₁ : (⟨j / 9, by omega⟩ : Fin (Fintype.card Q)) = number start q :=
    Fin.ext (by dsimp [j]; omega)
  have h₂ : (⟨j % 9 / 3, by omega⟩ : Symbol) = t.head := Fin.ext (by dsimp [j]; omega)
  have h₃ : (⟨j % 3, by omega⟩ : Symbol) = u.head := Fin.ext (by dsimp [j]; omega)
  simp [h₁, h₂, h₃]

/-- Accepting paths from the given named configuration within the tape clock. -/
noncomputable abbrev count (start : Q) (code : Control Q) (ticks : ℕ) (q : Q)
    (t u : Turing.Tape Symbol) := paths (compile start code) ticks (running start q t u)

/-- The contribution of one executed command to the remaining accepting path count. -/
noncomputable def after (start : Q) (code : Control Q) (ticks : ℕ) (t u : Turing.Tape Symbol) :
    Command Q → ℕ
  | .halt b => b.toNat
  | .next q a d b e => count start code ticks q (updateTape t a d) (updateTape u b e)

private theorem paths_advance (start : Q) (code : Control Q) (ticks : ℕ) (q : Q)
    (t u : Turing.Tape Symbol) (a : Command Q) :
    paths (compile start code) ticks (advance (running start q t u) (instruction start a)) =
      after start code ticks t u a := by
  cases a with
  | halt b => cases b <;> first | exact paths_reject _ _ rfl _ | exact paths_accept _ _ rfl _
  | next => rfl

/-- A literal binary row adds two counts, including when its targets agree. -/
theorem paths_step (start : Q) (code : Control Q) (ticks : ℕ) (q : Q)
    (t u : Turing.Tape Symbol) :
    count start code (ticks + 1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code ticks t u a
      | .two a b => after start code ticks t u a + after start code ticks t u b := by
  have h₁ : (running start q t u).state.val ≠ 1 := by change (number start q).val + 2 ≠ 1; omega
  have h₀ : (running start q t u).state.val ≠ 0 := by change (number start q).val + 2 ≠ 0; omega
  rw [count, paths]
  simp only [ite_eq_right h₁, ite_eq_right h₀, lookup]
  cases code q t.head u.head <;> simp only [records, paths_advance]

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeStacks.lean
section

/-!
# Elementary bit-stack instructions

A stack step changes at most one bit. All unbounded data belong to the stacks.
The named control can inspect a popped bit, including the empty-stack case.
Binary choices preserve their two branch slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- One finite-control instruction acting on a named stack bank. -/
inductive StackOp (K Q : Type*) where
  | push (k : K) (b : Bool) (next : Q)
  | pop (k : K) (next : Option Bool → Q)
  | goto (next : Q)
  | choose (low high : Q)
  | halt (accept : Bool)

/-- Instruction table for the bit-stack machine. -/
abbrev StackCode (K Q : Type*) := Q → StackOp K Q
/-- A bit list for each named stack, with its top at the head. -/
abbrev Stacks (K : Type*) := K → List Bool

variable {K Q : Type*} [DecidableEq K]

/-- A single deterministic, continuing instruction. The stored pop
continuation branches on its actual symbol. -/
inductive StackStep (code : StackCode K Q) : Q → Stacks K → Q → Stacks K → Prop
  | push {q s k b q'} (h : code q = .push k b q') :
      StackStep code q s q' (Function.update s k (b :: s k))
  | pop {q s k f} (h : code q = .pop k f) :
      StackStep code q s (f (s k).head?) (Function.update s k (s k).tail)
  | goto {q s q'} (h : code q = .goto q') : StackStep code q s q' s

/-- A deterministic sequence of exactly the given number of stack instructions. -/
inductive StackRuns (code : StackCode K Q) : ℕ → Q → Stacks K → Q → Stacks K → Prop
  | nil (q s) : StackRuns code 0 q s q s
  | cons {q s q' s' t u n} :
      StackStep code q s q' s' → StackRuns code n q' s' t u →
      StackRuns code (n + 1) q s t u

theorem StackRuns.trans {code : StackCode K Q} {a b q s q' s' t u}
    (h₁ : StackRuns code a q s q' s') (h₂ : StackRuns code b q' s' t u) :
    StackRuns code (a + b) q s t u := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => simpa [Nat.succ_add] using StackRuns.cons hs (ih h₂)

/-- Accepting leaf multiplicity up to a stack instruction bound. -/
def stackPaths (code : StackCode K Q) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | n + 1, q, s =>
    match code q with
    | .push k b q' => stackPaths code n q' (Function.update s k (b :: s k))
    | .pop k f => stackPaths code n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto q' => stackPaths code n q' s
    | .choose low high => stackPaths code n low s + stackPaths code n high s
    | .halt b => b.toNat

theorem StackRuns.paths {code : StackCode K Q} {n q s t u}
    (h : StackRuns code n q s t u) (fuel : ℕ) :
    stackPaths code (fuel + n) q s = stackPaths code fuel t u := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [stackPaths]

/-- Every branch halts within the stated number of elementary instructions. -/
def StopsWithin (code : StackCode K Q) : ℕ → Q → Stacks K → Prop
  | 0, _, _ => False
  | n + 1, q, s =>
    match code q with
    | .push k b q' => StopsWithin code n q' (Function.update s k (b :: s k))
    | .pop k f => StopsWithin code n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto q' => StopsWithin code n q' s
    | .choose low high => StopsWithin code n low s ∧ StopsWithin code n high s
    | .halt _ => True

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMTapeInputPorts.lean
section

/-! # Stack registers of the length-independent physical input reader -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Input, working counters, and the four extracted data fields. Each stack
contains individual bits in head-first order. -/
inductive InputPort where
  | input | tmp | count | prefix | address | header | incident | addressCount | incidentCount | size
  deriving DecidableEq

instance : Fintype InputPort := derive_fintype% _

end RAMTape

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/QueryProgram.lean
section

/-!
# Finite control for a binary query program

A read addresses one of the fixed payload bits and branches to another
control state. The clock counts payload queries. Halting consumes no query.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- One binary query action, either a Boolean halt or a payload-bit read with low and high
successor states. -/
inductive QueryStep (k : Nat) (Q : Type*) where
  | halt (accept : Bool)
  | read (i : Fin k) (low high : Q)

/-- A binary query program on `k` payload bits, specified by its initial state and the action
at each state. -/
structure QueryProgram (k : Nat) (Q : Type*) where
  /-- State from which execution of the query program begins. -/
  start : Q
  /-- Action prescribed at each query state, including the addressed bit and the two successors
  for a read. -/
  step : Q → QueryStep k Q

/-- Evaluate from a given state, spending one unit of fuel per bit read and rejecting a read
attempted at zero fuel. -/
def QueryProgram.eval {k : Nat} {Q : Type*} (p : QueryProgram k Q) (x : Fin k → Bool) :
    Nat → Q → Bool
  | 0, q =>
    match p.step q with
    | .halt b => b
    | .read _ _ _ => false
  | fuel + 1, q =>
    match p.step q with
    | .halt b => b
    | .read i low high => p.eval x fuel (if x i then high else low)

end VPVNP
end Computability
end OAI

end
