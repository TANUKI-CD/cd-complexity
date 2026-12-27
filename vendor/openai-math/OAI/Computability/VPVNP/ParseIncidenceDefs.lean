-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeSortOffsetsCode
import OAI.Computability.VPVNP.StructuredStackCall
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Order.Monotone.Basic
import OAI.Computability.VPVNP.LinearNormalizationDirection
import Mathlib.Data.Nat.Log
import OAI.Computability.VPVNP.ProjectionDegree
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic

-- OAI/Computability/VPVNP/RAMTapeSortOffsets.lean
section

/-!
# Visiting the physical rows of a sorting layer

A single finite routine visits the offsets in increasing order. The caller
can use the fixed-width binary row for the direction and partner tests and
the unary row to gather its record. The callback's other tape streams pass
from one visit to the next.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOffsets

open BurstRAM UnaryWord TapeWord

variable {K : Type}

/-- Only the row width is occupied between successive traversals. -/
def idle (data : Stacks K) (h : ℕ) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) [] [] [] [])

private def row (data : Stacks K) (h i : ℕ) (flag : List Bool) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) (wordBits (Fin.ofNat (2^h) i)) (ones i) [] flag)

/-- The callback's ports at a physical row. The temporary and loop-flag stacks are empty. -/
def visit (data : Stacks K) {h : ℕ} (i : Fin (2^h)) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) (wordBits i) (ones i.val) [] [])

private def part (q : Phase) : FiniteRoutine (K ⊕ Port) :=
  FiniteRoutine.ofStackCode code Sum.inr q (· == .done)

private def loop (body : FiniteRoutine (K ⊕ Port)) : FiniteRoutine (K ⊕ Port) :=
  FiniteRoutine.ofRoutine (Routine.popLoop (.inr Port.again) id Routine.ret
    (body.followedBy (part (.add true))).body)

/-- Fixed control independent of the input width, row count, and record size. -/
def routine (body : FiniteRoutine (K ⊕ Port)) : FiniteRoutine (K ⊕ Port) :=
  ((part .init).followedBy (loop body)).followedBy (part .clearIndex)

variable [DecidableEq K]

private theorem part_run {q : Phase} (hq : q ≠ .done) {s t : Stacks Port} {m : ℕ}
    (run : StackRuns code m q s .done t) (data : Stacks K) :
    (part q).Runs m (Sum.elim data s) (Sum.elim data t) := by
  apply FiniteRoutine.runs_ofStackCode_framed Sum.inr_injective (normal := (· == .done))
    (by simpa using hq) rfl (fun u h => by simp only [beq_iff_eq] at h; subst u; rfl) run
  · intro; rfl
  · intro; rfl
  · intro p hp; cases p with
    | inl k => rfl
    | inr k => exact (hp k rfl).elim

private theorem pop_flag (data : Stacks K) (h i : ℕ) (b : Bool) :
    Function.update (row data h i [b]) (.inr Port.again) [] = row data h i [] := by
  funext p; cases p with
  | inl k => simp [row]
  | inr p => cases p <;> simp [row, store]

private theorem ofNat_val {h i : ℕ} (hi : i < 2^h) :
    (Fin.ofNat (2^h) i).val = i := Nat.mod_eq_of_lt hi

omit [DecidableEq K] in
private theorem visit_eq_row (data : Stacks K) {h i : ℕ} (hi : i < 2^h) :
    visit data ⟨i,hi⟩ = row data h i [] := by
  simp only [visit, row, show Fin.ofNat (2^h) i = ⟨i,hi⟩ from Fin.ext (ofNat_val hi)]

private theorem advance {h i : ℕ} (hi : i < 2^h) (data : Stacks K) :
    (part (.add true)).Runs (4*h+4) (row data h i [])
      (row data h (i+1) [decide (i+1 < 2^h)]) := by
  let x := wordBits (Fin.ofNat (2^h) i)
  have hx : x.length = h := length_wordBits _
  have hv : value x = i := (value_wordBits _).trans (ofNat_val hi)
  have hl : (incScan true x).1.length = h := (incScan_length ..).trans hx
  have ha := incScan_value true x
  rw [hx, hv, Bool.toNat_true] at ha
  have hsmall := value_lt (incScan true x).1
  rw [hl] at hsmall
  have ho : (!(incScan true x).2) = decide (i+1 < 2^h) := by
    cases hh : (incScan true x).2 <;> simp [hh] at ha ⊢ <;> omega
  have hout : (incScan true x).1 = wordBits (Fin.ofNat (2^h) (i+1)) := by
    apply eq_of_length_value (hl.trans (length_wordBits _).symm)
    rw [value_wordBits]
    change value (incScan true x).1 = (i+1) % (2^h)
    cases hh : (incScan true x).2
    · simp only [hh, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at ha
      rw [← ha, Nat.mod_eq_of_lt hsmall]
    · simp only [hh, Bool.toNat_true, Nat.mul_one] at ha
      have he : i+1 = 2^h := by omega
      rw [he, Nat.mod_self]
      omega
  have hr := part_run (by decide : Phase.add true ≠ .done) (advance_run (ones h) x (ones i)) data
  simpa only [hx, hout, ho, row, ones, List.replicate_succ] using hr

private theorem loop_run (body : FiniteRoutine (K ⊕ Port)) (data : ℕ → Stacks K) (h T : ℕ)
    (bodyRun : ∀ i : Fin (2^h), ∃ t ≤ T,
      body.Runs t (visit (data i.val) i) (visit (data (i.val+1)) i))
    (m i : ℕ) (hs : m+i = 2^h) :
    ∃ t ≤ m*(T+4*h+5)+2, (loop body).Runs t
      (row (data i) h i [decide (i < 2^h)]) (row (data (2^h)) h (2^h) []) := by
  induction m generalizing i with
  | zero =>
    have he : i = 2^h := by omega
    subst i
    simp only [Nat.lt_irrefl, decide_false, Nat.zero_mul, Nat.zero_add]
    refine ⟨2, le_rfl, ?_⟩
    apply Routine.Runs.popLoop_false_stop (.inr Port.again) id Routine.ret
      (body.followedBy (part (.add true))).body (s := row (data (2^h)) h (2^h) [false])
      (n := 1) rfl rfl
    rw [pop_flag]
    exact Routine.runs_ret _
  | succ m ih =>
    have hi : i < 2^h := by omega
    have hre : decide (i < 2^h) = true := decide_eq_true hi
    obtain ⟨t, ht, hb⟩ := bodyRun ⟨i,hi⟩
    simp only [visit_eq_row] at hb
    have ha := advance hi (data (i+1))
    have hr := hb.followedBy ha
    obtain ⟨s, hs', hr'⟩ := ih (i+1) (by omega)
    rw [hre]
    refine ⟨1+(t+(4*h+4))+s, ?_, ?_⟩
    · rw [Nat.succ_mul m]; omega
    · let hiBody := (body.followedBy (part (.add true))).body
      change (Routine.popLoop (.inr Port.again) id Routine.ret hiBody).Runs _ _ _ at hr' ⊢
      exact Routine.Runs.popLoop_true_continue (.inr Port.again) id Routine.ret hiBody
        (s := row (data i) h i [true]) (tail := []) (n := t+(4*h+4)) (m := s)
        (mid := row (data (i+1)) h (i+1) [decide (i+1 < 2^h)]) rfl rfl
        (by rw [pop_flag]; exact hr) hr'

/-- A traversal makes one callback for each physical row, in increasing order.
The additive charge per row is linear in its binary width and includes the
cleanup of the unary offsets after the last callback. -/
theorem runs (body : FiniteRoutine (K ⊕ Port)) (data : ℕ → Stacks K) (h T : ℕ)
    (bodyRun : ∀ i : Fin (2^h), ∃ t ≤ T,
      body.Runs t (visit (data i.val) i) (visit (data (i.val+1)) i)) :
    ∃ t ≤ 6*h+7 + 2^h*(T+4*h+6), (routine body).Runs t (idle (data 0) h) (idle (data (2^h)) h) := by
  have hinit : (part .init).Runs (5*h+3) (idle (data 0) h) (row (data 0) h 0 [true]) :=
    part_run (by decide : Phase.init ≠ .done) (initialize_run h) (data 0)
  obtain ⟨t, ht, hloop⟩ := loop_run body data h T bodyRun (2^h) 0 (by omega)
  rw [decide_eq_true (Nat.two_pow_pos _)] at hloop
  let x := wordBits (Fin.ofNat (2^h) (2^h))
  have hclear := part_run (by decide : Phase.clearIndex ≠ .done)
    (clear_run (ones h) x (ones (2^h))) (data (2^h))
  simp only [x, ones, length_wordBits, List.length_replicate] at hclear
  refine ⟨_, ?_, (hinit.followedBy hloop).followedBy hclear⟩
  rw [show T+4*h+6 = (T+4*h+5)+1 by omega, Nat.mul_succ]
  omega

end RAMTape.SortOffsets

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/EventualBounds.lean
section

/-!
# Transfer of eventual circuit-size bounds under polynomial projections

Section 15.1 of *VP and VNP differ over every field* uses two properties of a
complete family: its order-`j` polynomial projects from its order-`j+1`
polynomial for `j ≥ 2`, and the hard family projects from orders at most
`A * n ^ b`. Both projections preserve upper bounds on the number of binary
gates. The result below transfers the eventual lower bounds to every order.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- The all-sufficiently-large-length lower bound for each positive exponent. -/
def EventuallySuperpolynomial (size : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, n ^ C < size n

/-- Section 15.1. For every order `m` above a fixed threshold, the floor root
of `m / A` supplies a length `n` whose projected order is at most `m` and whose
lower bound already exceeds `m ^ C`. The projection indices may have gaps. -/
theorem eventualBound_of_polynomialProjection
    {hard complete q : ℕ → ℕ} {A b n₀ : ℕ} (hA : 0 < A) (hb : 0 < b)
    (hhard : EventuallySuperpolynomial hard)
    (hproj : ∀ n ≥ n₀, 2 ≤ q n ∧ q n ≤ A * n ^ b ∧ hard n ≤ complete (q n))
    (hstep : ∀ j ≥ 2, complete j ≤ complete (j + 1)) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, m ^ C < complete m := by
  obtain ⟨N, hN⟩ := hhard (b * C + 1) (Nat.le_add_left 1 _)
  let K := A * 2 ^ b
  let threshold := max (max N n₀) (max 1 (K ^ C))
  refine ⟨A * threshold ^ b, ?_⟩
  intro m hm
  let n := Nat.nthRoot b (m / A)
  have hn : threshold ≤ n := (Nat.le_nthRoot_iff hb.ne').mpr <|
    (Nat.le_div_iff_mul_le hA).mpr (by simpa [Nat.mul_comm] using hm)
  have hnN : N ≤ n := le_trans ((le_max_left ..).trans (le_max_left ..)) hn
  have hn₀ : n₀ ≤ n := le_trans ((le_max_right ..).trans (le_max_left ..)) hn
  have hn1 : 1 ≤ n := le_trans ((le_max_left ..).trans (le_max_right ..)) hn
  have hK : K ^ C ≤ n := le_trans ((le_max_right ..).trans (le_max_right ..)) hn
  obtain ⟨hq₂, hq, hred⟩ := hproj n hn₀
  have hqm : q n ≤ m := hq.trans <| by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hA).mp (Nat.pow_nthRoot_le (.inl hb.ne'))
  have hmupper : m ≤ K * n ^ b := calc
    m ≤ (n + 1) ^ b * A := ((Nat.div_lt_iff_lt_mul hA).mp
      (Nat.lt_pow_nthRoot_add_one hb.ne' (m / A))).le
    _ ≤ (2 * n) ^ b * A := Nat.mul_le_mul_right A (Nat.pow_le_pow_left (by omega) b)
    _ = K * n ^ b := by simp [K, mul_pow, Nat.mul_comm, Nat.mul_left_comm]
  calc
    m ^ C ≤ (K * n ^ b) ^ C := Nat.pow_le_pow_left hmupper C
    _ = n ^ (b * C) * K ^ C := by rw [mul_pow, pow_mul, Nat.mul_comm]
    _ ≤ n ^ (b * C + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hK
    _ < hard n := hN n hnN
    _ ≤ complete (q n) := hred
    _ ≤ complete m := monotoneOn_nat_Ici_of_le_succ hstep hq₂ (hq₂.trans hqm) hqm

/-- An eventual lower bound for each exponent excludes every polynomial size
bound, including bounds with a multiplicative constant and a length cutoff. -/
theorem EventuallySuperpolynomial.not_polynomially_bounded {size : ℕ → ℕ}
    (hsize : EventuallySuperpolynomial size) :
    ¬ ∃ A d N : ℕ, ∀ n ≥ N, size n ≤ A * n ^ d := by
  rintro ⟨A, d, N, hupper⟩
  obtain ⟨M, hlower⟩ := hsize (d + 1) (Nat.le_add_left 1 d)
  let n := max A (max M N)
  have hA : A ≤ n := le_max_left ..
  have hM : M ≤ n := (le_max_left ..).trans (le_max_right ..)
  have hN : N ≤ n := (le_max_right ..).trans (le_max_right ..)
  apply (hlower n hM).not_ge
  calc
    size n ≤ A * n ^ d := hupper n hN
    _ ≤ n * n ^ d := Nat.mul_le_mul_right _ hA
    _ = n ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/Classes.lean
section

/-! # Nonuniform arithmetic complexity classes

A family is indexed by its length. Its variables may be any finite type at that length.
The bounds are asymptotic, with an exponent and a leading constant independent of the
length. Circuits compute formal polynomials, and only Boolean witness variables are
specialized to field elements in the definition of VNP.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

/-- There are fixed natural numbers `A`, `d` and `N` such that `f n ≤ A * n^d` for every `n ≥
N`. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

variable {F : Type*} [Field F] {σ τ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- A sequence of formal polynomials over `F` whose variable type `σ n` may depend on the index
`n`. -/
abbrev Family (F : Type*) [CommSemiring F] (σ : ℕ → Type) :=
  (n : ℕ) → MvPolynomial (σ n) F

/-- Both the number of variables and the total degree of the indexed polynomials are
polynomially bounded in the family index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

/-- The family has polynomially bounded variable count and degree, and each member is computed
exactly as a formal polynomial by arithmetic circuits of polynomially bounded size with
arbitrary field constants. -/
def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ PolynomiallyBounded (fun n => circuitSize (p n))

/-- Substitution of the bits of a single witness, leaving the output variables formal. -/
noncomputable def witnessValue {X W : Type} (bits : W → Bool) :
    MvPolynomial (X ⊕ W) F →+* MvPolynomial X F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X
    (fun i => MvPolynomial.C (if bits i then 1 else 0)))

/-- A polynomial family obtained by summing a VP family over all Boolean assignments to a
polynomially bounded number of witness variables, with the output variables left formal. -/
def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n))
    (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧
    ∀ n, p n = ∑ y : W n → Bool, witnessValue y (g n)

/-- The source index can grow polynomially and need not be monotone. -/
def PProjects (target : Family F τ) (source : Family F σ) : Prop :=
  ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧
    ∀ n, ∃ φ : Projection F (σ (r n)) (τ n), φ.hom (source (r n)) = target n

/-- The family belongs to VNP and every VNP family over the same field is obtained from it by a
polynomially bounded reindexing and substitutions of variables by target variables or field
constants. -/
def VNPComplete (p : Family F σ) : Prop :=
  IsVNP p ∧ ∀ (τ : ℕ → Type) [∀ n, Fintype (τ n)] (g : Family F τ), IsVNP g → PProjects g p

/-- The strict lower bound required in Theorem 1.1 excludes membership in VP. -/
theorem not_isVP_of_eventual_size {p : Family F σ}
    (h : EventuallySuperpolynomial (fun n => circuitSize (p n))) : ¬ IsVP p :=
  fun hp => h.not_polynomially_bounded hp.2

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PolynomialBounds.lean
section

/-!
# Closure properties of nonuniform polynomial bounds

The index of a p-projection may revisit small lengths infinitely often. A global
bound by a power of `n + 1` handles those lengths when composing two indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

/-- An eventual upper estimate by a polynomially bounded function suffices. -/
theorem of_eventually_le (hg : PolynomiallyBounded g) (N : ℕ)
    (h : ∀ n ≥ N, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨A, d, M, hM⟩ := hg
  refine ⟨A, d, max N M, fun n hn => ?_⟩
  exact (h n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn))

theorem of_le (hg : PolynomiallyBounded g) (h : ∀ n, f n ≤ g n) : PolynomiallyBounded f :=
  hg.of_eventually_le 0 fun n _ => h n

theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

theorem id : PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun _ _ => by simp⟩

theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A + B, max a b, max 1 (max N M), fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hN : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hA n hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_left ..)))
  · exact (hB n hM).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_right ..)))

theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A * B, a + b, max N M, fun n hn => ?_⟩
  calc
    f n * g n ≤ (A * n ^ a) * (B * n ^ b) :=
      Nat.mul_le_mul (hA n ((le_max_left ..).trans hn)) (hB n ((le_max_right ..).trans hn))
    _ = (A * B) * n ^ (a + b) := by rw [pow_add]; ac_rfl

theorem pow (hf : PolynomiallyBounded f) (b : ℕ) :
    PolynomiallyBounded (fun n => f n ^ b) := by
  obtain ⟨A, a, N, hA⟩ := hf
  exact ⟨A ^ b, a * b, N, fun n hn =>
    by simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (hA n hn) b⟩

theorem succ : PolynomiallyBounded (fun n => n + 1) := id.add (const 1)

/-- Absorb the finite initial segment of a bounded function into its leading constant. -/
theorem exists_global_bound (hf : PolynomiallyBounded f) :
    ∃ A d : ℕ, ∀ n, f n ≤ A * (n + 1) ^ d := by
  obtain ⟨A, d, N, hA⟩ := hf
  let B := ∑ i ∈ Finset.range N, f i
  refine ⟨A + B, d, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hA n hn).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_left (Nat.le_succ _) d))
  · have hB : f n ≤ B := Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hB.trans ((Nat.le_add_left B A).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

/-- Composition preserves polynomial bounds even for nonmonotone index functions. -/
theorem comp (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f (g n)) := by
  obtain ⟨A, d, hA⟩ := hf.exists_global_bound
  exact ((const A).mul ((hg.add (const 1)).pow d)).of_le (fun n => hA (g n))

end PolynomiallyBounded

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/LogBounds.lean
section

/-!
# Polynomial bit-length bounds for natural arithmetic

The binary logarithms of sizes are closed under sums, products, and raising
a size to a polynomially bounded exponent.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

theorem clog (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n)) :=
  hf.of_le fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem clog_mul (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n * g n)) := by
  refine (hf.add hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n * g n ≤ 2 ^ (Nat.clog 2 (f n) + Nat.clog 2 (g n))
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem clog_add (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n + g n)) := by
  refine ((hf.add hg).add (PolynomiallyBounded.const 1)).of_le fun n => Nat.clog_le_of_le_pow ?_
  let e := Nat.clog 2 (f n) + Nat.clog 2 (g n)
  have h₁ : f n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have h₂ : g n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  change f n + g n ≤ 2 ^ (e + 1)
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add h₁ h₂

theorem clog_pow (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n ^ g n)) := by
  refine (hf.mul hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n ^ g n ≤ 2 ^ (Nat.clog 2 (f n) * g n)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end PolynomiallyBounded

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ProjectionClosure.lean
section

/-!
# Closure of VP and VNP under p-projections

The family receiving a projection has polynomially many variables. Lift a projection
through the VNP sum by projecting the visible variables and keeping each Boolean
witness variable as a formal input to the new summand.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

variable {F : Type*} [Field F] {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]

/-- Formal variable-or-scalar substitution preserves a polynomial bound on the degree. -/
theorem PFamily.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : PFamily q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : PFamily p := by
  obtain ⟨r, hr, hφ⟩ := hpq
  refine ⟨hvar, (hq.2.comp hr).of_le fun n => ?_⟩
  obtain ⟨φ, he⟩ := hφ n
  rw [← he]
  exact φ.totalDegree_hom_le _

theorem IsVP.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : IsVP q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : IsVP p := by
  refine ⟨hq.1.of_pProjects hpq hvar, ?_⟩
  obtain ⟨r, hr, hφ⟩ := hpq
  apply (hq.2.comp hr).of_le
  intro n
  obtain ⟨φ, he⟩ := hφ n
  rw [← he]
  exact circuitSize_projection_le _ _

/-- Extend a projection of visible variables by the identity on witness variables. -/
def Projection.withWitness {σ τ W : Type} (φ : Projection F σ τ) :
    Projection F (σ ⊕ W) (τ ⊕ W) :=
  Sum.elim (fun i => (φ i).map Sum.inl id) (fun i => .inl (.inr i))

/-- Specializing the Boolean witness before or after the visible projection agrees. -/
theorem Projection.witnessValue_comp {σ τ W : Type} (φ : Projection F σ τ) (y : W → Bool) :
    (witnessValue (X := τ) y).comp (φ.withWitness.hom) =
      φ.hom.comp (witnessValue (X := σ) y) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [Projection.hom, witnessValue]
  · rintro (i | j)
    · cases h : φ i <;> simp [Projection.withWitness, Projection.hom, witnessValue, h]
    · cases h : y j <;> simp [Projection.withWitness, Projection.hom, witnessValue, h]

theorem IsVNP.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : IsVNP q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : IsVNP p := by
  obtain ⟨hqf, W, instW, g, hw, hg, hsum⟩ := hq
  let : ∀ n, Fintype (W n) := instW
  refine ⟨hqf.of_pProjects hpq hvar, ?_⟩
  obtain ⟨r, hr, hproj⟩ := hpq
  choose φ hφ using hproj
  let s : Family F (fun n => X n ⊕ W (r n)) := fun n => (φ n).withWitness.hom (g (r n))
  refine ⟨fun n => W (r n), fun n => instW (r n), s, hw.comp hr, ?_, ?_⟩
  · apply hg.of_pProjects ⟨r, hr, fun n => ⟨(φ n).withWitness, rfl⟩⟩
    simpa only [Fintype.card_sum] using hvar.add (hw.comp hr)
  · intro n
    rw [← hφ n, hsum, map_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact DFunLike.congr_fun ((φ n).witnessValue_comp y).symm _

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ProjectionComposition.lean
section

/-!
# Composition of polynomial projections

Following two variable-or-constant substitutions gives another substitution of
the same kind. For families, the source length is obtained by composing the two
polynomially bounded index functions.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ τ υ : Type*}

/-- Follow a variable of the intermediate polynomial through the second projection. -/
def Projection.comp (ψ : Projection R τ υ) (φ : Projection R σ τ) : Projection R σ υ :=
  fun i => (φ i).elim ψ Sum.inr

theorem Projection.hom_comp [CommSemiring R] (ψ : Projection R τ υ) (φ : Projection R σ τ) :
    (ψ.comp φ).hom = ψ.hom.comp φ.hom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [Projection.hom]
  · intro i
    cases hi : φ i <;> simp [Projection.comp, Projection.hom, hi]

/-- A p-projection of a p-projection is a p-projection. -/
theorem PProjects.trans {F : Type*} [Field F] {X Y Z : ℕ → Type}
    {p : Family F X} {q : Family F Y} {s : Family F Z}
    (hpq : PProjects p q) (hqs : PProjects q s) : PProjects p s := by
  obtain ⟨r, hr, hφ⟩ := hpq
  obtain ⟨t, ht, hψ⟩ := hqs
  refine ⟨fun n => t (r n), ht.comp hr, fun n => ?_⟩
  obtain ⟨φ, heqφ⟩ := hφ n
  obtain ⟨ψ, heqψ⟩ := hψ (r n)
  exact ⟨φ.comp ψ, by rw [Projection.hom_comp, RingHom.comp_apply, heqψ, heqφ]⟩

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMFlow.lean
section

/-!
# Structured finite jump tables for the auxiliary burst RAM

A straight-line instruction, a branch, a sequence and a loop all have
finite sets of instruction labels. A loop introduces one test and a back
edge to that test. Neither the width of a word nor the number of iterations
affects the table size. Compilation maps local labels to ordinary bounded
program counters of the fixed burst RAM template.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {r k : ℕ}

/-- Fixed program text. A test reads two register words. `branch` makes one
binary choice even when its two continuations have identical effects. -/
inductive Flow (r k : ℕ) where
  | line (op : Op r k)
  | seq (a b : Flow r k)
  | ifEq (lhs rhs : Fin r) (yes no : Flow r k)
  | ifLt (lhs rhs : Fin r) (yes no : Flow r k)
  | branch (yes no : Flow r k)
  | whileLt (lhs rhs : Fin r) (body : Flow r k)

namespace Flow

/-- Instruction addresses are local labels. `none` designates the common
exit and can later be linked to the next block or a return instruction. -/
inductive Jump (pc : Type) (r k : ℕ) where
  | line (op : Op r k) (next : pc)
  | ifEq (lhs rhs : Fin r) (yes no : pc)
  | ifLt (lhs rhs : Fin r) (yes no : pc)
  | branch (yes no : pc)

/-- Relabel the successor targets of a jump while preserving its instruction, operands and
choice branches. -/
def Jump.map {A B : Type} (f : A → B) : Jump A r k → Jump B r k
  | .line op next => .line op (f next)
  | .ifEq l q yes no => .ifEq l q (f yes) (f no)
  | .ifLt l q yes no => .ifLt l q (f yes) (f no)
  | .branch yes no => .branch (f yes) (f no)

theorem Jump.map_map {A B C : Type} (f : A → B) (g : B → C) (i : Jump A r k) :
    (i.map f).map g = i.map (g ∘ f) := by cases i <;> rfl

/-- Compile a jump with bounded program counters to a burst instruction, sending failed guards
to the supplied rejection address. -/
def Jump.emit {p : ℕ} (bad : Fin p) : Jump (Fin p) r k → Instr 2 p r k
  | .line op next => op.emit next bad
  | .ifEq l q yes no => .jumpEq l q yes no
  | .ifLt l q yes no => .jumpLt l q yes no
  | .branch yes no => .choose yes no

/-- Local program-counter type. In a compound block the sum tags identify
the instruction's enclosing branch, body or test. -/
def Label : Flow r k → Type
  | .line _ => Unit
  | .seq a b => a.Label ⊕ b.Label
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b => Unit ⊕ (a.Label ⊕ b.Label)
  | .whileLt _ _ a => Unit ⊕ a.Label

/-- Number of labeled instructions in the structured program, counting the tests of branches
and loops. -/
def length : Flow r k → ℕ
  | .line _ => 1
  | .seq a b => a.length + b.length
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b => 1 + (a.length + b.length)
  | .whileLt _ _ a => 1 + a.length

private def unitFin : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Subsingleton.elim _ i

/-- Numerical labels for the fixed instruction table. -/
def labels : (a : Flow r k) → a.Label ≃ Fin a.length
  | .line _ => unitFin
  | .seq a b => ((labels a).sumCongr (labels b)).trans finSumFinEquiv
  | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b =>
    (unitFin.sumCongr (((labels a).sumCongr (labels b)).trans finSumFinEquiv)).trans finSumFinEquiv
  | .whileLt _ _ a => (unitFin.sumCongr (labels a)).trans finSumFinEquiv

/-- First label executed when entering the structured control-flow program. -/
def entry : (a : Flow r k) → a.Label
  | .line _ => ()
  | .seq a _ => .inl a.entry
  | .ifEq .. | .ifLt .. | .branch .. | .whileLt .. => .inl ()

private def link {A B : Type} (f : A → B) (exit : Option B) : Option A → Option B
  | none => exit
  | some a => some (f a)

private def branchCode {A B : Type} (test : Jump (Option (Unit ⊕ (A ⊕ B))) r k)
    (yes : A → Jump (Option A) r k) (no : B → Jump (Option B) r k) :
    Unit ⊕ (A ⊕ B) → Jump (Option (Unit ⊕ (A ⊕ B))) r k
  | .inl _ => test
  | .inr (.inl i) => (yes i).map (Option.map (Sum.inr ∘ Sum.inl))
  | .inr (.inr j) => (no j).map (Option.map (Sum.inr ∘ Sum.inr))

/-- The complete control graph. Body exits of a loop are wired back to its
test; exits of the first member of a sequence enter its second member. -/
def code : (a : Flow r k) → a.Label → Jump (Option a.Label) r k
  | .line op, _ => .line op none
  | .seq a b, .inl i => (code a i).map (link Sum.inl (some (.inr b.entry)))
  | .seq _ b, .inr j => (code b j).map (Option.map Sum.inr)
  | .ifEq l q a b, i =>
    branchCode (.ifEq l q (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .ifLt l q a b, i =>
    branchCode (.ifLt l q (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .branch a b, i =>
    branchCode (.branch (some (.inr (.inl a.entry))) (some (.inr (.inr b.entry))))
      (code a) (code b) i
  | .whileLt l q body, .inl _ => .ifLt l q (some (.inr body.entry)) none
  | .whileLt _ _ body, .inr i => (code body i).map (link Sum.inr (some (.inl ())))

/-- Bounded counter of a real instruction label. -/
def pc (a : Flow r k) (i : a.Label) : Fin (a.length + 2) :=
  Fin.castAdd 2 (a.labels i)

/-- Program counter reserved for normal exit from the structured code. -/
def exitPC (a : Flow r k) : Fin (a.length + 2) := ⟨a.length, by omega⟩
/-- Program counter reserved for rejecting a failed guard in the structured code. -/
def rejectPC (a : Flow r k) : Fin (a.length + 2) := ⟨a.length+1, by omega⟩

/-- Translate an optional local successor to its compiled program counter, mapping the absent
successor to normal exit. -/
def target (a : Flow r k) : Option a.Label → Fin (a.length + 2)
  | none => a.exitPC
  | some i => a.pc i

/-- The table emits exactly one finite private-RAM instruction per label,
plus a normal exit and a rejecting exit. -/
def template (a : Flow r k) (result : Option (Fin r)) : Template (a.length+2) r k where
  literalWidth := 2
  entry := a.pc a.entry
  code i :=
    if h : i.val < a.length then
      ((a.code (a.labels.symm ⟨i.val,h⟩)).map a.target).emit a.rejectPC
    else if i = a.exitPC then (match result with | none => .accept | some reg => .returnState reg)
    else .reject

theorem template_at (a : Flow r k) (result : Option (Fin r)) (i : a.Label) :
    (a.template result).code (a.pc i) = ((a.code i).map a.target).emit a.rejectPC := by
  simp [template, pc, (a.labels i).isLt]

theorem template_exit (a : Flow r k) (result : Option (Fin r)) :
    (a.template result).code a.exitPC = (match result with | none => .accept | some j => .returnState j) := by
  simp [template, exitPC]

theorem template_reject (a : Flow r k) (result : Option (Fin r)) :
    (a.template result).code a.rejectPC = .reject := by
  simp [template, rejectPC, exitPC, Fin.ext_iff, show ¬ a.length+1 < a.length by omega]

/-- A block may occupy labels in a larger table. Its local normal and bad
exits need not be the enclosing table's own exits. -/
structure Linked {w p : ℕ} (M : Machine w p r k) (a : Flow r k)
    (label : a.Label → Fin p) (stop bad : Fin p) : Prop where
  atLabel : ∀ i, M.code (label i) =
    (((a.code i).map (fun t ↦ (t.map label).getD stop)).emit bad).resize w

theorem template_linked {w : ℕ} (a : Flow r k) (result : Option (Fin r)) (pub : Fin k → Word w) :
    Linked ((a.template result).instantiate w pub) a a.pc a.exitPC a.rejectPC := by
  constructor
  intro i
  change ((a.template result).code (a.pc i)).resize w = _
  rw [template_at]
  have htarget : a.target = fun t ↦ (t.map a.pc).getD a.exitPC := by funext t; cases t <;> rfl
  rw [htarget]
  rfl

theorem Linked.seqLeft {w p : ℕ} {M : Machine w p r k} {a b : Flow r k}
    {label : (a.seq b).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (a.seq b) label stop bad) :
    Linked M a (label ∘ Sum.inl) (label (.inr b.entry)) bad := by
  constructor
  intro i
  change M.code (label (.inl i)) = _
  rw [h.atLabel (.inl i)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.seqRight {w p : ℕ} {M : Machine w p r k} {a b : Flow r k}
    {label : (a.seq b).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (a.seq b) label stop bad) : Linked M b (label ∘ Sum.inr) stop bad := by
  constructor
  intro j
  change M.code (label (.inr j)) = _
  rw [h.atLabel (.inr j)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.loopBody {w p : ℕ} {M : Machine w p r k} {body : Flow r k} {l q : Fin r}
    {label : (Flow.whileLt l q body).Label → Fin p} {stop bad : Fin p}
    (h : Linked M (.whileLt l q body) label stop bad) :
    Linked M body (label ∘ Sum.inr) (label (.inl ())) bad := by
  constructor
  intro j
  change M.code (label (.inr j)) = _
  rw [h.atLabel (.inr j)]
  simp only [code, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

end Flow
end PrimedInputRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMFlowRun.lean
section

/-!
# Execution of a linked structured burst program

The interpreter for a finite control graph consumes one unit of fuel at
each label. Word operations use the native burst opcodes, and branches use
the supplied bit stream. The normal exit is a continuation, so the result
applies both to standalone calls and to blocks inside a larger program.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k : ℕ}

/-- Continuation at a label with its updated registers and memory and the
remaining branch bits. -/
abbrev Next (pc : Type) (w r : ℕ) :=
  pc → Regs w r → Memory w → List Bool → Option (Report w)

/-- Interpret a single labeled jump on the current registers, memory and choice stream, passing
the result to the selected continuation. -/
def Jump.run {pc : Type} (pub : Fin k → Word w) (state : Word w) (next : Next pc w r)
    (i : Jump pc r k) (rs : Regs w r) (m : Memory w) (bits : List Bool) : Option (Report w) :=
  match i with
  | .line op dst => (op.effect pub state rs m).bind fun (ev,rs',m') ↦
      (next dst rs' m' bits).map (Report.prepend ev)
  | .ifEq l q y n => (next (if rs l = rs q then y else n) rs m bits).map (Report.prepend .tick)
  | .ifLt l q y n => (next (if rs l < rs q then y else n) rs m bits).map (Report.prepend .tick)
  | .branch y n =>
    match bits with
    | [] => none
    | b :: bs => (next (if b then y else n) rs m bs).map (Report.prepend (.choice b))

theorem Jump.run_map {A B : Type} (f : A → B) (pub : Fin k → Word w) (state : Word w)
    (next : Next B w r) (i : Jump A r k) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    (i.map f).run pub state next rs m bits = i.run pub state (next ∘ f) rs m bits := by
  cases i with
  | line op dst => rfl
  | ifEq l q y n => by_cases h : rs l = rs q <;> simp [Jump.map, Jump.run, h]
  | ifLt l q y n => by_cases h : rs l < rs q <;> simp [Jump.map, Jump.run, h]
  | branch y n => cases bits with
    | nil => rfl
    | cons b bs => cases b <;> rfl

/-- Execute a subgraph with a continuation at its normal exit. -/
def run (a : PrimedInputRAM.Flow r k) (pub : Fin k → Word w) (state : Word w)
    (exit : ℕ → Regs w r → Memory w → List Bool → Option (Report w)) :
    ℕ → a.Label → Regs w r → Memory w → List Bool → Option (Report w)
  | 0, _, _, _, _ => none
  | fuel+1, i, rs, m, bits =>
    (a.code i).run pub state (fun t ↦ match t with
      | none => exit fuel
      | some j => run a pub state exit fuel j) rs m bits

private theorem execute_bad {p : ℕ} (M : Machine w p r k) (bad : Fin p) (hb : M.code bad = .reject)
    (fuel : ℕ) (state : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
    (bits : List Bool) :
    execute M.program fuel ⟨bad,state,rs,priv⟩ m bits = none := by
  cases fuel <;> simp [execute, Machine.program, hb, Instr.run]

private theorem execute_jump {p : ℕ} (M : Machine w p r k) (j : Jump (Fin p) r k)
    (cur bad : Fin p) (hc : M.code cur = (j.emit bad).resize w) (hb : M.code bad = .reject)
    (fuel : ℕ) (state : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
    (bits : List Bool) :
    execute M.program (fuel+1) ⟨cur,state,rs,priv⟩ m bits =
      j.run M.publicData state (fun q regs mem bs ↦ execute M.program fuel ⟨q,state,regs,priv⟩ mem bs)
        rs m bits := by
  cases j with
  | line op dst =>
    cases op <;> simp only [execute, Machine.program, hc, Jump.emit, Instr.resize, Jump.run,
      Op.emit, Op.effect, Instr.run, Config.put, Option.bind_some]
    all_goals split <;> simp_all
    all_goals exact execute_bad M bad hb fuel state rs priv m bits
  | ifEq l q y n | ifLt l q y n =>
    simp [execute, Machine.program, hc, Jump.emit, Instr.resize, Instr.run, Jump.run]
  | branch y n =>
    cases bits <;> simp [execute, Machine.program, hc, Jump.emit, Instr.resize, Instr.run, Jump.run]

/-- The compiled table and the named control graph have the same execution
on every fuel and branch stream, including rejected and unfinished calls. -/
theorem Linked.execute {p : ℕ} {M : Machine w p r k} {a : PrimedInputRAM.Flow r k}
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (i : a.Label) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    execute M.program fuel ⟨label i,state,rs,priv⟩ m bits =
      run a M.publicData state
        (fun left regs mem bs ↦ execute M.program left ⟨stop,state,regs,priv⟩ mem bs)
        fuel i rs m bits := by
  induction fuel generalizing i rs m bits with
  | zero => rfl
  | succ fuel ih =>
    rw [execute_jump M _ (label i) bad (hl.atLabel i) hb, Jump.run_map, run]
    congr 1
    funext t regs mem bs
    cases t with
    | none => rfl
    | some q => exact ih q regs mem bs

/-- Execute from the entry of the compiled template, with freshly zeroed
registers and private memory. -/
theorem template_executes (a : PrimedInputRAM.Flow r k) (result : Option (Fin r))
    (pub : Fin k → Word w) (state : Word w) (mem : Memory w) (bits : List Bool) (fuel : ℕ) :
    let M := (a.template result).instantiate w pub
    execute M.program fuel (M.program.start state) mem bits =
      run a pub state (fun left rs mem' bs => execute M.program left ⟨a.exitPC,state,rs,fun _ => 0⟩ mem' bs)
        fuel a.entry (fun _ => 0) mem bits := by
  let M := (a.template result).instantiate w pub
  have hb : M.code a.rejectPC = .reject := by
    change ((a.template result).code a.rejectPC).resize w = _
    rw [template_reject]
    rfl
  exact (template_linked a result pub).execute hb state (fun _ => 0) fuel a.entry (fun _ => 0) mem bits

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMFlowLinks.lean
section

/-!
# Linked conditionals and loop tests of the private RAM

Both arms of a conditional inherit its normal and rejecting exits. The guard executes
one native opcode, retaining all registers and memory. A deterministic guard emits
one tick, while a nondeterministic branch emits precisely the bit it consumes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ} {M : Machine w p r k} {a b : PrimedInputRAM.Flow r k}
  {l q : Fin r} {stop bad : Fin p}

private theorem linkedArm {whole arm : PrimedInputRAM.Flow r k} {label : whole.Label → Fin p}
    (hl : Linked M whole label stop bad) (embed : arm.Label → whole.Label)
    (he : ∀ i, whole.code (embed i) = (arm.code i).map (Option.map embed)) :
    Linked M arm (label ∘ embed) stop bad := by
  constructor
  intro i
  change M.code (label (embed i)) = _
  rw [hl.atLabel, he, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.ifEqYes {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifEqNo {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifLtYes {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifLtNo {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.branchYes {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.branchNo {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.execute_ifEq {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l = rs q then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_ifLt {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l < rs q then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_branch {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bit : Bool) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m (bit::bits) =
      (BurstRAM.execute M.program fuel ⟨if bit then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend (.choice bit)) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_branch_nil {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m [] = none := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_whileLt {label : (Flow.whileLt l q a).Label → Fin p}
    (hl : Linked M (.whileLt l q a) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l < rs q then label (.inr a.entry) else stop,
        state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMFlowEval.lean
section

/-!
# Finite executions of structured burst-RAM code

A derivation records the successful elementary instructions of a block and its final
registers and memory. Every test contributes a tick, every binary choice retains its
bit, and every visit to a loop test is counted, including the final false test.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ}

/-- Fuel-free successful execution of structured code. A derivation is finite even when
the program contains a loop. The event-list length is its exact number of instructions. -/
inductive Exec (pub : Fin k → Word w) (state : Word w) :
    PrimedInputRAM.Flow r k → Regs w r → Memory w → List (Event w) → Regs w r → Memory w → Prop
  | line {op rs m e rs' m'} (h : op.effect pub state rs m = some (e, rs', m')) :
      Exec pub state (.line op) rs m [e] rs' m'
  | seq {a b rs m es r₁ m₁ fs r₂ m₂}
      (first : Exec pub state a rs m es r₁ m₁) (last : Exec pub state b r₁ m₁ fs r₂ m₂) :
      Exec pub state (.seq a b) rs m (es ++ fs) r₂ m₂
  | ifEqYes {l q a b rs m es rs' m'} (test : rs l = rs q)
      (body : Exec pub state a rs m es rs' m') : Exec pub state (.ifEq l q a b) rs m (.tick :: es) rs' m'
  | ifEqNo {l q a b rs m es rs' m'} (test : rs l ≠ rs q)
      (body : Exec pub state b rs m es rs' m') : Exec pub state (.ifEq l q a b) rs m (.tick :: es) rs' m'
  | ifLtYes {l q a b rs m es rs' m'} (test : rs l < rs q)
      (body : Exec pub state a rs m es rs' m') : Exec pub state (.ifLt l q a b) rs m (.tick :: es) rs' m'
  | ifLtNo {l q a b rs m es rs' m'} (test : ¬ rs l < rs q)
      (body : Exec pub state b rs m es rs' m') : Exec pub state (.ifLt l q a b) rs m (.tick :: es) rs' m'
  | branchYes {a b rs m es rs' m'} (body : Exec pub state a rs m es rs' m') :
      Exec pub state (.branch a b) rs m (.choice true :: es) rs' m'
  | branchNo {a b rs m es rs' m'} (body : Exec pub state b rs m es rs' m') :
      Exec pub state (.branch a b) rs m (.choice false :: es) rs' m'
  | whileDone {l q a rs m} (test : ¬ rs l < rs q) :
      Exec pub state (.whileLt l q a) rs m [.tick] rs m
  | whileStep {l q a rs m es r₁ m₁ fs r₂ m₂} (test : rs l < rs q)
      (body : Exec pub state a rs m es r₁ m₁)
      (rest : Exec pub state (.whileLt l q a) r₁ m₁ fs r₂ m₂) :
      Exec pub state (.whileLt l q a) rs m (.tick :: (es ++ fs)) r₂ m₂

theorem choiceBits_append (es fs : List (Event w)) :
    choiceBits (es ++ fs) = choiceBits es ++ choiceBits fs := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [choiceBits, ih]

/-- A successful straight-line opcode never consumes a binary branch bit. -/
theorem line_choices {op : Op r k} {pub : Fin k → Word w} {state : Word w}
    {rs : Regs w r} {m : Memory w} {e rs' m'} (h : op.effect pub state rs m = some (e, rs', m')) :
    choiceBits [e] = [] := by
  cases op <;> simp only [Op.effect, Option.some.injEq, Prod.mk.injEq] at h
  all_goals first | rw [← h.1]; rfl | split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals rw [← h.1]; rfl

/-- Attach the actual executed instruction events to the report of the continuation. -/
def prependEvents (es : List (Event w)) (t : Report w) : Report w := ⟨es ++ t.events, t.result⟩

private theorem line_execute {M : Machine w p r k} {op : Op r k} {label : (Flow.line op).Label → Fin p}
    {stop bad : Fin p} (hl : Linked M (.line op) label stop bad) (hb : M.code bad = .reject)
    {state : Word w} (priv : Word w → Word w) {rs m e rs' m'}
    (he : op.effect M.publicData state rs m = some (e,rs',m')) (fuel : ℕ) (bits : List Bool) :
    execute M.program ([e].length + fuel) ⟨label (Flow.line op).entry,state,rs,priv⟩ m (choiceBits [e] ++ bits) =
      (execute M.program fuel ⟨stop,state,rs',priv⟩ m' bits).map (prependEvents [e]) := by
  rw [line_choices he, List.nil_append, hl.execute hb state priv _ (Flow.line op).entry rs m bits]
  simp [run, code, Jump.run, he, Nat.one_add]
  rfl

private theorem prepend_comp (e : Event w) (es : List (Event w)) :
    Report.prepend e ∘ prependEvents es = prependEvents (e :: es) := rfl

private theorem prependEvents_comp (es fs : List (Event w)) :
    prependEvents es ∘ prependEvents fs = prependEvents (es ++ fs) := by
  funext t
  simp [prependEvents, List.append_assoc]

/-- A finite structured execution runs on the actual machine using exactly one fuel
unit per event. Its branch bits are the choices in the derivation. It transfers control
to the linked exit with the remaining fuel and bits and the updated registers and memory. -/
theorem Exec.execute {M : Machine w p r k} {a : PrimedInputRAM.Flow r k} {state : Word w}
    {rs m es rs' m'} (h : Exec M.publicData state a rs m es rs' m')
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (priv : Word w → Word w) (fuel : ℕ) (bits : List Bool) :
    BurstRAM.execute M.program (es.length + fuel) ⟨label a.entry,state,rs,priv⟩ m
      (choiceBits es ++ bits) =
      (BurstRAM.execute M.program fuel ⟨stop,state,rs',priv⟩ m' bits).map (prependEvents es) := by
  induction h generalizing stop fuel bits with
  | line he => exact line_execute hl hb priv he fuel bits
  | @seq _ _ _ _ _ _ _ fs _ _ _ _ iha ihb =>
    have ha := iha hl.seqLeft (fs.length + fuel) (choiceBits fs ++ bits)
    have hlast := ihb hl.seqRight fuel bits
    simp only [entry, List.length_append, Nat.add_assoc, choiceBits_append, List.append_assoc]
    erw [ha, hlast, Option.map_map, prependEvents_comp]
  | ifEqYes ht _ ih | ifEqNo ht _ ih | ifLtYes ht _ ih | ifLtNo ht _ ih =>
    first | have hr := ih hl.ifEqYes fuel bits | have hr := ih hl.ifEqNo fuel bits
          | have hr := ih hl.ifLtYes fuel bits | have hr := ih hl.ifLtNo fuel bits
    dsimp only [Function.comp_def] at hr
    simp only [entry, List.length_cons, Nat.succ_add, choiceBits]
    first | rw [hl.execute_ifEq state priv _ _ _ _] | rw [hl.execute_ifLt state priv _ _ _ _]
    simp only [ht, ↓reduceIte]
    erw [hr, Option.map_map]
    rfl
  | branchYes _ ih | branchNo _ ih =>
    first | have hr := ih hl.branchYes fuel bits | have hr := ih hl.branchNo fuel bits
    dsimp only [Function.comp_def] at hr
    simp only [entry, List.length_cons, Nat.succ_add, choiceBits, List.cons_append]
    rw [hl.execute_branch state priv _ _ _ _ _]
    erw [hr, Option.map_map]
    rfl
  | whileDone ht =>
    simp only [entry, List.length_cons, List.length_nil, Nat.succ_add, Nat.zero_add, choiceBits,
      List.nil_append]
    rw [hl.execute_whileLt state priv _ _ _ _, ite_eq_right ht]
    rfl
  | @whileStep _ _ _ _ _ _ _ _ fs _ _ ht _ _ ihb ihr =>
    have hbdy := ihb hl.loopBody (fs.length + fuel) (choiceBits fs ++ bits)
    have hr := ihr hl fuel bits
    simp only [entry] at hr
    simp only [entry, List.length_cons, Nat.succ_add, List.length_append, Nat.add_assoc,
      choiceBits, choiceBits_append, List.append_assoc]
    erw [hl.execute_whileLt state priv _ _ _ _, ite_eq_left ht, hbdy, hr, Option.map_map,
      prepend_comp, Option.map_map, prependEvents_comp, List.cons_append]

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PrimedInputRAMOnce.lean
section

/-!
# Running acyclic opcode fragments of the input assembler

These fragments have no internal loop. A supplied Boolean controls any
explicit choice, and the returned event sequence records its occurrence.
The implementation below provides executable witnesses for structured
execution and a static instruction bound on every successful path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM PrimedStackRAM

variable {w r k : ℕ}

/-- The event trace, final registers and final memory produced by executing an acyclic code
fragment. -/
abbrev Effect (w r : ℕ) := List (Event w) × Regs w r × Memory w

private def leading (e : Event w) (z : Effect w r) : Effect w r := (e :: z.1, z.2)

/-- Execute the branch selected by the register comparison. A loop requires
its own finite derivation and is excluded from this acyclic evaluator. -/
def once (pub : Fin k → Word w) (state : Word w) (bit : Bool) :
    PrimedInputRAM.Flow r k → Regs w r → Memory w → Option (Effect w r)
  | .line op, rs, m => (op.effect pub state rs m).map fun (e,rs',m') ↦ ([e],rs',m')
  | .seq a b, rs, m => do
    let (ea,ra,ma) ← once pub state bit a rs m
    let (eb,rb,mb) ← once pub state bit b ra ma
    return (ea++eb,rb,mb)
  | .ifEq l q yes no, rs, m =>
    if rs l = rs q then (once pub state bit yes rs m).map (leading .tick)
    else (once pub state bit no rs m).map (leading .tick)
  | .ifLt l q yes no, rs, m =>
    if rs l < rs q then (once pub state bit yes rs m).map (leading .tick)
    else (once pub state bit no rs m).map (leading .tick)
  | .branch yes no, rs, m =>
    if bit then (once pub state bit yes rs m).map (leading (.choice bit))
    else (once pub state bit no rs m).map (leading (.choice bit))
  | .whileLt .., _, _ => none

/-- The computed trace is a real finite execution and is bounded by the
static instruction count. -/
theorem once_sound (pub : Fin k → Word w) (state : Word w) (bit : Bool) (a : PrimedInputRAM.Flow r k)
    (rs : Regs w r) (m : Memory w) {es rs' m'}
    (he : once pub state bit a rs m = some (es,rs',m')) :
    Exec pub state a rs m es rs' m' ∧ es.length ≤ a.length := by
  induction a generalizing rs m es rs' m' with
  | line op =>
    obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := Option.map_eq_some_iff.mp he
    cases hc
    exact ⟨.line h, Nat.le_refl 1⟩
  | seq a b iha ihb =>
    simp only [once, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨ea,ra,ma⟩,ha,⟨eb,rb,mb⟩,hb,hc⟩ := he
    cases hc
    obtain ⟨hA, cA⟩ := iha _ _ ha
    obtain ⟨hB, cB⟩ := ihb _ _ hb
    exact ⟨.seq hA hB, by simpa [length] using Nat.add_le_add cA cB⟩
  | ifEq l q yes no ihy ihn =>
    by_cases ht : rs l = rs q
    · simp only [once, ht, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.ifEqYes ht hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ht, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.ifEqNo ht hE, by simp only [List.length_cons,length]; omega⟩
  | ifLt l q yes no ihy ihn =>
    by_cases ht : rs l < rs q
    · simp only [once, ht, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.ifLtYes ht hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ht, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.ifLtNo ht hE, by simp only [List.length_cons,length]; omega⟩
  | branch yes no ihy ihn =>
    cases bit
    · simp only [once, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.branchNo hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.branchYes hE, by simp only [List.length_cons,length]; omega⟩
  | whileLt => simp [once] at he

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/AdviceReturnBit.lean
section

/-!
# Returning the result bit of a circuit evaluation

The interpreter leaves the last gate value on top of the stack of intermediate
values. The caller needs that one bit on its result stack and the valuation
stack empty for the next evaluation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceReturnBit

private inductive Control where
  | read | drain (bit : Bool) | write (bit : Bool) | reject
  deriving Fintype

variable {K : Type}

private def body (src dst : K) : Routine K Control where
  entry := .read
  code
    | .read => .pop src fun b => some (b.elim .reject .drain)
    | .drain bit => .pop src fun b => some (b.elim (.write bit) fun _ => .drain bit)
    | .write bit => .push dst bit none
    | .reject => .halt false

/-- Save the head bit, drain the source stack and prepend that bit to the
destination. An empty source rejects. -/
def takeTopAndClear (src dst : K) : FiniteRoutine K := .ofRoutine (body src dst)

variable [DecidableEq K] {src dst : K}

private theorem drain_runs (hne : src ≠ dst) (s : Stacks K) (bit : Bool) (tail : List Bool) :
    StackRuns (body src dst).standalone (tail.length + 2) (some (.drain bit))
      (Function.update s src tail) none (Function.update (Function.update s src []) dst (bit :: s dst)) := by
  induction tail with
  | nil =>
    apply StackRuns.cons (.pop rfl)
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none, Function.update_idem]
    simpa only [List.length_nil, Function.update_of_ne hne.symm] using
      (StackRuns.cons (StackStep.push (code := (body src dst).standalone) (s := Function.update s src [])
        (q := some (.write bit)) rfl) (.nil ..))
  | cons b tail ih =>
    apply StackRuns.cons (.pop rfl)
    simpa only [List.length_cons, Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem] using ih

/-- Each discarded bit costs one pop. The other three steps read the answer,
test the empty source and push the answer on the destination. -/
theorem takeTopAndClear_runs (hne : src ≠ dst) (s : Stacks K) (bit : Bool) (tail : List Bool)
    (hsrc : s src = bit :: tail) :
    (takeTopAndClear src dst).Runs (tail.length + 3) s
      (Function.update (Function.update s src []) dst (bit :: s dst)) := by
  change StackRuns (body src dst).standalone _ (some .read) s none _
  apply StackRuns.cons (.pop rfl)
  simpa only [hsrc, List.head?_cons, List.tail_cons, Option.elim_some] using drain_runs hne s bit tail

end RAMTape.AdviceReturnBit

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ParseIncidenceDefs.lean
section

/-! # Local incidence conditions for ordered grammar parses

An event names a half-open interval of leaves by its starting offset and its length
minus one. A binary event requests precisely its two ordered child intervals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- A candidate production occurrence in an ordered parse, recording a leaf interval, the state
at its root and the production used there. -/
structure ParseEvent (V H : Type*) where
  /-- The zero-based offset of the first leaf in the occurrence. -/
  start : ℕ
  /-- The length of the occurrence's leaf interval minus one. -/
  layer : ℕ
  /-- The grammar state at the root of the occurrence. -/
  state : H
  /-- The terminal variable emitted by a leaf, or the left child's layer and the ordered pair
  of child states at a binary node. -/
  production : V ⊕ (ℕ × H × H)
  deriving DecidableEq

variable {V H : Type*}

/-- A terminal has one leaf. A binary split has two positive child lengths. -/
def ParseEvent.WellFormed (e : ParseEvent V H) : Prop :=
  match e.production with
  | .inl _ => e.layer = 0
  | .inr (b, _, _) => b < e.layer

/-- An occurrence matches a requested interval and state when its start, layer and root state
agree with all three arguments. -/
def ParseEvent.Matches (e : ParseEvent V H) (l d : ℕ) (h : H) : Prop :=
  e.start = l ∧ e.layer = d ∧ e.state = h

/-- A binary occurrence requests its two ordered child intervals and their states. A terminal
occurrence has no child requests. -/
def ParseEvent.Requests (e : ParseEvent V H) (l d : ℕ) (h : H) : Prop :=
  match e.production with
  | .inl _ => False
  | .inr (b, i, j) => (l = e.start ∧ d = b ∧ h = i) ∨
      (l = e.start + b + 1 ∧ d = e.layer - b - 1 ∧ h = j)

/-- Exactly one production at every occupied interval, with the designated root and
both children of each binary production. Every other event has an incoming request. -/
structure IsParseTable (T : Finset (ParseEvent V H)) (l d : ℕ) (h : H) : Prop where
  root : ∃ e ∈ T, e.Matches l d h
  typed : ∀ e ∈ T, e.WellFormed
  unique : ∀ e ∈ T, ∀ f ∈ T, e.start = f.start → e.layer = f.layer → e = f
  children : ∀ e ∈ T, ∀ l d h, e.Requests l d h → ∃ f ∈ T, f.Matches l d h
  parent : ∀ e ∈ T, e.Matches l d h ∨ ∃ f ∈ T, f.Requests e.start e.layer e.state

end ParseGrammar

end VPVNP
end Computability
end OAI

end
