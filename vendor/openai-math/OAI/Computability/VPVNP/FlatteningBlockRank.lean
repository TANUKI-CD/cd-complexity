-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.AdviceBitLookup
import OAI.Computability.VPVNP.ParseEvents
import OAI.Computability.VPVNP.StructuredStackCall
import OAI.Computability.VPVNP.PerronRelation
import OAI.Computability.VPVNP.SmallPrime
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import OAI.Computability.VPVNP.SpectralPolynomialBound
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

-- OAI/Computability/VPVNP/AdviceInterpreter.lean
section

/-!
# A fixed bit-stack interpreter for Boolean circuit advice

The stream contains a gate tag followed by one or two unary operand addresses.
Each lookup preserves the valuation stack. The gate body removes its operand
bits from scratch and prepends its result to the valuation stack. The control
and the four stacks are fixed independently of the circuit, input and gate count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceInterpreter

open AdviceCircuit
open AdviceBitLookup (Port store)

private def reject : Routine Port Unit := Routine.halt false
private def put (v : Bool) : Routine Port Unit := Routine.push .values v

private def unaryBody := Routine.popCase .result reject (put true) (put false)
private def second (v : Bool) := Routine.popCase .result reject (put false) (put v)
private def binaryBody := Routine.popCase .result reject (second false) (second true)

private def unaryGate : FiniteRoutine Port :=
  AdviceBitLookup.routine.followedBy (.ofRoutine unaryBody)

private def binaryGate : FiniteRoutine Port :=
  (AdviceBitLookup.routine.followedBy AdviceBitLookup.routine).followedBy (.ofRoutine binaryBody)

/-- Executable instruction loop. An exhausted advice stream returns to the caller. -/
def routine : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop .stream (fun _ ↦ true) unaryGate.body binaryGate.body)

private theorem update_stream (a v s r t : List Bool) :
    Function.update (store a v s r) .stream t = store t v s r := by funext i; cases i <;> simp [store]

private theorem update_values (a v s r t : List Bool) :
    Function.update (store a v s r) .values t = store a t s r := by funext i; cases i <;> simp [store]

private theorem update_result (a v s r t : List Bool) :
    Function.update (store a v s r) .result t = store a v s t := by funext i; cases i <;> simp [store]

private theorem put_runs (b : Bool) (s v : List Bool) :
    (put b).Runs 1 (store s v [] []) (store s (b :: v) [] []) := by
  simpa only [put, update_values, store] using Routine.runs_push Port.values b (store s v [] [])

private theorem unary_runs (b : Bool) (s v : List Bool) :
    unaryBody.Runs 2 (store s v [] [b]) (store s ((!b) :: v) [] []) := by
  cases b
  · apply Routine.runs_popCase_false (s := store s v [] [false]) (t := 1) .result reject
      (put true) (put false) rfl
    rw [update_result]; exact put_runs _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true]) (t := 1) .result reject
      (put true) (put false) rfl
    rw [update_result]; exact put_runs _ _ _

private theorem second_runs (a b : Bool) (s v : List Bool) :
    (second b).Runs 2 (store s v [] [a]) (store s ((a && b) :: v) [] []) := by
  cases a
  · apply Routine.runs_popCase_false (s := store s v [] [false]) (t := 1) .result reject
      (put false) (put b) rfl
    rw [update_result]; exact put_runs _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true]) (t := 1) .result reject
      (put false) (put b) rfl
    rw [update_result]; exact put_runs _ _ _

private theorem binary_runs (a b : Bool) (s v : List Bool) :
    binaryBody.Runs 3 (store s v [] [b,a]) (store s ((a && b) :: v) [] []) := by
  cases b
  · apply Routine.runs_popCase_false (s := store s v [] [false, a]) (t := 2) .result reject
      (second false) (second true) rfl
    rw [update_result]; exact second_runs _ _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true, a]) (t := 2) .result reject
      (second false) (second true) rfl
    rw [update_result]; exact second_runs _ _ _ _

private theorem unaryGate_runs (a : ℕ) (s v : List Bool) (ha : a < v.length) :
    unaryGate.Runs (5*a+7) (store (unary a ++ s) v [] []) (store s ((!v[a]) :: v) [] []) := by
  simpa only [unaryGate, unary, List.append_assoc, List.singleton_append, Nat.add_assoc] using
    FiniteRoutine.Runs.followedBy (AdviceBitLookup.routine_runs v s [] a ha)
      (show (FiniteRoutine.ofRoutine unaryBody).Runs 2 _ _ from unary_runs v[a] s v)

private theorem binaryGate_runs (a b : ℕ) (s v : List Bool) (ha : a < v.length) (hb : b < v.length) :
    binaryGate.Runs (5*a+5+(5*b+5)+3) (store (unary a ++ unary b ++ s) v [] [])
      (store s ((v[a] && v[b]) :: v) [] []) := by
  simpa only [binaryGate, unary, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
    FiniteRoutine.Runs.followedBy
      (FiniteRoutine.Runs.followedBy (AdviceBitLookup.routine_runs v (unary b ++ s) [] a ha)
        (by simpa only [unary, List.append_assoc, List.singleton_append] using
          AdviceBitLookup.routine_runs v s [v[a]] b hb))
      (show (FiniteRoutine.ofRoutine binaryBody).Runs 3 _ _ from binary_runs v[a] v[b] s v)

/-- A successful abstract execution is implemented by at most sixteen stack
instructions per advice bit, including the final end-of-stream test. -/
theorem routine_runs (p : List Instruction) (v u : List Bool) (hu : run p v = some u) :
    ∃ t ≤ 16 * ((encode p).length + 1), routine.Runs t (store (encode p) v [] []) (store [] u [] []) := by
  induction p generalizing v with
  | nil =>
    obtain rfl : v = u := Option.some.inj hu
    refine ⟨1, by simp [encode], ?_⟩
    change (Routine.popLoop Port.stream (fun _ ↦ true) unaryGate.body binaryGate.body).Runs
      1 (store [] v [] []) (store [] v [] [])
    exact Routine.Runs.popLoop_empty (s := store [] v [] []) Port.stream (fun _ ↦ true)
      unaryGate.body binaryGate.body rfl
  | cons i p ih =>
    cases i with
    | not a =>
      by_cases ha : a < v.length
      · have val : (Instruction.not a).value v = some (!v[a]) := by
          simp [Instruction.value, List.getElem?_eq_getElem ha]
        rw [run_cons val] at hu
        obtain ⟨t, ht, hh⟩ := ih _ hu
        refine ⟨1+(5*a+7)+t, ?_, ?_⟩
        · simp only [encode, List.flatMap_cons, Instruction.encode, unary, List.length_append,
            List.length_cons, List.length_nil, List.length_replicate] at *
          omega
        · refine Routine.Runs.popLoop_false_continue (s := store (encode (.not a :: p)) v [] [])
            (tail := unary a ++ encode p) .stream (fun _ ↦ true) unaryGate.body binaryGate.body
            rfl rfl ?_ hh
          rw [update_stream]
          exact unaryGate_runs a (encode p) v ha
      · simp [run, Instruction.value, List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ a)] at hu
    | and a b =>
      by_cases ha : a < v.length
      · by_cases hb : b < v.length
        · have val : (Instruction.and a b).value v = some (v[a] && v[b]) := by
            simp [Instruction.value, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
          rw [run_cons val] at hu
          obtain ⟨t, ht, hh⟩ := ih _ hu
          refine ⟨1+(5*a+5+(5*b+5)+3)+t, ?_, ?_⟩
          · simp only [encode, List.flatMap_cons, Instruction.encode, unary, List.length_append,
              List.length_cons, List.length_nil, List.length_replicate] at *
            omega
          · refine Routine.Runs.popLoop_true_continue (s := store (encode (.and a b :: p)) v [] [])
              (tail := (unary a ++ unary b) ++ encode p) .stream (fun _ ↦ true) unaryGate.body binaryGate.body
              rfl rfl ?_ hh
            rw [update_stream]
            exact binaryGate_runs a b (encode p) v ha hb
        · simp [run, Instruction.value, List.getElem?_eq_getElem ha,
            List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ b)] at hu
      · simp [run, Instruction.value, List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ a)] at hu

end RAMTape.AdviceInterpreter

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CertificateReduction.lean
section

/-!
# Reduction of the bounded certificate matrix to prime characteristic

Section 8.2 of *VP and VNP differ over every field* uses an integer matrix of
coefficient rows and the target row for the constant polynomial one. When the
target raises the rational rank, every prime avoiding a fixed nonzero maximal
minor of the augmented matrix preserves nonmembership in the row span.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open Set VPVNP.Crossing VPVNP.RankQuery

variable {n m q : ℕ}

private theorem exists_nonzero_minor {K : Type*} [Field K] (M : Matrix (Fin n) (Fin m) K) :
    ∃ I J, compound M.rank M I J ≠ 0 := by
  obtain ⟨I, hI, _⟩ := exists_isolatedBasis K M.row M.rank_eq_finrank_span_row
  obtain ⟨J, hJ, _⟩ := exists_isolatedBasis K M.col M.rank_eq_finrank_span_cols
  exact ⟨I, J, (compound_ne_zero_iff M rfl I J).mpr ⟨hI, hJ⟩⟩

/-- An integer coefficient matrix over a specified ring. -/
abbrev castMatrix (R : Type*) [CommRing R] (M : Matrix (Fin n) (Fin m) ℤ) :=
  M.map (Int.castRingHom R)

/-- Add the target coefficient row to the matrix of candidate certificates. -/
def augment {R : Type*} (M : Matrix (Fin n) (Fin m) R) (v : Fin m → R) :
    Matrix (Fin (n + 1)) (Fin m) R := Fin.cons v M

theorem cast_compound (R : Type*) [CommRing R] (M : Matrix (Fin n) (Fin m) ℤ)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) :
    compound q (castMatrix R M) I J = (compound q M I J : ℤ) := by
  exact ((Int.castRingHom R).map_det _).symm

private theorem order_le_rank_of_minor {K : Type*} [Field K] (M : Matrix (Fin n) (Fin m) K)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) (h : compound q M I J ≠ 0) :
    q ≤ M.rank := le_of_not_gt (fun hlt => h (compound_eq_zero_of_rank_lt M hlt I J))

/-- Reduction of an integer matrix modulo a prime cannot increase its rational rank. -/
theorem rank_mod_le_rat (M : Matrix (Fin n) (Fin m) ℤ) (p : ℕ) [Fact p.Prime] :
    (castMatrix (ZMod p) M).rank ≤ (castMatrix ℚ M).rank := by
  by_contra! hlt
  obtain ⟨I, J, hIJ⟩ := exists_nonzero_minor (castMatrix (ZMod p) M)
  have hz := compound_eq_zero_of_rank_lt (castMatrix ℚ M) hlt I J
  rw [cast_compound] at hz hIJ
  have hint : compound _ M I J = 0 := by exact_mod_cast hz
  exact hIJ (by rw [hint, Int.cast_zero])

private theorem cast_augment (R : Type*) [CommRing R] (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ) :
    castMatrix R (augment M v) = augment (castMatrix R M) (fun j => (v j : R)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- A target is outside the row span precisely when adding it raises rank. -/
theorem rank_lt_augment_iff {K : Type*} [Field K] (M : Matrix (Fin n) (Fin m) K)
    (v : Fin m → K) :
    M.rank < (augment M v).rank ↔ v ∉ Submodule.span K (range M.row) := by
  have hr : range (augment M v).row = insert v (range M.row) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact Fin.cases (.inl rfl) (fun k => .inr ⟨k, rfl⟩) i
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hr]
  constructor
  · intro hlt hv
    rw [Submodule.span_insert_eq_span hv] at hlt
    exact hlt.false
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (subset_insert _ _)) (fun he => hv ?_)
    rw [he]
    exact Submodule.subset_span (mem_insert _ _)

/-- The explicit good-prime test. A nonvanishing augmented minor whose order
exceeds the original rational rank obstructs row-span membership modulo `p`. -/
theorem notMem_rowSpan_of_not_dvd_minor (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ)
    (hq : (castMatrix ℚ M).rank < q) (I : powersetCard (Fin (n + 1)) q)
    (J : powersetCard (Fin m) q) (p : ℕ) [Fact p.Prime]
    (hp : ¬ (p : ℤ) ∣ compound q (augment M v) I J) :
    (fun j => (v j : ZMod p)) ∉ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  intro hmem
  have hn : compound q (castMatrix (ZMod p) (augment M v)) I J ≠ 0 := by
    rw [cast_compound]
    exact fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hle := order_le_rank_of_minor _ I J hn
  rw [cast_augment] at hle
  exact (rank_lt_augment_iff _ _).mp (((rank_mod_le_rat M p).trans_lt hq).trans_le hle) hmem

/-- The permutation expansion bounds an integer minor of order `q` by
`q! * L^q` when all entries have absolute value at most `L`. -/
theorem natAbs_compound_le (M : Matrix (Fin n) (Fin m) ℤ) (L : ℕ)
    (hL : ∀ i j, (M i j).natAbs ≤ L) (I : powersetCard (Fin n) q)
    (J : powersetCard (Fin m) q) :
    (compound q M I J).natAbs ≤ q.factorial * L ^ q := by
  let N := M.submatrix (powersetCard.ofFinEmbEquiv.symm I) (powersetCard.ofFinEmbEquiv.symm J)
  have hn (i j : Fin q) : AbsoluteValue.abs (N i j) ≤ (L : ℤ) := by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]
    exact_mod_cast hL _ _
  have h := Matrix.det_le hn
  simp only [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at h
  change N.det.natAbs ≤ q.factorial * L ^ q
  exact_mod_cast h

/-- With at most `2^a` columns and entries bounded by `2^b`, a prime of at
most `2 * (a + clog 2 (a+b+2)) + 2` bits preserves the obstruction.
No restriction on the number of rows is needed. -/
theorem exists_bounded_good_prime (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ)
    (a b : ℕ) (hm : m ≤ 2 ^ a) (hentry : ∀ i j, (augment M v i j).natAbs ≤ 2 ^ b)
    (h : (castMatrix ℚ M).rank < (castMatrix ℚ (augment M v)).rank) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2 * (a + Nat.clog 2 (a + b + 2)) + 1) ∧
      (fun j => (v j : ZMod p)) ∉ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let q := (castMatrix ℚ (augment M v)).rank
  have hq : q ≤ 2 ^ a := (by simpa [q] using (castMatrix ℚ (augment M v)).rank_le_card_width :
    q ≤ m).trans hm
  obtain ⟨I, J, hn⟩ := exists_nonzero_minor (castMatrix ℚ (augment M v))
  let D := compound q (augment M v) I J
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [cast_compound]
    change (D : ℚ) = 0
    rw [hz, Int.cast_zero]
  have hsize : D.natAbs ≤ 2 ^ ((a + b) * q) := calc
    D.natAbs ≤ q.factorial * (2 ^ b) ^ q := natAbs_compound_le _ _ hentry I J
    _ ≤ (2 ^ a) ^ q * (2 ^ b) ^ q := Nat.mul_le_mul_right _
      (q.factorial_le_pow.trans (Nat.pow_le_pow_left hq q))
    _ = 2 ^ ((a + b) * q) := by rw [← mul_pow, ← pow_add, pow_mul]
  obtain ⟨p, prime, hp, hndvd⟩ := exists_small_prime_not_dvd_int hD hsize
  let : Fact p.Prime := ⟨prime⟩
  refine ⟨p, prime, hp.trans ?_, notMem_rowSpan_of_not_dvd_minor M v h I J p hndvd⟩
  have hbase : (a + b) * q + 2 ≤ 2 ^ (a + Nat.clog 2 (a + b + 2)) := calc
    (a + b) * q + 2 ≤ (a + b) * 2 ^ a + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) 2
    _ ≤ (a + b + 2) * 2 ^ a := by
      rw [Nat.add_mul (a + b) 2]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 2 (by positivity)) _
    _ ≤ 2 ^ Nat.clog 2 (a + b + 2) * 2 ^ a :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]
  calc
    2 * ((a + b) * q + 2) ^ 2 ≤ 2 * (2 ^ (a + Nat.clog 2 (a + b + 2))) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase 2)
    _ = _ := by rw [← pow_mul, Nat.mul_comm (a + _), pow_succ, Nat.mul_comm]

/-- Every rational rank-raising target remains outside the certificate row span
in some prime characteristic. -/
theorem exists_good_prime (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ)
    (h : (castMatrix ℚ M).rank < (castMatrix ℚ (augment M v)).rank) :
    ∃ p : ℕ, p.Prime ∧ (fun j => (v j : ZMod p)) ∉
      Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let b := Finset.univ.sup (fun ij : Fin (n + 1) × Fin m => (augment M v ij.1 ij.2).natAbs)
  have hb (i : Fin (n + 1)) (j : Fin m) : (augment M v i j).natAbs ≤ 2 ^ b :=
    (Finset.le_sup (f := fun ij : Fin (n + 1) × Fin m => (augment M v ij.1 ij.2).natAbs)
      (Finset.mem_univ (i, j))).trans Nat.lt_two_pow_self.le
  obtain ⟨p, hp, _, hspan⟩ := exists_bounded_good_prime M v m b Nat.lt_two_pow_self.le hb h
  exact ⟨p, hp, hspan⟩

private theorem row_mem_reindex_iff {K : Type*} [CommRing K] {I J I' J' : Type*}
    (M : Matrix I J K) (v : J → K) (rows : I' ≃ I) (cols : J' ≃ J) :
    v ∘ cols ∈ Submodule.span K (range (M.submatrix rows cols).row) ↔
      v ∈ Submodule.span K (range M.row) := by
  let e := LinearEquiv.funCongrLeft K K cols
  change e v ∈ Submodule.span K (range ((e ∘ M.row) ∘ rows)) ↔ _
  rw [rows.surjective.range_comp, range_comp]
  change e v ∈ Submodule.span K (e.toLinearMap '' range M.row) ↔ _
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨w, hw, he⟩
    exact e.injective he ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

/-- The bounded good-prime criterion on arbitrary finite index types, with the
rational hypothesis expressed directly as nonmembership in the row span. -/
theorem exists_bounded_good_prime_of_notMem {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℤ) (v : J → ℤ) (a b : ℕ) (hJ : Fintype.card J ≤ 2 ^ a)
    (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b) (hv : ∀ j, (v j).natAbs ≤ 2 ^ b)
    (h : (fun j => (v j : ℚ)) ∉ Submodule.span ℚ (range (M.map (Int.castRingHom ℚ)).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2 * (a + Nat.clog 2 (a + b + 2)) + 1) ∧
      (fun j => (v j : ZMod p)) ∉
        Submodule.span (ZMod p) (range (M.map (Int.castRingHom (ZMod p))).row) := by
  classical
  let rows := (Fintype.equivFin I).symm
  let cols := (Fintype.equivFin J).symm
  let N := M.submatrix rows cols
  let w := v ∘ cols
  have h' : (castMatrix ℚ N).rank < (castMatrix ℚ (augment N w)).rank := by
    rw [cast_augment, rank_lt_augment_iff]
    exact fun hmem => h ((row_mem_reindex_iff (M.map (Int.castRingHom ℚ)) (fun j => (v j : ℚ)) rows cols).mp hmem)
  have hentry (i) (j) : (augment N w i j).natAbs ≤ 2 ^ b :=
    Fin.cases (hv _) (fun k => hM (rows k) (cols j)) i
  obtain ⟨p, hp, hsize, hspan⟩ := exists_bounded_good_prime N w a b hJ hentry h'
  exact ⟨p, hp, hsize, fun hm => hspan ((row_mem_reindex_iff (M.map (Int.castRingHom (ZMod p))) (fun j => (v j : ZMod p)) rows cols).mpr hm)⟩

end CertificateReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MacaulayReduction.lean
section

/-!
# Prime-characteristic descent of the label equations

Section 8.2 applies prime reduction to the Macaulay matrix of all monomial
multiples of the integer equations. A characteristic-zero solution excludes the
row of one from its rational row space. The finite matrix argument supplies a
prime of controlled bit length with the same exclusion. Given the uniform
effective weak Nullstellensatz multiplier bound, the reduced equations then
have a common zero over the algebraic closure of that prime field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open MvPolynomial RadicalCertificate

variable {t : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Base change commutes with the entire bounded Macaulay matrix. -/
theorem macaulayMatrix_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (F : ι → MvPolynomial (Fin t) R) (H D : ℕ) :
    macaulayMatrix (fun i => map φ (F i)) H D = (macaulayMatrix F H D).map φ := by
  ext ⟨i, a⟩ j
  change (monomial a.val 1 * map φ (F i)).coeff j.val = φ ((monomial a.val 1 * F i).coeff j.val)
  rw [← coeff_map, map_mul, map_monomial, φ.map_one]

private theorem coefficientRow_one_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (D : ℕ) : (fun j : BoundedMonomial t D =>
      φ ((coefficientRow D (1 : MvPolynomial (Fin t) R)) j)) =
      coefficientRow D (1 : MvPolynomial (Fin t) S) := by
  funext j
  change φ ((1 : MvPolynomial (Fin t) R).coeff j.val) = _
  rw [← coeff_map, map_one]
  rfl

private theorem totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial (Fin t) R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset φ f)

/-- At the selected prime the constant polynomial one has no certificate with
multiplier degree at most `H`. This matrix statement needs no effective
Nullstellensatz hypothesis. -/
theorem exists_prime_one_notMem {K : Type*} [Field K] [CharZero K]
    (F : ι → MvPolynomial (Fin t) ℤ) (H d b : ℕ)
    (hdeg : ∀ i, (F i).totalDegree ≤ d) (hcoeff : ∀ i a, ((F i).coeff a).natAbs ≤ 2 ^ b)
    (x : Fin t → K) (hx : ∀ i, eval₂ (Int.castRingHom K) x (F i) = 0) :
    let a := Nat.clog 2 (H + d + 1) * t
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2 * (a + Nat.clog 2 (a + b + 2)) + 1) ∧
      coefficientRow (H + d) (1 : MvPolynomial (Fin t) (ZMod p)) ∉
        Submodule.span (ZMod p) (Set.range (macaulayMatrix
          (fun i => map (Int.castRingHom (ZMod p)) (F i)) H (H + d)).row) := by
  let D := H + d
  let a := Nat.clog 2 (D + 1) * t
  let M := macaulayMatrix F H D
  let v := coefficientRow D (1 : MvPolynomial (Fin t) ℤ)
  have hQ : (fun j => (v j : ℚ)) ∉ Submodule.span ℚ (Set.range (M.map (Int.castRingHom ℚ)).row) := by
    intro hmem
    change (fun j => Int.castRingHom ℚ ((coefficientRow D (1 : MvPolynomial (Fin t) ℤ)) j))
      ∈ Submodule.span ℚ (Set.range ((macaulayMatrix F H D).map (Int.castRingHom ℚ)).row) at hmem
    rw [coefficientRow_one_map, ← macaulayMatrix_map] at hmem
    have hx' (i : ι) : aeval x (map (Int.castRingHom ℚ) (F i)) = 0 := by
      rw [aeval_def, eval₂_map]
      exact (Subsingleton.elim ((algebraMap ℚ K).comp (Int.castRingHom ℚ)) (Int.castRingHom K)) ▸ hx i
    have hzero := aeval_eq_zero_of_row_mem (fun i => map (Int.castRingHom ℚ) (F i))
      (fun i => (totalDegree_map_le _ _).trans (hdeg i)) 1 (by simp) hmem x hx'
    simp at hzero
  have hcard : Fintype.card (BoundedMonomial t D) ≤ 2 ^ a := calc
    _ ≤ (D + 1) ^ t := card_boundedMonomial_le t D
    _ ≤ (2 ^ Nat.clog 2 (D + 1)) ^ t := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := (pow_mul _ _ _).symm
  obtain ⟨p, hp, hsize, hmem⟩ := exists_bounded_good_prime_of_notMem M v a b hcard
    (macaulayMatrix_natAbs_le F hcoeff) (fun j => (coefficientRow_one_natAbs_le j).trans Nat.one_le_two_pow) hQ
  refine ⟨p, hp, hsize, ?_⟩
  change (fun j => Int.castRingHom (ZMod p) ((coefficientRow D (1 : MvPolynomial (Fin t) ℤ)) j))
    ∉ Submodule.span (ZMod p) (Set.range ((macaulayMatrix F H D).map (Int.castRingHom (ZMod p))).row) at hmem
  rwa [coefficientRow_one_map, ← macaulayMatrix_map] at hmem

/-- A uniform weak certificate degree bound turns a failed Macaulay row test
over the base field into a common zero in the extension where the bound holds. -/
theorem commonZero_of_one_notMem {K E : Type*} [Field K] [Field E] [Algebra K E]
    (F : ι → MvPolynomial (Fin t) K) (H d : ℕ) (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hmem : coefficientRow (H + d) (1 : MvPolynomial (Fin t) K) ∉
      Submodule.span K (Set.range (macaulayMatrix F H (H + d)).row))
    (bound : WeakCertificateBound E ι t d H) : ∃ x : Fin t → E, ∀ i, aeval x (F i) = 0 := by
  by_contra hno
  let φ := algebraMap K E
  let G (i : ι) := map φ (F i)
  have hn : ¬ ∃ x : Fin t → E, ∀ i, eval x (G i) = 0 := by
    simpa only [G, eval_map, φ, aeval_def] using hno
  obtain ⟨A, hA, he⟩ := bound G (fun i => (totalDegree_map_le φ _).trans (hdeg i)) hn
  have hrow := coefficientRow_sum_mul_mem G A (H + d) hA
  rw [he, macaulayMatrix_map φ F, ← coefficientRow_one_map φ (H + d)] at hrow
  exact hmem (rowSpan_descent _ _ hrow)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

/-- The characteristic-zero case of the choice-of-characteristic step in
Theorem 8.1, conditional on the stated effective weak Nullstellensatz bound. -/
theorem exists_prime_solution_of_weakCertificateBound {K : Type*} [Field K] [CharZero K]
    (F : ι → MvPolynomial (Fin t) ℤ) (H d b : ℕ)
    (hdeg : ∀ i, (F i).totalDegree ≤ d) (hcoeff : ∀ i a, ((F i).coeff a).natAbs ≤ 2 ^ b)
    (x : Fin t → K) (hx : ∀ i, eval₂ (Int.castRingHom K) x (F i) = 0)
    (bound : ∀ p : Nat.Primes, WeakCertificateBound (AlgebraicClosure (ZMod p.val)) ι t d H) :
    let a := Nat.clog 2 (H + d + 1) * t
    ∃ p : Nat.Primes, p.val ≤ 2 ^ (2 * (a + Nat.clog 2 (a + b + 2)) + 1) ∧
      ∃ y : Fin t → AlgebraicClosure (ZMod p.val), ∀ i,
        eval₂ (Int.castRingHom (AlgebraicClosure (ZMod p.val))) y (F i) = 0 := by
  obtain ⟨p, hp, hsize, hmem⟩ := exists_prime_one_notMem F H d b hdeg hcoeff x hx
  let p' : Nat.Primes := ⟨p, hp⟩
  let : Fact p.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod p)
  obtain ⟨y, hy⟩ := commonZero_of_one_notMem (fun i => map (Int.castRingHom (ZMod p)) (F i))
    H d (fun i => (totalDegree_map_le _ _).trans (hdeg i)) hmem (bound p')
  refine ⟨p', hsize, y, fun i => ?_⟩
  have hi := hy i
  rw [aeval_def, eval₂_map] at hi
  exact (Subsingleton.elim ((algebraMap (ZMod p) E).comp (Int.castRingHom (ZMod p))) (Int.castRingHom E)) ▸ hi

end CertificateReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SliceGeometryProjection.lean
section

/-!
# Coordinate projections through a Macaulay matrix pencil

Adjoin the equation `X_i - c = 0` to a finite polynomial system, first with
an indeterminate in place of `c`. The resulting Macaulay matrix has entries
of degree at most one in the parameter. Under the uniform weak Nullstellensatz
bound, the coordinate image of the common zero set consists precisely of the
parameters where adjoining the coefficient row of one increases rank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open MvPolynomial RadicalCertificate
open scoped Polynomial

variable {ι : Type*} {t : ℕ}

/-- Adjoin the equation fixing the selected coordinate to the parameter. -/
noncomputable def coordinateEquations {R : Type*} [CommRing R]
    (F : ι → MvPolynomial (Fin t) R) (i : Fin t) (c : R) :
    Option ι → MvPolynomial (Fin t) R :=
  Option.elim' (X i - C c) F

variable {E : Type*} [Field E]

/-- The Macaulay matrix over the univariate parameter ring. -/
noncomputable def coordinatePencil (F : ι → MvPolynomial (Fin t) E) (i : Fin t) (H D : ℕ) :
    Matrix (Option ι × BoundedMonomial t H) (BoundedMonomial t D) E[X] :=
  macaulayMatrix (coordinateEquations (fun j => map Polynomial.C (F j)) i Polynomial.X) H D

/-- Augment the matrix pencil by the constant coefficient row of one. -/
noncomputable def augmentedCoordinatePencil (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) :
    Matrix (Option (Option ι × BoundedMonomial t H)) (BoundedMonomial t D) E[X] :=
  Option.elim' (fun j => Polynomial.C (coefficientRow D (1 : MvPolynomial (Fin t) E) j))
    (coordinatePencil F i H D)

/-- Specialization at `c` gives exactly the bounded coefficient matrix of the
original equations and the fiber equation `X_i - c`. -/
theorem coordinatePencil_eval (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) (c : E) :
    (coordinatePencil F i H D).map (Polynomial.eval c) =
      macaulayMatrix (coordinateEquations F i c) H D := by
  let φ := Polynomial.evalRingHom c
  change (macaulayMatrix _ H D).map φ = _
  rw [← CertificateReduction.macaulayMatrix_map]
  congr 1
  funext j
  cases j with
  | none => simp [coordinateEquations, φ]
  | some j =>
    change map φ (map Polynomial.C (F j)) = F j
    rw [map_map, show φ.comp Polynomial.C = RingHom.id E from by ext; simp [φ], map_id]

/-- The indeterminate enters the coordinate fiber equation linearly. -/
theorem coordinatePencil_degree_le (F : ι → MvPolynomial (Fin t) E) (i : Fin t) (H D : ℕ)
    (r : Option ι × BoundedMonomial t H) (j : BoundedMonomial t D) :
    (coordinatePencil F i H D r j).natDegree ≤ 1 := by
  classical
  rw [coordinatePencil, macaulayMatrix_apply]
  split_ifs with h
  · rcases r with ⟨(_ | a), b⟩
    · change ((X i - C (Polynomial.X : E[X])).coeff _).natDegree ≤ 1
      rw [coeff_sub, coeff_X, coeff_C]
      apply (Polynomial.natDegree_sub_le ..).trans (max_le _ _)
      · split_ifs <;> simp
      · split_ifs <;> simp
    · change ((map Polynomial.C (F a)).coeff _).natDegree ≤ 1
      rw [coeff_map]
      simp
  · simp

theorem augmentedCoordinatePencil_degree_le (F : ι → MvPolynomial (Fin t) E) (i : Fin t)
    (H D : ℕ) (r : Option (Option ι × BoundedMonomial t H)) (j : BoundedMonomial t D) :
    (augmentedCoordinatePencil F i H D r j).natDegree ≤ 1 := by
  cases r with
  | none =>
    change (Polynomial.C _).natDegree ≤ 1
    simp
  | some r => exact coordinatePencil_degree_le F i H D r j

private theorem coordinateEquations_degree_le (F : ι → MvPolynomial (Fin t) E)
    {d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d) (i : Fin t) (c : E)
    (a : Option ι) : (coordinateEquations F i c a).totalDegree ≤ d := by
  cases a with
  | some a => exact hF a
  | none =>
    apply (mem_restrictTotalDegree ..).mp
    apply Submodule.sub_mem
    · exact (mem_restrictTotalDegree ..).mpr (by simpa using hd)
    · exact (mem_restrictTotalDegree ..).mpr (by simp)

/-- The coordinate image is detected by failure of the bounded certificate
row test. The forward direction holds for any multiplier bound. -/
theorem coordinateImage_iff_row_notMem [Fintype ι] (F : ι → MvPolynomial (Fin t) E)
    (i : Fin t) (c : E) {H d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option ι) t d H) :
    (∃ x : Fin t → E, (∀ a, eval x (F a) = 0) ∧ x i = c) ↔
      coefficientRow (H + d) (1 : MvPolynomial (Fin t) E) ∉ Submodule.span E
        (Set.range ((coordinatePencil F i H (H + d)).map (Polynomial.eval c)).row) := by
  rw [coordinatePencil_eval]
  let G := coordinateEquations F i c
  have hdeg := coordinateEquations_degree_le F hF hd i c
  constructor
  · rintro ⟨x, hx, hxi⟩ hmem
    have hz (a : Option ι) : aeval x (G a) = 0 := by
      cases a with
      | some a => simpa [G, coordinateEquations] using hx a
      | none => simp [G, coordinateEquations, hxi]
    have h := aeval_eq_zero_of_row_mem G hdeg 1 (by simp) hmem x hz
    simp at h
  · intro hmem
    obtain ⟨x, hx⟩ := CertificateReduction.commonZero_of_one_notMem G H d hdeg hmem bound
    exact ⟨x, fun a => by simpa [G, coordinateEquations] using hx (some a),
      by simpa [G, coordinateEquations, sub_eq_zero] using hx none⟩

/-- Appending the coefficient row of one turns the fiber test into a strict
inequality between the ranks of the two specialized matrix pencils. -/
theorem coordinateImage_iff_rank_lt [Fintype ι] (F : ι → MvPolynomial (Fin t) E)
    (i : Fin t) (c : E) {H d : ℕ} (hF : ∀ a, (F a).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option ι) t d H) :
    (∃ x : Fin t → E, (∀ a, eval x (F a) = 0) ∧ x i = c) ↔
      ((coordinatePencil F i H (H + d)).map (Polynomial.eval c)).rank <
        ((augmentedCoordinatePencil F i H (H + d)).map (Polynomial.eval c)).rank := by
  let M := (coordinatePencil F i H (H + d)).map (Polynomial.eval c)
  let N := (augmentedCoordinatePencil F i H (H + d)).map (Polynomial.eval c)
  let v := coefficientRow (H + d) (1 : MvPolynomial (Fin t) E)
  have hrows : Set.range N.row = insert v (Set.range M.row) := by
    have hn : N.row none = v := by
      ext j
      exact Polynomial.eval_C
    ext w
    constructor
    · rintro ⟨(_ | r), rfl⟩
      · exact Or.inl hn
      · exact Or.inr ⟨r, rfl⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact ⟨none, hn⟩
      · exact ⟨some r, rfl⟩
  rw [coordinateImage_iff_row_notMem F i c hF hd bound]
  change v ∉ Submodule.span E (Set.range M.row) ↔ M.rank < N.rank
  rw [M.rank_eq_finrank_span_row, N.rank_eq_finrank_span_row, hrows]
  constructor
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) (fun he => hv ?_)
    rw [he]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · intro hlt hv
    rw [Submodule.span_insert_eq_span hv] at hlt
    exact hlt.false

variable {K : Type*} [Field K] [Algebra K E]

/-- Present the partially pinned set using the original equations and one
potential linear equation per variable. An unused pin contributes zero. -/
noncomputable def pinnedEquations (F : ι → MvPolynomial (Fin t) K) (s : Finset (Fin t))
    (a : Fin t → K) : ι ⊕ Fin t → MvPolynomial (Fin t) K :=
  Sum.elim F fun j => if j ∈ s then X j - C (a j) else 0

/-- Extend the system of partial pins to the geometric field. -/
noncomputable def geometricPinnedEquations (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) : ι ⊕ Fin t → MvPolynomial (Fin t) E :=
  fun j => map (algebraMap K E) (pinnedEquations F s a j)

theorem geometricPinnedEquations_degree_le (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) {d : ℕ}
    (hF : ∀ j, (F j).totalDegree ≤ d) (hd : 1 ≤ d) (j : ι ⊕ Fin t) :
    (geometricPinnedEquations (E := E) F s a j).totalDegree ≤ d := by
  refine (Finset.sup_mono (support_map_subset (algebraMap K E) (pinnedEquations F s a j))).trans ?_
  change (pinnedEquations F s a j).totalDegree ≤ d
  cases j with
  | inl j => exact hF j
  | inr j =>
    by_cases hj : j ∈ s
    · simpa only [pinnedEquations, Sum.elim_inr, ite_eq_left hj, coordinateEquations, Option.elim'_none] using
        coordinateEquations_degree_le F hF hd j (a j) none
    · simp [pinnedEquations, hj]

/-- The fixed-size pinned equation list cuts out precisely the partially pinned
geometric point set. -/
theorem mem_pinnedPoints_iff (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) (x : Fin t → E) :
    x ∈ pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s a ↔
      ∀ j, eval x (geometricPinnedEquations F s a j) = 0 := by
  have he (j : ι ⊕ Fin t) :
      eval x (geometricPinnedEquations F s a j) = aeval x (pinnedEquations F s a j) := by
    rw [geometricPinnedEquations, eval_map, aeval_def]
  simp_rw [he]
  constructor
  · rintro ⟨hF, hs⟩ (j | j)
    · exact hF j
    · by_cases hj : j ∈ s
      · simp [pinnedEquations, hj, hs j hj]
      · simp [pinnedEquations, hj]
  · intro h
    refine ⟨fun j => h (.inl j), fun j hj => ?_⟩
    simpa [pinnedEquations, hj, sub_eq_zero] using h (.inr j)

/-- Rank criterion for each coordinate of each partial pin, with the same
certificate bound and index types at every stage of the slicing procedure. -/
theorem mem_pinnedCoordinateImage_iff_rank_lt [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    (s : Finset (Fin t)) (a : Fin t → K) (i : Fin t) (c : E) {H d : ℕ}
    (hF : ∀ j, (F j).totalDegree ≤ d) (hd : 1 ≤ d)
    (bound : WeakCertificateBound E (Option (ι ⊕ Fin t)) t d H) :
    let G := geometricPinnedEquations (E := E) F s a
    c ∈ coordinateImage (pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s a) i ↔
      ((coordinatePencil G i H (H + d)).map (Polynomial.eval c)).rank <
        ((augmentedCoordinatePencil G i H (H + d)).map (Polynomial.eval c)).rank := by
  dsimp only
  rw [← coordinateImage_iff_rank_lt _ i c (geometricPinnedEquations_degree_le F s a hF hd) hd bound]
  change (∃ x, x ∈ pinnedPoints _ s a ∧ x i = c) ↔ _
  simp_rw [mem_pinnedPoints_iff]

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SliceGeometry.lean
section

/-!
# A nonempty finite geometric slice with short affine cuts

Section 8.2 needs a finite geometric slice whose cardinality and base-field
cardinality have polynomial bit length. The construction here uses the same
effective weak Nullstellensatz bound `H` needed for characteristic descent.
A one-parameter Macaulay matrix detects each coordinate image. Outside the
exceptional roots of two minors its rank comparison is constant. Coordinate
pins consequently suffice to produce a finite slice.

The resulting point bound is `(2 * (H + d + 1)^t)^t`. Section 8.2's
projective Bézout argument gives the sharper bound `d^(t+1)`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open MvPolynomial RadicalCertificate

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
variable {ι : Type*} [Fintype ι] {t : ℕ}

/-- A monotone upper bound on the exceptional scalar count, independent of
the pins already chosen. -/
def projectionBound (t H d : ℕ) := 2 * (H + d + 1) ^ t

/-- The resulting point-count bound has at most `(tL+1)t+1` binary digits if
`H+d+1 ≤ 2^L`. -/
theorem projectionBound_pow_le {H d L : ℕ} (hL : H + d + 1 ≤ 2 ^ L) :
    projectionBound t H d ^ t ≤ 2 ^ ((L * t + 1) * t) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  dsimp [projectionBound]
  rw [pow_succ, pow_mul, Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL t)

/-- The ideal of the original system and the selected affine coordinate equations. -/
noncomputable def pinnedIdeal (F : ι → MvPolynomial (Fin t) K) (s : Finset (Fin t))
    (a : Fin t → K) : Ideal (MvPolynomial (Fin t) K) :=
  Ideal.span (Set.range (pinnedEquations F s a))

omit [Fintype K] [Fintype ι] in
theorem zeroLocus_pinnedIdeal (F : ι → MvPolynomial (Fin t) K) (s : Finset (Fin t))
    (a : Fin t → K) : zeroLocus E (pinnedIdeal F s a) =
      pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s a := by
  ext x
  rw [pinnedIdeal, zeroLocus_span, mem_pinnedPoints_iff]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, geometricPinnedEquations, eval_map, aeval_def]

/-- A coordinate pinning with at most `t` base-field coefficients gives a
nonempty finite geometric zero set of explicitly bounded cardinality. -/
theorem exists_finite_coordinate_slice (F : ι → MvPolynomial (Fin t) K) {H d : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ d) (hd : 1 ≤ d)
    (hK : projectionBound t H d < Fintype.card K)
    (hsol : ∃ x : Fin t → E, ∀ i, aeval x (F i) = 0)
    (bound : WeakCertificateBound E (Option (ι ⊕ Fin t)) t d H) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let V := zeroLocus E (pinnedIdeal F s a)
      V.Nonempty ∧ V.Finite ∧ V.ncard ≤ projectionBound t H d ^ t := by
  let B := projectionBound t H d
  let W := {y : Fin t → E | ∀ j, aeval y (F j) = 0}
  have hbound : 2 * Fintype.card (BoundedMonomial t (H + d)) ≤ B :=
    Nat.mul_le_mul_left _ (card_boundedMonomial_le t (H + d))
  have hproj (s : Finset (Fin t)) (a : Fin t → K) (i : Fin t) :
      boundedOrCobounded (coordinateImage (pinnedPoints W s a) i) B := by
    let G := geometricPinnedEquations (E := E) F s a
    let M := coordinatePencil G i H (H + d)
    let N := augmentedCoordinatePencil G i H (H + d)
    have he : coordinateImage (pinnedPoints W s a) i =
        {c | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} :=
      Set.ext (fun c => mem_pinnedCoordinateImage_iff_rank_lt F s a i c hF hd bound)
    rw [he]
    have h := boundedOrCobounded_rank_lt M N (coordinatePencil_degree_le G i H (H + d))
      (augmentedCoordinatePencil_degree_le G i H (H + d))
    exact h.imp (fun ⟨hf, hc⟩ => ⟨hf, hc.trans hbound⟩) (fun ⟨hf, hc⟩ => ⟨hf, hc.trans hbound⟩)
  obtain ⟨s, a, hn, hf, hc⟩ := exists_finite_pinned_slice W hsol B
    (by dsimp [B, projectionBound]; positivity) hK hproj
  exact ⟨s, a, by simpa only [zeroLocus_pinnedIdeal] using And.intro hn (And.intro hf hc)⟩

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/Barycenter.lean
section

/-!
# Barycenters in the spectral wire geometry

Section 5.3 of *VP and VNP differ over every field* smooths a configuration by
taking barycenters along the rows of a stochastic matrix. In a complete space
satisfying the CAT(0) inequality (4.2), every finite probability distribution
admits a barycenter with the squared-distance variance bound used in that step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

open Filter Topology

/-- The squared-distance form (4.2) of the CAT(0) geodesic inequality. The
point at fraction `t` along `xy` satisfies the bound for every test point. -/
def HasCATZeroSegments (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ w : X, ∀ z : X,
    dist z w ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- The mean squared distance to a finite distribution of points. -/
noncomputable def weightedSquaredDistance (mass : ι → ℝ) (points : ι → X) (z : X) : ℝ :=
  ∑ i, mass i * dist (points i) z ^ 2

private theorem energy_segment (h : HasCATZeroSegments X) (mass : ι → ℝ)
    (points : ι → X) (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1)
    (x y : X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ w : X, weightedSquaredDistance mass points w ≤
      (1 - t) * weightedSquaredDistance mass points x +
        t * weightedSquaredDistance mass points y - t * (1 - t) * dist x y ^ 2 := by
  obtain ⟨w, hw⟩ := h x y t ht ht'
  refine ⟨w, ?_⟩
  calc
    _ ≤ ∑ i, ((1 - t) * (mass i * dist (points i) x ^ 2) +
        t * (mass i * dist (points i) y ^ 2) - mass i * (t * (1 - t) * dist x y ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      convert mul_le_mul_of_nonneg_left (hw (points i)) (hpos i) using 1
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
      rfl

/-- Existence and the variance inequality from Section 5.3. At every test
point the energy exceeds its minimum by at least the squared displacement. -/
theorem exists_barycenter_variance [CompleteSpace X] [Nonempty X] (h : HasCATZeroSegments X)
    (mass : ι → ℝ) (points : ι → X) (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1) :
    ∃ b : X, ∀ z : X, weightedSquaredDistance mass points b + dist b z ^ 2 ≤
      weightedSquaredDistance mass points z := by
  let E := weightedSquaredDistance mass points
  have hE : Continuous E := by unfold E weightedSquaredDistance; fun_prop
  let m := sInf (Set.range E)
  have hbdd : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hpos i) (sq_nonneg _))
  have hlow (z : X) : m ≤ E z := csInf_le hbdd ⟨z, rfl⟩
  obtain ⟨a, _, ha, ha'⟩ := exists_seq_tendsto_sInf (Set.range_nonempty E) hbdd
  choose u hu using ha'
  have hcauchy : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hnear : ∀ᶠ n in atTop, a n < m + ε ^ 2 / 4 :=
      ha.eventually_lt_const (by change m < m + ε ^ 2 / 4; linarith [sq_pos_of_pos hε])
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨w, hw⟩ := energy_segment h mass points hpos hsum (u i) (u j) (1 / 2)
      (by norm_num) (by norm_num)
    change E w ≤ _ * E (u i) + _ * E (u j) - _ at hw
    rw [hu i, hu j] at hw
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    linarith only [hw, hlow w, hN i hi, hN j hj]
  obtain ⟨b, hub⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huE : E ∘ u = a := funext hu
  have hb : E b = m := tendsto_nhds_unique (hE.continuousAt.tendsto.comp hub)
    (show Tendsto (E ∘ u) atTop (𝓝 m) by rw [huE]; exact ha)
  refine ⟨b, fun z => ?_⟩
  change E b + dist b z ^ 2 ≤ E z
  by_contra! hgap
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_lt (sub_pos.mpr hgap) (dist b z ^ 2)
  let t := min δ 1
  have ht : 0 < t := lt_min hδ zero_lt_one
  have hsmall : dist b z ^ 2 * t < E b + dist b z ^ 2 - E z :=
    (mul_le_mul_of_nonneg_left (min_le_left δ 1) (sq_nonneg _)).trans_lt hδ'
  obtain ⟨w, hw⟩ := energy_segment h mass points hpos hsum b z t ht.le (min_le_right _ _)
  change E w ≤ _ * E b + _ * E z - _ at hw
  have hneg : E z - E b - (1 - t) * dist b z ^ 2 < 0 := by linarith only [hsmall]
  have hbw : E b ≤ E w := hb.trans_le (hlow w)
  nlinarith only [mul_neg_of_pos_of_neg ht hneg, hw, hbw]

/-- In a metric space the barycenter satisfying the variance bound is unique. -/
theorem existsUnique_barycenter_variance {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] (h : HasCATZeroSegments Y) (mass : ι → ℝ) (points : ι → Y)
    (hpos : ∀ i, 0 ≤ mass i) (hsum : ∑ i, mass i = 1) :
    ∃! b : Y, ∀ z : Y, weightedSquaredDistance mass points b + dist b z ^ 2 ≤
      weightedSquaredDistance mass points z := by
  obtain ⟨b, hb⟩ := exists_barycenter_variance h mass points hpos hsum
  refine ⟨b, hb, fun c hc => ?_⟩
  have hcb := hc b
  rw [dist_comm c b] at hcb
  apply dist_eq_zero.mp
  rw [dist_comm c b]
  nlinarith only [hcb, hb c, dist_nonneg (x := b) (y := c)]

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GrassmannFourPoint.lean
section

/-!
# Four-point inequalities for Grassmannian distance arrays

The proof of Lemma 5.3 uses the squared quadrilateral inequality and its
equality case even for limits of scaled configurations in different CAT(0)
spaces. The midpoint comparison yields a closed system of inequalities on
the array alone. A nonnegative square in the quadrilateral deficit gives the
equality case directly for every array in this closed set.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open VPVNP.SpectralGeometry

variable {V : Type*}

/-- The squared-distance upper bound from the midpoint of `ac` to `b`. -/
noncomputable def midpointUpper (D : V → V → ℝ) (a b c : V) : ℝ :=
  (D a b + D b c) / 2 - D a c / 4

/-- Closed four-point conditions inherited from CAT(0) squared distances. -/
def catZeroArrays (V : Type*) : Set (V → V → ℝ) :=
  {D | (∀ a b, 0 ≤ D a b) ∧ (∀ a b, D a b = D b a) ∧ (∀ a, D a a = 0) ∧
    (∀ a b c, 0 ≤ midpointUpper D a b c) ∧
    (∀ a b c d, √(D b d) ≤ √(midpointUpper D a b c) + √(midpointUpper D a d c))}

theorem isClosed_catZeroArrays (V : Type*) : IsClosed (catZeroArrays V) := by
  simp only [catZeroArrays, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le continuous_const
      ((continuous_apply b).comp (continuous_apply a))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq ((continuous_apply b).comp (continuous_apply a))
        ((continuous_apply a).comp (continuous_apply b))
  · exact isClosed_iInter fun a =>
      isClosed_eq ((continuous_apply a).comp (continuous_apply a)) continuous_const
  · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_le continuous_const ?_
    unfold midpointUpper
    fun_prop
  · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_iInter fun d => isClosed_le ?_ ?_
    · fun_prop
    · unfold midpointUpper
      fun_prop

/-- Scaling squared distances by any nonnegative factor preserves the closed
four-point conditions. Only the midpoint case of the segment inequality is needed. -/
theorem scaledDistSq_mem_catZeroArrays {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (x : V → X) {s : ℝ} (hs : 0 ≤ s) :
    (fun i j => s * dist (x i) (x j) ^ 2) ∈ catZeroArrays V := by
  let D (i j : V) := s * dist (x i) (x j) ^ 2
  have hmid (a c : V) : ∃ w : X, ∀ b : V,
      (√s * dist (x b) w) ^ 2 ≤ midpointUpper D a b c := by
    obtain ⟨w, hw⟩ := h (x a) (x c) (1 / 2) (by norm_num) (by norm_num)
    refine ⟨w, fun b => ?_⟩
    have hb := hw (x b)
    rw [dist_comm (x b) (x a)] at hb
    rw [mul_pow, Real.sq_sqrt hs]
    unfold midpointUpper D
    linarith only [mul_le_mul_of_nonneg_left hb hs]
  refine ⟨fun i j => mul_nonneg hs (sq_nonneg _), fun i j => ?_, fun i => by simp, ?_, ?_⟩
  · dsimp
    rw [dist_comm]
  · intro a b c
    obtain ⟨w, hw⟩ := hmid a c
    exact (sq_nonneg _).trans (hw b)
  · intro a b c d
    obtain ⟨w, hw⟩ := hmid a c
    rw [Real.sqrt_mul hs, Real.sqrt_sq dist_nonneg]
    calc
      √s * dist (x b) (x d) ≤ √s * (dist (x b) w + dist (x d) w) := by
        rw [dist_comm (x d) w]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (Real.sqrt_nonneg _)
      _ = √s * dist (x b) w + √s * dist (x d) w := mul_add _ _ _
      _ ≤ _ := add_le_add (Real.le_sqrt_of_sq_le (hw b)) (Real.le_sqrt_of_sq_le (hw d))

/-- The four-point properties used by the averaging and rigidity arguments
on the binary Grassmannian. At equality both pairs of opposite sides agree. -/
structure QuadBounds (D : V → V → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ D a b
  symm : ∀ a b, D a b = D b a
  diag : ∀ a, D a a = 0
  quad : ∀ a b c d, D a c + D b d ≤ D a b + D b c + D c d + D d a
  opposite : ∀ a b c d, D a c + D b d = D a b + D b c + D c d + D d a →
    D a b = D c d ∧ D b c = D d a

theorem quadBounds_of_mem_catZeroArrays {D : V → V → ℝ} (h : D ∈ catZeroArrays V) :
    QuadBounds D := by
  obtain ⟨hn, hs, hd, hm, ht⟩ := h
  have hdefect (a b c d : V) :
      D a c + D b d + (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 ≤
        D a b + D b c + D c d + D d a := by
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr (ht a b c d)
    rw [Real.sq_sqrt (hn b d)] at hsq
    have hbound : D b d + (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 ≤
        2 * midpointUpper D a b c + 2 * midpointUpper D a d c := by
      nlinarith only [hsq, Real.sq_sqrt (hm a b c), Real.sq_sqrt (hm a d c)]
    unfold midpointUpper at *
    linarith only [hbound, hs d c, hs a d]
  have hsum (a b c d : V)
      (he : D a c + D b d = D a b + D b c + D c d + D d a) :
      D a b + D b c = D c d + D d a := by
    have hz : (√(midpointUpper D a b c) - √(midpointUpper D a d c)) ^ 2 = 0 :=
      le_antisymm (by linarith only [he, hdefect a b c d]) (sq_nonneg _)
    have heq : √(midpointUpper D a b c) = √(midpointUpper D a d c) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have heq' := (Real.sqrt_inj (hm a b c) (hm a d c)).mp heq
    unfold midpointUpper at heq'
    linarith only [heq', hs d c, hs a d]
  refine ⟨hn, hs, hd, fun a b c d => ?_, fun a b c d he => ?_⟩
  · linarith only [hdefect a b c d, sq_nonneg (√(midpointUpper D a b c) -
      √(midpointUpper D a d c))]
  · have h₁ := hsum a b c d he
    have h₂ := hsum b c d a (by linarith only [he, hs c a])
    constructor <;> linarith only [h₁, h₂]

end Grassmann

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GrassmannGeometry.lean
section

/-!
# CAT(0) quadrilaterals

The proof of Lemma 5.3 of *VP and VNP differ over every field* averages
the squared quadrilateral inequality over subspace rectangles. At equality
both pairs of opposite sides have equal lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {X : Type*} [PseudoMetricSpace X]

private theorem distance_quadBounds (h : HasCATZeroSegments X) :
    Grassmann.QuadBounds (fun a b : X => dist a b ^ 2) := by
  have hbound := Grassmann.quadBounds_of_mem_catZeroArrays
    (Grassmann.scaledDistSq_mem_catZeroArrays h (id : X → X) zero_le_one)
  simpa only [id_eq, one_mul] using hbound

/-- The squared quadrilateral inequality (4.3), with cyclic vertices `a,b,c,d`. -/
theorem quadrilateral_sq (h : HasCATZeroSegments X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  (distance_quadBounds h).quad a b c d

/-- Equality of the squared diagonals and sides forces equality of opposite
side lengths, as used in the Grassmannian rigidity argument. -/
theorem quadrilateral_eq_opposite (h : HasCATZeroSegments X) (a b c d : X)
    (heq : dist a c ^ 2 + dist b d ^ 2 =
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2) :
    dist a b = dist c d ∧ dist b c = dist d a := by
  obtain ⟨hab, hbc⟩ := (distance_quadBounds h).opposite a b c d heq
  exact ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp hab, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hbc⟩

end SpectralGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/Normalization.lean
section

/-!
# Additivity under subparty normalization

The direct-sum expansion on a subset of parties in Lemma 2.3 of *VP and VNP
differ over every field* has `m + 1` binomial groups. Bounding each group by
the whole expansion and the whole expansion by the sum of group values
suffices to recover exact additivity after normalizing by the diagonal
exponent.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- The number of binomial groups has exponential growth rate one. -/
private theorem tendsto_binomialGroupCount_root :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have lim := (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp
    (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, one_mul, add_neg_cancel_right, one_div] using lim

/-- A factor `m + 1` in a comparison of all powers disappears in the growth rate. -/
private theorem le_of_binomialGroupCount_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, 0 < m → x ^ m ≤ ((m : ℝ) + 1) * y ^ m) : x ≤ y := by
  have lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹ * y) atTop (𝓝 y) := by
    simpa only [one_mul] using tendsto_binomialGroupCount_root.mul_const y
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have := Real.rpow_le_rpow (pow_nonneg hx m) (h m hm) (show 0 ≤ (m : ℝ)⁻¹ by positivity)
  simpa only [Real.mul_rpow (show 0 ≤ (m : ℝ) + 1 by positivity) (pow_nonneg hy m),
    Real.pow_rpow_inv_natCast hx hm.ne', Real.pow_rpow_inv_natCast hy hm.ne'] using this

/-- Lemma 2.3's binomial-group bounds imply additivity of the normalized
value. `h` is the positive exponent of the embedded local diagonal, `a` and
`b` are the normalized values of two tensors, and `z` is the normalized
value of their direct sum. -/
theorem normalizedAdditivity_of_binomialBounds {a b z h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hh : 0 < h)
    (group_le : ∀ m j : ℕ, 0 < m → j ≤ m →
      (a ^ j * b ^ (m - j) * m.choose j) ^ h ≤ (z ^ m) ^ h)
    (expansion_le : ∀ m : ℕ, 0 < m → (z ^ m) ^ h ≤
      ∑ j ∈ Finset.range (m + 1), (a ^ j * b ^ (m - j) * m.choose j) ^ h) :
    z = a + b := by
  let A (m j : ℕ) := a ^ j * b ^ (m - j) * m.choose j
  have hA (m j : ℕ) : 0 ≤ A m j := by dsimp [A]; positivity
  have sumA (m : ℕ) : ∑ j ∈ Finset.range (m + 1), A m j = (a + b)^m := (add_pow a b m).symm
  have constSum (m : ℕ) (c : ℝ) :
      ∑ _j ∈ Finset.range (m + 1), c = ((m : ℝ) + 1) * c := by simp
  apply le_antisymm
  · apply (Real.rpow_le_rpow_iff hz (add_nonneg ha hb) hh).mp
    apply le_of_binomialGroupCount_pow_le (Real.rpow_nonneg hz _)
      (Real.rpow_nonneg (add_nonneg ha hb) _)
    intro m hm
    calc
      (z ^ h) ^ m = (z ^ m) ^ h := by
        rw [← Real.rpow_natCast_mul hz, mul_comm (m : ℝ), Real.rpow_mul_natCast hz]
      _ ≤ ∑ j ∈ Finset.range (m + 1), A m j ^ h := expansion_le m hm
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ((a + b)^m) ^ h := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.rpow_le_rpow (hA m j) _ hh.le
        rw [← sumA m]
        exact Finset.single_le_sum (fun k _ ↦ hA m k) hj
      _ = ((m : ℝ) + 1) * ((a + b) ^ h) ^ m := by
        rw [constSum, ← Real.rpow_natCast_mul (add_nonneg ha hb), mul_comm (m : ℝ),
          Real.rpow_mul_natCast (add_nonneg ha hb)]
  · apply le_of_binomialGroupCount_pow_le (add_nonneg ha hb) hz
    intro m hm
    rw [← sumA, ← constSum]
    apply Finset.sum_le_sum
    intro j hj
    exact (Real.rpow_le_rpow_iff (hA m j) (pow_nonneg hz _) hh).mp
      (group_le m j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

private theorem subadditive_sum_le {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {ι : Type*} (s : Finset ι) (t : ι → S) :
    f (∑ i ∈ s, t i) ≤ ∑ i ∈ s, f (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add_right ih _)

/-- The numerical bounds of Lemma 2.3 follow from the semiring binomial
expansion. The embedded tensor value is multiplicative, subadditive on
direct sums, and monotone under projection onto either direct summand. -/
theorem normalized_multiplicative_value_add {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsummand : ∀ x y, f x ≤ f (x + y))
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {h : ℝ} (hh : 0 < h)
    (hdiag : ∀ n : ℕ, f n = (n : ℝ) ^ h) (x y : S) :
    f (x + y) ^ h⁻¹ = f x ^ h⁻¹ + f y ^ h⁻¹ := by
  let term (m j : ℕ) := x ^ j * y ^ (m - j) * m.choose j
  have hx := hf x
  have hy := hf y
  have groupValue (m j : ℕ) :
      ((f x ^ h⁻¹) ^ j * (f y ^ h⁻¹) ^ (m - j) * m.choose j) ^ h = f (term m j) := by
    dsimp only [term]
    rw [map_mul, map_mul, map_pow, map_pow, hdiag]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_mul (hf x), ← Real.rpow_mul (hf y)]
    have cancel (n : ℕ) : h⁻¹ * ((n : ℝ) * h) = n := by field_simp
    rw [cancel, cancel, Real.rpow_natCast, Real.rpow_natCast]
  have totalValue (m : ℕ) : ((f (x + y) ^ h⁻¹) ^ m) ^ h = f ((x + y) ^ m) := by
    rw [map_pow, ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _), ← Real.rpow_mul (hf _),
      show h⁻¹ * ((m : ℝ) * h) = m by field_simp, Real.rpow_natCast]
  apply normalizedAdditivity_of_binomialBounds (Real.rpow_nonneg (hf x) _)
    (Real.rpow_nonneg (hf y) _) (Real.rpow_nonneg (hf _) _) hh
  · intro m j _ hj
    rw [groupValue, totalValue, add_pow]
    change f (term m j) ≤ f (∑ i ∈ Finset.range (m + 1), term m i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    exact hsummand _ _
  · intro m _
    simp only [groupValue, totalValue, add_pow]
    exact subadditive_sum_le f hadd _ _

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GrassmannTypes.lean
section

/-!
# The binary Grassmannian and its distance classes

Section 5.1 uses the action of linear automorphisms on the ordered pairs of
middle-dimensional subspaces of a binary vector space. The type of a pair
is its sum dimension minus the common dimension of the subspaces.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

/-- The ambient binary vector space of dimension twice the plane dimension. -/
abbrev Space (m : ℕ) := Fin (2 * m) → ZMod 2

/-- Middle-dimensional subspaces of the ambient space. -/
def Plane (m : ℕ) := {U : Submodule (ZMod 2) (Space m) // Module.finrank (ZMod 2) U = m}

/-- The paper's type of an ordered pair, determined by its sum dimension. -/
def HasType {m : ℕ} (r : ℕ) (a b : Plane m) : Prop :=
  Module.finrank (ZMod 2) (a.val ⊔ b.val : Submodule (ZMod 2) (Space m)) = m + r

/-- All ordered pairs of type `r`. -/
def Pair (m r : ℕ) := {p : Plane m × Plane m // HasType r p.1 p.2}

/-- Linear automorphisms of the ambient binary space. -/
abbrev «GL» (m : ℕ) := Space m ≃ₗ[ZMod 2] Space m

instance (m : ℕ) : Finite (Plane m) :=
  Finite.of_injective (fun a : Plane m => (a.val : Set (Space m)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

instance (m r : ℕ) : Finite (Pair m r) :=
  Finite.of_injective _ (Subtype.val_injective (p := fun p : Plane m × Plane m =>
    HasType r p.1 p.2))

noncomputable instance (m : ℕ) : Fintype (Plane m) := Fintype.ofFinite _
noncomputable instance (m r : ℕ) : Fintype (Pair m r) := Fintype.ofFinite _

noncomputable instance (m : ℕ) : Fintype («GL» m) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun e : «GL» m => (e : Space m → Space m))
    DFunLike.coe_injective)

instance (m : ℕ) : MulAction («GL» m) (Plane m) where
  smul e a := ⟨a.val.map e.toLinearMap, (e.finrank_map_eq a.val).trans a.property⟩
  one_smul a := Subtype.ext (Submodule.map_id _)
  mul_smul g h a := by
    apply Subtype.ext
    exact (Submodule.map_comp _ _ _)

theorem smul_plane_val {m : ℕ} (g : «GL» m) (a : Plane m) :
    (g • a).val = a.val.map g.toLinearMap := rfl

theorem HasType.smul {m r : ℕ} {a b : Plane m} (h : HasType r a b) (g : «GL» m) :
    HasType r (g • a) (g • b) := by
  unfold HasType
  rw [smul_plane_val, smul_plane_val, ← Submodule.map_sup, g.finrank_map_eq]
  exact h

instance (m r : ℕ) : MulAction («GL» m) (Pair m r) where
  smul g p := ⟨(g • p.val.1, g • p.val.2), p.property.smul g⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ p.val.1) (one_smul _ p.val.2))
  mul_smul g h p := Subtype.ext (Prod.ext (mul_smul g h p.val.1) (mul_smul g h p.val.2))

/-- The four side types and two diagonal types of a Grassmann quadrilateral. -/
structure IsSquare {m : ℕ} (r s : ℕ) (a b c d : Plane m) : Prop where
  ab : HasType r a b
  bc : HasType s b c
  cd : HasType r c d
  da : HasType s d a
  ac : HasType (r + s) a c
  bd : HasType (r + s) b d

/-- The uniform mean of an array over all ordered pairs of type `r`. -/
noncomputable def mean {m : ℕ} (D : Plane m → Plane m → ℝ) (r : ℕ) : ℝ :=
  (∑ p : Pair m r, D p.val.1 p.val.2) / Fintype.card (Pair m r)

end Grassmann

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GrassmannMeanBounds.lean
section

/-!
# Bounds for normalized Grassmann distance arrays

The means over ordered pairs of fixed type are continuous linear averages.
Nonnegative arrays satisfying the typewise mean bounds of Section 5 have
uniformly bounded entries. This gives a common compact box for the normalized
arrays, even when the target CAT(0) space varies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

theorem continuous_mean (m r : ℕ) : Continuous (fun D : Plane m → Plane m → ℝ => mean D r) := by
  unfold mean
  apply Continuous.div_const
  exact continuous_finsetSum Finset.univ fun p _ =>
    (continuous_apply p.val.2).comp (continuous_apply p.val.1)

theorem mean_smul {m : ℕ} (D : Plane m → Plane m → ℝ) (r : ℕ) (s : ℝ) :
    mean (fun a b => s * D a b) r = s * mean D r := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_nonneg {m : ℕ} {D : Plane m → Plane m → ℝ}
    (hD : ∀ a b, 0 ≤ D a b) (r : ℕ) : 0 ≤ mean D r := by
  exact div_nonneg (Finset.sum_nonneg fun p _ => hD p.val.1 p.val.2) (Nat.cast_nonneg _)

/-- Every ordered pair has type between zero and the plane dimension. -/
theorem exists_type_le {m : ℕ} (a b : Plane m) : ∃ r ≤ m, HasType r a b := by
  let U := a.val ⊔ b.val
  have hlo : m ≤ Module.finrank (ZMod 2) U := by
    exact a.property.ge.trans (Submodule.finrank_mono le_sup_left)
  have hhi : Module.finrank (ZMod 2) U ≤ 2 * m := by
    simpa only [Space, Module.finrank_pi, Fintype.card_fin] using U.finrank_le
  refine ⟨Module.finrank (ZMod 2) U - m, by omega, ?_⟩
  change Module.finrank (ZMod 2) U = m + (Module.finrank (ZMod 2) U - m)
  omega

theorem exists_coordinate_bound (m : ℕ) :
    ∃ K : ℝ, ∀ D : Plane m → Plane m → ℝ, (∀ a b, 0 ≤ D a b) →
      (∀ r ≤ m, mean D r ≤ r) → ∀ a b, D a b ≤ K := by
  refine ⟨(m : ℝ) * (Fintype.card (Plane m) : ℝ) ^ 2, ?_⟩
  intro D hD hmean a b
  obtain ⟨r, hr, ht⟩ := exists_type_le a b
  let p : Pair m r := ⟨(a, b), ht⟩
  let : Nonempty (Pair m r) := ⟨p⟩
  have hpos : 0 < (Fintype.card (Pair m r) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : Fintype.card (Pair m r) ≤ Fintype.card (Plane m) ^ 2 := by
    simpa only [Fintype.card_prod, pow_two] using
      Fintype.card_le_of_injective (fun x : Pair m r => x.val) Subtype.val_injective
  calc
    D a b ≤ ∑ t : Pair m r, D t.val.1 t.val.2 :=
      Finset.single_le_sum (fun (t : Pair m r) _ => hD t.val.1 t.val.2) (Finset.mem_univ p)
    _ ≤ (r : ℝ) * Fintype.card (Pair m r) := (div_le_iff₀ hpos).mp (hmean r hr)
    _ ≤ _ := mul_le_mul (by exact_mod_cast hr) (by exact_mod_cast hcard) hpos.le (Nat.cast_nonneg _)

end Grassmann

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/FlatteningBlockRank.lean
section

/-!
# Rank of a block diagonal flattening

The linear map of a block diagonal matrix acts independently on the two
coordinate blocks, so its range is isomorphic to the product of their ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks add under direct sums of rectangular matrices over any field. -/
theorem rank_fromBlocks_zero {k m n i j : Type*} [Field k]
    [Fintype n] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let f := (Matrix.fromBlocks A 0 0 B).mulVecLin
  let g := A.mulVecLin.prodMap B.mulVecLin
  let e := LinearEquiv.sumArrowLequivProdArrow m i k k
  let d := LinearEquiv.sumArrowLequivProdArrow n j k k
  have h : e.toLinearMap.comp f = g.comp d.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inl y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inr y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
  have he : f.range.map e.toLinearMap = g.range := by
    rw [← LinearMap.range_comp, h, d.range_comp]
  calc
    _ = Module.finrank k g.range := (e.ofSubmodules f.range g.range he).finrank_eq
    _ = Module.finrank k (A.mulVecLin.range × B.mulVecLin.range) := by
      rw [show g.range = A.mulVecLin.range.prod B.mulVecLin.range from LinearMap.range_prodMap _ _]
      exact (Submodule.prodEquiv _ _).finrank_eq
    _ = _ := Module.finrank_prod

end WireTensor

end VPVNP
end Computability
end OAI

end
