module

public import specs.LoopAlgebras.HadamardMatrix
public import proofs.LoopAlgebras.Convolution
public import Mathlib.Algebra.BigOperators.Fin

/-! Proof of the matrix description of the Walsh-Hadamard transform
specified in `specs/LoopAlgebras/HadamardMatrix.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem hadamard_matrix_entries : Statements.HadamardMatrixEntries (R := R) := by
  intro n
  induction n with
  | zero =>
      intro x a
      have hb : ∀ b : Index 0, b = a := fun b => funext fun i => i.elim0
      rw [Fintype.sum_eq_single a (fun b hb' => absurd (hb b) hb')]
      simp [hadamard, hadamardEntry]
  | succ n ih =>
      intro x a
      have hsplit : ∀ F : Index (n + 1) → R,
          ∑ b, F b = ∑ b : Index n, F (Fin.cons false b) + ∑ b : Index n, F (Fin.cons true b) := by
        intro F
        exact bit_sum (R := R) n F
      rw [hsplit]
      obtain ⟨s, a', rfl⟩ : ∃ s a', a = Fin.cons s a' := ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
      simp only [hadamardEntry, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      cases s
      · simp only [hadamard, CayleyDickson.pair, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true,
          if_false, Bool.false_and, one_mul]
        rw [ih]
        simp only [Pi.add_apply, CayleyDickson.left, CayleyDickson.right, mul_add,
          Finset.sum_add_distrib]
        rfl
      · simp only [hadamard, CayleyDickson.pair, Fin.cons_zero, Fin.tail_cons, if_true,
          Bool.true_and]
        rw [ih]
        simp only [Pi.sub_apply, CayleyDickson.left, CayleyDickson.right, mul_sub,
          Finset.sum_sub_distrib, Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul,
          neg_mul, Finset.sum_neg_distrib]
        simp only [hadamardEntry, sub_eq_add_neg]

end MachineProofs.LoopAlgebras.Proofs
