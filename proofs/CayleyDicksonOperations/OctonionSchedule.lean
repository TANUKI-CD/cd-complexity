module

public import specs.CayleyDicksonOperations.OctonionSchedule
public import proofs.CayleyDicksonOperations.Operations
public import proofs.CayleyDicksonOperations.Ranks
public import Mathlib.Tactic

/-! Proofs of the propositions stated in `specs/CayleyDicksonOperations/OctonionSchedule.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDicksonOperations.Proofs

open Arithmetic Arithmetic.Proofs CayleyDickson CayleyDickson.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem compose_run : Statements.ComposeRun (R := R) := by
  intro ι α ο _ _ _ _ _ p q input
  exact compose_program_correct p q input

theorem tabulate_run : Statements.TabulateRun (R := R) := by
  intro ι ο _ _ _ count constants rows input
  exact tabulate_program_correct count constants rows input

set_option maxHeartbeats 4000000 in
theorem octonion_schedule_correct : Statements.OctonionScheduleCorrect (R := R) := by
  intro input
  funext w
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, w = octWord3 a b c :=
    ⟨w 0, Fin.tail w 0, Fin.tail (Fin.tail w) 0, by funext j; fin_cases j <;> rfl⟩
  simp only [octonionScheduleProgram, octRecombineProgram, octPrepProgram, octProductProgram,
    octLoadProgram, octLevelProgram, octOutputProgram, compose_run, tabulate_run]
  cases a <;> cases b <;> cases c <;>
    simp [octIndex, octWord3, octOutputNodes, octNodeLevels, octNodeOps, octProductRows,
      octPrepLeftRows, octPrepRightRows, octPrepTwoLeftRows, octWord, InputOperation.eval,
      multiply, pair, left, right, conjugate] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem octonion_schedule_counts : Statements.OctonionScheduleCounts (R := R) := by
  have hnode : ∀ o : Fin 92,
      ((octNodeOps o).emit (.inl o : Fin 92 ⊕ Fin 0)).fineCost (fun _ : Fin 1 => (-1 : R)) =
        (if 44 ≤ o.val ∧ o.val < 88 then 1 else 0) ∧
      ((octNodeOps o).emit (.inl o : Fin 92 ⊕ Fin 0)).fineFixedScalarProducts
        (fun _ : Fin 1 => (-1 : R)) = 0 ∧
      (octNodeOps o).variableProducts = 0 := by
    intro o
    fin_cases o <;>
      simp [octNodeOps, InputOperation.emit, InputOperation.variableProducts, Instruction.fineCost,
        Instruction.variableProducts, Instruction.additions, Instruction.fineFixedScalarProducts,
        (fine_scalar_values (R := R)).2.2.1]
  have hrow : ∀ (k : ℕ) (o : Fin 92),
      ((if octNodeLevels o = k then octNodeOps o else .copy o).emit
        (.inl o : Fin 92 ⊕ Fin 0)).fineCost (fun _ : Fin 1 => (-1 : R)) =
        (if octNodeLevels o = k then (if 44 ≤ o.val ∧ o.val < 88 then 1 else 0) else 0) ∧
      ((if octNodeLevels o = k then octNodeOps o else .copy o).emit
        (.inl o : Fin 92 ⊕ Fin 0)).fineFixedScalarProducts (fun _ : Fin 1 => (-1 : R)) = 0 ∧
      (if octNodeLevels o = k then octNodeOps o else .copy o).variableProducts = 0 := by
    intro k o
    by_cases h : octNodeLevels o = k
    · simp only [h, ite_true]
      exact hnode o
    · simp only [h, ite_false]
      simp [InputOperation.emit, InputOperation.variableProducts, Instruction.fineCost,
        Instruction.variableProducts, Instruction.additions, Instruction.fineFixedScalarProducts]
  have hlevel : ∀ k : ℕ, (octLevelProgram (R := R) k).fineCost =
        ∑ o : Fin 92, (if octNodeLevels o = k then (if 44 ≤ o.val ∧ o.val < 88 then 1 else 0) else 0) ∧
      (octLevelProgram (R := R) k).fineFixedScalarProducts = 0 ∧
      (octLevelProgram (R := R) k).variableProducts = 0 := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [octLevelProgram, (fine_tabulate_program_counts _ _ _).2]
      exact Finset.sum_congr rfl (fun o _ => (hrow k o).1)
    · rw [octLevelProgram, (fine_tabulate_program_counts _ _ _).1]
      exact Finset.sum_eq_zero (fun o _ => (hrow k o).2.1)
    · rw [octLevelProgram, (tabulate_program_counts _ _ _).2.1]
      exact Finset.sum_eq_zero (fun o _ => (hrow k o).2.2)
  have h1 : (∑ o : Fin 92, (if octNodeLevels o = 1 then (if 44 ≤ o.val ∧ o.val < 88 then 1 else 0) else 0)) = 9 := by decide
  have h2 : (∑ o : Fin 92, (if octNodeLevels o = 2 then (if 44 ≤ o.val ∧ o.val < 88 then 1 else 0) else 0)) = 12 := by decide
  have h3 : (∑ o : Fin 92, (if octNodeLevels o = 3 then (if 44 ≤ o.val ∧ o.val < 88 then 1 else 0) else 0)) = 10 := by decide
  have h4 : (∑ o : Fin 92, (if octNodeLevels o = 4 then (if 44 ≤ o.val ∧ o.val < 88 then 1 else 0) else 0)) = 7 := by decide
  have h5 : (∑ o : Fin 92, (if octNodeLevels o = 5 then (if 44 ≤ o.val ∧ o.val < 88 then 1 else 0) else 0)) = 6 := by decide
  have hload : (octLoadProgram (R := R)).fineCost = 0 ∧ (octLoadProgram (R := R)).fineFixedScalarProducts = 0 ∧
      (octLoadProgram (R := R)).variableProducts = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [octLoadProgram, (fine_tabulate_program_counts _ _ _).2]
      refine Finset.sum_eq_zero (fun o _ => ?_)
      split_ifs <;> simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]
    · rw [octLoadProgram, (fine_tabulate_program_counts _ _ _).1]
      refine Finset.sum_eq_zero (fun o _ => ?_)
      split_ifs <;> simp [InputOperation.emit, Instruction.fineFixedScalarProducts]
    · rw [octLoadProgram, (tabulate_program_counts _ _ _).2.1]
      refine Finset.sum_eq_zero (fun o _ => ?_)
      split_ifs <;> simp [InputOperation.variableProducts]
  have hout : (octOutputProgram (R := R)).fineCost = 0 ∧ (octOutputProgram (R := R)).fineFixedScalarProducts = 0 ∧
      (octOutputProgram (R := R)).variableProducts = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [octOutputProgram, (fine_tabulate_program_counts _ _ _).2]
      simp [InputOperation.emit, Instruction.fineCost, Instruction.variableProducts,
        Instruction.additions, Instruction.fineFixedScalarProducts]
    · rw [octOutputProgram, (fine_tabulate_program_counts _ _ _).1]
      simp [InputOperation.emit, Instruction.fineFixedScalarProducts]
    · rw [octOutputProgram, (tabulate_program_counts _ _ _).2.1]
      simp [InputOperation.variableProducts]
  have hprod : (octProductProgram (R := R)).fineCost = 44 ∧
      (octProductProgram (R := R)).fineFixedScalarProducts = 0 ∧
      (octProductProgram (R := R)).variableProducts = 44 := by
    have hp : ∀ o : Fin 44, ((octProductRows o).emit (.inl o : Fin 44 ⊕ Fin 0)).fineCost
          (Fin.elim0 : Fin 0 → R) = 1 ∧
        ((octProductRows o).emit (.inl o : Fin 44 ⊕ Fin 0)).fineFixedScalarProducts
          (Fin.elim0 : Fin 0 → R) = 0 ∧
        (octProductRows o).variableProducts = 1 := by
      intro o
      fin_cases o <;>
        simp [octProductRows, InputOperation.emit, InputOperation.variableProducts,
          Instruction.fineCost, Instruction.variableProducts, Instruction.additions,
          Instruction.fineFixedScalarProducts]
    refine ⟨?_, ?_, ?_⟩
    · rw [octProductProgram, (fine_tabulate_program_counts _ _ _).2,
        Finset.sum_congr rfl (fun o _ => (hp o).1)]
      simp
    · rw [octProductProgram, (fine_tabulate_program_counts _ _ _).1]
      exact Finset.sum_eq_zero (fun o _ => (hp o).2.1)
    · rw [octProductProgram, (tabulate_program_counts _ _ _).2.1,
        Finset.sum_congr rfl (fun o _ => (hp o).2.2)]
      simp
  have hp1 : ∀ j : Bool × Fin 14,
      ((if j.1 then octPrepRightRows j.2 else octPrepLeftRows j.2).emit
        (.inl j : (Bool × Fin 14) ⊕ Fin 0)).fineCost (Fin.elim0 : Fin 0 → R) =
        (if j.1 then (if j.2.val < 10 then 1 else 0) else (if 8 ≤ j.2.val ∧ j.2.val < 12 then 1 else 0)) ∧
      ((if j.1 then octPrepRightRows j.2 else octPrepLeftRows j.2).emit
        (.inl j : (Bool × Fin 14) ⊕ Fin 0)).fineFixedScalarProducts (Fin.elim0 : Fin 0 → R) = 0 ∧
      (if j.1 then octPrepRightRows j.2 else octPrepLeftRows j.2).variableProducts = 0 := by
    rintro ⟨s, i⟩
    cases s <;> fin_cases i <;>
      simp [octPrepLeftRows, octPrepRightRows, InputOperation.emit, InputOperation.variableProducts,
        Instruction.fineCost, Instruction.variableProducts, Instruction.additions,
        Instruction.fineFixedScalarProducts]
  have hp2 : ∀ j : Bool × Fin 14,
      ((if j.1 then .copy j else octPrepTwoLeftRows j.2).emit
        (.inl j : (Bool × Fin 14) ⊕ Fin 0)).fineCost (Fin.elim0 : Fin 0 → R) =
        (if j.1 then 0 else (if 12 ≤ j.2.val then 1 else 0)) ∧
      ((if j.1 then .copy j else octPrepTwoLeftRows j.2).emit
        (.inl j : (Bool × Fin 14) ⊕ Fin 0)).fineFixedScalarProducts (Fin.elim0 : Fin 0 → R) = 0 ∧
      (if j.1 then (.copy j : InputOperation (Bool × Fin 14) (Fin 0))
        else octPrepTwoLeftRows j.2).variableProducts = 0 := by
    rintro ⟨s, i⟩
    cases s <;> fin_cases i <;>
      simp [octPrepTwoLeftRows, InputOperation.emit, InputOperation.variableProducts,
        Instruction.fineCost, Instruction.variableProducts, Instruction.additions,
        Instruction.fineFixedScalarProducts]
  have hs1 : (∑ j : Bool × Fin 14, (if j.1 then (if j.2.val < 10 then 1 else 0)
      else (if 8 ≤ j.2.val ∧ j.2.val < 12 then 1 else 0))) = 14 := by decide
  have hs2 : (∑ j : Bool × Fin 14, (if j.1 then 0 else (if 12 ≤ j.2.val then 1 else 0))) = 2 := by
    decide
  have hprep : (octPrepProgram (R := R)).fineCost = 16 ∧
      (octPrepProgram (R := R)).fineFixedScalarProducts = 0 ∧
      (octPrepProgram (R := R)).variableProducts = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [octPrepProgram, (fine_compose_program_counts _ _).1, (fine_tabulate_program_counts _ _ _).2,
        (fine_tabulate_program_counts _ _ _).2, Finset.sum_congr rfl (fun j _ => (hp1 j).1),
        Finset.sum_congr rfl (fun j _ => (hp2 j).1), hs1, hs2]
    · rw [octPrepProgram, (fine_compose_program_counts _ _).2, (fine_tabulate_program_counts _ _ _).1,
        (fine_tabulate_program_counts _ _ _).1, Finset.sum_eq_zero (fun j _ => (hp1 j).2.1),
        Finset.sum_eq_zero (fun j _ => (hp2 j).2.1)]
      all_goals norm_num
    · rw [octPrepProgram, (compose_program_counts _ _).2.1, (tabulate_program_counts _ _ _).2.1,
        (tabulate_program_counts _ _ _).2.1, Finset.sum_eq_zero (fun j _ => (hp1 j).2.2),
        Finset.sum_eq_zero (fun j _ => (hp2 j).2.2)]
      all_goals norm_num
  have hfine : (octonionScheduleProgram (R := R)).fineCost = 104 := by
    simp only [octonionScheduleProgram, octRecombineProgram, (fine_compose_program_counts _ _).1,
      hprep.1, hprod.1, hload.1, hout.1, (hlevel _).1, h1, h2, h3, h4, h5]
  have hfixed : (octonionScheduleProgram (R := R)).fineFixedScalarProducts = 0 := by
    simp only [octonionScheduleProgram, octRecombineProgram, (fine_compose_program_counts _ _).2,
      hprep.2.1, hprod.2.1, hload.2.1, hout.2.1, (hlevel _).2.1]
  have hvp : (octonionScheduleProgram (R := R)).variableProducts = 44 := by
    simp only [octonionScheduleProgram, octRecombineProgram, (compose_program_counts _ _).2.1,
      hprep.2.2, hprod.2.2, hload.2.2, hout.2.2, (hlevel _).2.2]
  have hparts := (fine_program_counts (octonionScheduleProgram (R := R))).1
  refine ⟨hvp, ?_, hfixed, hfine⟩
  omega

theorem octonion_schedule_separated : Statements.OctonionScheduleSeparated (R := R) := by
  let px : Fin 8 → ((Fin 3 → Bool) → R) →ₗ[R] R := fun k => LinearMap.proj (octWord k)
  let A : ((Fin 3 → Bool) → R) →ₗ[R] (Fin 14 → R) := LinearMap.pi
    ![px 0, px 1, px 2, px 3, px 4, px 5, px 6, px 7, px 5 + px 7, px 0 + px 2, px 1 + px 3,
      px 4 + px 6, (px 0 + px 2) - (px 1 + px 3), (px 4 + px 6) - (px 5 + px 7)]
  let B : ((Fin 3 → Bool) → R) →ₗ[R] (Fin 14 → R) := LinearMap.pi
    ![px 0 + px 2, px 1 + px 3, px 0 - px 2, px 1 - px 3, px 0 - px 3, px 5 - px 7, px 4 + px 6,
      px 5 + px 7, px 4 - px 6, px 4 + px 5, px 0, px 3, px 4, px 5]
  have hprep : (octPrepProgram (R := R)).Computes (fun input =>
      pairedInput (A (fun i => input (false, i))) (B (fun i => input (true, i)))) := by
    intro input
    simp only [octPrepProgram, compose_run, tabulate_run]
    funext j
    rcases j with ⟨s, i⟩
    cases s <;> fin_cases i <;>
      simp [A, B, px, pairedInput, octPrepLeftRows, octPrepRightRows, octPrepTwoLeftRows,
        InputOperation.eval]
  have hprepvp : (octPrepProgram (R := R)).variableProducts = 0 := by
    rw [octPrepProgram, (compose_program_counts _ _).2.1, (tabulate_program_counts _ _ _).2.1,
      (tabulate_program_counts _ _ _).2.1, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_succ, octPrepLeftRows, octPrepRightRows, octPrepTwoLeftRows,
      InputOperation.variableProducts]
  have hprodsep : (octProductProgram (R := R)).SeparatedProducts := by
    apply tabulate_program_separated
    intro o a b h
    fin_cases o <;> simp [octProductRows] at h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨rfl, rfl⟩
  have hrecvp : (octRecombineProgram (R := R)).variableProducts = 0 := by
    have hrow : ∀ (k : ℕ) (o : Fin 92),
        (if octNodeLevels o = k then octNodeOps o else .copy o).variableProducts = 0 := by
      intro k o
      split_ifs
      · fin_cases o <;> rfl
      · rfl
    have hlv : ∀ k : ℕ, (octLevelProgram (R := R) k).variableProducts = 0 := by
      intro k
      rw [octLevelProgram, (tabulate_program_counts _ _ _).2.1]
      exact Finset.sum_eq_zero (fun o _ => hrow k o)
    have hload : (octLoadProgram (R := R)).variableProducts = 0 := by
      rw [octLoadProgram, (tabulate_program_counts _ _ _).2.1]
      refine Finset.sum_eq_zero (fun o _ => ?_)
      split_ifs <;> rfl
    have hout : (octOutputProgram (R := R)).variableProducts = 0 := by
      rw [octOutputProgram, (tabulate_program_counts _ _ _).2.1]
      simp [InputOperation.variableProducts]
    simp only [octRecombineProgram, (compose_program_counts _ _).2.1, hlv, hload, hout]
  have hpost := compose_separated_post_linear (octProductProgram (R := R)) octRecombineProgram
    hprodsep hrecvp
  exact compose_separated_pre_linear (octPrepProgram (R := R)) _ A B hprepvp hpost hprep

theorem octonion_schedule_operations : Statements.OctonionScheduleOperations (R := R) :=
  ⟨_, octonion_schedule_correct, (octonion_schedule_counts (R := R)).2.2.2.le⟩

theorem octonion_schedule_rank : Statements.OctonionScheduleRank (R := R) := by
  obtain ⟨f, hf⟩ := multiplication_bilinear_map (fun _ => (-1 : R)) 3
  have hcomp : (octonionScheduleProgram (R := R)).Computes
      (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    rw [octonion_schedule_correct input]
    beta_reduce
    rw [hf]
  have hr := separated_program_bilinear_rank _ f octonion_schedule_separated hcomp
  rw [(octonion_schedule_counts (R := R)).1] at hr
  have hfun : (fun x y => f x y) = multiply (fun _ => (-1 : R)) 3 :=
    funext (fun x => funext (hf x))
  rw [hfun] at hr
  exact ⟨hr, (multiplication_tensor_rank_iff (fun _ => (-1 : R)) 3 44).mpr hr⟩

end MachineProofs.CayleyDicksonOperations.Proofs
