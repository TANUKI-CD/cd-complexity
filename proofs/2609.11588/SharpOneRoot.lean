module

public import specs.«2609.11588».SharpOneRoot
public import proofs.«2609.11588».SharpOneOperands
public import proofs.«2609.11588».SharpNonrecursive
public import proofs.«2609.11588».ArithmeticBounds
public import proofs.Arithmetic.Joins

/-! Proofs of the actual one-call step specified in
`specs/2609.11588/SharpOneRoot.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v w
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {κ : Type w}

theorem sharp_one_projection_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneProjectionCorrect (R := R) (S := S) (κ := κ) := by
  intro model π₀ π₁
  have h := efficient_matrix_program_correct (coefficientPivot model)
    (fun o : Bool × κ => fun h => (o.2, h))
    (fun o h => if o.1 then π₁ (model.generator h) else π₀ (model.generator h))
  refine ⟨?_, h.2.2.1, ?_, ?_, ?_⟩
  · intro input
    funext o
    refine (congrFun (h.1 input) o).trans ?_
    rcases o with ⟨side, i⟩
    cases side
    · change (∑ h, π₀ (model.generator h) * input (i, h)) = π₀ (coefficientDecode model (fun h => input (i, h)))
      exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans (projection_decode model π₀ _)
    · change (∑ h, π₁ (model.generator h) * input (i, h)) = π₁ (coefficientDecode model (fun h => input (i, h)))
      exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans (projection_decode model π₁ _)
  · simpa only [sharpOneProjectionProgram, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using h.2.2.2.1
  · simpa only [sharpOneProjectionProgram, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using h.2.2.2.2.1
  · simpa only [sharpOneProjectionProgram, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using h.2.2.2.2.2

theorem sharp_one_root_final_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneRootFinalCorrect (R := R) (κ := κ) := by
  have hc := tabulate_program_correct (R := R) 0 Fin.elim0 (sharpOneRootFinalRow (κ := κ))
  have hm := tabulate_program_counts (R := R) 0 Fin.elim0 (sharpOneRootFinalRow (κ := κ))
  have hl := tabulate_program_linear_counts (R := R) 0 Fin.elim0 (sharpOneRootFinalRow (κ := κ))
  have hz (o : SharpBIndex κ) : (sharpOneRootFinalRow o).variableProducts = 0 := by rcases o with i | (_ | i) <;> rfl
  have he (o : SharpBIndex κ) : (sharpOneRootFinalRow o).fixedScalarProducts = 0 := by rcases o with i | (_ | i) <;> rfl
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro input
    funext o
    refine (congrFun (hc input) o).trans ?_
    rcases o with i | (_ | i) <;> rfl
  · simpa [sharpOneRootFinalProgram, hz] using hm.2.1
  · simpa [sharpOneRootFinalProgram, SharpBIndex, Fintype.sum_sum_type, sharpOneRootFinalRow, InputOperation.additions, two_mul] using hl.1
  · simpa [sharpOneRootFinalProgram, he] using hl.2

theorem sharp_one_root_program_correct [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneRootProgramCorrect (R := R) (S := S) (κ := κ) := by
  intro model data input
  let b := sharpBProgram data.pivot data.parameter data.weights
  let p := sharpOneOperandProgram (κ := κ) model data.unit data.root
  let q := sharpOneProjectionProgram (κ := κ) model data.projectionZero data.projectionOne
  let r := sharpOneRootRecursiveProgram model data
  let f := sharpOneRootFinalProgram (R := R) (κ := κ)
  have hr : r.run input = q.run (data.child.run (p.run input)) :=
    (compose_program_correct (composeProgram p data.child) q input).trans
      (congrArg q.run (compose_program_correct p data.child input))
  have hj : (joinProgram b r).run input = Sum.elim (b.run input) (r.run input) := join_program_correct b r input
  have hrun : (sharpOneRootProgram model data).run input = f.run (Sum.elim (b.run input) (r.run input)) :=
    (compose_program_correct (joinProgram b r) f input).trans (congrArg f.run hj)
  change (sharpOneRootProgram model data).run input = sharpOneRootValue model data input
  rw [hrun, sharp_one_root_final_correct.1, sharp_b_program_correct, hr, (sharp_one_projection_correct model data.projectionZero data.projectionOne).1]
  funext o
  rcases o with i | (_ | i) <;> rfl

theorem sharp_one_root_program_counts [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneRootProgramCounts (R := R) (S := S) (κ := κ) := by
  intro model data
  let b := sharpBProgram data.pivot data.parameter data.weights
  let p := sharpOneOperandProgram (κ := κ) model data.unit data.root
  let q := sharpOneProjectionProgram (κ := κ) model data.projectionZero data.projectionOne
  let c := composeProgram p data.child
  let r := composeProgram c q
  let f := sharpOneRootFinalProgram (R := R) (κ := κ)
  have hb := sharp_b_program_counts data.pivot data.parameter data.weights
  have hp := sharp_one_operand_program_resources (κ := κ) model data.unit data.root
  have hq := sharp_one_projection_correct (κ := κ) model data.projectionZero data.projectionOne
  have hf := sharp_one_root_final_correct (R := R) (κ := κ)
  have h₁ := compose_program_counts p data.child
  have h₂ := compose_program_counts c q
  have hj := join_program_counts b r
  have h₃ := compose_program_counts (joinProgram b r) f
  change (composeProgram (joinProgram b r) f).variableProducts = _ ∧
    (composeProgram (joinProgram b r) f).additions = _ ∧ (composeProgram (joinProgram b r) f).fixedScalarProducts = _
  refine ⟨?_, ?_, ?_⟩
  · rw [h₃.2.1, hj.2.1, h₂.2.1, h₁.2.1, hb.1, hp.1, hq.2.1, hf.2.1]
    omega
  · rw [h₃.2.2.1, hj.2.2.1, h₂.2.2.1, h₁.2.2.1, hb.2.1, hp.2.1, hq.2.2.1, hf.2.2.1]
    have hd := congrArg (fun a : ℕ => 2 * Fintype.card κ * a) (Nat.sub_add_cancel (show 1 ≤ model.dimension from model.dimension_pos))
    simp only [Nat.mul_add, Nat.mul_one] at hd
    nlinarith only [hd]
  · rw [h₃.2.2.2.1, hj.2.2.2.1, h₂.2.2.2.1, h₁.2.2.2.1, hb.2.2.1, hp.2.2.1, hq.2.2.2.1, hf.2.2.2.1]
    ring

theorem sharp_one_root_program_storage [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneRootProgramStorage (R := R) (S := S) (κ := κ) := by
  intro model data
  let b := sharpBProgram data.pivot data.parameter data.weights
  let p := sharpOneOperandProgram (κ := κ) model data.unit data.root
  let q := sharpOneProjectionProgram (κ := κ) model data.projectionZero data.projectionOne
  let c := composeProgram p data.child
  let r := composeProgram c q
  let f := sharpOneRootFinalProgram (R := R) (κ := κ)
  have hb := (sharp_b_program_counts data.pivot data.parameter data.weights).2.2.2.2
  have hp := (sharp_one_operand_program_resources (κ := κ) model data.unit data.root).2.2.2
  have hq := (sharp_one_projection_correct (κ := κ) model data.projectionZero data.projectionOne).2.2.2.2
  have hf := (sharp_one_root_final_correct (R := R) (κ := κ)).2.2.2.2
  have h₁ := (compose_program_counts p data.child).2.2.2.2
  have h₂ := (compose_program_counts c q).2.2.2.2
  have hj := (join_program_counts b r).2.2.2.2
  have h₃ := (compose_program_counts (joinProgram b r) f).2.2.2.2
  change (composeProgram (joinProgram b r) f).auxiliaryStorage = _
  rw [h₃, hj, h₂, h₁, hb, hp, hq, hf]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
  ring

theorem sharp_one_root_source_bounds [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneRootSourceBounds (R := R) (S := S) (κ := κ) := by
  intro model data
  have h := sharp_one_root_program_counts model data
  rw [h.2.1, h.2.2]
  unfold rootAdditionTable rootFixedTable
  constructor
  · nlinarith
  · have hd : model.dimension ≤ model.dimension ^ 2 := by nlinarith [model.dimension_pos]
    have hm := Nat.mul_le_mul_left (3 * Fintype.card κ) hd
    nlinarith only [hm]

theorem sharp_one_root_kappa_bounds [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneRootKappaBounds (R := R) (S := S) (κ := κ) := by
  intro model data β hβ
  have hm : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr ⟨data.pivot⟩
  have ht := root_table_bound model.dimension β (Fintype.card κ) model.dimension_pos hβ hm
  have h := sharp_one_root_source_bounds model data
  exact ⟨h.1.trans (Nat.add_le_add_right ht.1 _), h.2.trans (Nat.add_le_add_right ht.2 _)⟩

theorem sharp_one_root_program_separated [Fintype κ] [DecidableEq κ] :
    Statements.SharpOneRootProgramSeparated (R := R) (S := S) (κ := κ) := by
  intro model data hchild
  let b := sharpBProgram data.pivot data.parameter data.weights
  let p := sharpOneOperandProgram (κ := κ) model data.unit data.root
  let q := sharpOneProjectionProgram (κ := κ) model data.projectionZero data.projectionOne
  let r := sharpOneRootRecursiveProgram model data
  let f := sharpOneRootFinalProgram (R := R) (κ := κ)
  have hprep := sharp_one_operand_program_correct (κ := κ) model data.unit data.root
  have hp := (sharp_one_operand_program_resources (κ := κ) model data.unit data.root).1
  have hpc := compose_separated_pre_linear p data.child (sharpOneOperandVectorMap model data.unit data.root)
    (sharpOneOperandVectorMap model data.unit data.root) hp hchild hprep
  have hr : r.SeparatedProducts := compose_separated_post_linear (composeProgram p data.child) q hpc
    (sharp_one_projection_correct (κ := κ) model data.projectionZero data.projectionOne).2.1
  have hj := join_program_separated b r (sharp_b_program_separated data.pivot data.parameter data.weights) hr
  exact compose_separated_post_linear (joinProgram b r) f hj (sharp_one_root_final_correct (R := R) (κ := κ)).2.1

end MachineProofs.CayleyDickson.Proofs
