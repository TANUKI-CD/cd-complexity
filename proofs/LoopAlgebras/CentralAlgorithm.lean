module

public import specs.LoopAlgebras.CentralAlgorithm
public import proofs.LoopAlgebras.Tensor
public import proofs.LoopAlgebras.ScalarSchedule
public import proofs.Arithmetic.RowPrograms
public import proofs.Arithmetic.Ports
public import Mathlib.Tactic

/-! Correctness of the actual signed and central-product programs,
their exact operation counts, and the full uniform Theorem B. -/

set_option autoImplicit false

public section
namespace MachineProofs.LoopAlgebras.Proofs
open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem central_signed_program_correct : Statements.CentralSignedProgramCorrect (R := R) := by
  intro n m p q hsep hp hq input
  obtain ⟨f,hf⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : R)) n
  obtain ⟨g,hg⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : R)) m
  have hp' : p.Computes (fun input => f (fun i => input (false,i)) (fun i => input (true,i))) := by
    simpa only [hf] using hp
  have hq' : q.Computes (fun input => g (fun i => input (false,i)) (fun i => input (true,i))) := by
    simpa only [hg] using hq
  have he := select_program_correct (rowProgram p q) (centralIndex n m) (centralIndex n m).symm input
  have hr := row_program_correct p q g hq' (fun j => input (j.1,centralIndex n m j.2))
  have hx := coefficient_program_correct p hsep f hp' g
    (fun p q => input (false,centralIndex n m (p,q)))
    (fun p q => input (true,centralIndex n m (p,q)))
  funext k
  refine (congrFun he k).trans ?_
  refine (congrFun hr ((centralIndex n m).symm k)).trans ?_
  exact (congrFun (congrFun hx ((centralIndex n m).symm k).1)
    ((centralIndex n m).symm k).2).trans (central_signed_extension n m f g hf hg (fun i => input (false,i)) (fun i => input (true,i)) k)

theorem central_signed_program_cost : Statements.CentralSignedProgramCost (R := R) := by
  intro n m p q
  rw [centralSignedProgram,(select_program_counts _ _ _).1,row_program_cost]
  simp

theorem central_signed_program_storage : Statements.CentralSignedProgramStorage (R := R) := by
  intro n m p q
  rw [centralSignedProgram,(select_program_counts _ _ _).2.2.2.2]
  have hs := row_program_storage p q
  simp only [Fintype.card_prod,index_cardinality] at hs ⊢
  nlinarith

theorem central_algorithm_correct : Statements.CentralAlgorithmCorrect (R := R) := by
  intro half hh n m x y
  have h := twisted_decomposition_multiplicative (n+m) (centralTwist n m) x y
  have hq : quotientCoordinates (centralLoopProduct n m x y) =
      xorProduct (n+m) (quotientCoordinates x) (quotientCoordinates y) := h.1
  have hd : evaluationCoordinates (centralLoopProduct n m x y) =
      centralSignedProduct n m (evaluationCoordinates x) (evaluationCoordinates y) := h.2
  change joinCoordinates half
    (hadamardProduct half (n+m) (quotientCoordinates x) (quotientCoordinates y))
    (centralSignedProduct n m (evaluationCoordinates x) (evaluationCoordinates y)) = _
  rw [hadamard_product_correct half hh,← hq,← hd]
  exact (decomposition_inverse half hh (n+m)).1 _

theorem central_program_correct : Statements.CentralProgramCorrect (R := R) := by
  intro half hh n m p q hsep hp hq
  have he := loop_program_evaluation half (n+m) (centralSignedProgram n m p q)
  have hc := central_signed_program_correct n m p q hsep hp hq
  have hM : (fun x y => (centralSignedProgram n m p q).run
      (fun j => if j.1 then y j.2 else x j.2)) = centralSignedProduct n m := by
    funext x y
    simpa using hc (fun j => if j.1 then y j.2 else x j.2)
  refine ⟨?_,?_,?_⟩
  · intro input
    have h := he.1 input
    rw [hM] at h
    exact h.trans (central_algorithm_correct half hh n m _ _)
  · rw [centralProgram,he.2.1,central_signed_program_cost,pow_add]
  · have hs := central_signed_program_storage n m p q
    rw [pow_add] at he
    change (loopProgram half (n+m) (centralSignedProgram n m p q)).auxiliaryStorage ≤ _
    exact he.2.2.trans (by nlinarith)


end MachineProofs.LoopAlgebras.Proofs
