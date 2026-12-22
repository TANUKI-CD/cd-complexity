module

public import proofs.LoopAlgebras.CentralAlgorithm

/-! Theorems A and B of the updated loop-algebra manuscript: actual
scalar multiplication programs, their correctness, and uniform arithmetic
and auxiliary-storage bounds. All subroutine contracts are discharged. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic Arithmetic.Proofs

universe u
variable {R : Type u} [CommRing R]

theorem quasilinear_loop_multiplication : Statements.QuasilinearLoopMultiplication (R := R) := by
  exact loop_resources_from_standard_cd standard_cd_resources

theorem quasilinear_central_multiplication : Statements.QuasilinearCentralMultiplication (R := R) := by
  intro htwo
  obtain ⟨half,hh⟩ : ∃ half : R, half*2=1 := by
    obtain ⟨u,hu⟩ := htwo
    exact ⟨↑u⁻¹,by rw [← hu]; exact u.inv_mul⟩
  obtain ⟨Ct,Cs,h⟩ := standard_scalar_schedules (R := R) htwo
  refine ⟨Ct*Ct+Ct+16,2*Cs+24,?_⟩
  intro n m hn hm
  obtain ⟨p,hp,hpc,htp,hsp⟩ := h n hn
  obtain ⟨q,hq,hqc,htq,hsq⟩ := h m hm
  have hc := central_program_correct half hh n m p q hpc.2.1 hp hq
  refine ⟨centralProgram half n m p q,hc.1,?_,?_⟩
  · rw [hc.2.1]
    have hparts := program_cost_parts p
    have hell : p.additions+p.fixedScalarProducts ≤ p.cost := by omega
    have hprod := variable_products_le_cost (R := R) p
    have hlinear := Nat.mul_le_mul_left (2^m) (hell.trans htp)
    have hmul := Nat.mul_le_mul (hprod.trans htp) htq
    have hnm : n+m ≤ 2*n*m := by nlinarith
    have hnprod : n ≤ n*m := by nlinarith
    have hnmpos : 1 ≤ n*m := by nlinarith
    have hl := Nat.mul_le_mul_right (Ct*(2^n*2^m)) hnprod
    have ho := Nat.mul_le_mul_right (3*(2^n*2^m)) hnm
    have hd := Nat.mul_le_mul_right (10*(2^n*2^m)) hnmpos
    nlinarith
  · have hNn : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
    have hNm : 1 ≤ 2^m := Nat.one_le_pow _ _ (by decide)
    have hD : 2^m ≤ 2^n*2^m := by nlinarith
    have houter := Nat.mul_le_mul_right (2^m) hsp
    have hinner := hsq.trans (Nat.mul_le_mul_left Cs hD)
    exact hc.2.2.trans (by nlinarith)

end MachineProofs.LoopAlgebras.Proofs
