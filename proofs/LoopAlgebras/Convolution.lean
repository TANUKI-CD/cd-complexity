module

public import specs.LoopAlgebras.Basic
public import proofs.«2609.11588».Basic
public import Mathlib.Data.Fintype.BigOperators

/-! Coordinate proofs for the elementary abelian group-algebra product,
with statements in `specs/LoopAlgebras/Basic.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem xor_solve : Statements.XorSolve := by
  intro n p q k
  have hc (a b : Index n) : xorIndex a (xorIndex a b) = b := by
    funext i
    cases ha : a i <;> cases hb : b i <;> simp [xorIndex, ha, hb]
  constructor
  · intro h
    rw [← h, hc]
  · intro h
    rw [h, hc]

theorem xor_cons : Statements.XorCons := by
  intro n a b p q
  funext i
  cases i using Fin.cases <;> simp [xorIndex]

theorem bit_sum : Statements.BitSum (R := R) := by
  intro n f
  have h := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f
  change (∑ p : Bool × Index n, f (Fin.cons p.1 p.2)) = ∑ p : Index (n + 1), f p at h
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, add_comm] using h.symm

theorem xor_product_single : Statements.XorProductSingle (R := R) := by
  intro n x y
  funext k
  simp [xorProduct, xor_solve]

theorem xor_product_doubling : Statements.XorProductDoubling (R := R) := by
  intro n x y
  apply CayleyDickson.Proofs.halves_ext n <;> funext i
  all_goals
    simp only [xor_product_single, CayleyDickson.left, CayleyDickson.right]
    rw [bit_sum]
    simp [xor_cons, CayleyDickson.pair]

end MachineProofs.LoopAlgebras.Proofs
