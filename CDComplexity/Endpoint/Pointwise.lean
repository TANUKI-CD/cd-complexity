import CDComplexity.Endpoint.Values

/-!
# The original arithmetic minima on ordinary inputs

The two operands vary independently and a fixed list of output wires
must return all coordinates for every pair. These equivalences give
the same upper and lower bounds for this pointwise specification.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki StraightLine MachineProofs.CayleyDickson MachineProofs.LoopAlgebras

variable {R : Type*} [CommRing R] {n k c : ℕ}

theorem Endpoint.pointwise_of_test {I : Type*} (T : Tensor k k k R) (e : I ≃ Fin k)
    (f : (I → R) → (I → R) → I → R)
    (he : ∀ x y i, T.eval x y (e i) = f (x ∘ e) (y ∘ e) i)
    (test : ∀ {m} (P : Program R (k+k) m), P.cost Costs.total ≤ c → ∀ out : Fin k → Fin m,
      (∀ x : Fin (k+k) → R, ∀ i, P.run x (out i) = MvPolynomial.aeval x (T.bilinearPolynomial i)) →
      arith T ≤ c) :
    arith T ≤ c ↔
      ∃ m, ∃ P : Program R (k+k) m, P.cost Costs.total ≤ c ∧ ∃ out : I → Fin m,
        ∀ (x y : I → R) i, P.run (Fin.append (x ∘ e.symm) (y ∘ e.symm)) (out i) = f x y i := by
  have ha (x y : Fin k → R) (i : I) :
      MvPolynomial.aeval (Fin.append x y) (T.bilinearPolynomial (e i)) = f (x ∘ e) (y ∘ e) i := by
    rw [Tensor.aeval_bilinearPolynomial]
    exact he x y i
  constructor
  · intro hc
    obtain ⟨m,P,o,h,hp⟩ := arith_realized T
    refine ⟨m,P,hp.trans hc,o ∘ e,fun x y i => ?_⟩
    rw [Function.comp_apply,h.run_eq,ha]
    simp [Function.comp_assoc]
  · rintro ⟨m,P,hp,o,h⟩
    refine test P hp (o ∘ e.symm) ?_
    intro z j
    obtain ⟨i,rfl⟩ := e.surjective j
    let x := z ∘ Fin.castAdd k
    let y := z ∘ Fin.natAdd k
    have hz : z = Fin.append x y := by
      funext a
      induction a using Fin.addCases with
      | left a => rw [Fin.append_left];rfl
      | right a => rw [Fin.append_right];rfl
    rw [hz,ha,Function.comp_apply,Equiv.symm_apply_apply]
    simpa [Function.comp_assoc] using h (x ∘ e) (y ∘ e) i

variable [Algebra ℚ R]

private theorem pointwise {I : Type*} (T : Tensor k k k R) (e : I ≃ Fin k)
    (f : (I → R) → (I → R) → I → R)
    (he : ∀ x y i, T.eval x y (e i) = f (x ∘ e) (y ∘ e) i) :
    arith T ≤ c ↔
      ∃ m, ∃ P : Program R (k+k) m, P.cost Costs.total ≤ c ∧ ∃ out : I → Fin m,
        ∀ (x y : I → R) i, P.run (Fin.append (x ∘ e.symm) (y ∘ e.symm)) (out i) = f x y i := by
  apply Endpoint.pointwise_of_test T e f he
  intro m P hp out h
  exact (complexity_le_cost ((Endpoint.computes_iff P out T.bilinearPolynomial).mpr h)).trans hp

/-- In particular, over ℝ the minimum counts all programs computing
the usual recursively doubled product on all real input pairs. -/
theorem cd_arith_iff_pointwise :
    cdArith R n ≤ c ↔
      ∃ m, ∃ P : Program R (2^n+2^n) m, P.cost Costs.total ≤ c ∧ ∃ out : Index n → Fin m,
        ∀ (x y : Coordinates R n) i, P.run (Fin.append (x ∘ (enumWord n).symm)
          (y ∘ (enumWord n).symm)) (out i) = product n x y i :=
  pointwise _ (enumWord n) (product n) cdTensor_eval

theorem loop_arith_iff_pointwise :
    loopArith R n ≤ c ↔
      ∃ m, ∃ P : Program R (2*2^n+2*2^n) m, P.cost Costs.total ≤ c ∧
        ∃ out : Bool × Index n → Fin m,
        ∀ (x y : LoopCoordinates R n) i, P.run (Fin.append (x ∘ (enumLoop n).symm)
          (y ∘ (enumLoop n).symm)) (out i) = loopProduct n x y i :=
  pointwise _ (enumLoop n) (loopProduct n) loopTensor_eval

end CDComplexity
