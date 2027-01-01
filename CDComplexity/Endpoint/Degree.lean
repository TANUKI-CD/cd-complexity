import CDComplexity.Endpoint.Interpolation
import CDComplexity.Endpoint.Specialize
import CDComplexity.Arithmetic.Complexity

/-!
# Comparing short programs on ordinary inputs

In c operations every wire has degree at most 2^c. Compare a program
to a minimizing formal one using the same degree bound on both.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open OpenTanuki StraightLine MvPolynomial

variable {R : Type*} [CommRing R] [Nontrivial R] {m n k t c : ℕ}

theorem wire_degree (P : Program R n m) (i : Fin m) :
    (P.run (X (R:=R)) i).totalDegree ≤ 2 ^ P.cost Costs.total := by
  induction P with
  | input => simp [Program.run,Program.cost]
  | step P ins ih =>
    induction i using Fin.lastCases with
    | cast i =>
      simp only [Program.run,Fin.snoc_castSucc,Program.cost]
      exact (ih i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
    | last =>
      simp only [Program.run,Fin.snoc_last,Program.cost]
      cases ins with
      | const a => simp [Instr.eval]
      | add i j =>
        exact (totalDegree_add _ _).trans ((max_le (ih i) (ih j)).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
      | sub i j =>
        exact (totalDegree_sub _ _).trans ((max_le (ih i) (ih j)).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
      | smul a i =>
        exact (totalDegree_smul_le a _).trans ((ih i).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
      | mul i j =>
        refine (totalDegree_mul _ _).trans ((Nat.add_le_add (ih i) (ih j)).trans ?_)
        simp [Instr.cost,Costs.total,pow_succ,mul_two]

theorem wire_eq (ht : UnitsTo R t) (P : Program R n m) (Q : Program R n k)
    (hp : P.cost Costs.total ≤ t) (hq : Q.cost Costs.total ≤ t) (i : Fin m) (j : Fin k)
    (he : ∀ x : Fin n → R, P.run x i = Q.run x j) : P.run (X (R:=R)) i = Q.run X j := by
  refine sub_eq_zero.mp (grid_zero ht ((totalDegree_sub _ _).trans
    (max_le ((wire_degree P i).trans (Nat.pow_le_pow_right (by decide) hp))
      ((wire_degree Q j).trans (Nat.pow_le_pow_right (by decide) hq)))) ?_)
  intro x
  change aeval x _ = (0 : R)
  rw [map_sub,Program.run_algHom,Program.run_algHom,show aeval x ∘ X = x by ext;simp,
    he x,sub_self]

theorem agrees (T : Tensor k k k R) (ht : UnitsTo R (arith T)) (P : Program R (k+k) m)
    (hp : P.cost Costs.total ≤ c) (out : Fin k → Fin m)
    (he : ∀ x : Fin (k+k) → R, ∀ i, P.run x (out i) = aeval x (T.bilinearPolynomial i)) :
    arith T ≤ c := by
  by_cases hc : arith T ≤ c
  · exact hc
  obtain ⟨_,Q,y,hy,hq⟩ := arith_realized T
  refine (complexity_le_cost (P := P) (f := T.bilinearPolynomial) (outs := out) ?_).trans hp
  intro i
  rw [← hy i]
  exact wire_eq ht P Q (hp.trans (le_of_not_ge hc)) hq _ _ (fun x =>
    (he x i).trans (hy.run_eq x i).symm)

end CDComplexity.Endpoint
