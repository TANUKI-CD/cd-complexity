import CDComplexity.SmallPower.Columns
import CDComplexity.Arithmetic.Readout

/-!
# Applying the directed weighted adjacency matrix

Differentiate the scalar circuit in the last data array. The output at
(q,s) sums the contributions from the neighbours entering q in copy s.
Only the weights are shared between copies.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki.StraightLine MachineProofs.LoopAlgebras MvPolynomial Set
universe u v

variable {R : Type u} [CommRing R] {I : Type} [Fintype I] {L m c : ℕ}

/-- One program works for all weights and data, in any input order. -/
theorem CubeCircuit.adjacency (h : CubeCircuit R L I c)
    (e : ((Index L × Fin L) ⊕ (Index L × I)) ≃ Fin m) :
    ∃ n, ∃ P : Program R m n, P.cost Costs.total ≤ 5*c ∧
      ∃ out : Index L × I → Fin n,
        ∀ (A : Type v) [CommRing A] [Algebra R A] (w : Weights A L) (f : Data A L I) q,
          P.run (Sum.elim w f ∘ e.symm) (out q) = cubeMap w f q := by
  let k := Fintype.card (Index L × I)
  let d : Index L × I ≃ Fin k := Fintype.equivFin _
  let w : Weights (MvPolynomial (Fin m) R) L := fun i => X (e (.inl i))
  let x : Data (MvPolynomial (Fin m) R) L I := fun q => X (e (.inr q))
  let f := cubeMap w x ∘ d.symm
  have hf : ComputableWithin Costs.total f (5*c) := by
    apply read_outputs
    let B := MvPolynomial (Fin (m+k)) R
    let φ : MvPolynomial (Fin m) R →ₐ[R] B := aeval (X ∘ Fin.castAdd k)
    let y : Data B L I := fun q => X (Fin.natAdd m (d q))
    have he : weightedOutputs f = cube (φ ∘ w) (φ ∘ x) y := by
      rw [weightedOutputs,← d.sum_comp,cube_map,row_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm]
      simp only [y, f, cubeMap, Function.comp_apply, Equiv.symm_apply_apply, map_sum, map_mul]
      rfl
    rw [he]
    refine h B _ _ _ _ (fun i => ?_) (fun q => ?_) fun q => mem_range_self _
    · exact ⟨Fin.castAdd k (e (.inl i)), by simp [φ,w]⟩
    · exact ⟨Fin.castAdd k (e (.inr q)), by simp [φ,x]⟩
  obtain ⟨n,P,o,ho,hc⟩ := hf
  refine ⟨n,P,hc,o ∘ d,fun A _ _ a b q => ?_⟩
  rw [Function.comp_apply,ho.run_eq]
  simp [f,cubeMap,w,x]

/-- Simultaneously compute all entries of the weighted adjacency map
with arbitrary input weights and at least 2^L copies. -/
theorem cube_map_arithmetic_pos {α : ℝ} (hα : 0 < α) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : Type u) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ (L : ℕ) (I : Type) [Fintype I], 1 ≤ L → 2^L ≤ Fintype.card I →
        ∀ (m : ℕ) (e : ((Index L × Fin L) ⊕ (Index L × I)) ≃ Fin m),
          ∃ n, ∃ P : Program R m n,
            (P.cost Costs.total : ℝ) ≤ D * 2^L * Fintype.card I * (1+L:ℝ)^α ∧
            ∃ out : Index L × I → Fin n,
              ∀ (A : Type v) [CommRing A] [Algebra R A] (w : Weights A L) (f : Data A L I) q,
                P.run (Sum.elim w f ∘ e.symm) (out q) = cubeMap w f q := by
  obtain ⟨D,hD,h⟩ := cube_arithmetic_all_pos.{u} hα
  refine ⟨5*D,by positivity,?_⟩
  intro R _ _ h2 L I _ hL hI m e
  obtain ⟨c,hc,hd⟩ := h R h2 L I hL hI
  obtain ⟨n,P,hP,hout⟩ := hc.adjacency.{u,v} e
  refine ⟨n,P,(Nat.cast_le.mpr hP).trans ?_,hout⟩
  push_cast
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hd) (by norm_num)

end CDComplexity
