import CDComplexity.Endpoint.Values
import CDComplexity.Parameters

/-!
# Evaluating all the outputs of a joint program

Select the wires once, before substituting the values of the inputs.
The converse uses the identity test over a rational algebra.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki.StraightLine MvPolynomial
open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras

variable {R : Type*} [CommRing R] [Algebra ℚ R] {m n J d : ℕ}

private theorem wire_iff (P : Program R d m) (o : Fin m) (f : MvPolynomial (Fin d) R) :
    P.run (X : Fin d → MvPolynomial _ R) o = f ↔
    ∀ x : Fin d → R, P.run x o = aeval x f := by
  have he (x : Fin d → R) :
      aeval x (P.run (X : Fin d → MvPolynomial _ R) o) = P.run x o := by
    rw [Program.run_algHom,show aeval x ∘ X = x by ext; simp]
  exact ⟨fun h x => by rw [← h,he],fun h =>
    Endpoint.polynomial_ext fun x => (he x).trans (h x)⟩

theorem products_iff_pointwise {I : ProductInputs n J d} {P : Program R d m} :
    ComputesProducts P I ↔
      ∃ out : Fin J → Index n → Fin m, ∀ (x : Fin d → R) j r,
        P.run x (out j r) = product n (fun p => x (I.first (j,p)))
          (fun q => (I.second (j,q)).elim 1 x) r := by
  have he (x : Fin d → R) (j : Fin J) (r : Index n) :
      aeval (R := R) x (product n (fun p => X (I.first (j,p)))
        (fun q => (I.second (j,q)).elim 1 X) r) =
      product n (fun p => x (I.first (j,p)))
        (fun q => (I.second (j,q)).elim 1 x) r := by
    rw [← AlgHom.coe_toRingHom,map_product]
    simp only [AlgHom.coe_toRingHom,Function.comp_def,aeval_X]
    congr 2
    funext q
    cases I.second (j,q) <;> simp
  constructor
  · intro h
    choose out ho using h
    exact ⟨out,fun x j r => ((wire_iff P _ _).mp (ho j r) x).trans (he x j r)⟩
  · rintro ⟨out,h⟩ j r
    exact ⟨out j r,(wire_iff P _ _).mpr fun x => (h x j r).trans (he x j r).symm⟩

theorem parameter_iff_pointwise {μ : ℕ → R} {P : Program R (J*2^n+J*2^n) m} :
    ComputesParameterized μ n J P ↔
      ∃ out : Fin J → Index n → Fin m, ∀ (x : Fin (J*2^n+J*2^n) → R) j r,
        P.run x (out j r) = multiply μ n
          (fun p => x (finSumFinEquiv (.inl (batchIndex n J (j,p)))))
          (fun q => x (finSumFinEquiv (.inr (batchIndex n J (j,q))))) r := by
  have he (x : Fin (J*2^n+J*2^n) → R) (j : Fin J) (r : Index n) :
      aeval x (multiply (fun k => C (μ k)) n
        (fun p => X (finSumFinEquiv (.inl (batchIndex n J (j,p)))))
        (fun q => X (finSumFinEquiv (.inr (batchIndex n J (j,q))))) r) =
      multiply μ n (fun p => x (finSumFinEquiv (.inl (batchIndex n J (j,p)))))
        (fun q => x (finSumFinEquiv (.inr (batchIndex n J (j,q))))) r := by
    have h := congrFun (MachineProofs.CayleyDickson.Proofs.map_multiply
      (aeval x).toRingHom (fun k => C (μ k)) n
      (fun p => X (finSumFinEquiv (.inl (batchIndex n J (j,p)))))
      (fun q => X (finSumFinEquiv (.inr (batchIndex n J (j,q)))))) r
    refine h.trans ?_
    congr 2
    · funext k
      simp
    · funext p
      simp [mapCoefficients]
    · funext q
      simp [mapCoefficients]
  constructor
  · intro h
    choose out ho using h
    exact ⟨out,fun x j r => ((wire_iff P _ _).mp (ho j r) x).trans (he x j r)⟩
  · rintro ⟨out,h⟩ j r
    exact ⟨out j r,(wire_iff P _ _).mpr fun x => (h x j r).trans (he x j r).symm⟩

end CDComplexity
