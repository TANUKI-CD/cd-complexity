import CDComplexity.Arithmetic.Derivative
import CDComplexity.Arithmetic.Complexity

/-!
# Reading a vector of outputs from a single polynomial

If a circuit computes the pairing with a fresh block of variables,
the gradient with respect to this block recovers all coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki StraightLine Set MvPolynomial Reverse TrivSqZeroExt
open MachineProofs.LoopAlgebras MachineProofs.CayleyDickson

variable {R : Type*} [CommRing R] {n m k c : ℕ}

def weightedOutputs (f : Fin k → MvPolynomial (Fin m) R) :
    MvPolynomial (Fin (m+k)) R :=
  ∑ i, X (Fin.natAdd m i) * aeval (X ∘ Fin.castAdd k) (f i)

private theorem coefficient {f : Fin k → MvPolynomial (Fin m) R}
    {P : Program R (m+k) n} {o : Fin n}
    (hp : P.run X o = weightedOutputs f) (i : Fin k) :
    (P.run (vary (Fin.append X 0) (Pi.single (Fin.natAdd m i) 1)) o).snd = f i := by
  let A := MvPolynomial (Fin m) R
  let v : Fin (m+k) → A := Fin.append X 0
  let d : Fin (m+k) → A := Pi.single (Fin.natAdd m i) 1
  let φ : MvPolynomial (Fin (m+k)) R →ₐ[R] Tangent A := aeval (vary v d)
  have e := congrArg φ hp
  rw [Program.run_algHom, show φ ∘ X = vary v d by funext j; simp [φ]] at e
  have he (p : A) : (φ (aeval (X ∘ Fin.castAdd k) p)).fst = p := by
    have h : (fstHom R A A).comp (φ.comp (aeval (X ∘ Fin.castAdd k))) = AlgHom.id R A := by
      ext j
      simp [φ,v]
      rfl
    exact DFunLike.congr_fun h p
  change (P.run (vary v d) o).snd = _
  rw [e, weightedOutputs, map_sum, snd_sum]
  simp only [map_mul, snd_mul, he, op_smul_eq_smul, smul_eq_mul, show ∀ j, φ (X j) =
    vary v d j from fun j => aeval_X _ _, vary_fst, vary_snd]
  simp [v,d,Pi.single_apply, mul_ite]

/-- Division-free Baur–Strassen readout in the total cost model. -/
theorem read_outputs (f : Fin k → MvPolynomial (Fin m) R)
    (h : Steps R (range X) c {weightedOutputs f}) :
    ComputableWithin Costs.total f (5*c) := by
  obtain ⟨n,P,hP,ho⟩ := h.program
  obtain ⟨o,hp⟩ := ho (mem_singleton _)
  let v : Fin (m+k) → MvPolynomial (Fin m) R := Fin.append X 0
  obtain ⟨w,hw,hd⟩ := gradient P v o
  have h0 : Steps R (range X) 0 (range v) := by
    refine (Steps.zero (S := range X) (R := R)).out ?_
    rintro _ ⟨j,rfl⟩
    induction j using Fin.addCases with
    | left j => exact Or.inl ⟨j,by simp [v]⟩
    | right j => exact Or.inr (by simp [v])
  apply Steps.computable
  refine ((h0.thenDo hw).mono (by omega : 0 + 5 * P.cost Costs.total ≤ 5*c)).outputs ?_
  rintro _ ⟨i,rfl⟩
  refine ⟨Fin.natAdd m i,?_⟩
  have e := (hd (Pi.single (Fin.natAdd m i) 1)).symm.trans (coefficient hp i)
  simpa [dot, Pi.single_apply, mul_ite] using e

abbrev Poly3 (R : Type*) [CommRing R] (m k : ℕ) := MvPolynomial (Fin (m+m+k)) R

theorem arith_of_pair {I J : Type*} [Fintype J] (T : Tensor m m k R)
    (U : Tensor m m k (Poly3 R m k))
    (hm : (fun i j o => algebraMap R (Poly3 R m k) (T i j o)) = U)
    (e : I ≃ Fin m) (d : J ≃ Fin k)
    (f : (I → Poly3 R m k) → (I → Poly3 R m k) → J → Poly3 R m k)
    (he : ∀ x y o, U.eval x y (d o) = f (x ∘ e) (y ∘ e) o)
    (h : ∀ x y z, Steps R (range x ∪ range y ∪ range z) c {∑ i, z i * f x y i}) :
    arith T ≤ 5*c := by
  apply Nat.sInf_le (s := {c | ComputableWithin Costs.total T.bilinearPolynomial c})
  apply read_outputs
  let v : Fin (m+m) → Poly3 R m k := X ∘ Fin.castAdd k
  let a := fun i : Fin m => v (Fin.castAdd m i)
  let b := fun i : Fin m => v (Fin.natAdd m i)
  let z := fun i => (X (Fin.natAdd (m+m) (d i)) : Poly3 R m k)
  have ha : weightedOutputs T.bilinearPolynomial =
      ∑ i, z i * f (a ∘ e) (b ∘ e) i := by
    rw [weightedOutputs, ← d.sum_comp]
    have hv : X ∘ Fin.castAdd k = Fin.append a b := by
      funext j
      induction j using Fin.addCases with
      | left j => simp [a,v]
      | right j => simp only [Fin.append_right]; rfl
    simp only [hv, Tensor.aeval_bilinearPolynomial,hm,he,z]
  rw [ha]
  refine (h _ _ _).weaken (union_subset (union_subset ?_ ?_) ?_)
  · rintro _ ⟨i,rfl⟩
    exact mem_range_self _
  · rintro _ ⟨i,rfl⟩
    exact mem_range_self _
  · rintro _ ⟨i,rfl⟩
    exact mem_range_self _

theorem omega_of_form (h : ∀ (x y : Coordinates (Poly3 R (2^n) (2^n-1)) n) w,
    Steps R (range x ∪ range y ∪ range w) c {omegaForm w x y}) :
    omegaArith R n ≤ 5*c :=
  arith_of_pair _ _ (omegaTensor_map _ n) (enumWord n) (enumNode n) omegaMap omegaTensor_eval h

theorem cd_of_triple (h : ∀ x y z : Coordinates (Poly3 R (2^n) (2^n)) n,
    Steps R (range x ∪ range y ∪ range z) c {triple x y z}) : cdArith R n ≤ 5*c := by
  apply arith_of_pair _ _ (cdTensor_map _ n) (enumWord n) (enumWord n) (product n) cdTensor_eval
  intro x y z
  simpa only [triple, form_sum, mul_comm] using h x y z

end CDComplexity
