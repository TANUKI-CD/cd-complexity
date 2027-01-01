import CDComplexity.Endpoint.Rescale
import CDComplexity.Arithmetic.Complexity
import CDComplexity.Parameters

/-!
# Programs for several products

The standard inputs of Theorem A can be shared on the right.
For the independent inputs of Remark 3.5 we allow any doubling
parameters which are units and squares up to sign.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MvPolynomial MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open OpenTanuki.StraightLine

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {μ : ℕ → R} {n d : ℕ}

theorem Endpoint.parameter_steps (hu : ∀ k, 1 ≤ k → k ≤ n → IsUnit (μ k))
    (hs : ∀ k, 1 ≤ k → k ≤ n → ∃ a : R, a^2 = -μ k ∨ a^2 = μ k)
    (x y : Coordinates A n) :
    Steps R (range x ∪ range y) (6*(cdArith R n+6*2^n))
      (range (multiply (fun k => algebraMap R A (μ k)) n x y)) := by
  let φ := algebraMap A (Quad A)
  let S := liftInputs (range x ∪ range y)
  let ι := loopCoefficientRoot (R := A)
  have hi : ι^2 = -1 := root_sq
  have hr : ι ∈ S := Or.inr rfl
  obtain ⟨t,t',ht⟩ := choose_scales hi hu hs
  have hx : range (φ ∘ x) ⊆ S := by
    rintro _ ⟨p,rfl⟩
    exact Or.inl ⟨x p,Or.inl (mem_range_self _),rfl⟩
  have hy : range (φ ∘ y) ⊆ S := by
    rintro _ ⟨p,rfl⟩
    exact Or.inl ⟨y p,Or.inr (mem_range_self _),rfl⟩
  have st (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) := (ht k hk hn).1
  have pair := (scale_steps hi hr st hx).join (scale_steps hi hr st hy)
  let u := multiply (fun k => algebraMap R A (μ k)) n x y
  have hm : product n (rescaleTower t n (φ ∘ x)) (rescaleTower t n (φ ∘ y)) =
      rescaleTower t n (φ ∘ u) := by
    change _ = rescaleTower t n (mapCoefficients φ n u)
    unfold u
    rw [MachineProofs.CayleyDickson.Proofs.map_multiply]
    exact (MachineProofs.CayleyDickson.Proofs.rescale_tower_multiply t _
      (fun _ => -1) n (fun k hk hn => (ht k hk hn).2.2.1) _ _).symm
  have hp := pair.thenDo (cd_apply R _ _)
  rw [hm] at hp
  have inv (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) := (ht k hk hn).2.2.2
  have h := hp.chain (scale_steps hi (Or.inl hr)
    (fun k hk hn => (ht k hk hn).2.1) subset_union_right)
  rw [MachineProofs.CayleyDickson.Proofs.rescale_tower_inverse _ _ _ inv,range_comp] at h
  exact h.project.mono (by omega)

theorem parameter_program (hu : ∀ k, 1 ≤ k → k ≤ n → IsUnit (μ k))
    (hs : ∀ k, 1 ≤ k → k ≤ n → ∃ a : R, a^2 = -μ k ∨ a^2 = μ k) (J : ℕ) :
    ∃ m, ∃ P : Program R (J * 2^n + J * 2^n) m, ComputesParameterized μ n J P ∧
      P.cost Costs.total ≤ J * (6*(cdArith R n+6*2^n)) := by
  let X' : Fin (J*2^n+J*2^n) → Formal R (J*2^n) := X
  let x := fun (j : Fin J) (p : Index n) => X' (finSumFinEquiv (.inl (batchIndex n J (j,p))))
  let y := fun (j : Fin J) (p : Index n) => X' (finSumFinEquiv (.inr (batchIndex n J (j,p))))
  have h := Steps.gather _ fun j : Fin J =>
    (Endpoint.parameter_steps hu hs (x j) (y j)).weaken (U := range X')
      (union_subset (by rintro _ ⟨p,rfl⟩; exact mem_range_self _)
        (by rintro _ ⟨p,rfl⟩; exact mem_range_self _))
  rw [Fintype.card_fin] at h
  obtain ⟨_,P,hP,h⟩ := h.program
  exact ⟨_,P,fun j r => h (mem_iUnion.mpr ⟨j,mem_range_self r⟩),hP⟩

theorem products_program (R : Type*) [CommRing R] {J : ℕ} (I : ProductInputs n J d) :
    ∃ m, ∃ P : Program R d m, ComputesProducts P I ∧ P.cost Costs.total ≤ J * cdArith R n := by
  let X' : Fin d → MvPolynomial (Fin d) R := X
  let x := fun (j : Fin J) (p : Index n) => X' (I.first (j,p))
  let y := fun (j : Fin J) (p : Index n) => (I.second (j,p)).elim 1 X'
  have h := Steps.gather _ fun j : Fin J =>
    (cd_apply R (x j) (y j)).weaken (U := range X' ∪ {1})
      (union_subset (by rintro _ ⟨p,rfl⟩; exact Or.inl (mem_range_self _))
        (by rintro _ ⟨p,rfl⟩
            unfold y
            cases I.second (j,p)
            · exact Or.inr rfl
            · exact Or.inl (mem_range_self _)))
  rw [Fintype.card_fin] at h
  have hc := (Steps.one (R := R) (S := range X')).chain h
  rw [zero_add] at hc
  obtain ⟨_,P,hP,h⟩ := hc.program
  exact ⟨_,P,fun j r => h (mem_iUnion.mpr ⟨j,mem_range_self r⟩),hP⟩

end CDComplexity
