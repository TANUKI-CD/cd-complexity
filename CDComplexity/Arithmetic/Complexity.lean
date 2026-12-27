import CDComplexity.Arithmetic.Steps
import CDComplexity.Loops
import OpenTanuki.Complexity.BilinearRank

/-!
# Arithmetic complexity of the three tensors

We use the minimum total cost of computing the formal output
polynomials of the Open TANUKI tensor. In particular a minimizing
program can be used on inputs in any commutative algebra.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open OpenTanuki StraightLine Set MvPolynomial
open MachineProofs.LoopAlgebras MachineProofs.CayleyDickson

variable {I J R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {m n k c : ℕ}

/-- Arithmetic complexity as in Section 2. -/
def arith (T : Tensor m n k R) : ℕ := totalComplexity T.bilinearPolynomial

theorem arith_realized (T : Tensor m n k R) :
    ComputableWithin Costs.total T.bilinearPolynomial (arith T) := by
  obtain ⟨_,P,out,hP,_⟩ :=
    computableWithin_of_decomposition (Decomposition.canonical T)
  exact (complexity_le_iff ⟨_,_,P,out,hP,le_refl (P.cost Costs.total)⟩).mp le_rfl

theorem arith_le_iff (T : Tensor m n k R) :
    arith T ≤ c ↔ Steps R (range X) c (range T.bilinearPolynomial) := by
  rw [← Steps.computable_iff]
  exact complexity_le_iff ⟨_,arith_realized T⟩

/-- A formal circuit can be reused with arbitrary available arguments. -/
theorem arith_apply (T : Tensor m m k R) (U : Tensor m m k A)
    (hm : (fun i j o => algebraMap R A (T i j o)) = U)
    (e : I ≃ Fin m) (d : J ≃ Fin k)
    (f : (I → A) → (I → A) → J → A)
    (he : ∀ x y o, U.eval x y (d o) = f (x ∘ e) (y ∘ e) o)
    (x y : I → A) :
    Steps R (range x ∪ range y) (arith T) (range (f x y)) := by
  have h := Steps.ofComputable (arith_realized T) (Fin.append (x ∘ e.symm) (y ∘ e.symm))
  refine (h.weaken ?_).outputs ?_
  · rintro _ ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨e.symm i, by simp⟩
    | right i => exact Or.inr ⟨e.symm i, by simp only [Fin.append_right,Function.comp_apply]⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨d i, ?_⟩
    simp only [Function.comp_apply, Tensor.aeval_bilinearPolynomial, hm, he,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

abbrev Formal (R : Type*) [CommRing R] (m : ℕ) := MvPolynomial (Fin (m+m)) R

theorem arith_upper (T : Tensor m m k R) (U : Tensor m m k (Formal R m))
    (hm : (fun i j o => algebraMap R (Formal R m) (T i j o)) = U)
    (e : I ≃ Fin m) (d : J ≃ Fin k)
    (f : (I → Formal R m) → (I → Formal R m) → J → Formal R m)
    (he : ∀ x y o, U.eval x y (d o) = f (x ∘ e) (y ∘ e) o)
    (h : ∀ x y, Steps R (range x ∪ range y) c (range (f x y))) :
    arith T ≤ c := by
  let a : Fin m → Formal R m := fun i => X (Fin.castAdd m i)
  let b : Fin m → Formal R m := fun i => X (Fin.natAdd m i)
  apply (arith_le_iff T).mpr
  refine ((h (a ∘ e) (b ∘ e)).weaken
    (union_subset (range_comp_subset_range _ _ |>.trans ?_)
      (range_comp_subset_range _ _ |>.trans ?_))).outputs ?_
  · exact range_comp_subset_range (Fin.castAdd m) X
  · exact range_comp_subset_range (Fin.natAdd m) X
  · rintro _ ⟨i,rfl⟩
    refine ⟨d.symm i, ?_⟩
    rw [← he, Equiv.apply_symm_apply, ← hm]
    rfl

abbrev cdArith (R : Type*) [CommRing R] (n : ℕ) := arith (Tensor.cayleyDickson R n)
abbrev omegaArith (R : Type*) [CommRing R] (n : ℕ) := arith (omegaTensor R n)
abbrev loopArith (R : Type*) [CommRing R] (n : ℕ) := arith (loopTensor R n)

theorem cd_apply (R : Type*) [CommRing R] [Algebra R A] (x y : Coordinates A n) :
    Steps R (range x ∪ range y) (cdArith R n) (range (product n x y)) :=
  arith_apply _ _ (cdTensor_map (algebraMap R A) n)
    (enumWord n) (enumWord n) (product n) cdTensor_eval x y

theorem omega_apply (R : Type*) [CommRing R] [Algebra R A] (x y : Coordinates A n) :
    Steps R (range x ∪ range y) (omegaArith R n) (range (omegaMap x y)) :=
  arith_apply _ _ (omegaTensor_map (algebraMap R A) n)
    (enumWord n) (enumNode n) omegaMap omegaTensor_eval x y

theorem loop_apply (R : Type*) [CommRing R] [Algebra R A] (x y : LoopCoordinates A n) :
    Steps R (range x ∪ range y) (loopArith R n) (range (loopProduct n x y)) :=
  arith_apply _ _ (loopTensor_map (algebraMap R A) n)
    (enumLoop n) (enumLoop n) (loopProduct n) loopTensor_eval x y

theorem cd_upper (h : ∀ x y : Coordinates (Formal R (2^n)) n,
    Steps R (range x ∪ range y) c (range (product n x y))) : cdArith R n ≤ c :=
  arith_upper _ _ (cdTensor_map _ n) (enumWord n) (enumWord n) (product n) cdTensor_eval h

theorem omega_upper (h : ∀ x y : Coordinates (Formal R (2^n)) n,
    Steps R (range x ∪ range y) c (range (omegaMap x y))) : omegaArith R n ≤ c :=
  arith_upper _ _ (omegaTensor_map _ n) (enumWord n) (enumNode n) omegaMap omegaTensor_eval h

theorem loop_upper (h : ∀ x y : LoopCoordinates (Formal R (2*2^n)) n,
    Steps R (range x ∪ range y) c (range (loopProduct n x y))) : loopArith R n ≤ c :=
  arith_upper _ _ (loopTensor_map _ n) (enumLoop n) (enumLoop n) (loopProduct n) loopTensor_eval h

end CDComplexity
