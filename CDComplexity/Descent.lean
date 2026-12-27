import CDComplexity.Trilinear
import proofs.LoopAlgebras.Coefficients

/-!
# Descent of trilinear rank

Use the same quadratic coefficient algebra as the loop algorithms. The
three-product identity for multiplication lets the real projection of
a simple trilinear tensor descend at cost three, improving the factor
four in Proposition 4.8. No division is used for this step.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs
variable {R S I J K : Type*} [CommRing R] [CommRing S] [Algebra R S] {r : ℕ}

/-- Extend each coordinate along the structure map. -/
def incl (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (I : Type*) :
    (I → R) →ₗ[R] (I → S) where
  toFun x := algebraMap R S ∘ x
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp [Algebra.smul_def]

abbrev Quad (R : Type*) [CommRing R] := LoopCoefficientAlgebra R

theorem root_sq : (loopCoefficientRoot (R := R))^2 = -1 := by
  rw [sq, loop_coefficient_properties.1, map_neg, map_one]

@[simp] theorem real_incl (r : R) :
    loopCoefficientReal (algebraMap R (Quad R) r) = r := by
  simpa using (loop_coefficient_properties.2.2 r 0).1

/-- Pair the three fixed output weights of the quadratic multiplication
algorithm with the third input. -/
theorem project_three (x y z : Quad R) :
    loopCoefficientReal (x*y*z) =
      x.re * y.re * (z.re + z.im) + x.im * y.im * (z.im - z.re) -
      (x.re+x.im) * (y.re+y.im) * z.im := by
  change (x*y*z).re = _
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

def reRow (a : (I → Quad R) →ₗ[Quad R] Quad R) : (I → R) →ₗ[R] R :=
  loopCoefficientReal.comp ((a.restrictScalars R).comp (incl R (Quad R) I))

def imRow (a : (I → Quad R) →ₗ[Quad R] Quad R) : (I → R) →ₗ[R] R :=
  loopCoefficientImaginary.comp ((a.restrictScalars R).comp (incl R (Quad R) I))

/-- Descent for arbitrary coordinate sets, including empty sets. -/
theorem TriRankLE.descend {f : (I → R) → (J → R) → (K → R) → R}
    {g : (I → Quad R) → (J → Quad R) → (K → Quad R) → Quad R}
    (hg : TriRankLE g r)
    (h : ∀ x y z, algebraMap R (Quad R) (f x y z) =
      g (algebraMap R (Quad R) ∘ x) (algebraMap R (Quad R) ∘ y) (algebraMap R (Quad R) ∘ z)) :
    TriRankLE f (3*r) := by
  obtain ⟨a,b,c,hg⟩ := hg
  have hj (i : Fin r) : TriRankLE
      (fun x y z => loopCoefficientReal (a i (incl R (Quad R) I x) *
        b i (incl R (Quad R) J y) * c i (incl R (Quad R) K z))) 3 := by
    refine (((TriRankLE.pure (reRow (a i)) (reRow (b i)) (reRow (c i) + imRow (c i))).add
      (TriRankLE.pure (imRow (a i)) (imRow (b i)) (imRow (c i) - reRow (c i)))).sub
        (TriRankLE.pure (reRow (a i) + imRow (a i)) (reRow (b i) + imRow (b i))
          (imRow (c i)))).congr ?_
    intro x y z
    rw [project_three]
    rfl
  rw [mul_comm, ← Fintype.card_fin r]
  refine (TriRankLE.sum hj).congr ?_
  intro x y z
  rw [← map_sum, ← hg, ← real_incl (f x y z), h]
  rfl

open Classical

/-- Parameter d of Proposition 4.8. -/
def rootDegree (R : Type*) [CommRing R] : ℕ := if ∃ ι : R, ι^2 = -1 then 1 else 2

/-- A uniform choice of descent cost for a single simple tensor. -/
def descentCost (R : Type*) [CommRing R] : ℕ := if ∃ ι : R, ι^2 = -1 then 1 else 3

theorem cost_le_square (R : Type*) [CommRing R] : descentCost R ≤ rootDegree R ^ 2 := by
  unfold descentCost rootDegree
  split <;> decide

theorem cost_le_three (R : Type*) [CommRing R] : descentCost R ≤ 3 := by
  unfold descentCost
  split <;> decide

end CDComplexity
