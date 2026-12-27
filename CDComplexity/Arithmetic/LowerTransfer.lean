import CDComplexity.Arithmetic.Complexity
import CDComplexity.LowerReduction

/-!
# Arithmetic lower bounds for both algebras

The fixed multiplier admits a zero-cost specialization in the loop
basis. Put the input in the positive coordinates, and fix the right
operand to have values 1 on the positive and −1 on the negative basis
elements. The desired coordinates are already output wires.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MvPolynomial MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.CayleyDickson.Proofs MachineProofs.LoopAlgebras.Proofs

universe u
variable {R : Type u} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
  {n s : ℕ}

def positivePart (x : Coordinates A n) : LoopCoordinates A n :=
  fun p => if p.1 then 0 else x p.2

def signs (A : Type*) [CommRing A] (n : ℕ) : LoopCoordinates A n :=
  fun p => if p.1 then -1 else 1

theorem loop_restrict {half : A} (hh : half * 2 = 1) (x : Coordinates A n) (p : Index n) :
    loopProduct n (positivePart x) (signs A n) (false,p) = product n x 1 p := by
  have hz : quotientCoordinates (signs A n) = 0 := by
    funext i
    simp [quotientCoordinates, signs]
  have hx : evaluationCoordinates (positivePart x) = x := by
    funext i
    simp [evaluationCoordinates, positivePart]
  have hy : evaluationCoordinates (signs A n) = (2:A) • (1 : Coordinates A n) := by
    funext i
    simp [evaluationCoordinates, signs, one_add_one_eq_two]
  obtain ⟨hc,hd⟩ := decomposition_multiplicative n (positivePart x) (signs A n)
  rw [hz] at hc
  rw [hx,hy,multiply_smul] at hd
  rw [← (decomposition_inverse half hh n).1 (loopProduct n _ _),hc,hd]
  simp [joinCoordinates, xorProduct, ← mul_assoc, hh, product]

theorem loop_fixed (htwo : IsUnit (2:R)) (x : Coordinates A n) :
    Steps R (range x) (loopArith R n) (range (product n x 1)) := by
  obtain ⟨half,hh⟩ := exists_half htwo
  have hn : Steps R (range x) 0 {(-1:A)} := by simpa using
    (Steps.lit (S := range x) (-1:R))
  have h := ((Steps.zero (R := R) (S := range x)).join .one).join hn
  have hg := loop_apply R (positivePart x) (signs A n)
  rw [← zero_add (loopArith R n)]
  refine h.chain ((hg.weaken ?_).outputs ?_)
  · apply union_subset
    · rintro _ ⟨p,rfl⟩
      unfold positivePart
      split
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inl (mem_range_self _)
    · rintro _ ⟨p,rfl⟩
      unfold signs
      split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr rfl))
  · rintro _ ⟨p,rfl⟩
    exact ⟨(false,p), loop_restrict (map_half (algebraMap R A) hh) x p⟩

theorem cd_fixed (R : Type*) [CommRing R] [Algebra R A] (x : Coordinates A n) :
    Steps R (range x) (cdArith R n) (range (product n x 1)) := by
  rw [← zero_add (cdArith R n)]
  refine (Steps.one (R := R) (S := range x)).chain ((cd_apply R x 1).weaken ?_)
  exact union_subset_union_right _ (by rintro _ ⟨i,rfl⟩; rfl)

variable {c : ℝ}

theorem fixed_arith_lower_of_walsh [Nontrivial R] (hc : WalshLowerAt.{u} 1 c) (hcpos : 0 < c)
    (h2 : IsUnit (2:R)) (hn : 3 ≤ n)
    (h : ∀ x : Coordinates (MvPolynomial (Fin (2^n)) R) n,
      Steps R (range x) s (range (product n x 1))) :
    c / (4 * Real.sqrt 3) * 2^n * Real.sqrt n ≤ s := by
  have hs := h (X ∘ enumWord n)
  obtain ⟨_,P,hP,h⟩ := (hs.weaken (range_comp_subset_range (enumWord n) X)).toProgram
  exact (fixed_multiplier_lower_of_walsh hc hcpos h2 hn (P := P) (fun _ r => h r)).trans
    (Nat.cast_le.mpr hP)

theorem cd_arith_lower_of_walsh [Nontrivial R] (hc : WalshLowerAt.{u} 1 c) (hcpos : 0 < c)
    (h2 : IsUnit (2:R)) (hn : 3 ≤ n) :
    c / (4 * Real.sqrt 3) * 2^n * Real.sqrt n ≤ cdArith R n :=
  fixed_arith_lower_of_walsh hc hcpos h2 hn (cd_fixed R)

theorem loop_arith_lower_of_walsh [Nontrivial R] (hc : WalshLowerAt.{u} 1 c) (hcpos : 0 < c)
    (h2 : IsUnit (2:R)) (hn : 3 ≤ n) :
    c / (4 * Real.sqrt 3) * 2^n * Real.sqrt n ≤ loopArith R n :=
  fixed_arith_lower_of_walsh hc hcpos h2 hn (loop_fixed h2)

end CDComplexity
