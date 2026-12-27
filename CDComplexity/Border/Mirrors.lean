import CDComplexity.Border.MirrorMinor
import CDComplexity.Border.Multiplication
import CDComplexity.Border.Projection

/-!
# Formal border rank of the mirror tensor

Use the tagged product at level n+2 and the rank-N diagonal correction.
Projecting three ways instead of four gives 37N−3 in the nonsplit case.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras OpenTanuki

variable {R I J K : Type*} [CommRing R] {n : ℕ}
variable [Finite I] [Finite J] [Finite K]

theorem formal_corrected_split {ι : R} (hi : ι^2 = -1) (htwo : IsUnit (2:R))
    (x : I → Coordinates R n) (y : J → Coordinates R n) (p : K → Node n) :
    FormalLE (fun i j k => omegaAt (p k) (x i) (y j) + delta (p k) (x i*y j))
      (3*2^(n+2)-1) := by
  obtain ⟨half,hh⟩ := exists_half htwo
  have h := formal_triple htwo (fun i => taggedInput ι half t0 (x i))
    (fun j => taggedInput ι half t3 (y j)) (fun k => taggedInput ι half t1 (wave (p k)))
  refine ((h.scale (4^(n+2))).scale (-(half^n))).congr ?_
  intro i j k
  rw [tagged_wave ι half hi hh, ← mul_assoc, neg_mul_neg, ← mul_pow, hh, one_pow, one_mul]

theorem formal_corrected (htwo : IsUnit (2:R))
    (x : I → Coordinates R n) (y : J → Coordinates R n) (p : K → Node n) :
    FormalLE (fun i j k => omegaAt (p k) (x i) (y j) + delta (p k) (x i*y j))
      (descentCost R * (3*2^(n+2)-1)) := by
  unfold descentCost
  split
  · next hs =>
      obtain ⟨ι,hi⟩ := hs
      rw [one_mul]
      exact formal_corrected_split hi htwo x y p
  · let φ := algebraMap R (Quad R)
    have h2 : IsUnit (2 : Quad R) := by simpa only [map_ofNat] using htwo.map φ
    apply FormalLE.descend
    refine (formal_corrected_split root_sq h2 (fun i => φ ∘ x i) (fun j => φ ∘ y j) p).congr ?_
    intro i j k
    have h : φ ∘ (x i*y j) = (φ ∘ x i) * (φ ∘ y j) := by funext u; simp
    rw [map_add, map_omega, map_delta, h]

theorem formal_omega (htwo : IsUnit (2:R))
    (x : I → Coordinates R n) (y : J → Coordinates R n) (p : K → Node n) :
    FormalLE (fun i j k => omegaAt (p k) (x i) (y j))
      (2^n + descentCost R * (3*2^(n+2)-1)) := by
  have h : FormalLE (fun i j k => -delta (p k) (x i*y j)) (2^n) := by
    rw [← show Fintype.card (Index n) = 2^n by simp [Index]]
    apply FormalLE.exact_sum (fun u i => x i u) (fun u j => y j u) (fun u k => -wave (p k) u)
    intro i j k
    simp only [← form_wave, form_sum, Pi.mul_apply, mul_neg, Finset.sum_neg_distrib]
  refine (h.add (formal_corrected htwo x y p)).congr ?_
  intros
  abel

theorem omega_formal_upper (htwo : IsUnit (2:R)) (n : ℕ) :
    formalRank (omegaTensor R n) ≤ 2^n + descentCost R * (3*2^(n+2)-1) := by
  apply formalRank_le_iff.mpr
  exact formal_omega htwo (fun i => Pi.single ((enumWord n).symm i) 1)
    (fun j => Pi.single ((enumWord n).symm j) 1) (enumNode n).symm

theorem theoremD_mirrors [Nontrivial R] (htwo : IsUnit (2:R)) (n : ℕ) :
    2^n-1 ≤ formalRank (omegaTensor R n) ∧ formalRank (omegaTensor R n) ≤ 37*2^n-3 := by
  refine ⟨(omega_minor R n).formal, (omega_formal_upper htwo n).trans ?_⟩
  have h := Nat.mul_le_mul_right (3*2^(n+2)-1) (cost_le_three R)
  have hp : 0 < 2^n := by positivity
  rw [pow_add] at h ⊢
  norm_num at h ⊢
  omega

theorem mirror_bound_split {ι : R} (hi : ι^2 = -1) (htwo : IsUnit (2:R)) (n : ℕ) :
    formalRank (omegaTensor R n) ≤ 13*2^n-1 := by
  refine (omega_formal_upper htwo n).trans ?_
  have hr : ∃ j : R, j^2 = -1 := ⟨ι,hi⟩
  have hp : 0 < 2^n := by positivity
  simp only [descentCost, ite_eq_left hr, one_mul, pow_add]
  norm_num
  omega

theorem theoremD_mirrors_field {F : Type*} [Field F] (h2 : (2:F) ≠ 0) (n : ℕ) :
    2^n-1 ≤ borderRank (omegaTensor F n) ∧ borderRank (omegaTensor F n) ≤ 37*2^n-3 :=
  ⟨(omega_minor F n).border, (borderRank_le_formalRank _).trans
    (theoremD_mirrors (isUnit_iff_ne_zero.mpr h2) n).2⟩

end CDComplexity
