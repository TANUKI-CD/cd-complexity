import CDComplexity.Border.Formal
import CDComplexity.Ranks

/-!
# A full output minor for the mirror pairings

For each internal node choose the two extreme leaves of its block.
Their longest common prefix determines the unique nonzero entry, with
coefficient +1. This gives the lower bounds over all nonzero rings.
-/

set_option autoImplicit false
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
variable {R : Type*} [CommRing R] {n : ℕ}

def extreme (a : Bool) : {n : ℕ} → Node n → Index n
  | _, .root => fun _ => a
  | _, .down b p => Fin.cons b (extreme a p)

theorem extreme_root (a : Bool) :
    extreme a (.root : Node (n+1)) = Fin.cons a (fun _ => a) := by
  funext i
  cases i using Fin.cases <;> simp [extreme]

theorem part_single (a b : Bool) (x : Index n) :
    part a (Pi.single (Fin.cons b x) (1:R)) = if a = b then Pi.single x 1 else 0 := by
  funext q
  have h : (Fin.cons a q : Index (n+1)) = Fin.cons b x ↔ a = b ∧ q = x := by
    constructor
    · intro e
      exact ⟨by simpa using congrFun e 0,by simpa using congrArg Fin.tail e⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp [part, Pi.single_apply, h, ite_and, ite_apply]

@[simp] theorem omega_zero_left (p : Node n) (x : Coordinates R n) : omegaAt p 0 x = 0 :=
  map_zero (omegaLeft x p)

@[simp] theorem omega_zero_right (p : Node n) (x : Coordinates R n) : omegaAt p x 0 = 0 := by
  rw [omega_skew, omega_zero_left, neg_zero]

theorem omega_extreme (p q : Node n) :
    omegaAt p (Pi.single (extreme false q) (1:R)) (Pi.single (extreme true q) 1) =
      if p = q then 1 else 0 := by
  induction p with
  | @root n =>
    have h (x y : Index (n+1)) :
        omegaAt .root (Pi.single x (1:R)) (Pi.single y 1) =
        mirror (part false (Pi.single x 1)) (part true (Pi.single y 1)) -
        mirror (part true (Pi.single x 1)) (part false (Pi.single y 1)) := rfl
    rw [h]
    cases q with
    | root =>
      simp only [extreme_root, part_single, ite_true, Bool.false_eq_true, Bool.true_eq_false,
        ite_false]
      simp only [mirror, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      rw [Fintype.sum_eq_single (fun _ => false), Pi.single_eq_same, one_mul]
      · exact Pi.single_eq_same _ _
      · intro i h
        rw [Pi.single_eq_of_ne h, zero_mul]
    | down b q =>
      cases b <;> simp [extreme, part_single, mirror]
  | down b p ih =>
    cases q with
    | root => cases b <;> simp [omegaAt, extreme_root, part_single]
    | down c q => cases b <;> cases c <;> simp [omegaAt, extreme, part_single, ih]

theorem omega_minor (R : Type*) [CommRing R] (n : ℕ) : OutputMinor (omegaTensor R n) := by
  refine ⟨fun i => enumWord n (extreme false ((enumNode n).symm i)),
    fun i => enumWord n (extreme true ((enumNode n).symm i)), fun i j => ?_⟩
  simp only [omegaTensor, Equiv.symm_apply_apply, omega_extreme, Equiv.apply_eq_iff_eq]

theorem omegaRank_lower [Nontrivial R] (n : ℕ) :
    2^n - 1 ≤ omegaRank R n :=
  (omega_minor R n).formal.trans (formalRank_le_tensorRank _)

end CDComplexity
