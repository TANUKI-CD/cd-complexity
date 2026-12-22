module

public import specs.Arithmetic.LinearGraphPaths
public import proofs.Arithmetic.LinearGraphCounts

/-! Proofs of the source path reversal identities specified
in `specs/Arithmetic/LinearGraphPaths.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v
variable {R : Type u} [CommRing R] {V : Type v}

theorem linear_path_weight_zero : Statements.LinearPathWeightZero (R := R) (V := V) := by
  intro weight vertices
  simp [linearPathWeight]

omit [CommRing R] in
theorem linear_path_reverse_involution : Statements.LinearPathReverseInvolution (V := V) := by
  intro n vertices
  funext i
  simp [linearPathReverse]

omit [CommRing R] in
theorem linear_path_reverse_endpoints : Statements.LinearPathReverseEndpoints (V := V) := by
  intro n vertices
  simp [linearPathReverse]

theorem linear_path_reverse_validity : Statements.LinearPathReverseValidity (R := R) (V := V) := by
  intro weight n vertices
  constructor
  · intro h i
    have hp := h i.rev
    simpa [linearPathReverse, Function.swap, Fin.rev_castSucc, Fin.rev_succ] using hp
  · intro h i
    have hp := h i.rev
    simpa [linearPathReverse, Function.swap, Fin.rev_castSucc, Fin.rev_succ] using hp

theorem linear_path_reverse_weight : Statements.LinearPathReverseWeight (R := R) (V := V) := by
  intro weight n vertices
  unfold linearPathWeight linearPathReverse
  simp only [Function.swap, Fin.rev_castSucc, Fin.rev_succ]
  exact Equiv.prod_comp Fin.revPerm (fun i : Fin n => weight (vertices i.castSucc) (vertices i.succ))

theorem linear_path_reachability : Statements.LinearPathReachability (R := R) (V := V) := by
  intro weight n vertices hvalid i j
  induction j using Fin.induction with
  | zero =>
    intro hij
    have hzero : i.val < 0 := by simpa only [Fin.lt_def, Fin.val_zero] using hij
    omega
  | succ j ih =>
    intro hij
    by_cases he : i = j.castSucc
    · subst i
      exact Relation.TransGen.single (hvalid j)
    · have hij' : i < j.castSucc := by
        change i.val < j.val + 1 at hij
        have hne : i.val ≠ j.val := by intro h; exact he (Fin.ext h)
        change i.val < j.val
        omega
      exact (ih hij').tail (hvalid j)

theorem linear_path_injective : Statements.LinearPathInjective (R := R) (V := V) := by
  intro weight hacyclic n vertices hvalid i j he
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := linear_path_reachability weight n vertices hvalid i j hlt
    rw [he] at h
    exact hacyclic (vertices j) h
  · have h := linear_path_reachability weight n vertices hvalid j i hgt
    rw [he] at h
    exact hacyclic (vertices j) h

theorem linear_path_length_bound [Fintype V] : Statements.LinearPathLengthBound (R := R) (V := V) := by
  intro weight hacyclic n vertices hvalid
  have h := Fintype.card_le_of_injective vertices (linear_path_injective weight hacyclic n vertices hvalid)
  simpa only [Fintype.card_fin] using h

end MachineProofs.Arithmetic.Proofs
