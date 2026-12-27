import CDComplexity.Cube.Assemble
import CDComplexity.Shared
import Mathlib.RingTheory.AdjoinRoot

/-!
# Recovering exact rank by a shift of coefficients

To remove a common factor t^a, take t to be the indeterminate modulo
t^(a+(a+1)). The first a+1 powers give independent inputs, which the
common factor maps to the last a+1 powers. BatchProduct carries out
the descent and SecondShift bounds the rank of the common multiplier.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras Polynomial

abbrev degree (a : ℕ) := a+(a+1)

abbrev Truncated (R : Type*) [CommRing R] (a : ℕ) :=
  AdjoinRoot ((X : R[X])^(degree a))

def parameter (R : Type*) [CommRing R] (a : ℕ) : Truncated R a :=
  AdjoinRoot.root _

theorem nilpotent (R : Type*) [CommRing R] (a : ℕ) : IsNilpotent (parameter R a) := by
  refine ⟨degree a, ?_⟩
  rw [parameter, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

variable {R : Type*} [CommRing R] [Nontrivial R] {a : ℕ}

def powers (R : Type*) [CommRing R] [Nontrivial R] (a : ℕ) :
    Module.Basis (Fin (degree a)) R (Truncated R a) :=
  (AdjoinRoot.powerBasis' (monic_X_pow (degree a) (R := R))).basis.reindex
    (finCongr (natDegree_X_pow _))

theorem powers_apply (i : Fin (degree a)) : powers R a i = parameter R a ^ i.val := by
  rw [powers,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

theorem shifted (i j : Fin (a+1)) :
    (powers R a).coord (Fin.natAdd a i) (parameter R a ^ a * parameter R a ^ j.val) =
      if i=j then 1 else 0 := by
  rw [← pow_add, show parameter R a ^ (a+j.val) = powers R a (Fin.natAdd a j)
      from (powers_apply (R := R) (a := a) (Fin.natAdd a j)).symm, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp [Finsupp.single_apply,eq_comm]

abbrev Channels (d a : ℕ) := Index d × Fin (a+1)

end CDComplexity.Cube
