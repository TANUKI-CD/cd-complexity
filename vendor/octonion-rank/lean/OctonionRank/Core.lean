module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Coordinate tensors and the ordinary (unsymmetric) tensor rank.
The two scalar factors and the output vector in each term are unrestricted.
-/

namespace OctonionRank

open scoped BigOperators

abbrev Vec (n : ℕ) (R : Type*) := Fin n → R
abbrev Tensor (m n k : ℕ) (R : Type*) := Fin m → Fin n → Fin k → R

variable {R : Type*} [CommRing R] {m n k r : ℕ}

def dot (a x : Vec m R) : R := ∑ i, a i * x i

def eval (T : Tensor m n k R) (x : Vec m R) (y : Vec n R) : Vec k R :=
  fun o => ∑ i, ∑ j, T i j o * x i * y j

structure Decomposition (T : Tensor m n k R) (r : ℕ) where
  a : Fin r → Vec m R
  b : Fin r → Vec n R
  c : Fin r → Vec k R
  coefficients : ∀ i j o, T i j o = ∑ t, a t i * b t j * c t o

def HasDecomposition (T : Tensor m n k R) (r : ℕ) : Prop :=
  Nonempty (Decomposition T r)

/-- The minimum length of a sum of pure tensors, not border or symmetric rank. -/
noncomputable def tensorRank (T : Tensor m n k R) : ℕ :=
  sInf {r | HasDecomposition T r}

variable {T : Tensor m n k R}

theorem tensorRank_le (d : Decomposition T r) : tensorRank T ≤ r := by
  exact Nat.sInf_le ⟨d⟩

/-- Every coordinate tensor is a sum indexed by its two input coordinates. -/
noncomputable def canonicalDecomposition (T : Tensor m n k R) :
    Decomposition T (Fintype.card (Fin m × Fin n)) where
  a t i := if ((Fintype.equivFin (Fin m × Fin n)).symm t).1 = i then 1 else 0
  b t j := if ((Fintype.equivFin (Fin m × Fin n)).symm t).2 = j then 1 else 0
  c t o := T ((Fintype.equivFin (Fin m × Fin n)).symm t).1
    ((Fintype.equivFin (Fin m × Fin n)).symm t).2 o
  coefficients i j o := by
    rw [← Equiv.sum_comp (Fintype.equivFin (Fin m × Fin n))]
    simp [Fintype.sum_prod_type]

theorem exists_decomposition (T : Tensor m n k R) :
    ∃ r, HasDecomposition T r :=
  ⟨_, ⟨canonicalDecomposition T⟩⟩

theorem rank_hasDecomposition (T : Tensor m n k R) :
    HasDecomposition T (tensorRank T) := by
  exact Nat.sInf_mem (exists_decomposition T)

theorem le_tensorRank_iff (T : Tensor m n k R) (b : ℕ) :
    b ≤ tensorRank T ↔ ∀ r, Decomposition T r → b ≤ r := by
  constructor
  · intro h r d
    exact h.trans (tensorRank_le d)
  · intro h
    obtain ⟨d⟩ := rank_hasDecomposition T
    exact h _ d

/-- A coefficient decomposition computes the actual bilinear map on every input. -/
theorem Decomposition.eval_eq (d : Decomposition T r) (x : Vec m R) (y : Vec n R) :
    eval T x y = fun o => ∑ t, dot (d.a t) x * dot (d.b t) y * d.c t o := by
  funext o
  simp only [eval, dot, d.coefficients, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Evaluation on coordinate basis vectors recovers the tensor coefficients. -/
theorem eval_basis (T : Tensor m n k R) (i : Fin m) (j : Fin n) (o : Fin k) :
    eval T (Pi.single i 1) (Pi.single j 1) o = T i j o := by
  simp [eval, Pi.single_apply, mul_ite]

/-- Conversely, an identity on all inputs gives exactly the coefficient decomposition. -/
def Decomposition.ofEval (a : Fin r → Vec m R) (b : Fin r → Vec n R)
    (c : Fin r → Vec k R)
    (h : ∀ x y, eval T x y = fun o => ∑ t, dot (a t) x * dot (b t) y * c t o) :
    Decomposition T r where
  a := a
  b := b
  c := c
  coefficients i j o := by
    have hi := congrFun (h (Pi.single i 1) (Pi.single j 1)) o
    simpa [eval_basis, dot, Pi.single_apply, mul_ite] using hi

end OctonionRank
