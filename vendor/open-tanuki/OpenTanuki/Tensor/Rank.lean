import OpenTanuki.Tensor.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! Decompositions of a tensor into pure tensors and the tensor rank, the least
length of a decomposition. The rank is taken over the coefficient ring of the
tensor, and every factor of every term is unrestricted. -/

namespace OpenTanuki

open Finset

variable {R S : Type*} [CommRing R] [CommRing S] {m n k r s : ℕ}

/-- A decomposition of `T` of length `r`, that is, `T = ∑ t, a t ⊗ b t ⊗ c t`. -/
structure Decomposition (T : Tensor m n k R) (r : ℕ) where
  a : Fin r → Vec m R
  b : Fin r → Vec n R
  c : Fin r → Vec k R
  coefficients : ∀ i j o, T i j o = ∑ t, a t i * b t j * c t o

/-- `T` has a decomposition of length `r`. -/
def HasDecomposition (T : Tensor m n k R) (r : ℕ) : Prop := Nonempty (Decomposition T r)

/-- The tensor rank: the least length of a decomposition. -/
noncomputable def tensorRank (T : Tensor m n k R) : ℕ := sInf {r | HasDecomposition T r}

namespace Decomposition

variable {T T' : Tensor m n k R}

theorem eq_sum (d : Decomposition T r) : T = ∑ t, Tensor.pure (d.a t) (d.b t) (d.c t) := by
  funext i j o
  simp [d.coefficients i j o, Tensor.pure, Finset.sum_apply]

/-- A decomposition from an equality with a sum of pure tensors. -/
def ofEq (a : Fin r → Vec m R) (b : Fin r → Vec n R) (c : Fin r → Vec k R)
    (h : T = ∑ t, Tensor.pure (a t) (b t) (c t)) : Decomposition T r where
  a := a
  b := b
  c := c
  coefficients i j o := by
    rw [h]
    simp [Tensor.pure, Finset.sum_apply]

/-- A decomposition computes the bilinear map on every pair of inputs. -/
theorem eval_eq (d : Decomposition T r) (x : Vec m R) (y : Vec n R) :
    T.eval x y = fun o => ∑ t, dot (d.a t) x * dot (d.b t) y * d.c t o := by
  conv_lhs => rw [d.eq_sum]
  rw [Tensor.eval_sum]
  funext o
  simp [Tensor.eval_pure, Finset.sum_apply]

/-- A decomposition from an identity of bilinear maps. -/
def ofEval (a : Fin r → Vec m R) (b : Fin r → Vec n R) (c : Fin r → Vec k R)
    (h : ∀ x y, T.eval x y = fun o => ∑ t, dot (a t) x * dot (b t) y * c t o) :
    Decomposition T r where
  a := a
  b := b
  c := c
  coefficients i j o := by
    have e := congrFun (h (Pi.single i 1) (Pi.single j 1)) o
    simpa using e

/-- The empty decomposition of the zero tensor. -/
def zero : Decomposition (0 : Tensor m n k R) 0 where
  a := Fin.elim0
  b := Fin.elim0
  c := Fin.elim0
  coefficients _ _ _ := by simp

/-- The one-term decomposition of a pure tensor. -/
def pure (a : Vec m R) (b : Vec n R) (c : Vec k R) : Decomposition (Tensor.pure a b c) 1 where
  a _ := a
  b _ := b
  c _ := c
  coefficients _ _ _ := by simp [Tensor.pure]

/-- The terms of two decompositions together decompose the sum. -/
def append (d : Decomposition T r) (d' : Decomposition T' s) : Decomposition (T + T') (r + s) where
  a := Fin.append d.a d'.a
  b := Fin.append d.b d'.b
  c := Fin.append d.c d'.c
  coefficients i j o := by
    simp [Fin.sum_univ_add, d.coefficients, d'.coefficients]

/-- Scaling the third factors scales the tensor. -/
def smul (x : R) (d : Decomposition T r) : Decomposition (x • T) r where
  a := d.a
  b := d.b
  c t := x • d.c t
  coefficients i j o := by
    simp only [Pi.smul_apply, smul_eq_mul, d.coefficients, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring

def neg (d : Decomposition T r) : Decomposition (-T) r where
  a := d.a
  b := d.b
  c t := -d.c t
  coefficients i j o := by
    simp [d.coefficients]

/-- Apply a ring homomorphism to every coefficient. -/
def map (f : R →+* S) (d : Decomposition T r) :
    Decomposition (fun i j o => f (T i j o)) r where
  a t i := f (d.a t i)
  b t j := f (d.b t j)
  c t o := f (d.c t o)
  coefficients i j o := by
    simp [d.coefficients]

def swap (d : Decomposition T r) : Decomposition T.swap r where
  a := d.b
  b := d.a
  c := d.c
  coefficients j i o := by
    simp only [Tensor.swap, d.coefficients]
    exact Finset.sum_congr rfl fun t _ => by ring

def cycle (d : Decomposition T r) : Decomposition T.cycle r where
  a := d.b
  b := d.c
  c := d.a
  coefficients j o i := by
    simp only [Tensor.cycle, d.coefficients]
    exact Finset.sum_congr rfl fun t _ => by ring

/-- The decomposition indexed by pairs of first and second basis vectors. -/
noncomputable def canonical (T : Tensor m n k R) : Decomposition T (m * n) where
  a t := Pi.single (finProdFinEquiv.symm t).1 1
  b t := Pi.single (finProdFinEquiv.symm t).2 1
  c t := T (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  coefficients i j o := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp [Fintype.sum_prod_type, Pi.single_apply]

end Decomposition

variable {T T' : Tensor m n k R}

/-- Lengthen a decomposition with zero terms. -/
def Decomposition.extend (d : Decomposition T r) (e : ℕ) : Decomposition T (r + e) where
  a := Fin.append d.a (fun _ => 0)
  b := Fin.append d.b (fun _ => 0)
  c := Fin.append d.c (fun _ => 0)
  coefficients i j o := by
    simp [Fin.sum_univ_add, d.coefficients]

theorem HasDecomposition.mono (h : HasDecomposition T r) (hrs : r ≤ s) : HasDecomposition T s := by
  obtain ⟨d⟩ := h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hrs
  exact ⟨d.extend e⟩

theorem tensorRank_le (d : Decomposition T r) : tensorRank T ≤ r := Nat.sInf_le ⟨d⟩

theorem hasDecomposition_tensorRank (T : Tensor m n k R) : HasDecomposition T (tensorRank T) :=
  Nat.sInf_mem (s := {r | HasDecomposition T r}) ⟨m * n, ⟨Decomposition.canonical T⟩⟩

theorem tensorRank_le_iff : tensorRank T ≤ r ↔ HasDecomposition T r :=
  ⟨fun h => (hasDecomposition_tensorRank T).mono h, fun ⟨d⟩ => tensorRank_le d⟩

/-- A lower bound on the rank is a lower bound on the length of every decomposition. -/
theorem le_tensorRank_iff {b : ℕ} : b ≤ tensorRank T ↔ ∀ r, Decomposition T r → b ≤ r := by
  constructor
  · exact fun h r d => h.trans (tensorRank_le d)
  · intro h
    obtain ⟨d⟩ := hasDecomposition_tensorRank T
    exact h _ d

theorem tensorRank_eq_iff : tensorRank T = r ↔ HasDecomposition T r ∧ ∀ s, Decomposition T s → r ≤ s :=
  ⟨fun h => ⟨h ▸ hasDecomposition_tensorRank T, fun _ d => h ▸ tensorRank_le d⟩,
    fun ⟨⟨d⟩, h⟩ => le_antisymm (tensorRank_le d) (le_tensorRank_iff.mpr h)⟩

@[simp] theorem tensorRank_zero : tensorRank (0 : Tensor m n k R) = 0 :=
  Nat.le_zero.mp (tensorRank_le Decomposition.zero)

theorem eq_zero_of_decomposition_zero (d : Decomposition T 0) : T = 0 := by
  funext i j o
  simp [d.coefficients]

theorem tensorRank_eq_zero_iff : tensorRank T = 0 ↔ T = 0 := by
  constructor
  · intro h
    obtain ⟨d⟩ := hasDecomposition_tensorRank T
    rw [h] at d
    exact eq_zero_of_decomposition_zero d
  · rintro rfl
    exact tensorRank_zero

theorem tensorRank_pure_le_one (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    tensorRank (Tensor.pure a b c) ≤ 1 :=
  tensorRank_le (Decomposition.pure a b c)

theorem tensorRank_add_le (T T' : Tensor m n k R) :
    tensorRank (T + T') ≤ tensorRank T + tensorRank T' := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  obtain ⟨d'⟩ := hasDecomposition_tensorRank T'
  exact tensorRank_le (d.append d')

theorem tensorRank_smul_le (x : R) (T : Tensor m n k R) : tensorRank (x • T) ≤ tensorRank T := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  exact tensorRank_le (d.smul x)

@[simp] theorem tensorRank_neg (T : Tensor m n k R) : tensorRank (-T) = tensorRank T := by
  apply le_antisymm
  · obtain ⟨d⟩ := hasDecomposition_tensorRank T
    exact tensorRank_le d.neg
  · obtain ⟨d⟩ := hasDecomposition_tensorRank (-T)
    simpa using tensorRank_le d.neg

/-- A ring homomorphism, such as an inclusion of fields or a reduction modulo a prime,
never raises the rank. -/
theorem tensorRank_map_le (f : R →+* S) (T : Tensor m n k R) :
    tensorRank (fun i j o => f (T i j o)) ≤ tensorRank T := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  exact tensorRank_le (d.map f)

@[simp] theorem tensorRank_swap (T : Tensor m n k R) : tensorRank T.swap = tensorRank T := by
  apply le_antisymm
  · obtain ⟨d⟩ := hasDecomposition_tensorRank T
    exact tensorRank_le d.swap
  · obtain ⟨d⟩ := hasDecomposition_tensorRank T.swap
    exact tensorRank_le d.swap

@[simp] theorem tensorRank_cycle (T : Tensor m n k R) : tensorRank T.cycle = tensorRank T := by
  apply le_antisymm
  · obtain ⟨d⟩ := hasDecomposition_tensorRank T
    exact tensorRank_le d.cycle
  · obtain ⟨d⟩ := hasDecomposition_tensorRank T.cycle
    exact tensorRank_le d.cycle.cycle

theorem tensorRank_le_mul_left (T : Tensor m n k R) : tensorRank T ≤ m * n :=
  tensorRank_le (Decomposition.canonical T)

theorem tensorRank_le_mul_right (T : Tensor m n k R) : tensorRank T ≤ n * k := by
  rw [← tensorRank_cycle]
  exact tensorRank_le_mul_left _

theorem tensorRank_le_mul_outer (T : Tensor m n k R) : tensorRank T ≤ k * m := by
  rw [← tensorRank_cycle, ← tensorRank_cycle]
  exact tensorRank_le_mul_left _

end OpenTanuki
