import CDComplexity.Walsh.Potter
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.AdjoinRoot

/-!
# The finite free extension for binary spectral repair

In the quotient by X^(2^k)+1, the first 2^(k+1) powers of X have
pairwise unit differences. The same extension supplies the phases for
matrix evaluation and the interpolation nodes for the correction.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh

variable {R : Type*} [CommRing R] {q : R} {b k n : ℕ}

theorem one_sub_unit (h2 : IsUnit (2:R)) (h : q^n = -1) : IsUnit (1-q) := by
  refine isUnit_of_dvd_unit (dvd_mul_right _ (∑ i ∈ Finset.range n, q^i)) ?_
  rw [mul_neg_geom_sum,h,sub_neg_eq_add,one_add_one_eq_two]
  exact h2

theorem principal_two (h2 : IsUnit (2:R)) (h : q^(2^k) = -1) : Principal q (2^(k+1)) := by
  refine ⟨by positivity,?_,?_⟩
  · rw [pow_succ,pow_mul,h]
    norm_num
  induction k generalizing q with
  | zero =>
    intro n hn hb
    rw [show n = 1 by norm_num at hb;omega,pow_one]
    exact one_sub_unit h2 h
  | succ k ih =>
    intro n hn hb
    rcases Nat.even_or_odd n with ⟨a,rfl⟩ | ho
    · rw [←two_mul,pow_mul]
      rw [pow_succ'] at h hb
      exact ih (q := q^2) (by rw [←pow_mul,h]) a (by omega) (by omega)
    · exact one_sub_unit h2 (n := 2^(k+1)) (by rw [←pow_mul,mul_comm,pow_mul,h,ho.neg_one_pow])

theorem Principal.factor {d : ℕ} (h : Principal q n) (he : n = d*b) :
    Principal (q^d) b := by
  subst n
  have hd := Nat.pos_of_mul_pos_right h.pos
  have hb := Nat.pos_of_mul_pos_left h.pos
  refine ⟨hb,by rw [←pow_mul,h.pow],fun m hm hu => ?_⟩
  rw [←pow_mul]
  exact h.unit _ (Nat.mul_pos hd hm) (Nat.mul_lt_mul_of_pos_left hu hd)

theorem Principal.separate (h : Principal q n) {i j : ℕ} (hi : i < j) (hj : j < n) :
    IsUnit (q^i-q^j) := by
  have hq := IsUnit.of_pow_eq_one h.pow h.pos.ne'
  rw [show q^i-q^j = q^i*(1-q^(j-i)) by rw [mul_sub,mul_one,←pow_add,Nat.add_sub_of_le hi.le]]
  exact (hq.pow _).mul (h.unit _ (by omega) (by omega))

def Nodes (R : Type*) [CommRing R] (I : Type) : Prop :=
  ∃ f : I → R, ∀ i j, i ≠ j → IsUnit (f i - f j)

theorem Principal.nodes (h : Principal q n) {I : Type} [Fintype I]
    (hi : Fintype.card I ≤ n) : Nodes R I := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin n) by simpa using hi)
  refine ⟨fun i => q^(e i).val,fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne (show (e i).val ≠ (e j).val from
    fun he => hij (e.injective (Fin.ext he))) with ht | ht
  · exact h.separate ht (e j).isLt
  · rw [←neg_sub]
    exact (h.separate ht (e i).isLt).neg

namespace Cyclo
open Polynomial

abbrev Ext (R : Type*) [CommRing R] (k : ℕ) :=
  AdjoinRoot ((X : R[X])^(2^k) + C 1)

def basis (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) : Module.Basis (Fin (2^k)) R (Ext R k) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_add_C (1:R) (by positivity : 2^k ≠ 0))).basis.reindex
    (finCongr natDegree_X_pow_add_C)

def phase (R : Type*) [CommRing R] (k : ℕ) : Ext R k := AdjoinRoot.root _

theorem principal (h2 : IsUnit (2:R)) (k : ℕ) : Principal (phase R k) (2^(k+1)) := by
  apply principal_two (by simpa only [map_ofNat] using h2.map (algebraMap R (Ext R k)))
  rw [phase,← AdjoinRoot.mk_X,← map_pow,eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ (AdjoinRoot.mk_self (f := (X : R[X])^(2^k)+C 1))
  rw [map_add]
  exact congrArg (_ + ·) (map_one ((AdjoinRoot.mk ((X : R[X])^(2^k)+C 1)).comp C)).symm

theorem supply (h2 : IsUnit (2:R)) (a m : ℕ) (I : Type) [Fintype I]
    (hi : Fintype.card I ≤ 2^m) :
    (∃ q : Ext R (a+m), Principal q (2^a)) ∧ Nodes (Ext R (a+m)) I := by
  have h := principal h2 (a+m)
  exact ⟨⟨_,h.factor (d := 2^(m+1)) (by rw [←pow_add];congr 1;omega)⟩,
    h.nodes (hi.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩

end Cyclo
end CDComplexity.Walsh
