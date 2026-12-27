import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.List.OfFn

/-!
# Potter's identity by rotating words

For the binary case of [Ope26, Lemma 4.3] we only need commutation
up to a principal root of unity. In a word with k copies of X, rotating
the first letter to the last introduces the same phase q^k for either
choice of first letter. Thus the sum of all mixed words vanishes.
-/

set_option autoImplicit false
namespace CDComplexity.Walsh
open Finset

variable {A R : Type*} [Ring A] [CommRing R] [Algebra R A]
  {X Y : A} {q : R} {n : ℕ}

structure Principal (q : R) (n : ℕ) : Prop where
  pos : 0 < n
  pow : q^n = 1
  unit : ∀ k : ℕ, 0 < k → k < n → IsUnit (1-q^k)

namespace Potter

abbrev Word (n : ℕ) := Fin n → Bool

def letter (X Y : A) (b : Bool) := if b then X else Y

def weight (w : Word n) : ℕ := ∑ i, if w i then 1 else 0

def value (X Y : A) (w : Word n) : A := (List.ofFn fun i => letter X Y (w i)).prod

def front (n : ℕ) : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
def back (n : ℕ) : Bool × Word n ≃ Word (n+1) := Fin.snocEquiv (fun _ : Fin (n+1) => Bool)

theorem weight_front (b : Bool) (w : Word n) :
    weight (front n (b,w)) = (if b then 1 else 0) + weight w := by
  rw [weight,Fin.sum_univ_succ]
  simp [front,weight]

theorem weight_back (b : Bool) (w : Word n) :
    weight (back n (b,w)) = (if b then 1 else 0) + weight w := by
  rw [weight,Fin.sum_univ_castSucc]
  simp [back,weight,add_comm]

theorem value_front (X Y : A) (b : Bool) (w : Word n) :
    value X Y (front n (b,w)) = letter X Y b * value X Y w := by
  simp [value,front,List.ofFn_succ]

theorem value_back (X Y : A) (b : Bool) (w : Word n) :
    value X Y (back n (b,w)) = value X Y w * letter X Y b := by
  rw [value,List.ofFn_succ']
  simp [value,back,List.concat_eq_append]

theorem expansion (X Y : A) (n : ℕ) : (X+Y)^n = ∑ w : Word n, value X Y w := by
  induction n with
  | zero => simp [Word,value]
  | succ n ih =>
    rw [←Equiv.sum_comp (front n),Fintype.sum_prod_type,Fintype.sum_bool,pow_succ',ih,add_mul]
    simp only [value_front,letter,ite_true,Bool.false_eq_true,ite_false,mul_sum]

theorem weight_le (w : Word n) : weight w ≤ n := by
  simp only [weight,sum_boole,Nat.cast_id]
  exact (card_filter_le _ _).trans_eq (by simp)

theorem move (he : Y * X = q • (X * Y)) (w : Word n) :
    Y * value X Y w = q^weight w • (value X Y w * Y) ∧
    value X Y w * X = q^(n-weight w) • (X * value X Y w) := by
  induction n with
  | zero => simp [value,weight]
  | succ n ih =>
    obtain ⟨⟨b,v⟩,rfl⟩ := (front n).surjective w
    obtain ⟨h₁,h₂⟩ := ih v
    rw [value_front,weight_front]
    cases b
    · simp only [letter,Bool.false_eq_true,ite_false,zero_add]
      have h := weight_le v
      constructor
      · rw [mul_assoc Y,← mul_smul_comm,h₁]
      · rw [mul_assoc,h₂,mul_smul_comm,←mul_assoc,he,smul_mul_assoc,smul_smul,
          show n+1-weight v = n-weight v+1 by omega,pow_succ,mul_assoc]
    · simp only [letter,ite_true]
      constructor
      · rw [←mul_assoc,he,smul_mul_assoc,mul_assoc,h₁,mul_smul_comm,smul_smul,
          add_comm 1,pow_succ',mul_assoc]
      · rw [mul_assoc,h₂,mul_smul_comm,show n+1-(1+weight v) = n-weight v by omega]

theorem rotate (hq : Principal q (n+1)) (he : Y * X = q • (X * Y)) (b : Bool) (w : Word n) :
    value X Y (front n (b,w)) =
      q^weight (back n (b,w)) • value X Y (back n (b,w)) := by
  rw [value_front,value_back,weight_back]
  obtain ⟨h₁,h₂⟩ := move he w
  cases b
  · simpa [letter] using h₁
  · have := weight_le w
    simp only [letter,ite_true,h₂,smul_smul,←pow_add,
      show 1+weight w+(n-weight w) = n+1 by omega,hq.pow,one_smul]

def part (X Y : A) (n k : ℕ) := ∑ w : Word n, if weight w=k then value X Y w else 0

theorem mixed (hq : Principal q (n+1)) (he : Y * X = q • (X * Y)) (k : ℕ)
    (hk : 0 < k) (hl : k < n+1) : part X Y (n+1) k = 0 := by
  rw [←(hq.unit k hk hl).smul_eq_zero,sub_smul,one_smul,sub_eq_zero]
  unfold part
  conv_lhs => rw [←Equiv.sum_comp (front n)]
  conv_rhs => rw [←Equiv.sum_comp (back n),Finset.smul_sum]
  refine sum_congr rfl ?_
  rintro ⟨b,w⟩ _
  rw [rotate hq he,show weight (front n (b,w)) = weight (back n (b,w)) by
    rw [weight_front,weight_back]]
  split
  · next eq => rw [eq]
  · rw [smul_zero]

theorem extremes (X Y : A) (n : ℕ) :
    part X Y n 0 = Y^n ∧ part X Y n n = X^n := by
  have h₁ (w : Word n) : weight w = 0 ↔ w = fun _ => false := by
    simp [weight,filter_eq_empty_iff,funext_iff]
  have h₂ (w : Word n) : weight w = n ↔ w = fun _ => true := by
    rw [weight,sum_boole,Nat.cast_id]
    conv_lhs => rhs; rw [← Fintype.card_fin n,← card_univ]
    rw [card_filter_eq_iff]
    simp [funext_iff]
  simp [part,h₁,h₂,value,letter,List.ofFn_const]

end Potter

open Potter in
theorem Principal.power (hq : Principal q n) (he : Y * X = q • (X * Y)) :
    (X+Y)^n = X^n + Y^n := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hq.pos).elim
  | succ n =>
    have h : ∑ k ∈ range (n+1+1), part X Y (n+1) k = (X+Y)^(n+1) := by
      rw [expansion]
      unfold part
      rw [sum_comm]
      exact sum_congr rfl fun w _ => by simp [mem_range,Nat.lt_succ_of_le (weight_le w)]
    rw [←h,sum_range_succ, (extremes X Y _).2,sum_eq_single 0]
    · rw [(extremes X Y _).1,add_comm]
    · exact fun k hk hn => mixed hq he k (Nat.pos_of_ne_zero hn) (mem_range.mp hk)
    · simp

end CDComplexity.Walsh
