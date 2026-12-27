import CDComplexity.Local.Pair
import Mathlib.Algebra.Polynomial.Roots

/-!
# Coding the directions of a cube

Use the values at 1 through a of an integer polynomial of degree
at most three. The coefficient ring of the circuit has no bearing
on the separation property.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Finset

abbrev Mask (a : ℕ) := {s : Finset (Fin a) // a ≤ s.card + 3}

variable {a b L m : ℕ}

theorem Mask.card (a : ℕ) : Fintype.card (Mask a) ≤ 2^a := by
  apply (Fintype.card_le_of_injective (fun s : Mask a => s.val) Subtype.val_injective).trans
  simp

def diff (x y : Fin a → Fin b) : Finset (Fin a) := univ.filter fun i => x i ≠ y i

structure Code (L a b : ℕ) where
  letter : Fin L → Fin a → Fin b
  separate : ∀ i j, i ≠ j → a ≤ (diff (letter i) (letter j)).card + 3

def Code.matches (κ : Code L a b) (i j : Fin L) (s : Mask a) : Prop :=
  i ≠ j ∧ diff (κ.letter i) (κ.letter j) = s.val

def Code.mask (κ : Code L a b) (i j : Fin L) (h : i ≠ j) : Mask a :=
  ⟨_,κ.separate i j h⟩

theorem Code.matches_iff (κ : Code L a b) (i j : Fin L) (h : i ≠ j) (s : Mask a) :
    κ.matches i j s ↔ κ.mask i j h = s :=
  ⟨fun g => Subtype.ext g.2,by rintro rfl;exact ⟨h,rfl⟩⟩

def alphabet (a : ℕ) : ℕ := ∑ i : Fin 4, a^i.val

theorem alphabet_pos (a : ℕ) : 0 < alphabet a :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_univ _,by simp⟩

namespace Code
open Polynomial

abbrev Digits (m : ℕ) := Fin 4 → Fin m

def cubic (u : Digits m) : ℤ[X] := ∑ i : Fin 4, C ((u i).val:ℤ) * X^i.val

theorem cubic_degree (u : Digits m) : (cubic u).natDegree ≤ 3 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

theorem cubic_coeff (u : Digits m) (i : Fin 4) : (cubic u).coeff i.val = (u i).val := by
  simp [cubic,finsetSum_coeff,Fin.val_inj]

theorem cubic_injective : Function.Injective (cubic (m := m)) := by
  intro u v h
  funext i
  apply Fin.ext
  have h' := congrArg (fun p : ℤ[X] => p.coeff i.val) h
  simpa [cubic_coeff] using h'

def evaluate (a : ℕ) (u : Digits m) (s : Fin a) : Fin (alphabet a * m) :=
  ⟨∑ i, (s.val+1)^i.val * (u i).val,by
    rw [alphabet,sum_mul]
    refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
    exact (Nat.mul_lt_mul_of_pos_left (u i).isLt (by positivity)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s.isLt _))⟩

theorem evaluate_val (u : Digits m) (s : Fin a) :
    ((evaluate a u s).val:ℤ) = (cubic u).eval (s.val+1:ℤ) := by
  simp [evaluate,cubic,eval_finsetSum,mul_comm]

theorem evaluate_separate {u v : Digits m} (h : u ≠ v) (a : ℕ) :
    a ≤ (diff (evaluate a u) (evaluate a v)).card + 3 := by
  let f := evaluate a u
  let g := evaluate a v
  let s := univ.filter fun i => f i = g i
  let z : Fin a ↪ ℤ := ⟨fun i => (i.val:ℤ)+1,by intro i j h';apply Fin.ext;simpa using h'⟩
  have hn : cubic u - cubic v ≠ 0 := sub_ne_zero.mpr (cubic_injective.ne h)
  have he : s.map z ⊆ (cubic u - cubic v).roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot,eval_sub,sub_eq_zero]
    have hf : evaluate a u i = evaluate a v i := (mem_filter.mp hi).2
    exact (evaluate_val u i).symm.trans ((congrArg (fun l => (l.val:ℤ)) hf).trans
      (evaluate_val v i))
  have hs : s.card ≤ 3 := by
    rw [← card_map (f := z)]
    exact (card_le_card he).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le
        (cubic_degree _) (cubic_degree _)))))
  have hh : s.card + (diff f g).card = a :=
    (card_filter_add_card_filter_not (s := univ) (fun i => f i = g i)).trans
      (card_univ.trans (Fintype.card_fin _))
  change a ≤ (diff f g).card + 3
  omega

theorem exists_code (a : ℕ) (h : L ≤ m^4) : Nonempty (Code L a (alphabet a*m)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin L) ≤ Fintype.card (Digits m) by simpa [Digits] using h)
  exact ⟨⟨fun i => evaluate _ (e i),fun _ _ hi => evaluate_separate (e.injective.ne hi) _⟩⟩

end Code
end CDComplexity.Local
