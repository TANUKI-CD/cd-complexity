import CDComplexity.Address.Capacity

/-!
# Separating code with variable degree

The alphabet and the allowed number of coincident positions vary
together. This version of the polynomial code in Local.Code uses
d+1 digits and permits d collisions for a = (d+1)² positions.
The evaluation points are integers regardless of the base ring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (diff)
open Finset

def degree (a : ℕ) := a.sqrt - 1

abbrev Mask (a : ℕ) := {s : Finset (Fin a) // a ≤ s.card + degree a}

variable {a b L m : ℕ}

theorem Mask.card (a : ℕ) : Fintype.card (Mask a) ≤ 2^a := by
  apply (Fintype.card_le_of_injective (fun s : Mask a => s.val) Subtype.val_injective).trans
  simp

structure Code (L a b : ℕ) where
  letter : Fin L → Fin a → Fin b
  separate : ∀ i j, i ≠ j → a ≤ (diff (letter i) (letter j)).card + degree a

def Code.matches (κ : Code L a b) (i j : Fin L) (s : Mask a) : Prop :=
  i ≠ j ∧ diff (κ.letter i) (κ.letter j) = s.val

def Code.mask (κ : Code L a b) (i j : Fin L) (h : i ≠ j) : Mask a :=
  ⟨_,κ.separate i j h⟩

theorem Code.matches_iff (κ : Code L a b) (i j : Fin L) (h : i ≠ j) (s : Mask a) :
    κ.matches i j s ↔ κ.mask i j h = s :=
  ⟨fun g => Subtype.ext g.2,by rintro rfl;exact ⟨h,rfl⟩⟩

def alphabet (a : ℕ) : ℕ := ∑ i : Fin (degree a + 1), a^i.val

theorem alphabet_pos (a : ℕ) : 0 < alphabet a :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨0,Nat.succ_pos _⟩,mem_univ _,by simp⟩

namespace Code
open Polynomial

abbrev Digits (a m : ℕ) := Fin (degree a + 1) → Fin m

def poly (u : Digits a m) : ℤ[X] := ∑ i : Fin (degree a + 1), C ((u i).val:ℤ) * X^i.val

theorem poly_degree (u : Digits a m) : (poly u).natDegree ≤ degree a := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Nat.le_of_lt_succ i.isLt

theorem poly_coeff (u : Digits a m) (i : Fin (degree a + 1)) : (poly u).coeff i.val = (u i).val := by
  simp [poly,finsetSum_coeff,Fin.val_inj]

theorem poly_injective : Function.Injective (poly (a := a) (m := m)) := by
  intro u v h
  funext i
  apply Fin.ext
  have h' := congrArg (fun p : ℤ[X] => p.coeff i.val) h
  simpa [poly_coeff] using h'

def evaluate (a : ℕ) (u : Digits a m) (s : Fin a) : Fin (alphabet a * m) :=
  ⟨∑ i, (s.val+1)^i.val * (u i).val,by
    rw [alphabet,sum_mul]
    refine sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_
    exact (Nat.mul_lt_mul_of_pos_left (u i).isLt (by positivity)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s.isLt _))⟩

theorem evaluate_val (u : Digits a m) (s : Fin a) :
    ((evaluate a u s).val:ℤ) = (poly u).eval (s.val+1:ℤ) := by
  simp [evaluate,poly,eval_finsetSum,mul_comm]

theorem evaluate_separate {u v : Digits a m} (h : u ≠ v) :
    a ≤ (diff (evaluate a u) (evaluate a v)).card + degree a := by
  let f := evaluate a u
  let g := evaluate a v
  let s := univ.filter fun i => f i = g i
  let z : Fin a ↪ ℤ := ⟨fun i => (i.val:ℤ)+1,by intro i j h';apply Fin.ext;simpa using h'⟩
  have hn : poly u - poly v ≠ 0 := sub_ne_zero.mpr (poly_injective.ne h)
  have he : s.map z ⊆ (poly u - poly v).roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot,eval_sub,sub_eq_zero]
    have hf : evaluate a u i = evaluate a v i := (mem_filter.mp hi).2
    exact (evaluate_val u i).symm.trans ((congrArg (fun l => (l.val:ℤ)) hf).trans
      (evaluate_val v i))
  have hs : s.card ≤ degree a := by
    rw [← card_map (f := z)]
    exact (card_le_card he).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le
        (poly_degree _) (poly_degree _)))))
  have hh : s.card + (diff f g).card = a :=
    (card_filter_add_card_filter_not (s := univ) (fun i => f i = g i)).trans
      (card_univ.trans (Fintype.card_fin _))
  change a ≤ (diff f g).card + degree a
  omega

theorem exists_code (a : ℕ) (h : L ≤ m^(degree a + 1)) : Nonempty (Code L a (alphabet a*m)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin L) ≤ Fintype.card (Digits a m) by simpa [Digits] using h)
  exact ⟨⟨fun i => evaluate _ (e i),fun _ _ hi => evaluate_separate (e.injective.ne hi)⟩⟩

end Code
end CDComplexity.SmallPower
