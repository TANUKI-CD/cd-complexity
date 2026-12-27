import CDComplexity.Cube.Moments

/-!
# Counting short integer combinations

An integer vector of mass at most n is a sum of n letters. Each letter
is zero or a signed coordinate vector. Repetitions are allowed.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}

def letter : Option (I × Bool) → I → ℤ
  | none => 0
  | some (i,b) => sign b • basis i

def words (I : Type) [Fintype I] [DecidableEq I] : ℕ → Finset (I → ℤ)
  | 0 => {0}
  | n+1 => (univ ×ˢ words I n).image (fun p => letter p.1 + p.2)

theorem words_card (hi : Fintype.card I ≤ 2^t) (n : ℕ) :
    (words I n).card ≤ 2^((t+2)*n) := by
  rw [pow_mul]
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,pow_succ',pow_add]
    refine card_image_le.trans ?_
    rw [card_product,card_univ,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
    apply Nat.mul_le_mul _ (by simpa [pow_add] using ih)
    have : 0 < (2:ℕ)^t := by positivity
    omega

theorem mass_reduce {c : I → ℤ} (i : I) (hi : c i ≠ 0) :
    ∃ b, mass (c - letter (some (i,b))) = mass c - 1 := by
  refine ⟨decide (c i < 0),?_⟩
  have h (d : I → ℤ) : mass d = (∑ j ∈ univ.erase i, |d j|) + |d i| :=
    (sum_erase_add _ _ (mem_univ i)).symm
  rw [h,h c]
  have he : (∑ j ∈ univ.erase i, |(c - letter (some (i,decide (c i < 0)))) j|)
      = ∑ j ∈ univ.erase i, |c j| := by
    refine sum_congr rfl fun j hj => ?_
    have hn := (mem_erase.mp hj).1
    simp [letter,basis,hn]
  rw [he]
  rcases lt_or_gt_of_ne hi with h' | h'
  · simp [letter,basis,h',sign]
    rw [abs_of_nonpos (by omega : c i + 1 ≤ 0),abs_of_neg h']
    omega
  · simp [letter,basis,h'.not_gt,sign]
    rw [abs_of_nonneg (by omega : 0 ≤ c i - 1),abs_of_pos h']
    omega

theorem words_mem (n : ℕ) {c : I → ℤ} (hc : mass c ≤ n) : c ∈ words I n := by
  induction n generalizing c with
  | zero =>
    have hc' : c = 0 := by
      funext i
      have hi : |c i| ≤ mass c := single_le_sum (f := fun j => |c j|)
        (fun _ _ => abs_nonneg _) (mem_univ i)
      simp only [Pi.zero_apply]
      exact abs_nonpos_iff.mp (by omega)
    simp [words,hc']
  | succ n ih =>
    rw [words,mem_image]
    by_cases hx : c = 0
    · subst c
      exact ⟨(none,0),mem_product.mpr ⟨mem_univ _,ih (by simp)⟩,zero_add _⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨b,hb⟩ := mass_reduce (c := c) i hi
    exact ⟨(some (i,b),c - letter (some (i,b))),
      mem_product.mpr ⟨mem_univ _,ih (by dsimp only; omega)⟩,add_sub_cancel ..⟩

end CDComplexity.Cube
