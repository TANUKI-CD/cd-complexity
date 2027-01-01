import CDComplexity.Address.Route
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A grid of fixed height and growing alphabet

The first row uses one fixed slot. The other rows use arbitrary slots
so a single working bit for every pattern and digit takes b^(d+1)
bits for d+1 rows and b letters. The cost of the fixed slot is a
factor b in the volume.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace CDComplexity.Address
open Fintype

abbrev Rows (d : ℕ) := Fin (d+1)
abbrev Patterns (d b : ℕ) := Fin d → Fin b

def copies (d b : ℕ) := card (Copies (Patterns d b) (Rows d) (Fin b))
def overhead (d b : ℕ) := 9^(d+1) * b
def charge (d b n r : ℕ) := overhead d b * flowRate (Rows d) (Fin b) n r

variable {d b L : ℕ}

theorem alphabet_bound (hb : 1 ≤ b) : (b+2)^b ≤ 9*b^b := by
  have hb' : 0 < (b:ℝ) := by positivity
  have hs : (b:ℝ)+2 ≤ b * Real.exp (2/b) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2/b)) hb'.le
    rwa [mul_add,mul_div_cancel₀ _ hb'.ne',mul_one,add_comm] at h
  have he : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have h := pow_le_pow_left₀ (by positivity) hs b
  rw [mul_pow,←Real.exp_nat_mul,mul_div_cancel₀ _ hb'.ne',mul_comm] at h
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem site_card (d b : ℕ) :
    card (Site (Patterns d b) (Rows d) (Fin b)) =
      b^d * b^((d+1)*b-(d+1)) := by
  simp only [Site,Patterns,Spare,Rows,card_prod,card_fun,card_fin]

theorem word_card (d b : ℕ) :
    card (Word (Rows d) (Fin b)) = (b+2)^((d+1)*b) := by
  simp [Word,Letter,Rows,card_option,Nat.add_assoc]

theorem volume_ratio (d : ℕ) (hb : 1 ≤ b) :
    card (Word (Rows d) (Fin b)) ≤
      overhead d b * card (Site (Patterns d b) (Rows d) (Fin b)) := by
  rw [word_card,site_card,mul_comm (d+1) b,pow_mul]
  apply (Nat.pow_le_pow_left (alphabet_bound hb) (d+1)).trans
  rw [mul_pow,←pow_mul,overhead,mul_assoc (9^(d+1)),←mul_assoc b,←pow_succ',←pow_add]
  rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_left (d+1) hb)]

theorem copies_pos (d : ℕ) (hb : 1 ≤ b) : 0 < copies d b := by
  let : NeZero b := ⟨by omega⟩
  exact card_pos

theorem available (d : ℕ) (hb : 1 ≤ b) (hL : L ≤ b^(d+1)) (n r : ℕ) :
    Route L n r (copies d b * (L*2)) (charge d b n r) := by
  let p : Patterns d b ↪ (Rows d → Fin b) :=
    ⟨fun c => Fin.cons ⟨0,hb⟩ c,by
      intro c e h
      funext i
      simpa using congrFun h i.succ⟩
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin L) ≤ card (Rows d → Fin b) by simpa [Rows] using hL)
  intro R A _ _ _ T I J _ _ _ q V N S hn h2 hq ht y hy
  exact route p x (volume_ratio d hb) n r hn h2 hq ht y hy

end CDComplexity.Address
