import CDComplexity.Local.Slice

/-!
# Width estimates for pairs of indices

Pair equal positions in successive blocks. During a step, at most
three positions lack a compensating deletion. At the end at most six
positions can fail to be marked on both sides. This slightly weaker
last estimate suffices with a larger constant number of positions.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Finset

variable {a b d t z L : ℕ}

def upWidth (Y : Slice a b) (d : ℕ) :=
  ∏ s, max (Fintype.card Y.X * Fintype.card (Mon b (d+1)))
    (Fintype.card (Y.part s).Y * Fintype.card (Mon b (d+1+1)))

def endWidth (X Y : Slice a b) :=
  ∏ s, max (Fintype.card (X.part s).Y * Fintype.card Y.X)
    (Fintype.card X.X * Fintype.card (Y.part s).Y)

def loss (z a : ℕ) := 2^a * z^(6*a)

theorem loss_pos (hz : 1 ≤ z) (a : ℕ) : 1 ≤ loss z a := by
  unfold loss;exact Nat.mul_pos (by positivity) (pow_pos hz _)

theorem Slice.shrink (Y : Slice a b) (s : Fin a) (hb : 0 < b) :
    Fintype.card (Y.part s).Y ≤ Fintype.card Y.X :=
  Fintype.card_le_of_injective _ ((Y.part s).pick ⟨0,hb⟩).injective

theorem upWidth_bound (Y : Slice a b) (hy : Y.Good z t) (ht : t ≤ a)
    (hz : 1 ≤ z) (hb : (d+1)*z^(t+1) = b) :
    upWidth Y d ≤ Fintype.card Y.Full * Fintype.card (Block a b d) * loss z a := by
  obtain ⟨m,hm⟩ := hy
  have hb' : 0 < b := by rw [←hb];positivity
  let f (s : Fin a) := if s ∈ m.val then 1 else z^t
  have hf (s : Fin a) :
      z^t * Fintype.card (Y.part s).Y ≤ Fintype.card Y.X * f s := by
    unfold f
    split
    · simpa only [mul_one] using hm s ‹_›
    · rw [mul_comm]
      exact Nat.mul_le_mul_right _ (Y.shrink s hb')
  have hu : Fintype.card (Mon b (d+1+1)) ≤
      (2*z)*z^t * Fintype.card (Mon b (d+1)) := by
    apply (Mon.big hb).trans
    apply Nat.mul_le_mul_right
    have : 1 ≤ z^t * z := Nat.mul_pos (pow_pos hz _) hz
    rw [pow_succ]
    nlinarith
  let w := Fintype.card Y.X * Fintype.card (Mon b (d+1))
  calc
    _ ≤ ∏ s, (w * (2*z)) * f s := by
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro s _
      apply max_le
      · change w ≤ _
        apply le_trans (le_mul_of_one_le_right (Nat.zero_le w) (by omega : 1 ≤ 2*z))
        apply le_mul_of_one_le_right (Nat.zero_le _)
        unfold f
        split
        · exact le_rfl
        · exact Nat.one_le_pow _ _ hz
      · calc
          _ ≤ Fintype.card (Y.part s).Y * ((2*z)*z^t * Fintype.card (Mon b (d+1))) :=
            Nat.mul_le_mul_left _ hu
          _ = (z^t * Fintype.card (Y.part s).Y) * ((2*z)*Fintype.card (Mon b (d+1))) :=
            by ring
          _ ≤ _ := (Nat.mul_le_mul_right _ (hf s)).trans (le_of_eq (by unfold w;ring))
    _ ≤ _ := by
      have hf' : ∏ s, f s = (z^t)^(univ \ m.val).card := by
        have eq (s : Fin a) : f s = if s ∉ m.val then z^t else 1 := by
          by_cases h : s ∈ m.val <;> simp [h,f]
        simp only [eq,← prod_filter,prod_const,sdiff_eq_filter]
      unfold Slice.Full Block
      rw [prod_mul_distrib,hf',prod_const,card_univ,Fintype.card_fin,
        mul_pow,mul_pow,← pow_mul,Fintype.card_pi_const,Fintype.card_pi_const]
      have hm' : (univ \ m.val).card ≤ 3 := by
        have := card_sdiff_add_card_eq_card (subset_univ m.val)
        rw [card_univ,Fintype.card_fin] at this
        have := m.property
        omega
      have he : z^(a + t*(univ \ m.val).card) ≤ z^(6*a) := by
        apply Nat.pow_le_pow_right hz
        have := Nat.mul_le_mul ht hm'
        omega
      rw [pow_add] at he
      unfold loss
      rw [mul_pow]
      apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
      exact le_of_eq (by ring)

theorem endWidth_bound (X Y : Slice a b) (hx : X.Good z a) (hy : Y.Good z a)
    (hz : 1 ≤ z) (hb : 0 < b) (hl : L ≤ z^(a*a)) :
    endWidth X Y * L ≤ Fintype.card X.Full * Fintype.card Y.Full * z^(6*a) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  let S := m.val ∩ n.val
  have hs : a ≤ S.card + 6 := by
    have hu := card_union_add_card_inter m.val n.val
    have hb' := card_le_univ (m.val ∪ n.val)
    rw [Fintype.card_fin] at hb'
    have := m.property
    have := n.property
    unfold S
    omega
  let f (s : Fin a) := if s ∈ S then z^a else 1
  have he : endWidth X Y * (∏ s, f s) ≤ Fintype.card X.Full * Fintype.card Y.Full := by
    unfold Slice.Full
    rw [endWidth,← prod_mul_distrib,Fintype.card_pi_const,
      Fintype.card_pi_const,← mul_pow]
    apply le_trans (b := ∏ _s : Fin a, Fintype.card X.X * Fintype.card Y.X)
    · apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro s _
      rw [←max_mul_mul_right]
      unfold f
      split
      · rename_i h
        obtain ⟨h₁,h₂⟩ := mem_inter.mp h
        apply max_le
        · rw [mul_right_comm,mul_comm _ (z^a)]
          exact Nat.mul_le_mul_right _ (hm s h₁)
        · rw [mul_assoc,mul_comm _ (z^a)]
          exact Nat.mul_le_mul_left _ (hn s h₂)
      · rw [mul_one,mul_one]
        exact max_le (Nat.mul_le_mul_right _ (X.shrink s hb))
          (Nat.mul_le_mul_left _ (Y.shrink s hb))
    · simp
  have hf : ∏ s, f s = (z^a)^S.card := by simp [f]
  rw [hf,←pow_mul] at he
  have hh : L ≤ z^(a*S.card) * z^(6*a) := by
    rw [←pow_add]
    exact hl.trans (Nat.pow_le_pow_right hz (by nlinarith [Nat.mul_le_mul_left a hs]))
  exact (Nat.mul_le_mul_left _ hh).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ he)

end CDComplexity.Local
