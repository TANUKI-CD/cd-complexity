module

public import OctonionRank.RankTwenty.InitialRules

@[expose] public section


namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

variable {D : Ideal (Grade I)}

def LiesIn (I : Ideal R) (n : ℕ) (D : Ideal (Grade I)) (a : R) :=
  ∃ x ∈ D, Lead I n a x

theorem LiesIn.add (ha : LiesIn I n D a) (hb : LiesIn I n D b) : LiesIn I n D (a+b) := by
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨y,hy,hb⟩ := hb
  exact ⟨_,D.add_mem hx hy,ha.add hb⟩

theorem LiesIn.mul (b : R) (ha : LiesIn I n D a) : LiesIn I n D (b*a) := by
  obtain ⟨x,hx,ha⟩ := ha
  exact ⟨_,D.mul_mem_left (symbol (orderZero I b)) hx,by simpa using (lead (orderZero I b)).mul ha⟩

theorem liesIn_span {G : Set R} (h : ∀ b ∈ G, LiesIn I n D b) (ha : a ∈ Ideal.span G) :
    LiesIn I n D a := by
  refine Submodule.span_induction (p := fun a _ => LiesIn I n D a) h
    ⟨_,D.zero_mem,lead_zero _ _⟩ (fun _ _ _ _ ha hb => ha.add hb) ?_ ha
  exact fun r a _ h => h.mul r

theorem power_next {D : Ideal R} (ha : a ∈ D^n) (hb : b ∈ D) : a*b ∈ D^(n+1) := by
  rw [mul_comm]
  exact orderStep hb ha

theorem liesIn_power (h : ∀ a ∈ I, LiesIn I 1 D a) (ha : a ∈ I^n) :
    LiesIn I n (D^n) a := by
  induction n generalizing a with
  | zero => exact ⟨symbol ha,orderZero D (symbol ha),lead ha⟩
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on (C := fun b => LiesIn I (n+1) (D^(n+1)) b)
      ha ?_ (fun _ _ ha hb => ha.add hb)
    intro a ha b hb
    obtain ⟨x,hx,ha⟩ := ih ha
    obtain ⟨y,hy,hb⟩ := h b hb
    have ht := power_next (R := Grade I) (D := D) (n := n) (a := x) (b := y) hx hy
    refine ⟨x*y,?_,ha.mul hb⟩
    exact ht

theorem from_graded (hh : ∃ k, I^k = ⊥) (h : ∀ a ∈ I, LiesIn I 1 D a)
    (he : D^n = ⊥) : I^n = ⊥ := by
  have hs : I^n ≤ I^(n+1) := by
    intro a ha
    obtain ⟨x,hx,hx'⟩ := liesIn_power h ha
    exact hx'.zero_iff.mp (by simpa [he] using hx)
  have hk (k : ℕ) : I^n ≤ I^(n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, pow_succ]
      rw [pow_succ] at hs
      exact hs.trans (by gcongr)
  obtain ⟨k,hk'⟩ := hh
  exact eq_bot_iff.mpr ((hk k).trans ((Ideal.pow_le_pow_right (by omega : k ≤ n+k)).trans hk'.le))

theorem init_power_mem (h : ∀ a ∈ I, LiesIn I 1 D a) {x : Grade I} (ha : Lead I n a x) :
    x ∈ D^n := by
  obtain ⟨y,hy,hb⟩ := liesIn_power h ha.mem
  rwa [ha.eq hb]

end
end OctonionRank.RankTwenty.Initial
