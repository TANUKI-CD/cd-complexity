import CDComplexity.Walsh.Free

/-!
# Routing the identity with a low-dimensional binary pairing

A label selects one coordinate per letter. The dot product of the
indicator vectors counts matches modulo two. A degree-a binomial
interpolant handles every odd count in a word of length 2a+1, and
the free rectangles cancel its contribution at even counts.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh.Rectangles
open Finset
open Classical

abbrev Axes (L h r : ℕ) := Fin L × Letter h r

variable {R : Type*} [CommRing R] {L h r a : ℕ}
  {X : Type} [Fintype X] [DecidableEq X]

def direction (v : Labels L X) (i : Fin L × X) : Bit := if v i.1=i.2 then 1 else 0

theorem dot (v w : Labels L X) :
    ∑ i, direction v i * direction w i = ((equalSites v w).card:Bit) := by
  rw [Fintype.sum_prod_type,equalSites,←sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (v i)]
  · simp [direction,eq_comm]
  · intro j hj; simp [direction,Ne.symm hj]

omit [Fintype X] in
theorem full (v w : Labels L X) : (equalSites v w).card = L ↔ v=w := by
  have h : (equalSites v w).card = (univ : Finset (Fin L)).card ↔ v=w := by
    rw [equalSites,card_filter_eq_iff]
    simp [funext_iff]
  simpa using h

theorem bits_even {n : ℕ} (hn : Even n) : (n:Bit) = 0 := by
  obtain ⟨k,rfl⟩ := hn
  rw [Nat.cast_add,←two_mul,show (2:Bit) = 0 by decide,zero_mul]

theorem interpolate_id (h2 : IsUnit (2:R)) (a : ℕ) :
    ∃ p : ℕ → R, Binomial a p ∧ ∀ n ≤ 2*a+1, ¬Even n → p n = if n=2*a+1 then 1 else 0 := by
  obtain ⟨p,hp,h⟩ := Binomial.interpolate h2 (Or.inr rfl) 1 a (fun i => if i=a then 1 else 0)
  refine ⟨p,hp,fun n hn he => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.not_even_iff_odd.mp he
  rw [add_comm (2*k),h k (by omega)]
  split <;> split <;> first | rfl | omega

theorem routing (h2 : IsUnit (2:R)) (a h r : ℕ) [NeZero r] :
    ∃ ρ : Routing R (Words (2*a+1) h r) (Axes (2*a+1) h r)
        (Paid (2*a+1) a (Letter h r)) (Keys (2*a+1) h r),
      ρ.free.incidences ≤ 2*(h*r+1)^(2*a+1)*Fintype.card (Words (2*a+1) h r) := by
  obtain ⟨p,hp,he⟩ := interpolate_id h2 a
  obtain ⟨c,hc⟩ := coefficients hp
  refine ⟨⟨direction,?_,pay _ _ _ c,free _ _ _ p,?_,?_⟩,free_size ..⟩
  · intro v
    rw [dot,(full v v).mpr rfl,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      show (2:Bit) = 0 by decide,zero_mul,zero_add]
  · intro t v w hv hw
    obtain ⟨h₁,rfl⟩ := (through p).mp ⟨hv,hw⟩
    rw [dot,←same_keys]
    exact bits_even h₁
  · intro v w
    rw [pay_entry,←hc,free_entry]
    by_cases hn : Even (equalSites v w).card
    · have hv : v ≠ w := by
        intro h
        rw [(full v w).mpr h] at hn
        obtain ⟨k,hk⟩ := hn
        omega
      simp [hn,hv]
    · have hl : (equalSites v w).card ≤ 2*a+1 := (card_filter_le _ _).trans_eq (by simp)
      simp [hn,he _ hl hn,full]

theorem letter_card (h r : ℕ) : Fintype.card (Letter h r) = r^h := by simp [Letter]
theorem word_card (L h r : ℕ) : Fintype.card (Words L h r) = (r^h)^L := by
  simp [Words,Labels]
theorem axes_card (L h r : ℕ) : Fintype.card (Axes L h r) = L*r^h := by
  simp [Axes]

end CDComplexity.Walsh.Rectangles
