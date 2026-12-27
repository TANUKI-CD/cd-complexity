import CDComplexity.Cube.Supply
import CDComplexity.Cube.Count

/-!
# The copy threshold of Proposition 5.5

There are two configurations of comparable size after the first one.
Both of their label sets can be indexed using at most next c t bits.
A final configuration only needs one label for each power of the
truncation parameter.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Classical
universe u

variable {L u₀ t c : ℕ} {p : ℕ → ℕ}

theorem Cloud.small_labels (G : Cloud (Fin L) u₀) (hL : L ≤ 2^t)
    (hg : Fintype.card G.A ≤ 2^width c t) :
    Fintype.card G.labels ≤ 2^next c t ∧ Fintype.card G.Active ≤ 2^next c t := by
  unfold next
  rw [pow_add,pow_add,two_mul (width c t),pow_add]
  constructor
  · apply G.labels_bound.trans
    rw [mul_assoc]
    exact Nat.mul_le_mul hL (Nat.mul_le_mul (by decide)
      (hg.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  · simp only [Active,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul (hL.trans (Nat.le_mul_of_pos_right _ (by positivity)))
      (Nat.mul_le_mul hg hg)

/-- Total degree of the first scale factor and the bit length of the
truncated ring's dimension. -/
def shift (p : ℕ → ℕ) (c t : ℕ) :=
  Cloud.pole (p t) (p (next c t)) (p (next c t))

def finalBits (p : ℕ → ℕ) (c t : ℕ) := bits (degree (shift p c t))

def copiesBits (p : ℕ → ℕ) (c t : ℕ) :=
  2*width c t + 2*width c (next c t) +
    (19*p (finalBits p c t) + 2 + finalBits p c t)

theorem finalBits_pos (p : ℕ → ℕ) (c t : ℕ) : 1 ≤ finalBits p c t :=
  bits_pos (by unfold degree;omega)

theorem finalBits_width (hp : Poly p) (c : ℕ) :
    ∃ b : ℕ, ∀ t, 1 ≤ t → finalBits p c t ≤ b * bits t := by
  have hn := hp.comp (next_poly c) (fun t _ => next_pos c t)
  have hs : Poly (shift p c) := (hn.times 6).add ((hn.times 2).add (hp.times 2))
  exact (hs.add (hs.add (.const 1))).width

theorem copiesBits_le (hp : Poly p) (c : ℕ) :
    ∃ C : ℕ, ∀ t, 1 ≤ t → copiesBits p c t ≤ C*t^4*bits t^3 := by
  obtain ⟨b,hb⟩ := finalBits_width hp c
  obtain ⟨d,hd⟩ := (((hp.times 19).add (.const 2)).add .linear).logarithmic hb
    (fun t _ => finalBits_pos p c t)
  obtain ⟨e,he⟩ := twice_width c
  refine ⟨2*c+2*e+d,fun t ht => ?_⟩
  have h₁ : width c t ≤ c*(t^4 * bits t^3) := by
    rw [width,mul_assoc]
    exact Nat.mul_le_mul_left _ (cost_lower ht)
  have h₂ := he t ht
  have h₃ := (hd t ht).trans (Nat.mul_le_mul_left d ((width_lower ht).trans (cost_lower ht)))
  unfold copiesBits
  linarith

set_option synthInstance.maxSize 1024 in
theorem Supply.cube (h : Supply p c) {R : Type u} [CommRing R] [Nontrivial R]
    (ht : 1 ≤ t) (hL : L ≤ 2^t)
    {T : Type} [Fintype T] (hT : 2^copiesBits p c t ≤ Fintype.card T) :
    TriRankLE (CDComplexity.cube (R := R) (L := L) (I := T)) (2^39*2^L*Fintype.card T) := by
  obtain ⟨G,hg⟩ := h t ht (Fin L) (by simpa using hL)
  obtain ⟨hl,ha⟩ := G.small_labels hL hg
  obtain ⟨H,hh⟩ := h _ (next_pos c t) G.labels hl
  obtain ⟨Z,hz⟩ := h _ (next_pos c t) G.Active ha
  obtain ⟨F,_⟩ := h _ (finalBits_pos p c t) (Fin (degree (shift p c t)))
    (by rw [Fintype.card_fin];exact bits_ge _)
  have hb : shift p c t + 1 ≤ 2^finalBits p c t :=
    (Nat.le_add_left _ _).trans (bits_ge (degree (shift p c t)))
  exact G.rank_bound H Z F ((G.columns_size H Z F hg hh hz hb).trans hT)

/-- Proposition 5.5 over arbitrary nonzero commutative rings, with integer logarithms.
The bound is uniform in the number of copies, including non-powers of two. -/
theorem rank_all : ∃ C : ℕ, ∀ (R : Type u) [CommRing R] [Nontrivial R],
    ∀ (L : ℕ) (T : Type) [Fintype T], 1 ≤ L →
      (let t := bits L
       2^(C*t^4*bits t^3) ≤ Fintype.card T) →
        TriRankLE (cube (R := R) (L := L) (I := T)) (2^39*2^L*Fintype.card T) := by
  obtain ⟨p,c,hp,h⟩ := supply
  obtain ⟨C,hC⟩ := copiesBits_le hp c
  refine ⟨C,?_⟩
  intro R _ _ L T _ hL hT
  exact h.cube (bits_pos hL) (bits_ge L)
    ((Nat.pow_le_pow_right (by decide) (hC _ (bits_pos hL))).trans hT)

end CDComplexity.Cube
