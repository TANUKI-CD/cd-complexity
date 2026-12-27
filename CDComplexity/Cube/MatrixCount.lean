import CDComplexity.Cube.Rectangular
import CDComplexity.Cube.Supply

/-!
# Applying the shifts to an arbitrary matrix pencil

The first point set is indexed by the labels of the fixed matrices.
Only powers in the truncated coefficient ring index the second set.
In particular the row and column dimensions never enter the copy threshold.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.Arithmetic Classical
open scoped Kronecker
universe w

variable {R : Type w} [CommRing R] [Nontrivial R] {I X Y K : Type} [Fintype I]
  [Fintype X] [Fintype Y] [Fintype K] {u v : ℕ}

namespace Cloud
variable (G : Cloud I u) (F : Cloud (Fin (degree (6*u))) v)

abbrev batch := G.A × (F.groups × Fin (6*u+1))

abbrev products (X Y : Type) := ((X × G.B) ⊕ (Y × G.B)) × F.operations

theorem batch_pos : 0 < Fintype.card (G.batch F) := by
  unfold batch
  rw [Fintype.card_prod, Fintype.card_prod F.groups _]
  exact Nat.mul_pos G.pos (Nat.mul_pos F.groups_pos Fintype.card_pos)

theorem batch_size {g b : ℕ} (hg : Fintype.card G.A ≤ 2^g) (hb : 6*u+1 ≤ 2^b) :
    Fintype.card (G.batch F) ≤ 2^(g+(19*v+2+b)) := by
  unfold batch
  rw [Fintype.card_prod, Fintype.card_prod F.groups _, Fintype.card_fin, pow_add,
    pow_add (2:ℕ) (19*v+2)]
  exact Nat.mul_le_mul hg (Nat.mul_le_mul F.groups_size hb)

theorem products_size :
    Fintype.card (G.products F X Y) ≤
      2^17 * (Fintype.card X + Fintype.card Y) * Fintype.card (G.batch F) := by
  unfold products batch
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod X _, Fintype.card_prod Y _,
    ← add_mul, Fintype.card_prod G.A _, Fintype.card_prod F.groups _, Fintype.card_fin]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ G.expand) F.operations_size).trans ?_
  have he : degree (6*u) ≤ 2*(6*u+1) := by unfold degree;omega
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2^10) he))) ?_
  exact le_of_eq (by ring)

theorem shared_factorization (M : I → Matrix X Y R) :
    Factored (fun i => M i ⊗ₖ (1 : Matrix (G.batch F) (G.batch F) R)) 1 (G.products F X Y) := by
  let f := algebraMap R (Truncated R (6*u))
  have h : Factored (fun i => (M i ⊗ₖ (1 : Matrix G.A G.A R)).map f)
      (parameter R (6*u) ^ (6*u)) ((X × G.B) ⊕ (Y × G.B)) := by
    refine (G.shared_list (nilpotent R (6*u)) (fun i => (M i).map f)).congr ?_
    intro i
    congr 1
    ext ⟨x,j⟩ ⟨y,k⟩
    by_cases he : j=k <;> simp [he]
  exact (h.descend (F.multiplier (powers R (6*u)))).regroup

theorem shared_bound (M : I → Matrix X Y R) (hk : Fintype.card (G.batch F) ≤ Fintype.card K) :
    HasBilinearRankAtMost (R := R) (rectangular (K := K) M)
      (2^18 * (Fintype.card X + Fintype.card Y) * Fintype.card K) := by
  rw [show (2:ℕ)^18 = 2*2^17 by decide, mul_assoc 2 (2^17)]
  exact (G.shared_factorization F M).rectangular_group (G.batch_pos F) hk (G.products_size F)

end Cloud

variable {p : ℕ → ℕ} {c t : ℕ}

def powerBits (p : ℕ → ℕ) (t : ℕ) := bits (degree (6*p t))

def matrixBits (p : ℕ → ℕ) (c t : ℕ) := width c t + (19*p (powerBits p t)+2+powerBits p t)

theorem powerBits_pos (p : ℕ → ℕ) (t : ℕ) : 1 ≤ powerBits p t :=
  bits_pos (by unfold degree;omega)

theorem matrixBits_le (hp : Poly p) (c : ℕ) :
    ∃ D : ℕ, ∀ t, 1 ≤ t → matrixBits p c t ≤ D*t^2*bits t := by
  have hh : Poly (fun t => degree (6*p t)) := (hp.times 6).add ((hp.times 6).add (.const 1))
  obtain ⟨b,hb⟩ := hh.width
  obtain ⟨d,hd⟩ := (((hp.times 19).add (.const 2)).add .linear).logarithmic
    (g := powerBits p) hb (fun t _ => powerBits_pos p t)
  refine ⟨c+d,fun t ht => ?_⟩
  have h := (hd t ht).trans (Nat.mul_le_mul_left d (width_lower ht))
  unfold matrixBits width
  linarith

theorem Supply.matrices (h : Supply p c) (M : I → Matrix X Y R) (ht : 1 ≤ t)
    (hi : Fintype.card I ≤ 2^t) (hk : 2^matrixBits p c t ≤ Fintype.card K) :
    HasBilinearRankAtMost (R := R) (rectangular (K := K) M)
      (2^18 * (Fintype.card X + Fintype.card Y) * Fintype.card K) := by
  obtain ⟨G,hg⟩ := h t ht I hi
  obtain ⟨F,_⟩ := h _ (powerBits_pos p t) (Fin (degree (6*p t)))
    (by rw [Fintype.card_fin];exact bits_ge _)
  have hb : 6*p t + 1 ≤ 2^powerBits p t :=
    (Nat.le_add_left _ _).trans (bits_ge (degree (6*p t)))
  exact G.shared_bound F M ((G.batch_size F hg hb).trans hk)

theorem rectangular_rank_bits :
    ∃ D : ℕ, ∀ (R : Type w) [CommRing R] [Nontrivial R],
      ∀ (I X Y K : Type) [Fintype I] [Fintype X] [Fintype Y] [Fintype K],
      1 ≤ Fintype.card I →
      (let t := bits (Fintype.card I)
       2^(D*t^2*bits t) ≤ Fintype.card K) →
      ∀ M : I → Matrix X Y R, HasBilinearRankAtMost (R := R) (rectangular (K := K) M)
        (2^18 * (Fintype.card X + Fintype.card Y) * Fintype.card K) := by
  obtain ⟨p,c,hp,h⟩ := supply
  obtain ⟨D,hD⟩ := matrixBits_le hp c
  refine ⟨D,?_⟩
  intro R _ _ I X Y K _ _ _ _ hi hk M
  exact h.matrices M (bits_pos hi) (bits_ge _)
    ((Nat.pow_le_pow_right (by decide) (hD _ (bits_pos hi))).trans hk)

end CDComplexity.Cube
