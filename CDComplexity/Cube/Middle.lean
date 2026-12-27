import CDComplexity.Cube.Selection
import Mathlib.Data.Matrix.Block

/-!
# The middle coordinate in the edge identity

The two variants of (7.6) are the two off-diagonal blocks of one
matrix on A ⊕ B, where B contains all shifts of A. The diagonal
blocks are zero even if some points of −A and B coincide.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube.Cloud
open Matrix
open scoped Matrix

variable {R : Type*} [CommRing R] {L u : ℕ} (G : Cloud (Fin L) u)

abbrev Mark := G.A ⊕ G.B

def point : G.Mark → Point G.k
  | .inl x => -x.val
  | .inr s => s.val

def middle (R : Type*) [CommRing R] (i : Fin L) : Matrix G.Mark G.Mark R :=
  Matrix.fromBlocks 0 (G.M R i) (G.M R i)ᵀ 0

theorem compatible (i : Fin L) (p q : G.Mark) (h : G.middle R i p q ≠ 0) :
    G.point p + G.point q = G.v i := by
  cases p with
  | inl x =>
    cases q with
    | inl y => exact (h rfl).elim
    | inr s =>
      have he : s = G.shift i x := by
        by_contra hn
        exact h (ite_eq_right hn)
      subst s
      simp [point]
  | inr s =>
    cases q with
    | inl x =>
      have he : s = G.shift i x := by
        by_contra hn
        exact h (ite_eq_right hn)
      subst s
      simp [point]
    | inr y => exact (h rfl).elim

def collapse (t : R) : Matrix G.A G.Mark R :=
  Matrix.of fun x p => Sum.elim (fun a => G.pre t x a)
    (fun b => (G.pre t * ∑ j, G.D t j) x b) p

def expandRight (t : R) : Matrix G.Mark G.A R :=
  Matrix.of fun p y => Sum.elim (fun a => G.post t a y)
    (fun b => ((∑ j, G.Q t j) * G.post t) b y) p

theorem remove_middle {t : R} (ht : IsNilpotent t) (i : Fin L) :
    G.collapse t * G.middle R i * G.expandRight t =
      t^(2*u) • (1 : Matrix G.A G.A R) := by
  have he : G.collapse t * G.middle R i * G.expandRight t =
      G.pre t * (∑ j, G.D t j) * (G.M R i)ᵀ * G.post t +
      G.pre t * G.M R i * ((∑ j, G.Q t j) * G.post t) := by
    ext x y
    simp only [collapse,middle,expandRight,Matrix.add_apply,Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,add_zero]
  rw [he,← G.all_labels ht i,Matrix.mul_add,Matrix.add_mul]
  simp only [Matrix.mul_assoc,add_comm]

def angle (i : Fin L) (p : G.Mark) : Point G.k :=
  G.v i - (G.point p + G.point p)

def labels : Finset (Fin L × Point G.k) :=
  Finset.univ.image fun z : Fin L × G.Mark => (z.1,G.angle z.1 z.2)

def label (i : Fin L) (p : G.Mark) : G.labels :=
  ⟨(i,G.angle i p),Finset.mem_image.mpr ⟨(i,p),Finset.mem_univ _,rfl⟩⟩

theorem labels_bound :
    Fintype.card G.labels ≤ L * (65*Fintype.card G.A) := by
  rw [Fintype.card_coe]
  refine Finset.card_image_le.trans ?_
  simp only [Finset.card_univ, Fintype.card_prod,Fintype.card_fin,Mark,Fintype.card_sum]
  exact Nat.mul_le_mul_left L (by have := G.expand; omega)

theorem variable_angle {i : Fin L} {p q : G.Mark} (h : G.point p + G.point q = G.v i)
    (x y : G.A) :
    y.val - (G.shift i x).val + (G.point q + G.point q) = y.val - x.val + G.angle i p ∧
    (G.shift i y).val - x.val - (G.point p + G.point p) = y.val - x.val + G.angle i p := by
  rw [shift_val,shift_val,angle,← h]
  constructor <;> abel

end CDComplexity.Cube.Cloud
