import CDComplexity.Border.Formal

/-! # Linear maps and minors for formal border rank

The arguments in Section 2 work over rings with zero divisors. A nonzero
minor need not stay nonzero in any residue field. We therefore take the
constant coefficient of its determinant over the original ring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Border OpenTanuki

variable {R I J K I' J' K' : Type*} [CommRing R] {d r m n k : ℕ}

namespace FormalLE

variable {T : I → J → K → R}

theorem cycle (h : FormalLE T r) : FormalLE (fun j k i => T i j k) r := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨b,c,a,fun j k i => by simpa only [mul_assoc, mul_comm, mul_left_comm] using h i j k⟩

theorem first [Fintype I] (h : FormalLE T r) (L : I' → I → R) :
    FormalLE (fun i' j k => ∑ i, L i' i * T i j k) r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨fun l i' => ∑ i, seriesC (L i' i) * a l i, b, c, fun i' j k => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Lead.sum
  intro i
  simpa only [Finset.mul_sum, mul_assoc] using (Lead.const (L i' i)).times (h i j k)

/-- The rows of the three matrices specify the images of the new basis
vectors. No injectivity or invertibility is required. -/
theorem linear [Fintype I] [Fintype J] [Fintype K] (h : FormalLE T r)
    (L : I' → I → R) (M : J' → J → R) (N : K' → K → R) :
    FormalLE (fun i' j' k' => ∑ k, N k' k * ∑ j, M j' j * ∑ i, L i' i * T i j k) r :=
  (((h.first L).cycle.first M).cycle.first N).cycle

/-- Padding both factors by zero makes them square. One of the new
columns vanishes, so the product has zero determinant over any ring. -/
private theorem det_short (a b : Fin d → Fin r → R) (hr : r < d) :
    (Matrix.of fun i j => ∑ l, a i l * b j l).det = 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr.le
  let A : Matrix (Fin (r+s)) (Fin (r+s)) R :=
    Matrix.of fun i => Fin.append (a i) (0 : Fin s → R)
  let B : Matrix (Fin (r+s)) (Fin (r+s)) R :=
    Matrix.of fun l j => Fin.append (b j) (0 : Fin s → R) l
  have he : (Matrix.of fun i j => ∑ l, a i l * b j l) = A * B := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_add, A, B]
  have hz : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.natAdd r (⟨0, by omega⟩ : Fin s))
    intro i
    exact Fin.append_right _ _ _
  rw [he, Matrix.det_mul, hz, zero_mul]

private theorem lead_det {M : Matrix (Fin d) (Fin d) (LaurentSeries R)}
    {N : Matrix (Fin d) (Fin d) R} (h : ∀ i j, Lead 0 (M i j) (N i j)) :
    Lead 0 M.det N.det := by
  choose p hp he using fun i j => (h i j).to_powerSeries
  let P := Matrix.of p
  have hM : seriesPS.mapMatrix P = M := Matrix.ext he
  have hN : PowerSeries.constantCoeff.mapMatrix P = N := Matrix.ext hp
  have hd := Lead.of_powerSeries P.det
  rwa [RingHom.map_det, RingHom.map_det, hM, hN] at hd

/-- A minor of any flattening bounds the length of a degeneration.
Use `cycle` for the two other orders of the arguments. -/
theorem minor (h : FormalLE T r) (x : Fin d → I) (y : Fin d → J) (z : Fin d → K)
    (hne : (Matrix.of fun i j => T (x i) (y j) (z j)).det ≠ 0) : d ≤ r := by
  by_contra! hr
  obtain ⟨a,b,c,h⟩ := h
  let A := fun i l => a l (x i)
  let B := fun j l => b l (y j) * c l (z j)
  have hd := lead_det (M := Matrix.of fun i j => ∑ l, A i l * B j l)
    (N := Matrix.of fun i j => T (x i) (y j) (z j))
    (fun i j => by simpa only [Matrix.of_apply, A, B, mul_assoc] using h (x i) (y j) (z j))
  rw [det_short A B hr] at hd
  exact hne (hd.uniq (Lead.zero 0))

/-- Fix the last argument before taking a minor. -/
theorem restriction [Fintype K] (h : FormalLE T r) (w : K → R)
    (x : Fin d → I) (y : Fin d → J)
    (hne : (Matrix.of fun i j => ∑ k, w k * T (x i) (y j) k).det ≠ 0) : d ≤ r :=
  (h.cycle.cycle.first (fun _ : Unit => w)).cycle.minor x y (fun _ => ()) hne

end FormalLE

theorem formalRank_add (S T : Tensor m n k R) :
    formalRank (fun i j o => S i j o + T i j o) ≤ formalRank S + formalRank T :=
  formalRank_le_iff.mpr ((formalRank_le_iff.mp le_rfl).add (formalRank_le_iff.mp le_rfl))

theorem formalRank_linear {m' n' k' : ℕ} (T : Tensor m n k R)
    (L : Fin m' → Fin m → R) (M : Fin n' → Fin n → R) (N : Fin k' → Fin k → R) :
    formalRank (fun i' j' k' => ∑ o, N k' o * ∑ j, M j' j * ∑ i, L i' i * T i j o)
      ≤ formalRank T :=
  formalRank_le_iff.mpr ((formalRank_le_iff.mp le_rfl).linear L M N)

theorem formalRank_minor (T : Tensor m n k R)
    (x : Fin d → Fin m) (y : Fin d → Fin n) (z : Fin d → Fin k)
    (hne : (Matrix.of fun i j => T (x i) (y j) (z j)).det ≠ 0) :
    d ≤ formalRank T :=
  (formalRank_le_iff.mp le_rfl).minor x y z hne

theorem formalRank_restriction (T : Tensor m n k R) (w : Fin k → R)
    (x : Fin d → Fin m) (y : Fin d → Fin n)
    (hne : (Matrix.of fun i j => ∑ o, w o * T (x i) (y j) o).det ≠ 0) :
    d ≤ formalRank T :=
  (formalRank_le_iff.mp le_rfl).restriction w x y hne

end CDComplexity
