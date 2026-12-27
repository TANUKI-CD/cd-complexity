import CDComplexity.Border.PoleLimit

/-!
# Collecting the selected coefficients

Writing the skew matrix as a sum over oriented edges keeps the
coefficient calculation independent of any enumeration of the tree.
-/

set_option autoImplicit false
noncomputable section
open scoped Ring
namespace CDComplexity.Border
open MachineProofs.CayleyDickson

variable {n : ℕ} {A : Type*} [CommRing A] {ι half : A}

def turns (half : A) (p q : Node n) : LaurentSeries A :=
  ∑ e : Edge n, if p = e.src ∧ q = e.dst then rotation half e else 0

def contribution (ι half : A) (p q r : Node n) : A :=
  ∑ e : Edge n, if p = e.src ∧ q = e.dst then
    (if r = e.tip then selected ι half e else 0) else 0

theorem diff_lead (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (hh : half*2 = 1)
    {i j k : Fin 3} (hij : j = i+1) (hik : i ≠ k) (hjk : j ≠ k) (p q r : Node n) :
    Lead 0 ((poles hi htwo n).diff (skew (turns half)) (i,p) (j,q) (k,r))
      (contribution ι half p q r) := by
  subst j
  rw [Fractions.diff, skew_next, turns, Finset.sum_mul, Finset.sum_mul, contribution]
  refine Lead.sum fun e => ?_
  by_cases he : p = e.src ∧ q = e.dst
  · rw [ite_eq_left he, ite_eq_left he, he.1, he.2]
    exact edgeCoeff_limit hi htwo hh hik hjk e r
  · rw [ite_eq_right he, ite_eq_right he, zero_mul, zero_mul]
    exact Lead.zero _

private theorem four_sums {I J : Type*} [Fintype I] [Fintype J] (f : I → I → I → J → A) :
    (∑ p, ∑ q, ∑ r, ∑ e, f p q r e) = ∑ e, ∑ p, ∑ q, ∑ r, f p q r e := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_comm

theorem contracted (ι half : A) (x y z : Coordinates A n) :
    (∑ p, ∑ q, ∑ r, g ι p x * g ι q y * g ι r z * contribution ι half p q r) =
      -ι * edgeTree ι half x y z := by
  simp only [contribution, Finset.mul_sum]
  rw [four_sums, edgeTree, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single e.src]
  · rw [Fintype.sum_eq_single e.dst]
    · simp [mul_ite, selected]
      ring
    · intro q hq; simp [hq]
  · intro p hp; simp [hp]

theorem contract_cyclic (ι half : A) (x y z : Coordinates A n) :
    (∑ p, ∑ q, ∑ r, g ι p x * g ι q y * g ι r z *
      (contribution ι half p q r + contribution ι half q r p + contribution ι half r p q)) =
      -ι * cycTree ι half x y z := by
  simp only [mul_add, Finset.sum_add_distrib, cycTree, ← contracted]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_assoc, mul_left_comm]

theorem third_lead (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (hh : half*2 = 1)
    (x y z : Coordinates A n) :
    Lead 0 (third (poles hi htwo n) (turns half) (seriesC ι)
        (seriesC ∘ x) (seriesC ∘ y) (seriesC ∘ z))
      (-ι * cycTree ι half x y z) := by
  rw [third, ← contract_cyclic]
  refine Lead.sum fun p => Lead.sum fun q => Lead.sum fun r => ?_
  rw [← map_g, ← map_g, ← map_g, ← map_mul, ← map_mul]
  apply (Lead.const _).times
  exact ((diff_lead hi htwo hh (i := 0) (j := 1) (k := 2) rfl (by decide) (by decide)
    p q r).add (diff_lead hi htwo hh (i := 1) (j := 2) (k := 0) rfl
      (by decide) (by decide) q r p)).add
    (diff_lead hi htwo hh (i := 2) (j := 0) (k := 1) rfl (by decide) (by decide) r p q)

theorem map_pairTree {B : Type*} [CommRing B] (f : A →+* B) (x y : Coordinates A n) :
    f (pairTree ι half x y) = pairTree (f ι) (f half) (f ∘ x) (f ∘ y) := by
  simp only [pairTree, map_sum, map_mul, map_pow, map_g]

/-- The first limit is regular in u with the required constant term. -/
theorem firstValue_lead (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (hh : half*2 = 1)
    (x y z : Coordinates A n) :
    Lead 0 (firstValue (poles hi htwo n) (turns half) (seriesC ι) (seriesC half)
        (seriesC ∘ x) (seriesC ∘ y) (seriesC ∘ z))
      (triple x y (conjugate n z)) := by
  rw [← border_tree ι half hi hh, treeTensor, sub_eq_add_neg _ (ι * _), ← neg_mul, firstValue]
  refine Lead.add ?_ (third_lead hi htwo hh x y z)
  have he (a : Coordinates A n) : realPart (seriesC ∘ a) = seriesC (realPart a) := rfl
  simp only [he, ← map_pairTree, ← map_mul, ← map_add, ← map_sub]
  exact Lead.const _

end CDComplexity.Border
