-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.PermanentEntryProduct
import OAI.Computability.VPVNP.HCForward
import OAI.Computability.VPVNP.PermanentPadding
import OAI.Computability.VPVNP.PermanentRegroup

-- OAI/Computability/VPVNP/PermanentInterior.lean
section

/-!
# The squarefree interior coefficient of a cycle-cover term

Once the directions of the ring rows and the choices of the clause rows
are fixed, each occurrence gadget sees two incoming bits. Its internal
rows cancel unless these bits agree. When they agree, the coefficient
retains the two exit columns precisely for the selected occurrence.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

theorem rowProduct_eq_expandedSum (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) :
    sumAlgEquiv R (Interior m) (Exterior k m c) (rowProduct (graphMatrix occ w b)) =
      ∑ a : RingRow k m → Bool, ∑ y : Fin c → Fin m, expandedTerm occ w b a y := by
  rw [rowProduct_split]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, expandedTerm]
  exact Finset.sum_comm

private theorem rearrange {A : Type*} [CommMonoid A] (g s d v z : A) :
    g * (s * (d * v)) * z = (s * d) * (g * v * z) := by ac_rfl

/-- Extracting the interior coefficient enforces both occurrence ownership and
agreement between the two incoming ports. -/
theorem coeff_expandedTerm (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (hb : -2 * b = 1) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    (expandedTerm occ w b a y).coeff (fullDegree (Interior m)) =
      if ownerOK occ y ∧
        (∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) then
        C (∏ u, ringWeight w u (a u)) *
          (directProduct occ a * ∏ g, if a (markedPosition occ g) = (occ g).2.2
            then X (ringExit occ g) * X (clauseExit occ g) else 1)
      else 0 := by
  by_cases hy : ownerOK occ y
  · let active (g : Fin m) := decide (a (markedPosition occ g) = (occ g).2.2)
    let picked (g : Fin m) := decide (y (occ g).2.1 = g)
    let scalar : MvPolynomial (Exterior k m c) R := C (∏ u, ringWeight w u (a u)) * directProduct occ a
    have hclause :
        (∏ i, if (occ (y i)).2.1 = i then X (y i, 1) else 0) =
          (∏ g, if picked g then X (g, (1 : Fin 3)) else 1 :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) := by
      have own (i : Fin c) := hy i
      simp only [own, ite_true, picked, decide_eq_true_eq]
      exact prod_clause_ports y (fun g => (occ g).2.1) hy
        (fun g => (X (g, 1) : MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)))
    have hweight :
        (∏ u, C (C (ringWeight w u (a u)))) =
          (C (C (∏ u, ringWeight w u (a u))) :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) := by
      simp only [map_prod]
    have he :
        expandedTerm occ w b a y =
          C scalar * ((∏ g, rename (Prod.mk g)
            (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
            (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
            (∏ g, if picked g then X (g, (1 : Fin 3)) else 1)) := by
      rw [expandedTerm, Finset.prod_mul_distrib, hweight, ringEntry_product, hclause]
      simp only [scalar, map_mul, active, decide_eq_true_eq]
      exact rearrange _ _ _ _ _
    have hb' : -2 * (C b : MvPolynomial (Exterior k m c) R) = 1 := by
      simpa [map_ofNat] using congrArg (C (σ := Exterior k m c)) hb
    have hagree : (∀ g, active g = picked g) ↔
        ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g := by
      simp [active, picked]
    rw [he, coeff_C_mul, coeff_portProduct _ hb']
    simp only [hagree, active, decide_eq_true_eq, hy, true_and, scalar]
    split_ifs <;> simp [mul_assoc]
  · have hbad : ∃ i, (occ (y i)).2.1 ≠ i := not_forall.mp hy
    obtain ⟨i, hi⟩ := hbad
    have hzero :
        (∏ j, if (occ (y j)).2.1 = j then X (y j, (1 : Fin 3)) else 0 :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [expandedTerm, hzero, hy]

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentLabels.lean
section

/-!
# Literal projections of the generic permanent

A weighted directed graph whose edges carry constants or variables gives a
projection of the permanent. A simultaneous reindexing of both matrix axes
lets us use any finite vertex type.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial

/-- Relabeling the vertices bijectively preserves all cycle-cover weights. -/
theorem permanent_submatrix_equiv_self {I J R : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommSemiring R] (e : I ≃ J) (M : Matrix J J R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro π
  apply Fintype.prod_equiv e
  intro i
  simp

/-- A finite matrix with literal labels is obtained by a projection of the
generic square matrix of the same order. -/
theorem exists_permanent_label_projection {V σ F : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring F] {n : ℕ} (hn : Fintype.card V = n) (label : V → V → σ ⊕ F) :
    ∃ φ : Projection F (Fin n × Fin n) σ, φ.hom (permanentPolynomial F n) =
      (Matrix.of fun i j => (label i j).elim X C).permanent := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let φ : Projection F (Fin n × Fin n) σ := fun ij => label (e ij.1) (e ij.2)
  refine ⟨φ, ?_⟩
  let M : Matrix V V (MvPolynomial σ F) := Matrix.of fun i j => (label i j).elim X C
  calc
    φ.hom (permanentPolynomial F n) = (M.submatrix e e).permanent := by
      simp [permanentPolynomial, Matrix.permanent, Projection.hom, φ, M]
    _ = M.permanent := permanent_submatrix_equiv_self e M

variable {k m c : ℕ}

private theorem map_equalityMatrix {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (b : F) (i j : Fin 3) : h (equalityMatrix b i j) = equalityMatrix (h b) i j := by
  fin_cases i <;> fin_cases j <;> simp [equalityMatrix]

private theorem map_ringLabel {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (u : RingRow k m) (a : Bool) :
    (ringLabel (F := F) u a).map id h = ringLabel u a := by
  unfold ringLabel
  split <;> simp

/-- Scalar specialization of the graph acts entrywise on its scalar labels. -/
theorem map_graphLabels {F R : Type*} [CommRing F] [CommRing R] (h : F →+* R)
    (occ : Fin m → Fin k × Fin c × Bool) (b : F) (u v : Vertex k m c) :
    (graphLabels occ b u v).map id h = graphLabels occ (h b) u v := by
  rcases u with ⟨g, i⟩ | (x | a)
  · rcases v with ⟨g', j⟩ | y
    · simp [graphLabels, apply_ite h, map_equalityMatrix]
    · simp [graphLabels, apply_ite h]
  · simp only [graphLabels]
    split
    · exact map_ringLabel h x false
    · split
      · exact map_ringLabel h x true
      · simp
  · rcases v with ⟨g, j⟩ | y <;> simp [graphLabels, apply_ite h]

theorem card_graphVertex (k m c : ℕ) :
    Fintype.card (Vertex k m c) = 3 * m + k * (m + 2) + c := by
  simp only [Vertex, Interior, Exterior, RingRow, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

/-- Reindex the gadget graph and use each entry as a literal variable or constant
of the generic permanent. This uses exactly three internal vertices per occurrence,
one ring of length `m + 2` per variable, and one vertex per clause. -/
theorem weightedLabelsProjection {F σ : Type*} [CommRing F]
    (occ : Fin m → Fin k × Fin c × Bool) (w : Projection F (Fin k) σ) (b : F) :
    ∃ φ : Projection F
        (Fin (3 * m + k * (m + 2) + c) × Fin (3 * m + k * (m + 2) + c)) σ,
      φ.hom (permanentPolynomial F (3 * m + k * (m + 2) + c)) =
        (graphMatrix occ (fun i => (w i).elim X C) (C b)).permanent := by
  let label (u v : Vertex k m c) : σ ⊕ F := (graphLabels occ b u v).elim w Sum.inr
  obtain ⟨φ, hp⟩ := exists_permanent_label_projection (card_graphVertex k m c) label
  refine ⟨φ, hp.trans ?_⟩
  congr 1
  ext u v
  simp only [Matrix.of_apply, graphMatrix, ← map_graphLabels (C : F →+* MvPolynomial σ F),
    label]
  cases graphLabels occ b u v <;> rfl

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentExterior.lean
section

/-!
# Exterior columns after matching the two gadget ports

In a compatible choice, each occurrence used by its variable ring is also chosen
by its clause. Its two exits supply the missing ring and clause columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommSemiring R]
variable (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool)

/-- The exits of the active gadgets replace exactly the ring columns omitted
by the direct edges. -/
private theorem restore_ring_columns :
    directProduct (R := R) occ a *
        (∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (ringExit occ g) else 1) =
      ∏ u, X (.inl (ringTarget u (a u))) := by
  let active (g : Fin m) := decide (a (markedPosition occ g) = (occ g).2.2)
  have hp (u : RingRow k m) (g : Fin m) :
      markedPort occ u (a u) = some g ↔ u = markedPosition occ g ∧ active g = true := by
    rw [markedPort_eq_some]
    simp only [active, decide_eq_true_eq]
    exact and_congr_right (fun h => h ▸ Iff.rfl)
  have hr := prod_optional_ports (fun u => markedPort occ u (a u)) (markedPosition occ)
    active hp (fun g => (X (ringExit occ g) : MvPolynomial (Exterior k m c) R))
  simp only [active, decide_eq_true_eq] at hr
  rw [← hr, directProduct, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro u _
  cases h : markedPort occ u (a u) with
  | none => simp
  | some g =>
    obtain ⟨hpos, hbit⟩ := (markedPort_eq_some occ u (a u) g).mp h
    simp [ringExit, ← hpos, ← hbit]

/-- A matched term uses every clause column once and the same ring columns as
the original ring assignment. -/
theorem matched_exterior_columns (y : Fin c → Fin m)
    (hy : ∀ z, (occ (y z)).2.1 = z)
    (hmatch : ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) :
    directProduct (R := R) occ a *
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1) =
      (∏ u, X (.inl (ringTarget u (a u)))) * ∏ z : Fin c, X (.inr z) := by
  have hsplit :
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1) =
      (∏ g, if a (markedPosition occ g) = (occ g).2.2 then X (ringExit occ g) else 1) *
        (∏ g, if y (occ g).2.1 = g then (X (clauseExit occ g) : MvPolynomial (Exterior k m c) R)
          else 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    by_cases h : a (markedPosition occ g) = (occ g).2.2
    · simp [h, (hmatch g).mp h]
    · simp [h, mt (hmatch g).mpr h]
  have hc := prod_clause_ports y (fun g => (occ g).2.1) hy
    (fun g => (X (clauseExit occ g) : MvPolynomial (Exterior k m c) R))
  rw [hsplit, ← mul_assoc, restore_ring_columns, ← hc]
  simp [clauseExit, hy]

/-- A matched term supplies the full exterior degree exactly for consistent rings. -/
theorem coeff_exterior_matched (y : Fin c → Fin m)
    (hy : ∀ z, (occ (y z)).2.1 = z)
    (hmatch : ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) :
    (directProduct (R := R) occ a *
      (∏ g, if a (markedPosition occ g) = (occ g).2.2
        then X (ringExit occ g) * X (clauseExit occ g) else 1)).coeff
      (fullDegree (Exterior k m c)) = if ∀ v j, a (v, j) = a (v, 0) then 1 else 0 := by
  rw [matched_exterior_columns occ a y hy hmatch, coeff_ring_clause_columns]

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentWeighted.lean
section

/-!
# Weighted exact-one assignments as a projection of the permanent

The squarefree interior coefficient enforces the equality gadget for each literal.
The exterior coefficient enforces consistent orientations of the variable rings. Finally,
there is exactly one compatible choice in each clause of a satisfying assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial HardnessCNF ExactOne
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

private def compatibleChoices (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool)
    (y : Fin c → Fin m) : Prop :=
  ownerOK occ y ∧ ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g

private theorem coeff_both_blocks (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (hb : -2 * b = 1) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    ((expandedTerm occ w b a y).coeff (fullDegree (Interior m))).coeff
        (fullDegree (Exterior k m c)) =
      if ∀ v j, a (v, j) = a (v, 0) then
        if compatibleChoices occ a y then ∏ u, ringWeight w u (a u) else 0
      else 0 := by
  rw [coeff_expandedTerm occ w b hb]
  split
  next h =>
    rw [coeff_C_mul, coeff_exterior_matched occ a y h.1 h.2]
    have h' : compatibleChoices occ a y := h
    rw [ite_eq_left h']
    split_ifs <;> simp
  next h =>
    have h' : ¬ compatibleChoices occ a y := h
    simp [h']

/-- The weighted graph computes exactly the generating polynomial of exact-one assignments. -/
theorem permanent_graph_eq_weighted (φ : CNF k) (w : Fin k → R) (b : R) (hb : -2 * b = 1) :
    (graphMatrix (occurrences φ) w b).permanent = weightedExactOne φ w := by
  let occ := occurrences φ
  let W (a : RingRow k (literalCount φ) → Bool) := ∑ y : Fin φ.length → Fin (literalCount φ),
    if compatibleChoices occ a y then ∏ u, ringWeight w u (a u) else 0
  rw [← coeff_rowProduct, coeff_fullDegree_sum, rowProduct_eq_expandedSum]
  simp only [coeff_sum, coeff_both_blocks _ w b hb]
  calc
    _ = ∑ a : RingRow k (literalCount φ) → Bool,
        if (∑ u, Finsupp.single (ringTarget u (a u)) 1) = fullDegree (RingRow k (literalCount φ))
        then W a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : ∀ v j, a (v, j) = a (v, 0) <;> simp [ringDegrees_eq_full_iff, h, W, occ]
    _ = ∑ x : Fin k → Bool, W (fun u => x u.1) := sum_ring_choices W
    _ = _ := by
      unfold weightedExactOne
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [W]
      rw [prod_ringWeight w (fun u : RingRow k (literalCount φ) => x u.1) x (fun _ _ => rfl)]
      convert! sum_clause_choices φ x (∏ i, if x i then w i else 1) using 2
      simp only [compatibleChoices, ownerOK, occ, markedPosition, iff_comm]
      split_ifs with h
      · exact ite_eq_left h
      · exact ite_eq_right h

/-- A p-projection with literal variable-or-constant entries, valid whenever the field's
characteristic is different from two. -/
theorem weighted_projection {F σ : Type*} [Field F] (q : ℕ) [CharP F q] (hq : q ≠ 2)
    (φ : CNF k) (w : Projection F (Fin k) σ) :
    let m := literalCount φ
    let n := 3 * m + k * (m + 2) + φ.length
    ∃ ρ : Projection F (Fin n × Fin n) σ, ρ.hom (permanentPolynomial F n) =
      weightedExactOne φ (fun i => (w i).elim X C) := by
  obtain ⟨ρ, hρ⟩ := weightedLabelsProjection (occurrences φ) w (-(2 : F)⁻¹)
  exact ⟨ρ, hρ.trans (permanent_graph_eq_weighted φ _ _ (map_neg_half_normalized q hq C))⟩

end PermanentReduction

end VPVNP
end Computability
end OAI

end
