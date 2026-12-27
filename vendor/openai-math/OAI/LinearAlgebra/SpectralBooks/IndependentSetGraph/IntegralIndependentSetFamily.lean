-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementLeft
import OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinCost
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementCircuit
import OAI.LinearAlgebra.SpectralBooks.PlanarBookConstruction
import OAI.LinearAlgebra.SpectralBooks.IndependentSetPadding
import OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetIncidence
import OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramActionBits
import OAI.LinearAlgebra.SpectralBooks.PortGraph.RootedMap
import OAI.Computability.QuantumFactoring.WordResize

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementRoundIdentity.lean
section

/-! # The replacement identity for the universal spherical-map polynomial

A term is counted once for each list position on each canonical patch of
the old map. Reversing a passing decoration, with its numbered half-edges,
gives the inverse on rooted isomorphism classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped BigOperators Classical

namespace PortGraph.ShapeCatalogue
open ReplacementTemplate ReplacementChoices UniformDecorations

variable {F : Type} [Field F] {N K w c a h : ℕ} {ε : ℝ}
    (C : ShapeCatalogue F K w c) (S : System N K ε) (ha : 0 < a)
    (hε : ε = 1 / (2 * (a : ℝ))) (code : RoleLabel (C.templates (N:=N) (ε:=ε)) ↪ Bits h)

/-- One actual, passing decorated map up to numbered rooted isomorphism for
each old map up to isomorphism equipped with its chosen term indices. -/
def classEquiv : (S.family C.Index).Class ≃
    ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Class :=
  (S.family C.Index).equivOfIsoForwardInverse _
    (C.forwardRep S ha hε code) (C.reverse S code) (C.forward_respects S ha hε code)
    (C.reverse_respects S code) (C.reverse_forward S ha hε code) (C.right_inverse S ha hε code)

include S ha hε in
/-- Exact one-round equality on independent indeterminates representing all
entries in the old tables. It works in arbitrary field characteristic. -/
theorem Zpoly_eq_acceptedWeight :
    Zpoly N w = ∑ x : ((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).Class,
      (C.rules N ε).acceptedWeight code C.coefficient x := by
  have expanded := S.Z_eq_sum_choices C.Index C.termValue (PatchShape.RecordTerm.worldTable F w)
    (fun r x => C.sum_value r.val.shape r.property.connected x)
  refine expanded.trans ?_
  let e := (S.family C.Index).choicesEquivClass.trans (C.classEquiv S ha hε code)
  refine Fintype.sum_equiv e _ _ ?_
  intro q
  let x : (S.family C.Index).Rep := ⟨q.1.out,q.2⟩
  change _ = (C.rules N ε).acceptedWeight code C.coefficient
    (((C.rules N ε).acceptedFamily code C.coefficient (max 1 (N/a))).classOf
      (C.forwardRep S ha hε code x))
  symm
  refine ((C.rules N ε).acceptedRep_weight code C.coefficient (C.forwardMap S x.1 x.2)
    (C.forward_cap S x.1 x.2 ha hε) (C.forward_spherical S x.1 x.2)
    (C.forwardLabel S x.1 x.2) (C.forward_accepts S x.1 x.2)).trans ?_
  exact C.forwardWeight_eq_choiceValue S x.1 x.2

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementCatalogueCircuit.lean
section

/-! # The shared table circuit attached to a catalogue of actual record terms -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.ShapeCatalogue

open UniformDecorations ReplacementTemplate ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial

variable {F : Type} [Field F] {K n w c a : ℕ} {ε : ℝ}
  (C : ShapeCatalogue F K w c)

/-- The degree-four bound on each slot of a bounded patch gives a uniform
number of identifiers for the vertices of each replacement term. -/
theorem role_bound (j : C.Tag n ε) : Fintype.card (C.templates j).Role ≤ max 1 (4*K) := by
  let R := j.1.val.shape
  apply (C.selected j).roles_le.trans
  apply max_le_max_left
  apply (Fintype.card_le_of_injective (fun s : R.Stub => s.val) Subtype.val_injective).trans
  change Fintype.card (Σ v, Fin (R.typeAt v).degree.val) ≤ 4*K
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin R.size.val, 4 :=
      Finset.sum_le_sum (fun v _ => Nat.le_of_lt_succ (R.typeAt v).degree.isLt)
    _ = 4 * R.size.val := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ R.size.isLt)

abbrev listLength (r : Checked n K ε) := C.length r.val.shape r.property.connected

theorem listLength_le (r : Checked n K ε) : C.listLength r ≤ 2^(w+c) :=
  C.length_le _ _

/-- A single fixed-width code for every possible checked record, list index and role
at old cap `n`. Its data length uses one copy of the old width. -/
def encodeRole (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    RoleLabel (C.templates (N := n) (ε := ε)) ↪
      Fin (2^(w+(recordExponent K+c+max 1 (4*K))*Nat.clog 2 (2*n))) :=
  roleCode C.templates (checked_role_card hn C.listLength C.listLength_le C.templates C.role_bound)

/-- The polynomial mass over these accepted decorated maps compiles to
one arithmetic circuit computing every entry of the smaller map's table. -/
theorem circuit (hn : 0 < n) (hw : 0 < w)
    (mass : Zpoly n w =
      ∑ q : ((C.rules n ε).acceptedFamily (C.encodeRole n hn ε) C.coefficient (max 1 (n/a))).Class,
        (C.rules n ε).acceptedWeight (C.encodeRole n hn ε) C.coefficient q) :
    let d := roundConstant K c (max 1 (4*K)) (PatchShape.entryExponent K)
    ∃ w', 0 < w' ∧ w' ≤ 10*w+d*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(d*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') :=
  circuit_of_role_classes hn hw C.listLength C.listLength_le C.templates C.role_bound
    (C.rules n ε) C.coefficient C.coefficient_hasFormula mass

end PortGraph.ShapeCatalogue

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetCubic/IndependentSetCubic.lean
section

/-! # The cubic projection for homogeneous independent-set polynomials

The first copy retains the variable pair of the original vertex, the other
copies have unit weight, and each of the two internal vertices of a link
receives the signed pair `(1,-1)`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic

open scoped Classical BigOperators
open IndependentSetGraph (independent weightedSum)
variable {V E R : Type*} [Fintype V] [Fintype E] [CommRing R] (l r : E → V)

/-- The original unary table appears on the zeroth copy in each chain. -/
def weights (w : V → Bool → R) : Vertex l r → Bool → R
  | .inl ⟨v, i⟩, b => if i = 0 then w v b else 1
  | .inr _, b => signWeight b

private theorem sum_split {A B M : Type*} [Fintype (A ⊕ B → Bool)]
    [Fintype (A → Bool)] [Fintype (B → Bool)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    (∑ z, f z) = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Fintype V] in
private theorem independent_iff (c : Copies (incidenceDegree l r) → Bool)
    (p q : Links (incidenceDegree l r) → Bool) :
    independent (left l r) (right l r) (Sum.elim c (Sum.elim p q)) ↔
      (∀ e, c (port l r (.inl e)) = true → c (port l r (.inr e)) ≠ true) ∧
        ∀ j, pathCompatible (c (prev j)) (p j) (q j) (c (nextCopy j)) := by
  unfold independent pathCompatible
  simp only [Sum.forall, left, right, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h, h₁, h₂, h₃⟩
    exact ⟨h, fun j => ⟨h₁ j, h₂ j, h₃ j⟩⟩
  · rintro ⟨h, hlinks⟩
    exact ⟨h, fun j => (hlinks j).1, fun j => (hlinks j).2.1, fun j => (hlinks j).2.2⟩

private theorem prod_weights (w : V → Bool → R) (c : Copies (incidenceDegree l r) → Bool)
    (p q : Links (incidenceDegree l r) → Bool) :
    (∏ v : Vertex l r, weights l r w v (Sum.elim c (Sum.elim p q) v)) =
      (∏ v, w v (c ⟨v, 0⟩)) * ((∏ j, signWeight (p j)) * ∏ j, signWeight (q j)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
  congr 2
  funext v
  rw [Fin.prod_univ_succ]
  simp [weights]

/-- Specialize the cubic graph's weights to recover the original graph sum. -/
theorem weightedSum_eq (w : V → Bool → R) :
    weightedSum (left l r) (right l r) (weights l r w) = weightedSum l r w := by
  let d := incidenceDegree l r
  let F (c : Copies d → Bool) : R :=
    if ∀ e, c (port l r (.inl e)) = true → c (port l r (.inr e)) ≠ true
    then ∏ v, w v (c ⟨v, 0⟩) else 0
  let : DecidableEq (Vertex l r) := fun a b => Classical.propDecidable (a = b)
  unfold weightedSum
  let g (b : Vertex l r → Bool) := if independent (left l r) (right l r) b then
    ∏ v, weights l r w v (b v) else 0
  calc
    _ = ∑ c : Copies d → Bool, ∑ a : Links d ⊕ Links d → Bool, g (Sum.elim c a) :=
      @sum_split (Copies d) (Links d ⊕ Links d) R _ _ _ _ g
    _ = ∑ c : Copies d → Bool, ∑ p : Links d → Bool, ∑ q : Links d → Bool,
      g (Sum.elim c (Sum.elim p q)) :=
      Finset.sum_congr rfl fun c _ =>
        @sum_split (Links d) (Links d) R _ _ _ _ (fun a => g (Sum.elim c a))
    _ = ∑ c : Copies d → Bool, ∑ p : Links d → Bool, ∑ q : Links d → Bool,
          if ∀ j, pathCompatible (c (prev j)) (p j) (q j) (c (nextCopy j)) then
            F c * (∏ j, signWeight (p j)) * ∏ j, signWeight (q j) else 0 := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_
      simp only [g, independent_iff, prod_weights, F]
      split_ifs <;> simp_all [mul_assoc]
      dsimp [d] at *
    _ = ∑ x : V → Bool, F (fun j => x j.1) := contract_paths d F
    _ = _ := by simp [F, independent, flagVertex]

/-- The substitution of variable pairs and constants is an integral p-projection. -/
def projection : Vertex l r × Bool → IndependentSetGraph.ProjectionAtom R (V × Bool)
  | (.inl ⟨v, i⟩, b) => if i = 0 then .inl (v,b) else .inr 1
  | (.inr _, b) => .inr (signWeight b)

theorem project_polynomial :
    IndependentSetGraph.project (projection (R := R) l r)
        (IndependentSetGraph.polynomial R (left l r) (right l r)) =
      IndependentSetGraph.polynomial R l r := by
  rw [IndependentSetGraph.project_polynomial]
  unfold IndependentSetGraph.polynomial
  convert weightedSum_eq l r (fun v b => (MvPolynomial.X (v, b) : MvPolynomial (V × Bool) R)) using 2
  funext v b
  rcases v with ⟨v, i⟩ | j
  · by_cases h : i = 0 <;> simp [projection, weights, IndependentSetGraph.atomPolynomial, h]
  · cases b <;> simp [projection, weights, signWeight, IndependentSetGraph.atomPolynomial]

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/IndependentSetSubcubicProjection.lean
section

/-! # Projection from a prescribed-size bipartite subcubic graph

First split the vertices, then subdivide each edge, and finally pad with isolated
row vertices. All three reductions specialize individual variables to variables
or constants.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped Classical

/-- A bipartite graph on precisely `N` vertices and a projection from its
homogeneous independent-set polynomial to `f`. -/
structure GridProjection (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) (N : ℕ) where
  m : ℕ
  k : ℕ
  size_eq : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3
  pin : ((Fin m ⊕ Fin k) × Bool) → ProjectionAtom R σ
  identity : project pin (IndependentSetGrid.polynomial edge) = f

/-- Compose the graph projection with a further variable-or-constant projection. -/
def GridProjection.project {R σ τ : Type*} [CommRing R] {f : MvPolynomial σ R} {N : ℕ}
    (G : GridProjection R σ f N) (q : σ → ProjectionAtom R τ) :
    GridProjection R τ (IndependentSetGraph.project q f) N where
  m := G.m
  k := G.k
  size_eq := G.size_eq
  edge := G.edge
  row_degree := G.row_degree
  col_degree := G.col_degree
  pin i := (G.pin i).elim q Sum.inr
  identity := by rw [← project_comp, G.identity]

private theorem padded_row_degree {m k : ℕ} (G : Fin m → Fin k → Prop) (t : ℕ)
    (h : ∀ i, Fintype.card {j // G i j} ≤ 3) (i : Fin (m+t)) :
    Fintype.card {j // IndependentSetGrid.padded G t i j} ≤ 3 := by
  induction i using Fin.addCases with
  | left i => simpa [IndependentSetGrid.padded] using h i
  | right i => simp [IndependentSetGrid.padded]

private theorem padded_column_degree {m k : ℕ} (G : Fin m → Fin k → Prop) (t : ℕ)
    (h : ∀ j, Fintype.card {i // G i j} ≤ 3) (j : Fin k) :
    Fintype.card {i // IndependentSetGrid.padded G t i j} ≤ 3 := by
  let f : {i // G i j} → {i // IndependentSetGrid.padded G t i j} :=
    fun i => ⟨i.val.castAdd t, by simpa [IndependentSetGrid.padded] using i.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact ⟨⟨i, by simpa [IndependentSetGrid.padded] using hi⟩, rfl⟩
    | right i => simp [IndependentSetGrid.padded] at hi
  exact (Fintype.card_le_of_surjective f hf).trans (h j)

/-- Every finite graph's independent-set polynomial is a projection of that of
a bipartite graph of degree at most three, at every size at least `|V| + 25|E|`. -/
theorem exists_gridProjection_of_polynomial {R V E : Type*} [CommRing R] [Fintype V] [Fintype E]
    (l r : E → V) {N : ℕ} (hN : Fintype.card V + 25 * Fintype.card E ≤ N) :
    Nonempty (GridProjection R (V × Bool) (polynomial R l r) N) := by
  let a := Fintype.card (IndependentSetCubic.Vertex l r)
  let b := Fintype.card (IndependentSetCubic.Edge l r)
  let t := N - (a + b)
  let G := numberedIncidence (IndependentSetCubic.left l r) (IndependentSetCubic.right l r)
  have hab : a + b = Fintype.card V + 25 * Fintype.card E := by
    dsimp only [a, b]
    rw [IndependentSetCubic.card_vertex, IndependentSetCubic.card_edge]
    omega
  let p := IndependentSetGrid.paddingProjection (R := R) a b t
  let q := numberedProjection (R := R) (V := IndependentSetCubic.Vertex l r)
    (E := IndependentSetCubic.Edge l r)
  let s := IndependentSetCubic.projection (R := R) l r
  refine ⟨{ m := a + t, k := b, size_eq := by dsimp [t]; omega
            edge := IndependentSetGrid.padded G t
            row_degree := padded_row_degree G t
              (row_degree_le _ _ 3 (fun v => by
                simpa only [← Nat.card_eq_fintype_card] using IndependentSetCubic.degree_le_three l r v))
            col_degree := padded_column_degree G t fun j => (column_degree_le _ _ j).trans (by decide)
            pin := fun i => ((p i).elim q Sum.inr).elim s Sum.inr
            identity := ?_ }⟩
  rw [← project_comp, ← project_comp]
  rw [show project p (IndependentSetGrid.polynomial (IndependentSetGrid.padded G t)) =
      IndependentSetGrid.polynomial G from IndependentSetGrid.project_padded_polynomial G t]
  rw [show project q (IndependentSetGrid.polynomial G) = _ from project_numbered_polynomial _ _]
  exact IndependentSetCubic.project_polynomial l r

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/IndependentSetCompleteGraphs.lean
section

/-! # Bipartite subcubic projections for finite tables and Hamiltonian cycle -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph
open scoped Classical BigOperators
noncomputable section

/-- Every finite table of signed, weighted local choices projects from a bipartite
subcubic independent-set polynomial at each sufficiently large size. -/
theorem exists_gridProjection_of_choices {R σ I : Type*} [CommRing R] {A : I → Type*}
    [Fintype I] [∀ i, Fintype (A i)] (conflict : Sigma A → Sigma A → Prop)
    (w : Sigma A → ProjectionAtom R σ) {N : ℕ}
    (hN : Fintype.card (Sigma A) + Fintype.card I +
      25 * (Fintype.card (Sigma A)^2 + Fintype.card (Sigma A)) ≤ N) :
    Nonempty (GridProjection R σ (∑ s : ∀ i, A i, if compatibleSelector conflict s then
      ∏ i, atomPolynomial (w ⟨i,s i⟩) else 0) N) := by
  have hsize : Fintype.card (ChoiceVertex A) + 25 * Fintype.card (ChoiceEdge conflict) ≤ N := by
    rw [choice_vertex_card]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 25 (choice_edge_card_le conflict)) _).trans hN
  obtain ⟨G⟩ := exists_gridProjection_of_polynomial (R := R) (choiceLeft conflict) (choiceRight conflict) hsize
  rw [← choice_projection conflict w]
  exact ⟨G.project (markedProjection w)⟩

/-- The ordinary directed Hamiltonian-cycle polynomial projects from a
bipartite subcubic independent-set polynomial at every size above this bound. -/
theorem exists_gridProjection_of_hamiltonian (R : Type*) [CommRing R] {m N : ℕ}
    (hm : 2 ≤ m) (hN : m^3 + m + 25 * (m^6 + m^3) ≤ N) :
    Nonempty (GridProjection R (Fin m × Fin m) (hamiltonianCyclePolynomial R m) N) := by
  let : NeZero m := ⟨by omega⟩
  have hsize : Fintype.card (TourVertex m) + 25 * Fintype.card (TourEdge m) ≤ N :=
    (Nat.add_le_add (tour_vertex_card_le m) (Nat.mul_le_mul_left 25 (tour_edge_card_le m))).trans hN
  obtain ⟨G⟩ := exists_gridProjection_of_polynomial (R := R) (tourLeft m) (tourRight m) hsize
  rw [← tour_projection R hm]
  exact ⟨G.project (tourProjection R m)⟩

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetHardness.lean
section

/-! # Stretched-exponential hardness of subcubic bipartite independent-set grids

A polynomial-size projection at every larger order transfers a border-size
exponent to the corresponding homogeneous graph polynomials. The source order
for target order `N` is the integer part of the inverse polynomial growth law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section
open Filter
open scoped Classical

structure SubcubicGrid (N : ℕ) where
  m : ℕ
  k : ℕ
  order : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3

/-- In each sufficiently large order the degree component of the graph polynomial
has the stated border-size lower bound. -/
def HardSubcubicGrids (F : Type*) [Field F] (δ : ℝ) : Prop :=
  ∃ G : (N : ℕ) → SubcubicGrid N, ∀ᶠ N : ℕ in atTop,
    DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ)) (IndependentSetGrid.polynomial (R := F) (G N).edge)

namespace IndependentSetGraph

theorem GridProjection.borderSize_le {F σ : Type*} [Field F] {N : ℕ} {f : MvPolynomial σ F}
    (G : GridProjection F σ f N) (d : ℕ) :
    degreeBorderSize d f ≤ 2*(N+1)^2*degreeBorderSize N (IndependentSetGrid.polynomial (R := F) G.edge) := by
  have hh := IndependentSetGrid.polynomial_isHomogeneous (R := F) G.edge
  rw [G.size_eq] at hh
  have h := degreeBorderSize_projection_le N d G.pin _ hh
  change degreeBorderSize d (IndependentSetGraph.project G.pin _) ≤ _ at h
  simpa only [G.identity] using h

private def GridProjection.grid {R σ : Type*} [CommRing R] {N : ℕ} {f : MvPolynomial σ R}
    (G : GridProjection R σ f N) : SubcubicGrid N :=
  ⟨G.m, G.k, G.size_eq, G.edge, G.row_degree, G.col_degree⟩

private def fallbackGrid (N : ℕ) : SubcubicGrid N :=
  ⟨N, 0, Nat.add_zero _, fun _ _ => False, by simp, by simp⟩

/-- Projecting a stretched-exponentially hard family from the grids at each
larger order gives the graph lower bound at all sufficiently large orders. -/
theorem hardSubcubicGrids_of_polynomial_projections {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) {A b : ℕ} (hA : 0 < A) (hb : 0 < b)
    (projected : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection F (σ n) (f n) N))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε)) (f n)) :
    HardSubcubicGrids F δ := by
  classical
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  let n := paddingIndex (A := (A:ℝ)) (b := (b:ℝ))
  let good (N : ℕ) := Nonempty (GridProjection F (σ (n N)) (f (n N)) N)
  have eventually_good : ∀ᶠ N : ℕ in atTop, good N := by
    filter_upwards [(paddingIndex_tendsto hAr hbr).eventually projected] with N hp
    apply hp
    have bound := paddingIndex_bound hAr hbr N
    rw [Real.rpow_natCast] at bound
    exact_mod_cast bound
  let G (N : ℕ) : SubcubicGrid N := if hp : good N then hp.some.grid else fallbackGrid N
  refine ⟨G, ?_⟩
  let source (i : ℕ) := degreeBorderSize i (f i)
  let target (N : ℕ) := degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge)
  apply borderSize_lower_of_indexed_padding (source := source) (target := target) hAr hbr
    (C := 2) (by norm_num) hε hδ hgap hlower
  filter_upwards [eventually_good] with N hp
  have hbnd := (hp.some.borderSize_le (n N))
  change (degreeBorderSize (n N) (f (n N)) : ℝ) ≤ 2 * ((N:ℝ)+1)^2 *
    (1+(degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge) : ℝ))
  dsimp only [G]
  rw [dite_eq_left hp]
  exact_mod_cast hbnd.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1))

/-- A table needs at most `51*u²` grid vertices when its block and option
counts sum to at most the positive budget `u`. -/
theorem ChoiceTable.gridProjection {R σ : Type*} [CommRing R] (t : ChoiceTable R σ) {u N : ℕ}
    (hu : 0 < u) (ht : t.size ≤ u) (hN : 51*u^2 ≤ N) : Nonempty (GridProjection R σ t.polynomial N) := by
  apply exists_gridProjection_of_choices t.conflict t.w
  let q := Fintype.card (Sigma t.Option)
  let d := Fintype.card t.Block
  change q + d + 25*(q^2+q) ≤ N
  change d + q ≤ u at ht
  have hq : q ≤ u := by omega
  have hs : q^2 ≤ u^2 := Nat.pow_le_pow_left hq 2
  have hu2 : u ≤ u^2 := by nlinarith
  omega

/-- Flattening the local verifier to a grid squares its size bound. -/
theorem HasPolynomialChoicePresentation.gridProjections {R : Type*} [CommRing R] {σ : ℕ → Type*}
    {f : (n : ℕ) → MvPolynomial (σ n) R} (hp : HasPolynomialChoicePresentation R f) :
    ∃ A k : ℕ, 0 < A ∧ 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, A*n^k ≤ N → Nonempty (GridProjection R (σ n) (f n) N) := by
  obtain ⟨C,b,hC,hb, hp⟩ := hp
  refine ⟨51*C^2, 2*b, by positivity, by positivity, ?_⟩
  filter_upwards [hp, eventually_ge_atTop 1] with n ht hn
  obtain ⟨t,htf,ht⟩ := ht
  intro N hN
  rw [← htf]
  apply t.gridProjection (u := C*n^b) (Nat.mul_pos hC (pow_pos (by omega) _)) ht
  convert hN using 1
  simp [mul_pow, ← pow_mul, Nat.mul_comm b 2, Nat.mul_assoc]

theorem hardSubcubicGrids_of_choicePresentation {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) (hp : HasPolynomialChoicePresentation F f)
    {ε : ℝ} (hε : 0 < ε)
    (hlower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε)) (f n)) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ := by
  obtain ⟨A,k,hA,hk,hp⟩ := hp.gridProjections
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hpos : 0 < ε / k := div_pos hε hkr
  exact ⟨(ε / k) / 2, by positivity, hardSubcubicGrids_of_polynomial_projections f hA hk hp
    hε (by positivity) (by linarith) hlower⟩

/-- The independent-set part of the Tree corollary from a local verifier for
the signed universal polynomial and its degree-component lower bound. -/
theorem hardSubcubicGrids_of_signedWitness {F : Type*} [Field F]
    (hp : HasPolynomialChoicePresentation F (signedWitnessPolynomial F)) {ε : ℝ}
    (hε : 0 < ε) (hard : SignedWitnessHardness F ε) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ :=
  hardSubcubicGrids_of_choicePresentation _ hp hε hard

end IndependentSetGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/HamiltonianProjectionHardness.lean
section

/-! # Hard families obtained by projections of directed Hamiltonian cycles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace IndependentSetGraph
open Filter
open scoped Classical BigOperators

/-- At positive order the subtype of Hamiltonian permutations equals the filtered
permutation sum using the nonempty spanning-cycle convention. -/
theorem hamiltonianCyclePolynomial_eq_spanning (R : Type*) [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    hamiltonianCyclePolynomial R m =
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin m) => 0 < m ∧ p.IsCycleOn Set.univ),
        ∏ i : Fin m, MvPolynomial.X (i,p i) := by
  exact (Finset.sum_subtype (p:=fun p : Equiv.Perm (Fin m) => p.IsCycleOn Set.univ)
    (Finset.univ.filter (fun p : Equiv.Perm (Fin m) => 0 < m ∧ p.IsCycleOn Set.univ))
    (fun _ => by simp [hm])
    (fun p : Equiv.Perm (Fin m) => ∏ i : Fin m, MvPolynomial.X (R:=R) (i,p i))).symm

/-- Composing any polynomially bounded family of Hamiltonian projections with
the signed independent-set gadgets supplies grids of every sufficiently large order. -/
theorem gridProjections_of_hamiltonian {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) (j : ℕ → ℕ) (hj : ∀ n, 2 ≤ j n)
    {A b : ℕ} (size : ∀ᶠ n : ℕ in atTop, j n ^ 3 + j n + 25 * (j n ^ 6 + j n ^ 3) ≤ A*n^b)
    (projection : ∀ n, ∃ p : (Fin (j n) × Fin (j n)) → ProjectionAtom F (σ n),
      project p (hamiltonianCyclePolynomial F (j n)) = f n) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, C*n^d ≤ N → Nonempty (GridProjection F (σ n) (f n) N) := by
  refine ⟨A+1,b+1,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  filter_upwards [size,eventually_ge_atTop 1] with n hn hpos
  intro N hN
  have hbound : A*n^b ≤ (A+1)*n^(b+1) :=
    Nat.mul_le_mul (Nat.le_succ A) (Nat.pow_le_pow_right hpos (Nat.le_succ b))
  obtain ⟨grid⟩ := exists_gridProjection_of_hamiltonian F (hj n) (hn.trans (hbound.trans hN))
  obtain ⟨p,hp⟩ := projection n
  rw [← hp]
  exact ⟨grid.project p⟩

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TreeGridCompression.lean
section

/-! # Uniform planar compression and the independent-set obstruction to the tree case

One patch cutoff and one list overhead work for all map orders and all
old widths at the chosen reduction factor. The joint arithmetic program
therefore gives the actual one-step recurrence for all universal tables.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open PortGraph PortGraph.ReplacementChoices Arithmetic.RecursiveBlock MvPolynomial
open UniformDecorations Arithmetic Filter
open scoped Classical

variable {F : Type} [Field F]

/-- Under the tree hypothesis, the polynomial for all connected spherical
maps with at most `n` vertices is obtained by substituting one computed
table into the polynomial with cap `max 1 (n/a)`. -/
theorem uniform_rounds_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (a : ℕ) (ha : 2 ≤ a) :
    ∃ D : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w+D*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(D*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w') := by
  have ha' : 0 < a := by omega
  let ε : ℝ := 1 / (2 * (a : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K,hK,sys⟩ := exists_positive_systems ε hε
  have noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) :=
    fun ⟨P⟩ => tree (hasNonTreeWireMetric_of_spectralPlane P)
  obtain ⟨c,cat⟩ := ShapeCatalogue.nonempty_of_noPlane noPlane hK
  refine ⟨roundConstant K c (max 1 (4*K)) (PatchShape.entryExponent K),?_⟩
  intro n w hn hw
  have hn' : 0 < n := by omega
  obtain ⟨C⟩ := cat w
  exact C.circuit hn' hw (C.Zpoly_eq_acceptedWeight (sys n hn') ha' rfl (C.encodeRole n hn' ε))

/-- The numeric recurrence uses the minimum circuit cost of the concrete
universal polynomial at every order and width. -/
theorem gridTableCompression_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (a : ℕ) (ha : 2 ≤ a) :
    ∃ b : GridTableCompression a, ∀ n w, b.cost n w = polynomialProgramCost (Zpoly (F:=F) n w) := by
  obtain ⟨C,hr⟩ := uniform_rounds_of_tree tree a ha
  let D := max C (Fintype.card (MapClass 1)+4)
  refine ⟨gridTableCompressionOfCircuits (Zpoly (F:=F)) a D ?_ ?_,fun _ _ => rfl⟩
  · intro w _
    exact (Zpoly_one_cost w).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_max_right ..)))
  · intro n w hn hw
    obtain ⟨v,hv,hsize,p,hcost,h⟩ := hr n w hn hw
    have hCD : C ≤ D := le_max_left ..
    exact ⟨v,hv,hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
      p,hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)),h⟩

/-- Every bipartite graph family of growing order has pinned circuits with the
width and gate bounds of uniform compression in the tree case. -/
theorem grid_compress_of_tree (tree : ¬ HasNonTreeWireMetric F)
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n) :
    ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W :=
  grid_compress_of_rounds (uniform_rounds_of_tree tree) m k E order

/-- A stretched-exponentially hard subcubic bipartite graph family forces a
finite tensor spectrum to violate the four-point tree inequality. -/
theorem hasNonTreeWireMetric_of_hardSubcubicGrids [Infinite F]
    {δ : ℝ} (hδ : 0 < δ) (hard : HardSubcubicGrids F δ) : HasNonTreeWireMetric F := by
  by_contra tree
  obtain ⟨G,hG⟩ := hard
  let m := fun n => (G n).m
  let k := fun n => (G n).k
  let edge := fun n => (G n).edge
  have order : ∀ᶠ n : ℕ in atTop, m n + k n = n := Eventually.of_forall (fun n => (G n).order)
  exact independentSetGrid_contradiction m k edge order (grid_compress_of_tree tree m k edge order) hδ hG

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BooleanChoice/BooleanNetworkChoiceTable.lean
section

/-! # A signed Boolean network as a finite choice table

A wire block records its bit. Each gate block reads two previously specified
wire values and constrains the output wire to the value of its Boolean operation.
Public input blocks supply the polynomial variables. A final block reads both
output flags and supplies their signed difference.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace BooleanChoice

open ExactQuantumFactoring IndependentSetGraph
open scoped Classical BigOperators

variable {n h : ℕ} {R : Type*} [CommRing R]

private abbrev Reader (c : BooleanNetwork (n+h) 2) := Fin n ⊕ (Fin c.net.count ⊕ Unit)
private abbrev Block (c : BooleanNetwork (n+h) 2) := Fin c.width ⊕ Reader c

private def Entry (c : BooleanNetwork (n+h) 2) : Block c → Type
  | .inl _ => Bool
  | .inr _ => Bool × Bool

private instance (c : BooleanNetwork (n+h) 2) (i : Block c) : Fintype (Entry c i) := by
  cases i <;> unfold Entry <;> infer_instance

private def firstWire (c : BooleanNetwork (n+h) 2) : Reader c → Fin c.width
  | .inl i => (i.castAdd h).castLE c.net.input_le
  | .inr (.inl i) => (rules c.net i).left
  | .inr (.inr _) => c.output 0

private def secondWire (c : BooleanNetwork (n+h) 2) : Reader c → Fin c.width
  | .inl i => (i.castAdd h).castLE c.net.input_le
  | .inr (.inl i) => (rules c.net i).right
  | .inr (.inr _) => c.output 1

private def gateCheck (c : BooleanNetwork (n+h) 2) (i : Fin c.width) (v : Bool)
    (z : Bool × Bool) : Reader c → Prop
  | .inr (.inl g) => i = (rules c.net g).out → v = (rules c.net g).op z.1 z.2
  | _ => True

private def agrees (c : BooleanNetwork (n+h) 2) (r : Reader c) (z : Bool × Bool)
    (i : Fin c.width) (v : Bool) : Prop :=
  (i = firstWire c r → v = z.1) ∧ (i = secondWire c r → v = z.2) ∧ gateCheck c i v z r

private def incompatible (c : BooleanNetwork (n+h) 2) :
    (b b' : Block c) → Entry c b → Entry c b' → Prop
  | .inr r, .inl i, z, v => ¬agrees c r z i v
  | _, _, _, _ => False

/-- The positive and negative flags are counted separately, so simultaneous flags cancel. -/
def signedValue (positive negative : Bool) : R :=
  (if positive then 1 else 0) - (if negative then 1 else 0)

private def weight (c : BooleanNetwork (n+h) 2) :
    (i : Block c) → Entry c i → ProjectionAtom R (Fin n × Bool)
  | .inl _, _ => .inr 1
  | .inr (.inl i), z => .inl (i, z.1)
  | .inr (.inr (.inl _)), _ => .inr 1
  | .inr (.inr (.inr _)), z => .inr (signedValue z.1 z.2)

/-- The table of local wire and truth-table choices for the verifier. -/
def choiceTable (c : BooleanNetwork (n+h) 2) : ChoiceTable R (Fin n × Bool) where
  Block := Block c
  Option := Entry c
  conflict := fun a b => incompatible c a.1 b.1 a.2 b.2
  w := fun a => weight c a.1 a.2

private abbrev Selector (c : BooleanNetwork (n+h) 2) := (b : Block c) → Entry c b

private def readings (c : BooleanNetwork (n+h) 2) (v : Fin c.width → Bool) (r : Reader c) :
    Bool × Bool := (v (firstWire c r), v (secondWire c r))

private def encode (c : BooleanNetwork (n+h) 2) (x : Fin (n+h) → Bool) : Selector c
  | .inl i => c.net.eval x i
  | .inr r => readings c (c.net.eval x) r

private theorem compatible_iff (c : BooleanNetwork (n+h) 2) (s : Selector c) :
    compatibleSelector (choiceTable (R := R) c).conflict s ↔
      ∀ r i, agrees c r (s (.inr r)) i (s (.inl i)) := by
  constructor
  · intro hs r i
    exact not_not.mp (hs (.inr r) (.inl i) Sum.inr_ne_inl)
  · intro hs a b _
    cases a <;> cases b <;> simp [choiceTable, incompatible, hs]

private theorem compatible_encode (c : BooleanNetwork (n+h) 2) (x : Fin (n+h) → Bool) :
    compatibleSelector (choiceTable (R := R) c).conflict (encode c x) := by
  rw [compatible_iff]
  have heval : c.net.eval x = c.net.eval (fun i => c.net.eval x (i.castLE c.net.input_le)) := by
    simp only [BoolNet.eval_input]
  have hrule := (trace_iff c.net _).mpr heval
  intro r i
  refine ⟨fun eq => by subst i; rfl, fun eq => by subst i; rfl, ?_⟩
  rcases r with j | g | u
  · trivial
  · intro eq
    subst i
    exact hrule g
  · trivial

private theorem encode_injective (c : BooleanNetwork (n+h) 2) : Function.Injective (encode c) := by
  intro x y he
  funext i
  have hxy : c.net.eval x (i.castLE c.net.input_le) = c.net.eval y (i.castLE c.net.input_le) :=
    congrArg (fun s : Selector c => s (.inl (i.castLE c.net.input_le))) he
  simpa only [BoolNet.eval_input] using hxy

private theorem mem_encode_of_compatible (c : BooleanNetwork (n+h) 2) (s : Selector c)
    (hs : compatibleSelector (choiceTable (R := R) c).conflict s) : s ∈ Set.range (encode c) := by
  rw [compatible_iff] at hs
  let v : Fin c.width → Bool := fun i => s (.inl i)
  have hp (r : Reader c) : readings c v r = s (.inr r) :=
    Prod.ext ((hs r _).1 rfl) ((hs r _).2.1 rfl)
  let x := fun i : Fin (n+h) => v (i.castLE c.net.input_le)
  have hv : v = c.net.eval x := by
    apply (trace_iff c.net v).mp
    intro g
    let r : Reader c := .inr (.inl g)
    have hc := (hs r (rules c.net g).out).2.2
    rw [← hp r] at hc
    exact hc rfl
  refine ⟨x, funext fun i => ?_⟩
  cases i with
  | inl i => exact congrFun hv.symm i
  | inr r => exact (congrArg (fun w => readings c w r) hv.symm).trans (hp r)

/-- Each setting of the public and witness input bits has exactly one compatible
selector. Every compatible selector arises from such a setting. -/
def inputEquivCompatible (c : BooleanNetwork (n+h) 2) : (Fin (n+h) → Bool) ≃
    {s : (i : (choiceTable (R := R) c).Block) → (choiceTable (R := R) c).Option i //
      compatibleSelector (choiceTable (R := R) c).conflict s} := by
  refine Equiv.ofBijective (fun x => ⟨encode c x, compatible_encode c x⟩) ⟨?_, ?_⟩
  · intro x y heq
    exact encode_injective c (congrArg Subtype.val heq)
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := mem_encode_of_compatible c s hs
    exact ⟨x, Subtype.ext hx⟩

private theorem weight_encode (c : BooleanNetwork (n+h) 2) (x : Fin (n+h) → Bool) :
    (∏ i, atomPolynomial ((choiceTable (R := R) c).w ⟨i, encode c x i⟩)) =
      MvPolynomial.C (signedValue (c.eval x 0) (c.eval x 1)) *
        ∏ i : Fin n, MvPolynomial.X (i, x (i.castAdd h)) := by
  change (∏ i : Fin c.width ⊕ (Fin n ⊕ (Fin c.net.count ⊕ Unit)),
    atomPolynomial (weight (R := R) c i (encode c x i))) = _
  simp [Fintype.prod_sum_type, weight, encode, readings, firstWire, secondWire,
    atomPolynomial, BoolNet.eval_input, BooleanNetwork.eval, mul_comm]

/-- Summing the compatible gate traces is exactly the signed witness polynomial,
with a separate variable for each public input position and bit value. -/
theorem choiceTable_polynomial (c : BooleanNetwork (n+h) 2) :
    (choiceTable (R := R) c).polynomial =
      ∑ x : Fin n → Bool, ∑ g : Fin h → Bool,
        MvPolynomial.C (signedValue (c.eval (Fin.append x g) 0) (c.eval (Fin.append x g) 1)) *
          ∏ i, MvPolynomial.X (i, x i) := by
  classical
  let term (z : Fin (n+h) → Bool) : MvPolynomial (Fin n × Bool) R :=
    MvPolynomial.C (signedValue (c.eval z 0) (c.eval z 1)) * ∏ i, MvPolynomial.X (i, z (i.castAdd h))
  calc
    _ = ∑ z, term z := by
      symm
      unfold ChoiceTable.polynomial
      let : DecidableEq (Block c) := fun a b => Classical.propDecidable (a = b)
      apply Fintype.sum_of_injective (encode c) (encode_injective c)
      · intro s hs
        apply ite_eq_right
        exact fun hc => hs (mem_encode_of_compatible (R := R) c s hc)
      · intro x
        rw [ite_eq_left (compatible_encode c x), weight_encode]
    _ = ∑ u : (Fin n → Bool) × (Fin h → Bool), term (Fin.append u.1 u.2) := by
      symm
      exact Fintype.sum_equiv (Fin.appendEquiv n h) _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type, term]

/-- The number of blocks and options grows linearly with inputs and Boolean gates. -/
theorem choiceTable_size (c : BooleanNetwork (n+h) 2) :
    (choiceTable (R := R) c).size ≤ 8 * (n + h + c.net.count + 1) := by
  change Fintype.card (Fin c.width ⊕ (Fin n ⊕ (Fin c.net.count ⊕ Unit))) +
    Fintype.card (Sigma (Entry c)) ≤ _
  rw [Fintype.card_sigma]
  change _ + (∑ i : Fin c.width ⊕ (Fin n ⊕ (Fin c.net.count ⊕ Unit)), Fintype.card (Entry c i)) ≤ _
  simp [Fintype.card_sum, Fintype.sum_sum_type, Entry]
  have hw := c.net.width_eq
  omega

end BooleanChoice

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BooleanChoice/SignedBooleanGraphHardness.lean
section

/-! # Signed Boolean verifier circuits give hard independent-set grids -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace BooleanChoice
open Filter ExactQuantumFactoring IndependentSetGraph
open scoped BigOperators

theorem choicePresentation_signedWitness {R : Type*} [CommRing R] (h : PolynomialSignedVerifier) :
    HasPolynomialChoicePresentation R (signedWitnessPolynomial R) := by
  obtain ⟨C,b,hC,hb,h⟩ := h
  refine ⟨8 * C,b,by positivity,hb,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨g,c,hsize,hs⟩ := hn
  refine ⟨choiceTable c, ?_, (choiceTable_size c).trans ?_⟩
  · rw [choiceTable_polynomial, signedWitnessPolynomial]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hs, pathCoefficient, Int.cast_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    simp [signedValue, apply_ite Int.cast]
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 hsize

theorem hardSubcubicGrids_of_signedVerifier {F : Type*} [Field F]
    (verified : PolynomialSignedVerifier) {ε : ℝ} (hε : 0 < ε) (hard : SignedWitnessHardness F ε) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ :=
  hardSubcubicGrids_of_signedWitness (choicePresentation_signedWitness verified) hε hard

end BooleanChoice

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/IntegralIndependentSetFamily.lean
section

/-! # One integral independent-set graph family in every characteristic

The graph and the variable-or-integer substitutions can be chosen over the
integers. Scalar extension preserves those substitutions and the graph itself.
Thus the order and the adjacency relation are independent of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace IndependentSetGraph
open Filter
open scoped Classical
universe u

theorem map_project {R S σ τ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : σ → ProjectionAtom R τ) (f : MvPolynomial σ R) :
    MvPolynomial.map φ (project p f) = project (fun i => (p i).map id φ) (MvPolynomial.map φ f) := by
  simp only [project, MvPolynomial.aeval_eq_bind₁, MvPolynomial.map_bind₁]
  congr 2
  funext i
  cases h : p i <;> simp [atomPolynomial]

theorem map_gridPolynomial {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m k : ℕ}
    (G : Fin m → Fin k → Prop) : MvPolynomial.map φ (IndependentSetGrid.polynomial G) =
      IndependentSetGrid.polynomial (R := S) G := by
  simp [IndependentSetGrid.polynomial, IndependentSetGrid.generatingSum, map_sum, apply_ite, map_prod]

/-- Scalar extension specializes the same graph and the same pins. -/
def GridProjection.map {R S σ : Type*} [CommRing R] [CommRing S] {N : ℕ} {f : MvPolynomial σ R}
    (G : GridProjection R σ f N) (φ : R →+* S) : GridProjection S σ (MvPolynomial.map φ f) N where
  m := G.m
  k := G.k
  size_eq := G.size_eq
  edge := G.edge
  row_degree := G.row_degree
  col_degree := G.col_degree
  pin i := (G.pin i).map id φ
  identity := by
    simpa only [map_project, map_gridPolynomial] using congrArg (MvPolynomial.map φ) G.identity

private def integralGrid {σ : Type*} {f : MvPolynomial σ ℤ} {N : ℕ}
    (G : GridProjection ℤ σ f N) : SubcubicGrid N :=
  ⟨G.m, G.k, G.size_eq, G.edge, G.row_degree, G.col_degree⟩

/-- The very same graphs serve every field and every source exponent. -/
theorem exists_gridFamily_of_integral_projections {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) ℤ) {A b : ℕ} (hA : 0 < A) (hb : 0 < b)
    (hproj : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection ℤ (σ n) (f n) N)) :
    ∃ G : (N : ℕ) → SubcubicGrid N, ∀ (F : Type u) [Field F] {ε δ : ℝ}, 0 < ε → 0 < δ → δ < ε / b →
      (∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε))
        (MvPolynomial.map (Int.castRingHom F) (f n))) →
      ∀ᶠ N : ℕ in atTop, DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ))
        (IndependentSetGrid.polynomial (R := F) (G N).edge) := by
  classical
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  let n := paddingIndex (A := (A:ℝ)) (b := (b:ℝ))
  let good (N : ℕ) := Nonempty (GridProjection ℤ (σ (n N)) (f (n N)) N)
  have hg : ∀ᶠ N : ℕ in atTop, good N := by
    filter_upwards [(paddingIndex_tendsto hAr hbr).eventually hproj] with N h
    apply h
    have bound := paddingIndex_bound hAr hbr N
    rw [Real.rpow_natCast] at bound
    exact_mod_cast bound
  let G (N : ℕ) : SubcubicGrid N := if h : good N then integralGrid h.some else
    ⟨N, 0, Nat.add_zero _, fun _ _ => False, by simp, by simp⟩
  refine ⟨G, ?_⟩
  intro F inst ε δ hε hδ hgap hlower
  let source (i : ℕ) := degreeBorderSize i (MvPolynomial.map (Int.castRingHom F) (f i))
  let target (N : ℕ) := degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge)
  apply borderSize_lower_of_indexed_padding (source := source) (target := target) hAr hbr
    (C := 2) (by norm_num) hε hδ hgap hlower
  filter_upwards [hg] with N h
  have bound := (h.some.map (Int.castRingHom F)).borderSize_le (n N)
  dsimp only [target, source, G]
  rw [dite_eq_left h]
  exact_mod_cast bound.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1))

/-- A polynomial-size signed Boolean verifier selects one graph per order
whose border lower bound transfers simultaneously to every characteristic. -/
theorem exists_gridFamily_of_signedVerifier (h : BooleanChoice.PolynomialSignedVerifier) :
    ∃ (b : ℕ) (G : (N : ℕ) → SubcubicGrid N), 0 < b ∧
      ∀ (F : Type u) [Field F] {ε δ : ℝ}, 0 < ε → 0 < δ → δ < ε / b → SignedWitnessHardness F ε →
        ∀ᶠ N : ℕ in atTop, DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ))
          (IndependentSetGrid.polynomial (R := F) (G N).edge) := by
  obtain ⟨A,b,hA,hb,hp⟩ := (BooleanChoice.choicePresentation_signedWitness (R := ℤ) h).gridProjections
  obtain ⟨G,hG⟩ := exists_gridFamily_of_integral_projections _ hA hb hp
  refine ⟨b,G,hb,?_⟩
  intro F inst ε δ hε hδ hgap hard
  apply hG F hε hδ hgap
  simpa only [map_signedWitnessPolynomial, SignedWitnessHardness] using hard

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end
