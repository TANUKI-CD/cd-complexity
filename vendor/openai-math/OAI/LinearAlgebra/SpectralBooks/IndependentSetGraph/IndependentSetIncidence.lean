-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.IndependentSetPadding
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic

-- OAI/LinearAlgebra/SpectralBooks/ChordGraph/ChordWiring.lean
section

/-! # Restriction classes of chord graphs

A chord of width `m` carries `m` binary equality tensors between its
endpoints. An ordinary packet decomposition straightens two crossing chords
in the restriction order on the entire polygon.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ChordGraph

open SiteTensor
open scoped BigOperators

variable {k : ℕ} (K : Type*) [Field K] [Nonempty (Fin k)]

/-- A binary equality tensor placed at the endpoints of one chord. -/
def wire (e : Chord k) : TensorClass.{0} (Fin k) K :=
  ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![e.1.1, e.1.2])

/-- Tensor product over the chords with their prescribed widths. -/
def graphClass (w : Widths k) : TensorClass.{0} (Fin k) K :=
  w.prod fun e m => wire K e ^ m

@[simp] theorem graphClass_zero : graphClass (k := k) K 0 = 1 :=
  Finsupp.prod_zero_index

@[simp] theorem graphClass_add (w w' : Widths k) :
    graphClass K (w + w') = graphClass K w * graphClass K w' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

@[simp] theorem graphClass_single (e : Chord k) (m : ℕ) :
    graphClass K (Finsupp.single e m) = wire K e ^ m :=
  Finsupp.prod_single_index (pow_zero _)

@[simp] theorem graphClass_unitChord (e : Chord k) :
    graphClass K (unitChord e) = wire K e := by simp [unitChord]

@[simp] theorem graphClass_nsmul (m : ℕ) (w : Widths k) :
    graphClass K (m • w) = graphClass K w ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, graphClass_add, ih, pow_succ]

/-- Every wire is a restriction of the complete two-label diagonal. -/
theorem wire_le_two (e : Chord k) : wire K e ≤ 2 := by
  let D := Raw.diagonal (Fin k) K (Fin 2)
  calc
    wire K e ≤ ofRaw (D.group id) := ofRaw_le_iff.mpr
      (Raw.group_diagonal_restricts_of_comp id ![e.1.1, e.1.2] (Fin 2))
    _ = ofRaw D := ofRaw_eq_iff.mpr D.group_id_equivalent
    _ = 2 := ofRaw_diagonal_fin_eq_natCast (Fin k) K 2

/-- The entire graph is a restriction of the diagonal on all its bit labels. -/
theorem graphClass_le (w : Widths k) :
    graphClass K w ≤ ((2 ^ total w : ℕ) : TensorClass.{0} (Fin k) K) := by
  classical
  have htotal : total w = ∑ e ∈ w.support, w e := by
    change ∑ e ∈ w.support, 1 * w e = _
    simp
  rw [Nat.cast_pow, Nat.cast_ofNat, htotal, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun e _ => pow_le_pow_left' (wire_le_two K e) _

private theorem ofRaw_matching (i j s t : Fin k) (hij : i < j) (hst : s < t) (m : ℕ) :
    ofRaw (wireMatching K (2 ^ m) i j s t) =
      graphClass K (m • (unitChord (edge i j hij) + unitChord (edge s t hst))) := by
  rw [ofRaw_wireMatching_pow, graphClass_nsmul, graphClass_add, graphClass_unitChord,
    graphClass_unitChord]
  rfl

variable {a b c d : Fin k}

/-- The packet witness gives a direct-sum upper bound for a crossing packet.
Each leaf has the same total width and is a product of the two side matchings. -/
theorem chord_packet_of_wire_packet (hab : a < b) (hbc : b < c) (hcd : c < d) {σ : ℝ}
    (packet : HasWirePacket K a b c d σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧
      ∃ u v : Fin L → ℕ, (∀ l, u l + v l = m) ∧
        graphClass K (m • crossing hab hbc hcd) ≤
          ∑ l, graphClass K (u l • parallel hab hbc hcd + v l • nested hab hbc hcd) := by
  classical
  obtain ⟨m, hm, L, hL, z, hz, hr⟩ := packet
  choose u v huv hrestr using hr
  let R := wireMatching K (2 ^ m) a c b d
  have hsum : ofRaw R ≤ ∑ l, ofRaw ({R with coeff := z l} : Raw (Fin k) K) := by
    change ofCoeffs R.coeff ≤ ∑ l, ofCoeffs (z l)
    rw [show R.coeff = ∑ l, z l from hz]
    exact ordinary_sum_le z
  refine ⟨m, hm, L, hL, u, v, huv, ?_⟩
  calc
    _ = ofRaw R := (ofRaw_matching K a c b d (hab.trans hbc) (hbc.trans hcd) m).symm
    _ ≤ _ := hsum
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      exact (ofRaw_le_iff.mpr (hrestr l)).trans_eq (by
        rw [ofRaw_mul, ofRaw_matching K a b c d hab hcd,
          ofRaw_matching K a d b c (hab.trans (hbc.trans hcd)) hbc, graphClass_add]
        rfl)

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ChordGraph/BoundedPatchReplacementWiring.lean
section

/-! # The coordinate wiring of an integer-width polygon graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ}

/-- A bundle of parallel wires is one chord. Unused chords have singleton alphabet. -/
def portGraph (k : ℕ) : PortGraph (Fin k) (Chord k) := ⟨fun e => e.1.1, fun e => e.1.2⟩

abbrev Index (g : Widths k) (e : Chord k) := Fin (2 ^ g e)

abbrev State (g : Widths k) (i : Fin k) := (portGraph k).State (Index g) i

/-- Equality of the two copies of every chord index in the independent vertex states. -/
def raw (F : Type*) [Field F] (g : Widths k) : Raw.{0} (Fin k) F :=
  ⟨State g, fun _ => inferInstance, (portGraph k).wiring (Index g)⟩

theorem sum_port_width (g : Widths k) (i : Fin k) :
    ∑ p : (portGraph k).Port i, g p.1.1 = load i g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib, hx,hy]
  | single e m =>
    rw [load_single]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Chord k × Bool => (portGraph k).vertex p.1 p.2 = i)) (by simp) (fun p => Finsupp.single e m p.1)]
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    classical
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single e]
    · simp only [Finsupp.single_eq_same, PortGraph.vertex, portGraph, add_mul, ite_mul, one_mul,
        zero_mul]
      simp only [@eq_comm _ i, add_comm]
    · intro f _ h
      simp [Finsupp.single_eq_of_ne h]
    · simp

theorem card_state (g : Widths k) (i : Fin k) : Fintype.card (State g i) = 2^(load i g) := by
  rw [← sum_port_width]
  simp [State, PortGraph.State, Index, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ChordGraph/BoundedPatchReplacementClass.lean
section

/-! # The coordinate representative of a width-weighted chord graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace ChordGraph

open SiteTensor
open scoped BigOperators Classical

/-- The coordinate test on the individual ports represents the chord graph
class used by spectral straightening. Width-zero chords have a unique label. -/
theorem ofRaw_raw {k : ℕ} [Nonempty (Fin k)] (F : Type*) [Field F] (g : Widths k) :
    ofRaw (raw F g) = graphClass F g := by
  have he : ofRaw (raw F g) = ofRaw ((portGraph k).rawWiring F (Index g)) :=
    ofRaw_eq_iff.mpr (Raw.reindex_equivalent (X := raw F g) (Y := (portGraph k).rawWiring F (Index g))
      (fun _ => Equiv.refl _) fun _ => rfl)
  rw [he]
  rw [PortGraph.ofRaw_rawWiring]
  change (∏ e : Chord k, ofRaw ((Raw.diagonal (Fin 2) F (Fin (2 ^ g e))).group
    ![e.val.1, e.val.2])) = _
  simp_rw [ofRaw_group_diagonal_fin_pow]
  symm
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PortChordWidths.lean
section

/-! # Collecting parallel port-graph wires into chord widths -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

noncomputable section

open SiteTensor ChordGraph
open scoped BigOperators Classical

variable {k : ℕ} {E : Type} [Fintype E] (G : PortGraph (Fin k) E)

/-- Sort the two endpoints of a non-loop edge. A loop has both ends at one
site, so its entire tensor is a local vector. -/
def chordWidth (e : E) (w : ℕ) : Widths k :=
  if h : G.tail e < G.head e then Finsupp.single ⟨(G.tail e, G.head e),h⟩ w
  else if h' : G.head e < G.tail e then Finsupp.single ⟨(G.head e, G.tail e),h'⟩ w
  else 0

/-- The integer width of each unoriented chord, summed over parallel edges. -/
def chordWidths (w : E → ℕ) : Widths k := ∑ e, G.chordWidth e (w e)

theorem total_chordWidths_le (w : E → ℕ) : total (G.chordWidths w) ≤ ∑ e, w e := by
  simp only [chordWidths, map_sum]
  apply Finset.sum_le_sum
  intro e _
  unfold chordWidth
  split_ifs <;> simp

theorem load_chordWidths_le (w : E → ℕ) (i : Fin k) :
    load i (G.chordWidths w) ≤ ∑ p : G.Port i, w p.1.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : E × Bool => G.vertex p.1 p.2 = i))
    (by simp) (fun p => w p.1), Finset.sum_filter, Fintype.sum_prod_type]
  simp only [chordWidths, map_sum]
  apply Finset.sum_le_sum
  intro e _
  simp only [Fintype.sum_bool, vertex, chordWidth]
  split_ifs <;> simp_all [load_single, add_mul, eq_comm]
  omega

variable [Nonempty (Fin k)] (F : Type*) [Field F]

private theorem wireClass_loop (i : Fin k) :
    ofRaw ((Raw.diagonal (Fin 2) F (Fin 2)).group ![i,i]) = 1 := by
  let T := Raw.diagonal (Fin 2) F (Fin 2)
  have he : (![i,i] : Fin 2 → _) = fun _ => i := by funext j; fin_cases j <;> rfl
  rw [he]
  apply le_antisymm (ofRaw_le_iff.mpr (T.group_const_restricts_one _))
  apply one_le_of_ne_zero
  rw [ne_eq, ofRaw_eq_zero_iff]
  apply (T.group_ne_zero_iff _).mpr
  intro hz
  have h := congrFun hz (fun _ => (0 : Fin 2))
  change (Raw.diagonal (Fin 2) F (Fin 2)).coeff (fun _ => (0 : Fin 2)) = 0 at h
  simp only [Raw.diagonal_coeff_at (0 : Fin 2), forall_const, ↓reduceIte, one_ne_zero] at h

omit [Fintype E] in
private theorem edgeRaw_chordWidth (e : E) (w : E → ℕ) :
    graphClass F (G.chordWidth e (w e)) = ofRaw (G.edgeRaw F (fun j => Fin (2 ^ w j)) e) := by
  rw [edgeRaw, ofRaw_group_diagonal_fin_pow]
  unfold chordWidth
  split_ifs with h h'
  · rw [graphClass_single]; rfl
  · rw [graphClass_single]
    exact congrArg (· ^ w e) (ofRaw_eq_iff.mpr (Raw.grouped_wire_symm F (Fin 2) (G.head e) (G.tail e)))
  · have he : G.tail e = G.head e := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
    rw [he, wireClass_loop, graphClass_zero, one_pow]

/-- Reorienting edges, packing parallel wire words together, and removing
self-loops gives exactly the class of the original equality tensor. -/
theorem ofRaw_rawWiring_eq_graphClass (w : E → ℕ) :
    ofRaw (G.rawWiring F (fun e => Fin (2 ^ w e))) = graphClass F (G.chordWidths w) := by
  rw [ofRaw_rawWiring, chordWidths]
  have h (s : Finset E) :
      graphClass F (∑ e ∈ s, G.chordWidth e (w e)) = ∏ e ∈ s, ofRaw (G.edgeRaw F (fun j => Fin (2 ^ w j)) e) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      simp only [Finset.sum_insert he, graphClass_add, Finset.prod_insert he, ih, edgeRaw_chordWidth]
  exact (h Finset.univ).symm

end
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/IndependentSetIncidence.lean
section

/-! # Incidence subdivision and the signed projection to independent sets

The left vertices are the original vertices and the right vertices are the
original edges. Summing a right vertex of weights (1,-1) enforces coverage
by an endpoint. Complementing the original bits turns a vertex cover into an
independent set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph

open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- Bipartite incidence after subdividing every edge once. -/
def incidence (l r : Fin n → Fin m) (i : Fin m) (e : Fin n) : Prop := l e = i ∨ r e = i

private def edgeTerm (a b c : Bool) : R :=
  if c then (if a || b then 0 else -1) else 1

private theorem sum_edgeTerm (a b : Bool) :
    (∑ c, edgeTerm (R := R) a b c) = if a || b then 1 else 0 := by
  cases a <;> cases b <;> simp [edgeTerm]

private theorem incidenceTerm (l r : Fin n → Fin m) (a : Fin m → Bool) (c : Fin n → Bool) :
    (if IndependentSetGrid.Independent (incidence l r) (a,c) then
      ∏ j, (if c j then (-1:R) else 1) else 0) = ∏ e, edgeTerm (a (l e)) (a (r e)) (c e) := by
  have term (j) : edgeTerm (a (l j)) (a (r j)) (c j) =
      (if c j then (-1:R) else 1) *
        (if c j = true → a (l j) = false ∧ a (r j) = false then 1 else 0) := by
    cases ha : a (l j) <;> cases hb : a (r j) <;> cases hc : c j <;> simp_all [edgeTerm]
  simp_rw [term, Finset.prod_mul_distrib, Fintype.prod_boole]
  have iffcond : IndependentSetGrid.Independent (incidence l r) (a,c) ↔
      ∀ i, c i = true → a (l i) = false ∧ a (r i) = false := by
    constructor
    · intro h e he
      constructor
      · cases ha : a (l e)
        · rfl
        · exact False.elim (h _ _ (Or.inl rfl) ha he)
      · cases ha : a (r e)
        · rfl
        · exact False.elim (h _ _ (Or.inr rfl) ha he)
    · intro h i e hi ha he
      rcases hi with hli | hri
      · exact Bool.noConfusion ((hli ▸ (h e he).1).symm.trans ha)
      · exact Bool.noConfusion ((hri ▸ (h e he).2).symm.trans ha)
  rw [iffcond]
  split <;> simp

/-- The unsigned endpoint bits on the subdivided graph have the two weights
interchanged. The internal edge vertices have weights (1,-1). -/
theorem generatingSum_incidence (l r : Fin n → Fin m) (w : Fin m → Bool → R) :
    IndependentSetGrid.generatingSum (incidence l r) (fun i b => w i (!b))
      (fun _ b => if b then -1 else 1) = weightedSum l r w := by
  classical
  unfold IndependentSetGrid.generatingSum weightedSum
  rw [Fintype.sum_prod_type]
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have heq : (fun a b : Fin m => Classical.propDecidable (a = b)) = instDecidableEqFin m :=
    Subsingleton.elim _ _
  rw [heq]
  apply Fintype.sum_equiv e
  intro a
  let W := ∏ i, w i (!(a i))
  have row (c : Fin n → Bool) :
      (if IndependentSetGrid.Independent (incidence l r) (a,c) then
        W * ∏ j, (if c j then (-1:R) else 1) else 0) =
        W * ∏ i, edgeTerm (a (l i)) (a (r i)) (c i) := by
    rw [← incidenceTerm l r]
    split <;> simp
  change (∑ c : Fin n → Bool, if IndependentSetGrid.Independent (incidence l r) (a,c) then
    W * ∏ j, (if c j then (-1:R) else 1) else 0) = _
  simp_rw [row, ← Finset.mul_sum, ← Fintype.prod_sum, sum_edgeTerm, Fintype.prod_boole]
  have hgood : (∀ i, (a (l i) || a (r i)) = true) ↔ independent l r (e a) := by
    simp only [independent]
    change _ ↔ ∀ i, (!a (l i)) = true → (!a (r i)) ≠ true
    constructor
    · intro h i
      have hi := h i
      cases hl : a (l i) <;> cases hr : a (r i) <;> simp_all
    · intro h i
      have hi := h i
      cases hl : a (l i) <;> cases hr : a (r i) <;> simp_all
  by_cases hh : independent l r (e a)
  · simp [hgood.mpr hh, hh, W, e]
  · have hbad := fun hc => hh (hgood.mp hc)
    simp only [ite_eq_right_of_eq_false _ _ (eq_false hbad), mul_zero, ite_eq_right_of_eq_false _ _ (eq_false hh)]


variable {V E : Type*} [Fintype V] [Fintype E]

private def endpoint (l : E → V) (j : Fin (Fintype.card E)) : Fin (Fintype.card V) :=
  Fintype.equivFin V (l ((Fintype.equivFin E).symm j))

/-- Incidence graph numbered on finite ordinals. -/
def numberedIncidence (l r : E → V) := incidence (endpoint l) (endpoint r)

/-- The old vertex bit is complemented. The subdividing vertices have weights (1,-1). -/
def numberedProjection :
    ((Fin (Fintype.card V) ⊕ Fin (Fintype.card E)) × Bool) → ProjectionAtom R (V × Bool)
  | (.inl i, b) => .inl ((Fintype.equivFin V).symm i, !b)
  | (.inr _, b) => .inr (if b then -1 else 1)

private theorem weightedSum_endpoint (l r : E → V) (w : V → Bool → R) :
    weightedSum (endpoint l) (endpoint r) (fun i => w ((Fintype.equivFin V).symm i)) =
      weightedSum l r w := by
  classical
  let e := Fintype.equivFin V
  let a : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) :=
    e.symm.arrowCongr (Equiv.refl Bool)
  unfold weightedSum
  have hfin : (fun i j : Fin (Fintype.card V) => Classical.propDecidable (i = j)) =
      instDecidableEqFin (Fintype.card V) := Subsingleton.elim _ _
  rw [hfin]
  apply Fintype.sum_equiv a
  intro x
  have hc : independent (endpoint l) (endpoint r) x ↔ independent l r (a x) := by
    change (∀ j, x (e (l ((Fintype.equivFin E).symm j))) = true →
      x (e (r ((Fintype.equivFin E).symm j))) ≠ true) ↔
      (∀ j, x (e (l j)) = true → x (e (r j)) ≠ true)
    constructor
    · intro h j
      simpa using h (Fintype.equivFin E j)
    · intro h j
      exact h ((Fintype.equivFin E).symm j)
  rw [hc]
  split
  · apply Fintype.prod_equiv e.symm
    intro i
    change w (e.symm i) (x i) = w (e.symm i) (x (e (e.symm i)))
    rw [e.apply_symm_apply]
  · rfl

theorem project_numbered_polynomial (l r : E → V) :
    project (numberedProjection (R := R) (V := V) (E := E))
      (IndependentSetGrid.polynomial (numberedIncidence l r)) = polynomial R l r := by
  classical
  have map_eq : ∀ (p : (Fin (Fintype.card V) ⊕ Fin (Fintype.card E)) × Bool →
      ProjectionAtom R (V × Bool)), project p (IndependentSetGrid.polynomial (numberedIncidence l r)) =
      IndependentSetGrid.generatingSum (numberedIncidence l r)
        (fun i b => atomPolynomial (p (.inl i,b))) (fun j b => atomPolynomial (p (.inr j,b))) := by
    intros
    simp [project, IndependentSetGrid.polynomial, IndependentSetGrid.generatingSum,
      map_sum, apply_ite, map_prod]
  rw [map_eq]
  convert (generatingSum_incidence (endpoint l) (endpoint r)
    (fun i b => MvPolynomial.X ((Fintype.equivFin V).symm i,b) :
      Fin (Fintype.card V) → Bool → MvPolynomial (V × Bool) R)).trans
    (weightedSum_endpoint l r (fun i b => MvPolynomial.X (i,b))) using 1
  · apply congrArg
    funext j b
    cases b <;> simp [numberedProjection, atomPolynomial]
  · rfl

theorem row_degree_le (l r : E → V) (D : ℕ)
    (hdegree : ∀ v, Fintype.card {e // l e = v ∨ r e = v} ≤ D) (i : Fin (Fintype.card V)) :
    Fintype.card {j // numberedIncidence l r i j} ≤ D := by
  let f : {j // numberedIncidence l r i j} →
      {e // l e = (Fintype.equivFin V).symm i ∨ r e = (Fintype.equivFin V).symm i} :=
    fun j => ⟨(Fintype.equivFin E).symm j, j.property.imp
      (fun h => (Fintype.equivFin V).eq_symm_apply.mpr h)
      (fun h => (Fintype.equivFin V).eq_symm_apply.mpr h)⟩
  exact (Fintype.card_le_of_injective f (fun _ _ h =>
    Subtype.ext ((Fintype.equivFin E).symm.injective (congrArg Subtype.val h)))).trans (hdegree _)

theorem column_degree_le (l r : E → V) (j : Fin (Fintype.card E)) :
    Fintype.card {i // numberedIncidence l r i j} ≤ 2 := by
  classical
  let f (i : {i // numberedIncidence l r i j}) : Bool := decide (endpoint l j = i.1)
  have hinj : Function.Injective f := by
    intro a b h
    change decide (endpoint l j = a.1) = decide (endpoint l j = b.1) at h
    have he : endpoint l j = a.1 ↔ endpoint l j = b.1 := by simpa using h
    have ha := a.property
    have hb := b.property
    change endpoint l j = a.1 ∨ endpoint r j = a.1 at ha
    change endpoint l j = b.1 ∨ endpoint r j = b.1 at hb
    apply Subtype.ext
    by_cases hla : endpoint l j = a.1
    · exact hla.symm.trans (he.mp hla)
    · exact (ha.resolve_left hla).symm.trans (hb.resolve_left (hla ∘ he.mpr))
  simpa using Fintype.card_le_of_injective f hinj

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end
