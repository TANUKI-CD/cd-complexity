-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Prod
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.GroupTheory.Perm.Fin

-- OAI/LinearAlgebra/SpectralBooks/ChordGraph/ChordGeometry.lean
section

/-! # Uncrossing chords of a polygon

For four cyclically ordered vertices, each adjacent matching preserves all
incident widths. Replacing the crossing by either adjacent matching strictly
decreases the sum of the chord potentials, weighted by their bit widths.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

noncomputable section

/-- A chord is named in increasing order of its two vertices. -/
abbrev Chord (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

/-- A width of zero indicates the absence of the chord. -/
abbrev Widths (k : ℕ) := Chord k →₀ ℕ

variable {k : ℕ}

def edge (i j : Fin k) (h : i < j) : Chord k := ⟨(i, j), h⟩

def unitChord (e : Chord k) : Widths k := Finsupp.single e 1

private def weightedSum (weight : Chord k → ℕ) : Widths k →+ ℕ :=
  Finsupp.liftAddHom fun e =>
    { toFun := fun w => weight e * w
      map_zero' := Nat.mul_zero _
      map_add' := Nat.mul_add _ }

private theorem weightedSum_apply (weight : Chord k → ℕ) (g : Widths k) :
    weightedSum weight g = ∑ e ∈ g.support, weight e * g e := rfl

@[simp] private theorem weightedSum_single (weight : Chord k → ℕ) (e : Chord k) (w : ℕ) :
    weightedSum weight (Finsupp.single e w) = weight e * w := by
  simp [weightedSum]

/-- The number of bit wires, counted with multiplicity. -/
def total : Widths k →+ ℕ := weightedSum (fun _ => 1)

/-- Incident width at a vertex, counting each endpoint of each chord. -/
def load (i : Fin k) : Widths k →+ ℕ :=
  weightedSum fun e => (if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0)

/-- The product of the two cyclic arc lengths between the endpoints. -/
def chordPotential (e : Chord k) : ℕ :=
  let s := e.1.2.val - e.1.1.val
  s * (k - s)

/-- The sum of the potentials of all bit wires. -/
def potential : Widths k →+ ℕ := weightedSum chordPotential

@[simp] theorem total_single (e : Chord k) (w : ℕ) :
    total (Finsupp.single e w) = w := by simp [total]

@[simp] theorem load_single (i : Fin k) (e : Chord k) (w : ℕ) :
    load i (Finsupp.single e w) =
      ((if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0)) * w := by simp [load]

@[simp] theorem potential_single (e : Chord k) (w : ℕ) :
    potential (Finsupp.single e w) = chordPotential e * w := by simp [potential]

theorem potential_le_total (g : Widths k) : potential g ≤ k * k * total g := by
  classical
  simp only [total, potential, weightedSum_apply, one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ ?_
  exact Nat.mul_le_mul (le_trans (Nat.sub_le _ _) e.1.2.isLt.le) (Nat.sub_le _ _)

variable {a b c d : Fin k}

def crossing (hab : a < b) (hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a c (hab.trans hbc)) + unitChord (edge b d (hbc.trans hcd))

def parallel (hab : a < b) (_hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a b hab) + unitChord (edge c d hcd)

def nested (hab : a < b) (hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a d (hab.trans (hbc.trans hcd))) + unitChord (edge b c hbc)

variable (hab : a < b) (hbc : b < c) (hcd : c < d)

@[simp] theorem total_crossing : total (crossing hab hbc hcd) = 2 := by
  simp [crossing, unitChord]

@[simp] theorem total_parallel : total (parallel hab hbc hcd) = 2 := by
  simp [parallel, unitChord]

@[simp] theorem total_nested : total (nested hab hbc hcd) = 2 := by
  simp [nested, unitChord]

theorem load_parallel_eq_crossing (i : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    load i (parallel hab hbc hcd) = load i (crossing hab hbc hcd) := by
  simp only [parallel, crossing, unitChord, map_add, load_single, edge, mul_one]
  ac_rfl

theorem load_nested_eq_crossing (i : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    load i (nested hab hbc hcd) = load i (crossing hab hbc hcd) := by
  simp only [nested, crossing, unitChord, map_add, load_single, edge, mul_one]
  ac_rfl

/-- Both potential differences, in terms of the four cyclic gaps. -/
theorem potential_uncrossing_gaps :
    potential (crossing hab hbc hcd) = potential (parallel hab hbc hcd) +
      2 * (c.val - b.val) * (k - (d.val - a.val)) ∧
    potential (crossing hab hbc hcd) = potential (nested hab hbc hcd) +
      2 * (b.val - a.val) * (d.val - c.val) := by
  let x := b.val - a.val
  let y := c.val - b.val
  let z := d.val - c.val
  let t := k - (d.val - a.val)
  have hab' := show a.val < b.val from hab
  have hbc' := show b.val < c.val from hbc
  have hcd' := show c.val < d.val from hcd
  have hdk := d.isLt
  simp only [crossing, parallel, nested, map_add, unitChord, potential_single, mul_one,
    chordPotential, edge]
  rw [show c.val - a.val = x + y by dsimp [x, y]; omega,
      show d.val - b.val = y + z by dsimp [y, z]; omega,
      show k - (x + y) = z + t by dsimp [x, y, z, t]; omega,
      show k - (y + z) = t + x by dsimp [x, y, z, t]; omega,
      show k - (b.val - a.val) = y + z + t by dsimp [y, z, t]; omega,
      show k - (d.val - c.val) = t + x + y by dsimp [t, x, y]; omega,
      show k - (c.val - b.val) = z + t + x by dsimp [z, t, x]; omega]
  change (x + y) * (z + t) + (y + z) * (t + x) =
      x * (y + z + t) + z * (t + x + y) + 2 * y * t ∧
    (x + y) * (z + t) + (y + z) * (t + x) =
      (d.val - a.val) * t + y * (z + t + x) + 2 * x * z
  rw [show d.val - a.val = x + y + z by dsimp [x, y, z]; omega]
  constructor <;> ring

theorem potential_parallel_lt_crossing :
    potential (parallel hab hbc hcd) < potential (crossing hab hbc hcd) := by
  rw [(potential_uncrossing_gaps hab hbc hcd).1]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (show b.val < c.val from hbc)))
    (Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) d.isLt)))

theorem potential_nested_lt_crossing :
    potential (nested hab hbc hcd) < potential (crossing hab hbc hcd) := by
  rw [(potential_uncrossing_gaps hab hbc hcd).2]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (show a.val < b.val from hab)))
    (Nat.sub_pos_of_lt (show c.val < d.val from hcd)))

end
end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ChordGraph/ChordPeeling.lean
section

/-! # Removing crossing bundles

In the uncrossing induction a large crossing supplies a common number of bits
on each of its two diagonals. If no such crossing exists, discarding bundles
below the threshold leaves a noncrossing graph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

variable {k : ℕ}

/-- No two diagonals with alternating endpoints both carry positive width. -/
def Noncrossing (g : Widths k) : Prop :=
  ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
    g (edge a c (hab.trans hbc)) = 0 ∨ g (edge b d (hbc.trans hcd)) = 0

theorem card_chord (k : ℕ) : Fintype.card (Chord k) = k.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using Fintype.card_product_filter_lt (α := Fin k)

theorem total_eq_sum (g : Widths k) : total g = ∑ e, g e := by
  conv_lhs => rw [← Finsupp.univ_sum_single g]
  simp only [map_sum, total_single]

/-- Split off the light bundles when the heavy ones do not cross. -/
theorem split_of_no_large_crossing (g : Widths k) (N : ℕ)
    (h : ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
      ¬ (N ≤ g (edge a c (hab.trans hbc)) ∧ N ≤ g (edge b d (hbc.trans hcd)))) :
    ∃ s b : Widths k, g = s + b ∧ total s ≤ Fintype.card (Chord k) * N ∧
      Noncrossing b ∧ ∀ i, load i b ≤ load i g := by
  classical
  let s := g.filter (fun e => g e < N)
  let b := g.filter (fun e => ¬ g e < N)
  have hsum : g = s + b := (Finsupp.filter_add_filter_not g _).symm
  refine ⟨s, b, hsum, ?_, ?_, ?_⟩
  · rw [total_eq_sum]
    calc
      ∑ e, s e ≤ ∑ _e : Chord k, N := Finset.sum_le_sum fun e _ => by
        simp only [s, Finsupp.filter_apply]
        split <;> omega
      _ = _ := by simp
  · intro a b' c d hab hbc hcd
    by_cases hac : g (edge a c (hab.trans hbc)) < N
    · exact Or.inl (by simp [b, hac])
    · have hbd : g (edge b' d (hbc.trans hcd)) < N :=
        lt_of_not_ge fun hbd => h hab hbc hcd ⟨Nat.le_of_not_gt hac, hbd⟩
      exact Or.inr (by simp [b, hbd])
  · intro i
    have heq := congrArg (load i) hsum
    rw [map_add] at heq
    omega

/-- Remove the same number of bits from each diagonal of a crossing. -/
theorem exists_peel_crossing (g : Widths k) {a b c d : Fin k}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (j : ℕ)
    (hac : j ≤ g (edge a c (hab.trans hbc))) (hbd : j ≤ g (edge b d (hbc.trans hcd))) :
    ∃ r : Widths k, g = r + j • crossing hab hbc hcd := by
  classical
  let ac := edge a c (hab.trans hbc)
  let bd := edge b d (hbc.trans hcd)
  have hne : ac ≠ bd := fun h => hab.ne (congrArg (fun e : Chord k => e.1.1) h)
  let removed := j • crossing hab hbc hcd
  have hle (e : Chord k) : removed e ≤ g e := by
    change (j • (unitChord ac + unitChord bd)) e ≤ g e
    by_cases hea : e = ac
    · subst e
      simpa [unitChord, Finsupp.single_apply, hne.symm] using hac
    by_cases heb : e = bd
    · subst e
      simpa [unitChord, Finsupp.single_apply, hne] using hbd
    simp [unitChord, Ne.symm hea, Ne.symm heb]
  refine ⟨Finsupp.equivFunOnFinite.symm (fun e => g e - removed e), ?_⟩
  ext e
  exact (Nat.sub_add_cancel (hle e)).symm

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchLocality.lean
section

/-! # Locality of planar patch selection

The boundary tests inspect both endpoints of every incident edge, including
edges with the same endpoints. A radius of `2 * K + 1` therefore suffices to
decide whether a specified patch containing the root is selected in a round.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V E : Type*} {tail head : E → V}

/-- Distances between vertices of a connected patch are bounded by a simple
path inside it. -/
theorem Connected.edist_lt_card {P : Finset V} (hP : Connected tail head P)
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    (underlying tail head).edist x y < P.card := by
  classical
  let G := underlying tail head
  obtain ⟨p, hp⟩ := SimpleGraph.Connected.exists_isPath hP ⟨x, hx⟩ ⟨y, hy⟩
  have hlen : p.length < P.card := by simpa using hp.length_lt
  have hdist := SimpleGraph.edist_le (p.map (SimpleGraph.Embedding.induce (G := G) (P : Set V)).toHom)
  rw [SimpleGraph.Walk.length_map] at hdist
  exact lt_of_le_of_lt hdist (by exact_mod_cast hlen)

/-- Every edge's two endpoints in the underlying graph have distance at most one. -/
theorem edist_endpoints_le_one (tail head : E → V) (e : E) :
    (underlying tail head).edist (tail e) (head e) ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases h : tail e = head e
  · exact Or.inr h
  · exact Or.inl ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩

/-- Agreement of two purported remaining vertex sets on a closed graph ball. -/
def AgreeOnBall (G : SimpleGraph V) (x : V) (n : ℕ) (R S : Finset V) : Prop :=
  ∀ y, G.edist x y ≤ n → (y ∈ R ↔ y ∈ S)

theorem AgreeOnBall.symm {G : SimpleGraph V} {x : V} {n : ℕ} {R S : Finset V}
    (h : AgreeOnBall G x n R S) : AgreeOnBall G x n S R :=
  fun y hy => (h y hy).symm

private theorem edist_le_add {G : SimpleGraph V} {x y z : V} {a b : ℕ}
    (hxy : G.edist x y ≤ a) (hyz : G.edist y z ≤ b) : G.edist x z ≤ (↑(a+b) : ℕ∞) := by
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add hxy hyz)

variable [DecidableEq V] [Fintype E]

/-- The edge boundary of a patch is determined by the remaining vertices one
step beyond the ball containing the patch. -/
theorem boundary_eq_of_agreeOnBall {x : V} {r : ℕ} {P R S : Finset V}
    (hP : ∀ y ∈ P, (underlying tail head).edist x y ≤ r)
    (h : AgreeOnBall (underlying tail head) x (r+1) R S) :
    boundary tail head R P = boundary tail head S P := by
  ext e
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hd := edist_endpoints_le_one tail head e
  have hrev := hd
  rw [SimpleGraph.edist_comm] at hrev
  have hh (ht : tail e ∈ P) := h (head e) (edist_le_add (b := 1) (hP _ ht) hd)
  have ht (hh : head e ∈ P) := h (tail e) (edist_le_add (b := 1) (hP _ hh) hrev)
  grind

/-- A candidate lying in the radius-`r` ball transfers to any remainder
agreeing out to radius `r+1`. -/
theorem Candidate.of_agreeOnBall {x : V} {K r : ℕ} {ε : ℝ} {P R S : Finset V}
    (hP : Candidate tail head K ε R P)
    (hball : ∀ y ∈ P, (underlying tail head).edist x y ≤ r)
    (h : AgreeOnBall (underlying tail head) x (r+1) R S) :
    Candidate tail head K ε S P := by
  refine ⟨hP.1, ?_, hP.2.2.1, hP.2.2.2.1, ?_⟩
  · intro y hy
    exact (h y ((hball y hy).trans (by exact_mod_cast Nat.le_succ r))).mp (hP.2.1 hy)
  · rw [← boundary_eq_of_agreeOnBall hball h]
    exact hP.2.2.2.2

/-- A candidate has intrinsic diameter strictly below its cardinality, so its
vertices lie within distance `K` of any one of them. -/
theorem Candidate.edist_le {K : ℕ} {ε : ℝ} {R P : Finset V}
    (hP : Candidate tail head K ε R P) {x y : V} (hx : x ∈ P) (hy : y ∈ P) :
    (underlying tail head).edist x y ≤ K :=
  (hP.2.2.1.edist_lt_card hx hy).le.trans (by exact_mod_cast hP.2.2.2.1)

omit [DecidableEq V] in
private theorem nameList_congr {key key' : V ↪ ℕ} {P : Finset V}
    (h : ∀ y ∈ P, key y = key' y) : nameList key P = nameList key' P := by
  have he : P.map key = P.map key' := by
    ext n
    simp only [Finset.mem_map]
    exact ⟨fun ⟨v, hv, hn⟩ => ⟨v, hv, (h v hv).symm.trans hn⟩,
      fun ⟨v, hv, hn⟩ => ⟨v, hv, (h v hv).trans hn⟩⟩
  simp only [nameList, he]

/-- The names used to compare two intersecting candidates lie within radius
`2K` of the vertex being checked. The remaining flags needed to count their
boundary edges lie within radius `2K+1`. -/
theorem roundSelected_congr_of_local_data {key key' : V ↪ ℕ} {K : ℕ} {ε : ℝ}
    {x : V} {P R S : Finset V} (hx : x ∈ P)
    (hnames : ∀ y, (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) → key y = key' y)
    (h : AgreeOnBall (underlying tail head) x (2*K+1) R S) :
    P ∈ roundSelected key (candidatesOn tail head K ε) R ↔
      P ∈ roundSelected key' (candidatesOn tail head K ε) S := by
  have transfer {a b : V ↪ ℕ} {A B : Finset V}
      (hab : ∀ y, (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) → a y = b y)
      (hAB : AgreeOnBall (underlying tail head) x (2*K+1) A B)
      (hP : P ∈ roundSelected a (candidatesOn tail head K ε) A) :
      P ∈ roundSelected b (candidatesOn tail head K ε) B := by
    have hPC := mem_candidatesOn.mp ((mem_selected a).mp hP).1
    have hballP (y) (hy : y ∈ P) : (underlying tail head).edist x y ≤ (↑(2*K) : ℕ∞) :=
      (hPC.edist_le hx hy).trans (by exact_mod_cast (by omega : K ≤ 2*K))
    apply (mem_selected b).mpr
    refine ⟨mem_candidatesOn.mpr (hPC.of_agreeOnBall hballP hAB), ?_⟩
    intro Q hQ hmeet
    have hQC := mem_candidatesOn.mp hQ
    obtain ⟨y, hyP, hyQ⟩ := Finset.not_disjoint_iff.mp hmeet
    have hballQ (z) (hz : z ∈ Q) : (underlying tail head).edist x z ≤ (↑(2*K) : ℕ∞) := by
      rw [two_mul]
      exact edist_le_add (hPC.edist_le hx hyP) (hQC.edist_le hyQ hz)
    rw [← nameList_congr (fun z hz => hab z (hballP z hz)),
      ← nameList_congr (fun z hz => hab z (hballQ z hz))]
    exact ((mem_selected a).mp hP).2 Q (mem_candidatesOn.mpr (hQC.of_agreeOnBall hballQ hAB.symm)) hmeet
  exact ⟨transfer hnames h, transfer (fun y hy => (hnames y hy).symm) h.symm⟩

/-- Agreement of the remaining vertices on the radius-`2K+1` ball preserves
the entire selected patch at the vertex. -/
theorem roundSelected_congr_of_agreeOnBall (key : V ↪ ℕ) {K : ℕ} {ε : ℝ}
    {x : V} {P R S : Finset V} (hx : x ∈ P)
    (h : AgreeOnBall (underlying tail head) x (2*K+1) R S) :
    P ∈ roundSelected key (candidatesOn tail head K ε) R ↔
      P ∈ roundSelected key (candidatesOn tail head K ε) S :=
  roundSelected_congr_of_local_data hx (fun _ _ => rfl) h

/-- Running the round on just the observed ball computes the same selection
for every patch containing its center. -/
theorem roundSelected_iff_restrict_to_ball (key : V ↪ ℕ) {K : ℕ} {ε : ℝ}
    {x : V} {P R : Finset V} (hx : x ∈ P) :
    P ∈ roundSelected key (candidatesOn tail head K ε) R ↔
      P ∈ roundSelected key (candidatesOn tail head K ε)
        (R.filter fun y => (underlying tail head).edist x y ≤ (↑(2*K+1) : ℕ∞)) := by
  classical
  apply roundSelected_congr_of_agreeOnBall key hx
  intro y hy
  exact ⟨fun hR => Finset.mem_filter.mpr ⟨hR, hy⟩, fun hR => (Finset.mem_filter.mp hR).1⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGrid/IndependentSetGrid.lean
section

/-! # The bit-wire grid for a bipartite independent-set polynomial

Each crossing propagates both line bits and, at an edge, forbids the occupied
pair. Summing the network over every wire segment gives the weighted
independent-set enumerator over any commutative semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGrid

open scoped BigOperators Classical

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- One occupation bit for each of the two vertex classes. -/
abbrev Bits (m n : ℕ) := (Fin m → Bool) × (Fin n → Bool)

/-- Horizontal and vertical segment labels. Each line has one more segment than crossings. -/
abbrev Wires (m n : ℕ) :=
  (Fin m → Fin (n + 1) → Bool) × (Fin n → Fin (m + 1) → Bool)

/-- The selected vertices contain no edge. -/
def Independent (E : Fin m → Fin n → Prop) (b : Bits m n) : Prop :=
  ∀ i j, E i j → b.1 i = true → b.2 j ≠ true

/-- The local table in left, top, right, bottom order. -/
def crossing (edge : Prop) (l t r b : Bool) : R :=
  if l = r ∧ t = b ∧ (edge → l = true → t ≠ true) then 1 else 0

/-- Contraction with arbitrary unary tables at both ends of every line. -/
def contraction (E : Fin m → Fin n → Prop)
    (left right : Fin m → Bool → R) (top bottom : Fin n → Bool → R) : R :=
  ∑ w : Wires m n,
    ((∏ i, left i (w.1 i 0) * right i (w.1 i (Fin.last n))) *
      ∏ j, top j (w.2 j 0) * bottom j (w.2 j (Fin.last m))) *
    ∏ p : Fin m × Fin n, crossing (E p.1 p.2)
      (w.1 p.1 p.2.castSucc) (w.2 p.2 p.1.castSucc) (w.1 p.1 p.2.succ) (w.2 p.2 p.1.succ)

/-- The independent-set generating sum with a unary weight at each vertex. -/
def generatingSum (E : Fin m → Fin n → Prop)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) : R :=
  ∑ b : Bits m n, if Independent E b then
    (∏ i, row i (b.1 i)) * ∏ j, col j (b.2 j) else 0

private def fill (b : Bits m n) : Wires m n := (fun i _ => b.1 i, fun j _ => b.2 j)

private def entrance (w : Wires m n) : Bits m n := (fun i => w.1 i 0, fun j => w.2 j 0)

private theorem constant_of_adjacent {k : ℕ} (x : Fin (k + 1) → Bool)
    (h : ∀ t : Fin k, x t.castSucc = x t.succ) (t : Fin (k + 1)) : x 0 = x t :=
  Fin.inductionOn t rfl fun j ih => ih.trans (h j)

/-- Contracting the crossings enforces a single bit on each row and column.
The two endpoint weights multiply on each occupied or unoccupied line. -/
theorem contraction_eq_generatingSum (E : Fin m → Fin n → Prop)
    (left right : Fin m → Bool → R) (top bottom : Fin n → Bool → R) :
    contraction E left right top bottom =
      generatingSum E (fun i b => left i b * right i b) (fun j b => top j b * bottom j b) := by
  classical
  unfold contraction generatingSum
  symm
  apply Fintype.sum_of_injective fill
  · exact Function.LeftInverse.injective (g := entrance) (fun _ => rfl)
  · intro w hw
    have hbad : ¬(∀ (i : Fin m) (j : Fin n),
        w.1 i j.castSucc = w.1 i j.succ ∧ w.2 j i.castSucc = w.2 j i.succ ∧
        (E i j → w.1 i j.castSucc = true → w.2 j i.castSucc ≠ true)) := by
      intro h
      apply hw
      refine ⟨entrance w, Prod.ext ?_ ?_⟩
      · funext i j
        exact constant_of_adjacent (w.1 i) (fun t => (h i t).1) j
      · funext j i
        exact constant_of_adjacent (w.2 j) (fun t => (h t j).2.1) i
    simp only [crossing, Fintype.prod_boole, Prod.forall, hbad, ite_false, mul_zero]
  · intro b
    simp only [crossing, fill, eq_self, true_and, Fintype.prod_boole, Prod.forall]
    unfold Independent
    split_ifs <;> simp

/-- The homogeneous bipartite independent-set polynomial has two variable weights
per graph vertex. -/
def polynomial (E : Fin m → Fin n → Prop) : MvPolynomial ((Fin m ⊕ Fin n) × Bool) R :=
  generatingSum E (fun i b => MvPolynomial.X (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b))

/-- With variable entrance tables and all-one exits the grid computes the paper's
polynomial over every coefficient semiring. -/
theorem contraction_eq_polynomial (E : Fin m → Fin n → Prop) :
    contraction E (fun i b => MvPolynomial.X (Sum.inl i, b)) (fun _ _ => 1)
      (fun j b => MvPolynomial.X (Sum.inr j, b)) (fun _ _ => 1) =
      polynomial (R := R) E := by
  simp only [contraction_eq_generatingSum, mul_one, polynomial]

end IndependentSetGrid

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/IndependentSetPolynomial.lean
section

/-! # Independent-set polynomials and their projections

The two endpoint maps give one orientation of every edge. The occupation
condition depends only on the unordered pair of endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetGraph

open scoped Classical BigOperators
variable {V E σ τ R : Type*} [CommSemiring R]

def independent (left right : E → V) (b : V → Bool) : Prop :=
  ∀ e, b (left e) = true → b (right e) ≠ true

def weightedSum [Fintype V] (left right : E → V) (w : V → Bool → R) : R :=
  ∑ b : V → Bool, if independent left right b then ∏ v, w v (b v) else 0

def polynomial (R : Type*) [CommSemiring R] [Fintype V] (left right : E → V) :
    MvPolynomial (V × Bool) R :=
  weightedSum left right (fun v b => MvPolynomial.X (v,b))

abbrev ProjectionAtom (R σ : Type*) := σ ⊕ R

def atomPolynomial (a : ProjectionAtom R σ) : MvPolynomial σ R :=
  a.elim MvPolynomial.X MvPolynomial.C

def project (p : σ → ProjectionAtom R τ) (f : MvPolynomial σ R) : MvPolynomial τ R :=
  MvPolynomial.aeval (fun i => atomPolynomial (p i)) f

@[simp] theorem project_X (p : σ → ProjectionAtom R τ) (i : σ) :
    project p (MvPolynomial.X i) = atomPolynomial (p i) := by simp [project]

@[simp] theorem project_C (p : σ → ProjectionAtom R τ) (c : R) :
    project p (MvPolynomial.C c) = MvPolynomial.C c := by simp [project]

theorem map_weightedSum {S : Type*} [CommSemiring S] [Fintype V] (φ : R →+* S)
    (left right : E → V) (w : V → Bool → R) :
    φ (weightedSum left right w) = weightedSum left right (fun v b => φ (w v b)) := by
  simp [weightedSum, map_sum, apply_ite, map_prod]

theorem project_polynomial [Fintype V] (p : V × Bool → ProjectionAtom R τ) (left right : E → V) :
    project p (polynomial R left right) =
      weightedSum left right (fun v b => atomPolynomial (p (v,b))) := by
  unfold project polynomial
  simp only [map_sum, weightedSum, apply_ite, map_prod, MvPolynomial.aeval_X, map_zero]

theorem polynomial_isHomogeneous [Fintype V] (left right : E → V) :
    (polynomial R left right).IsHomogeneous (Fintype.card V) := by
  unfold polynomial weightedSum
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  split
  · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : V => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X (R := R) (i, b i))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/TourMarkerCancellation.lean
section

/-! # Forcing an occupied option at each position by signed markers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {O T E R : Type*} [Fintype O] [Fintype T] [CommRing R]

abbrev markedLeft (left : E → O) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ left) Sum.inl

abbrev markedRight (right : E → O) (pos : O → T) : E ⊕ O → O ⊕ T :=
  Sum.elim (Sum.inl ∘ right) (Sum.inr ∘ pos)

def markedWeight (w : O → R) : O ⊕ T → Bool → R :=
  Sum.elim (fun o b => if b then w o else 1) (fun _ b => if b then -1 else 1)

/-- After summing the marker bits, a covered position contributes one and
an uncovered position contributes zero, in every characteristic. -/
theorem marked_weightedSum (left right : E → O) (pos : O → T) (w : O → R) :
    weightedSum (markedLeft left) (markedRight right pos) (markedWeight w) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then w o else 1) else 0 := by
  let occ (x : O → Bool) (t : T) : Prop := ∃ o, pos o = t ∧ x o = true
  let v (x : O → Bool) (t : T) (y : Bool) : R :=
    if occ x t → y ≠ true then (if y then -1 else 1) else 0
  have hmark (x : O → Bool) : (∑ y : T → Bool, ∏ t, v x t (y t)) = if ∀ t, occ x t then 1 else 0 := by
    rw [← Fintype.prod_sum]
    have hf (t : T) : (∑ y, v x t y) = if occ x t then 1 else 0 := by
      by_cases ht : occ x t <;> simp [v, ht]
    simp only [hf]
    exact Fintype.prod_boole
  let eqv := (Equiv.sumArrowEquivProdArrow O T Bool).symm
  let F (b : O ⊕ T → Bool) := if independent (markedLeft left) (markedRight right pos) b then
    ∏ i, markedWeight w i (b i) else 0
  trans (∑ b, F b)
  · unfold weightedSum F
    congr 1
    ext b
    simp
  rw [← eqv.sum_comp F, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  have hi (y : T → Bool) :
      independent (markedLeft left) (markedRight right pos) (eqv (x,y)) ↔
        independent left right x ∧ ∀ t, occ x t → y t ≠ true := by
    change (∀ e : E ⊕ O, _) ↔ _
    rw [Sum.forall]
    change (_ ∧ ∀ o, x o = true → y (pos o) ≠ true) ↔ _
    apply and_congr_right
    intro _
    exact ⟨fun h t ⟨o, he, hx⟩ => he ▸ h o hx, fun h o ho => h _ ⟨o,rfl,ho⟩⟩
  let W := ∏ o, (if x o then w o else 1)
  have hterm (y : T → Bool) :
      F (eqv (x,y)) = if independent left right x then W * ∏ t, v x t (y t) else 0 := by
    simp only [F, hi, Fintype.prod_sum_type, markedWeight, Sum.elim_inl, Sum.elim_inr,
      eqv, Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
    rw [show (∏ t, v x t (y t)) = if ∀ t, occ x t → y t ≠ true then
        ∏ t, (if y t then (-1:R) else 1) else 0 from Fintype.prod_ite_zero ..]
    split_ifs <;> simp_all [W]
    congr 1
  simp only [hterm]
  by_cases h : independent left right x
  · simp only [h, ite_true, true_and, ← Finset.mul_sum, hmark]
    by_cases hz : ∀ t, occ x t <;> simp [occ] at hz ⊢ <;> simp_all [occ, W]
  · simp [h]

/-- Occupied options carry the prescribed projection atoms, and a selected
marker has weight minus one. -/
def markedProjection {σ : Type*} (w : O → ProjectionAtom R σ) :
    (O ⊕ T) × Bool → ProjectionAtom R σ
  | (.inl o, true) => w o
  | (.inr _, true) => .inr (-1)
  | (_, false) => .inr 1

theorem project_markedPolynomial {σ : Type*} (left right : E → O)
    (pos : O → T) (w : O → ProjectionAtom R σ) :
    project (markedProjection w) (polynomial R (markedLeft left) (markedRight right pos)) =
      ∑ x : O → Bool, if independent left right x ∧ (∀ t, ∃ o, pos o = t ∧ x o = true) then
        ∏ o, (if x o then atomPolynomial (w o) else 1) else 0 := by
  rw [project_polynomial]
  have hw : (fun (v : O ⊕ T) b => atomPolynomial (markedProjection w (v,b))) =
      markedWeight (fun o => atomPolynomial (w o)) := by
    funext v b
    cases v <;> cases b <;> simp [markedProjection, markedWeight, atomPolynomial]
  rw [hw, marked_weightedSum]


end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/IndependentSetChoices.lean
section

/-! # A finite table of local options as an independent-set projection

Each row has a clique of options and a signed marker. Distinct rows may
forbid any directed pair of options. The surviving choices select one
option in every row, with exactly the weights assigned to those options.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

variable {I : Type*} {A : I → Type*}

abbrev ChoiceVertex (A : I → Type*) := (Σ i, A i) ⊕ I

abbrev OptionPair (conflict : (Σ i, A i) → (Σ i, A i) → Prop) :=
  {e : (Σ i, A i) × (Σ i, A i) //
    e.1 ≠ e.2 ∧ (e.1.1 = e.2.1 ∨ conflict e.1 e.2)}

abbrev ChoiceEdge (conflict : (Σ i, A i) → (Σ i, A i) → Prop) :=
  OptionPair conflict ⊕ (Σ i, A i)

variable (conflict : (Σ i, A i) → (Σ i, A i) → Prop)

def choiceLeft : ChoiceEdge conflict → ChoiceVertex A := markedLeft (fun e => e.val.1)

def choiceRight : ChoiceEdge conflict → ChoiceVertex A := markedRight (fun e => e.val.2) Sigma.fst

theorem choice_no_loops (e : ChoiceEdge conflict) : choiceLeft conflict e ≠ choiceRight conflict e := by
  cases e with
  | inl e => exact fun h => e.property.1 (Sum.inl.inj h)
  | inr _ => exact Sum.inl_ne_inr

/-- A selector specifies one option in every row. -/
def selectorBits (s : ∀ i, A i) (a : Σ i, A i) : Bool := decide (a.2 = s a.1)

@[simp] private theorem selectorBits_on (s : ∀ i, A i) (a : Σ i, A i) :
    selectorBits s a = true ↔ a.2 = s a.1 := by simp [selectorBits]

private theorem selectorBits_injective : Function.Injective (selectorBits (A := A)) := by
  intro s t h
  funext i
  have hs := (selectorBits_on s ⟨i, s i⟩).2 rfl
  rw [h] at hs
  exact (selectorBits_on t _).1 hs

def compatibleSelector (s : ∀ i, A i) : Prop :=
  ∀ i j, i ≠ j → ¬conflict ⟨i, s i⟩ ⟨j, s j⟩

private abbrev pairLeft (e : OptionPair conflict) := e.val.1
private abbrev pairRight (e : OptionPair conflict) := e.val.2

private theorem independent_selectorBits (s : ∀ i, A i) :
    independent (pairLeft conflict) (pairRight conflict) (selectorBits s) ↔ compatibleSelector conflict s := by
  constructor
  · intro hi i j hij hc
    have hne : (⟨i,s i⟩ : Sigma A) ≠ ⟨j,s j⟩ := fun h => hij (congrArg Sigma.fst h)
    exact hi ⟨(⟨i,s i⟩, ⟨j,s j⟩), hne, Or.inr hc⟩ ((selectorBits_on s ⟨i,s i⟩).2 rfl)
      ((selectorBits_on s ⟨j,s j⟩).2 rfl)
  · rintro h ⟨⟨⟨i,a⟩, ⟨j,b⟩⟩, hne, hbad⟩ ha hb
    have ha' : a = s i := (selectorBits_on s ⟨i,a⟩).1 ha
    have hb' : b = s j := (selectorBits_on s ⟨j,b⟩).1 hb
    subst a b
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    exact hbad.elim hij (h i j hij)

private theorem covering_selector {x : (Σ i, A i) → Bool}
    (hi : independent (pairLeft conflict) (pairRight conflict) x)
    (hc : ∀ i, ∃ a : Sigma A, a.1 = i ∧ x a = true) :
    ∃ s, selectorBits s = x := by
  have hs (i : I) : ∃ a : A i, x ⟨i,a⟩ = true := by
    obtain ⟨⟨j,a⟩, he, hx⟩ := hc i
    cases he
    exact ⟨a,hx⟩
  choose s hs using hs
  refine ⟨s, ?_⟩
  funext a
  obtain ⟨i,a⟩ := a
  apply Bool.eq_iff_iff.mpr
  rw [selectorBits_on]
  change a = s i ↔ x ⟨i,a⟩ = true
  constructor
  · rintro rfl; exact hs i
  · intro ha
    by_contra hne
    have hne' : (⟨i,a⟩ : Sigma A) ≠ ⟨i,s i⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    exact hi ⟨(⟨i,a⟩, ⟨i,s i⟩), hne', Or.inl rfl⟩ ha (hs i)

variable [Fintype I] [∀ i, Fintype (A i)]

private theorem selector_weight {R : Type*} [CommMonoid R] (s : ∀ i, A i) (w : Sigma A → R) :
    (∏ a, if selectorBits s a then w a else 1) = ∏ i, w ⟨i,s i⟩ := by
  symm
  apply Fintype.prod_of_injective (fun i => (⟨i,s i⟩ : Sigma A))
  · exact fun _ _ h => congrArg Sigma.fst h
  · rintro ⟨i,a⟩ ha
    have hne : a ≠ s i := by rintro rfl; exact ha ⟨i,rfl⟩
    simp [selectorBits, hne]
  · intro i
    simp [selectorBits]

/-- The graph projection enumerates all compatible tuples of local options. -/
theorem choice_projection {R σ : Type*} [CommRing R] (w : Sigma A → ProjectionAtom R σ) :
    project (markedProjection w) (polynomial R (choiceLeft conflict) (choiceRight conflict)) =
      ∑ s : ∀ i, A i, if compatibleSelector conflict s then
        ∏ i, atomPolynomial (w ⟨i,s i⟩) else 0 := by
  let : DecidableEq (Sigma A) := Classical.decEq _
  rw [choiceLeft, choiceRight, project_markedPolynomial]
  symm
  apply Fintype.sum_of_injective selectorBits selectorBits_injective
  · intro x hx
    split_ifs with h
    · exact (hx (covering_selector conflict h.1 h.2)).elim
    · rfl
  · intro s
    have hc (i : I) : ∃ a : Sigma A, a.1 = i ∧ selectorBits s a = true :=
      ⟨⟨i,s i⟩, rfl, (selectorBits_on s _).2 rfl⟩
    change _ = if independent (pairLeft conflict) (pairRight conflict) (selectorBits s) ∧ _ then _ else _
    simp only [hc, implies_true, and_true, independent_selectorBits, selector_weight]

theorem choice_vertex_card : Fintype.card (ChoiceVertex A) = Fintype.card (Sigma A) + Fintype.card I :=
  Fintype.card_sum

theorem choice_edge_card_le : Fintype.card (ChoiceEdge conflict) ≤
    Fintype.card (Sigma A)^2 + Fintype.card (Sigma A) := by
  have he := Fintype.card_le_of_injective (Subtype.val : OptionPair conflict → _) Subtype.val_injective
  rw [Fintype.card_sum, sq]
  exact Nat.add_le_add_right (he.trans_eq (Fintype.card_prod _ _)) _

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/ChoiceTable.lean
section

/-! # Polynomial-size local choices for a weighted verifier

A compatible selector takes one option in each block. Its product contains
the public input variables and the signed scalar readout of the verifier.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped BigOperators Classical
open Filter

structure ChoiceTable (R σ : Type*) where
  Block : Type
  Option : Block → Type
  [blockFintype : Fintype Block]
  [optionFintype : ∀ i, Fintype (Option i)]
  conflict : Sigma Option → Sigma Option → Prop
  w : Sigma Option → ProjectionAtom R σ

attribute [instance] ChoiceTable.blockFintype ChoiceTable.optionFintype

/-- Total number of local choices and their blocks. -/
def ChoiceTable.size {R σ : Type*} (t : ChoiceTable R σ) : ℕ :=
  Fintype.card t.Block + Fintype.card (Sigma t.Option)

def ChoiceTable.polynomial {R σ : Type*} [CommRing R] (t : ChoiceTable R σ) : MvPolynomial σ R :=
  ∑ s : ∀ i, t.Option i, if compatibleSelector t.conflict s then
    ∏ i, atomPolynomial (t.w ⟨i, s i⟩) else 0

/-- Local options for the family use at most polynomially many entries. -/
def HasPolynomialChoicePresentation {σ : ℕ → Type*} (R : Type*) [CommRing R]
    (f : (n : ℕ) → MvPolynomial (σ n) R) : Prop :=
  ∃ C b : ℕ, 0 < C ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    ∃ t : ChoiceTable R (σ n), t.polynomial = f n ∧ t.size ≤ C * n ^ b

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/TourOptions.lean
section

/-! # The option rows of the Hamiltonian tour graph

A row records a position, a tail, and a distinct head. At position zero only
tail zero is allowed. Lexicographically orienting conflicting triples
gives each forbidden pair a single edge.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourOption (m : ℕ) :=
  {v : Fin m × Fin m × Fin m // v.2.1 ≠ v.2.2 ∧ ((v.1 : ℕ) = 0 → (v.2.1 : ℕ) = 0)}

namespace TourOption

variable {m : ℕ}
abbrev pos (a : TourOption m) := a.val.1
abbrev src (a : TourOption m) := a.val.2.1
abbrev dst (a : TourOption m) := a.val.2.2

@[ext] theorem ext {a b : TourOption m} (hp : pos a = pos b) (hs : src a = src b)
    (hd : dst a = dst b) : a = b := Subtype.ext (Prod.ext hp (Prod.ext hs hd))

def conflict (a b : TourOption m) : Prop :=
  a ≠ b ∧ (pos a = pos b ∨ src a = src b ∨
    (finRotate m (pos a) = pos b ∧ dst a ≠ src b) ∨
    (finRotate m (pos b) = pos a ∧ dst b ≠ src a))

theorem conflict_symm {a b : TourOption m} (hc : conflict a b) : conflict b a := by
  unfold conflict at *
  grind

/-- The lexicographic index of a position, tail, and head. -/
def code (a : TourOption m) : Fin (m * (m * m)) :=
  finProdFinEquiv (pos a, finProdFinEquiv (src a, dst a))

theorem code_injective : Function.Injective (code : TourOption m → _) := by
  intro a b h
  have he := finProdFinEquiv.injective h
  have hsd := finProdFinEquiv.injective (Prod.mk.inj he).2
  exact TourOption.ext (Prod.mk.inj he).1 (Prod.mk.inj hsd).1 (Prod.mk.inj hsd).2

abbrev Edge (m : ℕ) := {e : TourOption m × TourOption m //
  code e.1 < code e.2 ∧ conflict e.1 e.2}

abbrev left (e : Edge m) := e.val.1
abbrev right (e : Edge m) := e.val.2

theorem independent_iff (x : TourOption m → Bool) :
    independent left right x ↔
      ∀ a b, x a = true → x b = true → ¬ conflict a b := by
  constructor
  · intro hi a b ha hb hc
    have hne := code_injective.ne hc.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact hi ⟨(a,b), h, hc⟩ ha hb
    · exact hi ⟨(b,a), h, conflict_symm hc⟩ hb ha
  · intro h e ha hb
    exact h _ _ ha hb e.property.2

end TourOption

variable {m : ℕ} [NeZero m]

/-- Rooted tours list their successive vertices, beginning at zero. -/
abbrev RootedTour (m : ℕ) [NeZero m] := {π : Equiv.Perm (Fin m) // π 0 = 0}

omit [NeZero m] in
private theorem next_ne (hm : 2 ≤ m) (t : Fin m) : finRotate m t ≠ t :=
  Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ t)

open TourOption

/-- The arc at a position in a rooted enumeration. -/
def tourArc (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) : TourOption m :=
  ⟨(t, π.val t, π.val (finRotate m t)), π.val.injective.ne (Ne.symm (next_ne hm t)),
    fun ht => by have ht' : t = 0 := Fin.ext ht; simp [ht', π.property]⟩

def tourBits (π : RootedTour m) (a : TourOption m) : Bool :=
  decide (src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)))

private theorem bits_on_iff (π : RootedTour m) (a : TourOption m) :
    tourBits π a = true ↔ src a = π.val (pos a) ∧ dst a = π.val (finRotate m (pos a)) := by
  simp [tourBits]

private theorem bits_at (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    tourBits π (tourArc hm π t) = true := (bits_on_iff ..).2 ⟨rfl, rfl⟩

private theorem bits_injective (hm : 2 ≤ m) :
    Function.Injective (tourBits : RootedTour m → TourOption m → Bool) := by
  intro π ρ h
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hbit := bits_at hm π t
  rw [h] at hbit
  exact ((bits_on_iff ..).1 hbit).1

def coveringOptions (x : TourOption m → Bool) : Prop :=
  ∀ t, ∃ a, pos a = t ∧ x a = true

private theorem bits_valid (hm : 2 ≤ m) (π : RootedTour m) :
    independent left right (tourBits π) ∧ coveringOptions (tourBits π) := by
  refine ⟨(independent_iff _).2 ?_, fun t => ⟨tourArc hm π t, rfl, bits_at hm π t⟩⟩
  intro a b ha hb hconf
  obtain ⟨has,had⟩ := (bits_on_iff ..).1 ha
  obtain ⟨hbs,hbd⟩ := (bits_on_iff ..).1 hb
  have heq (hp : pos a = pos b) : a = b := TourOption.ext hp (by rw [has,hbs,hp]) (by rw [had,hbd,hp])
  obtain ⟨hne, hc | hc | ⟨hp, he⟩ | ⟨hp, he⟩⟩ := hconf
  · exact hne (heq hc)
  · exact hne (heq (π.val.injective (has.symm.trans (hc.trans hbs))))
  · exact he (by rw [had,hbs,hp])
  · exact he (by rw [hbd,has,hp])

private theorem bits_surject_onto_valid (hm : 2 ≤ m) (x : TourOption m → Bool)
    (hi : independent left right x) (hc : coveringOptions x) :
    ∃ π : RootedTour m, tourBits π = x := by
  choose s hs hsx using hc
  have hconf := (independent_iff x).1 hi
  have huniq {t : Fin m} {a : TourOption m} (ht : pos a = t) (ha : x a = true) : a = s t := by
    by_contra hne
    exact hconf a (s t) ha (hsx t) ⟨hne, Or.inl (ht.trans (hs t).symm)⟩
  have hinj : Function.Injective (fun t => src (s t)) := by
    intro t u h
    by_contra hne
    have hsu : s t ≠ s u := fun he => hne ((hs t).symm.trans ((congrArg pos he).trans (hs u)))
    exact hconf (s t) (s u) (hsx t) (hsx u) ⟨hsu, Or.inr (Or.inl h)⟩
  let π := Equiv.ofBijective (fun t => src (s t)) ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hroot : π 0 = 0 := Fin.ext ((s 0).property.2 (by rw [show (s 0).val.1 = 0 from hs 0]; rfl))
  have hhead (t : Fin m) : dst (s t) = src (s (finRotate m t)) := by
    by_contra hbad
    have hne : s t ≠ s (finRotate m t) := fun he =>
      next_ne hm t ((hs _).symm.trans ((congrArg pos he.symm).trans (hs t)))
    exact hconf _ _ (hsx t) (hsx _) ⟨hne, Or.inr (Or.inr (Or.inl ⟨by rw [hs,hs],hbad⟩))⟩
  refine ⟨⟨π,hroot⟩, ?_⟩
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [bits_on_iff]
  constructor
  · rintro ⟨hs',hd'⟩
    have he := TourOption.ext (hs (pos a)).symm hs' (hd'.trans (hhead _).symm)
    exact he ▸ hsx (pos a)
  · intro ha
    have he := huniq (t := pos a) rfl ha
    exact ⟨congrArg src he, (congrArg dst he).trans (hhead _)⟩

/-- The occupied options contribute exactly the product of the tour's arc weights. -/
private theorem bits_weight {R : Type*} [CommMonoid R] (hm : 2 ≤ m) (π : RootedTour m)
    (w : Fin m → Fin m → R) :
    (∏ a : TourOption m, if tourBits π a then w (src a) (dst a) else 1) =
      ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.prod_of_injective (tourArc hm π)
  · exact fun _ _ he => congrArg pos he
  · intro a ha
    have hbits : tourBits π a ≠ true := by
      intro h
      obtain ⟨hs,hd⟩ := (bits_on_iff ..).1 h
      exact ha ⟨pos a, TourOption.ext rfl hs.symm hd.symm⟩
    simp [hbits]
  · intro t
    rw [bits_at hm π t]
    rfl

/-- Summing the independent choices that cover all positions gives the rooted
tour enumerator, with no factorial or characteristic-dependent multiplicity. -/
theorem sum_coveringOptions {R : Type*} [CommSemiring R] (hm : 2 ≤ m) (w : Fin m → Fin m → R) :
    (∑ x : TourOption m → Bool, if independent left right x ∧ coveringOptions x then
      ∏ a, (if x a then w (src a) (dst a) else 1) else 0) =
      ∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t)) := by
  symm
  apply Fintype.sum_of_injective tourBits (bits_injective hm)
  · intro x hx
    split_ifs with h
    · exact (hx (bits_surject_onto_valid hm x h.1 h.2)).elim
    · rfl
  · intro π
    rw [ite_eq_left (bits_valid hm π), bits_weight hm]

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/RootedHamiltonian.lean
section

/-! # Rooted lists and full-cycle successor permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev HamiltonianPerm (m : ℕ) := {p : Equiv.Perm (Fin m) // p.IsCycleOn Set.univ}

/-- The directed Hamiltonian-cycle polynomial in its successor-permutation convention. -/
def hamiltonianCyclePolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  ∑ p : HamiltonianPerm m, ∏ a : Fin m, MvPolynomial.X (a, p.val a)

variable {m : ℕ} [NeZero m]

private theorem rotate_pow_zero (t : Fin m) : (finRotate m ^ t.val) 0 = t := by
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate]
  simp [finCycle]

private def successorPerm (hm : 2 ≤ m) (π : RootedTour m) : HamiltonianPerm m := by
  let p := π.val * finRotate m * π.val⁻¹
  refine ⟨p, ?_⟩
  have hr : (finRotate m).IsCycleOn Set.univ := by
    have hs := (isCycle_finRotate_of_le hm).isCycleOn
    convert hs using 1
    ext a
    change True ↔ finRotate m a ≠ a
    exact iff_of_true trivial (Equiv.Perm.mem_support.mp ((support_finRotate_of_le hm).symm ▸ Finset.mem_univ a))
  simpa [p] using hr.conj (g := π.val)

private theorem successorPerm_apply (hm : 2 ≤ m) (π : RootedTour m) (t : Fin m) :
    (successorPerm hm π).val (π.val t) = π.val (finRotate m t) := by
  change (π.val * finRotate m * π.val⁻¹) (π.val t) = _
  simp [Equiv.Perm.mul_apply]

private theorem successorPerm_injective (hm : 2 ≤ m) : Function.Injective (successorPerm hm) := by
  intro π ρ he
  apply Subtype.ext
  apply Equiv.ext
  intro t
  have hav (τ : RootedTour m) : ((successorPerm hm τ).val ^ t.val) 0 = τ.val t := by
    change ((τ.val * finRotate m * τ.val⁻¹) ^ t.val) 0 = _
    have hzero : τ.val⁻¹ 0 = 0 := τ.val.injective (by simp [τ.property])
    rw [conj_pow, Equiv.Perm.mul_apply, hzero, Equiv.Perm.mul_apply, rotate_pow_zero]
  rw [← hav π, he, hav]

private theorem successorPerm_surjective (hm : 2 ≤ m) : Function.Surjective (successorPerm hm) := by
  intro p
  let orbit (t : Fin m) := (p.val ^ t.val) 0
  have hf : p.val.IsCycleOn (Finset.univ : Finset (Fin m)) := by simpa using p.property
  have hsur : Function.Surjective orbit := by
    intro a
    obtain ⟨n, hn, ha⟩ := hf.exists_pow_eq (Finset.mem_univ 0) (Finset.mem_univ a)
    exact ⟨⟨n, by simpa using hn⟩, ha⟩
  let e := Equiv.ofBijective orbit ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩
  let π : RootedTour m := ⟨e, by change (p.val ^ (0 : Fin m).val) 0 = 0; simp⟩
  refine ⟨π, Subtype.ext (Equiv.ext fun a => ?_)⟩
  obtain ⟨t, rfl⟩ := π.val.surjective a
  rw [successorPerm_apply]
  change (p.val ^ (finRotate m t).val) 0 = p.val ((p.val ^ t.val) 0)
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  apply (hf.pow_apply_eq_pow_apply (Finset.mem_univ 0)).mpr
  simpa [finRotate_apply, Fin.val_add, Fin.val_one, Nat.add_mod_mod] using Nat.mod_modEq (t.val + 1) m

theorem rootedTour_sum_eq_cycles {R : Type*} [CommMonoid R] [AddCommMonoid R] (hm : 2 ≤ m)
    (w : Fin m → Fin m → R) :
    (∑ π : RootedTour m, ∏ t, w (π.val t) (π.val (finRotate m t))) =
      ∑ p : HamiltonianPerm m, ∏ i, w i (p.val i) := by
  let e := Equiv.ofBijective (successorPerm hm) ⟨successorPerm_injective hm, successorPerm_surjective hm⟩
  rw [← e.sum_comp (fun p => ∏ i, w i (p.val i))]
  apply Finset.sum_congr rfl
  intro π _
  rw [← Equiv.prod_comp π.val (fun i => w i ((e π).val i))]
  apply Finset.prod_congr rfl
  intro t _
  exact congrArg (w (π.val t)) (successorPerm_apply hm π t).symm

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetGraph/IndependentSetTours.lean
section

/-! # The option-and-marker graph projects onto Hamiltonian cycle

This is the initial graph of the binary-witness construction. Its two
weights distinguish absence and presence. The signed marker cancellation
takes place integrally, before any field specialization.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph

open scoped Classical BigOperators
noncomputable section

abbrev TourVertex (m : ℕ) := TourOption m ⊕ Fin m
abbrev TourEdge (m : ℕ) := TourOption.Edge m ⊕ TourOption m

def tourLeft (m : ℕ) : TourEdge m → TourVertex m := markedLeft TourOption.left

def tourRight (m : ℕ) : TourEdge m → TourVertex m := markedRight TourOption.right TourOption.pos

theorem tour_no_loops (m : ℕ) (e : TourEdge m) : tourLeft m e ≠ tourRight m e := by
  cases e with
  | inl e => exact fun h => e.property.2.1 (Sum.inl.inj h)
  | inr a => exact Sum.inl_ne_inr

/-- Occupied options keep their edge variable. All other substitutions are
constants, with a minus sign on an occupied marker. -/
def tourProjection (R : Type*) [CommRing R] (m : ℕ) :
    TourVertex m × Bool → ProjectionAtom R (Fin m × Fin m) :=
  markedProjection (fun a => .inl (a.src, a.dst))

/-- The option-and-marker homogeneous independent-set polynomial
projects to the directed Hamiltonian-cycle polynomial. -/
theorem tour_projection (R : Type*) [CommRing R] {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    project (tourProjection R m) (polynomial R (tourLeft m) (tourRight m)) =
      hamiltonianCyclePolynomial R m := by
  rw [tourProjection, tourLeft, tourRight, project_markedPolynomial]
  refine Eq.trans ?_ ((sum_coveringOptions hm (fun a b => MvPolynomial.X (R := R) (a,b))).trans
    (rootedTour_sum_eq_cycles hm (fun a b => MvPolynomial.X (R := R) (a,b))))
  congr 1
  · ext x
    simp
  · funext x
    by_cases h : independent TourOption.left TourOption.right x ∧ coveringOptions x <;>
      simp_all [coveringOptions, atomPolynomial]


theorem tour_option_card_le (m : ℕ) : Fintype.card (TourOption m) ≤ m^3 := by
  have h := Fintype.card_le_of_injective (Subtype.val : TourOption m → _) Subtype.val_injective
  simpa [Fintype.card_prod, pow_succ, Nat.mul_assoc] using h

theorem tour_vertex_card_ge (m : ℕ) : m ≤ Fintype.card (TourVertex m) := by
  simp [TourVertex]

theorem tour_vertex_card_le (m : ℕ) : Fintype.card (TourVertex m) ≤ m^3 + m := by
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.add_le_add_right (tour_option_card_le m) _

theorem tour_edge_card_le (m : ℕ) : Fintype.card (TourEdge m) ≤ m^6 + m^3 := by
  have he := Fintype.card_le_of_injective (Subtype.val : TourOption.Edge m → _) Subtype.val_injective
  rw [Fintype.card_prod] at he
  rw [Fintype.card_sum]
  have h := tour_option_card_le m
  apply Nat.add_le_add _ h
  exact he.trans ((Nat.mul_le_mul h h).trans_eq (by ring))

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetPadding.lean
section

/-! # Padding a bipartite independent-set polynomial with isolated rows

Specializing the two variables of each new row to its empty- and occupied-state
weights, one and zero, recovers the polynomial on the original graph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

namespace IndependentSetGraph

/-- Successive variable-or-constant substitutions form one projection over the same semiring. -/
theorem project_comp {R σ τ υ : Type*} [CommSemiring R]
    (p : σ → ProjectionAtom R τ) (q : τ → ProjectionAtom R υ) (f : MvPolynomial σ R) :
    project q (project p f) = project (fun x => (p x).elim q Sum.inr) f := by
  unfold project
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  ext x
  cases h : p x <;> simp [atomPolynomial, h]

end IndependentSetGraph

namespace IndependentSetGrid

open IndependentSetGraph
open scoped Classical BigOperators

variable {m n : ℕ} {R : Type*} [CommSemiring R]

/-- Place all old rows first and add isolated rows at the end. -/
def padded (E : Fin m → Fin n → Prop) (t : ℕ) : Fin (m+t) → Fin n → Prop :=
  Fin.append E (fun _ _ => False)

/-- Force each isolated padding vertex to be unoccupied. -/
def paddingProjection (m n t : ℕ) : ((Fin (m+t) ⊕ Fin n) × Bool) →
    ProjectionAtom R ((Fin m ⊕ Fin n) × Bool)
  | (.inl i, b) => Fin.append (fun j => Sum.inl (.inl j, b))
      (fun _ => Sum.inr (if b then 0 else 1)) i
  | (.inr j, b) => Sum.inl (.inr j, b)

/-- Ignoring the extra bits gives exactly the original edge conditions. -/
theorem independent_padded_iff (E : Fin m → Fin n → Prop) (t : ℕ) (b : Bits (m+t) n) :
    Independent (padded E t) b ↔ Independent E (b.1 ∘ Fin.castAdd t, b.2) := by
  constructor
  · intro h i j hij
    exact h (i.castAdd t) j (by simpa [padded] using hij)
  · intro h i
    induction i using Fin.addCases with
    | left i => simpa [padded] using h i
    | right i => simp [padded]

private def extendBits (t : ℕ) (b : Bits m n) : Bits (m+t) n :=
  (Fin.append b.1 (fun _ => false), b.2)

/-- In the weighted sum, the new rows contribute a single all-false assignment. -/
theorem generatingSum_padded (E : Fin m → Fin n → Prop) (t : ℕ)
    (row : Fin m → Bool → R) (col : Fin n → Bool → R) :
    generatingSum (padded E t) (Fin.append row (fun _ b => if b then 0 else 1)) col =
      generatingSum E row col := by
  classical
  symm
  unfold generatingSum
  apply Fintype.sum_of_injective (extendBits t)
  · intro b b' h
    apply Prod.ext
    · funext i
      simpa [extendBits] using congrArg (fun z : Bits (m+t) n => z.1 (i.castAdd t)) h
    · exact congrArg (fun z : Bits (m+t) n => z.2) h
  · intro b hb
    have hbad : ∃ i : Fin t, b.1 (i.natAdd m) = true := by
      by_contra! h
      apply hb
      refine ⟨(b.1 ∘ Fin.castAdd t, b.2), Prod.ext ?_ rfl⟩
      funext i
      induction i using Fin.addCases with
      | left i => simp [extendBits]
      | right i => simpa [extendBits] using (Bool.eq_false_iff.mpr (h i)).symm
    obtain ⟨i, hi⟩ := hbad
    have hprod : (∏ j : Fin (m+t), (Fin.append row (fun _ b => if b then 0 else 1)) j (b.1 j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (i.natAdd m))
      simp [hi]
    simp [hprod]
  · intro b
    rw [independent_padded_iff, Fin.prod_univ_add]
    have hr : (extendBits t b).1 ∘ Fin.castAdd t = b.1 := by ext i; simp [extendBits]
    rw [hr]
    simp [extendBits]

/-- Projection from the padded polynomial to the original one, keeping both weights
of every original vertex. -/
theorem project_padded_polynomial (E : Fin m → Fin n → Prop) (t : ℕ) :
    project (paddingProjection (R := R) m n t) (polynomial (padded E t)) = polynomial E := by
  classical
  unfold project polynomial
  simp only [generatingSum, map_sum, apply_ite, map_prod, map_mul, map_zero, MvPolynomial.aeval_X]
  convert! generatingSum_padded E t (fun i b => MvPolynomial.X (R := R) (Sum.inl i, b))
    (fun j b => MvPolynomial.X (Sum.inr j, b)) using 1
  unfold generatingSum
  apply Finset.sum_congr rfl
  intro b _
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  induction i using Fin.addCases with
  | left i => simp [paddingProjection, atomPolynomial]
  | right i => cases b.1 (i.natAdd m) <;> simp [paddingProjection, atomPolynomial]

/-- Every term of the grid polynomial contains one variable per row and column. -/
theorem polynomial_isHomogeneous (E : Fin m → Fin n → Prop) :
    (polynomial (R := R) E).IsHomogeneous (m+n) := by
  unfold polynomial generatingSum
  apply MvPolynomial.IsHomogeneous.sum
  intro b _
  split
  · apply MvPolynomial.IsHomogeneous.mul
    · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : Fin m => 1)
        (fun i _ => MvPolynomial.isHomogeneous_X (R := R) (Sum.inl i, b.1 i))
    · simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ : Fin n => 1)
        (fun j _ => MvPolynomial.isHomogeneous_X (R := R) (Sum.inr j, b.2 j))
  · exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Setting all occupied weights to zero and unoccupied weights to one leaves
only the empty independent set. -/
theorem polynomial_eval_empty (E : Fin m → Fin n → Prop) :
    MvPolynomial.eval (fun x : (Fin m ⊕ Fin n) × Bool => if x.2 then (0 : R) else 1)
      (polynomial E) = 1 := by
  classical
  let empty : Bits m n := (fun _ => false, fun _ => false)
  have hempty : Independent E empty := by simp [Independent, empty]
  unfold polynomial generatingSum
  simp only [map_sum, apply_ite, map_mul, map_prod, MvPolynomial.eval_X, map_zero]
  rw [Finset.sum_eq_single empty]
  · simp [hempty, empty]
  · intro b _ hne
    by_cases hr : ∀ i, b.1 i = false
    · have hc : ∃ j, b.2 j = true := by
        by_contra! h
        exact hne (Prod.ext (funext hr) (funext fun j => Bool.eq_false_iff.mpr (h j)))
      obtain ⟨j, hj⟩ := hc
      have hz : (∏ k, (if b.2 k then (0 : R) else 1)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp [hj]
      simp [hz]
    · obtain ⟨i, hi⟩ := not_forall.mp hr
      have hz : (∏ k, (if b.1 k then (0 : R) else 1)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [Bool.eq_true_of_not_eq_false hi]
      simp [hz]
  · simp

/-- The grid polynomial over a nontrivial coefficient semiring has total degree
equal to the number of vertices, including any isolated rows. -/
theorem polynomial_totalDegree [Nontrivial R] (E : Fin m → Fin n → Prop) :
    (polynomial (R := R) E).totalDegree = m+n := by
  apply (polynomial_isHomogeneous E).totalDegree
  intro hz
  simpa [hz] using (polynomial_eval_empty (R := R) E)

end IndependentSetGrid
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
