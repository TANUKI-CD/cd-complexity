-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.StudentQuotient
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import OAI.LinearAlgebra.SpectralBooks.StudentHeight
import OAI.LinearAlgebra.SpectralBooks.StudentThreshold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat

-- OAI/LinearAlgebra/SpectralBooks/StudentLaw.lean
section

/-! # Convergence of Student upper tails to the Gaussian upper tail

The denominator of the coupled Student quotient converges almost surely to one
by the strong law for squared normal coordinates. The standard normal law has
no atoms, so its upper tails are limits even when the thresholds vary.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

section

/-- Student laws converge weakly to the standard normal law. -/
theorem studentVariate_tendstoInDistribution :
    TendstoInDistribution studentVariate atTop id (fun _ ↦ gaussianSequence)
      (gaussianReal 0 1) := by
  have h := tendstoInDistribution_of_ae_tendsto (fun d ↦ (measurable_studentVariate d).aemeasurable)
    (measurable_pi_apply 0).aemeasurable studentVariate_tendsto
  refine ⟨h.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hμ : (⟨gaussianSequence.map (fun x ↦ x 0), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map id, inferInstance⟩ := by
    ext1
    simpa using gaussianSequence_map_zero
  rw [← hμ]
  exact h.tendsto

/-- Student upper tails converge at moving thresholds to the standard normal upper tail. -/
theorem studentTail_tendsto {s : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun d ↦ studentTail d (s d)) atTop (𝓝 ((gaussianReal 0 1).real (Ioi a))) := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1))]
  apply (studentVariate_tail_tendsto hs).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  exact studentVariate_tail_eq hd (s d)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Dimension.lean
section

/-! # From unbounded flat dimensions to the Gaussian rectangular test -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

section

/-- The finite-dimensional sum of Student upper tails in the higher-flat theorem.
The variable `d` counts degrees of freedom. -/
def StudentBound (d : ℕ) (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < m i),
    studentTail d (Real.sqrt ((d : ℝ) * ((L / m i) ^ (2 / ((d : ℝ) - 1)) - 1))) ≤ 1

/-- If the Student tests hold in arbitrarily large dimensions, the Gaussian
test holds. No common probability space for the different dimensions is required. -/
theorem gaussianBound_of_frequently_studentBound {m : Fin 3 → ℝ} {L : ℝ}
    (hmL : ∀ i, m i ≤ L) (h : ∃ᶠ d : ℕ in atTop, StudentBound d m L) :
    GaussianBound m L := by
  let s := Finset.univ.filter (fun i => 0 < m i)
  have hlim := tendsto_finsetSum s fun i hi =>
    studentTail_tendsto (tendsto_studentThreshold ((Finset.mem_filter.mp hi).2) (hmL i))
  exact le_of_tendsto_of_frequently hlim h

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortNetwork.lean
section

/-!
# Scalar contraction and decorations of a network

Each oriented edge has a tail port and a head port. Loops still have two
ports, and distinct edges may have the same endpoints. The local coordinate
at a vertex is one index for each incident port. The transformation below
implements the sum over vertex decorations by adding the two endpoint
decorations to the index of every wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

/-- A network with distinguishable wires and two ports per wire. -/
structure PortGraph (V E : Type*) where
  tail : E → V
  head : E → V

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

/-- Incoming and outgoing ports are distinguished even for a loop. -/
def vertex (e : E) : Bool → V
  | false => G.tail e
  | true => G.head e

/-- The ports belonging to one vertex. -/
abbrev Port (v : V) := {p : E × Bool // G.vertex p.1 p.2 = v}

/-- Read the entries on all ports of a vertex from a global wire assignment. -/
def atVertex {A : E → Type*} (a : (e : E) → A e) (v : V) (p : G.Port v) : A p.1.1 := a p.1.1

variable {K : Type*} [CommSemiring K] [Fintype V] [Fintype E]

/-- Multiply local entries and sum over all shared wire indices. -/
def contraction {A : E → Type*} [∀ e, Fintype (A e)]
    (U : (v : V) → ((p : G.Port v) → A p.1.1) → K) : K :=
  ∑ a, ∏ v, U v (G.atVertex a v)

variable (D : Type*) [Fintype D]

/-- The index of a decorated wire contains the old tensor index and the
decorations of its two ends, in tail-to-head order. -/
abbrev DecoratedIndex (A : E → Type*) (e : E) := A e × D × D

private def ownDecoration (p : Bool) (pair : D × D) : D := if p then pair.2 else pair.1

/-- A transformed table accepts one decoration consistent with the record
on every port. The tail of each edge checks its two endpoint decorations.
The original table may already include any vertex tests. -/
def decoratedTable {A : E → Type*}
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) (v : V)
    (a : (p : G.Port v) → DecoratedIndex D A p.1.1) : K :=
  ∑ d : D, if (∀ p : G.Port v, ownDecoration D p.1.2 (a p).2 = d) ∧
      (∀ p : G.Port v, p.1.2 = false → valid p.1.1 (a p).2.1 (a p).2.2)
    then U v d (fun p => (a p).1) else 0

private theorem decorated_product {A : E → Type*}
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) (a : (e : E) → DecoratedIndex D A e) :
    (∏ v, G.decoratedTable D U valid v (G.atVertex a v)) =
      ∑ d : V → D, if (∀ e, (a e).2 = (d (G.tail e), d (G.head e))) ∧
        (∀ e, valid e (d (G.tail e)) (d (G.head e))) then
          ∏ v, U v (d v) (G.atVertex (fun e => (a e).1) v) else 0 := by
  rw [show (∏ v, G.decoratedTable D U valid v (G.atVertex a v)) = _ from Fintype.prod_sum _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  apply propext
  constructor
  · intro h
    have header (e : E) : (a e).2 = (d (G.tail e), d (G.head e)) :=
      Prod.ext ((h (G.tail e)).1 ⟨(e,false), rfl⟩) ((h (G.head e)).1 ⟨(e,true), rfl⟩)
    refine ⟨header, fun e => ?_⟩
    have hh := (h (G.tail e)).2 ⟨(e,false), rfl⟩ rfl
    change valid e (a e).2.1 (a e).2.2 at hh
    simpa only [header] using hh
  · rintro ⟨hh, hv⟩ v
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, b⟩, rfl⟩
      cases b <;> simp [atVertex, ownDecoration, hh, vertex]
    · rintro ⟨⟨e,b⟩, _⟩ (rfl : b = false)
      simpa [atVertex, hh] using hv e

/-- Packing both endpoint decorations onto every wire implements exactly the
sum over legal decorations, over every commutative semiring. An isolated
vertex contributes its sum over permitted local decorations. -/
theorem contraction_decoratedTable {A : E → Type*} [∀ e, Fintype (A e)]
    (U : (v : V) → D → ((p : G.Port v) → A p.1.1) → K)
    (valid : E → D → D → Prop) :
    G.contraction (G.decoratedTable D U valid) =
      ∑ d : V → D, if ∀ e, valid e (d (G.tail e)) (d (G.head e)) then
        G.contraction (fun v => U v (d v)) else 0 := by
  unfold contraction
  simp_rw [G.decorated_product D U valid]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hv : ∀ e, valid e (d (G.tail e)) (d (G.head e))
  · simp only [hv, implies_true, and_true, ite_true]
    let enc (a : (e : E) → A e) (e : E) : DecoratedIndex D A e :=
      (a e, d (G.tail e), d (G.head e))
    symm
    apply Fintype.sum_of_injective enc
    · exact Function.LeftInverse.injective (g := fun z e => (z e).1) (fun _ => rfl)
    · intro a ha
      apply ite_eq_right
      intro h
      apply ha
      refine ⟨fun e => (a e).1, funext fun e => ?_⟩
      exact Prod.ext rfl (h e).symm
    · intro a
      simp [enc]
  · simp [hv]

end PortGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarPortViews.lean
section

/-! # Local certificates for bounded-radius port views

The four slots at each visit are indexed by departure port number. Each occupied
slot gives the arrival port at the other end of that same wire and the view from
there. Padding unoccupied slots with `none` gives one encoding even for a vertex
of degree zero. The alphabet `A` carries the base fields and the vertex type.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E)

/-- Port numbers, with the four possible port positions indexed from zero. -/
abbrev FourPortNumbering := (v : V) → G.Port v ↪ Fin 4

/-- Degree at most four provides the slots needed by the certificate. -/
theorem exists_fourPortNumbering [∀ v, Fintype (G.Port v)]
    (h : ∀ v, Fintype.card (G.Port v) ≤ 4) : Nonempty G.FourPortNumbering := by
  classical
  exact ⟨fun v => (Function.Embedding.nonempty_of_card_le (β := Fin 4) (by simpa using h v)).some⟩

/-- The paired port on the same wire, retaining its new incoming/outgoing side. -/
def pairedPort {v : V} (p : G.Port v) : G.Port (G.vertex p.1.1 (!p.1.2)) :=
  ⟨(p.1.1, !p.1.2), rfl⟩

/-- The neighbor and its arrival port as seen from a numbered departure slot. -/
noncomputable def portStep (num : G.FourPortNumbering) (v : V) (i : Fin 4) : Option (V × Fin 4) := by
  classical
  exact if h : ∃ p : G.Port v, num v p = i then
    let p := h.choose
    some (G.vertex p.1.1 (!p.1.2), num _ (G.pairedPort p)) else none

@[simp] theorem portStep_port (num : G.FourPortNumbering) {v : V} (p : G.Port v) :
    G.portStep num v (num v p) = some (G.vertex p.1.1 (!p.1.2), num _ (G.pairedPort p)) := by
  classical
  have h : ∃ q : G.Port v, num v q = num v p := ⟨p, rfl⟩
  unfold portStep
  rw [dite_eq_left h]
  exact congrArg (fun q : G.Port v => some (G.vertex q.1.1 (!q.1.2), num _ (G.pairedPort q)))
    ((num v).injective h.choose_spec)

@[simp] theorem portStep_missing (num : G.FourPortNumbering) (v : V) (i : Fin 4)
    (h : ¬∃ p : G.Port v, num v p = i) : G.portStep num v i = none := by
  classical
  simp [portStep, h]

universe u

/-- The tree of walks of length at most `r`, including a slot for every possible
one-port continuation, including immediate reversal of the previous step. -/
def PortView (A : Type u) : ℕ → Type u
  | 0 => A
  | r + 1 => A × (Fin 4 → Option (Fin 4 × PortView A r))

namespace PortView

variable {A : Type u}

/-- Remove the final layer of a view, retaining all earlier arrival ports. -/
def truncate : (r : ℕ) → PortView A (r + 1) → PortView A r
  | 0, z => z.1
  | r + 1, z => (z.1, fun i => (z.2 i).map (fun a => (a.1, truncate r a.2)))

variable {G} (num : G.FourPortNumbering) (base : V → A)

/-- The genuine records, obtained by traversing the actual paired ports. -/
noncomputable def actual : (r : ℕ) → V → PortView A r
  | 0, v => base v
  | r + 1, v => (base v, fun i => (G.portStep num v i).map (fun a => (a.2, actual r a.1)))

/-- The vertex checks its own base data and its unused slots. Each departure
port checks the arrival at its partner and compares the suffix to the partner's
record truncated by one level. All comparisons involve just one vertex or wire. -/
def LocalTests : (r : ℕ) → (V → PortView A r) → Prop
  | 0, z => ∀ v, z v = base v
  | r + 1, z => ∀ v, (z v).1 = base v ∧ ∀ i, (z v).2 i =
      (G.portStep num v i).map (fun a => (a.2, truncate r (z a.1)))

/-- The vertex predicate reads just the root entry and slots not occupied by a port. -/
def VertexTest (v : V) : (r : ℕ) → PortView A r → Prop
  | 0, z => z = base v
  | _ + 1, z => z.1 = base v ∧ ∀ i, (¬∃ p : G.Port v, num v p = i) → z.2 i = none

/-- The endpoint predicate reads the two records on one wire, checking arrival
and the suffix in the direction of the chosen departure port. -/
def PortTest {v : V} (p : G.Port v) : (r : ℕ) → PortView A r → PortView A r → Prop
  | 0, _, _ => True
  | r + 1, z, w => z.2 (num v p) = some (num _ (G.pairedPort p), truncate r w)

/-- Both endpoint tests apply to a loop as well as to an ordinary wire. -/
def EdgeTest (e : E) (r : ℕ) (z w : PortView A r) : Prop :=
  PortTest num (v := G.tail e) ⟨(e, false), rfl⟩ r z w ∧
  PortTest num (v := G.head e) ⟨(e, true), rfl⟩ r w z

/-- The view test factors into a predicate at each vertex and a predicate on
pairs of records at the endpoints of each oriented edge. -/
theorem localTests_iff_vertex_edge (r : ℕ) (z : V → PortView A r) :
    LocalTests num base r z ↔ (∀ v, VertexTest num base v r (z v)) ∧
      ∀ e, EdgeTest num e r (z (G.tail e)) (z (G.head e)) := by
  cases r with
  | zero => exact ⟨fun h => ⟨h, fun _ => ⟨trivial, trivial⟩⟩, fun h => h.1⟩
  | succ r =>
    constructor
    · intro h
      have hp {v : V} (p : G.Port v) : PortTest num p (r + 1) (z v) (z (G.vertex p.1.1 (!p.1.2))) := by
        simpa only [PortTest, portStep_port, Option.map_some] using (h v).2 (num v p)
      exact ⟨fun v => ⟨(h v).1, fun i hi => by rw [(h v).2, portStep_missing _ _ _ _ hi]; rfl⟩,
        fun e => ⟨hp (v := G.tail e) ⟨(e, false), rfl⟩, hp (v := G.head e) ⟨(e, true), rfl⟩⟩⟩
    · rintro ⟨hv, he⟩ v
      refine ⟨(hv v).1, fun i => ?_⟩
      by_cases h : ∃ p : G.Port v, num v p = i
      · obtain ⟨⟨⟨e, b⟩, rfl⟩, rfl⟩ := h
        rw [portStep_port, Option.map_some]
        cases b with
        | false => exact (he e).1
        | true => exact (he e).2
      · rw [portStep_missing _ _ _ _ h]
        exact (hv v).2 i h

private theorem truncate_actual (r : ℕ) (v : V) :
    truncate r (actual num base (r + 1) v) = actual num base r v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    apply Prod.ext
    · rfl
    · funext i
      change (((G.portStep num v i).map (fun a => (a.2, actual num base (r + 1) a.1))).map _) = _
      cases h : G.portStep num v i with
      | none => change _ = (G.portStep num v i).map _; rw [h]; rfl
      | some a =>
        change some (a.2, truncate r (actual num base (r + 1) a.1)) = (G.portStep num v i).map _
        rw [h, ih]
        rfl

theorem actual_valid (r : ℕ) : LocalTests num base r (actual num base r) := by
  cases r with
  | zero => exact fun _ => rfl
  | succ r =>
    intro v
    refine ⟨rfl, fun i => ?_⟩
    change (G.portStep num v i).map _ = (G.portStep num v i).map _
    simp only [truncate_actual]

private theorem truncate_valid {r : ℕ} {z : V → PortView A (r + 1)}
    (hz : LocalTests num base (r + 1) z) : LocalTests num base r (fun v => truncate r (z v)) := by
  cases r with
  | zero => exact fun v => (hz v).1
  | succ r =>
    intro v
    refine ⟨(hz v).1, fun i => ?_⟩
    change ((z v).2 i).map _ = _
    rw [(hz v).2]
    cases G.portStep num v i <;> rfl

/-- A global family of locally consistent records is precisely the genuine view
at every vertex, including for loops, parallel wires and isolated vertices. -/
theorem localTests_iff {r : ℕ} (z : V → PortView A r) :
    LocalTests num base r z ↔ z = actual num base r := by
  refine ⟨fun hz => ?_, fun he => he ▸ actual_valid num base r⟩
  induction r with
  | zero => exact funext hz
  | succ r ih =>
    have h := ih (fun v => truncate r (z v)) (truncate_valid num base hz)
    funext v
    apply Prod.ext (hz v).1
    funext i
    have hh (w : V) : truncate r (z w) = actual num base r w := congrFun h w
    change (z v).2 i = (G.portStep num v i).map (fun a => (a.2, actual num base r a.1))
    simpa only [hh] using (hz v).2 i

/-- There is exactly one view assignment passing the vertex and edge tests. -/
theorem existsUnique_localTests (r : ℕ) : ∃! z, LocalTests num base r z :=
  ⟨actual num base r, actual_valid num base r, fun z hz => (localTests_iff num base z).mp hz⟩

/-- The view alphabet is finite at every fixed radius. -/
noncomputable instance instFintype [Fintype A] (r : ℕ) : Fintype (PortView A r) := by
  classical
  induction r with
  | zero => exact ‹Fintype A›
  | succ r ih =>
    letI := ih
    exact inferInstanceAs (Fintype (A × (Fin 4 → Option (Fin 4 × PortView A r))))

private theorem card_succ [Fintype A] (r : ℕ) :
    Fintype.card (PortView A (r + 1)) = Fintype.card A * (4 * Fintype.card (PortView A r) + 1) ^ 4 := by
  change Fintype.card (A × (Fin 4 → Option (Fin 4 × PortView A r))) = _
  simp

/-- A polynomial bound on the base alphabet gives a polynomial bound on the
entire bounded-radius view alphabet, uniformly in the graph. -/
theorem card_le_pow [Fintype A] (r : ℕ) {d N : ℕ} (hN : 0 < N)
    (hA : Fintype.card A ≤ (2 * N) ^ d) :
    Fintype.card (PortView A r) ≤ (2 * N) ^ ((d + 12) * 5 ^ r) := by
  have htwo : 2 ≤ 2 * N := by omega
  have hone : 1 ≤ 2 * N := by omega
  induction r with
  | zero =>
    change Fintype.card A ≤ _
    exact hA.trans (pow_le_pow_right' hone (by simp))
  | succ r ih =>
    let m := (d + 12) * 5 ^ r
    have hm : d + 12 ≤ m := by
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have hslot : 4 * Fintype.card (PortView A r) + 1 ≤ (2 * N) ^ (m + 3) := by
      have hpos : 0 < (2 * N) ^ m := pow_pos (by omega) _
      calc
        _ ≤ (2 * N) ^ m * 5 := by change Fintype.card (PortView A r) ≤ (2 * N) ^ m at ih; omega
        _ ≤ (2 * N) ^ m * (2 * N) ^ 3 := by
          apply Nat.mul_le_mul_left
          exact (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left htwo 3)
        _ = _ := (pow_add ..).symm
    rw [card_succ]
    calc
      _ ≤ (2 * N) ^ d * ((2 * N) ^ (m + 3)) ^ 4 := Nat.mul_le_mul hA (Nat.pow_le_pow_left hslot 4)
      _ = (2 * N) ^ (d + (m + 3) * 4) := by rw [pow_add (2 * N) d _, pow_mul (2 * N) (m + 3) 4]
      _ ≤ _ := by
        apply pow_le_pow_right' hone
        rw [pow_succ, ← Nat.mul_assoc]
        change d + (m + 3) * 4 ≤ m * 5
        omega

/-- Each possible view has a distinct bit encoding of length at most a fixed
multiple of `⌈log₂(2N)⌉`. In the patch certificate the radius is `2K + 2`. -/
theorem exists_bitEncoding [Fintype A] (r : ℕ) {d N : ℕ} (hN : 0 < N)
    (hA : Fintype.card A ≤ (2 * N) ^ d) :
    Nonempty (PortView A r ↪ (Fin (((d + 12) * 5 ^ r) * Nat.clog 2 (2 * N)) → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm, pow_mul]
  exact (card_le_pow r hN hA).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end PortView
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PortPinning.lean
section

/-!
# Pinning a connected rooted port graph by local names

If the vertex and edge names form a local bijection onto a connected graph,
every name has the same fiber size. Having exactly one preimage of the root
forces a global isomorphism. Distinct port numbers at a vertex make this
root-preserving naming unique, including edge names in a multigraph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E W D : Type*} {G : PortGraph V E} {H : PortGraph W D}

/-- One can move across a wire in either direction. -/
def Adj (G : PortGraph V E) (x y : V) : Prop :=
  ∃ e : E, ∃ b : Bool, G.vertex e b = x ∧ G.vertex e (!b) = y

/-- All vertices are reachable from the distinguished root. -/
def ConnectedFrom (G : PortGraph V E) (root : V) : Prop :=
  ∀ v, Relation.ReflTransGen G.Adj root v

/-- A consistent naming is a local bijection on incident ports, preserving
incoming and outgoing directions. -/
structure Covering (G : PortGraph V E) (H : PortGraph W D) where
  vertexName : V → W
  edgeName : E → D
  incidence : ∀ e b, vertexName (G.vertex e b) = H.vertex (edgeName e) b
  lift : ∀ (d : D) (b : Bool) (v : V), vertexName v = H.vertex d b →
    ∃! e : E, G.vertex e b = v ∧ edgeName e = d

namespace Covering

private theorem unique_next (f : Covering G H) {x y : W}
    (hx : ∃! v, f.vertexName v = x) (hxy : H.Adj x y) : ∃! v, f.vertexName v = y := by
  obtain ⟨d,b,rfl,rfl⟩ := hxy
  obtain ⟨v,hv,hu⟩ := hx
  obtain ⟨e,he,heu⟩ := f.lift d b v hv
  refine ⟨G.vertex e (!b), (f.incidence _ _).trans (by rw [he.2]), ?_⟩
  intro u huf
  obtain ⟨e',he',_⟩ := f.lift d (!b) u huf
  have htail : G.vertex e' b = v := hu _ ((f.incidence _ _).trans (by rw [he'.2]))
  have ee : e' = e := heu _ ⟨htail, he'.2⟩
  exact he'.1.symm.trans (congrArg (fun t => G.vertex t (!b)) ee)

/-- With a single root preimage the fiber of each other vertex is a singleton. -/
theorem unique_vertex (f : Covering G H) {r : W} (connected : H.ConnectedFrom r)
    (root : ∃! v, f.vertexName v = r) (x : W) : ∃! v, f.vertexName v = x := by
  induction connected x with
  | refl => exact root
  | tail _ hxy ih => exact unique_next f ih hxy

/-- The local tests uniquely identify both endpoints and wires of the pinned graph. -/
theorem bijective_names (f : Covering G H) {r : W} (connected : H.ConnectedFrom r)
    (root : ∃! v, f.vertexName v = r) :
    Function.Bijective f.vertexName ∧ Function.Bijective f.edgeName := by
  have verts := f.unique_vertex connected root
  have edges (d : D) : ∃! e, f.edgeName e = d := by
    obtain ⟨v,hv,hu⟩ := verts (H.tail d)
    obtain ⟨e,he,heu⟩ := f.lift d false v hv
    refine ⟨e, he.2, fun e' he' => heu _ ⟨hu _ ((f.incidence _ false).trans (by rw [he']; rfl)), he'⟩⟩
  exact ⟨(Function.bijective_iff_existsUnique _).mpr verts, (Function.bijective_iff_existsUnique _).mpr edges⟩

/-- Number the two kinds of ports at each vertex. Two consistent namings
agree at the root, and each port then determines the unique next edge and
vertex name. -/
theorem names_unique (f g : Covering G H) (label : D → Bool → ℕ)
    (local_inj : ∀ e d b, H.vertex e b = H.vertex d b → label e b = label d b → e = d)
    (sameLabels : ∀ e b, label (f.edgeName e) b = label (g.edgeName e) b)
    {r : V} (connected : G.ConnectedFrom r) (root : f.vertexName r = g.vertexName r) :
    f.vertexName = g.vertexName ∧ f.edgeName = g.edgeName := by
  have atEdge (e : E) (b : Bool) (h : f.vertexName (G.vertex e b) = g.vertexName (G.vertex e b)) :
      f.edgeName e = g.edgeName e :=
    local_inj _ _ _ ((f.incidence _ _).symm.trans (h.trans (g.incidence _ _))) (sameLabels _ _)
  have v (x : V) : f.vertexName x = g.vertexName x := by
    induction connected x with
    | refl => exact root
    | tail _ hxy ih =>
      obtain ⟨e,b,rfl,rfl⟩ := hxy
      rw [f.incidence, g.incidence, atEdge e b ih]
  exact ⟨funext v, funext fun e => atEdge e false (v _)⟩

end Covering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PortTreeCover.lean
section

/-! # Recognition of a replacement tree from its local port roles

Orienting each tree edge toward a root gives one parent edge for every other
vertex. A local covering lifts this edge uniquely. Following lifted parent
edges to their root assigns a root preimage to each vertex of the cover.
Both ends of an edge have the same assigned root, so the assignment is
constant on each connected component.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

variable {V E W D : Type*} {G : PortGraph V E} {H : PortGraph W D} {r : W}

/-- Rooted description of an internally wired tree with arbitrary original
edge orientations. The edge at each nonroot vertex joins it to a vertex of
smaller depth, and these parent edges exhaust the internal wires exactly once. -/
structure RootedTreeData (H : PortGraph W D) (r : W) where
  edge : {w : W // w ≠ r} ≃ D
  side : {w : W // w ≠ r} → Bool
  at_child : ∀ w, H.vertex (edge w) (side w) = w.val
  depth : W → ℕ
  toward_root : ∀ w, depth (H.vertex (edge w) (!(side w))) < depth w.val

namespace RootedTreeData

/-- A parent-edge descent connects the root to every role of the tree. -/
theorem connected (T : RootedTreeData H r) : H.ConnectedFrom r := by
  intro w
  induction w using (measure T.depth).wf.induction with
  | h w ih =>
    by_cases hw : w = r
    · subst w
      exact .refl
    let s : {w : W // w ≠ r} := ⟨w, hw⟩
    refine (ih _ (T.toward_root s)).tail ⟨T.edge s, !(T.side s), rfl, ?_⟩
    simpa only [Bool.not_not] using T.at_child s

end RootedTreeData

/-- Vertices in the component containing a given internal tree vertex. -/
abbrev ComponentVertex (G : PortGraph V E) (v₀ : V) :=
  {v : V // Relation.ReflTransGen G.Adj v₀ v}

/-- A wire lies in the component exactly when its tail does. -/
abbrev ComponentEdge (G : PortGraph V E) (v₀ : V) :=
  {e : E // Relation.ReflTransGen G.Adj v₀ (G.tail e)}

private theorem component_tail_iff {v₀ : V} (e : E) (b : Bool) :
    Relation.ReflTransGen G.Adj v₀ (G.tail e) ↔ Relation.ReflTransGen G.Adj v₀ (G.vertex e b) := by
  cases b
  · exact Iff.rfl
  · exact ⟨fun h => h.tail ⟨e, false, rfl, rfl⟩, fun h => h.tail ⟨e, true, rfl, rfl⟩⟩

/-- The port graph of one connected component, retaining both endpoint directions. -/
def component (G : PortGraph V E) (v₀ : V) : PortGraph (G.ComponentVertex v₀) (G.ComponentEdge v₀) where
  tail e := ⟨G.tail e.val, e.property⟩
  head e := ⟨G.head e.val, (component_tail_iff e.val true).mp e.property⟩

@[simp] theorem component_vertex_val {v₀ : V} (e : G.ComponentEdge v₀) (b : Bool) :
    ((G.component v₀).vertex e b).val = G.vertex e.val b := by cases b <;> rfl

/-- Any lifted walk from the chosen vertex stays in its internal component. -/
theorem component_connected (G : PortGraph V E) (v₀ : V) :
    (G.component v₀).ConnectedFrom ⟨v₀, .refl⟩ := by
  rintro ⟨x, hx⟩
  induction hx with
  | refl => exact .refl
  | tail h hstep ih =>
    obtain ⟨e, b, h₁, h₂⟩ := hstep
    let e' : G.ComponentEdge v₀ := ⟨e, (component_tail_iff e b).mpr (h₁.symm ▸ h)⟩
    exact ih.tail ⟨e', b, Subtype.ext ((component_vertex_val _ _).trans h₁),
      Subtype.ext ((component_vertex_val _ _).trans h₂)⟩

namespace Covering

noncomputable section
open scoped Classical

variable (f : Covering G H) (T : RootedTreeData H r)

private def upEdge (v : V) (h : f.vertexName v ≠ r) : E :=
  let s := (⟨f.vertexName v, h⟩ : {w : W // w ≠ r})
  (f.lift (T.edge s) (T.side s) v (T.at_child s).symm).exists.choose

private theorem upEdge_spec (v : V) (h : f.vertexName v ≠ r) :
    let s := (⟨f.vertexName v, h⟩ : {w : W // w ≠ r})
    G.vertex (f.upEdge T v h) (T.side s) = v ∧ f.edgeName (f.upEdge T v h) = T.edge s :=
  (f.lift _ _ v (T.at_child ⟨f.vertexName v, h⟩).symm).exists.choose_spec

private def upVertex (v : V) (h : f.vertexName v ≠ r) : V :=
  G.vertex (f.upEdge T v h) (!(T.side ⟨f.vertexName v, h⟩))

private theorem upVertex_depth (v : V) (h : f.vertexName v ≠ r) :
    T.depth (f.vertexName (f.upVertex T v h)) < T.depth (f.vertexName v) := by
  rw [upVertex, f.incidence, (f.upEdge_spec T v h).2]
  exact T.toward_root _

/-- End of the unique lift of the parent path from a vertex to the root role. -/
private def rootLift (v : V) : V :=
  if h : f.vertexName v = r then v else rootLift (f.upVertex T v h)
termination_by T.depth (f.vertexName v)
decreasing_by exact f.upVertex_depth T v h

private theorem rootLift_name (v : V) : f.vertexName (f.rootLift T v) = r := by
  induction v using (measure (T.depth ∘ f.vertexName)).wf.induction with
  | h v ih =>
    rw [rootLift]
    split_ifs with hv
    · exact hv
    · exact ih _ (f.upVertex_depth T v hv)

private theorem rootLift_edge (e : E) :
    f.rootLift T (G.vertex e false) = f.rootLift T (G.vertex e true) := by
  let s := T.edge.symm (f.edgeName e)
  have he : T.edge s = f.edgeName e := T.edge.apply_symm_apply _
  let b := T.side s
  have hv : f.vertexName (G.vertex e b) = s.val := by rw [f.incidence, ← he]; exact T.at_child s
  have hn : f.vertexName (G.vertex e b) ≠ r := hv ▸ s.property
  have hs : (⟨f.vertexName (G.vertex e b), hn⟩ : {w : W // w ≠ r}) = s := Subtype.ext hv
  have hu : f.upEdge T (G.vertex e b) hn = e := by
    apply (f.lift (T.edge s) b (G.vertex e b) (hv.trans (T.at_child s).symm)).unique
    · simpa only [hs] using f.upEdge_spec T (G.vertex e b) hn
    · exact ⟨rfl, he.symm⟩
  have h : f.rootLift T (G.vertex e b) = f.rootLift T (G.vertex e (!b)) := by
    rw [rootLift, dite_eq_right hn, upVertex, hu, hs]
  cases hb : b
  · simpa only [hb, Bool.not_false] using h
  · simpa only [hb, Bool.not_true] using h.symm

include T

/-- On a connected component of a port cover of a tree, exactly one vertex
carries the root role. The connected source may be based at any vertex. -/
theorem unique_root_of_tree {v₀ : V} (hc : G.ConnectedFrom v₀) :
    ∃! v, f.vertexName v = r := by
  have same (v : V) : f.rootLift T v₀ = f.rootLift T v := by
    induction hc v with
    | refl => rfl
    | tail _ hadj ih =>
      obtain ⟨e, b, rfl, rfl⟩ := hadj
      apply ih.trans
      cases b
      · exact f.rootLift_edge T e
      · exact (f.rootLift_edge T e).symm
  refine ⟨f.rootLift T v₀, f.rootLift_name T _, fun v hv => ?_⟩
  simpa only [rootLift.eq_def f T v, dite_eq_left hv] using (same v).symm

/-- A locally bijective role assignment identifies a whole connected
internal component with one copy of its designated tree, on vertices and
on labelled edges. No pinned root in the component is required. -/
theorem bijective_names_of_tree {v₀ : V} (hc : G.ConnectedFrom v₀) :
    Function.Bijective f.vertexName ∧ Function.Bijective f.edgeName :=
  f.bijective_names T.connected (f.unique_root_of_tree T hc)

/-- Restrict the local role map to the connected component of one actual
vertex. Every lift of a port used here belongs to that component. -/
def onComponent (v₀ : V) : Covering (G.component v₀) H where
  vertexName x := f.vertexName x.val
  edgeName e := f.edgeName e.val
  incidence e b := by rw [component_vertex_val, f.incidence]
  lift d b x h := by
    obtain ⟨e, he, hu⟩ := f.lift d b x.val h
    let e' : G.ComponentEdge v₀ := ⟨e, (component_tail_iff e b).mpr (he.1.symm ▸ x.property)⟩
    refine ⟨e', ⟨Subtype.ext ((component_vertex_val _ _).trans he.1), he.2⟩, ?_⟩
    intro y hy
    exact Subtype.ext (hu _ ⟨(component_vertex_val y b).symm.trans (congrArg Subtype.val hy.1), hy.2⟩)

/-- Even when the internal-edge graph is disconnected, each of its components
contains precisely one vertex of every role and one copy of every internal
tree edge. -/
theorem bijective_component_names_of_tree (v₀ : V) :
    Function.Bijective (fun x : G.ComponentVertex v₀ => f.vertexName x.val) ∧
    Function.Bijective (fun e : G.ComponentEdge v₀ => f.edgeName e.val) :=
  (f.onComponent v₀).bijective_names_of_tree T (G.component_connected v₀)

end
end Covering
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementDecoder.lean
section

/-! # Decoding a locally labelled tree replacement

The template index contains both the old patch record and its chosen list index.
A vertex of the new graph gives only its template index and its role. The port
numbers at that role determine which actual ports are internal and which are old
stubs. The two ends of each wire then check the internal pairing or the old
edge predicate. We allow the same template to occur in several components.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

/-- Combinatorial data fixed for a record and list index. The root here orients
the parent paths in the *tree*; a marked root of the whole map may be tracked
by the vertex type test. -/
structure ReplacementTemplate where
  Role : Type*
  Wire : Type*
  Stub : Type*
  graph : PortGraph Role Wire
  root : Role
  tree : RootedTreeData graph root
  attach : Stub → Role
  direction : Stub → Bool

namespace ReplacementTemplate

variable {J : Type*} (T : J → ReplacementTemplate)

/-- A named end of an internal wire or an old stub of a replacement. -/
abbrev End := ((Σ j, (T j).Wire) × Bool) ⊕ (Σ j, (T j).Stub)

/-- Each end belongs to a specified role of a specified template. -/
def owner : End T → Σ j, (T j).Role
  | .inl (⟨j, d⟩, b) => ⟨j, (T j).graph.vertex d b⟩
  | .inr ⟨j, s⟩ => ⟨j, (T j).attach s⟩

/-- Actual directions must agree with internal directions and with the saved
directions on old stubs. -/
def side : End T → Bool
  | .inl (_, b) => b
  | .inr ⟨j, s⟩ => (T j).direction s

abbrev RolePort (a : Σ j, (T j).Role) := {u : End T // owner T u = a}

/-- The fixed port order at a tree role. -/
abbrev Numbering := (a : Σ j, (T j).Role) → RolePort T a ↪ Fin 4

variable {V E : Type*} {H : PortGraph V E} (num : H.FourPortNumbering)
  (slot : Numbering T) (z : V → Σ j, (T j).Role)

/-- At each role the occupied numbered slots and their directions agree.
The mark and the other vertex tests on a record can be checked separately. -/
def VertexTest (v : V) : Prop :=
  ∀ (i : Fin 4) (b : Bool),
    (∃ p : H.Port v, num v p = i ∧ p.val.2 = b) ↔
      ∃ u : RolePort T (z v), slot _ u = i ∧ side T u.val = b

variable {T num slot z} (hv : ∀ v, VertexTest T num slot z v)

/-- The role and the actual port number recover the named end at a dart. -/
def readPort {v : V} (p : H.Port v) : RolePort T (z v) :=
  ((hv v _ _).mp ⟨p, rfl, rfl⟩).choose

theorem readPort_spec {v : V} (p : H.Port v) :
    slot _ (readPort hv p) = num v p ∧ side T (readPort hv p).val = p.val.2 :=
  ((hv v _ _).mp ⟨p, rfl, rfl⟩).choose_spec

/-- Every prescribed port occurs once at its role in the actual graph. -/
theorem readPort_bijective (v : V) :
    Function.Bijective (fun p : H.Port v => readPort hv p) := by
  constructor
  · intro p q he
    exact (num v).injective (((readPort_spec hv p).1.symm.trans
      (congrArg (slot _) he)).trans (readPort_spec hv q).1)
  · intro u
    obtain ⟨p, hp, _⟩ := (hv v _ _).mpr ⟨u, rfl, rfl⟩
    exact ⟨p, (slot _).injective ((readPort_spec hv p).1.trans hp)⟩

/-- The actual wire and side suffice to read an endpoint. -/
def readEnd (e : E) (b : Bool) : End T :=
  (readPort hv (⟨(e, b), rfl⟩ : H.Port (H.vertex e b))).val

theorem owner_readEnd (e : E) (b : Bool) :
    owner T (readEnd hv e b) = z (H.vertex e b) :=
  (readPort hv (⟨(e, b), rfl⟩ : H.Port (H.vertex e b))).property

private theorem readEnd_at {v : V} (p : H.Port v) :
    readEnd hv p.val.1 p.val.2 = (readPort hv p).val := by
  obtain ⟨⟨e, b⟩, rfl⟩ := p
  rfl

/-- The external predicate reads the two old stubs in tail-to-head order.
The separate patch identifier discards the list index. -/
def PairTest {I : Type*} (patchId : J → I) (oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
    (u w : End T) : Prop :=
  match u, w with
  | .inl (d, b), .inl (d', b') => d = d' ∧ b = false ∧ b' = true
  | .inr s, .inr t => patchId s.1 ≠ patchId t.1 ∧ oldEdge s t
  | _, _ => False

variable {I : Type*} {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

include he in
/-- Internal labels at the two ends of a wire determine each other. -/
theorem internal_iff (e : E) (d : Σ j, (T j).Wire) (b : Bool) :
    readEnd hv e false = .inl (d, false) ↔ readEnd hv e b = .inl (d, b) := by
  cases b with
  | false => rfl
  | true =>
    have h := he e
    cases ht : readEnd hv e false with
    | inl t =>
      obtain ⟨a, c⟩ := t
      cases hh : readEnd hv e true with
      | inl q =>
        obtain ⟨a', c'⟩ := q
        simp only [ht, hh, PairTest] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      | inr q => simp [ht, hh, PairTest] at h
    | inr t =>
      cases hh : readEnd hv e true <;> simp_all [PairTest]

/-- The vertices advertising a given record/list index, grouped by role. -/
abbrev TaggedVertex (j : J) := (w : (T j).Role) × {v : V // z v = ⟨j, w⟩}

/-- The actual internal wires advertising the prescribed index, grouped by
internal wire name. -/
abbrev TaggedWire (j : J) := (d : (T j).Wire) ×
  {e : E // readEnd hv e false = .inl (⟨j, d⟩, false)}

include he in
private theorem tagged_incidence {j : J} (a : TaggedWire hv j) (b : Bool) :
    z (H.vertex a.2.val b) = ⟨j, (T j).graph.vertex a.1 b⟩ := by
  rw [← owner_readEnd hv, (internal_iff hv he _ _ b).mp a.2.property]
  rfl

/-- The graph on all vertices advertising the same record and list index,
retaining precisely wires recognized as internal. -/
def internalGraph (j : J) : PortGraph (TaggedVertex (T := T) (z := z) j) (TaggedWire hv j) where
  tail a := ⟨_, H.tail a.2.val, tagged_incidence hv he a false⟩
  head a := ⟨_, H.head a.2.val, tagged_incidence hv he a true⟩

private theorem tagged_vertex {j : J} (a : TaggedWire hv j) (b : Bool) :
    (internalGraph hv he j).vertex a b =
      ⟨(T j).graph.vertex a.1 b, H.vertex a.2.val b, tagged_incidence hv he a b⟩ := by
  cases b <;> rfl

private theorem taggedVertex_ext {j : J} {x y : TaggedVertex (T := T) (z := z) j}
    (h : x.2.val = y.2.val) : x = y := by
  obtain ⟨a, v, ha⟩ := x
  obtain ⟨b, w, hb⟩ := y
  obtain rfl : v = w := h
  obtain rfl : a = b := Sigma.mk.inj_iff.mp (ha.symm.trans hb) |>.2 |> eq_of_heq
  rfl

/-- The vertex slot test supplies all the lifts required by the local tree
cover. No assumption on the global components of the decorated graph enters. -/
def covering (j : J) : Covering (internalGraph hv he j) (T j).graph where
  vertexName x := x.1
  edgeName a := a.1
  incidence a b := by rw [tagged_vertex]
  lift d b x hx := by
    obtain ⟨w, v, hz⟩ := x
    change w = _ at hx
    subst w
    let target : RolePort T (z v) := ⟨.inl (⟨j,d⟩, b), hz.symm⟩
    obtain ⟨p, hp⟩ := (readPort_bijective hv v).2 target
    change readPort hv p = target at hp
    have hb : p.val.2 = b := by
      rw [← (readPort_spec hv p).2, hp]
      rfl
    have hc : readEnd hv p.val.1 b = .inl (⟨j,d⟩, b) := by
      exact (congrArg (readEnd hv p.val.1) hb.symm).trans ((readEnd_at hv p).trans
        (congrArg Subtype.val hp))
    let a : TaggedWire hv j := ⟨d, p.val.1, (internal_iff hv he _ _ b).mpr hc⟩
    refine ⟨a, ⟨taggedVertex_ext ?_, rfl⟩, ?_⟩
    · rw [tagged_vertex]
      exact hb ▸ p.property
    · rintro ⟨d', e, ht⟩ ⟨h₁, h₂⟩
      change d' = d at h₂
      subst d'
      rw [tagged_vertex] at h₁
      have hve : H.vertex e b = v := congrArg (fun x => x.2.val) h₁
      let q : H.Port v := ⟨(e,b), hve⟩
      have hq : readPort hv q = target := Subtype.ext
        ((readEnd_at hv q).symm.trans ((internal_iff hv he e _ b).mp ht))
      have eqp := (readPort_bijective hv v).1 (hq.trans hp.symm)
      have eqe : e = p.val.1 := congrArg (fun k : H.Port v => k.val.1) eqp
      subst e
      rfl

/-- Every internal component contains exactly one copy of every role and
internal wire in its selected tree. -/
theorem component_bijections {j : J} (v : TaggedVertex (T := T) (z := z) j) :
    Function.Bijective (fun x : (internalGraph hv he j).ComponentVertex v => x.val.1) ∧
    Function.Bijective (fun a : (internalGraph hv he j).ComponentEdge v => a.val.1) :=
  (covering hv he j).bijective_component_names_of_tree (T j).tree v

/-- A copy of a template is indexed by the actual vertex carrying its root
role. This distinguishes disconnected uses of the very same record and index. -/
abbrev Copies (z : V → Σ j, (T j).Role) := (j : J) × {v : V // z v = ⟨j, (T j).root⟩}

private theorem walk_symm {A B : Type*} {G : PortGraph A B} {x y : A}
    (h : Relation.ReflTransGen G.Adj x y) : Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨e, b, ha, hb⟩ := hadj
    exact (Relation.ReflTransGen.single ⟨e, !b, hb, by simpa using ha⟩).trans ih

private abbrev Root (j : J) := {v : V // z v = ⟨j, (T j).root⟩}

private abbrev atRoot {j : J} (r : Root (z := z) j) : TaggedVertex (z := z) j :=
  ⟨(T j).root, r⟩

private theorem uniqueRoot {j : J} (v : TaggedVertex (z := z) j) :
    ∃! r : Root (z := z) j, Relation.ReflTransGen (internalGraph hv he j).Adj v (atRoot r) := by
  let G := internalGraph hv he j
  have h := (component_bijections hv he v).1
  obtain ⟨⟨⟨w, x, hx⟩, hr⟩, hw⟩ := h.2 (T j).root
  change w = (T j).root at hw
  subst w
  refine ⟨⟨x,hx⟩, hr, fun r' hr' => ?_⟩
  have eqv := h.1 (a₁ := (⟨atRoot r', hr'⟩ : G.ComponentVertex v))
    (a₂ := ⟨atRoot ⟨x,hx⟩, hr⟩) rfl
  exact Subtype.ext (congrArg (fun u => u.val.2.val) eqv)

private def rootOf {j : J} (x : TaggedVertex (z := z) j) : Root (z := z) j :=
  (uniqueRoot hv he x).choose

private theorem rootOf_iff {j : J} (x : TaggedVertex (z := z) j) (r : Root (z := z) j) :
    rootOf hv he x = r ↔ Relation.ReflTransGen (internalGraph hv he j).Adj (atRoot r) x := by
  constructor
  · rintro rfl
    exact walk_symm (uniqueRoot hv he x).choose_spec.1
  · intro h
    exact ((uniqueRoot hv he x).choose_spec.2 r (walk_symm h)).symm

private theorem rootOf_eq_of_walk {j : J} {x y : TaggedVertex (z := z) j}
    (h : Relation.ReflTransGen (internalGraph hv he j).Adj x y) : rootOf hv he y = rootOf hv he x :=
  (rootOf_iff hv he _ _).mpr (((rootOf_iff hv he x _).mp rfl).trans h)

/-- Within one tag, the root copy together with a role is a complete coordinate
for an actual vertex. -/
private def tagVertexEquiv (j : J) :
    TaggedVertex (z := z) j ≃ Root (z := z) j × (T j).Role :=
  Equiv.ofBijective (fun x => (rootOf hv he x, x.1)) <| by
    constructor
    · intro x y h
      let r := rootOf hv he x
      have hx := (rootOf_iff hv he x r).mp rfl
      have hy := (rootOf_iff hv he y r).mp (congrArg Prod.fst h).symm
      have hi := (component_bijections hv he (atRoot r)).1.1
        (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (congrArg Prod.snd h)
      exact congrArg Subtype.val hi
    · rintro ⟨r,w⟩
      obtain ⟨⟨v, hr⟩, hw⟩ := (component_bijections hv he (atRoot r)).1.2 w
      exact ⟨v, Prod.ext ((rootOf_iff hv he _ _).mpr hr) hw⟩

private def tagWireEquiv (j : J) :
    TaggedWire hv j ≃ Root (z := z) j × (T j).Wire :=
  let G := internalGraph hv he j
  Equiv.ofBijective (fun e => (rootOf hv he (G.tail e), e.1)) <| by
    constructor
    · intro e f h
      let r := rootOf hv he (G.tail e)
      have hx := (rootOf_iff hv he (G.tail e) r).mp rfl
      have hy := (rootOf_iff hv he (G.tail f) r).mp (congrArg Prod.fst h).symm
      have hi := (component_bijections hv he (atRoot r)).2.1
        (a₁ := ⟨e, hx⟩) (a₂ := ⟨f, hy⟩) (congrArg Prod.snd h)
      exact congrArg Subtype.val hi
    · rintro ⟨r,w⟩
      obtain ⟨⟨a, hr⟩, hw⟩ := (component_bijections hv he (atRoot r)).2.2 w
      exact ⟨a, Prod.ext ((rootOf_iff hv he _ _).mpr hr) hw⟩

private def groupCopies {F : J → Type*} :
    ((j : J) × (Root (z := z) j × F j)) ≃ ((c : Copies (T := T) z) × F c.1) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def allTaggedVertices : ((j : J) × TaggedVertex (z := z) j) ≃ V :=
  Equiv.ofBijective (fun x => x.2.2.val) <| by
    constructor
    · rintro ⟨j,w,v,hv'⟩ ⟨k,t,u,hu⟩ h
      change v = u at h
      subst u
      cases hv'.symm.trans hu
      rfl
    · intro v
      exact ⟨⟨(z v).1, (z v).2, v, rfl⟩, rfl⟩

/-- Vertex coordinates in disjoint copies of the selected replacement trees. -/
def vertexEquiv : V ≃ ((c : Copies (T := T) z) × (T c.1).Role) :=
  allTaggedVertices.symm.trans ((Equiv.sigmaCongrRight (tagVertexEquiv hv he)).trans groupCopies)

private theorem vertexEquiv_tagged {j : J} (x : TaggedVertex (z := z) j) :
    vertexEquiv hv he x.2.val = ⟨⟨j, rootOf hv he x⟩, x.1⟩ := by
  change vertexEquiv hv he (allTaggedVertices (z := z) ⟨j,x⟩) = _
  simp only [vertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The patch tag and role read from the decoded vertex are exactly the advertised ones. -/
theorem vertexEquiv_role (v : V) :
    (⟨(vertexEquiv hv he v).1.1, (vertexEquiv hv he v).2⟩ : Σ j, (T j).Role) = z v := by
  rw [vertexEquiv_tagged hv he (⟨(z v).2,v,rfl⟩ : TaggedVertex (z := z) (z v).1)]

abbrev InsideEdge := {e : E // ∃ d, readEnd hv e false = .inl (d, false)}

abbrev OutsideEdge := {e : E // ∃ s, readEnd hv e false = .inr s}

private def allTaggedWires : ((j : J) × TaggedWire hv j) ≃ InsideEdge hv :=
  Equiv.ofBijective (fun x => ⟨x.2.2.val, ⟨⟨x.1,x.2.1⟩, x.2.2.property⟩⟩) <| by
    constructor
    · rintro ⟨j,d,e,ha⟩ ⟨k,f,u,hb⟩ h
      have eqe : e = u := congrArg Subtype.val h
      subst u
      have eqd := congrArg Prod.fst (Sum.inl.inj (ha.symm.trans hb))
      cases eqd
      rfl
    · rintro ⟨e, ⟨⟨j,d⟩, hd⟩⟩
      exact ⟨⟨j, d, e, hd⟩, rfl⟩

/-- Wire coordinates in the same disjoint family of copies. -/
def wireEquiv : InsideEdge hv ≃ ((c : Copies (T := T) z) × (T c.1).Wire) :=
  (allTaggedWires hv).symm.trans ((Equiv.sigmaCongrRight (tagWireEquiv hv he)).trans groupCopies)

private theorem wireEquiv_tagged {j : J} (a : TaggedWire hv j) :
    wireEquiv hv he (allTaggedWires hv ⟨j,a⟩) =
      ⟨⟨j, rootOf hv he ((internalGraph hv he j).tail a)⟩,a.1⟩ := by
  simp only [wireEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Forgetting the copy of an internal wire gives the wire name and side
prescribed by the actual vertex role. -/
theorem readEnd_wire (e : InsideEdge hv) (b : Bool) :
    readEnd hv e.val b = .inl (⟨(wireEquiv hv he e).1.1, (wireEquiv hv he e).2⟩, b) := by
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedWires hv).surjective e
  rw [wireEquiv_tagged]
  exact (internal_iff hv he _ _ b).mp a.2.property

/-- Internal vertex and wire coordinates preserve both endpoint incidences. -/
theorem wire_incidence (e : InsideEdge hv) (b : Bool) :
    vertexEquiv hv he (H.vertex e.val b) =
      ⟨(wireEquiv hv he e).1, (T _).graph.vertex (wireEquiv hv he e).2 b⟩ := by
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedWires hv).surjective e
  let G := internalGraph hv he j
  have hw : rootOf hv he (G.vertex a b) = rootOf hv he (G.tail a) := by
    apply rootOf_eq_of_walk
    cases b with
    | false => exact .refl
    | true => exact .single ⟨a, false, rfl, rfl⟩
  have hv' := vertexEquiv_tagged hv he (G.vertex a b)
  rw [hw] at hv'
  rw [show G.vertex a b = _ from tagged_vertex hv he a b] at hv'
  rw [wireEquiv_tagged]
  exact hv'


/-- Delete the stub-to-stub wires, keeping all actual vertices. -/
def internalSubgraph : PortGraph V (InsideEdge hv) where
  tail e := H.tail e.val
  head e := H.head e.val

private theorem internalSubgraph_vertex (e : InsideEdge hv) (b : Bool) :
    (internalSubgraph hv).vertex e b = H.vertex e.val b := by cases b <;> rfl

/-- Two actual vertices receive the same copy index precisely when they
belong to the same component after deleting the external wires. -/
theorem same_copy_iff (v w : V) :
    (vertexEquiv hv he v).1 = (vertexEquiv hv he w).1 ↔
      Relation.ReflTransGen (internalSubgraph hv).Adj v w := by
  constructor
  · intro h
    obtain ⟨⟨j,x⟩,rfl⟩ := (allTaggedVertices (z := z)).surjective v
    obtain ⟨⟨k,y⟩,rfl⟩ := (allTaggedVertices (z := z)).surjective w
    change (vertexEquiv hv he x.2.val).1 = (vertexEquiv hv he y.2.val).1 at h
    rw [vertexEquiv_tagged, vertexEquiv_tagged] at h
    obtain rfl : j = k := congrArg Sigma.fst h
    have hr : rootOf hv he x = rootOf hv he y := (Sigma.mk.inj_iff.mp h).2.eq
    have hxy := (walk_symm ((rootOf_iff hv he x _).mp hr)).trans ((rootOf_iff hv he y _).mp rfl)
    apply Relation.ReflTransGen.lift (fun v : TaggedVertex (z := z) j => v.2.val) _ _ _ hxy
    rintro u v ⟨e,b,h₁,h₂⟩
    refine ⟨allTaggedWires hv ⟨j,e⟩, b, ?_, ?_⟩
    · rw [internalSubgraph_vertex]
      rw [tagged_vertex] at h₁
      exact congrArg (fun v => v.2.val) h₁
    · rw [internalSubgraph_vertex]
      rw [tagged_vertex] at h₂
      exact congrArg (fun v => v.2.val) h₂
  · intro h
    induction h with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨e,b,rfl,rfl⟩ := hs
      apply ih.trans
      rw [internalSubgraph_vertex, internalSubgraph_vertex, wire_incidence, wire_incidence]

/-- Every actual wire is classified exactly once by its tail role. -/
def edgePartition : OutsideEdge hv ⊕ InsideEdge hv ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) <| by
    have disj {e : E} (ha : ∃ s, readEnd hv e false = .inr s)
        (hb : ∃ d, readEnd hv e false = .inl (d,false)) : False := by
      obtain ⟨s,hs⟩ := ha
      obtain ⟨d,hd⟩ := hb
      simp [hs] at hd
    constructor
    · rintro (⟨e,ha⟩ | ⟨e,ha⟩) (⟨u,hb⟩ | ⟨u,hb⟩) h <;>
        change e = u at h <;> subst u
      · rfl
      · exact (disj ha hb).elim
      · exact (disj hb ha).elim
      · rfl
    · intro e
      cases h : readEnd hv e false with
      | inl p =>
        obtain ⟨d,b⟩ := p
        have hd := (readPort_spec hv (⟨(e,false),rfl⟩ : H.Port (H.tail e))).2
        change side T (readEnd hv e false) = false at hd
        rw [h] at hd
        change b = false at hd
        subst b
        exact ⟨.inr ⟨e, d, h⟩, rfl⟩
      | inr s => exact ⟨.inl ⟨e, s, h⟩, rfl⟩

include he in
private theorem external_iff (e : E) (b : Bool) :
    (∃ s, readEnd hv e false = .inr s) ↔ ∃ s, readEnd hv e b = .inr s := by
  cases b with
  | false => rfl
  | true =>
    have h := he e
    cases ht : readEnd hv e false <;> cases hh : readEnd hv e true <;> simp_all [PairTest]

private abbrev TaggedStub (j : J) := (s : (T j).Stub) ×
  {p : E × Bool // readEnd hv p.1 p.2 = .inr ⟨j,s⟩}

private def taggedStubVertex {j : J} (a : TaggedStub hv j) : TaggedVertex (z := z) j :=
  ⟨(T j).attach a.1, H.vertex a.2.val.1 a.2.val.2, by
    rw [← owner_readEnd hv, a.2.property]
    rfl⟩

private theorem dart_injective_at {p q : E × Bool}
    (h : H.vertex p.1 p.2 = H.vertex q.1 q.2) (hc : readEnd hv p.1 p.2 = readEnd hv q.1 q.2) :
    p = q := by
  let u : H.Port (H.vertex q.1 q.2) := ⟨p, h⟩
  let w : H.Port (H.vertex q.1 q.2) := ⟨q, rfl⟩
  have heq : readPort hv u = readPort hv w := Subtype.ext
    (((readEnd_at hv u).symm.trans hc).trans (readEnd_at hv w))
  exact congrArg Subtype.val ((readPort_bijective hv _).1 heq)

private def tagStubEquiv (j : J) :
    TaggedStub hv j ≃ Root (z := z) j × (T j).Stub :=
  Equiv.ofBijective (fun a => (rootOf hv he (taggedStubVertex hv a), a.1)) <| by
    constructor
    · rintro ⟨s,p,hp⟩ ⟨t,q,hq⟩ h
      have hst : s = t := congrArg Prod.snd h
      subst t
      let x : TaggedStub hv j := ⟨s,p,hp⟩
      let y : TaggedStub hv j := ⟨s,q,hq⟩
      have hroots : rootOf hv he (taggedStubVertex hv x) = rootOf hv he (taggedStubVertex hv y) :=
        congrArg Prod.fst h
      have hxy : taggedStubVertex hv x = taggedStubVertex hv y :=
        (tagVertexEquiv hv he j).injective (Prod.ext hroots rfl)
      have eqp := dart_injective_at hv (congrArg (fun a => a.2.val) hxy) (hp.trans hq.symm)
      subst q
      rfl
    · rintro ⟨r,s⟩
      obtain ⟨⟨w,v,hz⟩, h⟩ := (tagVertexEquiv hv he j).surjective (r,(T j).attach s)
      have hw : w = (T j).attach s := congrArg Prod.snd h
      subst w
      let u : RolePort T (z v) := ⟨.inr ⟨j,s⟩, hz.symm⟩
      obtain ⟨p, hp⟩ := (readPort_bijective hv v).2 u
      have hc := (readEnd_at hv p).trans (congrArg Subtype.val hp)
      let a : TaggedStub hv j := ⟨s,p.val,hc⟩
      have ha : taggedStubVertex hv a = ⟨(T j).attach s, v, hz⟩ := taggedVertex_ext p.property
      exact ⟨a, Prod.ext ((congrArg (rootOf hv he) ha).trans (congrArg Prod.fst h)) rfl⟩

private def allTaggedStubs : ((j : J) × TaggedStub hv j) ≃ (OutsideEdge hv × Bool) :=
  Equiv.ofBijective
    (fun x => (⟨x.2.2.val.1, (external_iff hv he _ _).mpr ⟨⟨x.1,x.2.1⟩, x.2.2.property⟩⟩,
      x.2.2.val.2)) <| by
    constructor
    · rintro ⟨j,s,⟨e,b⟩,ha⟩ ⟨k,t,⟨f,c⟩,hb⟩ h
      have hef : e = f := congrArg (fun p => p.1.val) h
      have hbc : b = c := congrArg Prod.snd h
      subst f
      subst c
      cases Sum.inr.inj (ha.symm.trans hb)
      rfl
    · rintro ⟨⟨e,h⟩,b⟩
      obtain ⟨⟨j,s⟩, hs⟩ := (external_iff hv he e b).mp h
      exact ⟨⟨j,s,(e,b),hs⟩, rfl⟩

/-- The two ends of all exterior wires are exactly the old stubs, one of
each in each reconstructed copy. -/
def endsEquiv : OutsideEdge hv × Bool ≃ ((c : Copies (T := T) z) × (T c.1).Stub) :=
  (allTaggedStubs hv he).symm.trans ((Equiv.sigmaCongrRight (tagStubEquiv hv he)).trans groupCopies)

private theorem endsEquiv_tagged {j : J} (a : TaggedStub hv j) :
    endsEquiv hv he (allTaggedStubs hv he ⟨j,a⟩) =
      ⟨⟨j, rootOf hv he (taggedStubVertex hv a)⟩, a.1⟩ := by
  simp only [endsEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The incidence of an actual exterior wire is the attachment of its old
stub in the decoded copy. -/
theorem stub_incidence (e : OutsideEdge hv) (b : Bool) :
    vertexEquiv hv he (H.vertex e.val b) =
      ⟨(endsEquiv hv he (e,b)).1, (T _).attach (endsEquiv hv he (e,b)).2⟩ := by
  generalize h : (e,b) = p
  change vertexEquiv hv he (H.vertex (e,b).1.val (e,b).2) = _
  rw [h]
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedStubs hv he).surjective p
  rw [endsEquiv_tagged]
  exact vertexEquiv_tagged hv he (taggedStubVertex hv a)

/-- Erasing the copy coordinate recovers the actual advertised stub. -/
theorem readEnd_stub (e : OutsideEdge hv) (b : Bool) :
    readEnd hv e.val b = .inr ⟨(endsEquiv hv he (e,b)).1.1, (endsEquiv hv he (e,b)).2⟩ := by
  generalize h : (e,b) = p
  change readEnd hv (e,b).1.val (e,b).2 = _
  rw [h]
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedStubs hv he).surjective p
  rw [endsEquiv_tagged]
  exact a.2.property

/-- Each recovered stub has the saved direction of the old port. -/
theorem stub_direction (e : OutsideEdge hv) (b : Bool) :
    (T (endsEquiv hv he (e,b)).1.1).direction (endsEquiv hv he (e,b)).2 = b := by
  have hd := (readPort_spec hv (⟨(e.val,b),rfl⟩ : H.Port (H.vertex e.val b))).2
  change side T (readEnd hv e.val b) = b at hd
  rwa [readEnd_stub hv he] at hd

/-- The actual edge tests certify distinct patch identifiers and the old
edge predicate on the paired stubs. -/
theorem stub_tests (e : OutsideEdge hv) :
    patchId (endsEquiv hv he (e,false)).1.1 ≠ patchId (endsEquiv hv he (e,true)).1.1 ∧
    oldEdge ⟨(endsEquiv hv he (e,false)).1.1,(endsEquiv hv he (e,false)).2⟩
      ⟨(endsEquiv hv he (e,true)).1.1,(endsEquiv hv he (e,true)).2⟩ := by
  have h := he e.val
  rw [readEnd_stub hv he e false, readEnd_stub hv he e true] at h
  exact h

/-- The fixed port number of a prescribed template end. -/
def endNumber (slot : Numbering T) (u : End T) : Fin 4 := slot _ ⟨u, rfl⟩

private theorem number_rolePort {a : Σ j, (T j).Role} (u : RolePort T a) :
    endNumber slot u.val = slot a u := by
  obtain ⟨u,rfl⟩ := u
  rfl

theorem number_readEnd (e : E) (b : Bool) :
    endNumber slot (readEnd hv e b) =
      num (H.vertex e b) ⟨(e,b),rfl⟩ :=
  (number_rolePort (readPort hv (⟨(e,b),rfl⟩ : H.Port (H.vertex e b)))).trans
    (readPort_spec hv _).1

/-- Internal incidence preserves each numbered slot, including its side. -/
theorem wire_number (e : InsideEdge hv) (b : Bool) :
    endNumber slot (.inl (⟨(wireEquiv hv he e).1.1, (wireEquiv hv he e).2⟩, b)) =
      num (H.vertex e.val b) ⟨(e.val,b),rfl⟩ := by
  rw [← readEnd_wire hv he e b]
  exact number_readEnd hv e.val b

/-- The decoded stub occupies the original numbered slot at this actual dart. -/
theorem stub_number (e : OutsideEdge hv) (b : Bool) :
    endNumber slot (.inr ⟨(endsEquiv hv he (e,b)).1.1, (endsEquiv hv he (e,b)).2⟩) =
      num (H.vertex e.val b) ⟨(e.val,b),rfl⟩ := by
  rw [← readEnd_stub hv he e b]
  exact number_readEnd hv e.val b

/-- A local root flag test recognizes the distinguished vertex in the assembled
replacement, even when many different trees have a chosen internal root role. -/
theorem root_flag {r : V} (marked : (Σ j, (T j).Role) → Prop)
    (check : ∀ v, marked (z v) ↔ v = r) (v : V) :
    marked ⟨(vertexEquiv hv he v).1.1, (vertexEquiv hv he v).2⟩ ↔ v = r := by
  rw [vertexEquiv_role]
  exact check v

end ReplacementTemplate
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortWiring.lean
section

/-!
# Contracting the wiring tensor against vertex tables

Writing the state of each vertex independently turns the edge identifications
into a tensor coefficient. After a local restriction of this tensor, the
original tables can be multiplied by the transposes of the restricting
matrices. The entries may lie in any commutative algebra over the field
of the restricting matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

section

namespace PortGraph

variable {V E : Type*} (G : PortGraph V E) (A : E → Type*) {K : Type*} [CommSemiring K]

/-- The independent states at a vertex give one index for each incident port. -/
abbrev State (v : V) := (p : G.Port v) → A p.1.1

/-- The tensor product of the identity wires, grouped by vertex. -/
def wiring (x : (v : V) → G.State A v) : K :=
  if ∀ e : E, x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ then 1 else 0

/-- An independent tuple of local states either fails an edge check, or
comes from exactly one global edge assignment. -/
theorem contraction_eq_wiring [Fintype V] [Fintype E] [∀ e, Fintype (A e)]
    (U : (v : V) → G.State A v → K) :
    G.contraction U = ∑ x, G.wiring A x * ∏ v, U v (x v) := by
  unfold contraction
  apply Fintype.sum_of_injective (G.atVertex (A := A))
  · exact Function.LeftInverse.injective (g := fun z e => z (G.tail e) ⟨(e,false),rfl⟩)
      (fun _ => rfl)
  · intro x hx
    have bad : ¬∀ e : E, x (G.tail e) ⟨(e,false),rfl⟩ = x (G.head e) ⟨(e,true),rfl⟩ := by
      intro h
      apply hx
      refine ⟨fun e => x (G.tail e) ⟨(e,false),rfl⟩, ?_⟩
      funext v p
      obtain ⟨⟨e,b⟩,hv⟩ := p
      subst v
      cases b with
      | false => rfl
      | true => exact h e
    simp [wiring, bad]
  · intro a
    simp [wiring, atVertex]

end PortGraph

/-- The pairing of a tensor with a family of local tables, allowing the
tables to have coefficients in an extension algebra. -/
def tablePairing {V K R : Type*} [Fintype V] [CommSemiring K] [CommSemiring R]
    (h : K →+* R) {A : V → Type*} [∀ v, Fintype (A v)] (X : (∀ v, A v) → K)
    (U : ∀ v, A v → R) : R :=
  ∑ x, h (X x) * ∏ v, U v (x v)

/-- Transpose the local matrices while keeping the ambient coefficient ring
of the circuit. This holds at each choice of the patch's free stub indices. -/
theorem tablePairing_of_restriction {V K R : Type*} [Fintype V] [CommSemiring K] [CommSemiring R]
    (h : K →+* R) {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (Y : (∀ v, B v) → K) (X : (∀ v, A v) → K) (res : Crossing.IsRestriction Y X) (U : ∀ v, B v → R) :
    ∃ M : ∀ v, B v → A v → K,
      tablePairing h Y U = tablePairing h X (fun v a => ∑ b, h (M v b a) * U v b) := by
  obtain ⟨M, hM⟩ := res
  refine ⟨M, ?_⟩
  simp only [tablePairing, hM, map_sum, map_mul, map_prod, Finset.sum_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
