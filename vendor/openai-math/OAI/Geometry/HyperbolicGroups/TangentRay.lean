-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib

-- OAI/Geometry/HyperbolicGroups/Basic.lean
section

namespace OAI



section

section

/-!
Finite complexes are standard barycentric realizations of finite abstract
simplicial complexes. Area-counted elementary edge homotopies encode the
usual triangular disk diagrams, allowing spurs and collapsed edges. Null edge
loops (equivalently closed lifts to the universal cover) are those admitting
such a disk, without any area bound. Asphericity is vanishing of all higher
homotopy groups of this finite polyhedron. The CAT conditions use the standard
squared-distance / hyperbolic-cosh comparison formulations.
-/

noncomputable section
open scoped Topology ContinuousMap

namespace HyperbolicObstruction

structure FiniteComplex where
  n : ℕ
  complex : AbstractSimplicialComplex (Fin n)

namespace FiniteComplex

abbrev Vertex (K : FiniteComplex) := Fin K.n

def Carrier (K : FiniteComplex) :=
  {x : K.Vertex → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ K.complex.faces, ∀ i, i ∉ s → x i = 0}

instance (K : FiniteComplex) : TopologicalSpace K.Carrier :=
  inferInstanceAs (TopologicalSpace (Subtype _))

def Edge (K : FiniteComplex) (a b : K.Vertex) : Prop :=
  {a, b} ∈ K.complex.faces

def EdgePath (K : FiniteComplex) : List K.Vertex → Prop
  | [] => False
  | [_] => True
  | a :: b :: t => K.Edge a b ∧ K.EdgePath (b :: t)

def Closed (K : FiniteComplex) (p : List K.Vertex) : Prop :=
  ∃ a t, p = a :: (t ++ [a]) ∨ p = [a]

/-- An elementary disk move. A noncollapsed triangular face costs one;
    a spur or a collapsed edge costs zero. Contexts are unchanged. -/
inductive DiskMove (K : FiniteComplex) : List K.Vertex → List K.Vertex → ℕ → Prop
  | stutter (l r) (a) :
      DiskMove K (l ++ [a, a] ++ r) (l ++ [a] ++ r) 0
  | spur (l r) (a b) (h : K.Edge a b) :
      DiskMove K (l ++ [a, b, a] ++ r) (l ++ [a] ++ r) 0
  | triangle (l r) (a b c) (h : {a, b, c} ∈ K.complex.faces)
      (hne : ({a, b, c} : Finset K.Vertex).card = 3) :
      DiskMove K (l ++ [a, b, c] ++ r) (l ++ [a, c] ++ r) 1

/-- A disk certificate obtained by elementary triangle attachments/removals,
    with spurs/collapses allowed. The index is the number of triangular faces. -/
inductive DiskHomotopy (K : FiniteComplex) : List K.Vertex → List K.Vertex → ℕ → Prop
  | refl (p) : DiskHomotopy K p p 0
  | move {p q n} : DiskMove K p q n → DiskHomotopy K p q n
  | symm {p q n} : DiskHomotopy K p q n → DiskHomotopy K q p n
  | trans {p q r m n} : DiskHomotopy K p q m → DiskHomotopy K q r n →
      DiskHomotopy K p r (m + n)

def Disk (K : FiniteComplex) (p : List K.Vertex) (faces : ℕ) : Prop :=
  ∃ a, K.DiskHomotopy p [a] faces

def LinearDiskFilling (K : FiniteComplex) (C : ℝ) : Prop :=
  ∀ p, K.EdgePath p → K.Closed p → (∃ a, K.Disk p a) →
    ∃ a, K.Disk p a ∧ (a : ℝ) ≤ C * (p.length - 1 : ℕ)

def Aspherical (K : FiniteComplex) (x : K.Carrier) : Prop :=
  ∀ n : ℕ, Subsingleton (HomotopyGroup.Pi (n + 2) K.Carrier x)

end FiniteComplex

/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y

/-- The CN characterization of CAT(0), with whole metric segments. -/
def CATZero (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y ∧
    ∀ z : X, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist z (γ t) ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2

/-- The hyperbolic-cosh midpoint characterization of CAT(-1). -/
def CATNegOne (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y ∧
    ∀ z : X, Real.cosh (dist z (γ (1 / 2))) ≤
      (Real.cosh (dist z x) + Real.cosh (dist z y)) /
        (2 * Real.cosh (dist x y / 2))

/-- A proper, cocompact isometric action of a discrete group. -/
structure GeometricAction (G X : Type*) [Group G] [MetricSpace X] where
  act : G →* (X ≃ᵢ X)
  proper : ∀ C : Set X, IsCompact C →
    {g : G | ∃ x ∈ C, act g x ∈ C}.Finite
  cocompact : ∃ C : Set X, IsCompact C ∧ ∀ x : X, ∃ g : G, ∃ y ∈ C, act g y = x

universe u

def NoGeometricCATZeroAction (G : Type*) [Group G] : Prop :=
  ∀ (X : Type u) (_ : MetricSpace X), Nonempty X → ProperSpace X → CompleteSpace X →
    CATZero X → IsEmpty (GeometricAction G X)

def WordLength {G : Type*} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n | ∃ w : List G, w.length = n ∧
    (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g}

def WordDistance {G : Type*} [Group G] (S : Finset G) (g h : G) : ℝ :=
  WordLength S (g⁻¹ * h)

/-- Four-point word hyperbolicity, for some finite generating set. -/
def WordHyperbolic (G : Type*) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ a b c d : G,
      WordDistance S a c + WordDistance S b d ≤
        max (WordDistance S a b + WordDistance S c d)
          (WordDistance S a d + WordDistance S b c) + 2 * δ

/-- A metric on the given finite polyhedron, not on a different topology. -/
def CompatibleLocallyCATNegOne (K : FiniteComplex) : Prop :=
  ∃ m : MetricSpace K.Carrier,
    m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace K.Carrier) ∧
    (letI := m
     IsGeodesic K.Carrier ∧ ∀ x : K.Carrier, ∃ r : ℝ, 0 < r ∧
       CATNegOne (Metric.ball x r))

/-- A finite aspherical complex with hyperbolic fundamental group, no geometric CAT(0)
action, and no homotopy equivalent finite complex admitting a locally CAT(-1) metric. -/
def MainStatement : Prop :=
  ∃ K : FiniteComplex, ∃ x : K.Carrier, ∃ C : ℝ,
    ConnectedSpace K.Carrier ∧ K.Aspherical x ∧ 0 ≤ C ∧ K.LinearDiskFilling C ∧
    NoGeometricCATZeroAction.{u} (FundamentalGroup K.Carrier x) ∧
    WordHyperbolic (FundamentalGroup K.Carrier x) ∧
    ∀ L : FiniteComplex, Nonempty (K.Carrier ≃ₕ L.Carrier) →
      ¬ CompatibleLocallyCATNegOne L


end HyperbolicObstruction


end
end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/CATZero.lean
section

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap

noncomputable section
namespace HyperbolicObstruction
namespace CATZero

variable {X : Type*} [MetricSpace X]

/-- The comparison segment chosen from the CAT(0) comparison condition. -/
def segment (h : CATZero X) (x y : X) : ℝ → X := (h x y).choose

theorem segment_spec (h : CATZero X) (x y : X) :
    IsSegment (segment h x y) x y := (h x y).choose_spec.1

theorem segment_cn (h : CATZero X) (x y z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist z (segment h x y t) ^ 2 ≤
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (h x y).choose_spec.2 z t ht

theorem segment_left (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist x (segment h x y t) = t * dist x y := by
  have hs := (segment_spec h x y).2.2 0 (by norm_num) t ht
  rw [(segment_spec h x y).1] at hs
  simpa only [zero_sub, abs_neg, abs_of_nonneg ht.1] using hs

theorem segment_right (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y t) y = (1 - t) * dist x y := by
  have hs := (segment_spec h x y).2.2 t ht 1 (by norm_num)
  rw [(segment_spec h x y).2.1] at hs
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hs
  simpa only [neg_sub] using hs

/-- CAT(0) comparison applies to any point with the prescribed division
    distances, rather than just to the initially chosen segment. -/
theorem eq_segment_of_dist (h : CATZero X) {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    p = segment h x y t := by
  have hc := segment_cn h x y p ht
  rw [dist_comm p x, hx, hy] at hc
  have hz : dist p (segment h x y t) ^ 2 ≤ 0 := by nlinarith [hc]
  have hn : 0 ≤ dist p (segment h x y t) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

theorem cn_of_dist (h : CATZero X) {x y p : X} (z : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hx : dist x p = t * dist x y)
    (hy : dist p y = (1 - t) * dist x y) :
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2 := by
  rw [eq_segment_of_dist h ht hx hy]
  exact segment_cn h x y z ht

/-- Metric midpoint, available without completeness or properness. -/
def mid (h : CATZero X) (x y : X) : X := segment h x y (1 / 2)

theorem dist_left_mid (h : CATZero X) (x y : X) :
    dist x (mid h x y) = dist x y / 2 := by
  simpa [mid, div_eq_mul_inv, mul_comm] using segment_left h x y (t := 1 / 2) (by norm_num)

theorem dist_mid_right (h : CATZero X) (x y : X) :
    dist (mid h x y) y = dist x y / 2 := by
  have hs := segment_right h x y (t := 1 / 2) (by norm_num)
  norm_num at hs
  simpa [mid, div_eq_mul_inv, mul_comm] using hs

theorem mid_cn (h : CATZero X) (x y z : X) :
    dist z (mid h x y) ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have hc := segment_cn h x y z (t := 1 / 2) (by norm_num)
  dsimp [mid]
  linarith [hc]

/-- Source Lemma `energy:quadrilateral`, with its midpoint error retained. -/
theorem quadrilateral (h : CATZero X) (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 + 4 * dist (mid h a c) (mid h b d) ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have hb := mid_cn h a c b
  have hd := mid_cn h a c d
  have hm := mid_cn h b d (mid h a c)
  rw [dist_comm b (mid h a c), dist_comm b a] at hb
  rw [dist_comm d (mid h a c), dist_comm d c] at hd
  linarith

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction

/-- The metric description of nonnegative radial dilations in a Euclidean
cone, with the angular cosine eliminated by polarization. No linear or
associative addition is included. -/
structure ConeData (X : Type*) [MetricSpace X] where
  vertex : X
  scale : ℝ → X → X
  scale_zero : ∀ x, scale 0 x = vertex
  scale_one : ∀ x, scale 1 x = x
  radial_metric : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ x y : X,
    dist (scale r x) (scale s y) ^ 2 =
      (r ^ 2 - r * s) * dist vertex x ^ 2 +
      (s ^ 2 - r * s) * dist vertex y ^ 2 + r * s * dist x y ^ 2

namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

def normSq (x : X) : ℝ := dist T.vertex x ^ 2

def pairing (x y : X) : ℝ := (T.normSq x + T.normSq y - dist x y ^ 2) / 2

theorem normSq_nonneg (x : X) : 0 ≤ T.normSq x := sq_nonneg _

theorem pairing_comm (x y : X) : T.pairing x y = T.pairing y x := by
  simp only [pairing, dist_comm x y]
  ring

@[simp] theorem pairing_self (x : X) : T.pairing x x = T.normSq x := by
  simp [pairing]

@[simp] theorem normSq_vertex : T.normSq T.vertex = 0 := by simp [normSq]

@[simp] theorem pairing_vertex (x : X) : T.pairing T.vertex x = 0 := by
  simp [pairing, normSq]

theorem dist_sq (x y : X) :
    dist x y ^ 2 = T.normSq x + T.normSq y - 2 * T.pairing x y := by
  dsimp [pairing]
  ring

theorem normSq_scale {r : ℝ} (hr : 0 ≤ r) (x : X) :
    T.normSq (T.scale r x) = r ^ 2 * T.normSq x := by
  have hc := T.radial_metric r 0 hr (by norm_num) x x
  simpa [T.scale_zero, normSq, dist_comm] using hc

theorem pairing_scale {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x y : X) :
    T.pairing (T.scale r x) (T.scale s y) = r * s * T.pairing x y := by
  unfold pairing
  rw [T.normSq_scale hr, T.normSq_scale hs, T.radial_metric r s hr hs]
  dsimp [normSq]
  ring

theorem pairing_scale_left {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    T.pairing (T.scale r x) y = r * T.pairing x y := by
  simpa [T.scale_one] using T.pairing_scale hr (show (0 : ℝ) ≤ 1 by norm_num) x y

theorem pairing_scale_right {r : ℝ} (hr : 0 ≤ r) (x y : X) :
    T.pairing x (T.scale r y) = r * T.pairing x y := by
  rw [T.pairing_comm, T.pairing_scale_left hr, T.pairing_comm y x]

/-- In a CAT(0) Euclidean cone, comparison towards the vertex is an equality.
The reverse bound is obtained by comparing towards twice the division point;
no flat-sector theorem is assumed. -/
theorem normSq_segment (h : CATZero X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.normSq (CATZero.segment h x y t) =
      (1 - t) * T.normSq x + t * T.normSq y - t * (1 - t) * dist x y ^ 2 := by
  let p := CATZero.segment h x y t
  have hp : p = CATZero.segment h x y t := rfl
  have hleft := CATZero.segment_left h x y ht
  have hright := CATZero.segment_right h x y ht
  have lower := CATZero.segment_cn h x y T.vertex ht
  have upper := CATZero.segment_cn h x y (T.scale 2 p) ht
  have hpp := T.radial_metric 2 1 (by norm_num) (by norm_num) p p
  have hpx := T.radial_metric 2 1 (by norm_num) (by norm_num) p x
  have hpy := T.radial_metric 2 1 (by norm_num) (by norm_num) p y
  simp only [T.scale_one, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hpp
  simp only [T.scale_one] at hpx hpy
  rw [dist_comm p x, hp, hleft] at hpx
  rw [hp, hright] at hpy
  change T.normSq p ≤ _ at lower
  change dist (T.scale 2 p) p ^ 2 ≤ _ at upper
  rw [hpp, hpx, hpy] at upper
  dsimp only [normSq, p] at *
  nlinarith [lower, upper]


@[simp] theorem normSq_eq_zero (x : X) : T.normSq x = 0 ↔ x = T.vertex := by
  simp [normSq, dist_eq_zero, eq_comm]

@[simp] theorem scale_vertex {r : ℝ} (hr : 0 ≤ r) :
    T.scale r T.vertex = T.vertex := by
  apply (T.normSq_eq_zero _).mp
  rw [T.normSq_scale hr, T.normSq_vertex, mul_zero]

theorem scale_mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : X) :
    T.scale r (T.scale s x) = T.scale (r * s) x := by
  have hd := T.dist_sq (T.scale r (T.scale s x)) (T.scale (r * s) x)
  rw [T.normSq_scale hr, T.normSq_scale hs, T.normSq_scale (mul_nonneg hr hs),
    T.pairing_scale hr (mul_nonneg hr hs), T.pairing_scale_left hs,
    T.pairing_self] at hd
  apply dist_eq_zero.mp
  nlinarith [sq_nonneg (dist (T.scale r (T.scale s x)) (T.scale (r * s) x))]

/-- Scalar-product concavity, derived directly from CN and radial equality. -/
theorem pairing_segment (h : CATZero X) (w x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * T.pairing w x + t * T.pairing w y ≤
      T.pairing w (CATZero.segment h x y t) := by
  have hc := CATZero.segment_cn h x y w ht
  unfold pairing
  rw [T.normSq_segment h x y ht]
  nlinarith [hc]

/-- The manuscript's two-vector cone addition (not an associative operation). -/
def add (h : CATZero X) (x y : X) : X := T.scale 2 (CATZero.mid h x y)

theorem normSq_mid (h : CATZero X) (x y : X) :
    T.normSq (CATZero.mid h x y) =
      (T.normSq x + T.normSq y) / 2 - dist x y ^ 2 / 4 := by
  have hm := T.normSq_segment h x y (t := 1 / 2) (by norm_num)
  change T.normSq (CATZero.mid h x y) = _ at hm
  linarith

theorem normSq_add (h : CATZero X) (x y : X) :
    T.normSq (T.add h x y) = T.normSq x + T.normSq y + 2 * T.pairing x y := by
  unfold add
  rw [T.normSq_scale (by norm_num), T.normSq_mid h, T.dist_sq x y]
  ring

theorem pairing_add_left (h : CATZero X) (x y : X) :
    T.pairing x (T.add h x y) = T.normSq x + T.pairing x y := by
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  unfold pairing
  rw [T.normSq_mid h, CATZero.dist_left_mid h]
  ring

theorem pairing_add_right (h : CATZero X) (x y : X) :
    T.pairing y (T.add h x y) = T.pairing x y + T.normSq y := by
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  unfold pairing
  rw [T.normSq_mid h, dist_comm y (CATZero.mid h x y), CATZero.dist_mid_right h]
  ring

/-- Source Equation `geom:sum-concavity`. -/
theorem pairing_add (h : CATZero X) (w x y : X) :
    T.pairing w x + T.pairing w y ≤ T.pairing w (T.add h x y) := by
  have hc := T.pairing_segment h w x y (t := 1 / 2) (by norm_num)
  change (1 - (1 / 2 : ℝ)) * T.pairing w x + (1 / 2 : ℝ) * T.pairing w y ≤
    T.pairing w (CATZero.mid h x y) at hc
  unfold add
  rw [T.pairing_scale_right (by norm_num)]
  linarith

/-- Normalized antipodal vectors sum to the cone vertex. -/
theorem add_antipodes (h : CATZero X) {c d : X}
    (hc : T.normSq c = 1) (hd : T.normSq d = 1)
    (hcd : T.pairing c d = -1) : T.add h c d = T.vertex := by
  apply (T.normSq_eq_zero _).mp
  rw [T.normSq_add h, hc, hd, hcd]
  norm_num

/-- The polar inequality of an isometrically embedded line. -/
theorem antipodal_pairing (h : CATZero X) {c d : X}
    (hc : T.normSq c = 1) (hd : T.normSq d = 1)
    (hcd : T.pairing c d = -1) (x : X) :
    T.pairing c x + T.pairing d x ≤ 0 := by
  have ha := T.pairing_add h x c d
  rw [T.add_antipodes h hc hd hcd, T.pairing_comm x T.vertex,
    T.pairing_vertex, T.pairing_comm x c, T.pairing_comm x d] at ha
  exact ha


@[simp] theorem add_vertex (h : CATZero X) (x : X) :
    T.add h x T.vertex = x := by
  have hn := T.normSq_add h x T.vertex
  have hp := T.pairing_add_left h x T.vertex
  rw [T.pairing_comm x T.vertex, T.pairing_vertex] at hn hp
  rw [T.normSq_vertex] at hn
  have hd := T.dist_sq x (T.add h x T.vertex)
  rw [hn, hp] at hd
  symm
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := T.add h x T.vertex)])

/-- Equal-length opposite points of a cone. The zero pair is permitted. -/
def Opposite (c d : X) : Prop :=
  T.normSq c = T.normSq d ∧ T.pairing c d = -T.normSq c

theorem Opposite.symm {c d : X} (hop : T.Opposite c d) : T.Opposite d c := by
  refine ⟨hop.1.symm, ?_⟩
  rw [T.pairing_comm, hop.2, hop.1]

theorem add_opposite (h : CATZero X) {c d : X} (hop : T.Opposite c d) :
    T.add h c d = T.vertex := by
  apply (T.normSq_eq_zero _).mp
  rw [T.normSq_add h, hop.2, ← hop.1]
  ring

theorem opposite_pairing (h : CATZero X) {c d : X} (hop : T.Opposite c d) (x : X) :
    T.pairing c x + T.pairing d x ≤ 0 := by
  have ha := T.pairing_add h x c d
  rw [T.add_opposite h hop, T.pairing_comm x T.vertex, T.pairing_vertex,
    T.pairing_comm x c, T.pairing_comm x d] at ha
  exact ha

/-- The zero set of the sum of the two Busemann coordinates of an axis.
All splitting identities used below are proved from CN, not assumed. -/
def Parallel (c d x : X) : Prop := T.pairing c x + T.pairing d x = 0

theorem Parallel.symm {c d x : X} (hx : T.Parallel c d x) : T.Parallel d c x := by
  unfold Parallel at *
  linarith

def translate (h : CATZero X) (c : X) (t : ℝ) (x : X) : X :=
  T.add h x (T.scale t c)

theorem normSq_translate (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.normSq (T.translate h c t x) =
      T.normSq x + t ^ 2 * T.normSq c + 2 * t * T.pairing c x := by
  unfold translate
  rw [T.normSq_add h, T.normSq_scale ht, T.pairing_scale_right ht,
    T.pairing_comm x c]
  ring

theorem pairing_translate_base (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing x (T.translate h c t x) = T.normSq x + t * T.pairing c x := by
  unfold translate
  rw [T.pairing_add_left h, T.pairing_scale_right ht, T.pairing_comm x c]

theorem pairing_translate_axis (h : CATZero X) (c x : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing c (T.translate h c t x) = T.pairing c x + t * T.normSq c := by
  rcases eq_or_lt_of_le ht with he | hpos
  · subst t
    simp [translate, T.scale_zero, T.add_vertex]
  · have hp := T.pairing_add_right h x (T.scale t c)
    rw [T.pairing_scale_left ht, T.pairing_scale_right ht, T.normSq_scale ht,
      T.pairing_comm x c] at hp
    change t * T.pairing c (T.translate h c t x) = _ at hp
    nlinarith

theorem pairing_translate_ge (h : CATZero X) (c x w : X) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing w x + t * T.pairing w c ≤ T.pairing w (T.translate h c t x) := by
  have hp := T.pairing_add h w x (T.scale t c)
  rwa [T.pairing_scale_right ht] at hp

/-- Translating towards either end of an axis preserves its parallel set. -/
theorem parallel_translate (h : CATZero X) {c d x : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) {t : ℝ} (ht : 0 ≤ t) :
    T.Parallel c d (T.translate h c t x) := by
  have hz := T.opposite_pairing h hop (T.translate h c t x)
  have hp := T.pairing_translate_ge h c x d ht
  rw [T.pairing_comm d c, hop.2] at hp
  unfold Parallel at hx ⊢
  rw [T.pairing_translate_axis h c x ht] at hz ⊢
  nlinarith

/-- The two cone translations are inverse on the parallel set. -/
theorem translate_inverse (h : CATZero X) {c d x : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) {t : ℝ} (ht : 0 ≤ t) :
    T.translate h d t (T.translate h c t x) = x := by
  have hyp := T.parallel_translate h hop hx ht
  have hyc := T.pairing_translate_axis h c x ht
  have hy := T.normSq_translate h c x ht
  have hz := T.normSq_translate h d (T.translate h c t x) ht
  have hzx := T.pairing_translate_ge h d (T.translate h c t x) x ht
  rw [T.pairing_translate_base h c x ht, T.pairing_comm x d] at hzx
  have hd := T.dist_sq x (T.translate h d t (T.translate h c t x))
  unfold Parallel at hx hyp
  rw [← hop.1] at hz
  have hnorm : T.normSq (T.translate h d t (T.translate h c t x)) = T.normSq x := by
    nlinarith
  rw [hnorm] at hd
  symm
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := x) (y := T.translate h d t (T.translate h c t x))]

/-- Exact scalar-product translation formula on the parallel set. It is the
needed parallel-set splitting identity, proved without a product theorem. -/
theorem pairing_translate (h : CATZero X) {c d x y : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) (hy : T.Parallel c d y) {t : ℝ} (ht : 0 ≤ t) :
    T.pairing x (T.translate h c t y) = T.pairing x y + t * T.pairing c x := by
  have hlo := T.pairing_translate_ge h c y x ht
  have hhi := T.pairing_translate_ge h d (T.translate h c t y) x ht
  rw [T.translate_inverse h hop hy ht, T.pairing_comm x d] at hhi
  rw [T.pairing_comm x c] at hlo
  unfold Parallel at hx
  nlinarith


theorem add_comm (h : CATZero X) (x y : X) : T.add h x y = T.add h y x := by
  have hm : CATZero.mid h y x = CATZero.mid h x y := by
    apply CATZero.eq_segment_of_dist h (t := 1 / 2) (by norm_num)
    · rw [dist_comm x (CATZero.mid h y x), CATZero.dist_mid_right h, dist_comm y x]
      ring
    · rw [dist_comm (CATZero.mid h y x) y, CATZero.dist_left_mid h, dist_comm y x]
      ring
  unfold add
  rw [hm]

theorem pairing_translates_same (h : CATZero X) {c d x y : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) (hy : T.Parallel c d y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T.pairing (T.translate h c s x) (T.translate h c t y) =
      T.pairing x y + s * T.pairing c y + t * T.pairing c x +
        s * t * T.normSq c := by
  rw [T.pairing_translate h hop (T.parallel_translate h hop hx hs) hy ht,
    T.pairing_comm (T.translate h c s x) y, T.pairing_translate h hop hy hx hs,
    T.pairing_translate_axis h c x hs, T.pairing_comm y x]
  ring

theorem pairing_translates_opposite (h : CATZero X) {c d x y : X}
    (hop : T.Opposite c d) (hx : T.Parallel c d x) (hy : T.Parallel c d y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    T.pairing (T.translate h c s x) (T.translate h d t y) =
      T.pairing x y + s * T.pairing c y - t * T.pairing c x -
        s * t * T.normSq c := by
  have hpx := T.parallel_translate h hop hx hs
  have hc := T.pairing_translate_axis h c x hs
  rw [T.pairing_translate h (hop.symm T) (hpx.symm T) (hy.symm T) ht,
    T.pairing_comm (T.translate h c s x) y, T.pairing_translate h hop hy hx hs,
    T.pairing_comm y x]
  unfold Parallel at hpx
  nlinarith

/-- Opposite orthogonal pairs have opposite cone sums. This is a small
flat-square rigidity statement, using the proved translation identity. -/
theorem opposite_add_of_orthogonal (h : CATZero X) {u u' v v' : X}
    (hu : T.Opposite u u') (hv : T.Opposite v v')
    (huv : T.pairing u v = 0) (huv' : T.pairing u v' = 0)
    (hu'v : T.pairing u' v = 0) (hu'v' : T.pairing u' v' = 0) :
    T.Opposite (T.add h u v) (T.add h u' v') := by
  have hpv : T.Parallel u u' v := by simp [Parallel, huv, hu'v]
  have hpv' : T.Parallel u u' v' := by simp [Parallel, huv', hu'v']
  have hp := T.pairing_translates_opposite h hu hpv hpv'
    (s := 1) (t := 1) (by norm_num) (by norm_num)
  simp only [translate, T.scale_one, one_mul, mul_one, huv, huv', hv.2,
    T.add_comm h v u, T.add_comm h v' u'] at hp
  constructor
  · rw [T.normSq_add h, T.normSq_add h, huv, hu'v', hu.1, hv.1]
  · rw [hp, T.normSq_add h, huv]
    ring

/-- Unit vectors satisfy the lower Cauchy bound without any ambient linear
structure. This is just the triangle inequality of the cone. -/
theorem pairing_unit_lower {x y : X} (hx : T.normSq x = 1) (hy : T.normSq y = 1) :
    -1 ≤ T.pairing x y := by
  have hnx : dist T.vertex x = 1 := by
    dsimp [normSq] at hx
    nlinarith [dist_nonneg (x := T.vertex) (y := x)]
  have hny : dist T.vertex y = 1 := by
    dsimp [normSq] at hy
    nlinarith [dist_nonneg (x := T.vertex) (y := y)]
  have hd := dist_triangle x T.vertex y
  rw [dist_comm x T.vertex, hnx, hny] at hd
  unfold pairing
  rw [hx, hy]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- Source Lemma `geom:antipodal`, in an algebraic form that avoids a
local-to-global theorem in the completed space of directions. -/
theorem exceptional_antipodes (h : CATZero X) {c d x y z : X}
    (hc : T.normSq c = 1) (hd : T.normSq d = 1)
    (hdy : T.pairing d y = 1 / 2) (hdx : T.pairing d x = 1 / 2)
    (hyz : T.Opposite y z) (hz : z = T.add h c x) : T.Opposite c d := by
  have hp := T.opposite_pairing h hyz d
  rw [T.pairing_comm y d, T.pairing_comm z d, hdy] at hp
  have hs := T.pairing_add h d c x
  rw [← hz, hdx, T.pairing_comm d c] at hs
  have hlo := T.pairing_unit_lower hc hd
  constructor
  · rw [hc, hd]
  · rw [hc]
    linarith


theorem eq_of_normSq_pairing {x y : X} (hn : T.normSq x = T.normSq y)
    (hp : T.normSq x ≤ T.pairing x y) : x = y := by
  have hd := T.dist_sq x y
  rw [← hn] at hd
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem pairing_add_add (h : CATZero X) (x y u v : X) :
    T.pairing x u + T.pairing x v + T.pairing y u + T.pairing y v ≤
      T.pairing (T.add h x y) (T.add h u v) := by
  have ha := T.pairing_add h (T.add h u v) x y
  have hx := T.pairing_add h x u v
  have hy := T.pairing_add h y u v
  rw [T.pairing_comm (T.add h u v) x, T.pairing_comm (T.add h u v) y,
    T.pairing_comm (T.add h u v) (T.add h x y)] at ha
  linarith

theorem add_eq_of_pairings (h : CATZero X) {x y u v : X}
    (hn : T.normSq (T.add h x y) = T.normSq (T.add h u v))
    (hp : T.normSq (T.add h x y) ≤
      T.pairing x u + T.pairing x v + T.pairing y u + T.pairing y v) :
    T.add h x y = T.add h u v :=
  T.eq_of_normSq_pairing hn (hp.trans (T.pairing_add_add h x y u v))

/-- The transverse-square conclusion used in the final obstruction. The
four original vectors are not assumed to lie in a plane or a vector space. -/
theorem opposite_cross_sums (h : CATZero X) {p q r s : X}
    (hnp : T.normSq p = 3 / 4) (hnq : T.normSq q = 3 / 4)
    (hnr : T.normSq r = 3 / 4) (hns : T.normSq s = 3 / 4)
    (hpq : T.pairing p q = -1 / 4) (hpr : T.pairing p r = -1 / 4)
    (hps : T.pairing p s = -1 / 4) (hqr : T.pairing q r = -1 / 4)
    (hqs : T.pairing q s = -1 / 4) (hrs : T.pairing r s = -1 / 4)
    (hop : T.Opposite (T.add h p q) (T.add h r s)) :
    T.Opposite (T.add h p r) (T.add h q s) := by
  let c := T.add h p q
  let d := T.add h r s
  change T.Opposite c d at hop
  have hc : T.normSq c = 1 := by simp [c, T.normSq_add, hnp, hnq, hpq]; norm_num
  have hd : T.normSq d = 1 := by simp [d, T.normSq_add, hnr, hns, hrs]; norm_num
  have hcp : T.pairing c p = 1 / 2 := by
    rw [T.pairing_comm]; dsimp [c]; rw [T.pairing_add_left, hnp, hpq]; norm_num
  have hcq : T.pairing c q = 1 / 2 := by
    rw [T.pairing_comm]; dsimp [c]; rw [T.pairing_add_right, hnq, hpq]; norm_num
  have hdr : T.pairing d r = 1 / 2 := by
    rw [T.pairing_comm]; dsimp [d]; rw [T.pairing_add_left, hnr, hrs]; norm_num
  have hds : T.pairing d s = 1 / 2 := by
    rw [T.pairing_comm]; dsimp [d]; rw [T.pairing_add_right, hns, hrs]; norm_num
  have hcr : T.pairing c r = -1 / 2 := by
    have hlo := T.pairing_add h r p q
    rw [T.pairing_comm r p, T.pairing_comm r q, hpr, hqr,
      T.pairing_comm r (T.add h p q)] at hlo
    have hhi := T.opposite_pairing h hop r
    rw [hdr] at hhi
    change _ ≤ T.pairing c r at hlo
    linarith
  have hcs : T.pairing c s = -1 / 2 := by
    have hlo := T.pairing_add h s p q
    rw [T.pairing_comm s p, T.pairing_comm s q, hps, hqs,
      T.pairing_comm s (T.add h p q)] at hlo
    have hhi := T.opposite_pairing h hop s
    rw [hds] at hhi
    change _ ≤ T.pairing c s at hlo
    linarith
  have hdp : T.pairing d p = -1 / 2 := by
    have hlo := T.pairing_add h p r s
    rw [hpr, hps, T.pairing_comm p (T.add h r s)] at hlo
    have hhi := T.opposite_pairing h hop p
    rw [hcp] at hhi
    change _ ≤ T.pairing d p at hlo
    linarith
  have hdq : T.pairing d q = -1 / 2 := by
    have hlo := T.pairing_add h q r s
    rw [hqr, hqs, T.pairing_comm q (T.add h r s)] at hlo
    have hhi := T.opposite_pairing h hop q
    rw [hcq] at hhi
    change _ ≤ T.pairing d q at hlo
    linarith
  have hpp : T.Parallel c d p := by norm_num [Parallel, hcp, hdp]
  have hpq' : T.Parallel c d q := by norm_num [Parallel, hcq, hdq]
  have hpr' : T.Parallel c d r := by norm_num [Parallel, hcr, hdr]
  have hps' : T.Parallel c d s := by norm_num [Parallel, hcs, hds]
  let u := T.translate h d (1 / 2) p
  let u' := T.translate h d (1 / 2) q
  let v := T.translate h c (1 / 2) r
  let v' := T.translate h c (1 / 2) s
  have hnu : T.normSq u = 1 / 2 := by
    dsimp [u]; rw [T.normSq_translate h d p (by norm_num), hnp, hd, hdp]; norm_num
  have hnu' : T.normSq u' = 1 / 2 := by
    dsimp [u']; rw [T.normSq_translate h d q (by norm_num), hnq, hd, hdq]; norm_num
  have hnv : T.normSq v = 1 / 2 := by
    dsimp [v]; rw [T.normSq_translate h c r (by norm_num), hnr, hc, hcr]; norm_num
  have hnv' : T.normSq v' = 1 / 2 := by
    dsimp [v']; rw [T.normSq_translate h c s (by norm_num), hns, hc, hcs]; norm_num
  have huu' : T.pairing u u' = -1 / 2 := by
    dsimp [u, u']
    rw [T.pairing_translates_same h (hop.symm T) (hpp.symm T) (hpq'.symm T)
      (by norm_num) (by norm_num), hpq, hdp, hdq, hd]
    norm_num
  have hvv' : T.pairing v v' = -1 / 2 := by
    dsimp [v, v']
    rw [T.pairing_translates_same h hop hpr' hps' (by norm_num) (by norm_num),
      hrs, hcr, hcs, hc]
    norm_num
  have huv : T.pairing u v = 0 := by
    dsimp [u, v]
    rw [T.pairing_translates_opposite h (hop.symm T) (hpp.symm T) (hpr'.symm T)
      (by norm_num) (by norm_num), hpr, hdp, hdr, hd]
    norm_num
  have huv' : T.pairing u v' = 0 := by
    dsimp [u, v']
    rw [T.pairing_translates_opposite h (hop.symm T) (hpp.symm T) (hps'.symm T)
      (by norm_num) (by norm_num), hps, hdp, hds, hd]
    norm_num
  have hu'v : T.pairing u' v = 0 := by
    dsimp [u', v]
    rw [T.pairing_translates_opposite h (hop.symm T) (hpq'.symm T) (hpr'.symm T)
      (by norm_num) (by norm_num), hqr, hdq, hdr, hd]
    norm_num
  have hu'v' : T.pairing u' v' = 0 := by
    dsimp [u', v']
    rw [T.pairing_translates_opposite h (hop.symm T) (hpq'.symm T) (hps'.symm T)
      (by norm_num) (by norm_num), hqs, hdq, hds, hd]
    norm_num
  have hu : T.Opposite u u' := by constructor <;> norm_num [hnu, hnu', huu']
  have hv : T.Opposite v v' := by constructor <;> norm_num [hnv, hnv', hvv']
  have ha : T.add h p r = T.add h u v := by
    apply T.add_eq_of_pairings h
    · norm_num [T.normSq_add, hnp, hnr, hpr, hnu, hnv, huv]
    · have hpu := T.pairing_translate h (hop.symm T) (hpp.symm T) (hpp.symm T)
        (t := 1 / 2) (by norm_num)
      have hpv := T.pairing_translate h hop hpp hpr' (t := 1 / 2) (by norm_num)
      have hru := T.pairing_translate h (hop.symm T) (hpr'.symm T) (hpp.symm T)
        (t := 1 / 2) (by norm_num)
      have hrv := T.pairing_translate h hop hpr' hpr' (t := 1 / 2) (by norm_num)
      change T.pairing p u = _ at hpu
      change T.pairing p v = _ at hpv
      change T.pairing r u = _ at hru
      change T.pairing r v = _ at hrv
      rw [T.normSq_add, hnp, hnr, hpr, hpu, hpv, hru, hrv,
        T.pairing_self, T.pairing_self, hnp, hdp, hpr, hcp, T.pairing_comm r p,
        hpr, hdr, hnr, hcr]
      norm_num
  have hb : T.add h q s = T.add h u' v' := by
    apply T.add_eq_of_pairings h
    · norm_num [T.normSq_add, hnq, hns, hqs, hnu', hnv', hu'v']
    · have hqu := T.pairing_translate h (hop.symm T) (hpq'.symm T) (hpq'.symm T)
        (t := 1 / 2) (by norm_num)
      have hqv := T.pairing_translate h hop hpq' hps' (t := 1 / 2) (by norm_num)
      have hsu := T.pairing_translate h (hop.symm T) (hps'.symm T) (hpq'.symm T)
        (t := 1 / 2) (by norm_num)
      have hsv := T.pairing_translate h hop hps' hps' (t := 1 / 2) (by norm_num)
      change T.pairing q u' = _ at hqu
      change T.pairing q v' = _ at hqv
      change T.pairing s u' = _ at hsu
      change T.pairing s v' = _ at hsv
      rw [T.normSq_add, hnq, hns, hqs, hqu, hqv, hsu, hsv,
        T.pairing_self, T.pairing_self, hnq, hdq, hqs, hcq, T.pairing_comm s q,
        hqs, hds, hns, hcs]
      norm_num
  rw [ha, hb]
  exact T.opposite_add_of_orthogonal h hu hv huv huv' hu'v hu'v'


/-- Final algebraic contradiction in Proposition `prop:no-configuration`.
The five line indices are AB, AC, AD, BC, BD, respectively. All geometric
input here is explicit; no Hilbert-space or associativity assumption is used. -/
theorem five_line_fans_contradiction (h : CATZero X) (ℓ : Fin 5 → X)
    (hn : ∀ i, T.normSq (ℓ i) = 3 / 4)
    (hp : ∀ i j, i ≠ j → T.pairing (ℓ i) (ℓ j) = -1 / 4)
    (hA : T.add h (ℓ 0) (ℓ 1) = T.add h (ℓ 1) (ℓ 2))
    (hB : T.add h (ℓ 0) (ℓ 3) = T.add h (ℓ 3) (ℓ 4))
    (hop : T.Opposite (T.add h (ℓ 1) (ℓ 3)) (T.add h (ℓ 2) (ℓ 4))) : False := by
  have hcross := T.opposite_cross_sums h (hn 1) (hn 3) (hn 2) (hn 4)
    (hp 1 3 (by decide)) (hp 1 2 (by decide)) (hp 1 4 (by decide))
    (hp 3 2 (by decide)) (hp 3 4 (by decide)) (hp 2 4 (by decide)) hop
  have hnorm : T.normSq (T.add h (ℓ 1) (ℓ 2)) = 1 := by
    rw [T.normSq_add, hn 1, hn 2, hp 1 2 (by decide)]
    norm_num
  have hneg := hcross.2
  rw [hnorm] at hneg
  have hpos := T.pairing_add_add h (ℓ 0) (ℓ 1) (ℓ 0) (ℓ 3)
  rw [T.pairing_self, hn 0, hp 0 3 (by decide), hp 1 0 (by decide),
    hp 1 3 (by decide), hA, hB] at hpos
  linarith

end ConeData
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/TangentRay.lean
section

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

theorem segment_dist (h : CATZero X) (x y : X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h x y s) (segment h x y t) = |s - t| * dist x y :=
  (segment_spec h x y).2.2 s hs t ht

theorem segment_mul (h : CATZero X) (x y : X) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segment h x (segment h x y t) s = segment h x y (s * t) := by
  have hst : s * t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 ht.1, by nlinarith [ht.2, mul_nonneg (sub_nonneg.mpr hs.2) ht.1]⟩
  symm
  apply eq_segment_of_dist h hs
  · rw [segment_left h x y hst, segment_left h x y ht]
    ring
  · rw [segment_dist h x y hst ht, segment_left h x y ht,
      abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) ht.1])]
    ring

/-- Radial contraction, used in the construction of the tangent pseudometric. -/
theorem radial_contraction (h : CATZero X) (o x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (segment h o x t) (segment h o y t) ≤ t * dist x y := by
  have ha := segment_cn h o y (segment h o x t) ht
  have hb := segment_cn h o x y ht
  rw [dist_comm (segment h o x t) o, segment_left h o x ht,
    dist_comm (segment h o x t) y] at ha
  rw [dist_comm y o, dist_comm y x] at hb
  have hab : dist (segment h o x t) (segment h o y t) ^ 2 ≤ t ^ 2 * dist x y ^ 2 := by
    nlinarith [mul_nonneg ht.1
      (show 0 ≤ (1 - t) * dist o y ^ 2 + t * dist x y ^ 2 -
        t * (1 - t) * dist o x ^ 2 - dist y (segment h o x t) ^ 2 by linarith)]
  nlinarith [dist_nonneg (x := segment h o x t) (y := segment h o y t),
    mul_nonneg ht.1 (dist_nonneg (x := x) (y := y))]

/-- A comparison scalar product at two positive positions on radial segments.
Its supremum as the positions decrease is the tangent scalar product. -/
def radialPairing (h : CATZero X) (o x y : X) (a b : ℝ) : ℝ :=
  (a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 -
    dist (segment h o x a) (segment h o y b) ^ 2) / (2 * a * b)

theorem radialPairing_comm (h : CATZero X) (o x y : X) (a b : ℝ) :
    radialPairing h o x y a b = radialPairing h o y x b a := by
  unfold radialPairing
  rw [dist_comm (segment h o x a) (segment h o y b)]
  ring

theorem radialPairing_lower (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    -(dist o x * dist o y) ≤ radialPairing h o x y a b := by
  have hd := dist_triangle (segment h o x a) o (segment h o y b)
  rw [dist_comm (segment h o x a) o, segment_left h o x ⟨ha.1.le, ha.2⟩,
    segment_left h o y ⟨hb.1.le, hb.2⟩] at hd
  unfold radialPairing
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) ha.1) hb.1)).mpr
  have hn := dist_nonneg (x := segment h o x a) (y := segment h o y b)
  have hs : dist (segment h o x a) (segment h o y b) ^ 2 ≤
      (a * dist o x + b * dist o y) ^ 2 := by
    nlinarith [hd, hn]
  nlinarith [hs]

theorem radialPairing_upper (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a b ≤ dist o x * dist o y := by
  have hdx := dist_triangle o (segment h o y b) (segment h o x a)
  have hdy := dist_triangle o (segment h o x a) (segment h o y b)
  rw [segment_left h o x ⟨ha.1.le, ha.2⟩, segment_left h o y ⟨hb.1.le, hb.2⟩,
    dist_comm (segment h o y b) (segment h o x a)] at hdx
  rw [segment_left h o x ⟨ha.1.le, ha.2⟩, segment_left h o y ⟨hb.1.le, hb.2⟩] at hdy
  unfold radialPairing
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) ha.1) hb.1)).mpr
  have hs : (a * dist o x - b * dist o y) ^ 2 ≤
      dist (segment h o x a) (segment h o y b) ^ 2 := by
    have hp := mul_nonneg
      (show 0 ≤ dist (segment h o x a) (segment h o y b) -
        (a * dist o x - b * dist o y) by linarith)
      (show 0 ≤ dist (segment h o x a) (segment h o y b) +
        (a * dist o x - b * dist o y) by linarith)
    nlinarith
  nlinarith [hs]

/-- Comparison products increase when either point moves towards the base. -/
theorem radialPairing_antitone_left (h : CATZero X) (o x y : X)
    {a a' b : ℝ} (ha : 0 < a) (haa : a ≤ a') (ha' : a' ≤ 1)
    (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a' b ≤ radialPairing h o x y a b := by
  have hap : 0 < a' := lt_of_lt_of_le ha haa
  have ht : a / a' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos ha hap).le, (div_le_one hap).mpr haa⟩
  have hc := segment_cn h o (segment h o x a') (segment h o y b) ht
  rw [segment_mul h o x ht ⟨hap.le, ha'⟩, div_mul_cancel₀ a hap.ne',
    dist_comm (segment h o y b) o, segment_left h o y ⟨hb.1.le, hb.2⟩,
    segment_left h o x ⟨hap.le, ha'⟩,
    dist_comm (segment h o y b) (segment h o x a),
    dist_comm (segment h o y b) (segment h o x a')] at hc
  unfold radialPairing
  apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hap) hb.1)
    (mul_pos (mul_pos (by norm_num) ha) hb.1)).mpr
  have hc' := mul_le_mul_of_nonneg_left hc hap.le
  field_simp at hc'
  nlinarith [mul_nonneg hb.1.le (sub_nonneg.mpr hc')]

theorem radialPairing_antitone_right (h : CATZero X) (o x y : X)
    {a b b' : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hb : 0 < b) (hbb : b ≤ b') (hb' : b' ≤ 1) :
    radialPairing h o x y a b' ≤ radialPairing h o x y a b := by
  rw [radialPairing_comm h o x y a b', radialPairing_comm h o x y a b]
  exact radialPairing_antitone_left h o y x hb hbb hb' ha

/-- Definition by bounded supremum, so no completeness of the ambient CAT(0)
space is required to form comparison products in its tangent cone. -/
def tangentPairing (h : CATZero X) (o x y : X) : ℝ :=
  sSup {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
    v = radialPairing h o x y a b}

theorem tangentPairing_set_nonempty (h : CATZero X) (o x y : X) :
    Set.Nonempty {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
      v = radialPairing h o x y a b} :=
  ⟨_, 1, by norm_num, 1, by norm_num, rfl⟩

theorem tangentPairing_set_bddAbove (h : CATZero X) (o x y : X) :
    BddAbove {v | ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∃ b ∈ Set.Ioc (0 : ℝ) 1,
      v = radialPairing h o x y a b} := by
  refine ⟨dist o x * dist o y, ?_⟩
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact radialPairing_upper h o x y ha hb

theorem radialPairing_le_tangentPairing (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hb : b ∈ Set.Ioc (0 : ℝ) 1) :
    radialPairing h o x y a b ≤ tangentPairing h o x y :=
  le_csSup (tangentPairing_set_bddAbove h o x y) ⟨a, ha, b, hb, rfl⟩

theorem tangentPairing_upper (h : CATZero X) (o x y : X) :
    tangentPairing h o x y ≤ dist o x * dist o y := by
  apply csSup_le (tangentPairing_set_nonempty h o x y)
  rintro v ⟨a, ha, b, hb, rfl⟩
  exact radialPairing_upper h o x y ha hb

theorem tangentPairing_lower (h : CATZero X) (o x y : X) :
    -(dist o x * dist o y) ≤ tangentPairing h o x y :=
  (radialPairing_lower h o x y (a := 1) (b := 1) (by norm_num) (by norm_num)).trans
    (radialPairing_le_tangentPairing h o x y (by norm_num) (by norm_num))

theorem tangentPairing_comm (h : CATZero X) (o x y : X) :
    tangentPairing h o x y = tangentPairing h o y x := by
  unfold tangentPairing
  congr 1
  ext v
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩
  · exact ⟨b, hb, a, ha, radialPairing_comm h o x y a b⟩
  · exact ⟨b, hb, a, ha, radialPairing_comm h o y x a b⟩

theorem tangentPairing_self (h : CATZero X) (o x : X) :
    tangentPairing h o x x = dist o x ^ 2 := by
  apply le_antisymm
  · simpa only [pow_two] using tangentPairing_upper h o x x
  · have hl := radialPairing_le_tangentPairing h o x x (a := 1) (b := 1)
      (by norm_num) (by norm_num)
    simpa [radialPairing] using hl

theorem tangentPairing_vertex (h : CATZero X) (o x : X) :
    tangentPairing h o o x = 0 := by
  have hl := tangentPairing_lower h o o x
  have hu := tangentPairing_upper h o o x
  simp only [dist_self, zero_mul, neg_zero] at hl hu
  exact le_antisymm hu hl

open Filter Topology

theorem radialPairing_tendsto (h : CATZero X) (o x y : X)
    {ι : Type*} {F : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a F (𝓝 0)) (hb : Tendsto b F (𝓝 0))
    (hap : ∀ᶠ i in F, 0 < a i) (hbp : ∀ᶠ i in F, 0 < b i) :
    Tendsto (fun i => radialPairing h o x y (a i) (b i)) F
      (𝓝 (tangentPairing h o x y)) := by
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨w, ⟨a', ha', b', hb', rfl⟩, hvw⟩ :=
      exists_lt_of_lt_csSup (tangentPairing_set_nonempty h o x y) hv
    filter_upwards [hap, hbp, ha.eventually (gt_mem_nhds ha'.1),
      hb.eventually (gt_mem_nhds hb'.1)] with i hai hbi hai' hbi'
    exact hvw.trans_le ((radialPairing_antitone_left h o x y hai hai'.le ha'.2 hb').trans
      (radialPairing_antitone_right h o x y ⟨hai, hai'.le.trans ha'.2⟩
        hbi hbi'.le hb'.2))
  · intro v hv
    filter_upwards [hap, hbp, ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hai hbi hai' hbi'
    exact (radialPairing_le_tangentPairing h o x y ⟨hai, hai'.le⟩ ⟨hbi, hbi'.le⟩).trans_lt hv

/-- Distance between formal nonnegative multiples of two radial directions. -/
def tangentDist (h : CATZero X) (o x y : X) (r s : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
    2 * r * s * tangentPairing h o x y)

theorem tangentDist_sq_nonneg (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * tangentPairing h o x y := by
  have hh := tangentPairing_upper h o x y
  nlinarith [mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hh),
    sq_nonneg (r * dist o x - s * dist o y)]

theorem tangentDist_sq (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist h o x y r s ^ 2 = r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * tangentPairing h o x y :=
  Real.sq_sqrt (tangentDist_sq_nonneg h o x y hr hs)

theorem tangentDist_comm (h : CATZero X) (o x y : X) (r s : ℝ) :
    tangentDist h o x y r s = tangentDist h o y x s r := by
  unfold tangentDist
  rw [tangentPairing_comm h o x y]
  congr 1
  ring

@[simp] theorem tangentDist_zero_left (h : CATZero X) (o x y : X) {s : ℝ}
    (hs : 0 ≤ s) : tangentDist h o x y 0 s = s * dist o y := by
  unfold tangentDist
  have he : (0 : ℝ) ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * 0 * s * tangentPairing h o x y = (s * dist o y) ^ 2 := by ring
  rw [he, Real.sqrt_sq (mul_nonneg hs dist_nonneg)]

@[simp] theorem tangentDist_zero_right (h : CATZero X) (o x y : X) {r : ℝ}
    (hr : 0 ≤ r) : tangentDist h o x y r 0 = r * dist o x := by
  rw [tangentDist_comm, tangentDist_zero_left h o y x hr]

theorem tangentDist_tendsto_pos (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * r)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y r s)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  have hts : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s
  have hp := radialPairing_tendsto h o x y htr hts
    (htp.mono fun _ hx => mul_pos hx hr) (htp.mono fun _ hx => mul_pos hx hs)
  have hl : Tendsto (fun t : ℝ => Real.sqrt
      (r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
        2 * r * s * radialPairing h o x y (t * r) (t * s))) (𝓝[>] 0)
      (𝓝 (tangentDist h o x y r s)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hp)).sqrt
  apply hl.congr'
  filter_upwards [htp] with t htp'
  unfold radialPairing
  have he : r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o y ^ 2 -
      2 * r * s * (( (t * r) ^ 2 * dist o x ^ 2 + (t * s) ^ 2 * dist o y ^ 2 -
        dist (segment h o x (t * r)) (segment h o y (t * s)) ^ 2) /
          (2 * (t * r) * (t * s))) =
      (dist (segment h o x (t * r)) (segment h o y (t * s)) / t) ^ 2 := by
    field_simp
    ring
  rw [he, Real.sqrt_sq (div_nonneg dist_nonneg htp'.le)]

theorem tangentDist_tendsto_zero_left (h : CATZero X) (o x y : X) {s : ℝ}
    (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * 0)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y 0 s)) := by
  rw [tangentDist_zero_left h o x y hs]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hts : Tendsto (fun t : ℝ => t * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const s
  apply tendsto_const_nhds.congr'
  filter_upwards [htp, hts.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t htp' hts'
  rw [mul_zero, (segment_spec h o x).1,
    segment_left h o y ⟨mul_nonneg htp'.le hs, hts'⟩]
  field_simp

theorem tangentDist_tendsto (h : CATZero X) (o x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => dist (segment h o x (t * r)) (segment h o y (t * s)) / t)
      (𝓝[>] 0) (𝓝 (tangentDist h o x y r s)) := by
  rcases eq_or_lt_of_le hr with he | hr
  · subst r
    exact tangentDist_tendsto_zero_left h o x y hs
  rcases eq_or_lt_of_le hs with he | hs
  · subst s
    simpa only [dist_comm, tangentDist_comm h o x y r 0] using
      tangentDist_tendsto_zero_left h o y x hr.le
  exact tangentDist_tendsto_pos h o x y hr hs

theorem tangentDist_triangle (h : CATZero X) (o x y z : X) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tangentDist h o x z r t ≤ tangentDist h o x y r s + tangentDist h o y z s t := by
  apply le_of_tendsto_of_tendsto (tangentDist_tendsto h o x z hr ht)
    ((tangentDist_tendsto h o x y hr hs).add (tangentDist_tendsto h o y z hs ht))
  filter_upwards [show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from eventually_mem_nhdsWithin]
    with a ha
  simpa only [add_div] using div_le_div_of_nonneg_right
    (dist_triangle (segment h o x (a * r)) (segment h o y (a * s))
      (segment h o z (a * t))) ha.le

theorem tangentDist_same (h : CATZero X) (o x : X) (r s : ℝ) :
    tangentDist h o x x r s = |r - s| * dist o x := by
  unfold tangentDist
  rw [tangentPairing_self]
  have he : r ^ 2 * dist o x ^ 2 + s ^ 2 * dist o x ^ 2 -
      2 * r * s * dist o x ^ 2 = ((r - s) * dist o x) ^ 2 := by ring
  rw [he, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg dist_nonneg]

theorem tangentDist_quadrilateral (h : CATZero X) (o a b c d : X)
    {r s t u : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    tangentDist h o a c r t ^ 2 + tangentDist h o b d s u ^ 2 ≤
      tangentDist h o a b r s ^ 2 + tangentDist h o b c s t ^ 2 +
        tangentDist h o c d t u ^ 2 + tangentDist h o d a u r ^ 2 := by
  apply le_of_tendsto_of_tendsto
    (((tangentDist_tendsto h o a c hr ht).pow 2).add
      ((tangentDist_tendsto h o b d hs hu).pow 2))
    (((((tangentDist_tendsto h o a b hr hs).pow 2).add
      ((tangentDist_tendsto h o b c hs ht).pow 2)).add
      ((tangentDist_tendsto h o c d ht hu).pow 2)).add
      ((tangentDist_tendsto h o d a hu hr).pow 2))
  filter_upwards [show ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k from eventually_mem_nhdsWithin]
    with k hk
  have hq := quadrilateral h (segment h o a (k * r)) (segment h o b (k * s))
    (segment h o c (k * t)) (segment h o d (k * u))
  have hq' : dist (segment h o a (k * r)) (segment h o c (k * t)) ^ 2 +
      dist (segment h o b (k * s)) (segment h o d (k * u)) ^ 2 ≤
      dist (segment h o a (k * r)) (segment h o b (k * s)) ^ 2 +
      dist (segment h o b (k * s)) (segment h o c (k * t)) ^ 2 +
      dist (segment h o c (k * t)) (segment h o d (k * u)) ^ 2 +
      dist (segment h o d (k * u)) (segment h o a (k * r)) ^ 2 := by
    nlinarith [sq_nonneg (dist
      (mid h (segment h o a (k * r)) (segment h o c (k * t)))
      (mid h (segment h o b (k * s)) (segment h o d (k * u))))]
  simpa only [div_pow, add_div] using div_le_div_of_nonneg_right hq' (sq_nonneg k)

theorem tangentDist_radial_left (h : CATZero X) (o x y : X) {a r s : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist h o (segment h o x a) y r s = tangentDist h o x y (r * a) s := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  have he : (fun t : ℝ =>
      dist (segment h o (segment h o x a) (t * r)) (segment h o y (t * s)) / t)
      =ᶠ[𝓝[>] 0] (fun t : ℝ =>
      dist (segment h o x (t * (r * a))) (segment h o y (t * s)) / t) := by
    filter_upwards [htp, htr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with t ht' htr'
    rw [segment_mul h o x ⟨mul_nonneg ht'.le hr, htr'⟩ ha, mul_assoc]
  exact tendsto_nhds_unique ((tangentDist_tendsto h o (segment h o x a) y hr hs).congr' he)
    (tangentDist_tendsto h o x y (mul_nonneg hr ha.1) hs)

theorem tangentDist_radial_right (h : CATZero X) (o x y : X) {a r s : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tangentDist h o x (segment h o y a) r s = tangentDist h o x y r (s * a) := by
  rw [tangentDist_comm, tangentDist_radial_left h o y x ha hs hr, tangentDist_comm]

/-- Metric form of the log comparison, for any common radial factor. -/
theorem tangentDist_le (h : CATZero X) (o x y : X) {r : ℝ} (hr : 0 ≤ r) :
    tangentDist h o x y r r ≤ r * dist x y := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have htr : Tendsto (fun t : ℝ => t * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const r
  apply le_of_tendsto_of_tendsto (tangentDist_tendsto h o x y hr hr) tendsto_const_nhds
  filter_upwards [htp, htr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t ht' htr'
  apply (div_le_iff₀ ht').mpr
  calc
    dist (segment h o x (t * r)) (segment h o y (t * r)) ≤ (t * r) * dist x y :=
      radial_contraction h o x y ⟨mul_nonneg ht'.le hr, htr'⟩
    _ = (r * dist x y) * t := by ring

end CATZero
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open Filter Topology UniformSpace
open scoped NNReal
variable {X : Type*} [MetricSpace X]

/-- Represented directions with an arbitrary nonnegative radial length factor.
Zero-distance representatives are identified by the Hausdorff completion. -/
structure TangentRay (h : CATZero X) (o : X) where
  weight : ℝ≥0
  point : X

namespace TangentRay
variable (h : CATZero X) (o : X)

instance : PseudoMetricSpace (TangentRay h o) where
  dist p q := CATZero.tangentDist h o p.point q.point p.weight q.weight
  dist_self p := by rw [CATZero.tangentDist_same]; simp
  dist_comm p q := CATZero.tangentDist_comm h o p.point q.point p.weight q.weight
  dist_triangle p q r := CATZero.tangentDist_triangle h o p.point q.point r.point
    p.weight.coe_nonneg q.weight.coe_nonneg r.weight.coe_nonneg

def vertex : TangentRay h o := ⟨0, o⟩
def log (x : X) : TangentRay h o := ⟨1, x⟩
def scale (r : ℝ≥0) (p : TangentRay h o) : TangentRay h o := ⟨r * p.weight, p.point⟩

theorem dist_def (p q : TangentRay h o) :
    dist p q = CATZero.tangentDist h o p.point q.point p.weight q.weight := rfl

theorem dist_sq (p q : TangentRay h o) :
    dist p q ^ 2 = (p.weight : ℝ) ^ 2 * dist o p.point ^ 2 +
      (q.weight : ℝ) ^ 2 * dist o q.point ^ 2 -
        2 * (p.weight : ℝ) * (q.weight : ℝ) * CATZero.tangentPairing h o p.point q.point :=
  CATZero.tangentDist_sq h o p.point q.point p.weight.coe_nonneg q.weight.coe_nonneg

theorem dist_vertex (p : TangentRay h o) :
    dist (vertex h o) p = (p.weight : ℝ) * dist o p.point :=
  CATZero.tangentDist_zero_left h o o p.point p.weight.coe_nonneg

theorem radial_metric (r s : ℝ≥0) (p q : TangentRay h o) :
    dist (scale h o r p) (scale h o s q) ^ 2 =
      ((r : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) p ^ 2 +
      ((s : ℝ) ^ 2 - (r : ℝ) * (s : ℝ)) * dist (vertex h o) q ^ 2 +
      (r : ℝ) * (s : ℝ) * dist p q ^ 2 := by
  rw [dist_sq, dist_vertex, dist_vertex, dist_sq]
  dsimp only [scale, NNReal.coe_mul]
  ring

theorem dist_scale (r : ℝ≥0) (p q : TangentRay h o) :
    dist (scale h o r p) (scale h o r q) = (r : ℝ) * dist p q := by
  have he := radial_metric h o r r p q
  have hn := dist_nonneg (x := scale h o r p) (y := scale h o r q)
  have hn' := mul_nonneg r.coe_nonneg (dist_nonneg (x := p) (y := q))
  nlinarith

theorem scale_lipschitz (r : ℝ≥0) : LipschitzWith r (scale h o r) :=
  LipschitzWith.of_dist_le_mul fun p q => (dist_scale h o r p q).le

theorem quadrilateral (a b c d : TangentRay h o) :
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  CATZero.tangentDist_quadrilateral h o a.point b.point c.point d.point
    a.weight.coe_nonneg b.weight.coe_nonneg c.weight.coe_nonneg d.weight.coe_nonneg

end TangentRay

/-- The completed cone of represented directions, built from radial CAT(0)
comparison limits rather than postulated to exist. -/
abbrev TangentCone (h : CATZero X) (o : X) := Completion (TangentRay h o)


end HyperbolicObstruction
end
end
end
end
end
end
end

end OAI

end
