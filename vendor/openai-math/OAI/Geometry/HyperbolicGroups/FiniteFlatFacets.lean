-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.MetricProduct
import OAI.Geometry.HyperbolicGroups.Budget

-- OAI/Geometry/HyperbolicGroups/ConditionalStar.lean
section

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal
noncomputable section
noncomputable section
open Filter Topology
noncomputable section
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
open Filter Topology

namespace HyperbolicObstruction

/-- A conditional star: branches agree exactly on the named fields.
The finite law placed on it below need not be uniform. -/
def ConditionalStar {F L Ω : Type*} [DecidableEq F] (label : Ω → F → L)
    (I : Finset F) (k : ℕ) :=
  {b : Fin (k + 1) → Ω // ∀ j i, i ∈ I → label (b j) i = label (b 0) i}

namespace ConditionalStar
variable {F L Ω : Type*} [DecidableEq F] {label : Ω → F → L} {I : Finset F} {k : ℕ}
instance [Fintype Ω] [DecidableEq L] : Fintype (ConditionalStar label I k) :=
  inferInstanceAs (Fintype {branches : Fin (k + 1) → Ω //
    ∀ branch field, field ∈ I → label (branches branch) field = label (branches 0) field})

def branch (j : Fin (k + 1)) (b : ConditionalStar label I k) : Ω := b.val j

lemma agree (b : ConditionalStar label I k) (j : Fin (k + 1)) (i : F) (hi : i ∈ I) :
    label (branch j b) i = label (branch 0 b) i := b.property j i hi

end ConditionalStar

/-- Only combinatorial sampling assertions occur here, independent of the action
that may be chosen after the random tables have been exposed. This is not a
replacement for the random-table producer. -/
structure SamplingSequence (F : Type*) [DecidableEq F] (Admissible : Finset F → Prop)
    (L Ω : ℕ → Type*) [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
    [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (label : ∀ n, Ω n → F → L n) where
  singleton : ∀ e : F, Tendsto (fun n =>
    ((FiniteLaw.uniform : FiniteLaw (Ω n)).map (fun a => label n a e)).totalVariation
      FiniteLaw.uniform) atTop (𝓝 0)
  star : ∀ (I : Finset F) (e : F), e ∉ I → Admissible (insert e I) → ∀ k : ℕ,
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ κ : FiniteLaw (ConditionalStar (label n) I k),
        (∀ j, (κ.map (ConditionalStar.branch j)).totalVariation FiniteLaw.uniform ≤ η n) ∧
        (κ.map (fun b j => label n (ConditionalStar.branch j b) e)).totalVariation
          (FiniteLaw.uniform : FiniteLaw (Fin (k + 1) → L n)) ≤ η n

/-- Actual normalized orbit points along a symmetric finite generator list. -/
structure EnergyOrbit (L X : Type*) [Fintype L] [MetricSpace X] (M : ℝ) where
  cat : CATZero X
  base : X
  isom : L → X ≃ᵢ X
  inverse : L ≃ L
  symmetric : ∀ i, isom (inverse i) = (isom i).symm
  minimum : ∀ y : X, (∑ i, dist base (isom i base) ^ 2) ≤ ∑ i, dist y (isom i y) ^ 2
  energy : (𝔼 i, dist base (isom i base) ^ 2) = 1
  bound : ∀ i, dist base (isom i base) ≤ M

namespace EnergyOrbit
variable {L X : Type*} [Fintype L] [MetricSpace X] {M : ℝ} (O : EnergyOrbit L X M)

abbrev Cone := TangentCone O.cat O.base
abbrev cone : ConeData O.Cone := TangentCone.coneData O.cat O.base

def vector (i : L) : O.Cone := TangentCone.log O.cat O.base (O.isom i O.base)

lemma normSq_vector (i : L) : O.cone.normSq (O.vector i) = dist O.base (O.isom i O.base) ^ 2 :=
  TangentCone.normSq_log O.cat O.base _

lemma norm_vector (i : L) : dist O.cone.vertex (O.vector i) = dist O.base (O.isom i O.base) := by
  have he := O.normSq_vector i
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

lemma barycenter (u : O.Cone) : (𝔼 i, O.cone.pairing u (O.vector i)) ≤ 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  exact div_nonpos_of_nonpos_of_nonneg
    (energy_tangent_barycenter O.cat O.isom O.inverse O.symmetric O.base O.minimum u)
    (by positivity)

lemma energy_vector : (𝔼 i, O.cone.normSq (O.vector i)) = 1 := by
  simp_rw [O.normSq_vector]
  exact O.energy

lemma barycenter_read (σ : L ≃ L) (u : O.Cone) :
    (𝔼 i, O.cone.pairing u (O.vector (σ i))) ≤ 0 := by
  rw [Fintype.expect_eq_sum_div_card, σ.sum_comp (fun i => O.cone.pairing u (O.vector i))]
  simpa only [Fintype.expect_eq_sum_div_card] using O.barycenter u

lemma energy_read (σ : L ≃ L) : (𝔼 i, O.cone.normSq (O.vector (σ i))) = 1 := by
  rw [Fintype.expect_eq_sum_div_card, σ.sum_comp (fun i => O.cone.normSq (O.vector i))]
  simpa only [Fintype.expect_eq_sum_div_card] using O.energy_vector

end EnergyOrbit

namespace SamplingSequence
universe u v w
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)

include S

/-- The conditional test applies to arbitrary bounded action-dependent tests,
including tests using inverses of any field labels. -/
theorem conditional {I : Finset F} {e : F} (he : e ∉ I) (hI : Admissible (insert e I))
    (σ : ∀ n, L n ≃ L n) (test : ∀ n, Ω n → (O n).Cone)
    (depends : ∀ n a b, (∀ i ∈ I, label n a i = label n b i) → test n a = test n b)
    {B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (htest : ∀ n a, dist (O n).cone.vertex (test n a) ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (𝔼 a, (O n).cone.pairing (test n a) ((O n).vector (σ n (label n a e)))) < ε := by
  apply conditional_test_eventually
  intro k
  obtain ⟨η, hη, hκ⟩ := S.star I e he hI k
  refine ⟨η, hη, ?_⟩
  filter_upwards [hκ] with n hn
  obtain ⟨κ, hbranch, hleaf⟩ := hn
  have hh := (O n).cone.conditional_test (TangentCone.catZero (O n).cat (O n).base)
    (FiniteLaw.uniform : FiniteLaw (Ω n)) κ (fun i => (O n).vector (σ n i))
    ((O n).barycenter_read (σ n)) ((O n).energy_read (σ n))
    (test n) (fun a => label n a e) k ConditionalStar.branch
    (fun j b => depends n _ _ (fun i hi => ConditionalStar.agree b j i hi)) hM hB
    (fun i => by rw [(O n).norm_vector]; exact (O n).bound _)
    (htest n) hbranch hleaf
  rwa [FiniteLaw.expect_uniform] at hh

/-- Single-field convergence remains usable uniformly after the action has
been chosen: the displacement functions only need the uniform letter bound. -/
theorem edge_energy (e : F) (σ : ∀ n, L n ≃ L n) (hM : 0 ≤ M) :
    Tendsto (fun n => 𝔼 a, dist (O n).base ((O n).isom (σ n (label n a e)) (O n).base) ^ 2)
      atTop (𝓝 1) := by
  let η (n : ℕ) := ((FiniteLaw.uniform : FiniteLaw (Ω n)).map (fun a => label n a e)).totalVariation
    FiniteLaw.uniform
  have he : ∀ n, |(𝔼 a, dist (O n).base ((O n).isom (σ n (label n a e)) (O n).base) ^ 2) - 1| ≤
      2 * M ^ 2 * η n := by
    intro n
    have hb : ∀ i, |dist (O n).base ((O n).isom (σ n i) (O n).base) ^ 2| ≤ M ^ 2 := by
      intro i
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ dist_nonneg hM).mpr ((O n).bound _)
    have hh := (((FiniteLaw.uniform : FiniteLaw (Ω n)).map (fun a => label n a e))).expect_sub_bound
      FiniteLaw.uniform (fun i => dist (O n).base ((O n).isom (σ n i) (O n).base) ^ 2) hb
    simp only [FiniteLaw.expect_map, FiniteLaw.expect_uniform, Fintype.expect_eq_sum_div_card,
      Function.comp_def] at hh
    rw [(σ n).sum_comp (fun i => dist (O n).base ((O n).isom i (O n).base) ^ 2)] at hh
    have hn := (O n).energy
    rw [Fintype.expect_eq_sum_div_card] at hn
    rw [hn] at hh
    simpa only [Fintype.expect_eq_sum_div_card] using hh
  have ht : Tendsto (fun n => 2 * M ^ 2 * η n) atTop (𝓝 0) := by
    simpa using (S.singleton e).const_mul (2 * M ^ 2)
  have hz : Tendsto (fun n => (𝔼 a, dist (O n).base ((O n).isom (σ n (label n a e)) (O n).base) ^ 2) - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [] with n
    simpa only [Real.norm_eq_abs] using he n
  have hh := hz.add_const 1
  simpa only [sub_add_cancel, zero_add] using hh

end SamplingSequence
end HyperbolicObstruction


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace EnergyOrbit

/-- Six-letter relative counts provide the bound M=8 for the rescaled genuine
geometric action; no bound on the action is assumed before sampling. -/
theorem exists_of_geometric {L G X : Type*} [Fintype L] [Nonempty L] [Group G]
    [Infinite G] [MetricSpace X] [Nonempty X] [ProperSpace X]
    (hX : CATZero X) (A : GeometricAction G X) (letter : L → G) (inv : L ≃ L)
    (hinv : ∀ i, letter (inv i) = (letter i)⁻¹)
    (hgen : Subgroup.closure (Set.range letter) = ⊤)
    (Row : L → Type*) [∀ i, Fintype (Row i)] (κ : ∀ i, FiniteLaw (Row i))
    (row : ∀ i, Row i → Fin 5 → L)
    (hrow : ∀ i b, (List.ofFn (letter ∘ row i b)).prod = (letter i)⁻¹)
    (hmarg : ∀ i j a, ((κ i).map (fun b => row i b j)).mass a ≤ 2 / Fintype.card L) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ O : EnergyOrbit L (MetricScale.Space r hr X) 8,
      ∀ i, O.isom i = MetricScale.action A.act (letter i) := by
  obtain ⟨r, hr, o, hen, hmin⟩ := IsometricAction.normalized_minimum A letter hgen
  refine ⟨r, hr, ⟨MetricScale.catZero hX, o, fun i => MetricScale.action A.act (letter i),
    inv, ?_, hmin, hen, ?_⟩, fun _ => rfl⟩
  · intro i
    rw [hinv, map_inv]
    rfl
  · intro i
    have hh := IsometricAction.six_letter_displacement_bound
      (MetricScale.action A.act) o letter hen (letter i) (κ i) (row i) (hrow i) (hmarg i)
    nlinarith [dist_nonneg (x := o) (y := MetricScale.action A.act (letter i) o)]

end EnergyOrbit

namespace IsometricAction
variable {G X : Type*} [Group G] [MetricSpace X]

lemma displacement_mul_dist (A : G →* (X ≃ᵢ X)) (o : X) (g k : G) :
    dist o (A (g * k) o) = dist (A g⁻¹ o) (A k o) := by
  have hh := (A g).isometry.dist_eq (A g⁻¹ o) (A k o)
  have hg : A g (A g⁻¹ o) = o := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hg, ← IsometryEquiv.mul_apply, ← map_mul] at hh
  exact hh

end IsometricAction

namespace OrbitWord
variable {F L Ω G X : Type*} [Group G]

def word (label : Ω → F → L) (σ : F → L ≃ L) (letter : L → G) (a : Ω) (w : List F) : G :=
  (w.map (fun e => letter (σ e (label a e)))).prod

lemma nil (label : Ω → F → L) (σ : F → L ≃ L) (letter : L → G) (a : Ω) :
    word label σ letter a [] = 1 := rfl

lemma cons (label : Ω → F → L) (σ : F → L ≃ L) (letter : L → G) (a : Ω) (e : F) (w : List F) :
    word label σ letter a (e :: w) = letter (σ e (label a e)) * word label σ letter a w := rfl

lemma depends (label : Ω → F → L) (σ : F → L ≃ L) (letter : L → G) (a b : Ω) (w : List F)
    (he : ∀ i ∈ w, label a i = label b i) : word label σ letter a w = word label σ letter b w := by
  unfold word
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i hi]

lemma bound [MetricSpace X] (A : G →* (X ≃ᵢ X)) (o : X) (label : Ω → F → L)
    (σ : F → L ≃ L) (letter : L → G) {M : ℝ}
    (hb : ∀ i, dist o (A (letter i) o) ≤ M) (a : Ω) (w : List F) :
    dist o (A (word label σ letter a w) o) ≤ w.length * M := by
  induction w with
  | nil => simp [nil]
  | cons e w ih =>
    rw [cons]
    have hh := (IsometricAction.displacement_mul_le A o (letter (σ e (label a e))) _).trans (add_le_add (hb (σ e (label a e))) ih)
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm M] using hh

end OrbitWord

namespace SamplingSequence
universe u v w z
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {G : ℕ → Type z} [∀ n, Group (G n)]
  (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
  (hact : ∀ n i, A n (letter n i) = (O n).isom i)
include S hact

/-- Path lower bounds are produced from the sampling assertions and the action,
not postulated as a limiting configuration. The proof uses only finite sums and
one-sided vanishing errors, so the spaces/actions can vary with n. -/
theorem word_lower (down : ∀ I J, I ⊆ J → Admissible J → Admissible I)
    (σ : ∀ n, F → L n ≃ L n) (hM : 0 ≤ M) (w : List F) (hw : w.Nodup)
    (hadm : Admissible w.toFinset) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (w.length : ℝ) - ε ≤
        𝔼 a, dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base) ^ 2 := by
  induction w with
  | nil =>
    intro ε hε
    filter_upwards [] with n
    simpa [OrbitWord.nil] using hε.le
  | cons e w ih =>
    have hnot : e ∉ w.toFinset := by simpa using (List.nodup_cons.mp hw).1
    have hadm' : Admissible w.toFinset := down _ _ (by simp) hadm
    have hw' := (List.nodup_cons.mp hw).2
    let test (n : ℕ) (a : Ω n) : (O n).Cone := TangentCone.log (O n).cat (O n).base
      (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base)
    let σ' (n : ℕ) : L n ≃ L n := (σ n e).trans (O n).inverse
    have htest : ∀ n a, dist (O n).cone.vertex (test n a) ≤ w.length * M := by
      intro n a
      change dist (TangentCone.vertex (O n).cat (O n).base) (test n a) ≤ _
      rw [TangentCone.dist_vertex_log]
      exact OrbitWord.bound (A n) (O n).base (label n) (σ n) (letter n)
        (fun i => by rw [hact]; exact (O n).bound i) a w
    have hc := S.conditional O hnot (by simpa using hadm) σ' test
      (fun n a b hab => by
        dsimp only [test]
        rw [OrbitWord.depends (label n) (σ n) (letter n) a b w
          (fun i hi => hab i (by simpa using hi))])
      hM (mul_nonneg (by positivity) hM) htest
    have hedge := S.edge_energy O e σ' hM
    have hineq (n : ℕ) :
        (𝔼 a, dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base) ^ 2) +
        (𝔼 a, dist (O n).base ((O n).isom (σ' n (label n a e)) (O n).base) ^ 2) -
        2 * (𝔼 a, (O n).cone.pairing (test n a) ((O n).vector (σ' n (label n a e)))) ≤
        𝔼 a, dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) a (e :: w)) (O n).base) ^ 2 := by
      rw [← Finset.expect_add_distrib, Finset.mul_expect, ← Finset.expect_sub_distrib]
      apply Finset.expect_le_expect
      intro a _
      have he : (O n).isom (σ' n (label n a e)) = (A n (letter n (σ n e (label n a e)))).symm := by
        simpa only [σ', Equiv.trans_apply, hact] using (O n).symmetric (σ n e (label n a e))
      have hp := TangentCone.pairing_log_ge (O n).cat (O n).base
        (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base)
        ((O n).isom (σ' n (label n a e)) (O n).base)
      have hd : dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) a (e :: w)) (O n).base) =
          dist (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base)
            ((O n).isom (σ' n (label n a e)) (O n).base) := by
        rw [OrbitWord.cons, IsometricAction.displacement_mul_dist, dist_comm, he, map_inv]
        rfl
      rw [hd]
      change _ - 2 * (O n).cone.pairing
        (TangentCone.log (O n).cat (O n).base _) (TangentCone.log (O n).cat (O n).base _) ≤ _
      linarith
    intro ε hε
    have h1 := ih hw' hadm' (ε / 3) (by positivity)
    have h2 := hedge.eventually (lt_mem_nhds (show 1 - ε / 3 < (1 : ℝ) by linarith))
    have h3 := hc (ε / 6) (by positivity)
    filter_upwards [h1, h2, h3] with n hn₁ hn₂ hn₃
    have hh := hineq n
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end SamplingSequence
end HyperbolicObstruction

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

lemma isometry_segment (h : CATZero X) (e : X ≃ᵢ X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    e (segment h x y t) = segment h (e x) (e y) t :=
  map_segment_of_dist h h e (fun a b => (e.isometry.dist_eq a b).le) x y
    (e.isometry.dist_eq x y) ht

/-- Comparison at fixed fractions is taken before forming the ultralimit. -/
lemma fractional_log_comparison (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 -
      2 * a * b * (TangentCone.coneData h o).pairing
        (TangentCone.log h o x) (TangentCone.log h o y) ≤
      dist (segment h o x a) (segment h o y b) ^ 2 := by
  have hh := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
    (TangentCone.dist_log_le h o (segment h o x a) (segment h o y b))
  rw [TangentCone.log_radial h o x ha, TangentCone.log_radial h o y hb,
    (TangentCone.coneData h o).dist_sq,
    (TangentCone.coneData h o).normSq_scale ha.1,
    (TangentCone.coneData h o).normSq_scale hb.1,
    (TangentCone.coneData h o).pairing_scale ha.1 hb.1,
    TangentCone.normSq_log, TangentCone.normSq_log] at hh
  nlinarith only [hh]

end CATZero

namespace SamplingSequence
universe u v w
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
include S

/-- Uniform fractional-distance comparison for any bounded point function of
I, after translations depending on the whole match. -/
theorem fractional_error {I : Finset F} {e : F} (he : e ∉ I)
    (hI : Admissible (insert e I)) (σ : ∀ n, L n ≃ L n)
    (test : ∀ n, Ω n → X n)
    (depends : ∀ n a b, (∀ i ∈ I, label n a i = label n b i) → test n a = test n b)
    {B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (htest : ∀ n a, dist (O n).base (test n a) ≤ B)
    (frame : ∀ n, Ω n → X n ≃ᵢ X n) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      a ^ 2 * (𝔼 m, dist (frame n m (O n).base) (frame n m (test n m)) ^ 2) +
        b ^ 2 * (𝔼 m, dist (frame n m (O n).base)
          (frame n m ((O n).isom (σ n (label n m e)) (O n).base)) ^ 2) - ε ≤
      𝔼 m, dist
        (CATZero.segment (O n).cat (frame n m (O n).base) (frame n m (test n m)) a)
        (CATZero.segment (O n).cat (frame n m (O n).base)
          (frame n m ((O n).isom (σ n (label n m e)) (O n).base)) b) ^ 2 := by
  let logTest (n : ℕ) (m : Ω n) := TangentCone.log (O n).cat (O n).base (test n m)
  have hc := S.conditional O he hI σ logTest
    (fun n m k hh => by simp only [logTest, depends n m k hh]) hM hB
    (fun n m => by
      change dist (TangentCone.vertex _ _) _ ≤ B
      rw [TangentCone.dist_vertex_log]
      exact htest n m)
  intro ε hε
  filter_upwards [hc (ε / 2) (by positivity)] with n hn
  have hi := Finset.expect_le_expect (s := Finset.univ)
    (fun (m : Ω n) _ => CATZero.fractional_log_comparison (O n).cat (O n).base
      (test n m) ((O n).isom (σ n (label n m e)) (O n).base) ha hb)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect] at hi
  simp only [(frame n _).isometry.dist_eq, ← CATZero.isometry_segment (O n).cat (frame n _) _ _ ha,
    ← CATZero.isometry_segment (O n).cat (frame n _) _ _ hb] 
  have hab : 0 ≤ 2 * a * b := mul_nonneg (mul_nonneg (by norm_num) ha.1) hb.1
  have hab' : 2 * a * b ≤ 2 := by nlinarith [mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ) ≤ 1)]
  have he' := mul_le_mul_of_nonneg_left hn.le hab
  change 2 * a * b * (𝔼 m, (O n).cone.pairing
    (TangentCone.log (O n).cat (O n).base (test n m))
    (TangentCone.log (O n).cat (O n).base ((O n).isom (σ n (label n m e)) (O n).base))) ≤ _ at he'
  nlinarith

end SamplingSequence
end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/OrbitLimit.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace OrbitLimit
universe u v
variable {L Ω : ℕ → Type u} [∀ n, Fintype (L n)]
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {X : ℕ → Type v} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)

/-- Actual orbit-coordinate arrays with a uniform bound from the minimizing
basepoints, before taking any product or limiting metric. -/
@[ext] structure Array where
  val : ∀ n, Ω n → X n
  bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ n m, dist (O n).base (val n m) ≤ R

abbrev Product (n : ℕ) := MeanProduct.Space (Ω n) (fun _ => X n)
def origin (n : ℕ) : Product (Ω := Ω) (X := X) n :=
  MeanProduct.ofFn _ _ (fun _ => (O n).base)
include O in
theorem productCat (n : ℕ) : CATZero (Product (Ω := Ω) (X := X) n) :=
  MeanProduct.catZero (fun _ => (O n).cat)

variable (U : Ultrafilter ℕ)
def boundedSection (x : Array (Ω := Ω) O) : MetricLimit.Bounded U _ (origin (Ω := Ω) O) :=
  ⟨fun n => MeanProduct.ofFn _ _ (x.val n), by
    obtain ⟨R, hR, hx⟩ := x.bound
    exact ⟨R, fun n => MeanProduct.dist_le_of_forall _ _ hR (hx n)⟩⟩

abbrev Space := MetricLimit.Space (U := U) (X := Product (Ω := Ω) (X := X))
  (o := origin (Ω := Ω) O)
def point (x : Array (Ω := Ω) O) : Space (Ω := Ω) O U := MetricLimit.point (boundedSection O U x)
theorem catZero : CATZero (Space (Ω := Ω) O U) := MetricLimit.catZero (productCat (Ω := Ω) O)

variable {O U}
lemma tendsto_dist_sq (x y : Array (Ω := Ω) O) :
    Tendsto (fun n => 𝔼 m, dist (x.val n m) (y.val n m) ^ 2) U
      (𝓝 (dist (point O U x) (point O U y) ^ 2)) := by
  convert MetricLimit.tendsto_point_dist_sq (boundedSection O U x) (boundedSection O U y) using 1
  · funext n
    exact (MeanProduct.dist_sq ((boundedSection O U x).val n) ((boundedSection O U y).val n)).symm
  · rfl

lemma dist_sq_eq (hU : (U : Filter ℕ) ≤ atTop) (x y : Array (Ω := Ω) O) {a : ℝ}
    (h : Tendsto (fun n => 𝔼 m, dist (x.val n m) (y.val n m) ^ 2) atTop (𝓝 a)) :
    dist (point O U x) (point O U y) ^ 2 = a :=
  tendsto_nhds_unique (tendsto_dist_sq x y) (h.mono_left hU)

lemma dist_sq_lower (hU : (U : Filter ℕ) ≤ atTop) (x y : Array (Ω := Ω) O) {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      a - ε ≤ 𝔼 m, dist (x.val n m) (y.val n m) ^ 2) :
    a ≤ dist (point O U x) (point O U y) ^ 2 := by
  apply MetricLimit.lower_of_eventually hU (boundedSection O U x) (boundedSection O U y)
  intro ε hε
  simpa only [boundedSection, MeanProduct.dist_sq, MeanProduct.ofFn_apply] using h ε hε

/-- Coordinate segments stay uniformly bounded. -/
def segment (x y : Array (Ω := Ω) O) (t : ℝ) : Array (Ω := Ω) O :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨fun n m => CATZero.segment (O n).cat (x.val n m) (y.val n m) t, by
      obtain ⟨R, hR, hx⟩ := x.bound
      obtain ⟨S, hS, hy⟩ := y.bound
      refine ⟨2 * R + S, by positivity, fun n m => ?_⟩
      have hd : dist (x.val n m) (y.val n m) ≤ R + S := by
        calc
          _ ≤ dist (x.val n m) (O n).base + dist (O n).base (y.val n m) := dist_triangle _ _ _
          _ ≤ R + S := by rw [dist_comm (x.val n m)]; exact add_le_add (hx n m) (hy n m)
      calc
        _ ≤ dist (O n).base (x.val n m) + dist (x.val n m)
          (CATZero.segment (O n).cat (x.val n m) (y.val n m) t) := dist_triangle _ _ _
        _ = dist (O n).base (x.val n m) + t * dist (x.val n m) (y.val n m) := by
          rw [CATZero.segment_left (O n).cat _ _ ht]
        _ ≤ R + dist (x.val n m) (y.val n m) := add_le_add (hx n m)
          (mul_le_of_le_one_left dist_nonneg ht.2)
        _ ≤ 2 * R + S := by linarith⟩
  else x

omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
lemma segment_val (x y : Array (Ω := Ω) O) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (m : Ω n) :
    (segment x y t).val n m = CATZero.segment (O n).cat (x.val n m) (y.val n m) t := by
  simp only [segment, dite_eq_left ht]

lemma section_segment (x y : Array (Ω := Ω) O) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    boundedSection O U (segment x y t) =
      MetricLimit.segment (productCat (Ω := Ω) O) (boundedSection O U x) (boundedSection O U y) t := by
  apply MetricLimit.Bounded.ext
  funext n
  rw [MetricLimit.segment_val _ _ _ ht]
  apply MetricScale.Space.ext
  apply PiLp.ext
  intro m
  change (segment x y t).val n m = MeanProduct.apply
    (CATZero.segment (productCat (Ω := Ω) O n) _ _ t) m
  rw [segment_val x y ht, MeanProduct.apply_segment (fun _ => (O n).cat) _ _ ht]
  rfl

lemma point_segment (x y : Array (Ω := Ω) O) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    point O U (segment x y t) = CATZero.segment (catZero O U) (point O U x) (point O U y) t := by
  unfold point
  rw [section_segment x y ht]
  exact MetricLimit.point_segment _ _ _ ht

end OrbitLimit
end HyperbolicObstruction

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace SamplingSequence
open OrbitLimit
universe u v w z
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
include S hU

/-- Every actual labelled edge has unit limiting squared length, including
edges whose orientation is read backwards. -/
lemma limit_edge (x y : OrbitLimit.Array (Ω := Ω) O) (e : F)
    (σ : ∀ n, L n ≃ L n) (hM : 0 ≤ M)
    (hxy : ∀ n m, dist (x.val n m) (y.val n m) =
      dist (O n).base ((O n).isom (σ n (label n m e)) (O n).base)) :
    dist (point O U x) (point O U y) ^ 2 = 1 := by
  apply dist_sq_eq hU
  simpa only [hxy] using S.edge_energy O e σ hM

/-- The full distinct-field path estimate in the genuine mean-product
ultralimit. -/
lemma limit_path {G : ℕ → Type z} [∀ n, Group (G n)]
    (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
    (hact : ∀ n i, A n (letter n i) = (O n).isom i)
    (down : ∀ I J, I ⊆ J → Admissible J → Admissible I)
    (x y : OrbitLimit.Array (Ω := Ω) O) (σ : ∀ n, F → L n ≃ L n) (hM : 0 ≤ M)
    (w : List F) (hw : w.Nodup) (hadm : Admissible w.toFinset)
    (hxy : ∀ n m, dist (x.val n m) (y.val n m) =
      dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) m w) (O n).base)) :
    (w.length : ℝ) ≤ dist (point O U x) (point O U y) ^ 2 := by
  apply dist_sq_lower hU
  simpa only [hxy] using S.word_lower O A letter hact down σ hM w hw hadm

/-- Fixed-fraction points pass through the product ultralimit before making
any angle assertion. This is the precise exceptional ternary test. -/
lemma limit_fractional {I : Finset F} {e : F} (he : e ∉ I)
    (hI : Admissible (insert e I)) (σ : ∀ n, L n ≃ L n)
    (test : ∀ n, Ω n → X n)
    (depends : ∀ n a b, (∀ i ∈ I, label n a i = label n b i) → test n a = test n b)
    {B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (htest : ∀ n m, dist (O n).base (test n m) ≤ B)
    (frame : ∀ n, Ω n → X n ≃ᵢ X n)
    (o x y : OrbitLimit.Array (Ω := Ω) O)
    (ho : ∀ n m, o.val n m = frame n m (O n).base)
    (hx : ∀ n m, x.val n m = frame n m (test n m))
    (hy : ∀ n m, y.val n m = frame n m ((O n).isom (σ n (label n m e)) (O n).base))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a ^ 2 * dist (point O U o) (point O U x) ^ 2 +
      b ^ 2 * dist (point O U o) (point O U y) ^ 2 ≤
      dist (CATZero.segment (catZero O U) (point O U o) (point O U x) a)
        (CATZero.segment (catZero O U) (point O U o) (point O U y) b) ^ 2 := by
  rw [← point_segment o x ha, ← point_segment o y hb]
  apply le_of_forall_pos_le_add
  intro ε hε
  have he' := S.fractional_error O he hI σ test depends hM hB htest frame ha hb ε hε
  have hh : ∀ᶠ n in (U : Filter ℕ),
      a ^ 2 * (𝔼 m, dist (o.val n m) (x.val n m) ^ 2) +
        b ^ 2 * (𝔼 m, dist (o.val n m) (y.val n m) ^ 2) - ε ≤
      𝔼 m, dist ((OrbitLimit.segment o x a).val n m) ((OrbitLimit.segment o y b).val n m) ^ 2 := by
    filter_upwards [hU he'] with n hn
    simpa only [OrbitLimit.segment_val _ _ ha, OrbitLimit.segment_val _ _ hb, ho, hx, hy] using hn
  have ht := le_of_tendsto_of_tendsto
    ((((tendsto_dist_sq o x).const_mul (a ^ 2)).add ((tendsto_dist_sq o y).const_mul (b ^ 2))).sub_const ε)
    (tendsto_dist_sq (OrbitLimit.segment o x a) (OrbitLimit.segment o y b)) hh
  linarith

end SamplingSequence
end HyperbolicObstruction
end
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GraphAction.lean
section

namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate

namespace Step
variable {G L : Type*} [Group G]
def value {a b : Vertex} (s : Step a b) (label : Field → L) (letter : L → G) : G :=
  if s.forward then letter (label s.field) else (letter (label s.field))⁻¹

lemma value_symm {a b : Vertex} (s : Step a b) (label : Field → L) (letter : L → G) :
    s.symm.value label letter = (s.value label letter)⁻¹ := by
  cases h : s.forward <;> simp [value, symm, h]
end Step

namespace Path
variable {G L : Type*} [Group G] {a b c : Vertex}
def eval (label : Field → L) (letter : L → G) : {a b : Vertex} → Path a b → G
  | _, _, .nil _ => 1
  | _, _, .cons s p => s.value label letter * p.eval label letter

lemma eval_append (label : Field → L) (letter : L → G) (p : Path a b) (q : Path b c) :
    (p.append q).eval label letter = p.eval label letter * q.eval label letter := by
  induction p with
  | nil => simp [append, eval]
  | cons s p ih => simp only [append, eval, ih, mul_assoc]

lemma eval_symm (label : Field → L) (letter : L → G) (p : Path a b) :
    p.symm.eval label letter = (p.eval label letter)⁻¹ := by
  induction p with
  | nil => simp [symm, eval]
  | cons s p ih => simp [symm, eval_append, eval, ih, Step.value_symm]

/-- A field-sign map is compatible with each actual edge traversal. -/
def Compatible (σ : Field → Bool) : {a b : Vertex} → Path a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons s p => σ s.field = s.forward ∧ p.Compatible σ

lemma compatible_congr (p : Path a b) {σ τ : Field → Bool}
    (h : ∀ f ∈ p.fields, σ f = τ f) (hp : p.Compatible σ) : p.Compatible τ := by
  induction p with
  | nil => trivial
  | cons s p ih =>
    exact ⟨(h s.field (by simp [fields])).symm.trans hp.1,
      ih (fun f hf => h f (by simp [fields, hf])) hp.2⟩

lemma exists_compatible (p : Path a b) (h : p.fields.Nodup) : ∃ σ, p.Compatible σ := by
  classical
  induction p with
  | nil => exact ⟨fun _ => true, trivial⟩
  | cons s p ih =>
    obtain ⟨σ, hσ⟩ := ih (List.nodup_cons.mp h).2
    refine ⟨Function.update σ s.field s.forward, ?_, ?_⟩
    · simp
    · apply p.compatible_congr (σ := σ) _ hσ
      intro f hf
      rw [Function.update_of_ne]
      intro he
      exact (List.nodup_cons.mp h).1 (he ▸ hf)

def read (inv : L ≃ L) (σ : Field → Bool) (f : Field) : L ≃ L :=
  if σ f then Equiv.refl L else inv

lemma eval_word (p : Path a b) {σ : Field → Bool} (hσ : p.Compatible σ)
    (label : Field → L) (letter : L → G) (inv : L ≃ L)
    (hinv : ∀ i, letter (inv i) = (letter i)⁻¹) :
    p.eval label letter = OrbitWord.word (fun _ : Unit => label) (read inv σ) letter () p.fields := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    simp only [eval, fields, OrbitWord.cons, ih hσ.2]
    congr 1
    cases hs : s.forward <;> simp [Step.value, read, hσ.1, hs, hinv]

lemma bound {X : Type*} [MetricSpace X] (A : G →* (X ≃ᵢ X)) (o : X)
    (label : Field → L) (letter : L → G) {M : ℝ}
    (hb : ∀ i, dist o (A (letter i) o) ≤ M) (p : Path a b) :
    dist o (A (p.eval label letter) o) ≤ p.length * M := by
  induction p with
  | nil => simp [eval, length]
  | cons s p ih =>
    have hs : dist o (A (s.value label letter) o) ≤ M := by
      cases h : s.forward
      · simpa only [Step.value, h, Bool.false_eq_true, ↓reduceIte,
          IsometricAction.displacement_inv] using hb (label s.field)
      · simpa only [Step.value, h, ↓reduceIte] using hb (label s.field)
    have hh := (IsometricAction.displacement_mul_le A o _ _).trans (add_le_add hs ih)
    simpa [eval, length, add_mul, add_comm M] using hh
end Path

/-- Actual consistency of the labelled graph in a group, not a metric
configuration or a conclusion of the sampling argument. -/
structure Potential {L G : Type*} [Group G] (label : Field → L) (letter : L → G) where
  val : Vertex → G
  root_one : val root = 1
  edge : ∀ f, val (target f) = val (source f) * letter (label f)

namespace Potential
variable {L G : Type*} [Group G] {label : Field → L} {letter : L → G}
  (g : Potential label letter)

lemma step {a b : Vertex} (s : Step a b) : g.val b = g.val a * s.value label letter := by
  cases h : s.forward
  · obtain ⟨ha,hb⟩ := s.endpoints_neg h
    simp only [Step.value, h, Bool.false_eq_true, ↓reduceIte]
    have hh := g.edge s.field
    simp only [ha,hb] at hh
    rw [hh, mul_assoc, mul_inv_cancel, mul_one]
  · obtain ⟨ha,hb⟩ := s.endpoints_pos h
    simp only [Step.value, h, ↓reduceIte]
    simpa only [ha,hb] using g.edge s.field

lemma path {a b : Vertex} (p : Path a b) : g.val b = g.val a * p.eval label letter := by
  induction p with
  | nil => simp [Path.eval]
  | cons s p ih => rw [ih, g.step s, mul_assoc]; rfl

lemma route (v : Vertex) : g.val v = (MasterGraph.route v).eval label letter := by
  simpa only [g.root_one, one_mul] using g.path (MasterGraph.route v)

lemma orbit_path {X : Type*} [MetricSpace X] (A : G →* (X ≃ᵢ X)) (o : X)
    {a b : Vertex} (p : Path a b) :
    dist (A (g.val a) o) (A (g.val b) o) = dist o (A (p.eval label letter) o) := by
  rw [g.path p, map_mul, IsometryEquiv.mul_apply]
  exact (A (g.val a)).isometry.dist_eq _ _

/-- Rooted potentials are provided by the actual cycle relators on fixed routes. -/
def of_relators (label : Field → L) (letter : L → G)
    (hroot : (MasterGraph.route root).eval label letter = 1)
    (hloop : ∀ f, ((MasterGraph.route (source f)).append
      (.cons (Step.pos f) (MasterGraph.route (target f)).symm)).eval label letter = 1) :
    Potential label letter where
  val v := (MasterGraph.route v).eval label letter
  root_one := hroot
  edge f := by
    have hh := hloop f
    simp only [Path.eval_append, Path.eval, Step.value, Step.pos, ↓reduceIte,
      Path.eval_symm] at hh
    exact (eq_of_mul_inv_eq_one (by simpa only [← mul_assoc] using hh)).symm

end Potential
end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/GraphLimit.lean
section

namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate OrbitLimit
universe u v w
variable {L Ω : ℕ → Type u} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → Field → L n}
  {X : ℕ → Type v} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {G : ℕ → Type w} [∀ n, Group (G n)]
  (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
  (hact : ∀ n i, A n (letter n i) = (O n).isom i)
  (g : ∀ n m, Potential (label n m) (letter n)) (hM : 0 ≤ M)

/-- The actual graph-valued orbit array, uniformly bounded using the fixed
finite route to each vertex. -/
def array (v : Vertex) : OrbitLimit.Array (Ω := Ω) O where
  val n m := A n ((g n m).val v) (O n).base
  bound := by
    refine ⟨(route v).length * M, mul_nonneg (by positivity) hM, fun n m => ?_⟩
    rw [(g n m).route v]
    exact Path.bound (A n) (O n).base _ _
      (fun i => by rw [hact]; exact (O n).bound i) _

variable (S : SamplingSequence Field Admissible L Ω label)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
  (inv : ∀ n, L n ≃ L n) (hinv : ∀ n i, letter n (inv n i) = (letter n i)⁻¹)

abbrev limit (v : Vertex) : OrbitLimit.Space (Ω := Ω) O U :=
  OrbitLimit.point O U (array O A letter hact g hM v)

include S hU in
lemma side {a b : Vertex} (s : Step a b) :
    dist (limit (U := U) O A letter hact g hM a) (limit (U := U) O A letter hact g hM b) ^ 2 = 1 := by
  apply S.limit_edge O hU _ _ s.field (fun n => Equiv.refl (L n)) hM
  intro n m
  change dist (A n ((g n m).val a) (O n).base) (A n ((g n m).val b) (O n).base) = _
  rw [(g n m).orbit_path (A n) (O n).base (.cons s (.nil _))]
  simp only [Path.eval, mul_one, Equiv.refl_apply]
  cases hs : s.forward
  · simp only [Step.value, hs, Bool.false_eq_true, ↓reduceIte,
      IsometricAction.displacement_inv, hact]
  · simp only [Step.value, hs, ↓reduceIte, hact]

include S hU hinv in
lemma path_lower {a b : Vertex} (p : Path a b) (hp : p.fields.Nodup)
    (hadm : Admissible p.fields.toFinset) :
    (p.length : ℝ) ≤ dist (limit (U := U) O A letter hact g hM a) (limit (U := U) O A letter hact g hM b) ^ 2 := by
  obtain ⟨σ,hσ⟩ := p.exists_compatible hp
  rw [← p.fields_length]
  apply S.limit_path O hU A letter hact admissible_down _ _
    (fun n => Path.read (inv n) σ) hM p.fields hp hadm
  intro n m
  change dist (A n ((g n m).val a) (O n).base) (A n ((g n m).val b) (O n).base) = _
  rw [(g n m).orbit_path (A n) (O n).base p]
  have he := p.eval_word hσ (label n m) (letter n) (inv n) (hinv n)
  simp only [he, OrbitWord.word]

include S hU hinv in
lemma square_twoStep (τ : TwoPath) :
    dist (limit (U := U) O A letter hact g hM (.inl (left τ)))
      (limit (U := U) O A letter hact g hM (.inl (right τ))) ^ 2 = 2 := by
  let a := limit (U := U) O A letter hact g hM (.inl (left τ))
  let b := limit (U := U) O A letter hact g hM (.inl (middle τ))
  let c := limit (U := U) O A letter hact g hM (.inl (right τ))
  let d := limit (U := U) O A letter hact g hM (.inr τ)
  have hab : dist a b ^ 2 = 1 := side O A letter hact g hM S hU (first τ)
  have hbc : dist b c ^ 2 = 1 := side O A letter hact g hM S hU (second τ)
  have hcd : dist c d ^ 2 = 1 := side O A letter hact g hM S hU (Step.pos (.inr (τ,0)))
  have hda : dist d a ^ 2 = 1 := by
    simpa only [source, target, show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte] using
      side O A letter hact g hM S hU (Step.pos (.inr (τ,1)))
  have hac : 2 ≤ dist a c ^ 2 := by
    let p := Path.cons (first τ) (.cons (second τ) (.nil _))
    have hp : p.fields.Nodup := by simpa [p, Path.fields, first_field, second_field] using square_core_ne τ
    have ha : Admissible p.fields.toFinset := by
      simpa only [p, Path.fields, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] using
        admissible_square_pair τ _ _ (first_mem_square τ) (second_mem_square τ)
    exact path_lower O A letter hact g hM S hU inv hinv p hp ha
  have hbd : 2 ≤ dist b d ^ 2 := by
    let p := Path.cons (second τ) (.cons (Step.pos (.inr (τ,0))) (.nil _))
    have hp : p.fields.Nodup := by simp [p, Path.fields, second_field, Step.pos]
    have ha : Admissible p.fields.toFinset := by
      simpa only [p, Path.fields, Step.pos, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] using
        admissible_square_pair τ _ _ (second_mem_square τ) (fresh_mem_square τ 0)
    exact path_lower O A letter hact g hM S hU inv hinv p hp ha
  have hq := CATZero.quadrilateral (OrbitLimit.catZero O U) a b c d
  rw [hab,hbc,hcd,hda] at hq
  nlinarith [sq_nonneg (dist (CATZero.mid (OrbitLimit.catZero O U) a c)
    (CATZero.mid (OrbitLimit.catZero O U) b d))]

include S hU hinv in
/-- Source Proposition configuration (i), constructed from matches, paths,
unit edge expectations, and decorating-square rigidity. -/
theorem metricCore : CoreGeometry.MetricCore
    (fun v => limit (U := U) O A letter hact g hM (.inl v)) := by
  constructor
  · intro a b hab
    exact side O A letter hact g hM S hU (coreStep hab)
  · intro a b c hab hbc hac
    obtain ⟨τ, hh | hh⟩ := twoPath_complete hab hbc hac
    · rw [← hh.1, ← hh.2.2]
      exact square_twoStep O A letter hact g hM S hU inv hinv τ
    · rw [← hh.1, ← hh.2.2, dist_comm]
      exact square_twoStep O A letter hact g hM S hU inv hinv τ
  · intro a b c d hab hbc hcd hac hbd hq
    let p := Path.cons (coreStep hab) (.cons (coreStep hbc) (.cons (coreStep hcd) (.nil _)))
    have hp : p.fields.Nodup := by
      simpa only [p, Path.fields, coreStep_field] using corePath_three_nodup hab hbc hcd hac hbd
    have ha : Admissible p.fields.toFinset := by
      simpa only [p, Path.fields, coreStep_field] using corePath_three_admissible hab hbc hcd hq
    exact path_lower O A letter hact g hM S hU inv hinv p hp ha

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Exceptional.lean
section

namespace OAI

section
section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace CoreGeometry.MetricCore
variable {Y : Type*} [MetricSpace Y] {z : CoreGeometry.Vertex → Y}
  (D : CoreGeometry.MetricCore z) (h : CATZero Y)
include D

lemma exceptional_radius :
    dist (z (.inr 4)) (CATZero.mid h (z (.inl 2)) (z (.inl 9))) ^ 2 = 1 / 2 := by
  have hm := CATZero.square_mid h
    (D.side (.inl 2) (.inr 4) (by decide))
    (D.side (.inr 4) (.inl 9) (by decide))
    (D.side (.inl 9) (.inr 1) (by decide))
    (D.side (.inr 1) (.inl 2) (by decide))
    (D.twoStep (.inl 2) (.inr 4) (.inl 9) (by decide) (by decide) (by decide))
    (D.twoStep (.inr 4) (.inl 2) (.inr 1) (by decide) (by decide) (by decide))
  rw [hm, CATZero.mid, CATZero.segment_left h _ _ (by norm_num)]
  have hd := D.twoStep (.inr 4) (.inl 2) (.inr 1) (by decide) (by decide) (by decide)
  nlinarith
end CoreGeometry.MetricCore

namespace MasterGraph
open IncidenceTemplate OrbitLimit

def excC : Edge := ⟨(2,4), by decide⟩
def excY : Edge := ⟨(9,4), by decide⟩
def excD : Edge := ⟨(3,4), by decide⟩
def excI : Finset Field := { .inl excC, .inl excY }

lemma exc_not : (.inl excD : Field) ∉ excI := by decide
lemma exc_admissible : Admissible (insert (.inl excD) excI) := by
  left
  constructor
  · decide
  · unfold CoreAdmissible
    decide

universe u v w
variable {L Ω : ℕ → Type u} [∀ n, Fintype (L n)]
  {label : ∀ n, Ω n → Field → L n}
  {X : ℕ → Type v} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {G : ℕ → Type w} [∀ n, Group (G n)]
  (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
  (hact : ∀ n i, A n (letter n i) = (O n).isom i)
  (g : ∀ n m, Potential (label n m) (letter n)) (hM : 0 ≤ M)
  (inv : ∀ n, L n ≃ L n) (hinv : ∀ n i, letter n (inv n i) = (letter n i)⁻¹)

include hinv in
lemma array_inverse (e : Edge) (n : ℕ) (m : Ω n) :
    (array O A letter hact g hM (.inl (.inl e.val.1))).val n m =
      A n ((g n m).val (.inl (.inr e.val.2)))
        ((O n).isom (inv n (label n m (.inl e))) (O n).base) := by
  have he := (g n m).step (Step.neg (.inl e))
  simp only [source, target, Step.value, Step.neg, Bool.false_eq_true, ↓reduceIte] at he
  change A n ((g n m).val (.inl (.inl e.val.1))) (O n).base = _
  rw [he, map_mul, IsometryEquiv.mul_apply, ← hinv, hact]

def excTest (n : ℕ) (m : Ω n) : X n :=
  CATZero.mid (O n).cat
    ((O n).isom (inv n (label n m (.inl excC))) (O n).base)
    ((O n).isom (inv n (label n m (.inl excY))) (O n).base)

lemma excTest_depends (n : ℕ) (a b : Ω n)
    (hab : ∀ i ∈ excI, label n a i = label n b i) :
    excTest (label := label) O inv n a = excTest (label := label) O inv n b := by
  have hc := hab (.inl excC) (by simp [excI])
  have hy := hab (.inl excY) (by simp [excI])
  simp only [excTest, hc, hy]

lemma excTest_bound (n : ℕ) (m : Ω n) : dist (O n).base (excTest (label := label) O inv n m) ≤ 2 * M := by
  let x := (O n).isom (inv n (label n m (.inl excC))) (O n).base
  let y := (O n).isom (inv n (label n m (.inl excY))) (O n).base
  have hx : dist (O n).base x ≤ M := (O n).bound _
  have hy : dist (O n).base y ≤ M := (O n).bound _
  have hxy : dist x y ≤ 2 * M := by
    have ht := dist_triangle x (O n).base y
    rw [dist_comm x (O n).base] at ht
    linarith
  have ht := dist_triangle (O n).base x (excTest (label := label) O inv n m)
  change dist (O n).base (excTest (label := label) O inv n m) ≤ _
  change dist (O n).base (excTest (label := label) O inv n m) ≤ dist (O n).base x +
    dist x (CATZero.segment (O n).cat x y (1/2)) at ht
  rw [CATZero.segment_left _ _ _ (by norm_num)] at ht
  linarith

variable [∀ index, Nonempty (L index)] [∀ index, DecidableEq (L index)]
  [∀ index, Fintype (Ω index)] [∀ index, Nonempty (Ω index)]
  (S : SamplingSequence Field Admissible L Ω label)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)

include hinv S hU in
/-- The source's decisive test is applied to the two actual C fields and
loose D field; its test depends only on the indicated two labels. -/
theorem exceptionalTest : CoreGeometry.ExceptionalTest (OrbitLimit.catZero O U)
    (fun v => limit (U := U) O A letter hact g hM (.inl v)) := by
  let p := array O A letter hact g hM (.inl (.inl 2))
  let q := array O A letter hact g hM (.inl (.inl 9))
  let o := array O A letter hact g hM (.inl (.inr 4))
  let z := array O A letter hact g hM (.inl (.inl 3))
  let J := OrbitLimit.segment p q (1/2)
  let frame (n : ℕ) (m : Ω n) := A n ((g n m).val (.inl (.inr 4)))
  have hhalf : (1/2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hp (n : ℕ) (m : Ω n) : p.val n m =
      frame n m ((O n).isom (inv n (label n m (.inl excC))) (O n).base) :=
    array_inverse O A letter hact g hM inv hinv excC n m
  have hq (n : ℕ) (m : Ω n) : q.val n m =
      frame n m ((O n).isom (inv n (label n m (.inl excY))) (O n).base) :=
    array_inverse O A letter hact g hM inv hinv excY n m
  have hJ (n : ℕ) (m : Ω n) : J.val n m = frame n m (excTest (label := label) O inv n m) := by
    rw [OrbitLimit.segment_val p q hhalf, hp, hq]
    exact (CATZero.isometry_segment (O n).cat (frame n m) _ _ hhalf).symm
  have hz (n : ℕ) (m : Ω n) : z.val n m =
      frame n m ((O n).isom (inv n (label n m (.inl excD))) (O n).base) :=
    array_inverse O A letter hact g hM inv hinv excD n m
  have hJlim : point O U J = CATZero.mid (OrbitLimit.catZero O U) (point O U p) (point O U q) :=
    OrbitLimit.point_segment p q hhalf
  have D := metricCore O A letter hact g hM S hU inv hinv
  have hrad : dist (point O U o) (point O U J) ^ 2 = 1 / 2 := by
    rw [hJlim]
    exact D.exceptional_radius (OrbitLimit.catZero O U)
  have hside : dist (point O U o) (point O U z) ^ 2 = 1 :=
    D.side (.inr 4) (.inl 3) (by decide)
  intro t ht
  have he := S.limit_fractional O hU exc_not exc_admissible inv (excTest (label := label) O inv)
    (excTest_depends O inv) hM (show 0 ≤ 2 * M by positivity) (excTest_bound O inv) frame
    o J z (fun _ _ => rfl) hJ hz (a := t) (b := t) ⟨ht.1.le,ht.2⟩ ⟨ht.1.le,ht.2⟩
  rw [hrad, hside, hJlim] at he
  convert he using 1
  ring

include O A letter hact g hM hinv S hU in
/-- No sequence of consistent literal-master-pattern actions with the
sampling conclusions can exist. -/
theorem impossible_sequence : False :=
  (metricCore O A letter hact g hM S hU inv hinv).impossible (OrbitLimit.catZero O U)
    (exceptionalTest O A letter hact g hM inv hinv S hU)

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/Selection.lean
section

namespace OAI

section
section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction

universe a b c
/-- A genuine action on an arbitrary chosen space in the specified universe. -/
structure CATActionWitness (G : Type a) [Group G] where
  Space : Type b
  metric : MetricSpace Space
  nonempty : Nonempty Space
  proper : ProperSpace Space
  complete : CompleteSpace Space
  cat : CATZero Space
  action : GeometricAction G Space

attribute [instance] CATActionWitness.metric CATActionWitness.nonempty
  CATActionWitness.proper CATActionWitness.complete

lemma catActionWitness_iff {G : Type a} [Group G] :
    Nonempty (CATActionWitness.{a,b} G) ↔ ¬ NoGeometricCATZeroAction.{b} G := by
  classical
  constructor
  · rintro ⟨W⟩ h
    exact (h W.Space W.metric W.nonempty W.proper W.complete W.cat).false W.action
  · intro h
    simp only [NoGeometricCATZeroAction, not_forall] at h
    obtain ⟨X, m, hn, hp, hc, hcat, ha⟩ := h
    exact ⟨⟨X, m, hn, hp, hc, hcat, Classical.choice (not_isEmpty_iff.mp ha)⟩⟩

namespace SamplingSequence
variable {F : Type*} [DecidableEq F] {Adm : Finset F → Prop}
  {L Ω : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n}

theorem reindex (S : SamplingSequence F Adm L Ω label) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) :
    @SamplingSequence F _ Adm (L ∘ f) (Ω ∘ f)
      (fun n => inferInstanceAs (Fintype (L (f n))))
      (fun n => inferInstanceAs (Nonempty (L (f n))))
      (fun n => inferInstanceAs (DecidableEq (L (f n))))
      (fun n => inferInstanceAs (Fintype (Ω (f n))))
      (fun n => inferInstanceAs (Nonempty (Ω (f n))))
      (fun n => label (f n)) := by
  let : ∀ n, Fintype ((L ∘ f) n) := fun n => inferInstanceAs (Fintype (L (f n)))
  let : ∀ n, Nonempty ((L ∘ f) n) := fun n => inferInstanceAs (Nonempty (L (f n)))
  let : ∀ n, DecidableEq ((L ∘ f) n) := fun n => inferInstanceAs (DecidableEq (L (f n)))
  let : ∀ n, Fintype ((Ω ∘ f) n) := fun n => inferInstanceAs (Fintype (Ω (f n)))
  let : ∀ n, Nonempty ((Ω ∘ f) n) := fun n => inferInstanceAs (Nonempty (Ω (f n)))
  refine ⟨fun e => (S.singleton e).comp hf, ?_⟩
  intro I e he ha k
  obtain ⟨η, hη, hh⟩ := S.star I e he ha k
  exact ⟨η ∘ f, hη.comp hf, hf.eventually hh⟩
end SamplingSequence

namespace MasterGraph
open IncidenceTemplate
variable {L Ω : ℕ → Type a} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → Field → L n}
  {G : ℕ → Type c} [∀ n, Group (G n)] [∀ n, Infinite (G n)]
  (letter : ∀ n, L n → G n) (inv : ∀ n, L n ≃ L n)
  (hinv : ∀ n i, letter n (inv n i) = (letter n i)⁻¹)
  (hgen : ∀ n, Subgroup.closure (Set.range (letter n)) = ⊤)
  (g : ∀ n m, Potential (label n m) (letter n))
  (S : SamplingSequence Field Admissible L Ω label)
  (Row : ∀ n, L n → Type a) [∀ n i, Fintype (Row n i)]
  (κ : ∀ n i, FiniteLaw (Row n i)) (row : ∀ n i, Row n i → Fin 5 → L n)
  (hrow : ∀ n i r, (List.ofFn (letter n ∘ row n i r)).prod = (letter n i)⁻¹)
  (hmarg : ∀ n i j l, ((κ n i).map (fun r => row n i r j)).mass l ≤ 2 / Fintype.card (L n))

include hinv hgen g S κ hrow hmarg in
/-- The geometric half of selection: any infinite-group sequence with the
literal sampling assertions and six-letter rows has a no-action member. -/
theorem exists_noAction : ∃ n, NoGeometricCATZeroAction.{b} (G n) := by
  classical
  by_contra! h
  have hw (n : ℕ) : Nonempty (CATActionWitness.{c,b} (G n)) := catActionWitness_iff.mpr (h n)
  let W n := Classical.choice (hw n)
  have hn (n : ℕ) := EnergyOrbit.exists_of_geometric (W n).cat (W n).action
    (letter n) (inv n) (hinv n) (hgen n) (Row n) (κ n) (row n) (hrow n) (hmarg n)
  choose r hr O hO using hn
  let A (n : ℕ) := MetricScale.action (W n).action.act (r := r n) (hr := hr n)
  have hact (n : ℕ) (i : L n) : A n (letter n i) = (O n).isom i := (hO n i).symm
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  exact impossible_sequence O A letter hact g (by norm_num) inv hinv S hU

include hinv hgen g S κ hrow hmarg in
/-- Eventually the groups admit no geometric CAT(0) action. -/
theorem eventually_noAction : ∀ᶠ n in atTop, NoGeometricCATZeroAction.{b} (G n) := by
  classical
  by_contra h
  obtain ⟨f, hf, hn⟩ := exists_seq_forall_of_frequently (show ∃ᶠ n in atTop,
    ¬ NoGeometricCATZeroAction.{b} (G n) from by simpa only [Filter.Frequently, not_not] using h)
  let : ∀ n, Fintype ((L ∘ f) n) := fun n => inferInstanceAs (Fintype (L (f n)))
  let : ∀ n, Nonempty ((L ∘ f) n) := fun n => inferInstanceAs (Nonempty (L (f n)))
  let : ∀ n, DecidableEq ((L ∘ f) n) := fun n => inferInstanceAs (DecidableEq (L (f n)))
  let : ∀ n, Fintype ((Ω ∘ f) n) := fun n => inferInstanceAs (Fintype (Ω (f n)))
  let : ∀ n, Nonempty ((Ω ∘ f) n) := fun n => inferInstanceAs (Nonempty (Ω (f n)))
  let : ∀ n, Group ((G ∘ f) n) := fun n => inferInstanceAs (Group (G (f n)))
  let : ∀ n, Infinite ((G ∘ f) n) := fun n => inferInstanceAs (Infinite (G (f n)))
  let R (n : ℕ) := Row (f n)
  let : ∀ n i, Fintype (R n i) := fun n i => inferInstanceAs (Fintype (Row (f n) i))
  obtain ⟨n, hh⟩ := exists_noAction (L := L ∘ f) (Ω := Ω ∘ f) (G := G ∘ f)
    (fun n => letter (f n)) (fun n => inv (f n)) (fun n => hinv (f n))
    (fun n => hgen (f n)) (fun n => g (f n)) (S.reindex f hf) R
    (fun n => κ (f n)) (fun n => row (f n)) (fun n => hrow (f n)) (fun n => hmarg (f n))
  exact hn n hh

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/IncidenceTemplate.lean
section

namespace OAI

section
section
noncomputable section
namespace HyperbolicObstruction

namespace IncidenceTemplate

abbrev Row := Fin 7 ⊕ (Unit ⊕ TwoPath)

instance instRowDecidableEq : DecidableEq Row := instDecidableEqSum

lemma card_rows : Fintype.card Row = 98 := by
  simp [Fintype.card_sum, card_twoPaths]

/-- The 98 distinct array types of the exact master pattern. -/
def rowSupport : Row → Finset Field
  | Sum.inl i => (fan i).map Function.Embedding.inl
  | Sum.inr (Sum.inl _) => Finset.univ.map Function.Embedding.inl
  | Sum.inr (Sum.inr τ) => squareSupport τ

def rowCost : Row → ℤ
  | Sum.inl i => (fan i).card - 2
  | Sum.inr (Sum.inl _) => 12
  | Sum.inr (Sum.inr _) => 2

def pattern : SparsePattern.Pattern Field Row where
  support := rowSupport
  cost := rowCost
  nonneg r := by
    rcases r with i | (_ | τ)
    · have h := fan_card_lower i
      dsimp [rowCost]
      omega
    · norm_num [rowCost]
    · norm_num [rowCost]

lemma pattern_exponent (W : Finset Field) :
    pattern.exponent W = criticalExponent W := by
  classical
  change (W.card : ℤ) - (∑ r, if rowSupport r ⊆ W then rowCost r else 0) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  dsimp only [rowSupport, rowCost]
  simp only [Finset.map_inl_subset_iff_subset_toLeft, Finset.univ_subset_iff]
  rw [count_split, Nat.cast_add, Nat.cast_sum]
  unfold criticalExponent coreExponent freshScore
  rw [Finset.sum_sub_distrib]
  ring_nf
  rfl

lemma rowSupport_card (r : Row) : 3 ≤ (rowSupport r).card := by
  rcases r with i | (_ | τ)
  · simpa [rowSupport] using fan_card_lower i
  · simp [rowSupport, card_edges]
  · have hn := twoPath_ne τ
    simp [rowSupport, squareSupport, hn]

lemma admissible_card (S : Finset Field) (hS : Admissible S) : S.card ≤ 3 := by
  rcases hS with ⟨he, hc⟩ | ⟨τ, _, hc⟩
  · have hh := Finset.card_toLeft_add_card_toRight (u := S)
    rw [he, Finset.card_empty, add_zero] at hh
    exact hh ▸ hc.1
  · omega

lemma admissible_subset {S T : Finset Field} (hT : Admissible T)
    (hST : S ⊆ T) : Admissible S := by
  rcases hT with ⟨ht, hc, hf⟩ | ⟨τ, hs, hc⟩
  · left
    refine ⟨?_, (Finset.card_le_card (Finset.toLeft_subset_toLeft hST)).trans hc, ?_⟩
    · exact Finset.subset_empty.mp (ht ▸ Finset.toRight_subset_toRight hST)
    · intro i
      exact (Finset.card_le_card (Finset.inter_subset_inter_right
        (Finset.toLeft_subset_toLeft hST))).trans (hf i)
  · exact Or.inr ⟨τ, hST.trans hs, (Finset.card_le_card hST).trans hc⟩

/-- The closure and its whole-integer positive margin with no uninstantiated
budget hypotheses: this is the exact master-pattern closure of Section 4. -/
theorem exists_critical_closure (I : Finset Field) (e : Field) (he : e ∉ I)
    (hadm : Admissible (insert e I)) :
    ∃ U : Finset Field, I ⊆ U ∧ criticalExponent U = I.card ∧ e ∉ U ∧
      ∀ V : Finset Field, V.Nonempty → Disjoint V U →
        1 ≤ criticalExponent (U ∪ V) - criticalExponent U := by
  have hcard := admissible_card _ hadm
  rw [Finset.card_insert_of_notMem he] at hcard
  have hsmall : I.card ≤ 2 := by omega
  have hnone (r : Row) : ¬rowSupport r ⊆ I := by
    intro hs
    have hle := Finset.card_le_card hs
    have hlo := rowSupport_card r
    omega
  have hi : pattern.exponent I = I.card :=
    pattern.exponent_eq_card I hnone
  have hIadm := admissible_subset hadm (Finset.subset_insert e I)
  obtain ⟨U, hu, hc, heu, hgap⟩ := pattern.critical_closure I e he hi
    (fun W hW => by rw [pattern_exponent]; exact criticalExponent_admissible I W hIadm hW)
    (fun W hW => by rw [pattern_exponent]; exact criticalExponent_admissible _ W hadm hW)
  refine ⟨U, hu, ?_, heu, ?_⟩
  · simpa only [pattern_exponent] using hc
  · intro V hV hdis
    simpa only [pattern_exponent] using hgap V hV hdis

end IncidenceTemplate
end HyperbolicObstruction
end
end

section

end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/FiniteFlatFacets.lean
section

namespace OAI

section


noncomputable section
namespace HyperbolicObstruction
variable {V G : Type*} [DecidableEq V] [Group G]
variable (f : V → V → G) (hs : ∀ a, f a a = 1)
  (hr : ∀ a b, f b a = (f a b)⁻¹)

include hs hr

lemma flat_three_potential {a b c : V} (h : f a b * f b c = f a c)
    {x y : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V)) :
    f x y = (f a x)⁻¹ * f a y := by
  have hbc : f b c = (f a b)⁻¹ * f a c := by rw [← h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> subst x <;> subst y
  · simp [hs]
  · simp [hs]
  · simp [hs]
  · simp [hs,hr a b]
  · simp [hs]
  · exact hbc
  · simp [hs,hr a c]
  · rw [hr b c,hbc,mul_inv_rev,inv_inv]
  · simp [hs]

lemma flat_three {a b c : V} (h : f a b * f b c = f a c)
    {x y z : V} (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V))
    (hz : z ∈ ({a,b,c} : Finset V)) : f x y * f y z = f x z := by
  rw [flat_three_potential f hs hr h hx hy,flat_three_potential f hs hr h hy hz,
    flat_three_potential f hs hr h hx hz]
  simp [mul_assoc]

lemma flat_two {a b x y z : V} (hx : x ∈ ({a,b} : Finset V))
    (hy : y ∈ ({a,b} : Finset V)) (hz : z ∈ ({a,b} : Finset V)) :
    f x y * f y z = f x z := by
  exact flat_three f hs hr (a := a) (b := b) (c := b) (by simp [hs])
    (by simpa using hx) (by simpa using hy) (by simpa using hz)
end HyperbolicObstruction
end
end

section

end

end OAI

end
