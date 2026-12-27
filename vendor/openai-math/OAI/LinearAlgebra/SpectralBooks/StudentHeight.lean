-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.MachineLookup
import OAI.LinearAlgebra.SpectralBooks.Selector
import OAI.LinearAlgebra.SpectralBooks.StudentThreshold
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.WireRoot
import OAI.LinearAlgebra.SpectralBooks.IncrementLimit
import Mathlib.Analysis.Convex.Function
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import OAI.LinearAlgebra.SpectralBooks.StudentOptimizer
import OAI.LinearAlgebra.SpectralBooks.StudentQuotient

-- OAI/LinearAlgebra/SpectralBooks/CubeTable/ManyRelocationPricing.lean
section

/-! # From finite exterior splits to a coupled relocation inequality

The number of rounds is fixed before taking large tensor powers. At each
coordinate its original transport bound controls every midpoint in the finite
tree. A selected path accumulates at most one slack per level, independently
for the interior and endpoint estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology
namespace CubeTable

variable {r : ℕ}

/-- Gap ranges contained in the prescribed wire-price bounds for every mark. -/
def AdmissibleGaps (g : Fin r → ℝ) (N : CubeTable r) : Prop :=
  ∀ i, -g i ≤ lower N i ∧ upper N i ≤ g i

theorem admissibleGaps_of_transport {g : Fin r → ℝ} {N : CubeTable r}
    (h : ∀ i x, |gap N i x| ≤ g i) : AdmissibleGaps g N :=
  fun i => ⟨lower_ge_of_forall _ _ (fun x => (abs_le.mp (h i x)).1),
    upper_le_of_forall _ _ (fun x => (abs_le.mp (h i x)).2)⟩

theorem AdmissibleGaps.child {g : Fin r → ℝ} {N : CubeTable r} (h : AdmissibleGaps g N)
    (i : Fin r) (b : Bool) : AdmissibleGaps g (child N i b) :=
  fun j => ⟨(h j).1.trans (lower_le_child N i j b), (upper_child_le N i j b).trans (h j).2⟩

theorem AdmissibleGaps.abs_midpoint_le {g : Fin r → ℝ} {N : CubeTable r}
    (h : AdmissibleGaps g N) (i : Fin r) : |midpoint N i| ≤ g i :=
  abs_le.mpr ⟨(h i).1.trans (midpoint_mem N i).1, (midpoint_mem N i).2.trans (h i).2⟩

/-- One-sided endpoint comparison of an actual node and its ideal table. -/
def EndpointBound (actual table : CubeTable r) (slack : ℝ) : Prop :=
  ∀ x, actual x ≤ table x + slack

/-- One geometric split selects a child whose interior price pays at most the
split error, including the cost of summing, and whose endpoint bounds pay at
most that error on top of their existing slack. -/
def SelectedSplit {X : Type*} (endpoint : X → CubeTable r) (inside : X → ℝ)
    (ε : ℝ) (N : CubeTable r) (i : Fin r) : Prop :=
  ∀ x σ, 0 ≤ σ → EndpointBound (endpoint x) N σ →
    ∃ y b, inside x ≤ inside y + ε ∧ EndpointBound (endpoint y) (child N i b) (σ + ε)

/-- Eliminate fixed-depth and power-normalization errors. The leaf functional
may be any endpoint estimate whose excess over `B` is bounded by the maximal
coordinate variation times `K`. In the coupling application `K = 2r`. -/
theorem root_le_of_selected_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d B K : ℝ} (hM : AdmissibleGaps g M)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (leaf : ∀ᶠ n : ℕ in atTop, ∀ (y : X n) (N : CubeTable r) (σ ω : ℝ),
      N ≤ M → 0 ≤ ω → (∀ i, width N i ≤ ω) → EndpointBound (endpoint n y) N σ →
        inside n y ≤ B + K * ω + σ) : d ≤ B := by
  let W := ∑ i : Fin r, |width M i|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw (i : Fin r) : width M i ≤ W :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (width M j)) (Finset.mem_univ i))
  apply relocation_width_limit (w := K * W)
  intro a
  let sites := ManyRelocation.rounds r a
  have he (ε : ℝ) (hε : 0 < ε) :
      d ≤ (B + K * W / 2 ^ a) + (2 * sites.length) * ε := by
    have hcheck := ManyRelocation.eventually_atEveryNode child
      (fun n => SelectedSplit (endpoint n) (inside n) ε) (AdmissibleGaps g)
      (fun _ i b h => h.child i b) (fun N i h => step ε hε N i (h.abs_midpoint_le i)) sites M hM
    obtain ⟨n, ⟨⟨hd, hR⟩, htree⟩, hleaf⟩ := ((hroot.and hcheck).and leaf).exists
    have hentry : EndpointBound (endpoint n (root n)) M 0 := fun x => by simpa using hR x
    obtain ⟨y, N, path, interior, bound⟩ := ManyRelocation.selectedLeaf child (inside n)
      (fun x => EndpointBound (endpoint n x)) _ hε.le
      (fun x N i σ ok hs hx => ok x σ hs hx) sites M (root n) le_rfl hentry htree
    have hNM := ManyRelocation.le_of_reaches child child_le path
    have hsmall (i : Fin r) : width N i ≤ W / 2 ^ a := by
      have h := ManyRelocation.width_at_leaf child width width_child
        (fun N j k b _ => width_child_le N j k b) path i
      simp only [sites, ManyRelocation.count_rounds] at h
      exact h.trans (div_le_div_of_nonneg_right (hw i) (by positivity))
    have hprice := hleaf y N _ (W / 2 ^ a) hNM (by positivity) hsmall bound
    simp only [zero_add] at interior bound hprice
    rw [← mul_div_assoc] at hprice
    linarith
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hzero.const_mul (2 * (sites.length : ℝ))).const_add (B + K * W / 2 ^ a)
  apply ge_of_tendsto' (by simpa using hlim)
  exact fun k => he _ (by positivity)

theorem IsCoupling.cost_le_of_endpointBound {π N M : CubeTable r} {t : Fin r → ℝ} {σ : ℝ}
    (hπ : IsCoupling π t) (h : EndpointBound N M σ) : cost π N ≤ cost π M + σ := by
  calc
    _ ≤ ∑ x, π x * (M x + σ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hπ.nonneg x)
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.total, cost]

/-- Independent relocation at each actual node, together with the exterior split
at every admissible midpoint, gives the root bound for every coupling of the
prescribed marginals. -/
theorem manySiteCoupledRelocation {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d : ℝ} (hM : AdmissibleGaps g M) {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (hind : ∀ᶠ n : ℕ in atTop, ∀ y, inside n y ≤ cost (independent t) (endpoint n y))
    (π : CubeTable r) (hπ : IsCoupling π t) : d ≤ cost π M := by
  apply root_le_of_selected_splits endpoint inside root M g (K := 2 * r) hM hroot step
  filter_upwards [hind] with n hn
  intro y N σ ω hN hω hw hB
  have hprod := independent_isCoupling ht
  linarith [hn y, hprod.cost_le_of_endpointBound hB,
    cost_le_cost_of_width hprod hπ N hω hw, cost_mono hπ hN]

/-- All coordinates use the same Bernoulli outcome, including the case of no marks. -/
noncomputable def synchronized (r : ℕ) (t : ℝ) : CubeTable r := fun x =>
  (if (fun _ => false) = x then 1-t else 0) + (if (fun _ => true) = x then t else 0)

theorem synchronized_isCoupling {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsCoupling (synchronized r t) (fun _ => t) := by
  constructor
  · intro x
    unfold synchronized
    split_ifs <;> linarith [ht.1, ht.2]
  · simp [synchronized, Finset.sum_add_distrib]
  · intro i
    have hm (x : Fin r → Bool) : (if x i then synchronized r t x else 0) =
        if (fun _ => true) = x then t else 0 := by
      by_cases h0 : (fun _ => false) = x
      · subst x
        have hne : (fun _ : Fin r => true) ≠ (fun _ => false) :=
          fun h => Bool.noConfusion (congrFun h i)
        simp [hne]
      by_cases h1 : (fun _ => true) = x
      · subst x
        simp [synchronized, h0]
      simp [synchronized, h0, h1]
    simp [hm]

theorem cost_synchronized (t : ℝ) (M : CubeTable r) :
    cost (synchronized r t) M = (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simp [cost, synchronized, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The corresponding bound along synchronized geodesics. -/
theorem synchronized_of_forall_couplings {d t : ℝ} {M : CubeTable r}
    (ht : t ∈ Set.Icc 0 1)
    (h : ∀ π : CubeTable r, IsCoupling π (fun _ => t) → d ≤ cost π M) :
    d ≤ (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simpa only [cost_synchronized] using h _ (synchronized_isCoupling ht)

end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/MovingTensorStep.lean
section

/-! # One actual tensor step of the many-index relocation tree

At a chosen interior placement, one of the two exterior children retains the
parent price up to the ordinary sum loss. At every endpoint placement the same
child obeys both its unchanged-endpoint bound and its opposite-endpoint bound.
Subtracting the middle exterior wire cost implements the clipping of the table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Function Real

namespace SiteTensor.Relocation

open Exterior

variable {r : ℕ} {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

private abbrev value {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q) (p : Fin r → J) :=
  rawLogPrice φ scale (s.grouped p)

private theorem value_marked {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q)
    (i : Fin r) (p : Fin r → J) :
    value φ scale s p = rawLogPrice φ scale ((marked (s.backgroundLeg i) _ (s.markedCoeff i)).group
      (placeMark (s.background i p) (p i))) := by
  simp only [value, rawLogPrice, s.ofRaw_grouped_eq_marked i p]

/-- The selected-branch property used in the finite Boolean-cube recursion,
with a real tensor at every node and the accumulated wire cost in its account. -/
theorem moving_selectedSplit {scale : ℝ} (hs : 0 ≤ scale) {n : ℕ} (hn : 0 < n)
    (a b z : Fin r → J) (N : CubeTable r) (i : Fin r)
    (hmid : |CubeTable.midpoint N i| ≤ n * rawWireDistance φ scale (a i) (b i))
    {ε : ℝ} (hε : scale ≤ ε) :
    CubeTable.SelectedSplit
      (fun (x : MovingNode J K (fun _ : Fin r ↦ 2 ^ n)) k ↦
        movingNodePrice φ scale x (cornerAt a b k))
      (fun x ↦ movingNodePrice φ scale x z) ε N i := by
  let d := rawWireDistance φ scale (a i) (b i)
  have hd : 0 ≤ d := rawLogPrice_nonneg φ hs _
  obtain ⟨l, hl, hhi, hlo⟩ := relocation_level_bounds_for_threshold hn hd hmid
  let Q := 2 ^ n
  let L (j : ℕ) := Level Q j
  let hlev (j : ℕ) (hj : j ≤ Q) : Nonempty (Level Q j) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hj
  have hQ : l + 2 ≤ Q := hl
  let : Nonempty (Level Q l) := hlev l (by omega)
  let : Nonempty (Level Q (l+1)) := hlev _ (by omega)
  let : Nonempty (Level Q (l+2)) := hlev _ hQ
  let cost (j : ℕ) := d * logb 2 (Fintype.card (L j))
  have hposcost : cost (l+2) - cost (l+1) ≤ CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hhi
  have hnegcost : cost l - cost (l+1) ≤ -CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hlo
  intro x σ _ hbound
  let s := x.1.val
  let T := s.markedCoeff i
  let upper := s.child i (L (l+1)) (a i) (b i)
    (plusCoeff T (create (b := l+1) K) (contract K))
  let lower := s.child i (L (l+1)) (a i) (b i)
    (minusCoeff T (contract (b := l) K) (create K))
  let childState (v : Bool) := if v then lower else upper
  let site (v : Bool) := if v then b i else a i
  have parent (p : Fin r → J) (t : J) :
      value φ scale s (update p i t) = rawLogPrice φ scale
        ((marked (s.backgroundLeg i) _ T).group (placeMark (s.background i p) t)) := by
    rw [value_marked φ scale s i, s.background_update_same, update_self]
  have upperBounds (p : Fin r → J) :
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale upper (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (b i)) + cost (l+2) := by
    simp only [parent, upper, value, s.grouped_child, update_self, s.background_update_same]
    exact plus_endpoint_prices φ hs T (create (b := l+1) K) (contract K)
      (s.background i p) (a i) (b i)
  have lowerBounds (p : Fin r → J) :
      value φ scale lower (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (a i)) + cost l := by
    simp only [parent, lower, value, s.grouped_child, update_self, s.background_update_same]
    exact minus_endpoint_prices φ hs T (contract (b := l) K) (create K)
      (s.background i p) (a i) (b i)
  have endpoints (v : Bool) (p : Fin r → J) (k : Bool) :
      value φ scale (childState v) (update p i (site k)) ≤ value φ scale s (update p i (site k)) + cost (l+1) := by
    cases v <;> cases k
    · exact (upperBounds p).1
    · exact (upperBounds p).2.1
    · exact (lowerBounds p).1
    · exact (lowerBounds p).2.1
  have opposite (v : Bool) (p : Fin r → J) :
      value φ scale (childState v) (update p i (site v)) ≤
        value φ scale s (update p i (site (!v))) + cost (l+1) +
          (if v then -CubeTable.midpoint N i else CubeTable.midpoint N i) := by
    cases v
    · change value φ scale upper (update p i (a i)) ≤
        value φ scale s (update p i (b i)) + cost (l+1) + CubeTable.midpoint N i
      linarith only [(upperBounds p).2.2, hposcost]
    · change value φ scale lower (update p i (b i)) ≤
        value φ scale s (update p i (a i)) + cost (l+1) + -CubeTable.midpoint N i
      linarith only [(lowerBounds p).2.2, hnegcost]
  have hsel := select_split (b := l) φ hs T (s.marked_ne_zero i x.1.property) (s.background i z)
    (z i) (a i) (b i)
  have hw : rawLogPrice φ scale (wire K (Level (2^n) (l+1)) (a i) (b i)) = cost (l+1) :=
    rawLogPrice_group_diagonal φ ![a i,b i] scale
  have winner : ∃ v : Bool, (childState v).T.coeff ≠ 0 ∧
      value φ scale s z + cost (l+1) ≤ value φ scale (childState v) z + scale := by
    rcases hsel with ⟨hnz, hb⟩ | ⟨hnz, hb⟩
    · refine ⟨false, hnz, ?_⟩
      simpa only [childState, Bool.false_eq_true, ite_false, upper, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
    · refine ⟨true, hnz, ?_⟩
      simpa only [childState, ite_true, lower, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
  obtain ⟨v, hnz, hv⟩ := winner
  let y : MovingNode J K (fun _ : Fin r ↦ 2^n) := (⟨childState v, hnz⟩, x.2 + cost (l+1))
  refine ⟨y, v, ?_, ?_⟩
  · change value φ scale s z - x.2 ≤ value φ scale (childState v) z - (x.2 + cost (l+1)) + ε
    linarith
  · intro k
    let p := cornerAt a b k
    have hp : update p i (site (k i)) = p := update_eq_self ..
    have h₁ := endpoints v p (k i)
    rw [hp] at h₁
    have hold := hbound k
    change value φ scale s p - x.2 ≤ N k + σ at hold
    change value φ scale (childState v) p - (x.2 + cost (l+1)) ≤ CubeTable.child N i v k + (σ+ε)
    have he : 0 ≤ ε := hs.trans hε
    simp only [CubeTable.child]
    split <;> rename_i hk
    · rw [← min_add_add_right]
      apply le_min
      · linarith
      · have h₂ := opposite v p
        rw [← hk, hp] at h₂
        have hm := hbound (update k i (!v))
        change value φ scale s (cornerAt a b (update k i (!v))) - x.2 ≤ N (update k i (!v)) + σ at hm
        rw [cornerAt_update] at hm
        change value φ scale s (update p i (site (!v))) - x.2 ≤ _ at hm
        rw [hk] at h₂
        linarith
    · linarith

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/Joint.lean
section

/-! # Joint convexity of arbitrary placed tensors

Pad the local bases to a common dyadic size, which preserves the tensor's
restriction class at every placement. The marks of every tensor power then
have the same dimension in the exterior splitting argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open Filter
open scoped Topology Classical

namespace SiteTensor

open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

private def dyadicRoot (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2 ^ k) (n : ℕ) :
    MovingNode J K (fun _ : Fin r => 2 ^ (k*n)) := by
  let R := MovingTensor.ofRaw (J := J) (q := fun _ : Fin r => 2 ^ (k*n)) (T.powerTensor n)
    (fun i => Fintype.equivFinOfCardEq (by
      change Fintype.card (Fin n → T.Leg i) = 2 ^ (k*n)
      simp [hcard, pow_mul]))
  exact (⟨R, T.powerTensor_ne_zero hT n⟩, 0)

private theorem dyadic_admissible
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (k : ℕ) (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k)
    (a b : Fin r → J) : CubeTable.AdmissibleGaps (fun i => k * rawWireDistance φ c (a i) (b i))
      (fun x => rawLogPrice φ c (T.group (cornerAt a b x))) := by
  apply CubeTable.admissibleGaps_of_transport
  intro i x
  let p := Function.update (cornerAt a b x) i (a i)
  let v := Function.update (cornerAt a b x) i (b i)
  have h := rawLogPrice_transport φ c hc T p v
  have hsum : (∑ j, rawWireDistance φ c (p j) (v j) * Real.logb 2 (Fintype.card (T.Leg j))) =
      k * rawWireDistance φ c (a i) (b i) := by
    rw [Finset.sum_eq_single i]
    · simp [p, v, hcard, Real.logb_pow, mul_comm]
    · intro j _ hji
      simp [p, v, Function.update_of_ne hji, rawWireDistance_self φ c hc]
    · simp
  rw [hsum] at h
  simpa [CubeTable.gap, cornerAt_update, p, v] using h

private theorem dyadic_coupled [NeZero r]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k) (a z b : Fin r → J)
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  let M : CubeTable r := fun e => rawLogPrice φ c (T.group (cornerAt a b e))
  let endpoint (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) (e : Fin r → Bool) :=
    movingNodePrice φ (c/n) y (cornerAt a b e)
  let inside (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) := movingNodePrice φ (c/n) y z
  have hw (n : ℕ) (p q : J) : rawWireDistance φ (c/n) p q = rawWireDistance φ c p q / n := by
    unfold rawWireDistance rawLogPrice
    ring
  have rootPrice (n : ℕ) (hn : 0 < n) (p : Fin r → J) :
      movingNodePrice φ (c/n) (dyadicRoot T hT k hcard n) p = rawLogPrice φ c (T.group p) := by
    change rawLogPrice φ (c/n) ((T.powerTensor n).group p) - 0 = _
    rw [sub_zero, rawLogPrice_group_powerTensor]
    unfold rawLogPrice
    field_simp
  apply CubeTable.manySiteCoupledRelocation endpoint inside (dyadicRoot T hT k hcard) M
    (fun i => k * rawWireDistance φ c (a i) (b i)) (dyadic_admissible φ c hc T k hcard a b)
    ht ?_ ?_ ?_ π hπ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨(rootPrice n hn z).ge, fun e => (rootPrice n hn _).le⟩
  · intro ε hε N i hmid
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const hε
    filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsc
    refine moving_selectedSplit φ (by positivity) (Nat.mul_pos hk hn) a b z N i ?_ hsc.le
    rw [hw, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]
    exact hmid
  · refine .of_forall fun n y => movingNodePrice_independent y φ (c/n) (by positivity) a b z t ht ?_ ?_
    · intro i
      rw [hw, hw, hza, mul_div_assoc]
    · intro i
      rw [hw, hw, hzb, mul_div_assoc]

/-- Proposition 2.5 of the circuit dichotomy paper, at arbitrary finite spectral
points over any field. The coupling has the prescribed marginal at each mark
and the tensor may have arbitrary finite local dimensions. A mark with equal
endpoints is held fixed. -/
theorem rawLogPrice_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have he (x : Fin 0 → Bool) : cornerAt a b x = z := Subsingleton.elim _ _
    simp only [CubeTable.cost, he, ← Finset.sum_mul, hπ.total, one_mul, le_refl]
  let : NeZero r := ⟨hr⟩
  by_cases hT : T.coeff = 0
  · have hzero (p : Fin r → J) : rawLogPrice φ c (T.group p) = 0 :=
      rawLogPrice_zero φ c _ (funext fun x => congrFun hT _)
    simp [hzero, CubeTable.cost]
  obtain ⟨k,hk,U,hcard,hU⟩ := T.exists_dyadic_padding
  have he (p : Fin r → J) : rawLogPrice φ c (T.group p) = rawLogPrice φ c (U.group p) := by
    change c * Real.logb 2 (φ.val _ : ℝ) = _
    have eqClass : ofRaw (T.group p) = ofRaw (U.group p) := ofRaw_eq_iff.mpr
      ⟨Raw.group_restricts p hU.1, Raw.group_restricts p hU.2⟩
    rw [eqClass]
    rfl
  simp only [he]
  exact dyadic_coupled φ c hc U (hU.coeff_ne_zero_iff.mp hT) k hk hcard a z b t ht hza hzb π hπ

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlacedCoupledRelocation.lean
section

/-! # Joint convexity for arbitrary tensors placed in a spectral space

Group all endpoint and intermediate positions at one finite set of labels. A
single normalized point computes the prices of all tensors on these labels,
including the wires which determine their distances.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Set

namespace SpectralPlacementPrices
open SiteTensor Relocation

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- Coupled relocation of an arbitrary tensor over a field. The marginals may
differ between marks, and the endpoint choices may be dependent. -/
theorem price_coupled_relocation {r : ℕ} (T : Raw.{0} (Fin r) K) (a z b : Fin r → X)
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (hza : ∀ i, dist (z i) (a i) = t i * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t i) * dist (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    P.price T z ≤ CubeTable.cost π (fun x ↦ P.price T (fun i ↦ if x i then b i else a i)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hc (x : Fin 0 → Bool) : (fun i ↦ if x i then b i else a i) = z := Subsingleton.elim _ _
    simp only [CubeTable.cost, hc, ← Finset.sum_mul, hπ.total, one_mul, le_rfl]
  let : NeZero r := ⟨hr⟩
  let points (v : Fin r × Fin 3) := ![a v.1, z v.1, b v.1] v.2
  let label (k : Fin 3) (i : Fin r) : Fin r × Fin 3 := (i,k)
  have his (x : Fin r → Bool) : (fun i ↦ if x i then b i else a i) = points ∘ cornerAt (label 0) (label 2) x := by
    funext i
    cases hx : x i <;> simp [cornerAt, hx, points, label]
  change P.price T (points ∘ label 1) ≤ _
  rcases P.zero_or_common_group_price points with hzero | ⟨φ,c,hc,hprice⟩
  · simp only [his, hzero, CubeTable.cost, mul_zero, Finset.sum_const_zero, le_rfl]
  · have hd (p q : Fin r × Fin 3) : rawWireDistance φ c p q = dist (points p) (points q) :=
      (hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![p,q]).symm.trans (P.wire _)
    simp only [his, hprice]
    apply rawLogPrice_coupled_relocation φ c hc.le T (label 0) (label 1) (label 2) t ht _ _ π hπ
    · intro i
      rw [hd, hd]
      exact hza i
    · intro i
      rw [hd, hd]
      exact hzb i

/-- The synchronized endpoint coupling, with an arbitrary finite mark type. -/
theorem price_le_of_common_fraction {I : Type} [Fintype I] (T : Raw.{0} I K) (a z b : I → X)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hza : ∀ i, dist (z i) (a i) = t * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t) * dist (a i) (b i)) :
    P.price T z ≤ (1-t) * P.price T a + t * P.price T b := by
  let e := Fintype.equivFin I
  let V := T.group e
  have he (p : I → X) : P.price T p = P.price V (p ∘ e.symm) := by
    have hp : (p ∘ e.symm) ∘ e = p := by funext i; simp
    simpa only [hp, V] using P.group T e (p ∘ e.symm)
  let M : CubeTable (Fintype.card I) := fun u ↦ P.price V (fun i ↦ if u i then b (e.symm i) else a (e.symm i))
  have h := CubeTable.synchronized_of_forall_couplings (M := M) ht
    (P.price_coupled_relocation V (a ∘ e.symm) (z ∘ e.symm) (b ∘ e.symm) (fun _ ↦ t)
      (fun _ ↦ ht) (fun i ↦ hza (e.symm i)) (fun i ↦ hzb (e.symm i)))
  rw [he z, he a, he b]
  exact h

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/JointConvexity.lean
section

/-! # Joint convexity for a finite family of marked indices

The endpoint law below is specified by its nonnegative masses and its
one-index marginals. This formulation permits any finite type of index names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical

namespace SpectralPlacementPrices
open SiteTensor Relocation

/-- Joint convexity of placement, in the probability-law form of
Proposition 2.5. A fixed index is represented by equal endpoint positions. -/
theorem joint_convexity {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (a z b : I → X) (t : I → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, dist (z i) (a i) = t i * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t i) * dist (a i) (b i))
    (μ : (I → Bool) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hmarg : ∀ i, (∑ x, if x i then μ x else 0) = t i) :
    P.price T z ≤ ∑ x : I → Bool, μ x * P.price T (fun i => if x i then b i else a i) := by
  let e := Fintype.equivFin I
  let f := e.arrowCongr (Equiv.refl Bool)
  let V := T.group e
  let π : CubeTable (Fintype.card I) := fun v => μ (f.symm v)
  have he (p : I → X) : P.price T p = P.price V (p ∘ e.symm) := by
    simpa [V, Function.comp_def] using P.group T e (p ∘ e.symm)
  have hπ : CubeTable.IsCoupling π (t ∘ e.symm) := by
    refine ⟨fun v => hμ (f.symm v), ?_, ?_⟩
    · exact (f.symm.sum_comp μ).trans hmass
    · intro j
      refine Eq.trans ?_ (hmarg (e.symm j))
      refine Fintype.sum_equiv f.symm _ _ fun x => ?_
      have hx : f.symm x (e.symm j) = x j := by simp [f, Equiv.arrowCongr]
      simp only [hx, π]
  have h := P.price_coupled_relocation V (a ∘ e.symm) (z ∘ e.symm) (b ∘ e.symm) (t ∘ e.symm)
    (fun j => ht (e.symm j)) (fun j => hza (e.symm j)) (fun j => hzb (e.symm j)) π hπ
  rw [he z]
  refine h.trans_eq ?_
  unfold CubeTable.cost
  refine Fintype.sum_equiv f.symm _ _ fun v => ?_
  rw [he]
  apply congrArg (μ (f.symm v) * ·)
  apply congrArg (P.price V)
  funext j
  have hx : f.symm v (e.symm j) = v j := by simp [f, Equiv.arrowCongr]
  simp only [Function.comp_apply, hx]

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ConvexOnPrice.lean
section

/-! # Joint convexity of tensor prices in a normed real spectral space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

/-- All placed tensor prices are jointly convex in a normed real vector space
with spectral prices. -/
theorem SpectralPlacementPrices.convexOn_price {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : SpectralPlacementPrices K E)
    {I : Type} [Fintype I] (T : Raw.{0} I K) :
    ConvexOn ℝ Set.univ (P.price T) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have heq (u v : E) : a • u + b • v - u = b • (v-u) := by
    rw [show a = 1-b by linarith, sub_smul, one_smul, smul_sub]
    abel
  have heq' (u v : E) : a • u + b • v - v = a • (u-v) := by
    rw [show b = 1-a by linarith, sub_smul, one_smul, smul_sub]
    abel
  have h := P.price_le_of_common_fraction T x (a • x + b • y) y b
    ⟨hb, by linarith⟩ (fun i ↦ by
      rw [dist_eq_norm ((a • x + b • y) i)]
      change ‖a • x i + b • y i - x i‖ = b * dist (x i) (y i)
      rw [heq, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm, dist_comm]) (fun i ↦ by
      rw [dist_eq_norm ((a • x + b • y) i)]
      change ‖a • x i + b • y i - y i‖ = (1-b) * dist (x i) (y i)
      rw [heq', norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm, show 1-b=a by linarith])
  simpa only [smul_eq_mul, show 1-b=a by linarith] using h

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BasisSumClass.lean
section

/-! # Finite tagged sums of basis presentations in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {K : Type*} [CommSemiring K]

/-- The raw tensor associated with a list of basis terms, allowing repetitions. -/
abbrev basisRaw {S : Type} [Fintype S] {A : I → Type} [∀ i, Fintype (A i)]
    (term : S → ∀ i, A i) : Raw I K :=
  ⟨A, inferInstance, Crossing.basisTensor term⟩

omit [Nonempty I] in
private theorem basisRaw_reindex {S S' : Type} [Fintype S] [Fintype S']
    {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : S → ∀ i, A i) (b : S' → ∀ i, B i) (e : S ≃ S') (f : ∀ i, A i ≃ B i)
    (hf : ∀ s i, f i (a s i) = b (e s) i) :
    ofRaw (K := K) (basisRaw a) = ofRaw (basisRaw b) := by
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent f ?_)
  intro (x : ∀ i, A i)
  simp only [basisRaw, Crossing.basisTensor]
  apply Fintype.sum_equiv e
  intro s
  have h : (fun i => f i (x i)) = b (e s) ↔ x = a s := by
    simp only [funext_iff, ← hf, Equiv.apply_eq_iff_eq]
  simp only [h]

private theorem push_basis {S X Y : Type*} [Fintype S] [Fintype X]
    [DecidableEq X] [DecidableEq Y] (f : X → Y) (a : S → X) (y : Y) :
    pushCoeff f (fun x => ∑ s, if x = a s then (1 : K) else 0) y =
      ∑ s, if y = f (a s) then 1 else 0 := by
  unfold pushCoeff
  have hx (x : X) : (if f x = y then ∑ s, if x = a s then (1 : K) else 0 else 0) =
      ∑ s, if x = a s then (if f x = y then 1 else 0) else 0 := by
    by_cases h : f x = y <;> simp [h]
  simp_rw [hx]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [eq_comm]

private def sumTerm {S R : Type} {A B : I → Type}
    (a : S → ∀ i, A i) (b : R → ∀ i, B i) : S ⊕ R → ∀ i, A i ⊕ B i :=
  Sum.elim (fun s i => .inl (a s i)) (fun r i => .inr (b r i))

omit [Nonempty I] in
private theorem basisRaw_sumTerm {S R : Type} [Fintype S] [Fintype R]
    {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : S → ∀ i, A i) (b : R → ∀ i, B i) :
    ofRaw (K := K) (basisRaw (sumTerm a b)) = ofRaw (basisRaw a) + ofRaw (basisRaw b) := by
  rw [← ofRaw_add]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (fun i => Equiv.refl (A i ⊕ B i))
  intro (x : ∀ i, A i ⊕ B i)
  let (i : I) : DecidableEq (A i ⊕ B i) := fun _ _ => Classical.propDecidable _
  change Crossing.basisTensor (sumTerm a b) x = sumCoeff (Crossing.basisTensor a) (Crossing.basisTensor b) x
  simp only [Fintype.sum_sum_type, sumCoeff, Crossing.basisTensor]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (push_basis (K := K) (fun (y : ∀ i, A i) i => (Sum.inl (y i) : A i ⊕ B i)) a x).symm
  · exact (push_basis (K := K) (fun (y : ∀ i, B i) i => (Sum.inr (y i) : A i ⊕ B i)) b x).symm

private def sigmaOption {E : Type} (A : Option E → Type) :
    (Σ l, A l) ≃ A none ⊕ (Σ l, A (some l)) where
  toFun
    | ⟨none, a⟩ => .inl a
    | ⟨some l, a⟩ => .inr ⟨l, a⟩
  invFun
    | .inl a => ⟨none, a⟩
    | .inr ⟨l, a⟩ => ⟨some l, a⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

/-- Tagging the basis terms at every site represents the sum of their tensor classes. -/
theorem ofRaw_sumBasis {E : Type} [Fintype E] {S : E → Type}
    [∀ l, Fintype (S l)] {A : E → I → Type} [∀ l i, Fintype (A l i)]
    (term : ∀ l, S l → ∀ i, A l i) :
    ofRaw (K := K) (basisRaw (Crossing.sumBasis term)) = ∑ l, ofRaw (basisRaw (term l)) := by
  revert term
  let P (E : Type) [Fintype E] := ∀ {S : E → Type} [∀ l, Fintype (S l)]
    {A : E → I → Type} [∀ l i, Fintype (A l i)] (term : ∀ l, S l → ∀ i, A l i),
    ofRaw (K := K) (basisRaw (Crossing.sumBasis term)) = ∑ l, ofRaw (basisRaw (term l))
  apply (show P E from ?_)
  apply Fintype.induction_empty_option (P := fun E _ => P E)
  · intro α β _ e ih S _ A _ term
    let : Fintype α := Fintype.ofEquiv β e.symm
    let t (l : α) := term (e l)
    calc
      _ = ofRaw (K := K) (basisRaw (Crossing.sumBasis t)) := Eq.symm <|
        basisRaw_reindex _ _ (Equiv.sigmaCongrLeft e) (fun i => Equiv.sigmaCongrLeft (β := fun l => A l i) e)
          (fun _ _ => rfl)
      _ = _ := (ih t).trans (Fintype.sum_equiv e _ _ (fun _ => rfl))
  · intro S _ A _ term
    rw [Fintype.sum_empty]
    change ofRaw _ = ofRaw (Raw.zero I K)
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (fun i => Equiv.equivOfIsEmpty (Σ l, A l i) PEmpty)
    intro x
    exact isEmptyElim ((x (Classical.arbitrary I)).1)
  · intro α _ ih S _ A _ term
    let t (l : α) := term (some l)
    rw [Fintype.sum_option]
    calc
      _ = ofRaw (K := K) (basisRaw (sumTerm (term none) (Crossing.sumBasis t))) := by
        apply basisRaw_reindex _ _ (sigmaOption S) (fun i => sigmaOption (fun l => A l i))
        rintro ⟨_ | _, _⟩ _ <;> rfl
      _ = _ := by rw [basisRaw_sumTerm, ih t]

end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ProfileNetworkProduct.lean
section

/-! # Parallel products of wire networks

Concatenating the wire lists lets each local table evaluate all factors on their
respective blocks. The shared strings of different factors vary independently.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- A parallel product of networks, pulled back along a block map at each site,
is a single network whose wire cost is the sum of the costs of the factors. -/
theorem exists_parallelNetwork {B C : I → Type*} {t : ℕ} (c : Fin t → ℕ)
    (W : (r : Fin t) → Fin (c r) → Wire I)
    (T : (r : Fin t) → LocalTables (B := B) (W r) F)
    (block : ∀ i, C i → Fin t → B i) :
    ∃ (n : ℕ) (V : Fin n → Wire I) (U : LocalTables (B := C) V F),
      (∀ x, network V U x = ∏ r, network (W r) (T r) (fun i => block i (x i) r)) ∧
      ∀ length : I → I → ℝ, (∑ k, wireCost length (V k)) =
        ∑ r, ∑ k, wireCost length (W r k) := by
  classical
  let J := (r : Fin t) × Fin (c r)
  let e := (Fintype.equivFin J).symm
  let w : J → Wire I := fun p => W p.1 p.2
  let U : LocalTables (B := C) (w ∘ e) F := fun i x a =>
    ∏ r, T r i (block i x r)
      (fun k => Equiv.piCongrLeft (fun p => (w p).Leg i) e a ⟨r, k⟩)
  refine ⟨_, w ∘ e, U, ?_, ?_⟩
  · intro x
    let S := fun (p : J) => Fin (w p).width → Bool
    let assignments := (Equiv.piCongrLeft S e).trans (Equiv.piCurry fun r k => S ⟨r, k⟩)
    unfold network
    rw [Fintype.prod_sum]
    symm
    apply Fintype.sum_equiv assignments.symm
    intro s
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [U]
    apply Finset.prod_congr rfl
    intro r _
    congr 1
    funext k
    change (w ⟨r, k⟩).basisTerm (s r k) i =
      (Equiv.piCongrLeft (fun p => (w p).Leg i) e
        (fun a => (w (e a)).basisTerm (s (e a).1 (e a).2) i)) ⟨r, k⟩
    let legs := fun (p : J) => (w p).basisTerm (s p.1 p.2) i
    exact (congrFun ((Equiv.piCongrLeft (fun p => (w p).Leg i) e).apply_symm_apply legs)
      ⟨r, k⟩).symm
  · intro length
    exact (e.sum_comp (fun p => wireCost length (w p))).trans (Fintype.sum_sigma _)

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ProfileSelectorCost.lean
section

/-!
# Rounding the binary selector width in a network shortening

A strict saving with fractional selector cost persists after taking a sufficiently large
tensor power and rounding up to an integral number of bits.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Fixed-length binary tags for the summands in a power of a sum of networks. -/
noncomputable def profileSelectorTag {A t b : ℕ} (h : A ^ t ≤ 2 ^ b) :
    Fin (A ^ t) ↪ (Fin b → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

/-- A single block has an integral selector width and a positive relative saving. -/
theorem exists_profile_selector_block {A D m : ℕ} (hA : 0 < A) (hD : 0 < D) (hm : 0 < m)
    {w : ℝ} (hsave : w + 2 * D * Real.logb 2 A < 2 * D * m) :
    ∃ (t b : ℕ) (ν : ℝ), 0 < t ∧ A ^ t ≤ 2 ^ b ∧ 0 < ν ∧ ν < 1 ∧
      t * w + 2 * D * b ≤ (1 - ν) * 2 * D * (t * m : ℕ) := by
  let gap := 2 * (D : ℝ) * m - (w + 2 * D * Real.logb 2 A)
  have hgap : 0 < gap := sub_pos.mpr hsave
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * D / gap)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have htr : (0 : ℝ) < t := (div_pos (by positivity) hgap).trans ht
  have hround := (div_lt_iff₀ hgap).mp ht
  let b := ⌈(t : ℝ) * Real.logb 2 A⌉₊
  have hlog : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)
  have hb : (b : ℝ) < t * Real.logb 2 A + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg htr.le hlog)
  have hcard : A ^ t ≤ 2 ^ b := by
    have h : Real.logb 2 ((A : ℝ) ^ t) ≤ b := by
      rw [Real.logb_pow]
      exact Nat.le_ceil _
    have h' := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (pow_pos (by exact_mod_cast hA) t)).mp h
    rw [Real.rpow_natCast] at h'
    exact_mod_cast h'
  let cost := t * w + 2 * D * b
  let direct := 2 * (D : ℝ) * (t * m : ℕ)
  have htpos : 0 < t := by exact_mod_cast htr
  have hdirect : 0 < direct := by
    dsimp [direct]
    positivity
  have hcost : cost < direct := by
    dsimp [cost, direct, gap] at *
    push_cast
    linarith only [hround, mul_lt_mul_of_pos_left hb (show 0 < 2 * (D : ℝ) by positivity)]
  obtain ⟨r, hrlo, hrhi⟩ := exists_between
    (max_lt ((div_lt_one hdirect).mpr hcost) zero_lt_one)
  have hratio := (div_lt_iff₀ hdirect).mp ((le_max_left _ _).trans_lt hrlo)
  refine ⟨t, b, 1 - r, htpos, hcard, sub_pos.mpr hrhi, ?_, ?_⟩
  · linarith only [(le_max_right _ _).trans_lt hrlo]
  · change cost ≤ (1 - (1 - r)) * 2 * D * (t * m : ℕ)
    simpa [direct, mul_assoc] using hratio.le

/-- Each further power retains the relative saving of the rounded block. -/
theorem profile_selector_cost_repeated {D t m b : ℕ} {w ν : ℝ}
    (h : t * w + 2 * D * b ≤ (1 - ν) * 2 * D * (t * m : ℕ)) (j : ℕ) :
    j * (t * w) + 2 * D * (j * b : ℕ) ≤ (1 - ν) * 2 * D * (j * (t * m) : ℕ) := by
  have hj := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)
  push_cast at hj ⊢
  linarith only [hj]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GaussianTest.lean
section

/-! # Quantile consequences of the Gaussian rectangular bound

The normal tail is the real probability of an upper ray under the standard
normal measure. The quantile is the generalized inverse of its CDF.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

/-- The lower quantile `Φ⁻¹(p)` of the standard normal distribution. -/
def stdNormalQuantile (p : ℝ) : ℝ := sInf {x : ℝ | p ≤ cdf (gaussianReal 0 1) x}

theorem normalTail_eq_one_sub_cdf (x : ℝ) :
    normalTail x = 1 - cdf (gaussianReal 0 1) x := by
  rw [normalTail, cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]

theorem normalTail_zero : normalTail 0 = 1 / 2 := by
  let μ := gaussianReal 0 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hneg : μ.map (fun x : ℝ => -x) = μ := by simp [μ, gaussianReal_map_neg]
  have heq : μ.real (Ioi 0) = μ.real (Iio 0) := calc
    μ.real (Ioi 0) = (μ.map (fun x : ℝ => -x)).real (Ioi 0) := by rw [hneg]
    _ = μ.real (Iio 0) := by
      rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
      congr 1
      ext x
      simp
  have hleft : μ.real (Iio 0) = μ.real (Iic 0) := measureReal_congr Iio_ae_eq_Iic
  have hsum := measureReal_add_measureReal_compl (μ := μ) (s := Iic (0 : ℝ)) measurableSet_Iic
  rw [compl_Iic, probReal_univ] at hsum
  change μ.real (Ioi 0) = 1 / 2
  linarith

/-- The finite Gaussian test, with the zero loads omitted as in the Gaussian corollary. -/
def GaussianBound (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < m i),
    normalTail (Real.sqrt (2 * Real.log (L / m i))) ≤ 1

theorem gaussianBound_smul_iff {m : Fin 3 → ℝ} {L c : ℝ} (hc : 0 < c) :
    GaussianBound (fun i => c * m i) (c * L) ↔ GaussianBound m L := by
  simp [GaussianBound, mul_div_mul_left _ _ hc.ne', mul_pos_iff_of_pos_left hc]

private theorem normalTail_antitone' : Antitone normalTail :=
  fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)

/-- Increasing the rank parameter weakens the Gaussian test. -/
theorem GaussianBound.mono {m : Fin 3 → ℝ} {L U : ℝ} (h : GaussianBound m L)
    (hL : 0 ≤ L) (hLU : L ≤ U) : GaussianBound m U := by
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) h
  have hm := (Finset.mem_filter.mp hi).2
  apply normalTail_antitone'
  obtain rfl | hpos := hL.eq_or_lt
  · simp
  apply Real.sqrt_le_sqrt
  gcongr

/-- Decreasing a set of loads weakens the Gaussian test. In particular this
allows passage from rounded integer widths to the unrounded lower estimates. -/
theorem GaussianBound.lowerLoads {m n : Fin 3 → ℝ} {L : ℝ} (h : GaussianBound n L)
    (hL : 0 < L) (hmn : ∀ i, m i ≤ n i) : GaussianBound m L := by
  unfold GaussianBound at *
  simp only [Finset.sum_filter] at *
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
  by_cases hi : 0 < m i
  · rw [ite_eq_left hi, ite_eq_left (hi.trans_le (hmn i))]
    apply normalTail_antitone'
    apply Real.sqrt_le_sqrt
    have hn := hi.trans_le (hmn i)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hL hn)
      (div_le_div_of_nonneg_left hL.le hi (hmn i))) (by norm_num)
  · rw [ite_eq_right hi]
    split
    · exact normalTail_nonneg _
    · rfl

/-- Fixed-load Gaussian bounds pass to limits of positive rank parameters. -/
theorem gaussianBound_of_tendsto {α : Type*} {f : Filter α} [f.NeBot]
    {m : Fin 3 → ℝ} {v : α → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hv : Filter.Tendsto v f (nhds L)) (h : ∀ᶠ t in f, GaussianBound m (v t)) :
    GaussianBound m L := by
  unfold GaussianBound at *
  apply le_of_tendsto _ h
  apply tendsto_finsetSum
  intro i hi
  have hm := (Finset.mem_filter.mp hi).2
  apply normalTail_continuous.continuousAt.tendsto.comp
  apply Filter.Tendsto.sqrt
  exact Filter.Tendsto.const_mul 2 ((hv.div_const (m i)).log (div_ne_zero hL hm.ne'))

/-- A positive load whose normal tail is at most `1 - p` gives a lower bound
on the ratio of the rank parameter to the load. -/
theorem exp_quantile_le_ratio {p m L : ℝ} (hp : 1 / 2 < p) (hm : 0 < m) (hmL : m ≤ L)
    (h : normalTail (Real.sqrt (2 * Real.log (L / m))) ≤ 1 - p) :
    Real.exp (stdNormalQuantile p ^ 2 / 2) ≤ L / m := by
  let z := Real.sqrt (2 * Real.log (L / m))
  let A := {x : ℝ | p ≤ cdf (gaussianReal 0 1) x}
  have hz : z ∈ A := by
    rw [normalTail_eq_one_sub_cdf] at h
    exact show p ≤ _ by linarith
  have hA : 0 ∈ lowerBounds A := by
    intro x hx
    by_contra! hxneg
    have hle := monotone_cdf (gaussianReal 0 1) hxneg.le
    have hhalf := normalTail_zero
    rw [normalTail_eq_one_sub_cdf] at hhalf
    exact (not_lt_of_ge (show p ≤ 1 / 2 by linarith [show p ≤ _ from hx])) hp
  have hq0 : 0 ≤ stdNormalQuantile p := le_csInf ⟨z, hz⟩ hA
  have hqz : stdNormalQuantile p ≤ z := csInf_le ⟨0, hA⟩ hz
  have hlog := Real.log_nonneg ((one_le_div hm).mpr hmL)
  have hzsq : z ^ 2 = 2 * Real.log (L / m) := Real.sq_sqrt (by positivity)
  calc
    _ ≤ Real.exp (Real.log (L / m)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_le_sq' (by linarith : -z ≤ stdNormalQuantile p) hqz]
    _ = L / m := Real.exp_log (div_pos (hm.trans_le hmL) hm)

/-- The Gaussian test at the three square loads gives the exponential square
constant in the characteristic-wise alternative. -/
theorem gaussian_square_lower_bound {L : ℝ} (hflat : 2 ≤ L)
    (h : GaussianBound (fun _ => 2) L) :
    2 * Real.exp (stdNormalQuantile (2 / 3) ^ 2 / 2) ≤ L := by
  simp [GaussianBound, -Real.sqrt_mul] at h
  have he := exp_quantile_le_ratio (p := 2 / 3) (by norm_num) (by norm_num) hflat (by linarith)
  linarith

/-- The two equal loads in a rectangular shape at exponent two give the
Gaussian bound on each admissible dual weight. -/
theorem gaussian_dual_weight_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : GaussianBound ![1 + t, 2, 1 + t] 2) :
    t ≤ 2 * Real.exp (-(stdNormalQuantile (3 / 4) ^ 2) / 2) - 1 := by
  have hpos : 0 < 1 + t := by linarith
  simp [GaussianBound, -Real.sqrt_mul, Finset.sum_filter, Fin.sum_univ_three, hpos, normalTail_zero] at h
  have he := exp_quantile_le_ratio (p := 3 / 4) (by norm_num) hpos (by linarith : 1 + t ≤ 2)
    (by linarith)
  rw [le_div_iff₀ hpos] at he
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  linarith [(le_div_iff₀ (Real.exp_pos (stdNormalQuantile (3 / 4) ^ 2 / 2))).2
    (by linarith [mul_comm (1 + t) (Real.exp (stdNormalQuantile (3 / 4) ^ 2 / 2))] :
      (1+t) * Real.exp (stdNormalQuantile (3 / 4) ^ 2 / 2) ≤ 2)]

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/NormalHinge.lean
section

/-! # A Gaussian first moment on a half-line

The explicit first moment evaluates the expected gain when a book tip
at height `a` exceeds a fixed spine support value `h`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open ProbabilityTheory MeasureTheory Filter Set Real
open scoped Topology

/-- The first moment of a standard normal restricted to a half-line is the
normal density at its endpoint. -/
theorem normal_truncated_first_moment (s : ℝ) :
    (∫ z in Ioi s, z ∂gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
  let b : ℝ := 1 / 2
  have hb : 0 < b := by norm_num [b]
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ -exp (-b * y ^ 2))
      (x * exp (-b * x ^ 2)) x := by
    convert! (((hasDerivAt_pow 2 x).const_mul (-b)).exp).neg using 1
    dsimp [b]
    ring
  have ht : Tendsto (fun y : ℝ ↦ -exp (-b * y ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))).neg
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (a := s) (fun x _ ↦ hd x)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn ht
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc
    _ = ∫ z, (Ioi s).indicator (fun z ↦ (√(2 * π))⁻¹ * (z * exp (-b * z ^ 2))) z := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ Ioi s
      · simp [indicator_of_mem hz, gaussianPDFReal, smul_eq_mul, b, div_eq_mul_inv,
          mul_assoc, mul_comm, mul_left_comm]
      · simp [indicator_of_notMem hz]
    _ = (√(2 * π))⁻¹ * (∫ z in Ioi s, z * exp (-b * z ^ 2)) := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul]
    _ = _ := by
      rw [hI]
      simp [b, div_eq_mul_inv, mul_comm]

/-- For positive height the expected positive part is a truncated first
moment minus the threshold times the upper-tail mass. -/
theorem normalHinge_integral (a h : ℝ) (ha : 0 < a) :
    (∫ z, max (a * z - h) 0 ∂gaussianReal 0 1) =
      a * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(h / a) ^ 2 / 2) -
        h * normalTail (h / a) := by
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  have hind : (fun z : ℝ ↦ max (a * z - h) 0) =
      (Ioi (h / a)).indicator (fun z ↦ a * z - h) := by
    funext z
    by_cases hz : z ∈ Ioi (h / a)
    · rw [indicator_of_mem hz, max_eq_left]
      exact sub_nonneg.mpr (by simpa [mul_comm] using ((div_lt_iff₀ ha).mp hz).le)
    · rw [indicator_of_notMem hz, max_eq_right]
      exact sub_nonpos.mpr (by simpa [mul_comm] using (le_div_iff₀ ha).mp (le_of_not_gt hz))
  rw [normalTail, hind, integral_indicator measurableSet_Ioi,
    integral_sub (hid.const_mul a).integrableOn (integrable_const h),
    integral_const_mul, normal_truncated_first_moment, setIntegral_const, smul_eq_mul]
  ring

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Alternative.lean
section

/-!
# Rational wire widths for a missing flat

In the proof of the characteristic-wise alternative, the compact space `X` is the spectrum,
`price e` is the normalized binary price of a candidate pair, and `crossing` is the log-price of
the crossing tensor. A pair witnessing a strict comparison may vary with the spectral point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter Topology

/-- Rationally reducing every upper wire width preserves the strict covering inequality on the
entire compact spectrum. The proof takes a neighborhood of the whole spectrum at scale one. -/
theorem exists_rational_wire_widths {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    (cap : E → ℝ) (hcap : ∀ e, 0 < cap e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < cap e * price e x) :
    ∃ w : E → ℚ, (∀ e, 0 < w e ∧ (w e : ℝ) < cap e) ∧
      ∀ x, ∃ e, crossing x < w e * price e x := by
  let U : Set (ℝ × X) := ⋃ e, {p | crossing p.2 < p.1 * cap e * price e p.2}
  have hU : IsOpen U := by
    refine isOpen_iUnion fun e ↦ isOpen_lt (hcrossing.comp continuous_snd) ?_
    exact (continuous_fst.mul continuous_const).mul ((hprice e).comp continuous_snd)
  have hone : ({1} : Set ℝ) ×ˢ (univ : Set X) ⊆ U := by
    rintro ⟨t, x⟩ ⟨(rfl : t = 1), -⟩
    obtain ⟨e, he⟩ := hstrict x
    exact mem_iUnion_of_mem e (by simpa using he)
  obtain ⟨u, v, hu, _, h1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hone
  have hu' : u ∈ 𝓝[<] (1 : ℝ) := nhdsWithin_le_nhds (hu.mem_nhds (h1 rfl))
  obtain ⟨t, htu, ht0, ht1⟩ := Filter.nonempty_of_mem
    (inter_mem hu' (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)))
  have hbound (e) : t * cap e < cap e := mul_lt_of_lt_one_left (hcap e) ht1
  choose w hw using fun e ↦ exists_rat_btwn (hbound e)
  refine ⟨w, fun e ↦ ⟨?_, (hw e).2⟩, ?_⟩
  · exact_mod_cast (mul_pos ht0 (hcap e)).trans (hw e).1
  · intro x
    obtain ⟨e, he⟩ := mem_iUnion.mp (huv (mk_mem_prod htu (hv (mem_univ x))))
    exact ⟨e, he.trans_le (mul_le_mul_of_nonneg_right (hw e).1.le (hnonneg e x))⟩

/-- For finitely many pairs the rational choice saves the same positive amount of Euclidean
length on every pair, while still beating the crossing at every spectral point. -/
theorem exists_wire_length_saving {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype E] [Nonempty E] {D : ℕ} (hD : 0 < D) (len : E → ℝ)
    (hlen : ∀ e, 0 < len e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / len e) * price e x) :
    ∃ (w : E → ℚ) (γ : ℝ), 0 < γ ∧ (∀ e, 0 < w e ∧ (w e : ℝ) * len e ≤ 2 * D - γ) ∧
      ∀ x, ∃ e, crossing x < w e * price e x := by
  obtain ⟨w, hw, hcover⟩ := exists_rational_wire_widths (fun e ↦ 2 * D / len e)
    (fun e ↦ div_pos (by positivity) (hlen e)) price crossing hprice hcrossing hnonneg hstrict
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (fun e ↦ (w e : ℝ) * len e)
    Finset.univ_nonempty
  refine ⟨w, 2 * D - w a * len a, sub_pos.mpr ((lt_div_iff₀ (hlen a)).mp (hw a).2),
    fun e ↦ ⟨(hw e).1, ?_⟩, hcover⟩
  simpa using ha e (Finset.mem_univ e)

/-- Starting with the pointwise ratio obstruction, choose a single bit width and a list of
integer-width wires covering the spectrum. For every comparison prefactor `K`, some power has
strictly smaller cost than the direct diameters, even after all summand indices are broadcast. -/
theorem exists_shorter_wire_products {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype E] [Nonempty E] {D : ℕ} (hD : 0 < D) (len : E → ℝ)
    (hlen : ∀ e, 0 < len e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / len e) * price e x) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : E → ℕ, (∀ e, 0 < b e) ∧
      (∀ x, ∃ e, m * crossing x < b e * price e x) ∧
      ∀ K : ℕ, 0 < K → ∃ j : ℕ, 0 < j ∧ ∃ budget : ℝ,
        (∀ edges : Fin j → E, ∑ i, b (edges i) * len (edges i) ≤ budget) ∧
        budget + 2 * D * Real.logb 2 ((K * Fintype.card E ^ j : ℕ) : ℝ) < 2 * D * m * j := by
  obtain ⟨w, γ, hγ, hw, hcover⟩ := exists_wire_length_saving hD len hlen price crossing
    hprice hcrossing hnonneg hstrict
  obtain ⟨m, hm, b, hb, _, hamp⟩ := exists_selector_format (D := D) w (fun e ↦ (hw e).1)
    (Fintype.card_pos (α := E)) hγ
  refine ⟨m, hm, b, fun e ↦ (hb e).1, ?_, ?_⟩
  · intro x
    obtain ⟨e, he⟩ := hcover x
    have heq : (b e : ℝ) = m * (w e : ℝ) := by exact_mod_cast (hb e).2
    refine ⟨e, ?_⟩
    rw [heq, mul_assoc]
    exact mul_lt_mul_of_pos_left he (by exact_mod_cast hm)
  · intro K hK
    obtain ⟨j, hj, hcost⟩ := hamp K hK
    refine ⟨j, hj, _, ?_, hcost⟩
    exact product_wire_cost_le (fun e ↦ scaled_wire_cost_le (hb e).2 (hw e).2)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentEndpoints.lean
section

/-!
# Independent height optimization at endpoint wire loads

In the proof of the Student bound, each interior load gives an attained
one-variable optimum. A zero load requires heights tending to zero. A load
equal to the log-rank can be decreased and recovered by continuity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- Optimize each positive height independently. Sites whose optimum is
attained only in the limit at zero use the same vanishing auxiliary height. -/
private theorem sum_le_of_height_choices {ι : Type*} [Fintype ι]
    {m gain : ι → ℝ} {cost : ℝ → ℝ} {C : ℝ}
    (hheight : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ C + ∑ i, cost (a i))
    (hzero : Tendsto cost (𝓝[>] 0) (𝓝 0))
    (hgainzero : ∀ i, m i = 0 → gain i = 0)
    (hgain : ∀ i, m i ≠ 0 → ∃ a > 0, gain i ≤ a * m i - cost a) :
    ∑ i, gain i ≤ C := by
  classical
  have aux (i : ι) : ∃ (a : ℝ → ℝ) (v : ℝ), gain i ≤ v ∧ (∀ t > 0, 0 < a t) ∧
      Tendsto (fun t ↦ a t * m i - cost (a t)) (𝓝[>] 0) (𝓝 v) := by
    by_cases hi : m i = 0
    · refine ⟨id, 0, (hgainzero i hi).le, fun t ht ↦ ht, ?_⟩
      simpa [hi] using hzero.neg
    · obtain ⟨a, ha, hva⟩ := hgain i hi
      exact ⟨fun _ ↦ a, _, hva, fun _ _ ↦ ha, tendsto_const_nhds⟩
  choose a v hv ha hlim using aux
  apply (Finset.sum_le_sum fun i _ ↦ hv i).trans
  apply le_of_tendsto (tendsto_finsetSum _ fun i _ ↦ hlim i)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Finset.sum_sub_distrib]
  linarith [hheight (fun i ↦ a i t) (fun i ↦ ha i t ht)]

/-- The independent height inequality and the interior one-variable optimum
imply the sum of tails bound for all loads between zero and the log-rank.
Only continuity of the tail as a function of load at the upper endpoint is used. -/
theorem student_bound_of_height {ι : Type*} [Fintype ι]
    {m : ι → ℝ} {cost tailAtLoad : ℝ → ℝ} {C L : ℝ}
    (hC : 0 < C) (hL : 0 < L) (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hheight : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ C + ∑ i, cost (a i))
    (hzero : Tendsto cost (𝓝[>] 0) (𝓝 0))
    (hopt : ∀ x, 0 < x → x < L → ∃ a > 0, C * tailAtLoad x ≤ a * x - cost a)
    (hcont : ContinuousWithinAt tailAtLoad (Iio L) L) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i), tailAtLoad (m i) ≤ 1 := by
  classical
  let s := Finset.univ.filter (fun i ↦ 0 < m i)
  let load (x : ℝ) (i : ι) := if m i = L then x else m i
  have hlim (i : ι) : Tendsto (fun x ↦ tailAtLoad (load x i))
      (𝓝[<] L) (𝓝 (tailAtLoad (m i))) := by
    by_cases hi : m i = L
    · simpa [load, hi] using hcont.tendsto
    · simp [load, hi]
  apply le_of_tendsto (tendsto_finsetSum s fun i _ ↦ hlim i)
  filter_upwards [Ioo_mem_nhdsLT hL] with x hx
  have hle (i : ι) : load x i ≤ m i := by
    by_cases hi : m i = L <;> simp [load, hi, hx.2.le]
  have hlt (i : ι) : load x i < L := by
    by_cases hi : m i = L
    · simpa [load, hi] using hx.2
    · simpa [load, hi] using lt_of_le_of_ne (hmL i) hi
  have hpos (i : ι) : 0 < load x i ↔ 0 < m i := by
    by_cases hi : m i = L <;> simp [load, hi, hL, hx.1]
  have hnonneg (i : ι) : 0 ≤ load x i := by
    by_cases hi : m i = L <;> simp [load, hi, hx.1.le, hm i]
  let g i := if 0 < m i then C * tailAtLoad (load x i) else 0
  have hsum : ∑ i, g i ≤ C := by
    apply sum_le_of_height_choices (m := load x) (cost := cost) _ hzero
    · intro i hi
      have hn : ¬ 0 < m i := fun h ↦ (ne_of_gt ((hpos i).2 h)) hi
      simp [g, hn]
    · intro i hi
      have hp := lt_of_le_of_ne (hnonneg i) (Ne.symm hi)
      simpa [g, (hpos i).1 hp] using hopt _ hp (hlt i)
    · intro a ha
      exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (ha i).le).trans
        (hheight a ha)
  apply (mul_le_mul_iff_right₀ hC).mp
  simpa [g, s, Finset.mul_sum, Finset.sum_filter] using hsum

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentHeight.lean
section

/-! # The Student bound from the spine-ball price inequality

Conditioning on the Gaussian spine radius evaluates each expected positive
part. At the optimizing height the Laplace transform term cancels the price of
the load, and size-biasing the radius leaves a Student upper tail.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Expected increase of the support of the spine ball on adding a tip of height `a`. -/
def spineHinge (q : ℕ) (a : ℝ) : ℝ :=
  ∫ h : ℝ, chiDensity q h * ∫ z : ℝ, max (a * z - h) 0 ∂gaussianReal 0 1

/-- Evaluating the radial and normal integrals leaves an exponential moment
and a size-biased Gaussian upper tail. -/
theorem spineHinge_eq {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) :
    spineHinge q a =
      (a * (Real.sqrt (2 * Real.pi))⁻¹) * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2) -
      chiMean q * studentTail (q + 1) (Real.sqrt ((q : ℝ) + 1) / a) := by
  have hd : (Real.sqrt ((q : ℝ) + 1)) ≠ 0 := by positivity
  have hratio : Real.sqrt ((q : ℝ) + 1) / a / Real.sqrt (↑(q + 1 : ℕ)) = a⁻¹ := by
    push_cast
    field_simp
  have hp (h : ℝ) : chiDensity q h * (∫ z, max (a * z - h) 0 ∂gaussianReal 0 1) =
      a * (Real.sqrt (2 * Real.pi))⁻¹ * (chiDensity q h * Real.exp (-(a⁻¹ ^ 2 * h ^ 2) / 2)) -
        chiMean q * (chiDensity (q+1) h * normalTail (a⁻¹ * h)) := by
    rw [normalHinge_integral a h ha, mul_sub, ← mul_assoc (chiMean q), ← chiDensity_sizeBias hq,
      show h / a = a⁻¹ * h by ring, mul_pow]
    ring
  simp only [spineHinge, hp, studentTail, hratio]
  rw [integral_sub ((integrable_chiDensity_laplace hq (sq_nonneg a⁻¹)).const_mul _)
      ((integrable_chiDensity_mul_normalTail (Nat.succ_pos q) a⁻¹).const_mul _),
    integral_const_mul, integral_const_mul, integral_chiDensity_laplace hq (sq_nonneg a⁻¹)]

theorem spineHinge_nonneg {q : ℕ} (hq : 0 < q) (a : ℝ) : 0 ≤ spineHinge q a :=
  integral_nonneg fun h ↦ mul_nonneg (chiDensity_nonneg hq h)
    (integral_nonneg fun _ ↦ le_max_right _ _)

theorem tendsto_spineHinge_zero {q : ℕ} (hq : 0 < q) :
    Tendsto (spineHinge q) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ ↦ a * (Real.sqrt (2 * Real.pi))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Ioi 0) (x := (0 : ℝ))).tendsto.mul_const
      (Real.sqrt (2 * Real.pi))⁻¹
  apply tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (spineHinge_nonneg hq))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hap : 0 < a := ha
  rw [spineHinge_eq hq hap]
  apply (sub_le_self _ (mul_nonneg (chiMean_pos hq).le (studentTail_nonneg _ _))).trans
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg a⁻¹]) (by have := Nat.cast_nonneg (α := ℝ) q; linarith))

/-- The finite Student tail test for nonnegative loads, deduced from the
spine-ball price inequality for all positive choices of tip heights. -/
theorem student_bound_of_spine_price {ι : Type*} [Fintype ι] {q : ℕ} (hq : 0 < q)
    {L : ℝ} (hL : 0 ≤ L) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * (chiMean q + ∑ i, spineHinge q (a i))) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i),
      studentTail (q + 1) (Real.sqrt (((q : ℝ) + 1) * ((L / m i) ^ (2 / (q : ℝ)) - 1))) ≤ 1 := by
  classical
  obtain rfl | hL := hL.eq_or_lt
  · have hm0 (i : ι) : m i = 0 := le_antisymm (hmL i) (hm i)
    simp [hm0]
  let k := L * Real.sqrt (2 * Real.pi)
  have hk : 0 < k := by dsimp [k]; positivity
  apply student_bound_of_height (C := k * chiMean q) (cost := fun a ↦ k * spineHinge q a)
    (tailAtLoad := fun x ↦ studentTail (q + 1)
      (Real.sqrt (((q : ℝ) + 1) * ((L / x) ^ (2 / (q : ℝ)) - 1))))
    (mul_pos hk (chiMean_pos hq)) hL hm hmL
  · simpa only [mul_add, Finset.mul_sum, k] using hprice
  · simpa using (tendsto_spineHinge_zero hq).const_mul k
  · intro x hx hxL
    obtain ⟨a, ha, hcancel, hthreshold⟩ := exists_studentHeight hq hx hxL
    refine ⟨a, ha, ?_⟩
    rw [spineHinge_eq hq ha, hthreshold]
    have hid : k * (a * (Real.sqrt (2 * Real.pi))⁻¹ * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2)) =
        a * x := by
      rw [← hcancel]
      calc
        _ = a * (L * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2)) *
              (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) := by dsimp [k]; ring
        _ = _ := by rw [mul_inv_cancel₀ (by positivity), mul_one]
    rw [mul_sub k, hid]
    linarith only
  · apply (studentTail_continuous (Nat.succ_pos q)).continuousAt.comp_continuousWithinAt
    exact (continuousWithinAt_const.mul
      (((continuousWithinAt_const.div continuousWithinAt_id hL.ne').rpow_const
        (Or.inl (div_ne_zero hL.ne' hL.ne'))).sub continuousWithinAt_const)).sqrt

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
