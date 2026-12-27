-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.PackedInitialLayout
import OAI.Computability.BorderVNP.PackedDeckEnergyRun
import OAI.Computability.BorderVNP.CoverLorentzFrames
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Algebra.Group.Quotient
import OAI.Computability.BorderVNP.CoverLorentzTile
import OAI.Computability.BorderVNP.PackedScanSpec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import OAI.Computability.BorderVNP.CubeFirstMinimum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import OAI.Computability.BorderVNP.CrossingCellBox

-- OAI/Computability/BorderVNP/CoverChartBins.lean
section

/-!
# Pulling finite configuration bins back through tile charts

Ties on seams are assigned exact representatives. The representatives may jump
there. Almost-everywhere continuity is sufficient for the finite-product Hecke
motion estimate on configuration bins, since the seams and the bin boundaries
have zero mass for the ideal law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open MeasureTheory Set Finset Filter
open scoped Topology

/-- A point of continuity outside the preimage of the target frontier is
outside the frontier of the preimage. -/
theorem notMem_preimage_frontier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {B : Set Y} {x : X} (hc : ContinuousAt f x) (hb : f x ∉ frontier B) :
    x ∉ frontier (f ⁻¹' B) := by
  have h : f x ∈ interior B ∪ interior Bᶜ := by
    rwa [← compl_frontier_eq_union_interior]
  rcases h with h | h
  · have hpre : f ⁻¹' B ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    exact disjoint_interior_frontier.notMem_of_mem_left (mem_interior_iff_mem_nhds.mpr hpre)
  · have hpre : (f ⁻¹' B)ᶜ ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    simpa [frontier_compl] using disjoint_interior_frontier.notMem_of_mem_left
      (mem_interior_iff_mem_nhds.mpr hpre)

/-- A bin of null frontier still has null frontier when pulled back through a
measure-preserving chart that is continuous off the seams. -/
theorem chart_frontier_null {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hp : MeasurePreserving f μ ν)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) {B : Set Y} (hb : ν (frontier B) = 0) :
    μ (frontier (f ⁻¹' B)) = 0 := by
  have hn : μ (f ⁻¹' frontier B) = 0 :=
    (hp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans hb
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hc, measure_eq_zero_iff_ae_notMem.mp hn] with x h h'
  exact notMem_preimage_frontier h h'

end CoverFrameMixing

namespace Hecke

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

variable {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)] [CompactSpace (Cosets Γ)]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- The true finite word distribution approximates configuration-bin probabilities
uniformly in the product starting frame, with a different chart allowed for each
of the finitely many relative segment types. -/
theorem product_chart_bin_estimate {Y J T : Type*} [Finite J] [Finite T] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (chart : T → (I → Cosets Γ) → Y) (ν : T → Measure Y)
    (hp : ∀ t, MeasurePreserving (chart t) (Measure.pi (fun _ : I => μ)) (ν t))
    (hc : ∀ t, ∀ᵐ y ∂Measure.pi (fun _ : I => μ), ContinuousAt (chart t) y)
    (bin : T → J → Set Y) (hB : ∀ t j, MeasurableSet (bin t j))
    (hnull : ∀ t j, ν t (frontier (bin t j)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (chart t ⁻¹' bin t j) - (ν t).real (bin t j)| < ε := by
  rw [Filter.eventually_all]
  intro t
  have h := product_bin_estimate Γ z μ hμ hd (fun j => chart t ⁻¹' bin t j)
    (fun j => CoverFrameMixing.chart_frontier_null (hp t) (hc t) (hnull t j)) hε
  filter_upwards [h] with n hn j x
  have he := congrArg ENNReal.toReal ((hp t).measure_preimage (hB t j).nullMeasurableSet)
  change (Measure.pi (fun _ : I => μ)).real (chart t ⁻¹' bin t j) = (ν t).real (bin t j) at he
  rw [← he]
  exact hn j x

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverProductSamples.lean
section

/-!
# Exact finite rational expansion of independently sampled frame motions

One sample chooses a word length and the letters of the word. A product sample chooses
one such word per factor. Distinct samples that reach the same point contribute separately,
as they do in the Cesàro law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset
open scoped ENNReal Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- Words for a simultaneous motion, one independent word for each factor. -/
abbrev ProductSample (I : Type*) (n : ℕ) := I → Samples (Cosets (intersection Γ z)) n

/-- Exact rational probability of a tuple of motion words. -/
noncomputable def productWeight (n : ℕ) (w : ProductSample Γ z I n) : ℚ :=
  ∏ i, weight _ n (w i)

/-- Every tuple of words in the product support has positive probability. -/
theorem productWeight_pos (n : ℕ) (w : ProductSample Γ z I n) : 0 < productWeight Γ z n w := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact Finset.prod_pos fun i _ => weight_pos n (w i)

/-- The rational probabilities of all independent word tuples add to one. -/
theorem sum_productWeight (n : ℕ) : ∑ w : ProductSample Γ z I n, productWeight Γ z n w = 1 := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp [productWeight, ← Fintype.prod_sum, sum_weight]

/-- Images of the starting frames under the actual tuple of words. -/
noncomputable def productPoint (n : ℕ) (x : I → G) (w : ProductSample Γ z I n) : I → Cosets Γ :=
  fun i => coset Γ (motion (step Γ z) (w i).1 (w i).2 * x i)

variable [MeasurableSpace (Cosets Γ)]

/-- The actual independent product of Cesàro word laws is the finite sum of the rationally
weighted Dirac masses of simultaneous motions. -/
theorem productLaw_eq_samples (n : ℕ) (x : I → G) :
    (productLaw Γ z n x).toMeasure =
      ∑ w : ProductSample Γ z I n, ENNReal.ofReal (productWeight Γ z n w : ℝ) •
        Measure.dirac (productPoint Γ z n x w) := by
  classical
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  change Measure.pi (fun i => (wordLaw Γ z n (x i)).toMeasure) = _
  apply Measure.pi_eq
  intro S hS
  have hbox := MeasurableSet.univ_pi hS
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hbox]
  simp only [wordLaw, ProbabilityMeasure.coe_mk, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (hS _), Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hweight : ENNReal.ofReal (productWeight Γ z n w : ℝ) =
      ∏ i, ENNReal.ofReal (weight _ n (w i) : ℝ) := by
    simp only [productWeight, Rat.cast_prod]
    exact ENNReal.ofReal_prod_of_nonneg fun _ _ => Rat.cast_nonneg.mpr (weight_pos ..).le
  by_cases h : ∀ i, productPoint Γ z n x w i ∈ S i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr h), Pi.one_apply, mul_one, hweight]
    apply Finset.prod_congr rfl
    intro i _
    simp only [productPoint] at h
    rw [Set.indicator_of_mem (h i), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (fun hs => h (Set.mem_univ_pi.mp hs)), mul_zero]
    push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [productPoint] at hi
    rw [Set.indicator_of_notMem hi, mul_zero]

/-- Probability of any measurable event is its finite rational weighted indicator sum.
The statement includes tests pulled back from position, direction, or crossing bins. -/
theorem productLaw_real (n : ℕ) (x : I → G) (B : Set (I → Cosets Γ)) (hB : MeasurableSet B) :
    (productLaw Γ z n x).toMeasure.real B =
      ∑ w : ProductSample Γ z I n, (productWeight Γ z n w : ℝ) *
        B.indicator 1 (productPoint Γ z n x w) := by
  rw [Measure.real, productLaw_eq_samples]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro w _
    by_cases h : productPoint Γ z n x w ∈ B <;>
      simp [h, Rat.cast_nonneg.mpr (productWeight_pos Γ z n w).le]
  · intro w _
    by_cases h : productPoint Γ z n x w ∈ B <;> simp [h]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverProductSamplesDeck.lean
section

/-!
# Rational pack samples with uniform permutation and post-translation of deck labels

A pack chooses its speed permutation, one motion word per surface factor, and one deck
translation per factor. The pre-translation deck address can depend on the permutation and
on every word. Uniform post-translation still makes the resulting address uniform
conditionally on these choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset Set MeasureTheory BorderVNP.Cover
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- A finite sample for the whole pack, with the speed permutation and all deck translations. -/
abbrev PackSample (I : Type*) (d n : ℕ) := Equiv.Perm I × ProductSample Γ z I n × (I → Deck d)

/-- Exact weight of one pack sample. Deck labels are independent and uniform on the product. -/
noncomputable def packWeight {d n : ℕ} (s : PackSample Γ z I d n) : ℚ :=
  ((Fintype.card (Equiv.Perm I) : ℚ) * Fintype.card (I → Deck d))⁻¹ * productWeight Γ z n s.2.1

/-- Every sample has strictly positive rational weight. -/
theorem packWeight_pos {d n : ℕ} (s : PackSample Γ z I d n) : 0 < packWeight Γ z s := by
  unfold packWeight
  exact mul_pos (by positivity) (productWeight_pos Γ z n _)

/-- The pack probabilities, including the permutation and deck choices, sum to one in ℚ. -/
theorem sum_packWeight (d n : ℕ) : ∑ s : PackSample Γ z I d n, packWeight Γ z s = 1 := by
  have hd : (Fintype.card (I → Deck d) : ℚ) ≠ 0 := by positivity
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  simp only [packWeight, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ← Finset.mul_sum, sum_productWeight, mul_one]
  field_simp

/-- A left post-translation, coordinate by coordinate, of any pre-existing deck address. -/
def shiftedAddress {d : ℕ} (h a : I → Deck d) : I → Deck d := h * a

/-- Conditional on all frame motions, summing over deck labels erases dependence on the old
address. It is the finite right-multiplication permutation of the product deck group. -/
theorem sum_shiftedAddress {d : ℕ} {R : Type*} [AddCommMonoid R] (a : I → Deck d)
    (test : (I → Deck d) → R) : ∑ h, test (shiftedAddress h a) = ∑ h, test h :=
  Equiv.sum_comp (Equiv.mulRight a) test

variable [MeasurableSpace (Cosets Γ)]

/-- The exact event mean of the actual finite pack samples. The expected value is the uniform
average of the true frame event probabilities over permutations and destination addresses.
The address before translation may depend arbitrarily on the selected words. -/
theorem pack_event_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d)
    (B : Equiv.Perm I → (I → Deck d) → Set (I → Cosets Γ)) (hB : ∀ π h, MeasurableSet (B π h)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (B s.1 (shiftedAddress s.2.2 (a s.1 s.2.1))).indicator 1 (productPoint Γ z n (x s.1) s.2.1)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, ∑ h, (productLaw Γ z n (x π)).toMeasure.real (B π h) := by
  simp only [packWeight, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Fintype.sum_prod_type,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hr (w : ProductSample Γ z I n) :
      (∑ h, (B π (shiftedAddress h (a π w))).indicator (1 : (I → Cosets Γ) → ℝ)
        (productPoint Γ z n (x π) w)) =
      ∑ h, (B π h).indicator 1 (productPoint Γ z n (x π) w) :=
    sum_shiftedAddress (a π w) (fun h => (B π h).indicator 1 (productPoint Γ z n (x π) w))
  simp_rw [hr]
  simp_rw [productLaw_real Γ z n (x π) _ (hB π _)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- For an individual destination address the expected indicator count is the corresponding
frame bin probability, averaged over permutations and divided by the number of product tiles. -/
theorem pack_single_address_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (h₀ : I → Deck d)
    (B : Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ π, MeasurableSet (B π)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (if shiftedAddress s.2.2 (a s.1 s.2.1) = h₀ then
        (B s.1).indicator 1 (productPoint Γ z n (x s.1) s.2.1) else 0)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, (productLaw Γ z n (x π)).toMeasure.real (B π) := by
  let E (π : Equiv.Perm I) (h : I → Deck d) := if h = h₀ then B π else ∅
  have he π h : MeasurableSet (E π h) := by by_cases hh : h = h₀ <;> simp [E,hh,hB]
  have hb π h y : (E π h).indicator (1 : (I → Cosets Γ) → ℝ) y =
      if h = h₀ then (B π).indicator 1 y else 0 := by by_cases hh : h = h₀ <;> simp [E,hh]
  have hsum π : (∑ h, (productLaw Γ z n (x π)).toMeasure.real (E π h)) =
      (productLaw Γ z n (x π)).toMeasure.real (B π) := by
    rw [Finset.sum_eq_single h₀]
    · simp [E]
    · intro h _ hn; simp [E,hn]
    · simp
  simpa only [hb, hsum] using pack_event_mean Γ z x a E he

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverProductSamplesCount.lean
section

/-!
# Counts of the actual wires in one moved pack

All wires in a given pack use one common permutation, one tuple of motion words and one
tuple of deck post-translations. Linearity of expectation identifies the exact rational
mean of these integer counts with a sum of frame bin probabilities, without requiring
independence between wires of the pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W : Type*} [Group G] (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [Fintype I] [MeasurableSpace (Cosets Γ)] {d n : ℕ}

/-- Count wires of a pack arriving in the given tile and the indicated frame event. -/
noncomputable def packBinCount (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) : ℕ :=
  (wire.filter fun e => shiftedAddress s.2.2 (a e s.1 s.2.1) = tile ∧
    productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1).card

omit [Fintype (Cosets (intersection Γ z))] [MeasurableSpace (Cosets Γ)] in
/-- The actual count of distinct wire records (also when their positions coincide) is
bounded by the total number of wire records in the pack. -/
theorem packBinCount_le (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) :
    packBinCount Γ z wire x a tile B s ≤ wire.card := Finset.card_filter_le ..

/-- Exact expectation of an integer count in a shared pack motion, expressed as the
permutation-averaged sum of individual frame event probabilities divided by the tile count. -/
theorem packBinCount_mean (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ e π, MeasurableSet (B e π)) :
    (↑(∑ s : PackSample Γ z I d n, packWeight Γ z s * (packBinCount Γ z wire x a tile B s : ℚ)) : ℝ) =
      ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
        ∑ e ∈ wire, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (B e π) := by
  push_cast
  simp only [packBinCount, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have h := pack_single_address_mean Γ z (x e) (a e) tile (B e) (hB e)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro s _
    by_cases ha : shiftedAddress s.2.2 (a e s.1 s.2.1) = tile <;>
      by_cases he : productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1 <;> simp [ha,he]
  · simp only [Finset.mul_sum]

omit [MeasurableSpace (Cosets Γ)] in
/-- Sampling independently across packs with these rational weights instantiates the
variance bound on the actual natural-valued bin tables. Within each pack one sample is
used for every wire. -/
theorem exists_concentrated_packSamples {P J : Type*} [Fintype P] [Nonempty P] [Fintype J]
    (counts : P → PackSample Γ z I d n → J → ℕ) {tiles radius : ℝ}
    (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i s, tiles * Epoch.binEnergy (fun b => (counts i s b : ℝ)) ≤ radius^2) :
    ∃ ω : P → PackSample Γ z I d n, Real.sqrt tiles *
      Real.sqrt (Epoch.binEnergy (fun b => (∑ i, (counts i (ω i) b : ℝ)) / Fintype.card P -
        (∑ i, ∑ s, (packWeight Γ z s : ℝ) * counts i s b) / Fintype.card P)) ≤
      radius / Real.sqrt (Fintype.card P) := by
  apply Epoch.exists_concentrated_motions (fun _ s => (packWeight Γ z s : ℝ))
    (fun _ s => Rat.cast_nonneg.mpr (packWeight_pos Γ z s).le) _
    (fun i s b => (counts i s b : ℝ)) ht hr hbound
  intro _
  exact_mod_cast sum_packWeight (I := I) Γ z d n

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverHeckeDensity.lean
section

/-!
# Density of the group generated by the quaternion lattice and the elliptic motion

Conjugating small rotations by growing powers of the diagonal lattice element
gives all upper shears as limits. A quarter-turn gives the lower shears, and
elementary elimination then generates the entire real special linear group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Filter Real
open scoped Matrix Topology

/-- A determinant-one diagonal matrix. -/
noncomputable def dilation (a : ℝ) (ha : a ≠ 0) : SL :=
  ⟨!![a,0;0,a⁻¹], by simp [det_fin_two, ha]⟩

/-- The upper shear with off-diagonal coefficient `a`. -/
noncomputable def upper (a : ℝ) : SL := ⟨!![1,a;0,1], by simp [det_fin_two]⟩

/-- The lower shear with off-diagonal coefficient `a`. -/
noncomputable def lower (a : ℝ) : SL := ⟨!![1,0;a,1], by simp [det_fin_two]⟩

private theorem dilation_mul (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    dilation (a*b) (mul_ne_zero ha hb) = dilation a ha * dilation b hb := by
  apply Subtype.ext
  change (dilation (a*b) _ : Mat) = (dilation a ha : Mat) * (dilation b hb : Mat)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dilation, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem dilation_pow (a : ℝ) (ha : a ≠ 0) (n : ℕ) :
    (dilation a ha)^n = dilation (a^n) (pow_ne_zero n ha) := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [dilation]
  | succ n ih =>
    rw [pow_succ,ih,← dilation_mul]
    congr 1

private theorem dilation_inv (a : ℝ) (ha : a ≠ 0) :
    (dilation a ha)⁻¹ = dilation a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← dilation_mul]
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [dilation,ha]

/-- The expanding diagonal element `(3+2i)^3 = 99+70i` belongs to the base lattice. -/
theorem dilation_mem_gamma : dilation (99+70*√2) (by positivity) ∈ (gammaSL 1).range := by
  let x : Order := ⟨99,70,0,0⟩
  have hx : norm x = 1 := by norm_num [x,norm]
  let u := normUnit x hx
  have hu : u ∈ gamma 1 :=
    ⟨hx, ⟨14,10,0,0⟩, by change (⟨99,70,0,0⟩ : Order) = atDepth 1 ⟨14,10,0,0⟩; ext <;> decide⟩
  refine ⟨⟨u,hu⟩, ?_⟩
  apply Subtype.ext
  change split x = _
  have h : √(2:ℝ)^2 = 2 := sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;> simp [split,x,dilation]
  · ring
  · apply eq_inv_of_mul_eq_one_left
    nlinarith

private theorem dilation_rotation (a t : ℝ) (ha : a ≠ 0) :
    ((dilation a ha * rotation t * (dilation a ha)⁻¹ : SL) : Mat) =
      !![cos t, a^2 * √3 * sin t; -(a⁻¹)^2 * sin t / √3, cos t] := by
  rw [dilation_inv]
  change (dilation a ha : Mat) * (rotation t : Mat) * (dilation a⁻¹ _ : Mat) = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dilation, rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp

/-- Conjugates of rotations by powers of any expanding dilation approximate every upper shear. -/
theorem upper_mem_of_dilation {H : Subgroup SL} (hc : IsClosed (H : Set SL))
    (hr : ∀ t, rotation t ∈ H) (a : ℝ) (ha : 1 < a)
    (hA : dilation a (by linarith) ∈ H) (b : ℝ) : upper b ∈ H := by
  have hpos : 0 < a := by linarith
  have hn := hpos.ne'
  let d (n : ℕ) := (a^n)⁻¹
  have hd : Tendsto d atTop (𝓝 0) := by
    simp only [d, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hpos.le) ((inv_lt_one₀ hpos).mpr ha)
  let s (n : ℕ) := b / √3 * (d n)^2
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (hd.pow 2).const_mul (b/√3)
  let θ (n : ℕ) := arcsin (s n)
  have ht : Tendsto θ atTop (𝓝 0) := by simpa [θ,Function.comp_def] using continuous_arcsin.continuousAt.tendsto.comp hs
  have hsin : ∀ᶠ n in atTop, sin (θ n) = s n := by
    filter_upwards [hs.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))] with n h
    exact sin_arcsin h.1.le h.2.le
  let v (n : ℕ) := (dilation a hn)^n * rotation (θ n) * ((dilation a hn)^n)⁻¹
  have hv (n : ℕ) : v n ∈ H := H.mul_mem (H.mul_mem (H.pow_mem hA n) (hr _)) (H.inv_mem (H.pow_mem hA n))
  refine hc.mem_of_tendsto (b := atTop) (f := v) ?_ (Eventually.of_forall hv)
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  simp only [v, dilation_pow, dilation_rotation]
  have coslim : Tendsto (fun n => cos (θ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_cos.continuousAt.tendsto.comp ht
  have sinlim : Tendsto (fun n => sin (θ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_sin.continuousAt.tendsto.comp ht
  fin_cases i <;> fin_cases j <;> simp [upper]
  · exact coslim
  · apply (tendsto_const_nhds (x := b)).congr'
    filter_upwards [hsin] with n h
    simp [h,s,d]; field_simp
  · simpa [d] using (((hd.pow 2).neg.mul sinlim).div_const (√3))
  · exact coslim

/-- A quarter-turn converts upper shears into lower ones. -/
theorem lower_mem_of_rotations {H : Subgroup SL} (hr : ∀ t, rotation t ∈ H)
    (hu : ∀ x, upper x ∈ H) (x : ℝ) : lower x ∈ H := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  have he : rotation (π/2) * upper (-3*x) * rotation (-(π/2)) = lower x := by
    apply Subtype.ext
    change (rotation _ : Mat) * (upper _ : Mat) * (rotation _ : Mat) = (lower x : Mat)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotation, upper, lower, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [← he]; exact H.mul_mem (H.mul_mem (hr _) (hu _)) (hr _)

private theorem mem_of_nonzero_entry (H : Subgroup SL) (hu : ∀ x, upper x ∈ H)
    (hl : ∀ x, lower x ∈ H) (A : SL) (hc : A 1 0 ≠ 0) : A ∈ H := by
  have hdet := A.property
  rw [Matrix.det_fin_two] at hdet
  have he : upper ((A 0 0 - 1) / A 1 0) * lower (A 1 0) * upper ((A 1 1 - 1) / A 1 0) = A := by
    apply Subtype.ext
    change (upper _ : Mat) * (lower _ : Mat) * (upper _ : Mat) = (A : Mat)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith
  rw [← he]; exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)

/-- The two one-parameter shear families generate every determinant-one real matrix. -/
theorem eq_top_of_shears (H : Subgroup SL) (hu : ∀ x, upper x ∈ H) (hl : ∀ x, lower x ∈ H) :
    H = ⊤ := by
  apply eq_top_iff.mpr; intro A _
  by_cases h : A 1 0 = 0
  · have had := A.property
    rw [Matrix.det_fin_two] at had
    change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at had
    rw [h,mul_zero,sub_zero] at had
    have ha : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
    have hg : (lower 1 * A) 1 0 ≠ 0 := by
      change ((lower 1 : Mat) * (A : Mat)) 1 0 ≠ 0
      simpa [lower,Matrix.mul_apply,Fin.sum_univ_two,h] using ha
    exact (H.mul_mem_cancel_left (hl 1)).mp (mem_of_nonzero_entry H hu hl _ hg)
  · exact mem_of_nonzero_entry H hu hl A h

/-- The subgroup generated by the base congruence lattice and the paper's elliptic
quaternion is dense in the real frame group. -/
theorem dense_generated : Dense (Subgroup.closure (insert elliptic ((gammaSL 1).range : Set SL)) : Set SL) := by
  let H := Subgroup.closure (insert elliptic ((gammaSL 1).range : Set SL))
  let K := H.topologicalClosure
  have hc : IsClosed (K : Set SL) := H.isClosed_topologicalClosure
  have hz : elliptic ∈ K := H.le_topologicalClosure (Subgroup.subset_closure (mem_insert _ _))
  have ha : dilation (99+70*√2) (by positivity) ∈ K :=
    H.le_topologicalClosure (Subgroup.subset_closure (mem_insert_of_mem _ dilation_mem_gamma))
  have hr := all_rotation_mem hc hz
  have hu := upper_mem_of_dilation hc hr _ (by linarith [sqrt_nonneg (2:ℝ)] : (1:ℝ) < 99+70*√2) ha
  have hk := eq_top_of_shears K hu (lower_mem_of_rotations hr hu)
  change Dense (H : Set SL)
  rw [dense_iff_closure_eq]
  change (K : Set SL) = univ
  rw [hk]; rfl

/-- The quaternion and the congruence lattice generate a dense subgroup of the
actual projective frame group `PSL₂(ℝ)`. -/
theorem dense_projective :
    let proj : SL →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ :=
      QuotientGroup.mk' (Subgroup.center SL)
    Dense (Subgroup.closure (insert (proj elliptic) (((gammaSL 1).range.map proj) : Set _)) :
      Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)) := by
  intro proj
  have hr : Function.Surjective proj := QuotientGroup.mk_surjective
  have hc : Continuous proj := QuotientGroup.continuous_mk
  have hd := hr.denseRange.dense_image hc dense_generated
  change Dense (((Subgroup.closure (insert elliptic ((gammaSL 1).range : Set SL))).map proj) :
    Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)) at hd
  rwa [MonoidHom.map_closure, image_insert_eq] at hd

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFiniteMotions.lean
section

/-!
# Finite motions of the arithmetic frame host

The compact quaternion frame quotient carries full-support normalized Haar
probability. For any finite set of continuity bins, one finite rational
distribution of integral-denominator motions approximates all their masses,
uniformly in the input frame. Each sample sends a deeper cover to the stated
shallower cover. Projecting the determinant-one frames to projective frames
identifies the two central-sign representatives of a tangent frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Finset Filter BorderVNP.Hecke
open scoped Topology BoundedContinuousFunction

/-- A common, finite rational motion distribution on the actual quaternion frame host. -/
theorem exists_finite_frame_motions :
    ∃ (μ : Measure SL) (D : Set SL), μ.IsHaarMeasure ∧ MeasurableSet D ∧
      ExactTile (lattice 1) D ∧ μ D = 1 ∧
      ∀ {J : Type} [Finite J] (B : J → Set (Cosets (lattice 1))),
        (∀ j, MeasurableSet (B j)) → (∀ j, tileHaar (lattice 1) μ D (frontier (B j)) = 0) →
        ∀ ε > (0 : ℝ), ∃ (a m : ℕ) (w : Fin m → ℚ) (u : Fin m → SL),
          (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Clears (u i) a) ∧
          ∀ j x, |(∑ i, (w i : ℝ) * (B j).indicator (fun _ => (1:ℝ)) (coset _ (u i*x))) -
            (tileHaar (lattice 1) μ D).real (B j)| < ε := by
  classical
  obtain ⟨μ,D,hm,hD,hd,h1,hprob,hpos⟩ := exists_normalized_frameHaar 1
  refine ⟨μ,D,hm,hD,hd,h1,?_⟩
  intro J _ B hmeas hnull ε hε
  let I := Cosets (intersection (lattice 1) elliptic)
  have : Nonempty I := ⟨coset _ 1⟩
  have : Finite I := finite_elliptic_indices.1
  have : Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) := finite_elliptic_indices.2
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := Fintype.ofFinite _
  let ν := tileHaar (lattice 1) μ D
  have : IsProbabilityMeasure ν := hprob
  have : ν.IsOpenPosMeasure := hpos
  have hstat (f : Cosets (lattice 1) →ᵇ ℝ) : (∫ y, operator (lattice 1) elliptic f y ∂ν) = ∫ y, f y ∂ν :=
    integral_average (lattice 1) μ elliptic hD hd h1 _ f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hden : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa only [Set.union_singleton] using dense_generated
  obtain ⟨n,hn⟩ := (finite_frame_bins (lattice 1) elliptic ν hstat hden B hmeas hnull hε).exists
  let e := Fintype.equivFin (Samples I n)
  let w (i : Fin (Fintype.card (Samples I n))) := weight I n (e.symm i)
  let u (i : Fin (Fintype.card (Samples I n))) := motion (step (lattice 1) elliptic)
    (e.symm i).1.val (e.symm i).2
  refine ⟨n,_,w,u,fun i => weight_pos n _,?_,fun i => (clears_motion _ _).mono
    (Nat.le_of_lt_succ (e.symm i).1.isLt),?_⟩
  · exact (e.symm.sum_comp (weight I n)).trans (sum_weight n)
  · intro j x
    have he := e.symm.sum_comp (fun s : Samples I n => (weight I n s : ℝ) *
      (B j).indicator (fun _ => (1:ℝ)) (coset _ (motion (step (lattice 1) elliptic) s.1 s.2 * x)))
    change |(∑ i, (weight I n (e.symm i) : ℝ) * _) - _| < ε
    rw [he]
    exact hn j x

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistogramSum.lean
section

/-! # Weighted requests in a sorted key table

Source rows sort before every query row of their key. Query rows have weight
zero, so the run total at each query equals the entire fiber sum, even when
several queries read the same key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Sum of every input record at one dynamic address. -/
def bucket {N : ℕ} (key weight : Fin N → ℕ) (address : ℕ) : ℕ :=
  ∑ u : Fin N, if key u = address then weight u else 0

/-- Reordering records cannot affect their per-address total. -/
theorem bucket_perm {N : ℕ} (key weight : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (a : ℕ) :
    bucket (key ∘ π) (weight ∘ π) a = bucket key weight a :=
  Equiv.sum_comp π (fun u => if key u = a then weight u else 0)

/-- Sort-key order implies address order, since the low tag is a single bit. -/
theorem key_mono {N : ℕ} (key : Fin N → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i => 2*key i + (tag i).toNat) : Monotone key := by
  intro i j hij
  have h := sorted hij
  change 2*key i + (tag i).toNat ≤ 2*key j + (tag j).toNat at h
  cases hi : tag i <;> cases hj : tag j <;> simp [hi, hj] at h <;> omega

/-- Sorted nonnegative prefix sums cannot exceed the full bin. -/
theorem segment_le_bucket {N : ℕ} (key weight : ℕ → ℕ)
    (sorted : Monotone fun i : Fin N => key i.val) (j : Fin N) :
    PackedScan.segmentTotal key weight j.val ≤ bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => sorted
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)

/-- All same-key sources occur by the time the scan reaches a query. Later queries
have zero weight. Thus a single prefix scan supplies all repeated reads. -/
theorem segment_eq_bucket {N : ℕ} (key weight : ℕ → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i : Fin N => 2*key i.val + (tag i).toNat)
    (query_zero : ∀ i, tag i = true → weight i.val = 0)
    (j : Fin N) (hj : tag j = true) :
    PackedScan.segmentTotal key weight j.val = bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  have hs := key_mono (fun i : Fin N => key i.val) tag sorted
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => hs
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hbefore
  by_cases he : key i = key j.val
  · rw [ite_eq_left he]
    let l : Fin N := ⟨i, Finset.mem_range.mp hi⟩
    have hlj : j ≤ l := by
      change j.val ≤ i
      have := Finset.mem_range.not.mp hbefore
      omega
    have h := sorted hlj
    change 2 * key j.val + (tag j).toNat ≤ 2 * key i + (tag l).toNat at h
    rw [he, hj, Bool.toNat_true] at h
    apply query_zero l
    cases hc : tag l
    · simp [hc] at h
    · rfl
  · exact ite_eq_right he

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDeckEnergyArrays.lean
section

/-! # Recovering the normalized bin arrays and motion means in equation (6.2) -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Physical moved counts on the tile-by-bin grid for one candidate and deck posttranslation. -/
def moved (C : Fin K → J → B → G → ℕ) (i : Fin K) (s : J × G) (a : G × B) : ℝ :=
  C i s.1 a.2 (s.2*a.1)

/-- Candidate probability times the uniform probability of its deck translation. -/
noncomputable def motionWeight (prob : Fin K → J → ℚ) (i : Fin K) (s : J × G) : ℝ :=
  (prob i s.1 : ℝ) / Fintype.card G

omit [Fintype B] in

/-- The rational accumulator mean is exactly the real motionMean of the placed pack. -/
theorem mean_cast (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ) (i : Fin K) (a : G × B) :
    ((PackedDeckMean.mean (prob i) (C i) a.2 1 : ℚ) : ℝ) =
      motionMean (motionWeight prob) (moved C) i a := by
  rw [PackedDeckMean.mean_eq _ _ _ 1, ← PackedDeckMean.mean_eq _ _ _ a.1]
  simp only [PackedDeckMean.mean, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    motionMean, motionWeight, moved, Fintype.sum_prod_type, ← mul_sum]
  apply sum_congr rfl
  intro j _
  ring

omit [Group G] in

/-- The unshifted count matrix in the geometric single-pack bound has the same energy as
the cast of its exact rational energy. -/
theorem energy_cast_counts (f : B → G → ℕ) :
    ((energy (fun b g => (f b g : ℚ)) : ℚ) : ℝ) =
      binEnergy (fun a : G × B => (f a.2 a.1 : ℝ)) := by
  simp only [energy, binEnergy, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype B] in

/-- For every coordinate, the final centered bank is the sum of the chosen counts minus
the sum of the true independent-motion means. -/
theorem centered_final (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (a : G × B) :
    (bank K a.2 a.1 : ℝ) - (base K a.2 : ℝ) =
      (∑ i, moved C i (choice i,deck i) a) - ∑ i, motionMean (motionWeight prob) (moved C) i a := by
  let diff (i : Fin K) := moved C i (choice i,deck i) a - motionMean (motionWeight prob) (moved C) i a
  let term (j : ℕ) := if h : j < K then diff ⟨j,h⟩ else 0
  have hb (t : ℕ) (ht : t ≤ K) : (bank t a.2 a.1 : ℝ) - (base t a.2 : ℝ) = ∑ j ∈ range t, term j := by
    induction t with
    | zero =>
      have he : (bank 0 a.2 a.1 : ℝ) = (base 0 a.2 : ℝ) := by exact_mod_cast start a.2 a.1
      simp [he]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have ha := update i a.2 a.1
      have hμ := means i a.2
      change bank (t+1) a.2 a.1 = bank t a.2 a.1 + C i (choice i) a.2 (deck i*a.1) at ha
      change base (t+1) a.2 = base t a.2 + PackedDeckMean.mean (prob i) (C i) a.2 1 at hμ
      rw [ha,hμ,Nat.cast_add,Rat.cast_add,mean_cast _ _ i a, sum_range_succ, ← ih (by omega)]
      have hs : term t = diff i := by simp [term, i, show t < K from ht]
      rw [hs]
      dsimp only [diff,moved]
      ring
  rw [hb K le_rfl, ← Fin.sum_univ_eq_sum_range term, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp [term,diff,i.isLt]

/-- The left side of (6.2) in the independent-motion convention is precisely the normalized
final-bank energy controlled by the actual greedy run. -/
theorem normalized_array (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1) :
    binEnergy (fun a : G × B => (bank K a.2 a.1 : ℝ)/K - (base K a.2 : ℝ)/K) =
      binEnergy (fun a => (∑ i, moved C i (choice i,deck i) a)/K -
        (∑ i, motionMean (motionWeight prob) (moved C) i a)/K) := by
  apply congrArg binEnergy
  funext a
  rw [← sub_div, ← sub_div, centered_final prob C bank base choice deck start update means a]

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveLaurentOrder.lean
section

/-!
# Laurent orders of the bounded eliminant

At a discrete branch with uniformizing variable `s`, the deformation
parameter has order `e > 0`. A nonzero coefficient polynomial in `t` has
order exactly `e` times its trailing degree. Thus a root of a nonzero
bivariate relation with bounded `t`-degree cannot have an arbitrarily
large pole: otherwise the top power of the root is the unique summand of
least order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries

/-- A summand of strictly least order survives a finite sum of Laurent series. -/
theorem order_sum_of_unique_min {κ I : Type*} [Field κ]
    (s : Finset I) (f : I → LaurentSeries κ) (i : I) (hi : i ∈ s) (hn : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i → (f i).order < (f j).order) :
    ∑ j ∈ s, f j ≠ 0 ∧ (∑ j ∈ s, f j).order = (f i).order := by
  classical
  have hc : (∑ j ∈ s, f j).coeff (f i).order = (f i).coeff (f i).order := by
    rw [coeff_sum]
    exact Finset.sum_eq_single i (fun j hj hji => coeff_eq_zero_of_lt_order (hmin j hj hji))
      (fun h => (h hi).elim)
  have hne := hc.trans_ne (coeff_order_eq_zero.not.mpr hn)
  have h := ne_zero_of_coeff_ne_zero hne
  refine ⟨h, le_antisymm (order_le_of_coeff_ne_zero hne) ((le_order_iff_forall h).mpr ?_)⟩
  intro k hk
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j hj => coeff_eq_zero_of_lt_order ?_
  obtain rfl | ne := eq_or_ne j i
  · exact hk
  · exact hk.trans (hmin _ hj ne)

/-- Under any field embedding into Laurent series every nonzero element of a
finite constant field has order zero. -/
theorem order_finite_scalar {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (a : E) (ha : a ≠ 0) : (φ a).order = 0 := by
  classical
  let := Fintype.ofFinite E
  have eq := FiniteField.pow_card_sub_one_eq_one a ha
  have hn : 0 < Fintype.card E - 1 := by
    have h := Fintype.one_lt_card (α := E)
    omega
  have he := congrArg (fun y : E => (φ y).order) eq
  simp only [map_pow, order_pow, nsmul_eq_mul, map_one, order_one] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

/-- The exact order of a nonzero polynomial in the positive-order deformation
parameter. -/
theorem order_eval₂_at_positive_parameter {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ : LaurentSeries κ) (hτ : 0 < τ.order)
    (p : Polynomial E) (hp : p ≠ 0) :
    p.eval₂ φ τ ≠ 0 ∧ (p.eval₂ φ τ).order = (p.natTrailingDegree : ℤ) * τ.order := by
  have ht : τ ≠ 0 := fun hz => by simp [hz] at hτ
  let f := fun j => φ (p.coeff j) * τ ^ j
  have ho (j) (hj : j ∈ p.support) : (f j).order = (j : ℤ) * τ.order := by
    have hj' := Polynomial.mem_support_iff.mp hj
    simp [f, order_mul ((map_ne_zero_iff _ φ.injective).mpr hj') (pow_ne_zero _ ht),
      order_finite_scalar φ _ hj', order_pow]
  let m := p.natTrailingDegree
  have hm : m ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp
  have hfm : f m ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ φ.injective).mpr
    (Polynomial.mem_support_iff.mp hm)) (pow_ne_zero _ ht)
  have h := order_sum_of_unique_min p.support f m hm hfm (fun j hj hjm => by
    rw [ho _ hm, ho _ hj]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp _ hj) hjm.symm)) hτ)
  rw [Polynomial.eval₂_eq_sum]
  change (∑ j ∈ p.support, f j) ≠ 0 ∧ (∑ j ∈ p.support, f j).order = _
  exact ⟨h.1, h.2.trans (ho _ hm)⟩

/-- The pole of a root of a nonzero bivariate eliminant is bounded by the
parameter ramification index times the maximum coefficient degree in `t`. -/
theorem order_bound_of_eliminant {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ w : LaurentSeries κ) (hτ : 0 < τ.order)
    (Q : Polynomial (Polynomial E)) (hQ : Q ≠ 0) (D : ℕ)
    (hD : ∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D)
    (hroot : Q.eval₂ (Polynomial.eval₂RingHom φ τ) w = 0) :
    -(D : ℤ) * τ.order ≤ w.order := by
  by_contra! hw
  have hneg : w.order < 0 := lt_of_lt_of_le hw
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg D)) hτ.le)
  have hne : w ≠ 0 := fun hz => by simp [hz] at hneg
  let f := fun j => (Q.coeff j).eval₂ φ τ * w ^ j
  let m := Q.natDegree
  have hm : m ∈ Q.support := Polynomial.natDegree_mem_support_of_nonzero hQ
  have he j (hj : j ∈ Q.support) := order_eval₂_at_positive_parameter φ τ hτ (Q.coeff j)
    (Polynomial.mem_support_iff.mp hj)
  have ho j (hj : j ∈ Q.support) : (f j).order =
      ((Q.coeff j).natTrailingDegree : ℤ) * τ.order + j * w.order := by
    rw [show f j = (Q.coeff j).eval₂ φ τ * w ^ j from rfl,
      order_mul (he j hj).1 (pow_ne_zero j hne), (he j hj).2, order_pow, nsmul_eq_mul]
  have hmin j (hj : j ∈ Q.support) (hjm : j ≠ m) : (f m).order < (f j).order := by
    rw [ho _ hm, ho _ hj]
    have hjm' : (j : ℤ) + 1 ≤ m := by exact_mod_cast
      (lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp _ hj) hjm)
    have hd : ((Q.coeff m).natTrailingDegree : ℤ) ≤ D := by
      exact_mod_cast ((Q.coeff m).natTrailingDegree_le_natDegree.trans (hD m hm))
    have h1 := mul_le_mul_of_nonneg_right hd hτ.le
    have h2 := mul_le_mul_of_nonpos_right hjm' hneg.le
    have h3 : 0 ≤ ((Q.coeff j).natTrailingDegree : ℤ) * τ.order := by positivity
    linarith
  apply (order_sum_of_unique_min Q.support f m hm
    (mul_ne_zero (he m hm).1 (pow_ne_zero _ hne)) hmin).1
  rw [Polynomial.eval₂_eq_sum] at hroot
  exact hroot

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchCurveRamification.lean
section

/-!
# Ramification bounded by the degree of the arithmetic function field

In the actual Laurent expansion at the discrete place, the order of every
nonzero element of the parameter field is a multiple of the order of `t`.
The first `ord(t)` powers of a uniformizer therefore have distinct orders
modulo this integer, and are linearly independent over the parameter field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries
open scoped LaurentSeries

/-- Orders of nonzero rational functions in the parameter are multiples of
its positive Laurent order. -/
theorem parameter_order_dvd_rational_order {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ : LaurentSeries κ) (ht : 0 < τ.order)
    (f : FractionRing (Polynomial E) →+* LaurentSeries κ)
    (hf : ∀ p : Polynomial E, f (algebraMap _ _ p) = p.eval₂ φ τ)
    (a : FractionRing (Polynomial E)) (ha : a ≠ 0) : τ.order ∣ (f a).order := by
  obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective (Polynomial E) a
  have hp : p ≠ 0 := fun hz => ha (by simpa [hz] using he.symm)
  have hq' := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hp' := order_eval₂_at_positive_parameter φ τ ht p hp
  have hq'' := order_eval₂_at_positive_parameter φ τ ht q hq'
  have hmul : f a * q.eval₂ φ τ = p.eval₂ φ τ := by
    rw [← he, map_div₀, hf, hf, div_mul_cancel₀ _ hq''.1]
  have eo := congrArg HahnSeries.order hmul
  rw [order_mul ((map_ne_zero_iff _ f.injective).mpr ha) hq''.1, hp'.2, hq''.2] at eo
  exact ⟨(p.natTrailingDegree : ℤ) - q.natTrailingDegree, by linarith⟩

/-- A uniformizer has the first `e` powers linearly independent if all
nonzero base field elements have order divisible by `e`. -/
theorem ramification_le_finrank {F L κ : Type*} [Field F] [Field L] [Algebra F L] [Field κ]
    [FiniteDimensional F L] (f : L →+* LaurentSeries κ) (e : ℕ)
    (base_order : ∀ a : F, a ≠ 0 → (e : ℤ) ∣ (f (algebraMap F L a)).order)
    (s : L) (hs : (f s).order = 1) : e ≤ Module.finrank F L := by
  classical
  have hfs : f s ≠ 0 := fun hz => by simp [hz] at hs
  have hli : LinearIndependent F (fun i : Fin e => s ^ (i : ℕ)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a he i
    by_contra hi
    let S := Finset.univ.filter (fun j => a j ≠ 0)
    let term := fun j : Fin e => f (a j • s ^ (j : ℕ))
    have ha j (hj : j ∈ S) : a j ≠ 0 := (Finset.mem_filter.mp hj).2
    have nz j (hj : j ∈ S) : term j ≠ 0 := by
      simp only [term, Algebra.smul_def, map_mul, map_pow]
      exact mul_ne_zero ((map_ne_zero_iff _ f.injective).mpr ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j hj)))
        (pow_ne_zero _ hfs)
    have ho j (hj : j ∈ S) : (term j).order % e = (j.val : ℤ) := by
      have hn : f (algebraMap F L (a j)) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr
        ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j hj))
      simp only [term, Algebra.smul_def, map_mul, map_pow, order_mul hn (pow_ne_zero _ hfs),
        order_pow, hs, mul_one]
      rw [Int.add_emod, Int.emod_eq_zero_of_dvd (base_order _ (ha _ hj)), zero_add, Int.emod_emod]
      change (j.val : ℤ) % (e : ℤ) = _
      exact Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (by exact_mod_cast j.isLt)
    obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun j => (term j).order)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have strict k (hk : k ∈ S) (hkj : k ≠ j) : (term j).order < (term k).order := by
      apply lt_of_le_of_ne (hmin k hk)
      intro eq
      have hv : (j.val : ℤ) = k.val := (ho j hj).symm.trans
        ((congrArg (fun n : ℤ => n % e) eq).trans (ho k hk))
      exact hkj (Fin.ext (by exact_mod_cast hv.symm))
    apply (order_sum_of_unique_min S term j hj (nz _ hj) strict).1
    calc
      ∑ j ∈ S, term j = ∑ j, term j := Finset.sum_subset (Finset.filter_subset _ _) (fun k _ h => by
        have hk : a k = 0 := by simpa [S] using h
        simp [term, hk])
      _ = 0 := (map_sum f _ _).symm.trans ((congrArg f he).trans (map_zero f))
  simpa using hli.fintype_card_le_finrank

/-- The Laurent expansion of the actual DVR uniformizer has order one. -/
theorem normalized_uniformizer_order {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (IsLocalRing.ResidueField O) p]
    [Finite (IsLocalRing.ResidueField O)] (s : O) (hs : Irreducible s) :
    (Residue.branchLaurentExpansion p s hs L (algebraMap O L s)).order = 1 := by
  rw [Residue.branchLaurentExpansion_regular, Residue.branchExpansion_uniformizer]
  exact (congrArg HahnSeries.order PowerSeries.coe_X).trans (order_single one_ne_zero)

/-- A nonzero regular function vanishing at the residue point has positive
order in the actual completed uniformizer expansion. -/
theorem positive_order_at_zero {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (IsLocalRing.ResidueField O) p]
    [Finite (IsLocalRing.ResidueField O)] (s : O) (hs : Irreducible s)
    (a : O) (ha : a ≠ 0) (hzero : IsLocalRing.residue O a = 0) :
    0 < (Residue.branchLaurentExpansion p s hs L (algebraMap O L a)).order := by
  let w := Residue.branchExpansion p s hs a
  have hw : w ≠ 0 := (map_ne_zero_iff _ (Residue.branchExpansion_injective p s hs)).mpr ha
  have hn : HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hw
  rw [Residue.branchLaurentExpansion_regular]
  change 0 < (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w).order
  by_contra! h
  apply (coeff_order_eq_zero.not.mpr hn)
  rw [PowerSeries.coeff_coe]
  split_ifs with hl
  · rfl
  · have h0 : (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w).order = 0 :=
      le_antisymm h (le_of_not_gt hl)
    simp only [h0, Int.natAbs_zero]
    exact (Residue.coeff_zero_branchExpansion p s hs a).trans hzero

/-- The Laurent order of the parameter in the actual completion is positive
and bounded by the degree of the arithmetic function field over `E(t)`. -/
theorem completed_order_le_degree {E L : Type*} [Field E] [Finite E] [Field L]
    [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L]
    [FiniteDimensional (FractionRing (Polynomial E)) L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (s : V) (hs : Irreducible s)
    (ht : algebraMap (Polynomial E) L Polynomial.X ∈ V.nonunits) :
    let τ := Residue.branchLaurentExpansion p s hs L (algebraMap (Polynomial E) L Polynomial.X)
    0 < τ.order ∧ τ.order ≤ Module.finrank (FractionRing (Polynomial E)) L := by
  let F := FractionRing (Polynomial E)
  let t := algebraMap (Polynomial E) L Polynomial.X
  let f := Residue.branchLaurentExpansion p s hs L
  let τ := f t
  let v : V := ⟨t, V.nonunits_subset ht⟩
  have hv : v ≠ 0 := by
    intro h
    have eq : t = 0 := congrArg Subtype.val h
    change algebraMap (Polynomial E) L Polynomial.X = 0 at eq
    rw [IsScalarTower.algebraMap_apply (Polynomial E) F L] at eq
    exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial E) F
      (((algebraMap F L).injective (eq.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hτ : 0 < τ.order := positive_order_at_zero p s hs v hv
    ((IsLocalRing.residue_eq_zero_iff v).mpr (V.coe_mem_nonunits_iff.mp ht))
  let φ := (f.comp (algebraMap (Polynomial E) L)).comp Polynomial.C
  have ev : f.comp (algebraMap (Polynomial E) L) = Polynomial.eval₂RingHom φ τ :=
    Polynomial.ringHom_ext (fun a => (Polynomial.eval₂_C φ τ).symm) (Polynomial.eval₂_X φ τ).symm
  have hf (q : Polynomial E) : (f.comp (algebraMap F L)) (algebraMap _ _ q) = q.eval₂ φ τ := by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply (Polynomial E) F L]
    exact RingHom.congr_fun ev q
  have hbase (a : F) (ha : a ≠ 0) : (τ.order.toNat : ℤ) ∣ (f (algebraMap F L a)).order := by
    rw [Int.toNat_of_nonneg hτ.le]
    exact parameter_order_dvd_rational_order φ τ hτ _ hf a ha
  have hdeg := ramification_le_finrank f τ.order.toNat hbase (algebraMap V L s)
    (normalized_uniformizer_order p s hs)
  refine ⟨hτ, ?_⟩
  change τ.order ≤ (Module.finrank F L : ℤ)
  rw [← Int.toNat_of_nonneg hτ.le]
  exact_mod_cast hdeg

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueJetRing.lean
section

/-! # Truncated parameter coordinates

The quotient by the (d+1)-st powers of the individual variables has a well-defined
coefficient of the top monomial, whose exponents all equal d. Its positive-degree
ideal annihilates that monomial. These facts also hold over rings with nilpotents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable (ι B : Type*) [CommRing B] (d : ℕ)

/-- The ideal truncating every individual coordinate after degree d. -/
noncomputable def truncIdeal : Ideal (MvPolynomial ι B) :=
  Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι B) ^ (d + 1))

/-- The ring of multivariate jets of degree at most d in each coordinate. -/
abbrev Carrier := MvPolynomial ι B ⧸ truncIdeal ι B d

variable {ι B}

/-- The class of a polynomial in the jet ring. -/
noncomputable abbrev mk := Ideal.Quotient.mk (truncIdeal ι B d)

/-- A nilpotent coordinate of the jet ring. -/
noncomputable def coord (i : ι) : Carrier ι B d := mk d (X i)

/-- The defining nilpotence relation. -/
theorem coord_pow (i : ι) : (coord d i : Carrier ι B d) ^ (d+1) = 0 := by
  rw [coord, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- A polynomial represents zero exactly when every monomial has an exponent
strictly greater than d. -/
theorem mem_truncIdeal (f : MvPolynomial ι B) :
    f ∈ truncIdeal ι B d ↔ ∀ m ∈ f.support, ∃ i, d < m i := by
  have h := @mem_ideal_span_monomial_image ι B _ f (Set.range fun i : ι => Finsupp.single i (d+1))
  have hs : ((fun m : ι →₀ ℕ => monomial m (1 : B)) ''
      Set.range (fun i : ι => Finsupp.single i (d+1))) =
      Set.range (fun i : ι => (X i : MvPolynomial ι B) ^ (d+1)) := by
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, X_pow_eq_monomial⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, X_pow_eq_monomial.symm⟩
  rw [hs] at h
  rw [truncIdeal, h]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff, Nat.succ_le_iff]

variable [Fintype ι]

/-- Coefficient of the top box monomial, descending from the polynomial ring. -/
noncomputable def top : Carrier ι B d →ₗ[B] B :=
  ((truncIdeal ι B d).restrictScalars B).liftQ
    (lcoeff B (Finsupp.equivFunOnFinite.symm fun _ : ι => d)) fun f hf => by
      change f.coeff _ = 0
      by_contra hn
      obtain ⟨i, hi⟩ := (mem_truncIdeal d f).mp hf _ (mem_support_iff.mpr hn)
      exact lt_irrefl d hi

/-- Coefficient on polynomial representatives. -/
theorem top_mk (f : MvPolynomial ι B) :
    top d (mk d f) = f.coeff (Finsupp.equivFunOnFinite.symm fun _ : ι => d) := rfl

private theorem prod_coord_eq_monomial (b : ι → ℕ) :
    (∏ i, coord d i ^ b i : Carrier ι B d) =
      mk d (monomial (Finsupp.equivFunOnFinite.symm b) 1) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  rfl

/-- The value of the top coefficient functional on every coordinate monomial. -/
theorem top_monomial (b : ι → ℕ) :
    top d (∏ i, coord d i ^ b i : Carrier ι B d) = if b = (fun _ => d) then 1 else 0 := by
  rw [prod_coord_eq_monomial, top_mk, coeff_monomial]
  simp

/-- Every polynomial with only terms of degree greater than the top degree is zero in the jet ring. -/
theorem high_degree_vanish {f : MvPolynomial ι B}
    (hf : f ∈ idealOfVars ι B ^ (Fintype.card ι * d + 1)) : mk d f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_truncIdeal]
  intro m hm
  by_contra! h
  have hl := (mem_pow_idealOfVars_iff _ f).mp hf m hm
  rw [Finsupp.degree_eq_sum] at hl
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  exact (Nat.not_succ_le_self _) (hl.trans (by simpa using hu))

/-- The top monomial in the jet ring. -/
noncomputable def socle : Carrier ι B d := ∏ i, coord d i ^ d

private theorem socle_rep_mem :
    (∏ i : ι, (X i : MvPolynomial ι B) ^ d) ∈ idealOfVars ι B ^ (Fintype.card ι * d) := by
  rw [prod_X_pow]
  by_cases h : (1 : B) = 0
  · simp [h]
  rw [monomial_mem_pow_idealOfVars_iff _ _ h, Finsupp.degree_eq_sum]
  simp

/-- Only the constant term of a polynomial survives multiplication by the socle. -/
theorem mul_socle (f : MvPolynomial ι B) :
    mk d f * socle (ι := ι) (B := B) d = algebraMap B _ (constantCoeff f) * socle d := by
  have h : f - C (constantCoeff f) ∈ idealOfVars ι B ^ 1 := by
    rw [mem_pow_idealOfVars_iff']
    intro m hm
    have hz : m = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    simp [hz, constantCoeff_eq]
  have ht := Ideal.mul_mem_mul h (socle_rep_mem (ι := ι) (B := B) d)
  rw [← pow_add, Nat.add_comm 1] at ht
  have hv := high_degree_vanish d ht
  rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hv
  change mk d f * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d) =
    mk d (C (constantCoeff f)) * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d)
  simpa only [map_prod, map_pow] using hv

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueJetRingLinear.lean
section

/-! # Discarding higher-order terms in the top coordinate product

In an h-dimensional box of truncation order d+1, every product of h coordinate
equations to the d-th power is determined by their linear terms when their constant
terms vanish. The proof tracks powers of the ideal of variables before quotienting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable {ι B : Type*} [CommRing B] [Fintype ι]

/-- The degree-one part of an equation in the jet coordinates. -/
noncomputable def linearPart (f : MvPolynomial ι B) : MvPolynomial ι B :=
  ∑ i : ι, C (f.coeff (Finsupp.single i 1)) * X i

/-- Evaluating the linear part in the jet ring uses the linear coefficients as its row. -/
theorem mk_linearPart (d : ℕ) (f : MvPolynomial ι B) :
    mk d (linearPart f) = ∑ i, algebraMap B (Carrier ι B d) (f.coeff (Finsupp.single i 1)) *
      coord d i := by
  simp only [linearPart, map_sum, map_mul]
  rfl

private theorem linearPart_coeff (f : MvPolynomial ι B) (j : ι) :
    (linearPart f).coeff (Finsupp.single j 1) = f.coeff (Finsupp.single j 1) := by
  rw [linearPart, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro i _ hij
    rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
    intro hs
    have hh := DFunLike.congr_fun hs i
    simp [hij.symm] at hh
  · simp

private theorem linearPart_constant (f : MvPolynomial ι B) : constantCoeff (linearPart f) = 0 := by
  simp [linearPart, map_sum]

omit [Fintype ι] in
private theorem mem_variableIdeal_of_constant_zero (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f ∈ idealOfVars ι B := by
  rw [← pow_one (idealOfVars ι B), mem_pow_idealOfVars_iff']
  intro m hm
  have hz := (Finsupp.degree_eq_zero_iff m).mp (show Finsupp.degree m = 0 by omega)
  simpa only [hz, ← constantCoeff_eq] using hf

private theorem quadratic_error (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f - linearPart f ∈ idealOfVars ι B ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro m hm
  rcases eq_or_ne (Finsupp.degree m) 0 with h0 | hne
  · have hz := (Finsupp.degree_eq_zero_iff m).mp h0
    simp only [hz, ← constantCoeff_eq, map_sub, hf, linearPart_constant, sub_zero]
  · have hone : m.sum (fun _ n => n) = 1 := show Finsupp.degree m = 1 by omega
    obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hone
    rw [coeff_sub, linearPart_coeff, sub_self]

private theorem pow_error {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a-b ∈ I ^ 2) (d : ℕ) :
    a ^ d - b ^ d ∈ I ^ (d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ a, pow_succ b, show a ^ d * a - b ^ d * b =
      (a ^ d - b ^ d) * a + b ^ d * (a - b) by ring]
    apply Ideal.add_mem
    · simpa only [pow_succ] using Ideal.mul_mem_mul ih ha
    · simpa only [← pow_add] using Ideal.mul_mem_mul (Ideal.pow_mem_pow hb d) hab

omit [Fintype ι] in
private theorem product_error {R : Type*} [CommRing R] {I : Ideal R} (d : ℕ)
    (a b : ι → R) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i-b i ∈ I ^ 2) (s : Finset ι) :
    (∏ i ∈ s, a i ^ d) - (∏ i ∈ s, b i ^ d) ∈ I ^ (s.card * d + 1) := by
  have prod_mem (g : ι → R) (hg : ∀ i, g i ∈ I) (t : Finset ι) :
      (∏ i ∈ t, g i ^ d) ∈ I ^ (t.card * d) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
        Nat.add_comm, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i) _) ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    set A := ∏ j ∈ s, a j ^ d
    set B := ∏ j ∈ s, b j ^ d
    rw [show a i ^ d * A - b i ^ d * B = (a i ^ d - b i ^ d) * A + b i ^ d * (A-B) by ring]
    apply Ideal.add_mem
    · have h := Ideal.mul_mem_mul (pow_error (ha i) (hb i) (hab i) d) (prod_mem a ha s)
      rwa [← pow_add, show (d + 1) + s.card * d = (s.card + 1) * d + 1 by ring] at h
    · have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (hb i) d) ih
      rwa [← pow_add, show d + (s.card * d + 1) = (s.card + 1) * d + 1 by ring] at h

/-- The product of the full equations to power d agrees in the truncated box with
the product of their degree-one parts. -/
theorem prod_pow_eq_linear (d : ℕ) (g : ι → MvPolynomial ι B)
    (hg : ∀ i, constantCoeff (g i) = 0) :
    ∏ i, mk d (g i) ^ d = ∏ i, mk d (linearPart (g i)) ^ d := by
  have h := product_error d g (fun i => linearPart (g i))
    (fun i => mem_variableIdeal_of_constant_zero (g i) (hg i))
    (fun i => mem_variableIdeal_of_constant_zero _ (linearPart_constant (g i)))
    (fun i => quadratic_error (g i) (hg i)) Finset.univ
  rw [Finset.card_univ] at h
  have hz := high_degree_vanish d h
  rw [map_sub, sub_eq_zero, map_prod, map_prod] at hz
  simpa only [map_pow] using hz

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingCellBoxRecords.lean
section

/-!
# The sparse box record of a bank junction

One directory entry suffices for all copies of a fixed one-copy local tensor.
Its observations give exactly the gadget-position list whose weights multiply
to the local profile table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse
open scoped BigOperators Classical

/-- The public descriptor and fixed private directory for one repeated box. -/
def directory (f : Factor) (copies stride : ℕ) : Directory :=
  ⟨[[f]], [.box 0 0 copies stride], []⟩

/-- The sparse directory calls the same factor in copy order, with the prescribed stride. -/
theorem directory_occurrences (f : Factor) (copies stride : ℕ) :
    (directory f copies stride).occurrences =
      List.ofFn (fun i : Fin copies => (⟨f,i.val * stride,i.val⟩ : Occurrence)) := by
  simp only [Directory.occurrences, directory, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getD_cons_zero, List.map_cons, List.map_nil, Nat.zero_add]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

private theorem mapM_ofFn {A B : Type} {n : ℕ} (f : A → Option B)
    (a : Fin n → A) (b : Fin n → B) (h : ∀ i, f (a i) = some (b i)) :
    (List.ofFn a).mapM f = some (List.ofFn b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, h,
      ih (fun i => a i.succ) (fun i => b i.succ) (fun i => h i.succ)]
    rfl

variable {A D j d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
variable (p : Fin A → ℕ) (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d)
variable (id : ∀ t, (N t).Tables ℕ)

/-- Fixed sparse private directory of a bank site, with one repeated descriptor. -/
noncomputable def bankDirectory : Directory :=
  directory (factor (N a) (id a) v order Fin.val) (p a) d

/-- One actual gadget-position observation per copy, even for positions of scalar zero. -/
theorem bankDirectory_observations (y : (Profile.network N place hball j p).Assignment) :
    let lanes := bankLanes N place hball p y a v
    let bank := packedBank (fun i k => lanes i (order.symm k))
    (bankDirectory N p a v order id).observations bank = some (List.ofFn
      fun i => (false, some (localRow (N a) (id a) v (lanes i)))) := by
  dsimp only
  rw [Directory.observations, bankDirectory, directory_occurrences]
  apply mapM_ofFn
  exact fun i => observe_bank N place hball p y a v order (id a) i

/-- Evaluating the listed positions multiplicatively is exactly the field (or tally)
weight read by this bank site of the physical network. -/
theorem bankSite_read {R : Type*} [CommMonoidWithZero R] (weight : ℕ → R) (first : P)
    (y : (Profile.network N place hball j p).Assignment)
    (x : Ports (fun u => j * bits u)) :
    (Profile.network N place hball j p).read
        (Profile.tables N place hball j p first (fun t v c b => weight (id t v c b)))
        y x (.inr (.inr ⟨a,v⟩)) =
      ∏ i : Fin (p a), weight (localRow (N a) (id a) v (bankLanes N place hball p y a v i)) :=
  rfl

end Crossing.CellBox

end BorderVNP
end Computability
end OAI

end
