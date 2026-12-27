-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Probability.Perceptron.Variational.StableMassKernel
import OAI.Probability.Perceptron.Variational.EntropicParameter

-- OAI/Probability/Perceptron/Variational/StableTotalBiasedLaw.lean
section

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial
open scoped ContDiff
attribute [fun_prop] stablePoissonTotal_measurable

lemma stableEppfValue_singleton_one {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    stableEppfValue a b [1] = 1 := by
  have hga : Real.Gamma (1-a) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr ha)).ne'
  have hgb : Real.Gamma (1-b) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hb)).ne'
  simp [stableEppfValue,hga,hgb]

lemma stableEppfValue_join {a b r : ℝ} (hr : b < r) (rs : List ℝ)
    (hn : 0 < r+rs.sum-a) :
    stableEppfValue a b ((r+1)::rs) =
      (r-b)/(r+rs.sum-a)*stableEppfValue a b (r::rs) := by
  unfold stableEppfValue
  simp only [List.sum_cons,List.length_cons,List.map_cons,List.prod_cons,Nat.add_sub_cancel]
  rw [show r+1+rs.sum-a = (r+rs.sum-a)+1 by ring,
    show r+1-b = (r-b)+1 by ring,
    Real.Gamma_add_one hn.ne',Real.Gamma_add_one (sub_pos.mpr hr).ne']
  field_simp
  simp only [mul_comm b]
  ring

lemma stableEppfValue_new {a b : ℝ} (hb : b < 1) (rs : List ℝ) (hne : rs ≠ [])
    (hn : 0 < rs.sum-a) :
    stableEppfValue a b (1::rs) =
      ((rs.length:ℝ)*b-a)/(rs.sum-a)*stableEppfValue a b rs := by
  have hj : 1 ≤ rs.length := by cases rs <;> simp_all
  have hj1 : rs.length-1+1 = rs.length := Nat.sub_add_cancel hj
  have hgb : Real.Gamma (1-b) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hb)).ne'
  unfold stableEppfValue
  simp only [List.sum_cons,List.length_cons,List.map_cons,List.prod_cons,Nat.add_sub_cancel,div_self hgb,one_mul]
  rw [show 1+rs.sum-a = (rs.sum-a)+1 by ring,Real.Gamma_add_one hn.ne',
    ← hj1,Finset.prod_range_succ]
  have hcast : ((rs.length-1:ℕ):ℝ)+1 = (rs.length:ℝ) := by exact_mod_cast hj1
  rw [hcast,hj1]
  field_simp
  simp only [mul_comm b]
  ring

def stableTotalBiasedLaw (a b : ℝ) : Measure (Measure ℝ) :=
  normalizedMeasure ((poissonRandomMeasureLaw (stableLogIntensity b)).withDensity
    (fun η => ENNReal.ofReal (stablePoissonTotal η^a)))

lemma stableTotalBias_mass {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : a < b) :
    ((poissonRandomMeasureLaw (stableLogIntensity b)).withDensity
      (fun η => ENNReal.ofReal (stablePoissonTotal η^a))) univ =
      ENNReal.ofReal (Real.Gamma (1-a/b)*(Real.Gamma (1-b))^(a/b)/Real.Gamma (1-a)) := by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (stablePoissonTotal_rpow_integrable hb hb1 ha)
      (ae_of_all _ (fun η => Real.rpow_nonneg ENNReal.toReal_nonneg _)),
    stablePoissonTotal_rpow_integral hb hb1 ha]

lemma stableTotalBiasedLaw_probability {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : a < b) :
    IsProbabilityMeasure (stableTotalBiasedLaw a b) := by
  have hp : 0 < Real.Gamma (1-a/b)*(Real.Gamma (1-b))^(a/b)/Real.Gamma (1-a) := by
    apply div_pos (mul_pos (Real.Gamma_pos_of_pos ?_) (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _))
      (Real.Gamma_pos_of_pos (by linarith))
    have := (div_lt_one hb).mpr ha
    linarith
  apply normalizedMeasure_probability
  · rw [stableTotalBias_mass hb hb1 ha]; exact ENNReal.ofReal_ne_zero_iff.mpr hp
  · rw [stableTotalBias_mass hb hb1 ha]; exact ENNReal.ofReal_ne_top

def stableOrderedDistinctMass (rs : List ℝ) (η : Measure ℝ) {m : ℕ} (z : Fin m → ℝ) : ℝ≥0∞ :=
  stableDistinctMoment rs η z*ENNReal.ofReal (stablePoissonTotal η^(-rs.sum))

lemma stableOrderedDistinctMass_measurable (rs : List ℝ) {m : ℕ} (z : Fin m → ℝ) :
    Measurable (fun η => stableOrderedDistinctMass rs η z) :=
  ((stableDistinctMoment_measurable rs m).comp (measurable_id.prodMk measurable_const)).mul (by fun_prop)

lemma stableOrderedDistinctMass_biased {a b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (_ha : a < b) (rs : List ℝ) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, stableOrderedDistinctMass rs η z ∂stableTotalBiasedLaw a b) =
    (∫⁻ η, stableDistinctMoment rs η z*ENNReal.ofReal (stablePoissonTotal η^(a-rs.sum))
      ∂poissonRandomMeasureLaw (stableLogIntensity b))/
      (∫⁻ η, ENNReal.ofReal (stablePoissonTotal η^a)
        ∂poissonRandomMeasureLaw (stableLogIntensity b)) := by
  unfold stableTotalBiasedLaw normalizedMeasure
  rw [lintegral_smul_measure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (stableOrderedDistinctMass_measurable rs z)]
  simp only [smul_eq_mul,Pi.mul_apply]
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [stablePoissonTotal_pos hb hb1] with η hp
  unfold stableOrderedDistinctMass
  calc
    _ = stableDistinctMoment rs η z*(ENNReal.ofReal (stablePoissonTotal η^a)*
      ENNReal.ofReal (stablePoissonTotal η^(-rs.sum))) := by ring
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),← Real.rpow_add hp,sub_eq_add_neg]

lemma stableOrderedDistinctMass_eppf {a b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (ha : a < b) (rs : List ℝ) (hne : rs ≠ []) (hr : ∀ r ∈ rs, b < r)
    {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, stableOrderedDistinctMass rs η z ∂stableTotalBiasedLaw a b) =
      ENNReal.ofReal (Real.Gamma (1-a)/Real.Gamma (rs.sum-a)*
        (∏ ℓ ∈ Finset.range (rs.length-1), (((ℓ:ℝ)+1)*b-a))*
        (rs.map (fun r => Real.Gamma (r-b)/Real.Gamma (1-b))).prod) := by
  rw [stableOrderedDistinctMass_biased hb hb1 ha,stableDistinctMoment_eppf hb hb1 ha rs hne hr]

lemma stableCountAtom_measurable :
    Measurable (fun p : Measure ℝ × ℝ => stableCountKernel p.1 {p.2}) := by
  let κ : Kernel (Measure ℝ × ℝ) ℝ := stableCountKernel.comap (Prod.fst : Measure ℝ × ℝ → Measure ℝ) measurable_fst
  have hm : Measurable (fun p : (Measure ℝ × ℝ) × ℝ => if p.2 = p.1.2 then (1:ℝ≥0∞) else 0) :=
    measurable_const.ite (measurableSet_eq_fun measurable_snd measurable_fst.snd) measurable_const
  have hh := hm.lintegral_kernel_prod_right' (κ := κ)
  convert hh using 1
  funext p
  change _ = ∫⁻ y, if y = p.2 then (1:ℝ≥0∞) else 0 ∂stableCountKernel p.1
  rw [show (fun y : ℝ => if y = p.2 then (1:ℝ≥0∞) else 0) =
    ({p.2}:Set ℝ).indicator (fun _ => (1:ℝ≥0∞)) by rfl,
    lintegral_indicator (measurableSet_singleton _),lintegral_one,Measure.restrict_apply_univ]

lemma stablePoissonCount_simple {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∀ᵐ η ∂poissonRandomMeasureLaw (stableLogIntensity b), ∀ᵐ x ∂η, η {x} = 1 := by
  let P := poissonRandomMeasureLaw (stableLogIntensity b)
  let H := fun p : Measure ℝ × ℝ => if stableCountKernel p.1 {p.2} = 1 then (0:ℝ≥0∞) else 1
  have hm : Measurable H := measurable_const.ite (measurableSet_eq_fun stableCountAtom_measurable measurable_const) measurable_const
  have hright (x : ℝ) : (∫⁻ η, H (Measure.dirac x+η,x) ∂P) = 0 := by
    apply (lintegral_eq_zero_iff (hm.comp ((measurable_const.add measurable_id).prodMk measurable_const))).mpr
    filter_upwards [stablePoisson_total_finite hb hb1,stablePoissonTotal_pos hb hb1,
      poissonRandomMeasureLaw_ae_null (stableLogIntensity b) (measurableSet_singleton x) (measure_singleton x)] with η hf hp hnull
    have hf' : stableJumpMomentE 1 η ≠ ⊤ := by simpa [stableJumpMomentE] using hf
    simp [H,stableCountKernel_add_dirac η x hf' hp,hnull]
  have he : (∫⁻ η, ∫⁻ x, H (η,x) ∂η ∂P) = 0 := by
    rw [poissonRandomMeasureLaw_mecke (stableLogIntensity b) hm]
    change (∫⁻ x, ∫⁻ η, H (Measure.dirac x+η,x) ∂P ∂stableLogIntensity b) = 0
    simp_rw [hright]
    exact lintegral_zero
  have hkernel : Measurable (fun η => ∫⁻ x, H (η,x) ∂stableCountKernel η) :=
    hm.lintegral_kernel_prod_right'
  have he' : (∫⁻ η, ∫⁻ x, H (η,x) ∂stableCountKernel η ∂P) = 0 := by
    rw [← he]
    apply lintegral_congr_ae
    filter_upwards [stablePoisson_total_finite hb hb1,stablePoissonTotal_pos hb hb1] with η hf hp
    rw [stableCountKernel_eq η (by simpa [stableJumpMomentE] using hf) hp]
  have hae := (lintegral_eq_zero_iff hkernel).mp he'
  filter_upwards [hae,stablePoisson_total_finite hb hb1,stablePoissonTotal_pos hb hb1] with η hzero hf hp
  rw [stableCountKernel_eq η (by simpa [stableJumpMomentE] using hf) hp] at hzero
  have hz := (lintegral_eq_zero_iff (hm.comp (measurable_const.prodMk measurable_id))).mp hzero
  filter_upwards [hz] with x hx
  dsimp [H] at hx
  rw [stableCountKernel_eq η (by simpa [stableJumpMomentE] using hf) hp] at hx
  by_contra h
  simp [h] at hx

lemma stableMassKernel_atom_eq (η : Measure ℝ) {x : ℝ}
    (hf : stableJumpMomentE 1 η ≠ ⊤) (hp : 0 < stablePoissonTotal η) (hx : η {x} = 1) :
    stableMassKernel η {x} = ENNReal.ofReal (Real.exp x/stablePoissonTotal η) := by
  change ((η.withDensity (fun y => ENNReal.ofReal (Real.exp y)) univ)⁻¹ •
    η.withDensity (fun y => ENNReal.ofReal (Real.exp y))) {x} = _
  rw [Measure.smul_apply,smul_eq_mul,withDensity_apply _ (measurableSet_singleton x),lintegral_singleton,hx,mul_one,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have htotal : (∫⁻ y, ENNReal.ofReal (Real.exp y) ∂η) = ENNReal.ofReal (stablePoissonTotal η) := by
    exact (ENNReal.ofReal_toReal (by simpa [stableJumpMomentE] using hf)).symm
  rw [htotal,ENNReal.ofReal_div_of_pos hp,div_eq_mul_inv,mul_comm]

lemma stableMassAtom_measurable :
    Measurable (fun p : Measure ℝ × ℝ => stableMassKernel p.1 {p.2}) := by
  let κ : Kernel (Measure ℝ × ℝ) ℝ := stableMassKernel.comap (Prod.fst : Measure ℝ × ℝ → Measure ℝ) measurable_fst
  have hm : Measurable (fun p : (Measure ℝ × ℝ) × ℝ => if p.2 = p.1.2 then (1:ℝ≥0∞) else 0) :=
    measurable_const.ite (measurableSet_eq_fun measurable_snd measurable_fst.snd) measurable_const
  have hh := hm.lintegral_kernel_prod_right' (κ := κ)
  convert hh using 1
  funext p
  change _ = ∫⁻ y, if y = p.2 then (1:ℝ≥0∞) else 0 ∂stableMassKernel p.1
  rw [show (fun y : ℝ => if y = p.2 then (1:ℝ≥0∞) else 0) =
    ({p.2}:Set ℝ).indicator (fun _ => (1:ℝ≥0∞)) by rfl,
    lintegral_indicator (measurableSet_singleton _),lintegral_one,Measure.restrict_apply_univ]

lemma stableMassAtom_measurable_comp {A : Type*} [MeasurableSpace A]
    {f : A → Measure ℝ} {g : A → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => stableMassKernel (f a) {g a}) := by
  exact Measurable.comp (g := (fun p : Measure ℝ × ℝ => stableMassKernel p.1 {p.2}))
    (f := (fun a => (f a,g a))) stableMassAtom_measurable (hf.prodMk hg)

def stableBlockProbability : List ℕ → {m : ℕ} → Measure ℝ → (Fin m → ℝ) → ℝ≥0∞
  | [], _, _, _ => 1
  | n::ns, _, η, z => ∫⁻ x, if ∃ i, z i = x then 0 else
      (stableMassKernel η {x})^(n-1)*stableBlockProbability ns η (Fin.cons x z) ∂stableMassKernel η

lemma stableBlockProbability_measurable (ns : List ℕ) (m : ℕ) :
    Measurable (fun p : Measure ℝ × (Fin m → ℝ) => stableBlockProbability ns p.1 p.2) := by
  induction ns generalizing m with
  | nil => exact measurable_const
  | cons n ns ih =>
    let κ : Kernel (Measure ℝ × (Fin m → ℝ)) ℝ := stableMassKernel.comap (Prod.fst : Measure ℝ × (Fin m → ℝ) → Measure ℝ) measurable_fst
    have hD : Measurable (fun p : (Measure ℝ × (Fin m → ℝ)) × ℝ =>
        stableBlockProbability ns p.1.1 (Fin.cons p.2 p.1.2)) := by
      exact (ih (m+1)).comp (measurable_fst.fst.prodMk
        (measurable_fin_cons measurable_snd measurable_fst.snd))
    have ha : Measurable (fun p : (Measure ℝ × (Fin m → ℝ)) × ℝ =>
        stableMassKernel p.1.1 {p.2}) :=
      stableMassAtom_measurable_comp (f := fun p : (Measure ℝ × (Fin m → ℝ)) × ℝ => p.1.1)
        (g := fun p => p.2) measurable_fst.fst measurable_snd
    have hset : MeasurableSet {p : (Measure ℝ × (Fin m → ℝ)) × ℝ | ∃ i, p.1.2 i = p.2} := by
      exact cascadeMeasurableSet_exists fun i => measurableSet_eq_fun (by fun_prop) measurable_snd
    exact (measurable_const.ite hset ((ha.pow_const _).mul hD)).lintegral_kernel_prod_right' (κ := κ)

lemma stableBlockProbability_moment (ns : List ℕ) (hn : ∀ n ∈ ns, 1 ≤ n) (η : Measure ℝ)
    (hf : stableJumpMomentE 1 η ≠ ⊤) (hp : 0 < stablePoissonTotal η)
    (hs : ∀ᵐ x ∂η, η {x} = 1) {m : ℕ} (z : Fin m → ℝ) :
    stableBlockProbability ns η z = stableDistinctMoment (ns.map (fun n : ℕ => (n:ℝ))) η z*
      ((ENNReal.ofReal (stablePoissonTotal η))⁻¹)^ns.sum := by
  induction ns generalizing m with
  | nil => simp [stableBlockProbability,stableDistinctMoment]
  | cons n ns ih =>
    have hn0 : 1 ≤ n := hn n (by simp)
    have hn' : n-1+1 = n := Nat.sub_add_cancel hn0
    have hns : ∀ k ∈ ns, 1 ≤ k := fun k hk => hn k (by simp [hk])
    have hm : Measurable (fun x => if ∃ i, z i = x then (0:ℝ≥0∞) else
        (stableMassKernel η {x})^(n-1)*stableBlockProbability ns η (Fin.cons x z)) := by
      exact measurable_const.ite (cascadeMeasurableSet_exists fun i =>
        measurableSet_eq_fun measurable_const measurable_id)
        (((stableMassAtom_measurable.comp (measurable_const.prodMk measurable_id)).pow_const _).mul
          ((stableBlockProbability_measurable ns (m+1)).comp
            (measurable_const.prodMk (measurable_fin_cons measurable_id measurable_const))))
    have htotal : (η.withDensity (fun x => ENNReal.ofReal (Real.exp x))) univ =
        ENNReal.ofReal (stablePoissonTotal η) := by
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact (ENNReal.ofReal_toReal (by simpa [stableJumpMomentE] using hf)).symm
    unfold stableBlockProbability
    change (∫⁻ x, (if ∃ i, z i = x then 0 else (stableMassKernel η {x})^(n-1)*
      stableBlockProbability ns η (Fin.cons x z)) ∂normalizedMeasure
        (η.withDensity (fun x => ENNReal.ofReal (Real.exp x)))) = _
    rw [normalizedMeasure,lintegral_smul_measure,htotal,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
    simp only [smul_eq_mul,Pi.mul_apply]
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp))]
    have hpoint : (fun x => (ENNReal.ofReal (stablePoissonTotal η))⁻¹ *
        (ENNReal.ofReal (Real.exp x)*(if ∃ i, z i = x then 0 else
          (stableMassKernel η {x})^(n-1)*stableBlockProbability ns η (Fin.cons x z)))) =ᵐ[η]
        (fun x => (if ∃ i, z i = x then 0 else ENNReal.ofReal (Real.exp ((n:ℝ)*x))*
          stableDistinctMoment (ns.map (fun n : ℕ => (n:ℝ))) η (Fin.cons x z))*
          ((ENNReal.ofReal (stablePoissonTotal η))⁻¹)^(n+ns.sum)) := by
      filter_upwards [hs] with x hx
      split_ifs
      · simp
      · rw [stableMassKernel_atom_eq η hf hp hx,ENNReal.ofReal_div_of_pos hp,
          ih hns (Fin.cons x z),div_eq_mul_inv,mul_pow,Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le,
          pow_add,← hn',pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
    rw [lintegral_congr_ae hpoint,lintegral_mul_const' _ _ (ENNReal.pow_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp)))]
    simp only [List.map_cons,List.sum_cons]
    rw [stableDistinctMoment,stableCountKernel_eq η hf hp]

lemma stableTotalBiasedLaw_absolutelyContinuous (a b : ℝ) :
    stableTotalBiasedLaw a b ≪ poissonRandomMeasureLaw (stableLogIntensity b) := by
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

lemma stableBlockProbability_ordered (ns : List ℕ) (hn : ∀ n ∈ ns, 1 ≤ n) (η : Measure ℝ)
    (hf : stableJumpMomentE 1 η ≠ ⊤) (hp : 0 < stablePoissonTotal η)
    (hs : ∀ᵐ x ∂η, η {x} = 1) {m : ℕ} (z : Fin m → ℝ) :
    stableBlockProbability ns η z = stableOrderedDistinctMass (ns.map (fun n : ℕ => (n:ℝ))) η z := by
  rw [stableBlockProbability_moment ns hn η hf hp hs]
  unfold stableOrderedDistinctMass
  congr 1
  rw [Real.rpow_neg hp.le,ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hp _)]
  have hsum : (ns.map (fun n : ℕ => (n:ℝ))).sum = (ns.sum:ℝ) := by
    induction ns with
    | nil => simp
    | cons n ns ih => simp
  rw [hsum,Real.rpow_natCast,ENNReal.ofReal_pow hp.le,ENNReal.inv_pow]

lemma stableBlockProbability_eppf {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : a < b)
    (ns : List ℕ) (hne : ns ≠ []) (hn : ∀ n ∈ ns, 1 ≤ n) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, stableBlockProbability ns η z ∂stableTotalBiasedLaw a b) =
      ENNReal.ofReal (Real.Gamma (1-a)/Real.Gamma ((ns.map (fun n : ℕ => (n:ℝ))).sum-a)*
        (∏ ℓ ∈ Finset.range (ns.length-1), (((ℓ:ℝ)+1)*b-a))*
        (ns.map (fun n : ℕ => Real.Gamma ((n:ℝ)-b)/Real.Gamma (1-b))).prod) := by
  have hr : ∀ r ∈ ns.map (fun n : ℕ => (n:ℝ)), b < r := by
    intro r hr
    obtain ⟨n,hnn,rfl⟩ := List.mem_map.mp hr
    exact hb1.trans_le (by exact_mod_cast hn n hnn)
  have he := stableOrderedDistinctMass_eppf hb hb1 ha (ns.map (fun n : ℕ => (n:ℝ)))
    (by simpa using hne) hr z
  have hae : (fun η => stableBlockProbability ns η z) =ᵐ[stableTotalBiasedLaw a b]
      (fun η => stableOrderedDistinctMass (ns.map (fun n : ℕ => (n:ℝ))) η z) := by
    apply (stableTotalBiasedLaw_absolutelyContinuous a b).ae_eq
    filter_upwards [stablePoisson_total_finite hb hb1,stablePoissonTotal_pos hb hb1,
      stablePoissonCount_simple hb hb1] with η hf hp hs
    exact stableBlockProbability_ordered ns hn η (by simpa [stableJumpMomentE] using hf) hp hs z
  rw [lintegral_congr_ae hae]
  simpa only [List.length_map,List.map_map,Function.comp_def] using he

variable {S : Type*} [MeasurableSpace S]

def markedStableTotalE (η : Measure (ℝ × S)) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (Real.exp p.1) ∂η

@[fun_prop] lemma markedStableTotalE_measurable : Measurable (markedStableTotalE (S := S)) :=
  Measure.measurable_lintegral (by fun_prop)

def markedStableTotal (η : Measure (ℝ × S)) : ℝ := (markedStableTotalE η).toReal

@[fun_prop] lemma markedStableTotal_measurable : Measurable (markedStableTotal (S := S)) :=
  markedStableTotalE_measurable.ennreal_toReal

lemma markedStableTotalE_projection (η : Measure (ℝ × S)) :
    markedStableTotalE η = stableJumpMomentE 1 (η.map Prod.fst) := by
  simp only [markedStableTotalE,stableJumpMomentE,one_mul]
  rw [lintegral_map (by fun_prop) measurable_fst]

lemma markedStableTotal_projection (η : Measure (ℝ × S)) :
    markedStableTotal η = stablePoissonTotal (η.map Prod.fst) := by
  simp only [markedStableTotal,markedStableTotalE_projection,stableJumpMomentE,one_mul,stablePoissonTotal]

def markedStableMassKernel : Kernel (Measure (ℝ × S)) (ℝ × S) where
  toFun η := normalizedMeasure (η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)))
  measurable' := normalizedMeasure_measurable.comp (measurable_measure_withDensity_fixed (by fun_prop))

instance markedStableMassKernel_finite : IsFiniteKernel (markedStableMassKernel (S := S)) := by
  refine ⟨1, by simp, ?_⟩
  intro η
  change (η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)) univ)⁻¹ *
    (η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)) univ) ≤ 1
  exact ENNReal.inv_mul_le_one _

def markedStableCountKernel : Kernel (Measure (ℝ × S)) (ℝ × S) :=
  markedStableMassKernel.withDensity (fun η p => ENNReal.ofReal (markedStableTotal η*Real.exp (-p.1)))

instance markedStableCountKernel_sfinite : IsSFiniteKernel (markedStableCountKernel (S := S)) :=
  Kernel.IsSFiniteKernel.withDensity _ (fun _ _ => ENNReal.ofReal_ne_top)

lemma markedStableCountKernel_eq (η : Measure (ℝ × S))
    (hf : markedStableTotalE η ≠ ⊤) (hp : 0 < markedStableTotal η) :
    markedStableCountKernel η = η := by
  rw [markedStableCountKernel,Kernel.withDensity_apply _ (by fun_prop : Measurable
    (Function.uncurry (fun (η : Measure (ℝ × S)) (p : ℝ × S) => ENNReal.ofReal (markedStableTotal η*Real.exp (-p.1)))))]
  change (((η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)) univ)⁻¹) •
    η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1))).withDensity
      (fun p => ENNReal.ofReal (markedStableTotal η*Real.exp (-p.1))) = η
  have hmass : η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)) univ =
      ENNReal.ofReal (markedStableTotal η) := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (ENNReal.ofReal_toReal hf).symm
  rw [hmass,withDensity_smul_measure,← withDensity_mul _ (by fun_prop) (by fun_prop)]
  have hd : (fun p : ℝ × S => ENNReal.ofReal (Real.exp p.1)*
      ENNReal.ofReal (markedStableTotal η*Real.exp (-p.1))) =
      (fun _ : ℝ × S => ENNReal.ofReal (markedStableTotal η)) := by
    funext p
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [Real.exp_neg]
    field_simp
  change (ENNReal.ofReal (markedStableTotal η))⁻¹ • η.withDensity
    (fun p => ENNReal.ofReal (Real.exp p.1)*ENNReal.ofReal (markedStableTotal η*Real.exp (-p.1))) = η
  rw [hd,withDensity_const,smul_smul,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,one_smul]

lemma markedStableTotalE_add_dirac (p : ℝ × S) (η : Measure (ℝ × S)) :
    markedStableTotalE (Measure.dirac p+η) = ENNReal.ofReal (Real.exp p.1)+markedStableTotalE η := by
  simp only [markedStableTotalE,lintegral_add_measure]
  rw [lintegral_dirac' _ (by fun_prop)]

lemma markedStableTotal_add_dirac (p : ℝ × S) (η : Measure (ℝ × S))
    (hf : markedStableTotalE η ≠ ⊤) :
    markedStableTotal (Measure.dirac p+η) = Real.exp p.1+markedStableTotal η := by
  rw [markedStableTotal,markedStableTotalE_add_dirac,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hf,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

lemma markedStableCountKernel_add_dirac (η : Measure (ℝ × S)) (p : ℝ × S)
    (hf : markedStableTotalE η ≠ ⊤) (hp : 0 < markedStableTotal η) :
    markedStableCountKernel (Measure.dirac p+η) = Measure.dirac p+η := by
  apply markedStableCountKernel_eq
  · rw [markedStableTotalE_add_dirac]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hf⟩
  · rw [markedStableTotal_add_dirac p η hf]; linarith [Real.exp_pos p.1]

variable [Nonempty S]
lemma markedStable_project_law (ν : Measure S) [IsProbabilityMeasure ν] (b : ℝ) :
    (poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)).map (Measure.map Prod.fst) =
      poissonRandomMeasureLaw (stableLogIntensity b) := by
  rw [poissonRandomMeasureLaw_map _ measurable_fst]
  simp only [Measure.map_fst_prod,measure_univ,one_smul]

lemma markedStable_regular (ν : Measure S) [IsProbabilityMeasure ν] {b : ℝ}
    (hb : 0 < b) (hb1 : b < 1) :
    ∀ᵐ η ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν),
      markedStableTotalE η ≠ ⊤ ∧ 0 < markedStableTotal η := by
  have hpres : MeasurePreserving (Measure.map (Prod.fst : ℝ × S → ℝ))
      (poissonRandomMeasureLaw ((stableLogIntensity b).prod ν))
      (poissonRandomMeasureLaw (stableLogIntensity b)) :=
    ⟨Measure.measurable_map _ measurable_fst,markedStable_project_law ν b⟩
  have he := hpres.quasiMeasurePreserving.ae ((stablePoisson_total_finite hb hb1).and (stablePoissonTotal_pos hb hb1))
  simpa only [markedStableTotalE_projection,markedStableTotal_projection,stableJumpMomentE,one_mul] using he

lemma markedStable_laplace (ν : Measure S) [IsProbabilityMeasure ν] {b t : ℝ}
    (hb : 0 < b) (hb1 : b < 1) (ht : 0 < t) :
    (∫⁻ η, ENNReal.ofReal (Real.exp (-t*markedStableTotal η))
      ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) =
      ENNReal.ofReal (Real.exp (-Real.Gamma (1-b)*t^b)) := by
  have he := stablePoissonTotal_laplace_lintegral hb hb1 ht
  rw [← markedStable_project_law ν b] at he
  rw [lintegral_map (by fun_prop) (Measure.measurable_map _ measurable_fst)] at he
  simpa only [markedStableTotal_projection] using he

def markedDistinctMoment : List (ℝ × (S → ℝ≥0∞)) → {m : ℕ} → Measure (ℝ × S) → (Fin m → ℝ) → ℝ≥0∞
  | [], _, _, _ => 1
  | rf::rs, _, η, z => ∫⁻ p, if ∃ i, z i = p.1 then 0 else
      ENNReal.ofReal (Real.exp (rf.1*p.1))*rf.2 p.2*
        markedDistinctMoment rs η (Fin.cons p.1 z) ∂markedStableCountKernel η

omit [Nonempty S] in
lemma markedDistinctMoment_measurable (rs : List (ℝ × (S → ℝ≥0∞)))
    (hr : ∀ rf ∈ rs, Measurable rf.2) (m : ℕ) :
    Measurable (fun p : Measure (ℝ × S) × (Fin m → ℝ) => markedDistinctMoment rs p.1 p.2) := by
  induction rs generalizing m with
  | nil => exact measurable_const
  | cons rf rs ih =>
    let κ : Kernel (Measure (ℝ × S) × (Fin m → ℝ)) (ℝ × S) := markedStableCountKernel.comap
      (Prod.fst : Measure (ℝ × S) × (Fin m → ℝ) → Measure (ℝ × S)) measurable_fst
    have hD : Measurable (fun p : (Measure (ℝ × S) × (Fin m → ℝ)) × (ℝ × S) =>
        markedDistinctMoment rs p.1.1 (Fin.cons p.2.1 p.1.2)) := by
      exact (ih (fun r hr' => hr r (List.mem_cons_of_mem rf hr')) (m+1)).comp
        (measurable_fst.fst.prodMk (measurable_fin_cons measurable_snd.fst measurable_fst.snd))
    have hset : MeasurableSet {p : (Measure (ℝ × S) × (Fin m → ℝ)) × (ℝ × S) |
        ∃ i, p.1.2 i = p.2.1} := by
      exact cascadeMeasurableSet_exists fun i => measurableSet_eq_fun (by fun_prop) measurable_snd.fst
    exact (measurable_const.ite hset (((by fun_prop : Measurable (fun p :
      (Measure (ℝ × S) × (Fin m → ℝ)) × (ℝ × S) => ENNReal.ofReal (Real.exp (rf.1*p.2.1)))).mul
      ((hr rf (by simp)).comp measurable_snd.snd)).mul hD)).lintegral_kernel_prod_right' (κ := κ)

end SphericalPerceptronFreeEnergy

end

end OAI

end

-- OAI/Probability/Perceptron/Variational/MarkedTotalBiasedLaw.lean
section

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial
open scoped ContDiff
attribute [fun_prop] stablePoissonTotal_measurable
variable {S : Type*} [MeasurableSpace S]
variable [Nonempty S]
omit [Nonempty S] in
lemma markedDistinctMoment_add_dirac (rs : List (ℝ × (S → ℝ≥0∞)))
    (hr : ∀ rf ∈ rs, Measurable rf.2) (η : Measure (ℝ × S)) (p : ℝ × S)
    (hf : markedStableTotalE η ≠ ⊤) (hp : 0 < markedStableTotal η)
    {m : ℕ} (z : Fin m → ℝ) (hz : ∃ i, z i = p.1) :
    markedDistinctMoment rs (Measure.dirac p+η) z = markedDistinctMoment rs η z := by
  induction rs generalizing m with
  | nil => rfl
  | cons rf rs ih =>
    have ht : ∀ r ∈ rs, Measurable r.2 := fun r hr' => hr r (List.mem_cons_of_mem rf hr')
    have hm : Measurable (fun q : ℝ × S => if ∃ i, z i = q.1 then (0:ℝ≥0∞) else
        ENNReal.ofReal (Real.exp (rf.1*q.1))*rf.2 q.2*
          markedDistinctMoment rs (Measure.dirac p+η) (Fin.cons q.1 z)) := by
      have hF : Measurable (fun q : ℝ × S => ENNReal.ofReal (Real.exp (rf.1*q.1))*rf.2 q.2) :=
        (by fun_prop : Measurable (fun q : ℝ × S => ENNReal.ofReal (Real.exp (rf.1*q.1)))).mul
          ((hr rf (by simp)).comp measurable_snd)
      exact measurable_const.ite (cascadeMeasurableSet_exists fun i =>
        measurableSet_eq_fun measurable_const measurable_fst)
        (hF.mul ((markedDistinctMoment_measurable rs ht (m+1)).comp
            (measurable_const.prodMk (measurable_fin_cons measurable_fst measurable_const))))
    rw [markedDistinctMoment,markedStableCountKernel_add_dirac η p hf hp,
      lintegral_add_measure,lintegral_dirac' _ hm,ite_eq_left hz,zero_add,
      markedDistinctMoment,markedStableCountKernel_eq η hf hp]
    apply lintegral_congr
    intro q
    split_ifs
    · rfl
    · rw [ih ht (Fin.cons q.1 z) (by obtain ⟨i,hi⟩ := hz; exact ⟨i.succ,hi⟩)]

lemma markedDistinctMoment_palm_laplace (ν : Measure S) [IsProbabilityMeasure ν]
    {b t : ℝ} (hb : 0 < b) (hb1 : b < 1) (ht : 0 < t)
    (rs : List (ℝ × (S → ℝ≥0∞))) (hr : ∀ rf ∈ rs, b < rf.1)
    (hm : ∀ rf ∈ rs, Measurable rf.2) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, markedDistinctMoment rs η z*ENNReal.ofReal (Real.exp (-t*markedStableTotal η))
      ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) =
      ((rs.map (fun rf => ENNReal.ofReal (b*t^(b-rf.1)*Real.Gamma (rf.1-b))*(∫⁻ c, rf.2 c ∂ν))).prod)*
        ENNReal.ofReal (Real.exp (-Real.Gamma (1-b)*t^b)) := by
  induction rs generalizing m with
  | nil => simpa [markedDistinctMoment] using markedStable_laplace ν hb hb1 ht
  | cons rf rs ih =>
    have hmt : ∀ r ∈ rs, Measurable r.2 := fun r hr' => hm r (List.mem_cons_of_mem rf hr')
    let P := poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)
    let L := ENNReal.ofReal (Real.exp (-Real.Gamma (1-b)*t^b))
    let C := (rs.map (fun r => ENNReal.ofReal (b*t^(b-r.1)*Real.Gamma (r.1-b))*(∫⁻ c, r.2 c ∂ν))).prod
    let H : Measure (ℝ × S) × (ℝ × S) → ℝ≥0∞ := fun p => if ∃ i, z i = p.2.1 then 0 else
      ENNReal.ofReal (Real.exp (rf.1*p.2.1))*rf.2 p.2.2*
        markedDistinctMoment rs p.1 (Fin.cons p.2.1 z)*
        ENNReal.ofReal (Real.exp (-t*markedStableTotal p.1))
    have hH : Measurable H := by
      have hD : Measurable (fun p : Measure (ℝ × S) × (ℝ × S) =>
          markedDistinctMoment rs p.1 (Fin.cons p.2.1 z)) :=
        (markedDistinctMoment_measurable rs hmt (m+1)).comp (measurable_fst.prodMk
          (measurable_fin_cons measurable_snd.fst measurable_const))
      have hF : Measurable (fun p : Measure (ℝ × S) × (ℝ × S) =>
          ENNReal.ofReal (Real.exp (rf.1*p.2.1))*rf.2 p.2.2) :=
        (by fun_prop : Measurable (fun p : Measure (ℝ × S) × (ℝ × S) => ENNReal.ofReal (Real.exp (rf.1*p.2.1)))).mul
          ((hm rf (by simp)).comp measurable_snd.snd)
      exact measurable_const.ite (cascadeMeasurableSet_exists fun i =>
        measurableSet_eq_fun measurable_const measurable_snd.fst) ((hF.mul hD).mul (by fun_prop))
    have hstart : (∫⁻ η, markedDistinctMoment (rf::rs) η z*
        ENNReal.ofReal (Real.exp (-t*markedStableTotal η)) ∂P) =
        ∫⁻ η, ∫⁻ p, H (η,p) ∂η ∂P := by
      apply lintegral_congr_ae
      filter_upwards [markedStable_regular ν hb hb1] with η hη
      rw [markedDistinctMoment,markedStableCountKernel_eq η hη.1 hη.2,
        ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro p
      dsimp [H]
      split_ifs <;> simp
    have hinner (p : ℝ × S) : (∫⁻ η, H (Measure.dirac p+η,p) ∂P) =
        (if ∃ i, z i = p.1 then 0 else ENNReal.ofReal (Real.exp (rf.1*p.1)*Real.exp (-t*Real.exp p.1))*rf.2 p.2)*(C*L) := by
      by_cases hx : ∃ i, z i = p.1
      · simp [H,hx]
      have he : (fun η => H (Measure.dirac p+η,p)) =ᵐ[P]
          (fun η => (ENNReal.ofReal (Real.exp (rf.1*p.1)*Real.exp (-t*Real.exp p.1))*rf.2 p.2)*
            (markedDistinctMoment rs η (Fin.cons p.1 z)*ENNReal.ofReal (Real.exp (-t*markedStableTotal η)))) := by
        filter_upwards [markedStable_regular ν hb hb1] with η hη
        dsimp [H]
        rw [ite_eq_right hx,markedDistinctMoment_add_dirac rs hmt η p hη.1 hη.2
          (Fin.cons p.1 z) ⟨0,rfl⟩,markedStableTotal_add_dirac p η hη.1,mul_add,Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
      have hM : Measurable (fun η => markedDistinctMoment rs η (Fin.cons p.1 z)*
          ENNReal.ofReal (Real.exp (-t*markedStableTotal η))) :=
        ((markedDistinctMoment_measurable rs hmt (m+1)).comp (measurable_id.prodMk measurable_const)).mul (by fun_prop)
      rw [lintegral_congr_ae he,lintegral_const_mul _ hM,
        ih (fun r hr' => hr r (List.mem_cons_of_mem rf hr')) hmt (Fin.cons p.1 z),ite_eq_right hx]
    rw [hstart,poissonRandomMeasureLaw_mecke _ hH]
    change (∫⁻ p, ∫⁻ η, H (Measure.dirac p+η,p) ∂P ∂(stableLogIntensity b).prod ν) = _
    simp_rw [hinner]
    rw [lintegral_mul_const]
    · have hx : ∀ᵐ x ∂stableLogIntensity b, ¬ ∃ i, z i = x := by
        filter_upwards [ae_all_iff.mpr (fun i : Fin m => (stableLogIntensity b).ae_ne (z i))] with x hx
        exact fun h => by obtain ⟨i,hi⟩ := h; exact hx i hi.symm
      have hp : ∀ᵐ p ∂(stableLogIntensity b).prod ν, ¬ ∃ i, z i = p.1 :=
        (measurePreserving_fst (μ := stableLogIntensity b) (ν := ν)).quasiMeasurePreserving.ae hx
      rw [lintegral_congr_ae (hp.mono fun p hp => ite_eq_right hp),lintegral_prod_mul (f := fun x : ℝ => ENNReal.ofReal (Real.exp (rf.1*x)*Real.exp (-t*Real.exp x)))
          (g := rf.2) (by fun_prop) (hm rf (by simp)).aemeasurable,
        stableLogIntensity_laplace_moment hb.le (hr rf (by simp)) ht]
      simp only [List.map_cons,List.prod_cons]
      dsimp [C,L]
      ring
    · exact measurable_const.ite (cascadeMeasurableSet_exists fun i =>
        measurableSet_eq_fun measurable_const measurable_fst)
        ((by fun_prop : Measurable (fun p : ℝ × S => ENNReal.ofReal (Real.exp (rf.1*p.1)*Real.exp (-t*Real.exp p.1)))).mul ((hm rf (by simp)).comp measurable_snd))

lemma markedDistinctMoment_laplace_factor (ν : Measure S) [IsProbabilityMeasure ν]
    {b t : ℝ} (hb : 0 < b) (hb1 : b < 1) (ht : 0 < t)
    (rs : List (ℝ × (S → ℝ≥0∞))) (hr : ∀ rf ∈ rs, b < rf.1)
    (hm : ∀ rf ∈ rs, Measurable rf.2) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, markedDistinctMoment rs η z*ENNReal.ofReal (Real.exp (-t*markedStableTotal η))
      ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) =
      (rs.map (fun rf => ∫⁻ c, rf.2 c ∂ν)).prod*
        (∫⁻ η, stableDistinctMoment (rs.map Prod.fst) η z*ENNReal.ofReal (Real.exp (-t*stablePoissonTotal η))
          ∂poissonRandomMeasureLaw (stableLogIntensity b)) := by
  rw [markedDistinctMoment_palm_laplace ν hb hb1 ht rs hr hm,
    stableDistinctMoment_palm_laplace hb hb1 ht (rs.map Prod.fst)
      (by intro r hr'; obtain ⟨rf,hmem,rfl⟩ := List.mem_map.mp hr'; exact hr rf hmem)]
  simp only [List.prod_map_mul,List.map_map,Function.comp_def]
  ring

omit [Nonempty S] in
lemma mellin_weighted_identity (μ : Measure S) [SFinite μ] {D : S → ℝ≥0∞} {T : S → ℝ}
    (hD : Measurable D) (hT : Measurable T) (hpos : ∀ᵐ x ∂μ, 0 < T x) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, D x*ENNReal.ofReal (T x^(-q)) ∂μ)*ENNReal.ofReal (Real.Gamma q) =
      ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t^(q-1))*
        (∫⁻ x, D x*ENNReal.ofReal (Real.exp (-t*T x)) ∂μ) := by
  have hm : Measurable (fun p : S × ℝ => D p.1*ENNReal.ofReal (p.2^(q-1)*Real.exp (-p.2*T p.1))) :=
    (hD.comp measurable_fst).mul (by fun_prop)
  calc
    _ = ∫⁻ x, D x*ENNReal.ofReal (T x^(-q))*ENNReal.ofReal (Real.Gamma q) ∂μ :=
      (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ x, (∫⁻ t : ℝ in Ioi 0, D x*ENNReal.ofReal (t^(q-1)*Real.exp (-t*T x))) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hpos] with x hx
      rw [lintegral_const_mul _ (by fun_prop),gamma_lintegral_positive_scale hq hx,
        ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),mul_assoc]
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ x, D x*ENNReal.ofReal (t^(q-1)*Real.exp (-t*T x)) ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),show ∀ x,
        D x*(ENNReal.ofReal (t^(q-1))*ENNReal.ofReal (Real.exp (-t*T x))) =
        ENNReal.ofReal (t^(q-1))*(D x*ENNReal.ofReal (Real.exp (-t*T x))) from fun x => by ring]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma markedDistinctMoment_mellin_factor (ν : Measure S) [IsProbabilityMeasure ν]
    {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : a < b)
    (rs : List (ℝ × (S → ℝ≥0∞))) (hne : rs ≠ []) (hr : ∀ rf ∈ rs, b < rf.1)
    (hm : ∀ rf ∈ rs, Measurable rf.2) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, markedDistinctMoment rs η z*ENNReal.ofReal (markedStableTotal η^(a-(rs.map Prod.fst).sum))
      ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) =
      (rs.map (fun rf => ∫⁻ c, rf.2 c ∂ν)).prod*
        (∫⁻ η, stableDistinctMoment (rs.map Prod.fst) η z*ENNReal.ofReal (stablePoissonTotal η^(a-(rs.map Prod.fst).sum))
          ∂poissonRandomMeasureLaw (stableLogIntensity b)) := by
  let q := (rs.map Prod.fst).sum-a
  have hrr : ∀ r ∈ rs.map Prod.fst, b < r := by
    intro r hr'; obtain ⟨rf,hmem,rfl⟩ := List.mem_map.mp hr'; exact hr rf hmem
  have hj : (1:ℝ) ≤ rs.length := by
    have hj : 1 ≤ rs.length := by cases rs <;> simp_all
    exact_mod_cast hj
  have hq : 0 < q := by
    have hs := list_length_mul_le_sum (fun r hr' => (hrr r hr').le)
    simp only [List.length_map] at hs
    dsimp [q]; nlinarith
  have hG0 : ENNReal.ofReal (Real.Gamma q) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.Gamma_pos_of_pos hq)
  have hDm : Measurable (fun η => markedDistinctMoment rs η z) :=
    (markedDistinctMoment_measurable rs hm m).comp (measurable_id.prodMk measurable_const)
  have hDu : Measurable (fun η => stableDistinctMoment (rs.map Prod.fst) η z) :=
    (stableDistinctMoment_measurable (rs.map Prod.fst) m).comp (measurable_id.prodMk measurable_const)
  have h1 := mellin_weighted_identity _ hDm markedStableTotal_measurable
    ((markedStable_regular ν hb hb1).mono fun _ h => h.2) hq
  have h2 := mellin_weighted_identity _ hDu stablePoissonTotal_measurable (stablePoissonTotal_pos hb hb1) hq
  have hneg : -q = a-(rs.map Prod.fst).sum := by dsimp [q]; ring
  rw [hneg] at h1 h2
  apply (ENNReal.mul_left_inj hG0 ENNReal.ofReal_ne_top).mp
  rw [h1,mul_assoc,h2]
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t^(q-1))*
      (∫⁻ η, stableDistinctMoment (rs.map Prod.fst) η z*ENNReal.ofReal (Real.exp (-t*stablePoissonTotal η))
        ∂poissonRandomMeasureLaw (stableLogIntensity b))) := by
    apply (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (t^(q-1)))).mul
    have hM : Measurable (fun p : ℝ × Measure ℝ => stableDistinctMoment (rs.map Prod.fst) p.2 z*
        ENNReal.ofReal (Real.exp (-p.1*stablePoissonTotal p.2))) := (hDu.comp measurable_snd).mul (by fun_prop)
    exact hM.lintegral_prod_right
  rw [← lintegral_const_mul _ hmeas]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [markedDistinctMoment_laplace_factor ν hb hb1 ht rs hr hm]
  ring

def markedTotalBiasedLaw (ν : Measure S) [IsProbabilityMeasure ν] (a b : ℝ) : Measure (Measure (ℝ × S)) :=
  normalizedMeasure ((poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)).withDensity
    (fun η => ENNReal.ofReal (markedStableTotal η^a)))

lemma markedStableTotal_momentE (ν : Measure S) [IsProbabilityMeasure ν] (a b : ℝ) :
    (∫⁻ η, ENNReal.ofReal (markedStableTotal η^a) ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) =
      ∫⁻ η, ENNReal.ofReal (stablePoissonTotal η^a) ∂poissonRandomMeasureLaw (stableLogIntensity b) := by
  rw [← markedStable_project_law ν b,
    lintegral_map (by fun_prop) (Measure.measurable_map _ measurable_fst)]
  simp only [markedStableTotal_projection]

lemma markedTotalBiasedLaw_probability (ν : Measure S) [IsProbabilityMeasure ν]
    {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : a < b) :
    IsProbabilityMeasure (markedTotalBiasedLaw ν a b) := by
  have hmass : ((poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)).withDensity
      (fun η => ENNReal.ofReal (markedStableTotal η^a))) univ =
        ((poissonRandomMeasureLaw (stableLogIntensity b)).withDensity
          (fun η => ENNReal.ofReal (stablePoissonTotal η^a))) univ := by
    simp only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact markedStableTotal_momentE ν a b
  have hp : 0 < Real.Gamma (1-a/b)*(Real.Gamma (1-b))^(a/b)/Real.Gamma (1-a) := by
    apply div_pos (mul_pos (Real.Gamma_pos_of_pos ?_) (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by linarith)) _))
      (Real.Gamma_pos_of_pos (by linarith))
    have := (div_lt_one hb).mpr ha
    linarith
  apply normalizedMeasure_probability
  · rw [hmass,stableTotalBias_mass hb hb1 ha]; exact ENNReal.ofReal_ne_zero_iff.mpr hp
  · rw [hmass,stableTotalBias_mass hb hb1 ha]; exact ENNReal.ofReal_ne_top

def markedOrderedDistinctMass (rs : List (ℝ × (S → ℝ≥0∞))) (η : Measure (ℝ × S)) {m : ℕ} (z : Fin m → ℝ) : ℝ≥0∞ :=
  markedDistinctMoment rs η z*ENNReal.ofReal (markedStableTotal η^(-(rs.map Prod.fst).sum))

omit [Nonempty S] in
lemma markedOrderedDistinctMass_measurable (rs : List (ℝ × (S → ℝ≥0∞)))
    (hm : ∀ rf ∈ rs, Measurable rf.2) {m : ℕ} (z : Fin m → ℝ) :
    Measurable (fun η => markedOrderedDistinctMass rs η z) :=
  ((markedDistinctMoment_measurable rs hm m).comp (measurable_id.prodMk measurable_const)).mul (by fun_prop)

lemma markedOrderedDistinctMass_biased (ν : Measure S) [IsProbabilityMeasure ν]
    {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (rs : List (ℝ × (S → ℝ≥0∞)))
    (hm : ∀ rf ∈ rs, Measurable rf.2) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, markedOrderedDistinctMass rs η z ∂markedTotalBiasedLaw ν a b) =
    (∫⁻ η, markedDistinctMoment rs η z*ENNReal.ofReal (markedStableTotal η^(a-(rs.map Prod.fst).sum))
      ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν))/
      (∫⁻ η, ENNReal.ofReal (markedStableTotal η^a)
        ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) := by
  unfold markedTotalBiasedLaw normalizedMeasure
  rw [lintegral_smul_measure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (markedOrderedDistinctMass_measurable rs hm z)]
  simp only [smul_eq_mul,Pi.mul_apply]
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [markedStable_regular ν hb hb1] with η hη
  unfold markedOrderedDistinctMass
  calc
    _ = markedDistinctMoment rs η z*(ENNReal.ofReal (markedStableTotal η^a)*
      ENNReal.ofReal (markedStableTotal η^(-(rs.map Prod.fst).sum))) := by ring
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hη.2.le _),← Real.rpow_add hη.2,sub_eq_add_neg]

lemma markedOrderedDistinctMass_eppf (ν : Measure S) [IsProbabilityMeasure ν]
    {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : a < b)
    (rs : List (ℝ × (S → ℝ≥0∞))) (hne : rs ≠ []) (hr : ∀ rf ∈ rs, b < rf.1)
    (hm : ∀ rf ∈ rs, Measurable rf.2) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, markedOrderedDistinctMass rs η z ∂markedTotalBiasedLaw ν a b) =
      (rs.map (fun rf => ∫⁻ c, rf.2 c ∂ν)).prod*
      ENNReal.ofReal (Real.Gamma (1-a)/Real.Gamma ((rs.map Prod.fst).sum-a)*
        (∏ ℓ ∈ Finset.range (rs.length-1), (((ℓ:ℝ)+1)*b-a))*
        (rs.map (fun rf => Real.Gamma (rf.1-b)/Real.Gamma (1-b))).prod) := by
  rw [markedOrderedDistinctMass_biased ν hb hb1 rs hm z,
    markedDistinctMoment_mellin_factor ν hb hb1 ha rs hne hr hm,
    markedStableTotal_momentE ν a b,mul_div_assoc,stableDistinctMoment_eppf hb hb1 ha (rs.map Prod.fst)
      (by simpa using hne) (by intro r hr'; obtain ⟨rf,hmem,rfl⟩ := List.mem_map.mp hr'; exact hr rf hmem)]
  simp only [List.length_map,List.map_map,Function.comp_def]

omit [Nonempty S] in
lemma normalizedMeasure_map {A : Type*} [MeasurableSpace A] (μ : Measure S)
    {f : S → A} (hf : Measurable f) :
    (normalizedMeasure μ).map f = normalizedMeasure (μ.map f) := by
  simp only [normalizedMeasure,Measure.map_smul _ hf.aemeasurable,
    Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ]

omit [Nonempty S] in
lemma markedStableMassKernel_projection (η : Measure (ℝ × S)) :
    (markedStableMassKernel η).map Prod.fst = stableMassKernel (η.map Prod.fst) := by
  change (normalizedMeasure (η.withDensity (fun p : ℝ × S => ENNReal.ofReal (Real.exp p.1)))).map Prod.fst =
    normalizedMeasure ((η.map Prod.fst).withDensity (fun x => ENNReal.ofReal (Real.exp x)))
  rw [normalizedMeasure_map _ measurable_fst,map_withDensity_comp η measurable_fst (by fun_prop)]
  rfl

def markedBlockProbability : List (ℕ × (S → ℝ≥0∞)) → {m : ℕ} → Measure (ℝ × S) → (Fin m → ℝ) → ℝ≥0∞
  | [], _, _, _ => 1
  | nf::ns, _, η, z => ∫⁻ p, if ∃ i, z i = p.1 then 0 else
      (stableMassKernel (η.map Prod.fst) {p.1})^(nf.1-1)*nf.2 p.2*
        markedBlockProbability ns η (Fin.cons p.1 z) ∂markedStableMassKernel η

omit [Nonempty S] in
lemma markedBlockProbability_measurable (ns : List (ℕ × (S → ℝ≥0∞)))
    (hm : ∀ nf ∈ ns, Measurable nf.2) (m : ℕ) :
    Measurable (fun p : Measure (ℝ × S) × (Fin m → ℝ) => markedBlockProbability ns p.1 p.2) := by
  induction ns generalizing m with
  | nil => exact measurable_const
  | cons nf ns ih =>
    let κ : Kernel (Measure (ℝ × S) × (Fin m → ℝ)) (ℝ × S) := markedStableMassKernel.comap
      (Prod.fst : Measure (ℝ × S) × (Fin m → ℝ) → Measure (ℝ × S)) measurable_fst
    have hD : Measurable (fun p : (Measure (ℝ × S) × (Fin m → ℝ)) × (ℝ × S) =>
        markedBlockProbability ns p.1.1 (Fin.cons p.2.1 p.1.2)) := by
      exact (ih (fun r hr' => hm r (List.mem_cons_of_mem nf hr')) (m+1)).comp
        (measurable_fst.fst.prodMk (measurable_fin_cons measurable_snd.fst measurable_fst.snd))
    have ha : Measurable (fun p : (Measure (ℝ × S) × (Fin m → ℝ)) × (ℝ × S) =>
        stableMassKernel (p.1.1.map Prod.fst) {p.2.1}) :=
      stableMassAtom_measurable_comp ((Measure.measurable_map _ measurable_fst).comp measurable_fst.fst) measurable_snd.fst
    have hset : MeasurableSet {p : (Measure (ℝ × S) × (Fin m → ℝ)) × (ℝ × S) | ∃ i, p.1.2 i = p.2.1} := by
      exact cascadeMeasurableSet_exists fun i => measurableSet_eq_fun (by fun_prop) measurable_snd.fst
    exact (measurable_const.ite hset (((ha.pow_const _).mul ((hm nf (by simp)).comp measurable_snd.snd)).mul hD)).lintegral_kernel_prod_right' (κ := κ)

omit [Nonempty S] in
lemma markedBlockProbability_moment (ns : List (ℕ × (S → ℝ≥0∞)))
    (hn : ∀ nf ∈ ns, 1 ≤ nf.1) (hm : ∀ nf ∈ ns, Measurable nf.2) (η : Measure (ℝ × S))
    (hf : markedStableTotalE η ≠ ⊤) (hp : 0 < markedStableTotal η)
    (hs : ∀ᵐ x ∂η.map Prod.fst, (η.map Prod.fst) {x} = 1) {m : ℕ} (z : Fin m → ℝ) :
    markedBlockProbability ns η z = markedDistinctMoment (ns.map (fun nf => ((nf.1:ℝ),nf.2))) η z*
      ((ENNReal.ofReal (markedStableTotal η))⁻¹)^(ns.map Prod.fst).sum := by
  induction ns generalizing m with
  | nil => simp [markedBlockProbability,markedDistinctMoment]
  | cons nf ns ih =>
    have hn0 : 1 ≤ nf.1 := hn nf (by simp)
    have hn' : nf.1-1+1 = nf.1 := Nat.sub_add_cancel hn0
    have hns : ∀ k ∈ ns, 1 ≤ k.1 := fun k hk => hn k (by simp [hk])
    have hmt : ∀ k ∈ ns, Measurable k.2 := fun k hk => hm k (by simp [hk])
    have ha : Measurable (fun p : ℝ × S => stableMassKernel (η.map Prod.fst) {p.1}) :=
      stableMassAtom_measurable_comp measurable_const measurable_fst
    have hmeas : Measurable (fun p : ℝ × S => if ∃ i, z i = p.1 then (0:ℝ≥0∞) else
        (stableMassKernel (η.map Prod.fst) {p.1})^(nf.1-1)*nf.2 p.2*
          markedBlockProbability ns η (Fin.cons p.1 z)) := by
      exact measurable_const.ite (cascadeMeasurableSet_exists fun i =>
        measurableSet_eq_fun measurable_const measurable_fst)
        (((ha.pow_const _).mul ((hm nf (by simp)).comp measurable_snd)).mul
          ((markedBlockProbability_measurable ns hmt (m+1)).comp
            (measurable_const.prodMk (measurable_fin_cons measurable_fst measurable_const))))
    have htotal : (η.withDensity (fun p : ℝ × S => ENNReal.ofReal (Real.exp p.1))) univ =
        ENNReal.ofReal (markedStableTotal η) := by
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact (ENNReal.ofReal_toReal hf).symm
    unfold markedBlockProbability
    change (∫⁻ p, (if ∃ i, z i = p.1 then 0 else (stableMassKernel (η.map Prod.fst) {p.1})^(nf.1-1)*nf.2 p.2*
      markedBlockProbability ns η (Fin.cons p.1 z)) ∂normalizedMeasure
        (η.withDensity (fun p => ENNReal.ofReal (Real.exp p.1)))) = _
    rw [normalizedMeasure,lintegral_smul_measure,htotal,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmeas]
    simp only [smul_eq_mul,Pi.mul_apply]
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp))]
    have hpoint : (fun p : ℝ × S => (ENNReal.ofReal (markedStableTotal η))⁻¹ *
        (ENNReal.ofReal (Real.exp p.1)*(if ∃ i, z i = p.1 then 0 else
          (stableMassKernel (η.map Prod.fst) {p.1})^(nf.1-1)*nf.2 p.2*markedBlockProbability ns η (Fin.cons p.1 z)))) =ᵐ[η]
        (fun p : ℝ × S => (if ∃ i, z i = p.1 then 0 else ENNReal.ofReal (Real.exp ((nf.1:ℝ)*p.1))*nf.2 p.2*
          markedDistinctMoment (ns.map (fun nf => ((nf.1:ℝ),nf.2))) η (Fin.cons p.1 z))*
          ((ENNReal.ofReal (markedStableTotal η))⁻¹)^(nf.1+(ns.map Prod.fst).sum)) := by
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hs] with p hx
      split_ifs
      · simp
      · rw [stableMassKernel_atom_eq (η.map Prod.fst) (by simpa [← markedStableTotalE_projection] using hf)
          (by simpa [← markedStableTotal_projection] using hp) hx,← markedStableTotal_projection,
          ENNReal.ofReal_div_of_pos hp,ih hns hmt (Fin.cons p.1 z),div_eq_mul_inv,mul_pow,
          Real.exp_nat_mul,ENNReal.ofReal_pow (Real.exp_pos _).le,pow_add,← hn',pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
    rw [lintegral_congr_ae hpoint,lintegral_mul_const' _ _ (ENNReal.pow_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hp)))]
    simp only [List.map_cons,List.sum_cons]
    rw [markedDistinctMoment,markedStableCountKernel_eq η hf hp]

omit [Nonempty S] in
lemma markedBlockProbability_ordered (ns : List (ℕ × (S → ℝ≥0∞)))
    (hn : ∀ nf ∈ ns, 1 ≤ nf.1) (hm : ∀ nf ∈ ns, Measurable nf.2) (η : Measure (ℝ × S))
    (hf : markedStableTotalE η ≠ ⊤) (hp : 0 < markedStableTotal η)
    (hs : ∀ᵐ x ∂η.map Prod.fst, (η.map Prod.fst) {x} = 1) {m : ℕ} (z : Fin m → ℝ) :
    markedBlockProbability ns η z = markedOrderedDistinctMass (ns.map (fun nf => ((nf.1:ℝ),nf.2))) η z := by
  rw [markedBlockProbability_moment ns hn hm η hf hp hs]
  unfold markedOrderedDistinctMass
  congr 1
  rw [Real.rpow_neg hp.le,ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hp _)]
  have hsum : ((ns.map (fun nf => ((nf.1:ℝ),nf.2))).map Prod.fst).sum = ((ns.map Prod.fst).sum:ℝ) := by
    simpa only [List.map_map,Function.comp_def] using
      (Nat.cast_list_sum (R := ℝ) (ns.map Prod.fst)).symm
  rw [hsum,Real.rpow_natCast,ENNReal.ofReal_pow hp.le,ENNReal.inv_pow]

lemma markedTotalBiasedLaw_absolutelyContinuous (ν : Measure S) [IsProbabilityMeasure ν] (a b : ℝ) :
    markedTotalBiasedLaw ν a b ≪ poissonRandomMeasureLaw ((stableLogIntensity b).prod ν) := by
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

lemma markedBlockProbability_factor (ν : Measure S) [IsProbabilityMeasure ν]
    {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : a < b)
    (ns : List (ℕ × (S → ℝ≥0∞))) (hne : ns ≠ []) (hn : ∀ nf ∈ ns, 1 ≤ nf.1)
    (hm : ∀ nf ∈ ns, Measurable nf.2) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, markedBlockProbability ns η z ∂markedTotalBiasedLaw ν a b) =
      (ns.map (fun nf => ∫⁻ c, nf.2 c ∂ν)).prod*
        (∫⁻ η, stableBlockProbability (ns.map Prod.fst) η z ∂stableTotalBiasedLaw a b) := by
  have hr : ∀ rf ∈ ns.map (fun nf => ((nf.1:ℝ),nf.2)), b < rf.1 := by
    intro rf hr
    obtain ⟨nf,hmem,rfl⟩ := List.mem_map.mp hr
    exact hb1.trans_le (by change (1:ℝ) ≤ (nf.1:ℝ); exact_mod_cast hn nf hmem)
  have hm' : ∀ rf ∈ ns.map (fun nf => ((nf.1:ℝ),nf.2)), Measurable rf.2 := by
    intro rf hr
    obtain ⟨nf,hmem,rfl⟩ := List.mem_map.mp hr
    exact hm nf hmem
  have he := markedOrderedDistinctMass_eppf ν hb hb1 ha (ns.map (fun nf => ((nf.1:ℝ),nf.2)))
    (by simpa using hne) hr hm' z
  have hpres : MeasurePreserving (Measure.map (Prod.fst : ℝ × S → ℝ))
      (poissonRandomMeasureLaw ((stableLogIntensity b).prod ν))
      (poissonRandomMeasureLaw (stableLogIntensity b)) :=
    ⟨Measure.measurable_map _ measurable_fst,markedStable_project_law ν b⟩
  have hs := hpres.quasiMeasurePreserving.ae (stablePoissonCount_simple hb hb1)
  have hae : (fun η => markedBlockProbability ns η z) =ᵐ[markedTotalBiasedLaw ν a b]
      (fun η => markedOrderedDistinctMass (ns.map (fun nf => ((nf.1:ℝ),nf.2))) η z) := by
    apply (markedTotalBiasedLaw_absolutelyContinuous ν a b).ae_eq
    filter_upwards [markedStable_regular ν hb hb1,hs] with η hf hs
    exact markedBlockProbability_ordered ns hn hm η hf.1 hf.2 hs z
  rw [lintegral_congr_ae hae,he,stableBlockProbability_eppf hb hb1 ha (ns.map Prod.fst)
    (by simpa using hne) (by intro n hn'; obtain ⟨nf,hmem,rfl⟩ := List.mem_map.mp hn'; exact hn nf hmem)]
  simp only [List.map_map,Function.comp_def,List.length_map]

omit [Nonempty S] in
lemma markedStableTotal_map_shift (η : Measure (ℝ × S)) {F : S → ℝ} (hF : Measurable F) :
    markedStableTotal (η.map (logMarkShift F)) = poissonWeightedTotal F η := by
  unfold markedStableTotal markedStableTotalE poissonWeightedTotal
  rw [lintegral_map (by fun_prop) (logMarkShift_measurable hF)]
  rfl

end SphericalPerceptronFreeEnergy

end

end OAI

end

-- OAI/Probability/Perceptron/Cascade/WeightedTotalBiasedLaw.lean
section

namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial
open scoped ContDiff
attribute [fun_prop] stablePoissonTotal_measurable
section MarkedStable
variable {S : Type*} [MeasurableSpace S]
variable [Nonempty S]

def weightedTotalBiasedLaw (ν : Measure S) [IsProbabilityMeasure ν] (a b : ℝ) (F : S → ℝ) :
    Measure (Measure (ℝ × S)) :=
  normalizedMeasure ((poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)).withDensity
    (fun η => ENNReal.ofReal (poissonWeightedTotal F η^a)))

lemma weightedTotalBiasedLaw_shift (ν : Measure S) [IsProbabilityMeasure ν]
    {a b : ℝ} (hb : 0 ≤ b) {F : S → ℝ} (hF : Measurable F)
    [IsProbabilityMeasure (ν.withDensity (fun c => ENNReal.ofReal (Real.exp (b*F c))))] :
    (weightedTotalBiasedLaw ν a b F).map (Measure.map (logMarkShift F)) =
      markedTotalBiasedLaw (ν.withDensity (fun c => ENNReal.ofReal (Real.exp (b*F c)))) a b := by
  let Φ := Measure.map (logMarkShift F)
  have hΦ : Measurable Φ := Measure.measurable_map _ (logMarkShift_measurable hF)
  have hpow : Measurable (fun η : Measure (ℝ × S) => ENNReal.ofReal (markedStableTotal η^a)) := by fun_prop
  unfold weightedTotalBiasedLaw markedTotalBiasedLaw
  rw [normalizedMeasure_map _ hΦ]
  congr 1
  have hd := map_withDensity_comp (poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) hΦ hpow
  dsimp [Function.comp_def,Φ] at hd
  simp_rw [markedStableTotal_map_shift _ hF] at hd
  rw [stablePoisson_mark_shift ν hb hF] at hd
  exact hd.symm

lemma weightedTotalBiasedLaw_add_const (ν : Measure S) [IsProbabilityMeasure ν]
    (a b : ℝ) {F : S → ℝ} (hF : Measurable F) (c : ℝ) :
    weightedTotalBiasedLaw ν a b (fun x => F x+c) = weightedTotalBiasedLaw ν a b F := by
  have hpw (η : Measure (ℝ × S)) : poissonWeightedTotal (fun x => F x+c) η^a =
      (Real.exp c)^a*(poissonWeightedTotal F η)^a := by
    rw [poissonWeightedTotal_add_const hF c η]
    exact Real.mul_rpow (Real.exp_pos c).le (show 0 ≤ poissonWeightedTotal F η from ENNReal.toReal_nonneg)
  unfold weightedTotalBiasedLaw
  simp_rw [hpw,ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos c).le a)]
  have he := withDensity_smul' (μ := poissonRandomMeasureLaw ((stableLogIntensity b).prod ν))
    (ENNReal.ofReal ((Real.exp c)^a)) (fun η => ENNReal.ofReal (poissonWeightedTotal F η^a)) ENNReal.ofReal_ne_top
  simp only [Pi.smul_def,smul_eq_mul] at he
  rw [he,normalizedMeasure_smul _
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (Real.exp_pos c) a)) ENNReal.ofReal_ne_top]

omit [Nonempty S] in

lemma weightedBranchMass_map (η : Measure (ℝ × S)) {F : S → ℝ} (hF : Measurable F) :
    (normalizedMeasure (η.withDensity (fun p : ℝ × S => ENNReal.ofReal (Real.exp (p.1+F p.2))))).map (logMarkShift F) =
      markedStableMassKernel (η.map (logMarkShift F)) := by
  rw [normalizedMeasure_map _ (logMarkShift_measurable hF)]
  change normalizedMeasure _ = normalizedMeasure ((η.map (logMarkShift F)).withDensity
    (fun p : ℝ × S => ENNReal.ofReal (Real.exp p.1)))
  rw [map_withDensity_comp η (logMarkShift_measurable hF) (by fun_prop)]
  rfl

def exponentialMarkTilt (ν : Measure S) (b : ℝ) (X : S → ℝ) : Measure S :=
  normalizedMeasure (ν.withDensity (fun x => ENNReal.ofReal (Real.exp (b*X x))))

def centeredLogMark (ν : Measure S) (b : ℝ) (X : S → ℝ) : S → ℝ :=
  fun x => X x-Real.log (∫ y, Real.exp (b*X y) ∂ν)/b

omit [Nonempty S] in
lemma centeredLogMark_measurable (ν : Measure S) (b : ℝ) {X : S → ℝ} (hX : Measurable X) :
    Measurable (centeredLogMark ν b X) := hX.sub_const _

omit [Nonempty S] in
lemma exponentialMarkTilt_probability (ν : Measure S) [IsProbabilityMeasure ν]
    {b : ℝ} {X : S → ℝ} (hI : Integrable (fun x => Real.exp (b*X x)) ν) :
    IsProbabilityMeasure (exponentialMarkTilt ν b X) := by
  have hMpos := integral_exp_pos hI
  apply normalizedMeasure_probability
  all_goals rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => (Real.exp_pos _).le)]
  · exact ENNReal.ofReal_ne_zero_iff.mpr hMpos
  · exact ENNReal.ofReal_ne_top

omit [Nonempty S] in
lemma centeredLogMark_density (ν : Measure S) [IsProbabilityMeasure ν]
    {b : ℝ} (hb : b ≠ 0) {X : S → ℝ} (hI : Integrable (fun x => Real.exp (b*X x)) ν) :
    ν.withDensity (fun x => ENNReal.ofReal (Real.exp (b*centeredLogMark ν b X x))) =
      exponentialMarkTilt ν b X := by
  let M := ∫ y, Real.exp (b*X y) ∂ν
  have hMpos : 0 < M := integral_exp_pos hI
  have hd (x : S) : ENNReal.ofReal (Real.exp (b*centeredLogMark ν b X x)) =
      (ENNReal.ofReal M)⁻¹*ENNReal.ofReal (Real.exp (b*X x)) := by
    unfold centeredLogMark
    rw [mul_sub,show b*(Real.log (∫ y, Real.exp (b*X y) ∂ν)/b) = Real.log M by dsimp [M]; field_simp,
      Real.exp_sub,Real.exp_log hMpos,ENNReal.ofReal_div_of_pos hMpos,div_eq_mul_inv,mul_comm]
  simp_rw [hd]
  have he := withDensity_smul' (μ := ν) (ENNReal.ofReal M)⁻¹
    (fun x => ENNReal.ofReal (Real.exp (b*X x)))
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hMpos))
  simp only [Pi.smul_def,smul_eq_mul] at he
  rw [he]
  unfold exponentialMarkTilt normalizedMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => (Real.exp_pos _).le)]

lemma weightedTotalBiasedLaw_centered (ν : Measure S) [IsProbabilityMeasure ν]
    (a b : ℝ) {X : S → ℝ} (hX : Measurable X) :
    weightedTotalBiasedLaw ν a b (centeredLogMark ν b X) = weightedTotalBiasedLaw ν a b X := by
  change weightedTotalBiasedLaw ν a b (fun x => X x-Real.log (∫ y, Real.exp (b*X y) ∂ν)/b) = _
  simpa only [sub_eq_add_neg] using
    weightedTotalBiasedLaw_add_const ν a b hX (-(Real.log (∫ y, Real.exp (b*X y) ∂ν)/b))

lemma weightedRootBlock_factor (ν : Measure S) [IsProbabilityMeasure ν]
    {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (ha : a < b)
    {X : S → ℝ} (hX : Measurable X) (hI : Integrable (fun x => Real.exp (b*X x)) ν)
    (ns : List (ℕ × (S → ℝ≥0∞))) (hne : ns ≠ []) (hn : ∀ nf ∈ ns, 1 ≤ nf.1)
    (hm : ∀ nf ∈ ns, Measurable nf.2) {m : ℕ} (z : Fin m → ℝ) :
    (∫⁻ η, markedBlockProbability ns (η.map (logMarkShift (centeredLogMark ν b X))) z
      ∂weightedTotalBiasedLaw ν a b X) =
      (ns.map (fun nf => ∫⁻ c, nf.2 c ∂exponentialMarkTilt ν b X)).prod*
        (∫⁻ η, stableBlockProbability (ns.map Prod.fst) η z ∂stableTotalBiasedLaw a b) := by
  let F := centeredLogMark ν b X
  have hF : Measurable F := centeredLogMark_measurable ν b hX
  have : IsProbabilityMeasure (exponentialMarkTilt ν b X) := exponentialMarkTilt_probability ν hI
  have hd := centeredLogMark_density ν hb.ne' hI
  have : IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (Real.exp (b*F x)))) := by
    simpa only [F,hd] using (exponentialMarkTilt_probability ν hI)
  have he := weightedTotalBiasedLaw_shift (a := a) ν hb.le hF
  rw [weightedTotalBiasedLaw_centered ν a b hX] at he
  have hD : Measurable (fun η : Measure (ℝ × S) => markedBlockProbability ns η z) :=
    (markedBlockProbability_measurable ns hm m).comp (measurable_id.prodMk measurable_const)
  rw [← lintegral_map hD (Measure.measurable_map _ (logMarkShift_measurable hF)),he,
    markedBlockProbability_factor _ hb hb1 ha ns hne hn hm]
  simp only [F,hd]

end MarkedStable

def cascadeBiasedLaw (n : ℕ) (z : Fin n → ℝ) (a : ℝ) : Measure (StableCascade n) :=
  normalizedMeasure ((cascadeLaw n z : Measure (StableCascade n)).withDensity
    (fun η => ENNReal.ofReal (cascadeTotal n η^a)))

lemma cascadeLogTotalMoment_integrable (n : ℕ) (z : Fin n → ℝ) (hz : StrictMono z)
    (hz0 : ∀ i, 0 < z i) (hz1 : ∀ i, z i < 1) (a : ℝ) (ha : ∀ i, a < z i) :
    Integrable (fun η => Real.exp (a*Real.log (cascadeTotal n η)))
      (cascadeLaw n z : Measure (StableCascade n)) := by
  obtain ⟨hp,hi⟩ := cascadeTotal_regular n z hz hz0 hz1
  apply (hi a ha).congr
  filter_upwards [hp] with η hη
  rw [Real.rpow_def_of_pos hη,mul_comm]

lemma cascadeBiasedLaw_eq_exponentialTilt (n : ℕ) (z : Fin n → ℝ) (hz : StrictMono z)
    (hz0 : ∀ i, 0 < z i) (hz1 : ∀ i, z i < 1) (a : ℝ) :
    cascadeBiasedLaw n z a = exponentialMarkTilt (cascadeLaw n z) a
      (fun C => Real.log (cascadeTotal n C)) := by
  unfold cascadeBiasedLaw exponentialMarkTilt
  congr 1
  apply withDensity_congr_ae
  filter_upwards [(cascadeTotal_regular n z hz hz0 hz1).1] with C hC
  rw [Real.rpow_def_of_pos hC,mul_comm]

lemma cascadeBiasedLaw_probability (n : ℕ) (z : Fin n → ℝ) (hz : StrictMono z)
    (hz0 : ∀ i, 0 < z i) (hz1 : ∀ i, z i < 1) (a : ℝ) (ha : ∀ i, a < z i) :
    IsProbabilityMeasure (cascadeBiasedLaw n z a) := by
  rw [cascadeBiasedLaw_eq_exponentialTilt n z hz hz0 hz1 a]
  exact exponentialMarkTilt_probability _ (cascadeLogTotalMoment_integrable n z hz hz0 hz1 a ha)

lemma cascadeBiasedLaw_succ_eq_weighted {n : ℕ} (z : Fin (n+1) → ℝ) (hz : StrictMono z)
    (hz0 : ∀ i, 0 < z i) (hz1 : ∀ i, z i < 1) (a : ℝ) :
    cascadeBiasedLaw (n+1) z a = weightedTotalBiasedLaw
      (cascadeLaw n (fun i => z i.succ)) a (z 0) (fun C => Real.log (cascadeTotal n C)) := by
  have htail : StrictMono (fun i : Fin n => z i.succ) := fun i j h => hz (Fin.succ_lt_succ_iff.mpr h)
  have hp := (cascadeTotal_regular n (fun i => z i.succ) htail
    (fun i => hz0 i.succ) (fun i => hz1 i.succ)).1
  unfold cascadeBiasedLaw weightedTotalBiasedLaw
  congr 1
  apply withDensity_congr_ae
  filter_upwards [cascadeTotal_succ_eq z hp] with C hC
  rw [hC]

lemma cascadeRootBlock_factor {n : ℕ} (z : Fin (n+1) → ℝ) (hz : StrictMono z)
    (hz0 : ∀ i, 0 < z i) (hz1 : ∀ i, z i < 1) {a : ℝ} (ha : a < z 0)
    (ns : List (ℕ × (StableCascade n → ℝ≥0∞))) (hne : ns ≠ [])
    (hn : ∀ nf ∈ ns, 1 ≤ nf.1) (hm : ∀ nf ∈ ns, Measurable nf.2) :
    (∫⁻ η, markedBlockProbability ns
      (η.map (logMarkShift (centeredLogMark (cascadeLaw n (fun i => z i.succ)) (z 0)
        (fun C => Real.log (cascadeTotal n C))))) (Fin.elim0 : Fin 0 → ℝ)
      ∂cascadeBiasedLaw (n+1) z a) =
      (ns.map (fun nf => ∫⁻ C, nf.2 C ∂cascadeBiasedLaw n (fun i => z i.succ) (z 0))).prod *
      (∫⁻ η, stableBlockProbability (ns.map Prod.fst) η (Fin.elim0 : Fin 0 → ℝ)
        ∂stableTotalBiasedLaw a (z 0)) := by
  have htail : StrictMono (fun i : Fin n => z i.succ) := fun i j h => hz (Fin.succ_lt_succ_iff.mpr h)
  have hM := cascadeLogTotalMoment_integrable n (fun i => z i.succ) htail
    (fun i => hz0 i.succ) (fun i => hz1 i.succ) (z 0) (fun i => hz (by simp))
  have he := weightedRootBlock_factor _ (hz0 0) (hz1 0) ha (cascadeTotal_measurable n).log hM ns hne hn hm (z := (Fin.elim0 : Fin 0 → ℝ))
  rw [← cascadeBiasedLaw_eq_exponentialTilt n (fun i => z i.succ) htail
      (fun i => hz0 i.succ) (fun i => hz1 i.succ) (z 0)] at he
  rw [cascadeBiasedLaw_succ_eq_weighted z hz hz0 hz1 a]
  exact he

@[reducible] def CascadeVisitShape : ℕ → Type
  | 0 => ℕ
  | n+1 => List (CascadeVisitShape n)

def cascadeVisitCount : (n : ℕ) → CascadeVisitShape n → ℕ
  | 0, r => r
  | n+1, ss => (ss.map (cascadeVisitCount n)).sum

def CascadeVisitShape.Valid : (n : ℕ) → CascadeVisitShape n → Prop
  | 0, r => 1 ≤ r
  | n+1, ss => ss ≠ [] ∧ ∀ s ∈ ss, CascadeVisitShape.Valid n s

lemma cascadeVisitCount_pos (n : ℕ) (s : CascadeVisitShape n) (hs : CascadeVisitShape.Valid n s) :
    1 ≤ cascadeVisitCount n s := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    obtain ⟨hne,hs⟩ := hs
    change (s.map (cascadeVisitCount n)).sum ≥ 1
    cases s with
    | nil => exact (hne rfl).elim
    | cons h t =>
      simp only [List.map_cons,List.sum_cons]
      have := ih h (hs h (by simp))
      omega

def cascadeShapeProbability : (n : ℕ) → (Fin n → ℝ) → CascadeVisitShape n → StableCascade n → ℝ≥0∞
  | 0, _, _, _ => 1
  | n+1, z, ss, η => markedBlockProbability
      (ss.map (fun s => (cascadeVisitCount n s,cascadeShapeProbability n (fun i => z i.succ) s)))
      (η.map (logMarkShift (centeredLogMark (cascadeLaw n (fun i => z i.succ)) (z 0)
        (fun C => Real.log (cascadeTotal n C))))) (Fin.elim0 : Fin 0 → ℝ)

lemma cascadeShapeProbability_measurable (n : ℕ) (z : Fin n → ℝ) (s : CascadeVisitShape n) :
    Measurable (cascadeShapeProbability n z s) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : ∀ nf ∈ s.map (fun s => (cascadeVisitCount n s,cascadeShapeProbability n (fun i => z i.succ) s)),
        Measurable nf.2 := by
      intro nf hnf
      obtain ⟨s',_,rfl⟩ := List.mem_map.mp hnf
      exact ih (fun i => z i.succ) s'
    have hF := logMarkShift_measurable (centeredLogMark_measurable
      (cascadeLaw n (fun i => z i.succ)) (z 0) (cascadeTotal_measurable n).log)
    exact (markedBlockProbability_measurable _ hm 0).comp
      ((Measure.measurable_map _ hF).prodMk measurable_const)

def cascadeShapeLikelihood : (n : ℕ) → (Fin n → ℝ) → ℝ → CascadeVisitShape n → ℝ≥0∞
  | 0, _, _, _ => 1
  | n+1, z, a, ss =>
      (ss.map (cascadeShapeLikelihood n (fun i => z i.succ) (z 0))).prod *
      ENNReal.ofReal (stableEppfValue a (z 0) (ss.map (fun s => (cascadeVisitCount n s : ℝ))))

theorem cascadeShapeProbability_integral (n : ℕ) (z : Fin n → ℝ) (hz : StrictMono z)
    (hz0 : ∀ i, 0 < z i) (hz1 : ∀ i, z i < 1) (a : ℝ) (ha : ∀ i, a < z i)
    (s : CascadeVisitShape n) (hs : CascadeVisitShape.Valid n s) :
    (∫⁻ η, cascadeShapeProbability n z s η ∂cascadeBiasedLaw n z a) =
      cascadeShapeLikelihood n z a s := by
  induction n generalizing a with
  | zero =>
    have := cascadeBiasedLaw_probability 0 z hz hz0 hz1 a ha
    simp only [cascadeShapeProbability,cascadeShapeLikelihood,lintegral_const,measure_univ,mul_one]
  | succ n ih =>
    obtain ⟨hne,hs⟩ := hs
    let ns := s.map (fun s => (cascadeVisitCount n s,cascadeShapeProbability n (fun i => z i.succ) s))
    have hns : ns ≠ [] := by
      intro he
      apply hne
      exact List.map_eq_nil_iff.mp he
    have hn : ∀ nf ∈ ns, 1 ≤ nf.1 := by
      intro nf hnf; obtain ⟨s',hmem,rfl⟩ := List.mem_map.mp hnf
      exact cascadeVisitCount_pos n s' (hs s' hmem)
    have hm : ∀ nf ∈ ns, Measurable nf.2 := by
      intro nf hnf; obtain ⟨s',_,rfl⟩ := List.mem_map.mp hnf
      exact cascadeShapeProbability_measurable n (fun i => z i.succ) s'
    change (∫⁻ η, markedBlockProbability ns _ _ ∂cascadeBiasedLaw (n+1) z a) = _
    rw [cascadeRootBlock_factor z hz hz0 hz1 (ha 0) ns hns hn hm,
      stableBlockProbability_eppf (hz0 0) (hz1 0) (ha 0) (ns.map Prod.fst)
        (by simpa using hns) (by intro r hr; obtain ⟨nf,hmem,rfl⟩ := List.mem_map.mp hr; exact hn nf hmem)]
    simp only [ns,List.map_map,Function.comp_def,cascadeShapeLikelihood,stableEppfValue,List.length_map]
    congr 2
    apply List.map_congr_left
    intro s' hmem
    exact ih (fun i => z i.succ) (fun i j h => hz (Fin.succ_lt_succ_iff.mpr h))
      (fun i => hz0 i.succ) (fun i => hz1 i.succ) (z 0) (fun i => hz (by simp)) s' (hs s' hmem)

end SphericalPerceptronFreeEnergy

end

end OAI

end

-- OAI/Probability/Perceptron/Variational/EntropicHeat.lean
section

namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
namespace SphericalPerceptronFreeEnergy

section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ}

lemma integrable_of_all_exp (hX : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*X ω)) μ) :
    Integrable X μ :=
  (memLp_of_mem_interior_integrableExpSet (mem_interior_integrableExpSet_of_all μ hX 0) 1).integrable (by simp)

omit [IsProbabilityMeasure μ] in
lemma all_exp_add_const (hX : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*X ω)) μ) (c : ℝ) :
    ∀ t : ℝ, Integrable (fun ω => Real.exp (t*(X ω+c))) μ := by
  intro t
  simpa only [mul_add,Real.exp_add] using (hX t).mul_const (Real.exp (t*c))

lemma entropicMean_add_const (hX : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*X ω)) μ)
    (p c : ℝ) : entropicMean μ p (fun ω => X ω+c)=entropicMean μ p X+c := by
  by_cases hp : p=0
  · subst p
    rw [entropicMean_zero μ (all_exp_add_const μ hX c),entropicMean_zero μ hX,
      integral_add (integrable_of_all_exp μ hX) (integrable_const c),integral_const]
    simp
  · rw [entropicMean_eq_div μ (all_exp_add_const μ hX c) hp,entropicMean_eq_div μ hX hp]
    simp only [cgf,mgf_add_const]
    rw [Real.log_mul (ne_of_gt (mgf_pos (hX p))) (ne_of_gt (Real.exp_pos _)),Real.log_exp]
    field_simp

lemma entropicMean_mono_variable
    (hX : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*X ω)) μ)
    (hY : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*Y ω)) μ)
    (hXY : X ≤ᵐ[μ] Y) {p : ℝ} (hp : 0 ≤ p) :
    entropicMean μ p X ≤ entropicMean μ p Y := by
  rcases hp.eq_or_lt with hp|hp
  · subst p
    rw [entropicMean_zero μ hX,entropicMean_zero μ hY]
    exact integral_mono_ae (integrable_of_all_exp μ hX) (integrable_of_all_exp μ hY) hXY
  · rw [entropicMean_eq_div μ hX (ne_of_gt hp),entropicMean_eq_div μ hY (ne_of_gt hp)]
    apply div_le_div_of_nonneg_right _ hp.le
    exact Real.log_le_log (mgf_pos (hX p)) (mgf_mono_of_nonneg hXY hp.le (hY p))

lemma entropicMean_bounded_difference
    (hX : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*X ω)) μ)
    (hY : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*Y ω)) μ)
    {C p : ℝ} (hp : 0 ≤ p) (hXY : ∀ᵐ ω ∂μ, |X ω-Y ω| ≤ C) :
    |entropicMean μ p X-entropicMean μ p Y| ≤ C := by
  have h1 : X ≤ᵐ[μ] (fun ω => Y ω+C) := by
    filter_upwards [hXY] with ω hω
    have := (abs_le.mp hω).2
    linarith
  have h2 : Y ≤ᵐ[μ] (fun ω => X ω+C) := by
    filter_upwards [hXY] with ω hω
    have := (abs_le.mp hω).1
    linarith
  have H1 := entropicMean_mono_variable μ hX (all_exp_add_const μ hY C) h1 hp
  have H2 := entropicMean_mono_variable μ hY (all_exp_add_const μ hX C) h2 hp
  rw [entropicMean_add_const μ hY] at H1
  rw [entropicMean_add_const μ hX] at H2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ]

def gaussianEntropic (p σ : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  entropicMean μ p (fun y => f (x+σ • y))

lemma gaussianEntropic_lipschitz {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {p σ : ℝ} (hp : 0 ≤ p) :
    LipschitzWith L (gaussianEntropic μ p σ f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,gaussianEntropic]
  apply entropicMean_bounded_difference μ
    (fun a => gaussian_integrable_exp_lipschitz μ hf a σ x)
    (fun a => gaussian_integrable_exp_lipschitz μ hf a σ y) hp
  exact ae_of_all _ fun z => by
    simpa only [Real.dist_eq,dist_add_right] using hf.dist_le_mul (x+σ • z) (y+σ • z)

lemma gaussianEntropic_mono_parameter {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (σ : ℝ) (x : E) :
    Monotone (fun p => gaussianEntropic μ p σ f x) :=
  entropicMean_monotone μ (fun a => gaussian_integrable_exp_lipschitz μ hf a σ x)

lemma gaussianEntropic_zero {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (σ : ℝ) (x : E) :
    gaussianEntropic μ 0 σ f x=∫ y, f (x+σ • y) ∂μ :=
  entropicMean_zero μ (fun a => gaussian_integrable_exp_lipschitz μ hf a σ x)

lemma gaussianEntropic_pos {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {p : ℝ} (hp : p ≠ 0) (σ : ℝ) (x : E) :
    gaussianEntropic μ p σ f x=Real.log (∫ y, Real.exp (p*f (x+σ • y)) ∂μ)/p :=
  entropicMean_eq_div μ (fun a => gaussian_integrable_exp_lipschitz μ hf a σ x) hp

lemma gaussianEntropic_mono {f g : E → ℝ} {L M : ℝ≥0}
    (hf : LipschitzWith L f) (hg : LipschitzWith M g) {p : ℝ} (hp : 0 ≤ p)
    (σ : ℝ) (hfg : ∀ x, f x ≤ g x) (x : E) :
    gaussianEntropic μ p σ f x ≤ gaussianEntropic μ p σ g x :=
  entropicMean_mono_variable μ (fun a => gaussian_integrable_exp_lipschitz μ hf a σ x)
    (fun a => gaussian_integrable_exp_lipschitz μ hg a σ x)
    (ae_of_all _ fun noise => hfg (x+σ • noise)) hp

lemma gaussianEntropic_add_const {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (p σ c : ℝ) (x : E) :
    gaussianEntropic μ p σ (fun z => f z+c) x=gaussianEntropic μ p σ f x+c :=
  entropicMean_add_const μ (fun a => gaussian_integrable_exp_lipschitz μ hf a σ x) p c

def gaussianEntropicParamConstant (L S : ℝ) : ℝ :=
  L^2*(∫ y : E, ‖y‖^2*Real.exp (L*S*‖y‖) ∂μ) /
    mgf (fun y : E => ‖y‖) μ (-(L*S))

lemma gaussianEntropicParamConstant_nonneg (L S : ℝ) :
    0 ≤ gaussianEntropicParamConstant μ L S := by
  apply div_nonneg
  · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  · exact (mgf_pos (gaussian_integrable_exp_norm μ (-(L*S)))).le

lemma gaussianEntropic_parameter_bound {f : E → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {p q σ S : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hσ : 0 ≤ σ) (hσS : σ ≤ S) (x : E) :
    |gaussianEntropic μ p σ f x-gaussianEntropic μ q σ f x| ≤
      gaussianEntropicParamConstant μ L S*σ^2*|p-q| := by
  let X : E → ℝ := fun y => f (x+σ • y)-f x
  have hX : ∀ t : ℝ, Integrable (fun y => Real.exp (t*X y)) μ := by
    intro t
    simpa [X,sub_eq_add_neg] using all_exp_add_const μ
      (fun a => gaussian_integrable_exp_lipschitz μ hf a σ x) (-f x) t
  have hnorm (y : E) : |X y| ≤ (L:ℝ)*σ*‖y‖ := by
    have hh := hf.dist_le_mul (x+σ • y) x
    simpa only [X,Real.dist_eq,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hσ,mul_assoc] using hh
  have hlin (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (y : E) :
      |t*X y| ≤ (L:ℝ)*S*‖y‖ := by
    rw [abs_mul,abs_of_nonneg ht.1]
    calc
      t*|X y| ≤ |X y| := mul_le_of_le_one_left (abs_nonneg _) ht.2
      _ ≤ (L:ℝ)*σ*‖y‖ := hnorm y
      _ ≤ (L:ℝ)*S*‖y‖ := by gcongr
  let c := mgf (fun y : E => ‖y‖) μ (-((L:ℝ)*S))
  have hc : 0 < c := mgf_pos (gaussian_integrable_exp_norm μ (-((L:ℝ)*S)))
  let I := ∫ y : E, ‖y‖^2*Real.exp ((L:ℝ)*S*‖y‖) ∂μ
  have hI : 0 ≤ I := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      deriv (deriv (cgf X μ)) t ≤ gaussianEntropicParamConstant μ L S*σ^2 := by
    have hl : c ≤ mgf X μ t := by
      apply integral_mono (gaussian_integrable_exp_norm μ (-((L:ℝ)*S))) (hX t)
      intro y
      apply Real.exp_le_exp.mpr
      have hh := (abs_le.mp (hlin t ht y)).1
      nlinarith
    have hu : (∫ y, (X y)^2*Real.exp (t*X y) ∂μ) ≤ (L:ℝ)^2*σ^2*I := by
      have hi := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (mem_interior_integrableExpSet_of_all μ hX t) 2
      calc
        _ ≤ ∫ y : E, ((L:ℝ)^2*σ^2)*(‖y‖^2*Real.exp ((L:ℝ)*S*‖y‖)) ∂μ := by
          apply integral_mono hi ((gaussian_integrable_norm_sq_exp μ ((L:ℝ)*S)).const_mul _)
          intro y
          have hs : (X y)^2 ≤ (L:ℝ)^2*σ^2*‖y‖^2 := by
            have hn := hnorm y
            have hz : 0 ≤ (L:ℝ)*σ*‖y‖ := by positivity
            simpa only [sq_abs,mul_pow] using (sq_le_sq₀ (abs_nonneg (X y)) hz).mpr hn
          have he : Real.exp (t*X y) ≤ Real.exp ((L:ℝ)*S*‖y‖) :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hlin t ht y))
          have hh := mul_le_mul hs he (Real.exp_pos _).le (by positivity)
          convert hh using 1; ring
        _ = _ := by rw [integral_const_mul]
    have hh := cgf_second_le_of_moments μ hX hc (by positivity) hl hu
    convert hh using 1; dsimp [gaussianEntropicParamConstant,c,I]; ring
  have H := entropicMean_param_bound μ hX
    (mul_nonneg (gaussianEntropicParamConstant_nonneg μ L S) (sq_nonneg σ)) hbound hp hq
  have he (a : ℝ) : entropicMean μ a X=gaussianEntropic μ a σ f x-f x := by
    simpa [X,gaussianEntropic,sub_eq_add_neg] using entropicMean_add_const μ
      (fun b => gaussian_integrable_exp_lipschitz μ hf b σ x) a (-f x)
  rw [he p,he q] at H
  convert H using 1; congr 1; ring

end SphericalPerceptronFreeEnergy
end

end OAI

end
