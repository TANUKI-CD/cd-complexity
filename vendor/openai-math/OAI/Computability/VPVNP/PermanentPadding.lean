-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.WireGeodesic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Lemmata.FockCircuits.SignedKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.Computability.VPVNP.ProjectionDegree
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permanent

-- OAI/Computability/VPVNP/SectorSpeeds.lean
section

/-!
# Directional speeds on an affine sector

In Section 4.1 of *VP and VNP differ over every field*, the sector map takes
affine segments to constant-speed geodesics. The distance per unit step in
a direction is independent of the step length. Fraction transport toward a
point beyond a second interior base point shows that the speed is independent
of the base point as well.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set
open scoped Topology

variable {D : Set (ℝ × ℝ)} {X : Type*} [PseudoMetricSpace X] {H : (ℝ × ℝ) → X}

/-- A sufficiently short positive step from an interior point stays in the domain. -/
theorem exists_positive_step_mem {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hN : (fun t : ℝ ↦ p + t • v) ⁻¹' D ∈ 𝓝 0 := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp hp
  obtain ⟨r, hr, hrD⟩ := exists_Ico_subset_of_mem_nhds hN (exists_gt 0)
  exact ⟨r / 2, by linarith, hrD ⟨by linarith, by linarith⟩⟩

variable (hD : Convex ℝ D) (ht : FractionTransport X)
  (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))

private def RadialSpeedAt (D : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → X) (p v : ℝ × ℝ) (a : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → p + t • v ∈ D → dist (H p) (H (p + t • v)) = t * a

include hH in
private theorem radial_distance_mul {p v : ℝ × ℝ} (hp : p ∈ D) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hy : p + t • v ∈ D) :
    t * dist (H p) (H (p + s • v)) = s * dist (H p) (H (p + t • v)) := by
  have htpos : 0 < t := hs.trans_le hst
  have hr := (hH hp hy (div_nonneg hs.le htpos.le) ((div_le_one htpos).mpr hst)).1
  have heq : (1 - s / t) • p + (s / t) • (p + t • v) = p + s • v := by
    match_scalars <;> field_simp
    all_goals ring
  rw [heq] at hr
  rw [hr]
  field_simp

include hH in
private theorem exists_local_speed {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ a, RadialSpeedAt D H p v a := by
  obtain ⟨r, hr, hrD⟩ := exists_positive_step_mem hp v
  refine ⟨dist (H p) (H (p + r • v)) / r, fun t ht' htv ↦ ?_⟩
  rw [← mul_div_assoc, eq_div_iff hr.ne']
  rcases le_total t r with h | h
  · simpa only [mul_comm (dist _ _) r] using radial_distance_mul hH (interior_subset hp) ht' h hrD
  · simpa only [mul_comm (dist _ _) r] using
      (radial_distance_mul hH (interior_subset hp) hr h htv).symm

include hD ht hH in
private theorem radial_speed_le {p q v : ℝ × ℝ} (hp : p ∈ interior D) (hq : q ∈ interior D)
    {a b : ℝ} (ha : RadialSpeedAt D H p v a) (hb : RadialSpeedAt D H q v b) : b ≤ a := by
  obtain ⟨r, hr, hrv⟩ := exists_positive_step_mem hp v
  obtain ⟨e, he, hze⟩ := exists_positive_step_mem hq (q - p)
  let z := q + e • (q - p)
  let k : ℝ := (1 + e)⁻¹
  have hden : 0 < 1 + e := by linarith
  have hk : 0 < k := inv_pos.mpr hden
  have hk' : k < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqeq : (1 - k) • p + k • z = q := by
    dsimp [z, k]
    match_scalars <;> field_simp
    all_goals ring
  have hveq : (1 - k) • (p + r • v) + k • z = q + ((1 - k) * r) • v := by
    rw [← hqeq]
    module
  have hmem : q + ((1 - k) * r) • v ∈ D := hveq ▸
    hD hrv hze (sub_nonneg.mpr hk'.le) hk.le (by ring)
  have h := ht hk.le hk'.le (hH (interior_subset hp) hze hk.le hk'.le)
    (hH hrv hze hk.le hk'.le)
  rw [hqeq, hveq, dist_self, mul_zero, add_zero, ha r hr hrv,
    hb ((1 - k) * r) (mul_pos (sub_pos.mpr hk') hr) hmem, ← mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr hk') hr)).mp h

include hD ht hH in
/-- A single directional speed applies to all positive steps from all interior
base points, including steps that end on the boundary of the domain. -/
theorem exists_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ speed : (ℝ × ℝ) → ℝ, ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ),
      0 < t → x + t • v ∈ D → dist (H x) (H (x + t • v)) = t * speed v := by
  choose speed hs using fun v ↦ exists_local_speed hH hp v
  refine ⟨speed, fun x hx v t ht' htv ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_local_speed hH hx v
  have heq : b = speed v := le_antisymm (radial_speed_le hD ht hH hp hx (hs v) hb)
    (radial_speed_le hD ht hH hx hp hb (hs v))
  rw [← heq]
  exact hb t ht' htv

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralSectorSeminorm.lean
section

/-!
# The pullback seminorm of a spectral sector

In Section 4.1 the speeds of parallel affine segments agree at every
interior base point. The triangle inequality on a small translated triangle
gives subadditivity of the common speed. Reversing and rescaling small
segments gives absolute homogeneity. Moving endpoints towards an interior
point and taking a one-sided limit extends the distance formula to the
entire convex sector, including its boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X] {D : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → X}

private theorem eventually_interior_step {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ interior D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  exact hlim (isOpen_interior.mem_nhds hp)

private theorem seminorm_of_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D)
    (speed : (ℝ × ℝ) → ℝ)
    (hs : ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ), 0 < t → x + t • v ∈ D →
      dist (H x) (H (x + t • v)) = t * speed v) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), (P : (ℝ × ℝ) → ℝ) = speed := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hadd (v w : ℝ × ℝ) : speed (v + w) ≤ speed v + speed w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((eventually_interior_step hp v).and
      (eventually_interior_step hp (v + w)))).exists
    have hpath : p + t • v + t • w = p + t • (v + w) := by module
    have hw := hs (p + t • v) hv w t ht (hpath ▸ interior_subset hvw)
    rw [hpath] at hw
    have htri := dist_triangle (H p) (H (p + t • v)) (H (p + t • (v + w)))
    rw [hs p hp v t ht (interior_subset hv), hw,
      hs p hp (v + w) t ht (interior_subset hvw), ← mul_add] at htri
    exact (mul_le_mul_iff_right₀ ht).mp htri
  have hzero : speed 0 = 0 := by
    have hz := hs p hp 0 1 zero_lt_one (by simpa using interior_subset hp)
    simpa using hz.symm
  have hsmul (r : ℝ) (v : ℝ × ℝ) : speed (r • v) = ‖r‖ * speed v := by
    obtain ⟨t, ht, hv⟩ := (hpos.and (eventually_interior_step hp (r • v))).exists
    have hbase := hs p hp (r • v) t ht (interior_subset hv)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hend : p + t • (r • v) + (-(t * r)) • v = p := by module
      have he := hs (p + t • (r • v)) hv v (-(t * r)) (neg_pos.mpr (mul_neg_of_pos_of_neg ht hr))
        (by rw [hend]; exact interior_subset hp)
      rw [hend, dist_comm, hbase] at he
      rw [Real.norm_eq_abs, abs_of_neg hr]
      apply mul_left_cancel₀ ht.ne'
      linarith only [he]
    · simp [hzero]
    · have he := hs p hp v (t * r) (mul_pos ht hr) (by simpa [mul_smul] using interior_subset hv)
      rw [mul_smul, hbase, mul_assoc] at he
      rw [Real.norm_eq_abs, abs_of_pos hr]
      exact mul_left_cancel₀ ht.ne' he
  exact ⟨Seminorm.of speed hadd hsmul, rfl⟩

private theorem sector_distance_boundary (hD : Convex ℝ D)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) (P : Seminorm ℝ (ℝ × ℝ))
    (hi : ∀ x ∈ interior D, ∀ y ∈ D, dist (H x) (H y) = P (y - x))
    {x y : ℝ × ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dist (H x) (H y) = P (y - x) := by
  let f (t : ℝ) := dist (dist (H x) (H y)) ((1 - t) * P (y - x))
  let g (t : ℝ) := t * (dist (H x) (H p) + dist (H y) (H p))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    have htpos : 0 < t := ht
    have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
    let u := (1 - t) • x + t • p
    let v := (1 - t) • y + t • p
    have hu : u ∈ interior D := hD.combo_self_interior_mem_interior hx hp hs htpos (by ring)
    have hv : v ∈ interior D := hD.combo_self_interior_mem_interior hy hp hs htpos (by ring)
    have hd := hi u hu v (interior_subset hv)
    have hsub : v - u = (1 - t) • (y - x) := by dsimp [v, u]; module
    rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs] at hd
    have hxu : dist (H x) (H u) = t * dist (H x) (H p) :=
      (hH hx (interior_subset hp) htpos.le ht'.le).1
    have hyv : dist (H y) (H v) = t * dist (H y) (H p) :=
      (hH hy (interior_subset hp) htpos.le ht'.le).1
    simpa only [f, g, hd, hxu, hyv, mul_add] using dist_dist_dist_le (H x) (H y) (H u) (H v)
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have hcg : Continuous g := by dsimp [g]; fun_prop
  have h0 := le_of_tendsto_of_tendsto hcf.continuousWithinAt.tendsto hcg.continuousWithinAt.tendsto he
  exact dist_le_zero.mp (by simpa [f, g] using h0)

/-- The pullback distances of an affine geodesic parametrization on a convex
sector with nonempty interior are given by a single seminorm on the plane.
The conclusion includes pairs of boundary points. -/
theorem exists_sector_seminorm (hD : Convex ℝ D) (htr : FractionTransport X)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), ∀ x ∈ D, ∀ y ∈ D, dist (H x) (H y) = P (y - x) := by
  obtain ⟨speed, hs⟩ := exists_sector_speed hD htr hH hp
  obtain ⟨P, hP⟩ := seminorm_of_sector_speed hp speed hs
  have hi (x : ℝ × ℝ) (hx : x ∈ interior D) (y : ℝ × ℝ) (hy : y ∈ D) :
      dist (H x) (H y) = P (y - x) := by
    have hv := hs x hx (y - x) 1 zero_lt_one (by simpa using hy)
    simpa [← hP] using hv
  exact ⟨P, fun _ hx _ hy ↦ sector_distance_boundary hD hH hp P hi hx hy⟩

end WireGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ShiftedReadout.lean
section

/-! Coefficient extraction for opposite-order products of energy-graded matrices.
The grades can be doubled fermionic energies, which are integers for all states. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators
open LaurentPolynomial

variable {R ι : Type*} [CommRing R]

/-- Retain the entries of an operator that change the energy by exactly `q`. -/
def energyMode (energy : ι → ℤ) (A : Matrix ι ι R) (q : ℤ) : Matrix ι ι R :=
  fun i j => if energy i - energy j = q then A i j else 0

/-- Record the energy change of an operator entry as a Laurent monomial. -/
noncomputable def energyField (energy : ι → ℤ) (h : ℤ) (A : Matrix ι ι R) :
    Matrix ι ι (LaurentPolynomial R) :=
  fun i j => C (A i j) * T (energy i - energy j - h)

private lemma monomial_coeff_product (c a b : R) (u v t : ℤ) :
    (C c * T u * ((C a * T v) * C b)).coeff t =
      if u + v = t then c * (a * b) else 0 := by
  have h : C c * T u * ((C a * T v) * C b) = C (c * (a * b)) * T (u + v) := by
    rw [map_mul, map_mul, T_add]
    ring
  rw [h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma binomial_laurent (d : ℕ) :
    (T (R := R) 2 - 1) ^ d =
      ∑ a : Fin (d + 1), C ((-1 : R) ^ (a : ℕ) * d.choose a) *
        T ((d - (a : ℕ) : ℕ) * (2 : ℤ)) := by
  classical
  rw [show T (R := R) 2 - 1 = -1 + T 2 by ring, add_pow]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, T_pow]
  ring

variable [Fintype ι]

/-- Read an arbitrary coefficient of the forward product, including its binomial multiplier. -/
theorem forward_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (energy i - energy j - q)) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem forward_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (-q)) i j) := by
  simpa only [hij, sub_self, zero_sub] using forward_coeff_any_energy energy h t A B d i j

/-- Read the same Laurent coefficient with the two operators in reverse order. -/
theorem reverse_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (energy i - energy j - q) * energyMode energy A q) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (C (B i k)) (C (A k j) * T _), monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem reverse_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (-q) * energyMode energy A q) i j) := by
  simpa only [hij, sub_self, zero_sub] using reverse_coeff_any_energy energy h t A B d i j


/-- The product of two modes vanishes outside its total energy shift. -/
theorem modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (r s : ℤ) (i j : ι) (hij : energy i - energy j ≠ r+s) :
    (energyMode energy A r * energyMode energy B s) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Opposite energy changes give zero on matrix entries of different energies. -/
theorem opposite_modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (q : ℤ) (i j : ι) (hij : energy i ≠ energy j) :
    (energyMode energy A q * energyMode energy B (-q)) i j = 0 :=
  modes_off_energy energy A B q (-q) i j (by omega)

/-- Bivariate coefficient readout between states whose energy difference agrees
with the total degree of the selected monomial. The two exponents of the fields
are `p-d+a` and `q-a` before multiplication by the binomial. -/
theorem bivariate_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB p q : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i - energy j = 2*(p+q+1)) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (2*p) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (2*p) =
      ∑ a : Fin (d+1), (-1 : R)^(a : ℕ) * d.choose a *
        (let r := 2*(p-d+(a:ℕ))+hA
         let s := 2*(q-(a:ℕ))+hB
         (energyMode energy A r * energyMode energy B s) i j -
           ε * (energyMode energy B s * energyMode energy A r) i j) := by
  rw [forward_coeff_any_energy, reverse_coeff_any_energy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hr : 2*p+hA - (d-(a:ℕ):ℕ)*(2:ℤ) = 2*(p-d+(a:ℕ))+hA := by omega
  have hs : energy i - energy j - (2*(p-d+(a:ℕ))+hA) = 2*(q-(a:ℕ))+hB := by omega
  dsimp only
  rw [hr, hs]
  ring

/-- With doubled energies and the paper's coefficient index `s`, the first order
raises the intermediate energy by `2 * s+hB-2*a` and the second order lowers it
by the same amount. Here `ε` is the sign in the supercommutator. -/
theorem shifted_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB s : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (-2 * s - 2) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (-2 * s - 2) =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := 2 * s + hB - 2 * (a : ℕ)
         (energyMode energy A (-q) * energyMode energy B q) i j -
           ε * (energyMode energy B q * energyMode energy A (-q)) i j) := by
  rw [forward_coeff energy hA _ A B d i j hij, reverse_coeff energy hA _ A B d i j hij,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hq : -2 * s - 2 + hA - (d - (a : ℕ) : ℕ) * (2 : ℤ) =
      -(2 * s + hB - 2 * (a : ℕ)) := by omega
  simp only [hq, neg_neg]
  ring

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ShiftedResidue.lean
section

/-!
# Shifted fermionic residues

Appendix B, equation (B.1), of *VP and VNP differ over every field* extracts a
different coefficient for every shift. Khoruzhii's `weighted_matrix_residue`
computes the constant coefficient. Here the extra factor `T² - 1` clears every
matched pole. On a finite window of Laurent exponents the two resulting
Wick expansions agree, so the even coefficients of the original commutator
all equal its constant coefficient. Widening the mode cutoff permits any
integer shift. We use Khoruzhii's integer-valued doubled energies throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open LaurentPolynomial

/-- Multiplication by the Laurent binomial gives the difference of consecutive
coefficients of the same parity. -/
theorem coeff_T_two_sub_one_mul {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (j : ℤ) :
    ((T 2 - 1) * f).coeff j = f.coeff (j - 2) - f.coeff j := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

/-- If the Laurent binomial clears the coefficients in a symmetric window, all
even coefficients of the original polynomial in that window equal its constant term. -/
theorem even_coeff_eq_zero_coeff {R : Type*} [Ring R]
    (f : LaurentPolynomial R) (B : ℤ)
    (h : ∀ j : ℤ, |j| ≤ B → ((T 2 - 1) * f).coeff j = 0)
    (k : ℤ) (hk : |2 * k| ≤ B) :
    f.coeff (2 * k) = f.coeff 0 := by
  have step (j : ℤ) (hj : -B ≤ j ∧ j ≤ B) : f.coeff (j - 2) = f.coeff j := by
    exact sub_eq_zero.mp ((coeff_T_two_sub_one_mul f j).symm.trans (h j (abs_le.mpr hj)))
  rw [abs_le] at hk
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← step _ hk]
    have he : 2 * ((n : ℤ) + 1) - 2 = 2 * (n : ℤ) := by omega
    rw [he]
    exact ih (by omega)
  | pred n ih =>
    have hs := step (2 * -(n : ℤ)) (by omega)
    have he : 2 * (-(n : ℤ) - 1) = 2 * -(n : ℤ) - 2 := by omega
    rw [he, hs]
    exact ih (by omega)

end Crossing

set_option autoImplicit false

open scoped BigOperators
namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable (R : Type*) [CommRing R]

private theorem coeff_mul_shift (p : LaurentPolynomial R) (k : ℤ) :
    (p * LaurentPolynomial.T (-k)).coeff 0 = p.coeff k := by
  change (p * AddMonoidAlgebra.single (-k) (1 : R)).coeff 0 = p.coeff k
  simp only [AddMonoidAlgebra.coeff_mul_single_apply, neg_neg, zero_add, mul_one]

private theorem coeff_weighted_scalar (c : R) (s p v : LaurentPolynomial R) (k : ℤ) :
    (s * (LaurentPolynomial.C c * p) * v).coeff k = c * (s * p * v).coeff k := by
  have he : s * (LaurentPolynomial.C c * p) * v = LaurentPolynomial.C c * (s * p * v) := by ring
  rw [he, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem shifted_replacements (L e K W w d : ℕ) (k : ℤ) (P : List (ℕ × ℕ))
    (hpole : poleSum P ≤ d) (hdegree : 2 * d + 2 = W + w)
    (hleft : pairedLeftWeight P ≤ w) (hright : pairedRightWeight P ≤ W)
    (hw : w ≤ W) (hcut : e + K + W ≤ 2 * L) (hk : -(K : ℤ) ≤ k ∧ k ≤ K)
    (v : LaurentPolynomial R)
    (hu : UpperBound R v ((e : ℤ) - (w - pairedLeftWeight P : ℕ)))
    (hl : LowerBound R v (-(e : ℤ) - (w - pairedLeftWeight P : ℕ))) :
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => forwardTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map (pairConstant R)).prod * v).coeff k) ∧
    ((((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ d *
        (P.map fun p => reverseTail R 0 L p.1 p.2).prod * v).coeff k =
      (((LaurentPolynomial.T 2 : LaurentPolynomial R) - 1) ^ (d - poleSum P) *
        (P.map fun p => -pairConstant R p).prod * v).coeff k) := by
  have htu : UpperBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using upperBound_monomial R 1 (-k) (-k) le_rfl
  have htl : LowerBound R (LaurentPolynomial.T (-k)) (-k) := by
    simpa using lowerBound_monomial R 1 (-k) (-k) le_rfl
  have hu' := upperBound_mono R (upperBound_mul R hu htu)
    (show (e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k ≤
      (↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) by omega)
  have hl' := lowerBound_mono R (lowerBound_mul R hl htl)
    (show -(↑(e + K) : ℤ) - (w - pairedLeftWeight P : ℕ) ≤
      -(e : ℤ) - (w - pairedLeftWeight P : ℕ) + -k by omega)
  obtain ⟨hf, hr⟩ := cutoff_partial_replacements R L (e + K) W w d P hpole
    hdegree hleft hright hw hcut (v * LaurentPolynomial.T (-k)) hu' hl'
  rw [← mul_assoc _ v _, coeff_mul_shift, ← mul_assoc _ v _, coeff_mul_shift] at hf hr
  exact ⟨hf, hr⟩

private theorem forward_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (forward_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (forward_partial_pole ht hempty d hdegree)
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hv := forward_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, forward_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, forward_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).1

private theorem reverse_actualTerm_local (L K : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl)) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (I J : Finset ℕ)
    (hIJ : doubledEnergy I = doubledEnergy J)
    (hcut : doubledEnergy I + K + sourceEnergy B + 2 ≤ 2 * L)
    (k : ℤ) (hk : -(K : ℤ) ≤ k ∧ k ≤ K) :
    (actualTerm R L (d + 1) t I J).coeff k = (commonTerm R L (d + 1) t I J).coeff k := by
  have hp : poleSum (orientedPairs t) ≤ d + 1 := by
    by_cases hempty : t.remaining = []
    · exact (reverse_full_pole ht hempty d hdegree).le
    · exact Nat.le_succ_of_le (reverse_partial_pole ht hempty d hdegree)
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hv := reverse_partial_coefficient_bounds R L ht I J hIJ
  rw [actualTerm, reverse_matching_coefficient R L ht, coeff_weighted_scalar,
    commonTerm, ite_eq_left hp, reverse_common_coefficient R ht, coeff_weighted_scalar]
  exact congrArg (fun a : R => (t.sign : R) * a)
    (shifted_replacements R L (doubledEnergy I) K (sourceEnergy B + 2)
      (sourceEnergy A) (d + 1) k (orientedPairs t) hp (by omega) (by omega)
      (by omega) (by omega) (by omega) hk _ hv.1 hv.2).2

/-- Extracting a Laurent coefficient commutes with the sum over Wick matchings. -/
private theorem wickCoeff_list_sum (P : List (LaurentPolynomial R)) (k : ℤ) :
    P.sum.coeff k = (P.map fun p => p.coeff k).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, List.map_cons]

private theorem productPolynomial_coeff_of_terms (L d : ℕ) (A B : List SourceIndex)
    (I J : Finset ℕ) (k : ℤ)
    (h : ∀ t ∈ Matching.terms A B,
      (actualTerm R L d t I J).coeff k = (commonTerm R L d t I J).coeff k) :
    (productPolynomial R L d A B I J).coeff k =
      (((Matching.terms A B).map fun t => commonTerm R L d t I J).sum).coeff k := by
  rw [productPolynomial_eq_sum, wickCoeff_list_sum, wickCoeff_list_sum]
  simp only [List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left h)

/-- When the multiplier cancels every pole at a specified coefficient, the signed
commutator vanishes at that coefficient. The two products use opposite normal orders. -/
theorem weighted_matrix_locality_of_terms (L d : ℕ) (A B I J : Index L) (k : ℤ)
    (hforward : ∀ t ∈ Matching.terms (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k)
    (hreverse : ∀ t ∈ Matching.terms (B.val.sort.map Sum.inr) (A.val.sort.map Sum.inl),
      (actualTerm R L d t I.val J.val).coeff k = (commonTerm R L d t I.val J.val).coeff k) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff k -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff k = 0 := by
  let u : ℤˣ := (-1) ^ (A.val.sort.length * B.val.sort.length)
  have h : (productPolynomial R L d (A.val.sort.map Sum.inl) (B.val.sort.map Sum.inr)
      I.val J.val).coeff k = u • (productPolynomial R L d (B.val.sort.map Sum.inr)
      (A.val.sort.map Sum.inl) I.val J.val).coeff k := by
    rw [productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hforward,
      productPolynomial_coeff_of_terms R _ _ _ _ _ _ _ hreverse]
    simpa only [u, Units.smul_def, AddMonoidAlgebra.coeff_smul_apply] using
      congrArg (fun p : LaurentPolynomial R => p.coeff k)
        (common_sum_exchange R L d A.val.sort B.val.sort I.val J.val)
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hC : (dualSign J.val : LaurentPolynomial R) = LaurentPolynomial.C (dualSign J.val : R) :=
    by simp
  rw [hC] at h
  simp only [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add] at h
  let e : R := (dualSign J.val : R)
  have hs : e * e = 1 := by
    simpa only [e, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  let a := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L A * constantMatrix R L B) I J).coeff k
  let b := ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L B * scaledMatrix R L A) I J).coeff k
  change e * a = u • (e * b) at h
  change a - u • b = 0
  apply sub_eq_zero.mpr
  calc
    a = e * (e * a) := by rw [← mul_assoc, hs, one_mul]
    _ = e * (u • (e * b)) := by rw [h]
    _ = u • b := by
      simp only [Units.smul_def, zsmul_eq_mul]
      calc
        _ = (u : ℤ) * ((e * e) * b) := by ring
        _ = _ := by rw [hs, one_mul]

/-- The residue of the two ordered fermion fields at every even Laurent exponent in
the cutoff window. Exponent `2 * j` corresponds to the bivariate coefficient with
paper shift `s = -j-1`. -/
theorem shifted_weighted_matrix_residue (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hdegree : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hw : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val)
    (hcut : doubledEnergy I.val + K + sourceEnergy B.val.sort + 2 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
        (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
          (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let x := (scaledMatrix R L A * constantMatrix R L B) I J
  let y := (constantMatrix R L B * scaledMatrix R L A) I J
  let u : ℤˣ := (-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)
  let t := LaurentPolynomial.T (R := R) 2 - 1
  let f (a : ℕ) := t ^ a * x - LaurentPolynomial.C ((u : ℤ) : R) * (t ^ a * y)
  have hcoeff (a : ℕ) (k : ℤ) :
      (f a).coeff k = (t ^ a * x).coeff k - u • (t ^ a * y).coeff k := by
    simp only [f, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, Units.smul_def, zsmul_eq_mul]
  have hmul : t * f d = f (d + 1) := by
    dsimp only [f]
    rw [pow_succ]
    ring
  have hlocal (k : ℤ) (hk : |k| ≤ K) : (t * f d).coeff k = 0 := by
    rw [hmul, hcoeff]
    apply weighted_matrix_locality_of_terms R L (d + 1) A B I J k
    · intro m hm
      exact forward_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
    · intro m hm
      exact reverse_actualTerm_local R L K hm d hdegree hw I.val J.val hIJ hcut k (abs_le.mp hk)
  have he := VPVNP.Crossing.even_coeff_eq_zero_coeff (f d) (K : ℤ) hlocal j hj
  rw [hcoeff, hcoeff] at he
  exact he.trans (weighted_matrix_residue R L A B I J d hdegree hw hIJ (by omega))

end Crossing

open Lemmata.FockCircuits
open Lemmata.FockCircuits.FiniteIdentity
namespace Crossing

private def mapTerm {α β : Type*} (f : α → β) (t : Matching.Term α) : Matching.Term β :=
  ⟨t.sign, t.pairs.map (Prod.map f f), t.remaining.map f⟩

private lemma map_terms {α β : Type*} (f : α → β) (A B : List α) :
    (Matching.terms A B).map (mapTerm f) = Matching.terms (A.map f) (B.map f) := by
  induction A generalizing B with
  | nil => simp [Matching.terms, mapTerm]
  | cons a A ih =>
    simp only [List.map_cons, Matching.terms, List.map_append, List.map_map,
      List.map_flatten, List.map_ofFn]
    congr 1
    · rw [← ih]
      simp only [List.map_map]
      rfl
    · apply congrArg List.flatten
      rw [List.ofFn_congr (List.length_map (f := f) (as := B)).symm]
      apply congrArg List.ofFn
      funext j
      simp only [Function.comp_def, Fin.val_cast, List.map_map, List.eraseIdx_map,
        ← ih, Fin.getElem_fin, List.getElem_map, List.length_map]
      rfl

private theorem reverseFullSum_eq_swapped (R : Type*) [CommRing R] (A B : List ℕ) :
    reverseFullSum R A B =
      fullMatchingSum R
        (Matching.crossGamma R fun m n => (Fock.contractionCoefficient m n : R))
        (Matching.terms (B.map Sum.inl) (A.map Sum.inr)) := by
  let flip : SourceIndex → SourceIndex := Sum.elim Sum.inr Sum.inl
  have h := map_terms flip (B.map Sum.inr) (A.map Sum.inl)
  have hB : (B.map Sum.inr).map flip = B.map Sum.inl := by simp [flip, List.map_map]
  have hA : (A.map Sum.inl).map flip = A.map Sum.inr := by simp [flip, List.map_map]
  rw [hB, hA] at h
  rw [reverseFullSum, ← h, fullMatchingSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, mapTerm, List.map_eq_nil_iff]
  split_ifs
  · unfold Matching.coefficient
    congr 1
    unfold orientedPairs
    simp only [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro p hp
    obtain ⟨hl, hr⟩ := Matching.pair_mem_sources ht hp
    obtain ⟨n, _, hn⟩ := List.mem_map.mp hl
    obtain ⟨m, _, hm⟩ := List.mem_map.mp hr
    have he : p = (Sum.inr n, Sum.inl m) := Prod.ext hn.symm hm.symm
    rw [he]
    rfl
  · rfl

/-- Transposing the two operator-source labels gives the sign from reflecting
the variable difference and exchanging the two fermionic blocks. -/
theorem matrix_vacuum_exchange (R : Type*) [CommRing R] (L : ℕ) (A B : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort) :
    matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B =
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((-1 : R) ^ (d + 1) * matrix R L (Pi.single B 1) ⟨∅, by simp⟩ A) := by
  rw [matrix_single_vacuum_eq_fullMatchingSum, matrix_single_vacuum_eq_fullMatchingSum,
    fullMatchingSum_exchange R _ _ d hd, reverse_fullMatchingSum R _ _ d hd,
    reverseFullSum_eq_swapped]

end Crossing

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity

variable (R : Type*) [CommRing R]

section
open LaurentPolynomial

/-- Inverting the Laurent variable reflects the pole-clearing multiplier. -/
private theorem invert_multiplier (d : ℕ) :
    invert ((T (R := R) 2 - 1) ^ d) = (-1) ^ d * T (-(2 * (d : ℤ))) * (T 2 - 1) ^ d := by
  have ht : T (R := R) (-2) * T 2 = 1 := by rw [← T_add]; norm_num
  have h : T (R := R) (-2) - 1 = -1 * T (-2) * (T 2 - 1) := by
    rw [neg_one_mul, neg_mul, mul_sub, mul_one, ht]
    ring
  simp only [map_pow, map_sub, invert_T, map_one]
  rw [h, mul_pow, mul_pow, T_pow]
  congr 2
  ring_nf

private theorem shift_coeff (f : LaurentPolynomial R) (n j : ℤ) :
    (T n * f).coeff j = f.coeff (j - n) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply]
  simp [sub_eq_add_neg, add_comm]

/-- For equal external energy, the Laurent powers of the two fields in a matrix-product
entry add to minus the sum of the two source energies. Swapping the source whose Laurent
variable is recorded reflects the index about `-1`. -/
private theorem reflected_term (w W x y : ℤ) (d : ℕ) (s : ℤ) (v : R)
    (hd : 2 * (d : ℤ) + 2 = w + W) (hxy : x + y = -(w + W)) :
    ((T (R := R) 2 - 1) ^ d * (C v * T x)).coeff (2*s) =
      (-1) ^ d * ((T (R := R) 2 - 1) ^ d * (C v * T y)).coeff (-2*s-2) := by
  have h := invert_multiplier (R := R) d
  have ht : T (R := R) (-(2*(d:ℤ))) * T (-y) = T 2 * T x := by
    rw [← T_add, ← T_add]
    congr 1
    omega
  have he : invert ((T (R := R) 2 - 1) ^ d * (C v * T y)) =
      C ((-1 : R) ^ d) * (T 2 * ((T 2 - 1) ^ d * (C v * T x))) := by
    simp only [map_mul, h, invert_C, invert_T]
    rw [map_pow, map_neg, map_one]
    calc
      _ = (-1) ^ d * ((T (R := R) 2 - 1) ^ d * C v) *
          (T (-(2*(d:ℤ))) * T (-y)) := by ring
      _ = _ := by rw [ht]; ring
  have hec := congrArg (fun f : LaurentPolynomial R => f.coeff (2*s+2)) he
  simp only [invert_apply, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_zero, zero_add, shift_coeff] at hec
  rw [show -(2 * s + 2) = -2*s - 2 by ring, add_sub_cancel_right] at hec
  simp only [LaurentPolynomial.single_eq_C] at hec
  have hs : (-1 : R) ^ d * (-1) ^ d = 1 := by rw [← mul_pow]; simp
  rw [hec, ← mul_assoc ((-1 : R) ^ d), hs, one_mul]


end
private theorem reflect_mode_mul_constant (c c' : R) (e : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T (R := R) e) * LaurentPolynomial.C c' =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul]
  ring

private theorem reflect_constant_mul_mode (c c' : R) (e : ℤ) :
    LaurentPolynomial.C c * (LaurentPolynomial.C c' * LaurentPolynomial.T (R := R) e) =
      LaurentPolynomial.C (c*c') * LaurentPolynomial.T e := by
  rw [map_mul, mul_assoc]



/-- Switching the field that carries the Laurent variable reflects the selected
coefficient and interchanges the two ordered products. -/
private theorem forward_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = doubledEnergy A.val + doubledEnergy B.val)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (doubledEnergy A.val) (doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

private theorem reverse_matrix_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = doubledEnergy A.val + doubledEnergy B.val)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (-1) ^ d * ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) := by
  classical
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    scaledMatrix_eq_monomial, constantMatrix, reflect_mode_mul_constant, reflect_constant_mul_mode]
  apply Finset.sum_congr rfl
  intro K _
  exact reflected_term R (doubledEnergy A.val) (doubledEnergy B.val) _ _ d j _ (by omega) (by omega)

/-- The Laurent coefficient of the signed commutator at `2j` in orientation `(A,B)`
is the coefficient at `2(-j - 1)` in the opposite orientation, up to the explicit sign. -/
theorem commutator_reflect (L d : ℕ) (A B I J : Index L) (j : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      -(((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) • ((-1 : R) ^ d)) *
      (((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L B * constantMatrix R L A) I J).coeff (2 * (-j - 1)) -
        ((-1 : ℤˣ) ^ (B.val.sort.length * A.val.sort.length)) •
          ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L A * scaledMatrix R L B) I J).coeff (2 * (-j - 1))) := by
  rw [sourceEnergy_sort, sourceEnergy_sort] at hd
  rw [forward_matrix_reflect R L d A B I J j hd hIJ, reverse_matrix_reflect R L d A B I J j hd hIJ,
    show 2 * (-j - 1) = -2 * j - 2 by ring, Nat.mul_comm (B.val.sort (· ≤ ·)).length (A.val.sort (· ≤ ·)).length]
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (scaledMatrix R L B * constantMatrix R L A) I J).coeff (-2 * j - 2) = a
  generalize ((LaurentPolynomial.T (R := R) 2 - 1) ^ d *
    (constantMatrix R L A * scaledMatrix R L B) I J).coeff (-2 * j - 2) = b
  generalize (A.val.sort (· ≤ ·)).length * (B.val.sort (· ≤ ·)).length = n
  have hs : (-1 : R)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : R) ^ d * b * (Eq.symm hs)


/-- The shifted coefficient identity in both orientations of the input blocks. A single
cutoff suffices for exponent `2 * j` and its reflected exponent `2 * (-j - 1)`. -/
theorem shifted_weighted_matrix_residue_all (L K : ℕ) (A B I J : Index L) (d : ℕ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hIJ : doubledEnergy I.val = doubledEnergy J.val)
    (hcut : doubledEnergy I.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (j : ℤ) (hj : |2 * j| ≤ K) :
    ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (scaledMatrix R L A * constantMatrix R L B) I J).coeff (2 * j) -
      ((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length)) •
        ((LaurentPolynomial.T (R := R) 2 - 1) ^ d * (constantMatrix R L B * scaledMatrix R L A) I J).coeff (2 * j) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  by_cases h : sourceEnergy A.val.sort ≤ sourceEnergy B.val.sort
  · exact shifted_weighted_matrix_residue R L K A B I J d hd h hIJ (by omega) j hj
  rw [commutator_reflect R L d A B I J j hd hIJ]
  have hba : 2 * d + 2 = sourceEnergy B.val.sort + sourceEnergy A.val.sort := by omega
  have hj' : |2 * (-j - 1)| ≤ (K+2 : ℕ) := by
    have := abs_le.mp hj
    exact abs_le.mpr (by omega)
  rw [shifted_weighted_matrix_residue R L (K + 2) B A I J d hba (by omega) hIJ (by omega) (-j - 1) hj',
    VPVNP.Crossing.matrix_vacuum_exchange R L A B d hd]
  simp only [Units.smul_def, zsmul_eq_mul, pow_succ (-1 : R) d]
  ring

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ShiftedModeIdentity.lean
section

/-!
# Matrix identity for shifted fermionic crossing

Each summand in the coefficient extracted in Appendix B is the product of
two finite matrices supported on opposite energy shifts. We recover these
matrices from the shifted residue, with one summand for each term of
`(z - w)^d`. The result is valid also between states of unequal energy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators
open LaurentPolynomial

variable (R : Type*) [CommRing R]

/-- Opposite-order fermionic modes recover the vacuum pairing times the
identity matrix, at any shift inside the enlarged cutoff. -/
theorem shifted_operator_identity (L K : ℕ) (A B I J : Index L) (d : ℕ) (s : ℤ)
    (hd : 2 * d + 2 = sourceEnergy A.val.sort + sourceEnergy B.val.sort)
    (hcut : doubledEnergy J.val + K + max (sourceEnergy A.val.sort) (sourceEnergy B.val.sort) + 4 ≤ 2 * L)
    (hs : |-2 * s - 2| ≤ K) :
    (∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
      (let q := 2 * s + (doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
       (diagonal R L (-q) (Pi.single A 1) * diagonal R L q (Pi.single B 1)) I J -
         (-1 : R) ^ (A.val.sort.length * B.val.sort.length) *
           (diagonal R L q (Pi.single B 1) * diagonal R L (-q) (Pi.single A 1)) I J)) =
      (if I = J then (1 : R) else 0) * matrix R L (Pi.single A 1) ⟨∅, by simp⟩ B := by
  let energy : Index L → ℤ := fun i => doubledEnergy i.val
  let aMat := matrix R L (Pi.single A 1)
  let bMat := matrix R L (Pi.single B 1)
  have hA : energyField energy (doubledEnergy A.val) aMat = scaledMatrix R L A := by
    apply Matrix.ext
    intro i j
    exact (scaledMatrix_eq_monomial R L A i j).symm
  have hB : bMat.map C = constantMatrix R L B := rfl
  by_cases hij : doubledEnergy I.val = doubledEnergy J.val
  · have hgrade : energy I = energy J := congrArg Nat.cast hij
    have hdegree : 2 * (d : ℤ) + 2 = (doubledEnergy A.val : ℤ) + doubledEnergy B.val := by
      simp only [sourceEnergy_sort] at hd
      omega
    have readout := shifted_supercommutator_readout energy aMat bMat
      (doubledEnergy A.val) (doubledEnergy B.val) s
      ((-1 : R) ^ (A.val.sort.length * B.val.sort.length)) d hdegree I J hgrade
    rw [hA, hB] at readout
    have hidx : 2 * (-s - 1) = -2 * s - 2 := by ring
    have hres := shifted_weighted_matrix_residue_all R L K A B I J d hd hij
      (by omega) (-s - 1) (hidx ▸ hs)
    rw [hidx] at hres
    apply readout.symm.trans
    simpa only [Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] using hres
  · have hne : I ≠ J := fun e => hij (congrArg (fun x : Index L => doubledEnergy x.val) e)
    have hgrade : energy I ≠ energy J := by dsimp [energy]; omega
    simp only [hne, ↓reduceIte, zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    let q : ℤ := 2 * s + (doubledEnergy B.val : ℤ) - 2 * (a : ℕ)
    have hforward := opposite_modes_off_energy energy aMat bMat (-q) I J hgrade
    have hreverse := opposite_modes_off_energy energy bMat aMat q I J hgrade
    rw [neg_neg] at hforward
    change _ * ((energyMode energy aMat (-q) * energyMode energy bMat q) I J -
      _ * (energyMode energy bMat q * energyMode energy aMat (-q)) I J) = _
    rw [hforward, hreverse, mul_zero, sub_zero, mul_zero]

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ShiftedFactorization.lean
section

/-!
# The two energy cutoffs in the shifted crossing

Appendix B of *VP and VNP differ over every field* extracts `[z^(-s-1) w^s]`
from a product of two normally ordered fermionic fields times `(z-w)^L`.
On the exterior basis of occupation states in the first `N` modes, the two orders
of the product give different finite matrix factorizations over the integers.
All energy variables are doubled to keep track of the half-integral mode energies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {N : ℕ}

/-- An exterior basis state specified by the occupied modes among the first `N` modes. -/
abbrev Occupation (N : ℕ) := Finset (Fin N)

/-- Twice the energy of an occupation state, obtained by summing `2 * r + 1` over its occupied
modes. -/
def doubledEnergy (input : Occupation N) : ℤ := ∑ r ∈ input, (2 * (r.val : ℤ) + 1)

/-- One creation or annihilation term in a divided derivative of a fermionic field on the first
`N` modes. -/
structure FieldTerm (N : ℕ) where
  /-- The mode whose occupation is changed by this field term. -/
  mode : Fin N
  /-- Selects creation when true and annihilation when false. -/
  create : Bool
  /-- The order of the divided derivative applied to this field term. -/
  derivative : ℕ

namespace FieldTerm

/-- Laurent exponent after the divided derivative. -/
def exponent (f : FieldTerm N) : ℤ :=
  (if f.create then (f.mode.val : ℤ) else -f.mode.val - 1) - f.derivative

/-- The doubled source weight `2 * derivative + 1` contributed by this field term. -/
def weight (f : FieldTerm N) : ℤ := 2 * (f.derivative : ℤ) + 1

/-- The integer coefficient of the divided derivative on the chosen mode, including the sign
from differentiating an annihilation term. -/
def derivativeCoefficient (f : FieldTerm N) : ℤ :=
  if f.create then f.mode.val.choose f.derivative else
    (-1) ^ f.derivative * ((f.mode.val + f.derivative).choose f.derivative : ℤ)

/-- The signed exterior creation or deletion, with the divided derivative coefficient. -/
def matrix (f : FieldTerm N) : Matrix (Occupation N) (Occupation N) ℤ := fun out input =>
  let scalar := f.derivativeCoefficient *
    (-1 : ℤ)^((input.filter (· < f.mode)).card)
  if f.create then
    if f.mode ∉ input ∧ out = insert f.mode input then scalar else 0
  else
    if f.mode ∈ input ∧ out = input.erase f.mode then scalar else 0

end FieldTerm

private def Shifted (A : Matrix (Occupation N) (Occupation N) ℤ) (t : ℤ) : Prop :=
  ∀ out input, A out input ≠ 0 → doubledEnergy out = doubledEnergy input + t

private theorem shifted_term (f : FieldTerm N) : Shifted f.matrix (2*f.exponent+f.weight) := by
  intro out input hn
  cases hc : f.create with
  | false =>
    have h : f.mode ∈ input ∧ out = input.erase f.mode := by
      by_contra h
      exact hn (by simp [FieldTerm.matrix, hc, h])
    obtain ⟨hm, rfl⟩ := h
    have he := Finset.sum_erase_add input (fun r : Fin N => 2 * (r.val : ℤ) + 1) hm
    simp [doubledEnergy, FieldTerm.exponent, FieldTerm.weight, hc]
    omega
  | true =>
    have h : f.mode ∉ input ∧ out = insert f.mode input := by
      by_contra h
      exact hn (by simp [FieldTerm.matrix, hc, h])
    obtain ⟨hm, rfl⟩ := h
    simp [doubledEnergy, FieldTerm.exponent, FieldTerm.weight, hc, Finset.sum_insert hm]
    omega

private theorem shifted_mul {A B : Matrix (Occupation N) (Occupation N) ℤ} {r s : ℤ}
    (ha : Shifted A r) (hb : Shifted B s) : Shifted (A * B) (r+s) := by
  intro out input hn
  by_contra he
  apply hn
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hak : A out k = 0
  · simp [hak]
  by_cases hbk : B k input = 0
  · simp [hbk]
  exact False.elim <| he (by have := ha _ _ hak; have := hb _ _ hbk; omega)

private theorem shifted_word (l : List (FieldTerm N)) :
    Shifted (l.map FieldTerm.matrix).prod ((l.map (fun f => 2*f.exponent+f.weight)).sum) := by
  induction l with
  | nil =>
    intro out input hn
    by_cases h : out = input
    · simp [h]
    · exact False.elim (hn (by simp [h]))
  | cons f l ih => simpa using shifted_mul (shifted_term f) ih

/-- Move creations left and deletions right, preserving the order within each group. -/
def normalOrder (l : List (FieldTerm N)) : List (FieldTerm N) :=
  l.filter FieldTerm.create ++ l.filter (fun f => !f.create)

private theorem normalOrder_sum (l : List (FieldTerm N)) (a : FieldTerm N → ℤ) :
    ((normalOrder l).map a).sum = (l.map a).sum := by
  simp only [normalOrder, List.map_append, List.sum_append]
  induction l with
  | nil => simp
  | cons f l ih =>
    cases h : f.create <;> simp [h, add_assoc, add_left_comm, ih]

private theorem sum_delta (l : List (FieldTerm N)) :
    (l.map (fun f => 2*f.exponent+f.weight)).sum =
      2 * (l.map FieldTerm.exponent).sum + (l.map FieldTerm.weight).sum := by
  induction l with
  | nil => simp
  | cons f l ih => simp [ih]; omega

/-- The permutation and derivative weights affect the values of entries, while
every supported entry changes energy by the exponent plus the source weight. -/
theorem normal_word_homogeneous (l : List (FieldTerm N)) (scalar : ℤ)
    (out input : Occupation N)
    (hn : scalar * ((normalOrder l).map FieldTerm.matrix).prod out input ≠ 0) :
    doubledEnergy out = doubledEnergy input +
      2 * (l.map FieldTerm.exponent).sum + (l.map FieldTerm.weight).sum := by
  have hm : ((normalOrder l).map FieldTerm.matrix).prod out input ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hs := shifted_word (normalOrder l) out input hm
  rw [normalOrder_sum, sum_delta] at hs
  omega

/-- A coefficient of a sum of normally ordered words with the same source
weight is homogeneous on the exterior basis. -/
theorem normal_coefficient_homogeneous {A : Type*} [Fintype A]
    (words : A → List (FieldTerm N)) (scalar : A → ℤ) (b h : ℤ)
    (hw : ∀ k, ((words k).map FieldTerm.weight).sum = h)
    (out input : Occupation N)
    (hn : (∑ k : A, if ((words k).map FieldTerm.exponent).sum = b then
      scalar k * ((normalOrder (words k)).map FieldTerm.matrix).prod out input else 0) ≠ 0) :
    doubledEnergy out = doubledEnergy input + 2*b + h := by
  by_contra he
  apply hn
  apply Finset.sum_eq_zero
  intro k _
  split
  next hb =>
    by_contra hk
    exact he (by simpa [hb, hw] using normal_word_homogeneous (words k) (scalar k) out input hk)
  next => rfl

/-- Exponent of the normal-ordering sign: each deletion crosses the creations to
its right. -/
def normalInversions : List (FieldTerm N) → ℕ
  | [] => 0
  | f :: l => (if f.create then 0 else (l.filter FieldTerm.create).length) + normalInversions l

private def fieldWord {m : ℕ} (D : Fin m → ℕ) (k : Fin m → Bool × Fin N) :
    List (FieldTerm N) :=
  List.ofFn fun a => ⟨(k a).2, (k a).1, D a⟩

/-- Coefficient of the normally ordered product of the divided derivatives of
orders `D 0, …, D (m-1)`, truncating the modes to `Fin N`. -/
def normalBlock {m : ℕ} (D : Fin m → ℕ) (b : ℤ) :
    Matrix (Occupation N) (Occupation N) ℤ := fun out input =>
  ∑ k : Fin m → Bool × Fin N, let l := fieldWord D k
    if (l.map FieldTerm.exponent).sum = b then
      (-1 : ℤ)^(normalInversions l) * ((normalOrder l).map FieldTerm.matrix).prod out input
    else 0

/-- The coefficient `[z^b] Y_D` changes doubled energy by precisely
`2b + ∑ᵢ(2Dᵢ+1)` whenever its matrix entry is nonzero. -/
theorem normalBlock_homogeneous {m : ℕ} (D : Fin m → ℕ) (b : ℤ)
    (out input : Occupation N) (hn : normalBlock D b out input ≠ 0) :
    doubledEnergy out = doubledEnergy input + 2*b + ∑ j, (2*(D j : ℤ)+1) := by
  apply normal_coefficient_homogeneous (fieldWord D) (fun k => (-1 : ℤ)^normalInversions (fieldWord D k))
    b (∑ j, (2*(D j : ℤ)+1)) _ out input hn
  intro k
  simp [fieldWord, List.map_ofFn, List.sum_ofFn, FieldTerm.weight, Function.comp_def]

variable {S I J : Type*} [Fintype S] (energy : S → ℤ)

/-- A coefficient of exponent `b` for a block of doubled energy `h` changes doubled
energy by `2*b+h`. -/
def ModeHomogeneous (h : ℤ) (Y : ℤ → Matrix S S ℤ) : Prop :=
  ∀ b out input, Y b out input ≠ 0 → energy out = energy input + 2 * b + h

/-- The states whose specified energy is at most `E`. -/
abbrev Cutoff (E : ℤ) := {p : S // energy p ≤ E}

/-- The coefficient of `z^(L-a) w^a` in `(z-w)^L`. -/
def multiplier (L a : ℕ) : ℤ := (-1) ^ a * L.choose a

/-- The power `-s - 1 - L + a` required from the first field after choosing `z^(L-a) * w^a` in
the multiplier. -/
def firstExponent (L : ℕ) (s : ℤ) (a : Fin (L+1)) : ℤ := -s - 1 - L + a.val

/-- The power `s - a` required from the second field after choosing the term of degree `a` in
`w` in the multiplier. -/
def secondExponent (s : ℤ) {L : ℕ} (a : Fin (L+1)) : ℤ := s - a.val

/-- Expanding the polynomial multiplier into individual signed binomial weights. -/
theorem multiplier_expansion (z w : ℤ) (L : ℕ) :
    (z - w)^L = ∑ a : Fin (L+1), multiplier L a.val * z^(L-a.val) * w^a.val := by
  rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [multiplier, neg_eq_neg_one_mul w, mul_pow]
  ring

/-- Number of coordinates in either finite factorization. -/
theorem coordinateCount (L : ℕ) (B : ℤ) :
    Fintype.card (Fin (L+1) × Cutoff energy B) = (L+1) * Fintype.card (Cutoff energy B) := by
  simp

private theorem sum_restrict {B : ℤ} (f : S → ℤ)
    (hf : ∀ x, B < energy x → f x = 0) :
    ∑ x : S, f x = ∑ x : Cutoff energy B, f x.val := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : S => energy x ≤ B)
    (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  apply hf
  simpa using hx

/-- Two factorizations of the signed coefficient, with an integral factor on each side
of the two respective cuts. The finite coordinate types include the binomial index
and the intermediate occupation state. -/
def HasShiftedFactorizations (H E s : ℤ) (m L : ℕ)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ) : Prop :=
    ∃ (p : Fin (L+1) × Cutoff energy (E+H+2*s) → I → Cutoff energy E → ℤ)
      (q : Fin (L+1) × Cutoff energy (E+H+2*s) → J → Cutoff energy E → ℤ)
      (r : Fin (L+1) × Cutoff energy (E+H-2*s) → I → Cutoff energy E → ℤ)
      (t : Fin (L+1) × Cutoff energy (E+H-2*s) → J → Cutoff energy E → ℤ),
    ∀ (i : I) (j : J) (out input : Cutoff energy E),
      (∑ a : Fin (L+1), multiplier L a.val *
        ((X i (firstExponent L s a) * Y j (secondExponent s a)) out.val input.val -
          (-1 : ℤ)^(m*m) *
            (Y j (secondExponent s a) * X i (firstExponent L s a)) out.val input.val)) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

/-- For `[z^(-s-1) w^s]`, the first product has the intermediate bound
`E+H+2*s` in doubled energy, and the reversed product has `E+H-2*s`.
The two product-coordinate types display both exact integer factorizations. -/
theorem shiftedBlockFactorization (h h' H E s : ℤ) (m L : ℕ)
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ)
    (hX : ∀ i, ModeHomogeneous energy h (X i))
    (hY : ∀ j, ModeHomogeneous energy h' (Y j)) :
    HasShiftedFactorizations energy H E s m L X Y := by
  classical
  refine ⟨fun v i out => multiplier L v.1.val * X i (firstExponent L s v.1) out.val v.2.val,
    fun v j input => Y j (secondExponent s v.1) v.2.val input.val,
    fun v i input => -(multiplier L v.1.val * (-1 : ℤ)^(m*m)) *
      X i (firstExponent L s v.1) v.2.val input.val,
    fun v j out => Y j (secondExponent s v.1) out.val v.2.val, ?_⟩
  intro i j out input
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hf {x : S} (hx : E+H+2*s < energy x) :
      Y j (secondExponent s a) x input.val = 0 := by
    by_contra hn
    have := hY j _ _ _ hn
    have := input.property
    simp only [secondExponent] at *
    omega
  have hr {x : S} (hx : E+H-2*s < energy x) :
      X i (firstExponent L s a) x input.val = 0 := by
    by_contra hn
    have := hX i _ _ _ hn
    have := input.property
    have := a.isLt
    simp only [firstExponent] at *
    omega
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sub,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [sum_restrict energy _ (fun x hx => by rw [hf hx]; ring),
    sum_restrict energy _ (fun x hx => by rw [hr hx]; ring),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

/-- Apply the two distinct finite cut factorizations directly to the signed coefficient
of the concrete normally ordered field products. The two lists of derivative orders
have the same length and their doubled source energies are constant in this block. -/
theorem normalBlock_factorization (N m L : ℕ) (h h' H E s : ℤ)
    (D : I → Fin m → ℕ) (D' : J → Fin m → ℕ)
    (hD : ∀ i, (∑ a, (2*(D i a : ℤ)+1)) = h)
    (hD' : ∀ j, (∑ a, (2*(D' j a : ℤ)+1)) = h')
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H) :
    HasShiftedFactorizations (doubledEnergy (N := N)) H E s m L
      (fun i => normalBlock (D i)) (fun j => normalBlock (D' j)) := by
  apply shiftedBlockFactorization _ h h' _ _ _ _ _ hL hh hh'
  · intro i b out input hn
    simpa only [hD i] using normalBlock_homogeneous (D i) b out input hn
  · intro j b out input hn
    simpa only [hD' j] using normalBlock_homogeneous (D' j) b out input hn

/-- Integer rank factorizations give the same bound after passage to any field. -/
theorem factorization_rank {R X Y K : Type*} [Field R] [Fintype K] [Fintype Y]
    (p : K → X → ℤ) (q : K → Y → ℤ) :
    Matrix.rank (fun (x : X) (y : Y) => (↑(∑ k : K, p k x * q k y) : R)) ≤
      Fintype.card K := by
  let A : Matrix X K R := fun x k => p k x
  let B : Matrix K Y R := fun k y => q k y
  have eqm : (fun (x : X) (y : Y) => (↑(∑ k : K, p k x * q k y) : R) : Matrix X Y R) =
      A * B := by
    ext x y
    change (↑(∑ k : K, p k x * q k y) : R) = ∑ k : K, A x k * B k y
    simp [A, B]
  rw [eqm]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ShiftedBlockCuts.lean
section

/-!
# From shifted Fock modes to the two crossing factorizations

The tensor in a fixed source block is its integral vacuum pairing times the
Kronecker delta on the exterior-state indices. Its two summands factor through
energy cutoffs differing by twice the coefficient shift in doubled-energy units.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {S I J : Type*} [Fintype S]

/-- An integral four-index tensor written as the sum of two cut factorizations,
with the source block's binomial index included in each coordinate set. -/
def ShiftedBlockCuts (energy : S → ℤ) (H E s : ℤ) (d : ℕ)
    (C : I → J → ℤ) [DecidableEq S] : Prop :=
  ∃ (p : Fin (d + 1) × Cutoff energy (E + H + 2 * s) → I → Cutoff energy E → ℤ)
    (q : Fin (d + 1) × Cutoff energy (E + H + 2 * s) → J → Cutoff energy E → ℤ)
    (r : Fin (d + 1) × Cutoff energy (E + H - 2 * s) → I → Cutoff energy E → ℤ)
    (t : Fin (d + 1) × Cutoff energy (E + H - 2 * s) → J → Cutoff energy E → ℤ),
    ∀ i j (out input : Cutoff energy E),
      C i j * (if out = input then 1 else 0) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

omit [Fintype S] in
/-- A matrix entry in its energy-difference diagonal has exactly the specified
change of energy, including for negative shifts. -/
private theorem homogeneous_energyMode (energy : S → ℤ) (A : Matrix S S ℤ) (h : ℤ) :
    ModeHomogeneous energy h (fun b => energyMode energy A (2 * b + h)) := by
  intro b out input hn
  by_cases he : energy out - energy input = 2 * b + h
  · omega
  · exact (hn (by simp [energyMode, he])).elim

/-- Apply the two finite cut bounds to an energy-mode residue identity. -/
theorem shiftedBlockCuts_of_modes [DecidableEq S] (energy : S → ℤ)
    (h h' H E s : ℤ) (m d : ℕ) (hdeg : 2 * (d : ℤ) + 2 = h + h')
    (hh : h ≤ H) (hh' : h' ≤ H) (X : I → Matrix S S ℤ)
    (Y : J → Matrix S S ℤ) (C : I → J → ℤ)
    (hres : ∀ i j (out input : Cutoff energy E),
      (∑ a : Fin (d + 1), multiplier d a.val *
        (let q := 2 * s + h' - 2 * (a : ℕ)
         (energyMode energy (X i) (-q) * energyMode energy (Y j) q) out.val input.val -
           (-1 : ℤ) ^ (m * m) *
             (energyMode energy (Y j) q * energyMode energy (X i) (-q)) out.val input.val)) =
          C i j * (if out = input then 1 else 0)) :
    ShiftedBlockCuts energy H E s d C := by
  obtain ⟨p, q, r, t, hf⟩ := shiftedBlockFactorization energy h h' H E s m d
    (by omega) hh hh' (fun i b => energyMode energy (X i) (2 * b + h))
    (fun j b => energyMode energy (Y j) (2 * b + h'))
    (fun i => homogeneous_energyMode _ _ _) (fun j => homogeneous_energyMode _ _ _)
  refine ⟨p, q, r, t, ?_⟩
  intro i j out input
  rw [← hf i j out input, ← hres i j out input]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  have hfirst : 2 * firstExponent d s a + h = -(2 * s + h' - 2 * (a : ℕ)) := by
    unfold firstExponent
    omega
  have hsecond : 2 * secondExponent s a + h' = 2 * s + h' - 2 * (a : ℕ) := by
    unfold secondExponent
    omega
  rw [hfirst, hsecond]

open Lemmata.FockCircuits.FiniteIdentity

/-- The integral block tensor from the finite exterior-algebra operators in Appendix B.
All terminal states in the energy cutoff are included. -/
theorem fock_block_cuts (L K H E h h' m d : ℕ) (s : ℤ)
    (A : I → Index L) (B : J → Index L)
    (hA : ∀ i, Lemmata.FockCircuits.doubledEnergy (A i).val = h)
    (hB : ∀ j, Lemmata.FockCircuits.doubledEnergy (B j).val = h')
    (hcA : ∀ i, (A i).val.card = m) (hcB : ∀ j, (B j).val.card = m)
    (hd : 2 * d + 2 = h + h') (hh : h ≤ H) (hh' : h' ≤ H)
    (hcut : E + K + H + 4 ≤ 2 * L) (hs : |2 * (-s - 1)| ≤ K) :
    ShiftedBlockCuts (fun x : Index L => (Lemmata.FockCircuits.doubledEnergy x.val : ℤ))
      H E s d (fun i j => matrix ℤ L (Pi.single (A i) 1) ⟨∅, by simp⟩ (B j)) := by
  let energy : Index L → ℤ := fun x => Lemmata.FockCircuits.doubledEnergy x.val
  apply shiftedBlockCuts_of_modes energy h h' H E s m d (by omega) (by omega) (by omega)
    (fun i => matrix ℤ L (Pi.single (A i) 1)) (fun j => matrix ℤ L (Pi.single (B j) 1))
  intro i j out input
  have hin : Lemmata.FockCircuits.doubledEnergy input.val.val ≤ E := by
    have he : (Lemmata.FockCircuits.doubledEnergy input.val.val : ℤ) ≤ E := input.property
    exact_mod_cast he
  have hres := shifted_operator_identity ℤ L K (A i) (B j) out.val input.val d s
    (by simpa only [sourceEnergy_sort, hA, hB] using hd)
    (by simp only [sourceEnergy_sort, hA, hB]; omega)
    (by rwa [show -2 * s - 2 = 2 * (-s - 1) by ring])
  have hdiag (U : Index L) (b : ℤ) : diagonal ℤ L b (Pi.single U 1) =
      energyMode energy (matrix ℤ L (Pi.single U 1)) b := rfl
  rw [mul_comm (matrix _ _ _ _ _)]
  simpa only [Finset.length_sort, hcA, hcB, hB, multiplier, hdiag, Subtype.val_inj] using hres

end Crossing

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentPadding.lean
section

/-!
# Diagonal padding for the permanent

Section 15.1 of *VP and VNP differ over every field* pads a matrix of
indeterminates by adjoining one diagonal entry equal to one and setting all
other entries in its new row and column to zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Equiv MvPolynomial

/-- The permanent of the generic `m` by `m` matrix. -/
noncomputable def permanentPolynomial (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin m × Fin m) R :=
  Matrix.permanent (Matrix.of fun i j => X (i, j))

/-- The row-first formula used in the paper. -/
theorem permanentPolynomial_eq_sum (R : Type*) [CommSemiring R] (m : ℕ) :
    permanentPolynomial R m = ∑ π : Perm (Fin m), ∏ i, X (i, π i) := by
  exact (Matrix.permanent_transpose (Matrix.of fun i j : Fin m => X (R := R) (i, j))).symm

/-- Vertex zero is the new vertex, and `Fin.succ` embeds the old indices. -/
def permanentPadding (R : Type*) [CommRing R] (m : ℕ) :
    Projection R (Fin (m + 1) × Fin (m + 1)) (Fin m × Fin m) := fun (i, j) =>
  Fin.cases (Fin.cases (.inr 1) (fun _ => .inr 0) j)
    (fun i => Fin.cases (.inr 0) (fun j => .inl (i, j)) j) i

/-- Exactly the permutations fixing the new index survive diagonal padding. -/
theorem permanentPadding_polynomial (R : Type*) [CommRing R] (m : ℕ) :
    (permanentPadding R m).hom (permanentPolynomial R (m + 1)) = permanentPolynomial R m := by
  classical
  rw [permanentPolynomial_eq_sum, permanentPolynomial_eq_sum, map_sum,
    Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Equiv.toEmbedding_apply, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Projection.hom, permanentPadding]

end VPVNP
end Computability
end OAI

end
