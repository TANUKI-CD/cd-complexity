-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TeamLocalClockStartupExact
import OAI.Computability.BorderVNP.CrossingProfileValue
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

-- OAI/Computability/BorderVNP/ResidueEntryCircuit.lean
section

/-! # One field circuit for the variable residue-matrix entry

On a valid query, subtracting the test exponent from the extraction index
gives a nonnegative integer in each coordinate. The circuit takes the bits
of those differences, the validity flag, the two field scalars and the
guessed multiplicative-grid tuple as inputs. Neither its wiring nor its
constants depend on the pin indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize ResidueBox MvPolynomial
open scoped BigOperators Classical

/-- The three scalar inputs at the end are the validity bit, the monomial
coefficient, and the row basis element, respectively. -/
abbrev EntryInput (σ : Type*) (w : ℕ) := Option σ ⊕ (Option σ × Fin w) ⊕ Fin 3

/-- Field assignment to the variable entry circuit, with zero/one encoding of bits. -/
def entryAssignment {σ K : Type*} [Field K] {w : ℕ} (x : Option σ → Kˣ)
    (bits : Option σ → Fin w → Bool) (valid : Bool) (a b : K) : EntryInput σ w → K :=
  Sum.elim (fun i => (x i : K)) (Sum.elim (fun z => if bits z.1 z.2 then 1 else 0)
    ![if valid then 1 else 0, a, b])

variable {σ ι E K : Type*} [Field E] [Field K] [Fintype K] [Fintype ι] [Fintype σ]

/-- The ordinary polynomial evaluated on guessed field tuples and binary query data.
Inverse powers on the grid use the Fermat exponent `card Kˣ - 1`. -/
noncomputable def entryPolynomial (φ : E →+* K) (q w : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : MvPolynomial (EntryInput σ w) K :=
  C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹) *
    X (.inr (.inr 0)) * X (.inr (.inr 1)) * X (.inr (.inr 2)) *
    (∏ t, (rename Sum.inl (map φ (g t))) ^ (q-1)) *
    ∏ i, binaryPower (X (.inl i) ^ (Fintype.card Kˣ-1)) w (fun j => X (.inr (.inl (i,j))))

private theorem unit_inverse_power (x : Kˣ) : (x : K) ^ (Fintype.card Kˣ - 1) = (x : K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos (α := Kˣ))]
  exact congrArg Units.val (pow_card_eq_one (x := x))

/-- One fixed polynomial gives the actual summand for every row, column, weight,
and grid tuple. Only valid query words need to encode the difference exponent. -/
theorem eval_entryPolynomial (φ : E →+* K) (q w : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) (bits : Option σ → Fin w → Bool)
    (valid : Bool) (hv : valid = true ↔
      inShiftedBox e (sourceIndex q (k-μ)) ((q-1) * ∑ t, (g t).totalDegree))
    (hbits : valid = true → ∀ i j, bits i j = ((sourceIndex q (k-μ) i - e i).toNat).testBit j.val)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < 2^w) :
    eval (entryAssignment x bits valid (φ a) (φ b)) (entryPolynomial φ q w g) =
      pathSummand φ q g a b e μ k x := by
  let j := sourceIndex q (k-μ)
  let z := entryAssignment x bits valid (φ a) (φ b)
  have hx : z ∘ Sum.inl = fun i => (x i : K) := rfl
  have bit_eval (i : Option σ) : (eval z ∘ (fun r : Fin w => X (Sum.inr (Sum.inl (i,r))))) =
      fun r => if bits i r then 1 else 0 := by
    funext r
    rw [Function.comp_apply, eval_X]
    rfl
  change eval z _ = _
  simp only [entryPolynomial, map_mul, map_prod, map_pow, eval_C, eval_X, eval_rename,
    ← eval₂_eq_eval_map, map_binaryPower, bit_eval]
  change _ * (if valid then 1 else 0) * φ a * φ b *
    (∏ t, eval₂ φ (z ∘ Sum.inl) (g t) ^ (q-1)) *
    (∏ i, binaryPower ((x i : K)^(Fintype.card Kˣ-1)) w (fun r => if bits i r then 1 else 0)) = _
  rw [hx]
  by_cases h : valid = true
  · have he := hv.mp h
    have hpow (i : Option σ) :
        binaryPower ((x i : K)^(Fintype.card Kˣ-1)) w (fun r => if bits i r then 1 else 0) =
        (x i : K) ^ ((e - j) i) := by
      let d := (j i - e i).toNat
      have hd : (d : ℤ) = j i - e i := Int.toNat_of_nonneg (sub_nonneg.mpr (he i).1)
      have hbound : d < 2^w := by
        have hh := (he i).2
        change j i ≤ _ at hh
        omega
      rw [unit_inverse_power, show (fun r : Fin w => if bits i r then (1 : K) else 0) =
        fun r => if d.testBit r.val then 1 else 0 from by simp only [d, j, hbits h],
        binaryPower_testBit _ _ d hbound, inv_pow, ← zpow_natCast, hd, ← zpow_neg]
      congr 1
      change -(j i - e i) = e i - j i
      omega
    simp only [hpow, h, ite_true, mul_one, pathSummand, he]
    have hm := monomialValue_mul_neg x e j
    change _ * _ * _ * _ * monomialValue x (e-j) =
      _ * (_ * monomialValue x e * _ * monomialValue x (-j))
    rw [← hm]
    ring
  · simp [h, pathSummand, mt hv.mpr h]

omit [Fintype K] in
private theorem size_product {τ J : Type*} (s : Finset J) (p : J → MvPolynomial τ K) (t : ℕ)
    (h : ∀ i ∈ s, circuitSize (p i) ≤ t) :
    circuitSize (∏ i ∈ s, p i) ≤ s.card*(t+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (circuitSize_C (σ := τ) (1 : K)).le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    have hs := ih fun j hj => h j (by simp [hj])
    have hh := h i (Finset.mem_insert_self ..)
    exact (circuitSize_binOp_le .mul ..).trans (by omega)

/-- Gate budget of the joint evaluator. It is polynomial in the chart gate
bound, the two coordinate counts and the bit widths of the field and the powers. -/
def entryGateBudget (charts coords chartSize qBits fieldBits w : ℕ) : ℕ :=
  5 + charts*(chartSize+5*qBits+1) + coords*(5*fieldBits+5*w+1)

/-- Gate count for one circuit with all exponents, both scalar factors, and the
grid point as variable inputs. -/
theorem circuitSize_entryPolynomial (φ : E →+* K) (q w s : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) :
    circuitSize (entryPolynomial φ q w g) ≤ entryGateBudget
      (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size (Fintype.card Kˣ-1).size w := by
  let A := EntryInput σ w
  have gc (t : ι) : circuitSize ((rename (Sum.inl : Option σ → A) (map φ (g t)))^(q-1)) ≤
      s+5*(q-1).size := by
    apply (circuitSize_power_le ..).trans
    apply Nat.add_le_add_right
    rw [rename_eq_aeval]
    exact (circuitSize_projection_le (fun i => Sum.inl (Sum.inl i)) _).trans
      ((circuitSize_map_le φ _).trans (hg t))
  let gprod : MvPolynomial A K := ∏ t, (rename Sum.inl (map φ (g t))) ^ (q-1)
  have hgp : circuitSize gprod ≤ Fintype.card ι * (s+5*(q-1).size+1) :=
    size_product Finset.univ _ _ (fun i _ => gc i)
  let term (i : Option σ) : MvPolynomial A K := binaryPower (X (.inl i)^(Fintype.card Kˣ-1)) w
    fun r => X (.inr (.inl (i,r)))
  have tc (i : Option σ) : circuitSize (term i) ≤ 5*(Fintype.card Kˣ-1).size+5*w := by
    let y : MvPolynomial A K := X (.inl i)^(Fintype.card Kˣ-1)
    obtain ⟨c,hc⟩ := circuitSize_spec y
    have hy : HasWire c.program y := ⟨c.output,hc⟩
    obtain ⟨u, _, v, h⟩ := binaryPower_wires c.program y hy w
      (fun r => X (.inr (.inl (i,r)))) (fun _ => hasWire_var c.program _)
    have := circuitSize_le_iff.mpr ⟨_, le_rfl, ⟨u,v⟩, h⟩
    refine this.trans (Nat.add_le_add_right ?_ _)
    simpa only [circuitSize_X, Nat.zero_add] using
      circuitSize_power_le (X (.inl i) : MvPolynomial A K) (Fintype.card Kˣ-1)
  have htp : circuitSize (∏ i, term i) ≤
      Fintype.card (Option σ) * (5*(Fintype.card Kˣ-1).size+5*w+1) :=
    size_product Finset.univ term _ (fun i _ => tc i)
  have hm (f g : MvPolynomial A K) : circuitSize (f*g) ≤ circuitSize f+circuitSize g+1 :=
    circuitSize_binOp_le .mul _ _
  change circuitSize (C _ * X _ * X _ * X _ * gprod * ∏ i, term i) ≤ _
  calc
    _ ≤ circuitSize (C _ * X _ * X _ * X _) + circuitSize gprod + 1 +
        circuitSize (∏ i, term i) + 1 := (hm ..).trans (by gcongr; exact hm ..)
    _ ≤ 3 + circuitSize gprod + 1 + circuitSize (∏ i, term i) + 1 := by
      gcongr
      apply (hm ..).trans
      simp only [circuitSize_X, Nat.add_zero]
      have h₂ := hm (C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹) * X (.inr (.inr 0)))
          (X (.inr (.inr 1)))
      have h₁ := hm (C (((Fintype.card Kˣ : K)^Fintype.card (Option σ))⁻¹)) (X (.inr (.inr 0)))
      simp only [circuitSize_C, circuitSize_X, Nat.add_zero] at h₁ h₂
      omega
    _ ≤ _ := by unfold entryGateBudget; omega

/-- The circuit selected before the row, column, or grid tuple is known computes all
their summands within the same gate bound. -/
theorem exists_entryCircuit (φ : E →+* K) (q w s : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s)
    (hwidth : (q-1) * ∑ t, (g t).totalDegree < 2^w) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w, ∃ c : Circuit K (EntryInput σ w) n,
      ∀ (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) (bits : Option σ → Fin w → Bool)
        (valid : Bool),
        (valid = true ↔ inShiftedBox e (sourceIndex q (k-μ)) ((q-1)*∑ t, (g t).totalDegree)) →
        (valid = true → ∀ i j, bits i j = ((sourceIndex q (k-μ) i - e i).toNat).testBit j.val) →
        c.eval id (entryAssignment x bits valid (φ a) (φ b)) =
          pathSummand φ q g a b e μ k x := by
  obtain ⟨c, hc⟩ := circuitSize_spec (entryPolynomial φ q w g)
  refine ⟨_, circuitSize_entryPolynomial φ q w s g hg, c, ?_⟩
  intro a b e μ k x bits valid hv hb
  let z := entryAssignment x bits valid (φ a) (φ b)
  have he : eval z c.polynomial = c.eval id z := by
    rw [Circuit.polynomial, Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  rw [← he, hc]
  exact eval_entryPolynomial φ q w g a b e μ k x bits valid hv hb hwidth

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochTangent.lean
section

/-!
# Placing tangent-plane configurations in the hyperbolic host

In spatial coordinates on the unit hyperboloid, the map from a Euclidean
plane to the hyperbolic plane is nonexpanding. A point at Euclidean radius
`s` lies at hyperbolic distance `arsinh s` along the prescribed unit-speed
geodesic. The difference is uniformly small relative to `s` at small
scales, and can be charged to the terminal hooks in Section 6.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped UpperHalfPlane Topology
open Real Filter

/-- The time coordinate over a point in the spatial plane of the hyperboloid. -/
noncomputable def timeCoord (v : ℂ) : ℝ := Real.sqrt (1 + v.re ^ 2 + v.im ^ 2)

private theorem timeCoord_sq (v : ℂ) : timeCoord v ^ 2 = 1 + v.re ^ 2 + v.im ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem timeCoord_sub_im_pos (v : ℂ) : 0 < timeCoord v - v.im := by
  have h := timeCoord_sq v
  have ht : 0 ≤ timeCoord v := Real.sqrt_nonneg _
  by_contra! hle
  have hsq := pow_le_pow_left₀ ht (show timeCoord v ≤ v.im by linarith) 2
  nlinarith only [h, hsq, sq_nonneg v.re]

/-- Spatial hyperboloid coordinates, expressed in Mathlib's upper half-plane. -/
noncomputable def tangentChart (v : ℂ) : UpperHalfPlane :=
  ⟨⟨v.re / (timeCoord v - v.im), 1 / (timeCoord v - v.im)⟩,
    one_div_pos.mpr (timeCoord_sub_im_pos v)⟩

/-- Hyperbolic cosine distance in spatial hyperboloid coordinates. -/
theorem cosh_dist_tangentChart (v w : ℂ) :
    cosh (dist (tangentChart v) (tangentChart w)) =
      timeCoord v * timeCoord w - v.re * w.re - v.im * w.im := by
  let p := timeCoord v - v.im
  let q := timeCoord w - w.im
  have hp : p ≠ 0 := (timeCoord_sub_im_pos v).ne'
  have hq : q ≠ 0 := (timeCoord_sub_im_pos w).ne'
  have h1 : v.re ^ 2 + 1 = p * (timeCoord v + v.im) := by
    dsimp [p]; nlinarith only [timeCoord_sq v]
  have h2 : w.re ^ 2 + 1 = q * (timeCoord w + w.im) := by
    dsimp [q]; nlinarith only [timeCoord_sq w]
  rw [UpperHalfPlane.cosh_dist']
  change ((v.re / p - w.re / q)^2 + (1/p)^2 + (1/q)^2) /
      (2 * (1/p) * (1/q)) = _
  field_simp
  calc
    _ = (v.re^2 + 1) * q^2 + (w.re^2 + 1) * p^2 - 2 * v.re * w.re * p * q := by ring
    _ = _ := by rw [h1, h2]; dsimp [p, q]; ring

private theorem one_add_half_sq_le_cosh {s : ℝ} (hs : 0 ≤ s) :
    1 + s ^ 2 / 2 ≤ Real.cosh s := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ s / 2 by positivity)
  have hsinh := pow_le_pow_left₀ (show 0 ≤ s / 2 by positivity) h 2
  rw [show s = 2 * (s / 2) by ring, Real.cosh_two_mul, Real.cosh_sq']
  nlinarith only [hsinh]

/-- Sending any two gadget vertices to their hyperboloid lifts cannot increase
the length of their connecting wire. -/
theorem dist_tangentChart_le (v w : ℂ) : dist (tangentChart v) (tangentChart w) ≤ dist v w := by
  have h1 := one_add_half_sq_le_cosh (dist_nonneg (x := tangentChart v) (y := tangentChart w))
  rw [cosh_dist_tangentChart] at h1
  have h2 : dist v w ^ 2 = (v.re - w.re)^2 + (v.im - w.im)^2 := by
    rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  nlinarith only [h1, h2, timeCoord_sq v, timeCoord_sq w,
    sq_nonneg (timeCoord v - timeCoord w), dist_nonneg (x := v) (y := w),
    dist_nonneg (x := tangentChart v) (y := tangentChart w)]

/-- The geodesic through the center in the spatial direction `u`. -/
noncomputable def tangentLine (u : ℂ) (s : ℝ) : UpperHalfPlane :=
  tangentChart (Real.sinh s • u)

private theorem timeCoord_smul (u : ℂ) (hu : ‖u‖ = 1) (s : ℝ) :
    timeCoord (Real.sinh s • u) = Real.cosh s := by
  have hnorm := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hnorm
  have h := timeCoord_sq (Real.sinh s • u)
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
  have hr : (u.re)^2 + (u.im)^2 = 1 := by nlinarith only [hnorm]
  rw [mul_pow, mul_pow, add_assoc 1, ← mul_add, hr, mul_one] at h
  have hpos : 0 ≤ timeCoord (Real.sinh s • u) := Real.sqrt_nonneg _
  exact (sq_eq_sq₀ hpos (Real.cosh_pos _).le).mp (h.trans (Real.cosh_sq' s).symm)

/-- The whole signed radial line is a unit-speed geodesic for the upper
half-plane metric. Both orientations of a crossing use this same line. -/
theorem dist_tangentLine (u : ℂ) (hu : ‖u‖ = 1) (r s : ℝ) :
    dist (tangentLine u r) (tangentLine u s) = |r - s| := by
  have hnorm := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hnorm
  have hr : u.re^2 + u.im^2 = 1 := by nlinarith only [hnorm]
  have hc : cosh (dist (tangentLine u r) (tangentLine u s)) = cosh (r - s) := by
    rw [tangentLine, tangentLine, cosh_dist_tangentChart, timeCoord_smul u hu,
      timeCoord_smul u hu, Real.cosh_sub]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination -Real.sinh r * Real.sinh s * hr
  apply le_antisymm
  · simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hc.le
  · simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hc.ge

/-- A gadget terminal with Euclidean spatial radius `s` and the unit-speed
geodesic terminal of radius `s` are exactly this far apart. -/
theorem tangentChart_hook (u : ℂ) (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist (tangentChart (s • u)) (tangentLine u s) = s - Real.arsinh s := by
  have hle : Real.arsinh s ≤ s := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.mpr hs
  rw [show tangentChart (s • u) = tangentLine u (Real.arsinh s) by simp [tangentLine],
    dist_tangentLine u hu, abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

/-- Any prescribed relative terminal hook allowance works throughout a
sufficiently small ball, independently of the tangent direction. -/
theorem uniform_tangent_hooks {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ u : ℂ, ‖u‖ = 1 →
      dist (tangentChart (s • u)) (tangentLine u s) ≤ η * s := by
  have hd : HasDerivAt (fun s : ℝ => s - Real.arsinh s) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).sub (Real.hasDerivAt_arsinh 0)
    simpa [Pi.sub_def] using h
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hev := ht.eventually (gt_mem_nhds hη)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ/2, by positivity, ?_⟩
  intro s hs u hu
  rw [tangentChart_hook u hu hs.1]
  rcases eq_or_lt_of_le hs.1 with h | h
  · simp [← h]
  have hd' : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos h]; linarith [hs.2]
  have he' := he hd' (show s ∈ ({0} : Set ℝ)ᶜ by simpa using h.ne')
  simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using
    (show (s - Real.arsinh s) / s ≤ η by simpa [slope, vsub_eq_sub, smul_eq_mul,
      div_eq_inv_mul] using he'.le) |> (fun hh => (div_le_iff₀ h).mp hh)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochProduct.lean
section

/-!
# Local crossings in products of hyperbolic planes

The metric is the square root of the sum of squared hyperbolic component
distances. The product chart does not increase any wire cost. At scale
`s` the distance from the image of a terminal to its specified unit-speed
geodesic is at most `η * s` for all directions simultaneously. These facts
let a single sufficiently small radius work for all the direction bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The product of upper half-planes in the paper's Riemannian product metric. -/
abbrev HyperbolicHost (I : Type*) := PiLp 2 fun _ : I => UpperHalfPlane

/-- Spatial tangent coordinates in the product host. -/
noncomputable def productChart (v : PiLp 2 fun _ : I => ℂ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => tangentChart (v i)

/-- Squared product distance is the sum of the squared hyperbolic factor distances. -/
theorem host_dist_sq (v w : HyperbolicHost I) :
    dist v w ^ 2 = ∑ i, dist (v i) (w i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The product chart contracts the lengths of all wires, including internal
control and selector cables of the fixed gadget. -/
theorem productChart_dist_le (v w : PiLp 2 fun _ : I => ℂ) :
    dist (productChart v) (productChart w) ≤ dist v w := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, host_dist_sq, PiLp.dist_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (dist_tangentChart_le (v i) (w i)) 2

/-- The angular direction of a complex vector, with a fixed unit representative at zero. -/
noncomputable def unitDirection (z : ℂ) : ℂ :=
  if z = 0 then 1 else ‖z‖⁻¹ • z

/-- Every angular representative is a unit vector. -/
theorem unitDirection_norm (z : ℂ) : ‖unitDirection z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitDirection, hz]
  · simp [unitDirection, hz]

/-- Restoring the component speed recovers the original tangent vector. -/
theorem norm_smul_unitDirection (z : ℂ) : ‖z‖ • unitDirection z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [unitDirection, hz]

/-- Follow a straight geodesic in each factor at its component speed. -/
noncomputable def productLine (v : PiLp 2 fun _ : I => ℂ) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => tangentLine (unitDirection (v i)) (t * ‖v i‖)

/-- Product geodesic distance is exactly elapsed parameter times tangent speed. -/
theorem dist_productLine (v : PiLp 2 fun _ : I => ℂ) (r s : ℝ) :
    dist (productLine v r) (productLine v s) = |r - s| * ‖v‖ := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [host_dist_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show dist (productLine v r i) (productLine v s i) =
      |r * ‖v i‖ - s * ‖v i‖| from dist_tangentLine _ (unitDirection_norm _) _ _,
    ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _), mul_pow]

/-- Uniform terminal hooks for arbitrary unit tangent directions in the full
product, including directions with vanishing components. -/
theorem uniform_product_hooks {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ v : PiLp 2 (fun _ : I => ℂ), ‖v‖ ≤ 1 →
      dist (productChart (s • v)) (productLine v s) ≤ η * s := by
  obtain ⟨h, hh, hhook⟩ := uniform_tangent_hooks hη
  refine ⟨h, hh, ?_⟩
  intro s hs v hv
  have hηs := mul_nonneg hη.le hs.1
  rw [← sq_le_sq₀ dist_nonneg hηs, host_dist_sq]
  calc
    _ ≤ ∑ i, ((η*s) * ‖v i‖)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg
      have hi := (PiLp.norm_apply_le v i).trans hv
      have hrad : s * ‖v i‖ ∈ Set.Icc (0 : ℝ) h :=
        ⟨mul_nonneg hs.1 (norm_nonneg _), (mul_le_of_le_one_right hs.1 hi).trans hs.2⟩
      have hpt : (s * ‖v i‖) • unitDirection (v i) = s • v i := by
        rw [mul_smul, norm_smul_unitDirection]
      change dist (tangentChart (s • v i)) (tangentLine (unitDirection (v i)) (s * ‖v i‖)) ≤ _
      simpa only [hpt, ← mul_assoc] using
        hhook _ hrad _ (unitDirection_norm (v i))
    _ = (η*s)^2 * ‖v‖^2 := by simp_rw [mul_pow, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg (η*s))

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochPlacement.lean
section

/-!
# Placing a profiled crossing at the representative center

Scale the Euclidean gadget by half the segment length, embed its axes by
the signed factor directions and move the resulting product configuration
to the chosen center. Its ordinary and selector wires retain at least
the Euclidean saving after paying for a separate hook at each port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

universe u

variable {I : Type*} [Fintype I] {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Moving the standard point to the chosen center by a translation and
positive scaling in each upper half-plane. -/
noncomputable def shiftTo (center x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => (center i).re +ᵥ
    ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) • (x i))

/-- Center shifts preserve the product metric exactly. -/
theorem shiftTo_isometry (center : HyperbolicHost I) : Isometry (shiftTo center) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_sum (p := 2) (by norm_num), PiLp.dist_eq_sum (p := 2) (by norm_num)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show dist (shiftTo center x i) (shiftTo center y i) = dist (x i) (y i) from
    ((UpperHalfPlane.isometry_real_vadd (center i).re).comp
      (UpperHalfPlane.isometry_pos_mul ⟨(center i).im, (center i).im_pos⟩)).dist_eq _ _]

omit [Fintype I] in
/-- The origin of the translated tangent chart is the actual representative center. -/
theorem shiftTo_chart_zero (center : HyperbolicHost I) :
    shiftTo center (productChart 0) = center := by
  ext1 i
  apply UpperHalfPlane.ext_re_im
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).re = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re]
  · change ((center i).re +ᵥ ((⟨(center i).im, (center i).im_pos⟩ : {a : ℝ // 0 < a}) •
      tangentChart 0)).im = _
    simp [tangentChart, timeCoord, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im]

/-- The Euclidean gadget axes embed as the orthonormal signed factor permutations
of the representative tangent direction. -/
noncomputable def crossingAxes (u : Direction D ℂ) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] Direction D ℂ := by
  let basis := EuclideanSpace.basisFun (Fin D) ℝ
  let f := basis.toBasis.constr ℝ (fun j => signedFlip j u)
  apply f.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal
  have h : f ∘ basis.toBasis = fun j => signedFlip j u :=
    funext fun j => basis.toBasis.constr_basis ℝ _ j
  rw [h]
  exact signedFlip_orthonormal u hu

/-- The image of a positive axis terminal is its prescribed direction. Negative
terminals follow by linearity of the embedding. -/
theorem crossingAxes_axis (u : Direction D ℂ) (hu : ‖u‖ = 1) (j : Fin D) :
    crossingAxes u hu (EuclideanSpace.single j 1) = signedFlip j u := by
  change (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr ℝ (fun j => signedFlip j u)
      (EuclideanSpace.single j 1) = _
  rw [← EuclideanSpace.basisFun_apply]
  exact (EuclideanSpace.basisFun (Fin D) ℝ).toBasis.constr_basis ℝ _ j

/-- Actual weighted wire cost after placing all sites of one profile in the host. -/
noncomputable def placedCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) :
    ℝ := ∑ e : N.Edge, (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e))

/-- Actual hook cost, including a separate hook of the whole port width for
each displaced external terminal. -/
noncomputable def hookCost {H : Type*} [PseudoMetricSpace H] (N : Crossing.Network D P bits)
    (place : N.Site → H) (actual : P → H) : ℝ :=
  ∑ p, (bits p : ℝ) * dist (actual p) (place (N.attach p))

/-- A strict profile saving in the Euclidean unit ball survives uniform
rescaling, embedding into any product tangent plane, translation to any
representative center, and terminal displacements. This single radius works
for every number of copies and every term histogram of the identity. -/
theorem place_profile_saving {ν : ℝ} (hν : 0 < ν) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ {D : ℕ} {P : Type u} [Fintype P] {bits : P → ℕ}
      (N : Crossing.Network D P bits)
      (axes : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] PiLp 2 (fun _ : I => ℂ))
      (center : HyperbolicHost I) (actual : P → HyperbolicHost I),
      let total := ∑ p, (bits p : ℝ)
      let place := fun v => shiftTo center (productChart (s • axes (N.position v)))
      let canonical := fun p => shiftTo center (productLine (axes (N.position (N.attach p))) s)
      N.cost ≤ (1 - ν) * total →
      (∀ p, dist (actual p) (canonical p) ≤ (ν / 4) * s) →
      placedCost N place + hookCost N place actual ≤ (1 - ν / 2) * s * total := by
  obtain ⟨h, hh, hhook⟩ := uniform_product_hooks (I := I) (show 0 < ν / 4 by positivity)
  refine ⟨h, hh, ?_⟩
  intro s hs D P inst bits N axes center actual total place canonical hc ha
  have hwire : placedCost N place ≤ s * N.cost := by
    unfold placedCost Crossing.Network.cost
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    dsimp only [place]
    rw [(shiftTo_isometry center).dist_eq, mul_left_comm s]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (productChart_dist_le _ _).trans_eq
    rw [dist_smul₀, axes.isometry.dist_eq, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hport : hookCost N place actual ≤ (ν / 2 * s) * total := by
    dsimp only [hookCost, total]
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    rw [mul_comm (ν / 2 * s)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hx := hhook s hs (axes (N.position (N.attach p)))
      (by simpa using N.in_ball (N.attach p))
    have hcan : dist (canonical p) (place (N.attach p)) ≤ ν / 4 * s := by
      dsimp only [canonical, place]
      rw [(shiftTo_isometry center).dist_eq, dist_comm]
      exact hx
    linarith only [dist_triangle (actual p) (canonical p) (place (N.attach p)), ha p, hcan]
  have hscaled := mul_le_mul_of_nonneg_left hc hs.1
  linarith only [hwire, hport, hscaled]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochGeodesic.lean
section

/-!
# Actual oriented geodesic segments in the hyperbolic host

Every endpoint pair determines a geodesic with its midpoint as origin and
oppositely oriented ends. This file proves the assertion in the upper
half-plane using spatial hyperboloid coordinates. Equal radial distances
and equality in the triangle inequality force the two spatial vectors
to be negatives of each other.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real UpperHalfPlane

/-- Affine orientation-preserving isometry sending the standard point to `c`. -/
noncomputable def shiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  c.re +ᵥ ((⟨c.im, c.im_pos⟩ : {y : ℝ // 0 < y}) • z)

/-- Inverse affine isometry from the local frame at `c` to the standard frame. -/
noncomputable def unshiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨⟨(z.re - c.re) / c.im, z.im / c.im⟩, div_pos z.im_pos c.im_pos⟩

/-- Translation to the representative center is an isometry in one factor. -/
theorem shiftFactor_isometry (c : UpperHalfPlane) : Isometry (shiftFactor c) :=
  (isometry_real_vadd c.re).comp (isometry_pos_mul ⟨c.im,c.im_pos⟩)

/-- The inverse affine placement recovers every upper-half-plane point. -/
theorem shiftFactor_unshift (c z : UpperHalfPlane) : shiftFactor c (unshiftFactor c z) = z := by
  apply ext_re_im
  · rw [shiftFactor, vadd_re, pos_real_re]
    change c.re + c.im * ((z.re-c.re) / c.im) = z.re
    field_simp; ring
  · rw [shiftFactor, vadd_im, pos_real_im]
    change c.im * (z.im / c.im) = z.im
    field_simp

/-- The shifted hyperboloid origin is the specified center. -/
theorem shiftFactor_chart_origin (c : UpperHalfPlane) : shiftFactor c (tangentChart 0) = c := by
  apply ext_re_im <;> simp [shiftFactor, tangentChart, timeCoord, vadd_re, pos_real_re, vadd_im, pos_real_im]

/-- Recover the spatial coordinates of an arbitrary upper-half-plane point. -/
noncomputable def spatialCoords (z : UpperHalfPlane) : ℂ :=
  ⟨z.re / z.im, (z.re^2 + z.im^2 - 1) / (2*z.im)⟩

/-- The spatial chart covers the full upper half-plane. -/
theorem tangentChart_spatialCoords (z : UpperHalfPlane) : tangentChart (spatialCoords z) = z := by
  let x := z.re
  let y := z.im
  have hy : 0 < y := z.im_pos
  have htime : timeCoord (spatialCoords z) = (x^2+y^2+1)/(2*y) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    change √(1 + (x / y)^2 + ((x^2+y^2-1)/(2*y))^2)^2 = _
    rw [sq_sqrt (by positivity)]
    field_simp; ring
  have hd : timeCoord (spatialCoords z) - (spatialCoords z).im = 1/y := by
    rw [htime]; change _ - (x^2+y^2-1)/(2*y) = _; field_simp; ring
  apply ext_re_im
  · change (x/y) / (timeCoord (spatialCoords z) - (spatialCoords z).im) = x
    rw [hd]; field_simp
  · change 1 / (timeCoord (spatialCoords z) - (spatialCoords z).im) = y
    rw [hd, one_div_one_div]

private theorem tangentChart_radial (v : ℂ) :
    tangentLine (unitDirection v) (arsinh ‖v‖) = tangentChart v := by
  rw [tangentLine, sinh_arsinh, norm_smul_unitDirection]

private theorem factor_dist_radius (v : ℂ) :
    dist (tangentChart 0) (tangentChart v) = arsinh ‖v‖ := by
  have h := dist_tangentLine (unitDirection v) (unitDirection_norm _) 0 (arsinh ‖v‖)
  rw [tangentChart_radial, show tangentLine (unitDirection v) 0 = tangentChart 0 by simp [tangentLine]] at h
  simpa [abs_of_nonneg (arsinh_nonneg_iff.mpr (norm_nonneg v))] using h

private theorem factor_midpoint (a b : UpperHalfPlane) :
    ∃ c, dist c a = dist a b / 2 ∧ dist c b = dist a b / 2 := by
  let v := spatialCoords (unshiftFactor a b)
  let u := unitDirection v
  let r := arsinh ‖v‖
  have hr : 0 ≤ r := arsinh_nonneg_iff.mpr (norm_nonneg _)
  have ha : shiftFactor a (tangentLine u 0) = a := by simpa [tangentLine] using shiftFactor_chart_origin a
  have hb : shiftFactor a (tangentLine u r) = b := by
    rw [show tangentLine u r = tangentChart v from tangentChart_radial v]
    rw [show tangentChart v = unshiftFactor a b from tangentChart_spatialCoords _, shiftFactor_unshift]
  have hi : Isometry (fun t => shiftFactor a (tangentLine u t)) :=
    (shiftFactor_isometry a).comp (Isometry.of_dist_eq (fun x y => dist_tangentLine u (unitDirection_norm v) x y))
  have hd : dist a b = r := by rw [← ha, ← hb, hi.dist_eq 0 r, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr]
  refine ⟨shiftFactor a (tangentLine u (r/2)), ?_, ?_⟩
  · rw [hd]
    calc
      _ = dist (shiftFactor a (tangentLine u (r/2))) (shiftFactor a (tangentLine u 0)) := by rw [ha]
      _ = _ := by rw [hi.dist_eq (r/2) 0,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  · rw [hd,← hb,hi.dist_eq (r/2) r,Real.dist_eq,abs_of_nonpos (by linarith)]; ring

private theorem antipodal_of_radial_dist {v w : ℂ} {s : ℝ}
    (hv : dist (tangentChart 0) (tangentChart v) = s)
    (hw : dist (tangentChart 0) (tangentChart w) = s)
    (hvw : dist (tangentChart v) (tangentChart w) = 2*s) : v = -w := by
  have ht (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) : timeCoord x = cosh s := by
    rw [← h, cosh_dist_tangentChart]
    simp [timeCoord]
  have hdot := cosh_dist_tangentChart v w
  rw [hvw, ht v hv, ht w hw, cosh_two_mul, cosh_sq'] at hdot
  have hs (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) :
      x.re ^ 2 + x.im ^ 2 = sinh s ^ 2 := by
    rw [factor_dist_radius] at h
    rw [← h, sinh_arsinh, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum : (v.re+w.re)^2 + (v.im+w.im)^2 = 0 := by
    nlinarith only [hs v hv, hs w hw, hdot, cosh_sq' s]
  apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im]
  · nlinarith only [hsum, sq_nonneg (v.im+w.im)]
  · nlinarith only [hsum, sq_nonneg (v.re+w.re)]

/-- Any oriented factor segment has opposite endpoints on one unit-speed
geodesic through a common midpoint. This includes the zero-length case. -/
theorem exists_factor_midpoint_line (a b : UpperHalfPlane) :
    ∃ (c : UpperHalfPlane) (u : ℂ), ‖u‖ = 1 ∧
      shiftFactor c (tangentLine u (-(dist a b / 2))) = a ∧
      shiftFactor c (tangentLine u (dist a b / 2)) = b := by
  obtain ⟨c,ha,hb⟩ := factor_midpoint a b
  let v := spatialCoords (unshiftFactor c a)
  let w := spatialCoords (unshiftFactor c b)
  have hva : shiftFactor c (tangentChart v) = a := by dsimp only [v]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hwb : shiftFactor c (tangentChart w) = b := by dsimp only [w]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hv : dist (tangentChart 0) (tangentChart v) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hva,ha]
  have hw : dist (tangentChart 0) (tangentChart w) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hwb,hb]
  have hvw : dist (tangentChart v) (tangentChart w) = 2*(dist a b / 2) := by
    rw [← (shiftFactor_isometry c).dist_eq, hva, hwb]; ring
  have hanti := antipodal_of_radial_dist hv hw hvw
  rw [factor_dist_radius] at hw
  refine ⟨c, unitDirection w,unitDirection_norm _,?_,?_⟩
  · rw [← hw, tangentLine, sinh_neg, sinh_arsinh, _root_.neg_smul, norm_smul_unitDirection, ← hanti, hva]
  · rw [← hw, tangentChart_radial, hwb]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochSegments.lean
section

/-!
# Oriented midpoint segments in the product host

Normalize each factor speed by the full product distance. The resulting
tangent vector has norm one by the product metric formula and yields both
original endpoints at times `±dist/2`. Factors of speed zero need no angular
choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {I : Type*} [Fintype I]

/-- A factor with scalar speed follows its unit direction at exactly that speed,
including when the speed is zero. -/
theorem factor_speed (u : ℂ) (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    tangentLine (unitDirection (m • u)) (t * ‖m • u‖) = tangentLine u (t*m) := by
  have hn : ‖m • u‖ = m := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,hu,mul_one]
  rw [hn]
  rcases eq_or_lt_of_le hm with h | h
  · simp [← h, tangentLine]
  · have hne : m • u ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact h)
    rw [unitDirection, ite_eq_right hne, hn, smul_smul, inv_mul_cancel₀ h.ne',one_smul]

/-- Every positive-length product segment admits exactly the oriented
midpoint presentation used by the motion and matching steps. -/
theorem exists_product_midpoint_line (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (c : HyperbolicHost I) (v : PiLp 2 fun _ : I => ℂ), ‖v‖ = 1 ∧
      shiftTo c (productLine v (-(dist a b / 2))) = a ∧
      shiftTo c (productLine v (dist a b / 2)) = b := by
  let R := dist a b
  have hR : 0 < R := dist_pos.mpr hab
  let d (i : I) := dist (a i) (b i)
  have hd (i : I) : 0 ≤ d i := dist_nonneg
  let speed (i : I) := d i / R
  have hs (i : I) : 0 ≤ speed i := div_nonneg (hd _) hR.le
  choose c u hu ha hb using (fun i => exists_factor_midpoint_line (a i) (b i))
  let v : PiLp 2 (fun _ : I => ℂ) := WithLp.toLp 2 fun i => speed i • u i
  have hnorm (i : I) : ‖v i‖ = speed i := by
    change ‖speed i • u i‖ = speed i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),hu,mul_one]
  have hscaled (i : I) : R/2 * speed i = d i/2 := by dsimp [speed]; field_simp
  refine ⟨WithLp.toLp 2 c, v, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hnorm, speed, div_pow]
    rw [← Finset.sum_div, ← host_dist_sq a b, div_self (pow_ne_zero _ hR.ne'), one_pow]
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      (-(R/2) * ‖speed i • u i‖)) = a i
    rw [factor_speed _ (hu i) (hs i), neg_mul, hscaled]
    exact ha i
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      ((R/2) * ‖speed i • u i‖)) = b i
    rw [factor_speed _ (hu i) (hs i), hscaled]
    exact hb i

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenNetworkHost.lean
section

/-!
# Charging an actual profile replacement in the product host

Only the selected, charged intervals are removed. The retained exterior
includes all old local and uncharged wires. Every hook and every wire of
the inserted profile (including its selectors) is added to the charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Crossing
open scoped BigOperators Classical

variable {H : Type*} [PseudoMetricSpace H] {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width-weighted length of the designated charged wires at their host sites. -/
noncomputable def chargedLength (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) : ℝ :=
  ∑ e, if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0

/-- Cost of the selected old segments before a joint replacement. -/
noncomputable def selectedLength (N : Network D P bits) (place : N.Site → H)
    (S : Finset N.Edge) : ℝ :=
  ∑ e : ↥S, (N.width e.val : ℝ) * dist (place (N.src e.val)) (place (N.dst e.val))

/-- The actual retained endpoint of a hook. -/
noncomputable def oldEndpoint (N : Network D P bits) (S : Finset N.Edge) (place : N.Site → H)
    (i : N.CutPorts S) := place ((N.cut S).attach (.inr i))

/-- Charge every new hook and profile cable, and inherit the old mask on the exterior. -/
def profileCharges (N : Network D P bits) (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (charged : N.Edge → Bool) :
    ((N.cut S).sew G).Edge → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun e => charged e.val) (fun _ => true))

/-- Exact accounting for the network that computes a profile summand. -/
theorem chargedLength_replace (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) =
      chargedLength N place charged - selectedLength N place S +
        (placedCost G sites + hookCost G sites (oldEndpoint N S place)) := by
  let old := fun e : N.Edge => if charged e then
    (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  let sides : ↥S ⊕ {e : N.Edge // e ∉ S} ≃ N.Edge := Equiv.sumCompl (fun e => e ∈ S)
  have hsplit := sides.sum_comp old
  rw [Fintype.sum_sum_type] at hsplit
  change (∑ e : ↥S, old e.val) + (∑ e : {e : N.Edge // e ∉ S}, old e.val) = ∑ e, old e at hsplit
  have hsel : (∑ e : ↥S, old e.val) = selectedLength N place S := by
    unfold selectedLength
    exact Finset.sum_congr rfl fun e _ => by simp [old, hc e.val e.property]
  rw [hsel] at hsplit
  unfold chargedLength
  change (∑ e : N.CutPorts S ⊕ ({e : N.Edge // e ∉ S} ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_sum_type]
  change hookCost G sites (oldEndpoint N S place) +
    ((∑ e : {e : N.Edge // e ∉ S}, old e.val) + placedCost G sites) =
    (∑ e, old e) - selectedLength N place S + _
  linarith only [hsplit]

/-- A fractional profile saving (including its hooks) subtracts that same
fraction of the selected old length from the total charged length of the pack. -/
theorem chargedLength_replace_le (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H)
    {ν : ℝ} (hs : placedCost G sites + hookCost G sites (oldEndpoint N S place) ≤
      (1 - ν) * selectedLength N place S) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) ≤
      chargedLength N place charged - ν * selectedLength N place S := by
  rw [chargedLength_replace N place charged S hc]
  linarith only [hs]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedIntervalsNetwork.lean
section

/-!
# Refining the bit intervals of a placed network

Every bit gets one band label. A parallel cable carries the bits of one band,
in their original order. Reassembly works for arbitrary local tables and
preserves width-weighted length for any inherited charge mask.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J)

/-- Old bit ordinals carried by a particular piece. -/
abbrev BandBits (e : N.Edge) (j : J) := {k : Fin (N.width e) // label e k = j}

/-- Split every old cable into its labelled pieces, retaining its sites. -/
noncomputable def bands : Network D P bits where
  Site := N.Site
  Edge := N.Edge × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.1
  dst e := N.dst e.1
  width e := Fintype.card (N.BandBits label e.1 e.2)
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- Increasing numbering of the bits on one new cable. -/
noncomputable def bandOrder (e : N.Edge) (j : J) :
    Fin ((N.bands label).width (e,j)) ≃o N.BandBits label e j :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- A band's name and its local ordinal identify an old bit uniquely. -/
noncomputable def bandIndex (e : N.Edge) :
    (Σ j, Fin ((N.bands label).width (e,j))) ≃ Fin (N.width e) :=
  (Equiv.sigmaCongrRight fun j => (N.bandOrder label e j).toEquiv).trans
    (Equiv.sigmaFiberEquiv (label e))

/-- The pieces of a cable have its original total width. -/
theorem sum_bands_width (e : N.Edge) : ∑ j, (N.bands label).width (e,j) = N.width e := by
  simpa using Fintype.card_congr (N.bandIndex label e)

/-- Bijective reassembly of the parallel bands, with both ends using the same bit map. -/
noncomputable def bandAssignments : (N.bands label).Assignment ≃ N.Assignment where
  toFun a e k := let q := (N.bandIndex label e).symm k; a (e,q.1) q.2
  invFun a := fun ⟨e,j⟩ k => a e (N.bandIndex label e ⟨j,k⟩)
  left_inv a := by
    funext ⟨e,j⟩ k
    exact congrArg (fun q : Σ i, Fin ((N.bands label).width (e,i)) => a (e,q.1) q.2)
      ((N.bandIndex label e).symm_apply_apply ⟨j,k⟩)
  right_inv a := by
    funext e k
    exact congrArg (a e) ((N.bandIndex label e).apply_symm_apply k)

/-- An old tensor reads the original bits at its own incident cables. -/
noncomputable def bandTables {R : Type*} (table : N.Tables R) : (N.bands label).Tables R :=
  fun v a x => table v (fun e k => let q := (N.bandIndex label e.val).symm k
    a ⟨(e.val,q.1), e.property⟩ q.2) x

/-- Splitting the bands preserves contraction against every external assignment. -/
theorem value_bands {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits) :
    (N.bands label).value (N.bandTables label table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.bandAssignments label) _ _ fun _ => rfl

/-- Every weight depending only on the old cable charges the same total after splitting. -/
theorem weighted_bands (weight : N.Edge → ℝ) :
    ∑ c : (N.bands label).Edge, ((N.bands label).width c : ℝ) * weight c.1 =
      ∑ e, (N.width e : ℝ) * weight e := by
  change (∑ c : N.Edge × J, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ j, ((N.bands label).width (e,j) : ℝ) * weight e) = _
  exact (Finset.sum_mul _ _ _).symm.trans (congrArg (· * weight e) (by exact_mod_cast N.sum_bands_width label e))

/-- The inherited old charge mask preserves charged length in any metric placement. -/
theorem chargedLength_bands {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    Epoch.chargedLength (N.bands label) place (fun c => charged c.1) =
      Epoch.chargedLength N place charged := by
  unfold Epoch.chargedLength
  simpa only [bands, mul_ite, mul_zero] using N.weighted_bands label
    (fun e => if charged e then dist (place (N.src e)) (place (N.dst e)) else 0)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzArithmetic.lean
section

/-!
# Quaternion arithmetic for the congruence covers

Section 5.1 of *An explicit VNP family requires superpolynomial border circuit size
over every field* uses the order with generators `i² = 2`, `j² = 3`, `ij = -ji`.
Its reduced norm is anisotropic over the integers by descent at the prime three.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The integral quaternion order used for tile addresses. -/
abbrev Order := QuaternionAlgebra ℤ 2 0 3

/-- The reduced norm of the quaternion order, equal to the determinant in its real split model. -/
def norm (x : Order) : ℤ := x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2

/-- Reduced norm respects multiplication, including noncommuting arguments. -/
theorem norm_mul (x y : Order) : norm (x * y) = norm x * norm y := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨e, f, g, h⟩
  simp only [norm, QuaternionAlgebra.mk_mul_mk]
  ring

private theorem three_dvd_pair {a b t : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 3 * t) :
    3 ∣ a ∧ 3 ∣ b := by
  have modEq := congrArg (fun z : ℤ => (z : ZMod 3)) h
  push_cast at modEq
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul] at modEq
  have test : ∀ (x y : ZMod 3), x ^ 2 - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := test _ _ modEq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb⟩

private theorem descend {a b c d : ℤ}
    (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0) :
    ∃ a' b' c' d' : ℤ, a = 3 * a' ∧ b = 3 * b' ∧ c = 3 * c' ∧ d = 3 * d' ∧
      a' ^ 2 - 2 * b' ^ 2 - 3 * c' ^ 2 + 6 * d' ^ 2 = 0 := by
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ :=
    three_dvd_pair (a := a) (b := b) (t := c ^ 2 - 2 * d ^ 2) (by linarith)
  obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ :=
    three_dvd_pair (a := c) (b := d) (t := a' ^ 2 - 2 * b' ^ 2) (by linarith)
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by linarith⟩

/-- Every integral quaternion with vanishing norm vanishes. -/
theorem eq_zero_of_norm_eq_zero (x : Order) (h : norm x = 0) : x = 0 := by
  rcases x with ⟨a, b, c, d⟩
  change a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0 at h
  generalize hm : a.natAbs + b.natAbs + c.natAbs + d.natAbs = m
  induction m using Nat.strong_induction_on generalizing a b c d with
  | h m ih =>
    obtain ⟨a', b', c', d', rfl, rfl, rfl, rfl, hh⟩ := descend h
    simp only [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide] at hm
    by_cases zero : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs = 0
    · have : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 := by
        simpa only [Nat.add_eq_zero_iff, Int.natAbs_eq_zero, and_assoc] using zero
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      rfl
    · have smaller := ih _ (show a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < m by omega)
          a' b' c' d' hh rfl
      change (QuaternionAlgebra.mk a' b' c' d' : Order) = ⟨0, 0, 0, 0⟩ at smaller
      cases smaller
      rfl

/-- The scalar leading coefficient in a positive-depth norm-one layer is zero mod seven. -/
theorem leading_scalar_dvd (l : ℕ) (x : Order) (h : norm (1 + (7 : ℤ) ^ (l+1) • x) = 1) :
    7 ∣ x.re := by
  let s : ℤ := 7 ^ l
  have hs : s ≠ 0 := pow_ne_zero l (by decide : (7 : ℤ) ≠ 0)
  have hn : 7*s * (2*x.re + 7*s * norm x) = 0 := by
    rcases x with ⟨a,b,c,d⟩
    simp only [norm, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, pow_succ] at h
    dsimp [s, norm]
    linarith
  have eqn := (mul_eq_zero.mp hn).resolve_left (mul_ne_zero (by decide) hs)
  have : 2 * x.re = -(7 * (s * norm x)) := by linarith
  omega

/-- First imaginary generator of the integral order. -/
def basisI : Order := ⟨0, 1, 0, 0⟩
/-- The second generating direction of the integral order. -/
def basisJ : Order := ⟨0, 0, 1, 0⟩
/-- The product of the two generating directions. -/
def basisK : Order := ⟨0, 0, 0, 1⟩

/-- The bracket constants of Lemma 5.1 are invertible modulo seven. -/
theorem basis_brackets :
    basisI * basisJ - basisJ * basisI = (2 : ℤ) • basisK ∧
    basisJ * basisK - basisK * basisJ = (-6 : ℤ) • basisI ∧
    basisK * basisI - basisI * basisK = (-4 : ℤ) • basisJ := by
  exact ⟨rfl, rfl, rfl⟩

/-- The two norm-one elements at depth one used to start the congruence tower. -/
theorem depth_one_generators :
    (3 + 2*basisI)^3 = (⟨99,70,0,0⟩ : Order) ∧
    (2 + basisJ)^8 = (⟨18817,0,10864,0⟩ : Order) ∧
    norm (3 + 2*basisI) = 1 ∧ norm (2 + basisJ) = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzLayers.lean
section

/-!
# Leading residues in the quaternion congruence tower

The first congruence coefficient is additive under multiplication. Seventh powers
preserve it while raising depth, and the leading coefficient of a group commutator is
the additive bracket of the two coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The principal congruence expansion with specified leading coefficient and depth. -/
def atDepth (d : ℕ) (x : Order) : Order := 1 + (7 : ℤ)^d • x

/-- An integral quaternion representing a residue modulo seven. -/
def SevenEq (x y : Order) : Prop := ∃ t : Order, x = y + (7 : ℤ) • t

/-- A depth-`d` element of norm one with first coefficient equal to `v` modulo seven. -/
def Realized (d : ℕ) (v : Order) : Prop :=
  ∃ x : Order, norm (atDepth d x) = 1 ∧ SevenEq x v

/-- Products at fixed depth add their leading coefficients. -/
theorem depth_mul (d : ℕ) (x y : Order) :
    atDepth d x * atDepth d y = atDepth d (x + y + (7 : ℤ)^d • (x * y)) := by
  simp only [atDepth, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- Scalar conjugation of the principal congruence expansion. -/
theorem star_atDepth (d : ℕ) (x : Order) : star (atDepth d x) = atDepth d (star x) := by
  change star (1 + (7 : ℤ)^d • x) = 1 + (7 : ℤ)^d • star x
  rw [star_add, star_one]
  congr 1
  exact map_zsmul (starAddEquiv : Order ≃+ Order) _ _

/-- Conjugation is an inverse on integral norm-one quaternions. -/
theorem mul_star_eq_one (x : Order) (h : norm x = 1) : x * star x = 1 := by
  rw [QuaternionAlgebra.mul_star_eq_coe]
  change (QuaternionAlgebra.coe _ : Order) = QuaternionAlgebra.coe (1 : ℤ)
  congr 1
  rcases x with ⟨a,b,c,d⟩
  simp only [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk, norm] at *
  linarith

/-- Sevenfold powering raises depth by one with the same leading coefficient. -/
theorem depth_seventh (d : ℕ) (x : Order) :
    ∃ y : Order, (atDepth (d+1) x)^7 = atDepth (d+2) y ∧ SevenEq y x := by
  let s : ℤ := 7^d
  let t : Order :=
    (3*s) • x^2 + (35*s^2) • x^3 + (245*s^3) • x^4 +
    (1029*s^4) • x^5 + (2401*s^5) • x^6 + (2401*s^6) • x^7
  refine ⟨x + (7 : ℤ) • t, ?_, t, rfl⟩
  have expand (z : Order) : (1+z)^7 = 1 + (7 : ℤ) • z + (21 : ℤ) • z^2 +
      (35 : ℤ) • z^3 + (35 : ℤ) • z^4 + (21 : ℤ) • z^5 + (7 : ℤ) • z^6 + z^7 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    noncomm_ring
  simp only [atDepth, expand, smul_pow, smul_smul, t, smul_add, pow_succ' (7:ℤ)]
  simp only [s]
  simp only [add_assoc]
  repeat' apply congrArg₂ (HAdd.hAdd : Order → Order → Order)
  all_goals first | rfl | (apply congrArg (fun z : ℤ => z • _); ring)

/-- The bracket is the leading coefficient of the quaternion group commutator. -/
theorem depth_commutator (d e : ℕ) (x y : Order)
    (hx : norm (atDepth (d+1) x) = 1) (hy : norm (atDepth (e+1) y) = 1) :
    ∃ z : Order,
      atDepth (d+1) x * atDepth (e+1) y * star (atDepth (d+1) x) * star (atDepth (e+1) y) =
        atDepth (d+e+2) z ∧ SevenEq z (x*y - y*x) := by
  let a := atDepth (d+1) x
  let b := atDepth (e+1) y
  let v := x*y - y*x
  have ha : a * star a = 1 := mul_star_eq_one _ hx
  have hb : b * star b = 1 := mul_star_eq_one _ hy
  have diff : a*b - b*a = (7:ℤ)^(d+e+2) • v := by
    have pow_eq : (7:ℤ)^(d+e+2) = (7:ℤ)^(d+1) * 7^(e+1) := by
      rw [← pow_add]; congr 1; omega
    simp only [a,b,v,atDepth, pow_eq, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, smul_sub]
    rw [mul_comm ((7:ℤ)^(e+1)) ((7:ℤ)^(d+1))]
    abel
  refine ⟨v * (star a * star b), ?_, ?_⟩
  · change a*b*star a*star b = 1 + (7:ℤ)^(d+e+2) • (v * (star a * star b))
    rw [← smul_mul_assoc, ← diff, sub_mul]
    have cancel : (b*a) * (star a * star b) = 1 := by
      calc
        _ = b * (a * star a) * star b := by noncomm_ring
        _ = 1 := by rw [ha, mul_one, hb]
    rw [cancel, mul_assoc (a*b), add_sub_cancel]
  · let u := (7 : ℤ)^d • star x
    let w := (7 : ℤ)^e • star y
    have astar : star a = 1 + (7 : ℤ) • u := by
      change star (atDepth (d+1) x) = _
      rw [star_atDepth]
      simp only [atDepth,u,smul_smul,pow_succ']
    have bstar : star b = 1 + (7 : ℤ) • w := by
      change star (atDepth (e+1) y) = _
      rw [star_atDepth]
      simp only [atDepth,w,smul_smul,pow_succ']
    refine ⟨v * (w + u + (7 : ℤ) • (u*w)), ?_⟩
    rw [astar,bstar]
    simp only [v, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
      sub_mul, smul_sub]
    abel

/-- Equality of leading residues is transitive. -/
theorem SevenEq.trans {x y z : Order} (hxy : SevenEq x y) (hyz : SevenEq y z) : SevenEq x z := by
  obtain ⟨u, rfl⟩ := hxy
  obtain ⟨v, rfl⟩ := hyz
  exact ⟨v + u, by rw [smul_add, add_assoc]⟩

/-- Multiplication of two residues respects their representatives. -/
theorem SevenEq.mul {x x' y y' : Order} (hx : SevenEq x x') (hy : SevenEq y y') :
    SevenEq (x*y) (x'*y') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨u*y' + x'*w + (7 : ℤ) • (u*w), by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    abel⟩

/-- Subtraction of residues respects representatives. -/
theorem SevenEq.sub {x x' y y' : Order} (hx : SevenEq x x') (hy : SevenEq y y') :
    SevenEq (x-y) (x'-y') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨u-w, by rw [smul_sub]; abel⟩

/-- Powers preserve norm one. -/
theorem norm_pow (x : Order) (k : ℕ) : norm (x^k) = norm x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k hk => rw [pow_succ, norm_mul, hk, pow_succ]

/-- Quaternion conjugation preserves norm. -/
theorem norm_star (x : Order) : norm (star x) = norm x := by
  rcases x with ⟨a,b,c,d⟩
  simp [norm]

/-- Realizability depends only on the specified residue. -/
theorem Realized.congr {d : ℕ} {x y : Order} (hx : Realized d x) (hxy : SevenEq x y) :
    Realized d y := by
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨u,hu,h.trans hxy⟩

/-- The norm-one layer is closed under addition of first coefficients. -/
theorem Realized.add {d : ℕ} {x y : Order} (hx : Realized (d+1) x) (hy : Realized (d+1) y) :
    Realized (d+1) (x+y) := by
  obtain ⟨a,ha,⟨u,hu⟩⟩ := hx
  obtain ⟨b,hb,⟨w,hw⟩⟩ := hy
  refine ⟨a + b + (7 : ℤ)^(d+1) • (a*b), ?_, ?_⟩
  · rw [← depth_mul (d+1) a b, norm_mul, ha, hb, one_mul]
  · refine ⟨u + w + (7 : ℤ)^d • (a*b), ?_⟩
    rw [hu,hw,pow_succ',smul_add,smul_add,smul_smul]
    abel

/-- Integer multiplicities generated by repetition in a positive-depth layer. -/
theorem Realized.nsmul {d : ℕ} {x : Order} (hx : Realized (d+1) x) (n : ℕ) :
    Realized (d+1) (n • x) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact ⟨0, by simp only [atDepth, smul_zero, add_zero]; rfl, 0, by simp⟩
  | succ n h => simpa only [succ_nsmul] using h.add hx

/-- Every realizable residue lifts unchanged one level further. -/
theorem Realized.raise {d : ℕ} {v : Order} (h : Realized (d+1) v) : Realized (d+2) v := by
  obtain ⟨x,hx,hv⟩ := h
  obtain ⟨y, he, hr⟩ := depth_seventh d x
  exact ⟨y,by rw [← he,norm_pow,hx,one_pow],hr.trans hv⟩

/-- Taking a commutator realizes the bracket in the sum of the two depths. -/
theorem Realized.bracket {d e : ℕ} {v w : Order}
    (hv : Realized (d+1) v) (hw : Realized (e+1) w) :
    Realized (d+e+2) (v*w - w*v) := by
  obtain ⟨x,hx,hv⟩ := hv
  obtain ⟨y,hy,hw⟩ := hw
  obtain ⟨z,he,hr⟩ := depth_commutator d e x y hx hy
  exact ⟨z,by rw [← he]; simp only [norm_mul,norm_star,hx,hy,one_mul],
    hr.trans ((hv.mul hw).sub (hw.mul hv))⟩

private theorem basisI_one : Realized 1 basisI := by
  have h : Realized 1 ((3 : ℕ) • basisI) :=
    ⟨⟨14,10,0,0⟩,rfl,⟨2,1,0,0⟩,rfl⟩
  exact (h.nsmul 5).congr ⟨⟨0,2,0,0⟩,rfl⟩

private theorem basisJ_one : Realized 1 basisJ := by
  have h : Realized 1 ((5 : ℕ) • basisJ) :=
    ⟨⟨2688,0,1552,0⟩,rfl,⟨384,0,221,0⟩,rfl⟩
  exact (h.nsmul 3).congr ⟨⟨0,0,2,0⟩,rfl⟩

/-- Starting at depth two, each of the three imaginary basis coefficients occurs. -/
theorem basis_realized (d : ℕ) :
    Realized (d+2) basisI ∧ Realized (d+2) basisJ ∧ Realized (d+2) basisK := by
  induction d with
  | zero =>
    have h := (basisI_one.bracket basisJ_one).nsmul 4
    exact ⟨basisI_one.raise,basisJ_one.raise,h.congr ⟨⟨0,0,0,1⟩,rfl⟩⟩
  | succ d h => exact ⟨h.1.raise,h.2.1.raise,h.2.2.raise⟩

/-- Every triple of mod-seven imaginary coordinates occurs at every depth at least two. -/
theorem imaginary_realized (d : ℕ) (a b c : Fin 7) :
    Realized (d+2) (a.val • basisI + b.val • basisJ + c.val • basisK) := by
  obtain ⟨hi,hj,hk⟩ := basis_realized d
  exact ((hi.nsmul a.val).add (hj.nsmul b.val)).add (hk.nsmul c.val)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverHeckeCorrespondenceWords.lean
section

/-!
# Finite rational motions from the Cesàro averages

Expand the Hecke correspondence of §5.2 into words of each length
strictly smaller than the averaging length. Distinct samples can give the
same group element. Each sample has a specified rational weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G I : Type*} [Group G]

/-- A word acts first by its first listed motion and last by its last listed motion. -/
def motion (step : I → G) : (n : ℕ) → (Fin n → I) → G
  | 0, _ => 1
  | n+1, w => motion step n (Fin.tail w) * step (w 0)

/-- All words remain in the subgroup containing their steps. -/
theorem motion_mem (U : Subgroup G) (step : I → G) (h : ∀ i, step i ∈ U)
    (n : ℕ) (w : Fin n → I) : motion step n w ∈ U := by
  induction n with
  | zero => exact U.one_mem
  | succ n ih => exact U.mul_mem (ih _) (h _)

variable (Γ : Subgroup G) (z : G)

/-- A representative motion for each of the Hecke branches. -/
noncomputable def step (i : Cosets (intersection Γ z)) : G := z * (i.out : G)

/-- Evaluating a branch by the motion selected for its index. -/
theorem branch_step (x : G) (i : Cosets (intersection Γ z)) :
    branch Γ z x i = coset Γ (step Γ z i * x) := by
  rw [← Quotient.out_eq i] at ⊢
  change coset Γ (z * i.out * x) = _
  rw [Quotient.out_eq]
  rfl

variable [Fintype (Cosets (intersection Γ z))]

/-- The j-fold Hecke iterate on a frame is the uniform average over all words of length j. -/
theorem iterate_words (f : Cosets Γ → ℝ) (j : ℕ) (x : G) :
    (average Γ z)^[j] f (coset Γ x) =
      ((Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹)^j *
        ∑ w : Fin j → Cosets (intersection Γ z), f (coset Γ (motion (step Γ z) j w * x)) := by
  induction j generalizing x with
  | zero => simp [motion]
  | succ j ih =>
    let I := Cosets (intersection Γ z)
    rw [Function.iterate_succ_apply', average_coset]
    simp_rw [branch_step, ih, ← mul_sum]
    rw [← mul_assoc, pow_succ']
    congr 1
    let e := Fin.consEquiv (n := j) (fun _ => I)
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    apply sum_congr rfl
    rintro ⟨a, w⟩ _
    simp [motion, e, Fin.consEquiv, mul_assoc]

/-- The finite sample space for a Cesàro average of positive length. -/
abbrev Samples (I : Type*) (n : ℕ) := (j : Fin (n+1)) × (Fin j.val → I)

/-- Exact rational weight of one sample: choose the length uniformly and then each letter uniformly. -/
def weight (I : Type*) [Fintype I] (n : ℕ) (s : Samples I n) : ℚ :=
  ((n : ℚ) + 1)⁻¹ * ((Fintype.card I : ℚ)⁻¹)^s.1.val

/-- These rational weights are positive. -/
theorem weight_pos [Fintype I] [Nonempty I] (n : ℕ) (s : Samples I n) :
    0 < weight I n s := by unfold weight; positivity

/-- The rational sample weights sum to one. -/
theorem sum_weight [Fintype I] [Nonempty I] (n : ℕ) :
    ∑ s : Samples I n, weight I n s = 1 := by
  rw [Fintype.sum_sigma]
  have hc : (Fintype.card I : ℚ) ≠ 0 := by positivity
  simp [weight, mul_comm, inv_pow, hc, ne_of_gt (by positivity : 0 < (n : ℚ) + 1)]

/-- The rational distribution acts on all frames by the same table of group elements. -/
theorem cesaro_words (f : Cosets Γ → ℝ) (n : ℕ) (x : G) :
    ((n : ℝ)+1)⁻¹ * ∑ j : Fin (n+1), (average Γ z)^[j.val] f (coset Γ x) =
      ∑ s : Samples (Cosets (intersection Γ z)) n,
        (weight _ n s : ℝ) * f (coset Γ (motion (step Γ z) s.1.val s.2 * x)) := by
  simp_rw [iterate_words, Fintype.sum_sigma, weight, Rat.cast_mul, Rat.cast_inv, Rat.cast_add,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, mul_sum, mul_assoc]
  push_cast
  rfl

end Hecke

end BorderVNP
end Computability
end OAI

end
