-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.Book.BookFacetPrice
import OAI.Geometry.HyperbolicGroups.IndexedFillingValue
import OAI.Geometry.HyperbolicGroups.WalkClasses
import OAI.Geometry.HyperbolicGroups.BalancedGrouping
import OAI.Geometry.HyperbolicGroups.BoundaryEnumeration
import OAI.Geometry.HyperbolicGroups.PathInSet
import OAI.Geometry.HyperbolicGroups.BoundaryRotation

-- OAI/LinearAlgebra/SpectralBooks/CurvatureBlowup/Blowup.lean
section

/-!
# Infinitesimal rays of a Busemann convex space

The rescalings at the common source of finitely many segments all use the
same ultrafilter. On the resulting rays the equal-parameter distances are
linear, with slopes given by the infima of the original distance ratios.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction Filter Topology Set

variable {X : Type*} [MetricSpace X]

/-- The original scale corresponding to magnification by `n + 1`. -/
def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

abbrev ultrafilter := Ultrafilter.of (atTop : Filter ℕ)
abbrev Space (o : X) := Book.Blowup ultrafilter scale_pos o
abbrev Section (o : X) := Book.BlowupSection ultrafilter scale_pos o

private theorem tendsto_parameter (r : ℝ) :
    Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r

private theorem eventually_parameter {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ n : ℕ in atTop, r / ((n : ℝ) + 1) ∈ Icc 0 1 := by
  filter_upwards [(tendsto_parameter r).eventually_lt_const zero_lt_one] with n hn
  exact ⟨div_nonneg hr (by positivity), hn.le⟩

private def sectionOf {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Section o where
  val n := ⟨if r / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 then a (r / ((n : ℝ) + 1)) else o⟩
  bound := by
    refine ⟨max 0 r * dist o x, fun n ↦ ?_⟩
    rw [MetricScale.dist_eq]
    dsimp only
    split_ifs with hn
    · rw [ha.dist_from_source hn, scale, inv_inv, ← mul_assoc,
        mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · simp [mul_nonneg (le_max_left 0 r) dist_nonneg]

/-- The ray obtained by evaluating a segment at `r / (n+1)`. -/
def ray {o x : X} {a : ℝ → X} (ha : IsSegment a o x) (r : ℝ) : Space o :=
  MetricLimit.point (sectionOf ha r)

private theorem tendsto_dist {o x y : X} {a b : ℝ → X}
    (ha : IsSegment a o x) (hb : IsSegment b o y) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * dist (a (r / ((n : ℝ) + 1))) (b (t / ((n : ℝ) + 1))))
      (ultrafilter : Filter ℕ) (𝓝 (dist (ray ha r) (ray hb t))) := by
  apply (MetricLimit.tendsto_point_dist (sectionOf ha r) (sectionOf hb t)).congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr, eventually_parameter ht] with n hn hm
  change (scale n)⁻¹ * dist _ _ = _
  simp only [sectionOf, ite_eq_left hn, ite_eq_left hm, scale, inv_inv]

/-- All the rays based at one point have the same origin. -/
theorem ray_zero {o x y : X} {a b : ℝ → X} (ha : IsSegment a o x) (hb : IsSegment b o y) :
    ray ha 0 = ray hb 0 := by
  apply dist_eq_zero.mp
  apply tendsto_nhds_unique (tendsto_dist ha hb le_rfl le_rfl)
  simp only [zero_div, ha.1, hb.1, dist_self, mul_zero]
  exact tendsto_const_nhds

/-- The original segment speed is the constant speed of its limiting ray. -/
theorem dist_same {o x : X} {a : ℝ → X} (ha : IsSegment a o x) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    dist (ray ha r) (ray ha t) = |r - t| * dist o x := by
  apply tendsto_nhds_unique (tendsto_dist ha ha hr ht)
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr, eventually_parameter ht] with n hn hm
  rw [ha.2.2 _ hn _ hm, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
    ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

/-- Equal-time separation laws on original segments persist on the full rays,
including the law for the two opposite halves of a segment. -/
theorem dist_opposite {o x y : X} {a b : ℝ → X}
    (ha : IsSegment a o x) (hb : IsSegment b o y) {c : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, dist (a s) (b s) = s * c) {r : ℝ} (hr : 0 ≤ r) :
    dist (ray ha r) (ray hb r) = r * c := by
  apply tendsto_nhds_unique (tendsto_dist ha hb hr hr)
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_parameter hr] with n hn
  rw [h _ hn, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]

private theorem ratio_mono {o x y : X} {a b : ℝ → X} (hB : RadialBusemann X)
    (ha : IsSegment a o x) (hb : IsSegment b o y) :
    MonotoneOn (fun s ↦ dist (a s) (b s) / s) (Ioc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have rest {u : X} {d : ℝ → X} (hd : IsSegment d o u) :
      IsSegment (fun v ↦ d (v*t)) o (d t) := by
    simpa only [mul_zero, zero_add, hd.1] using
      hd.reparam (by norm_num : (0 : ℝ) ∈ Icc 0 1) ⟨ht.1.le, ht.2⟩
  have h := hB o (a t) (b t) _ _ (rest ha) (rest hb) (s / t)
    ⟨div_nonneg hs.1.le ht.1.le, (div_le_one ht.1).mpr hst⟩
  simp only [div_mul_cancel₀ _ ht.1.ne'] at h
  apply (div_le_div_iff₀ hs.1 ht.1).mpr
  calc
    _ ≤ (s / t * dist (a t) (b t)) * t := mul_le_mul_of_nonneg_right h ht.1.le
    _ = _ := by field_simp [ht.1.ne']

/-- The infinitesimal separation slope is bounded by every positive-time
quotient of the original segments. -/
theorem dist_pair {o x y : X} {a b : ℝ → X} (hB : RadialBusemann X)
    (ha : IsSegment a o x) (hb : IsSegment b o y) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ dist x y ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, c ≤ dist (a s) (b s) / s) ∧
      ∀ r : ℝ, 0 ≤ r → dist (ray ha r) (ray hb r) = r * c := by
  let f (s : ℝ) := dist (a s) (b s) / s
  let S := f '' Ioc (0 : ℝ) 1
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hmem {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : f s ∈ S := mem_image_of_mem f hs
  have hne : S.Nonempty := ⟨_, hmem h1⟩
  have hlow : 0 ∈ lowerBounds S := by
    rintro _ ⟨s, hs, rfl⟩
    exact div_nonneg dist_nonneg hs.1.le
  have hinf {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : sInf S ≤ f s :=
    csInf_le ⟨0, hlow⟩ (hmem hs)
  refine ⟨sInf S, le_csInf hne hlow, ?_, fun _ hs ↦ hinf hs, ?_⟩
  · simpa only [f, ha.2.1, hb.2.1, div_one] using hinf h1
  intro r hr
  rcases hr.eq_or_lt with rfl | hr
  · simp [ray_zero ha hb]
  have hp (n : ℕ) : 0 < r / ((n : ℝ) + 1) := div_pos hr (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, r / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [eventually_parameter hr.le] with n hn
    exact ⟨hp n, hn.2⟩
  have hf : Tendsto (fun n : ℕ ↦ f (r / ((n : ℝ) + 1))) atTop (𝓝 (sInf S)) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      exact hev.mono (fun n hn ↦ hl.trans_le (hinf hn))
    · intro u hu
      obtain ⟨_, ⟨s, hs, rfl⟩, hsu⟩ := exists_lt_of_csInf_lt hne hu
      filter_upwards [hev, (tendsto_parameter r).eventually_lt_const hs.1] with n hn hns
      exact ((ratio_mono hB ha hb) hn hs hns.le).trans_lt hsu
  apply tendsto_nhds_unique (tendsto_dist ha hb hr.le hr.le)
  apply ((hf.const_mul r).mono_left (Ultrafilter.of_le _)).congr
  intro n
  dsimp [f]
  field_simp
end CurvatureBlowup

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CurvatureBlowup/BlowupGeodesic.lean
section

/-!
# Geodesics in the space of limiting rays

Coordinate segments between bounded representatives give constant-speed
segments between arbitrary points of the pointed metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace CurvatureBlowup

open HyperbolicObstruction MetricLimit Filter Topology Set

variable {X : Type*} [MetricSpace X]

private theorem scaled_isGeodesic (g : IsGeodesic X) {r : ℝ} (hr : 0 < r) :
    IsGeodesic (MetricScale.Space r hr X) := by
  intro x y
  obtain ⟨γ, hγ⟩ := g x.val y.val
  refine ⟨fun t ↦ ⟨γ t⟩, MetricScale.Space.ext hγ.1, MetricScale.Space.ext hγ.2.1, ?_⟩
  intro s hs t ht
  change r * dist (γ s) (γ t) = |s - t| * (r * dist x.val y.val)
  rw [hγ.2.2 _ hs _ ht]
  ring

private theorem limit_isGeodesic {Z : ℕ → Type*} [∀ n, MetricSpace (Z n)]
    {o : ∀ n, Z n} {ω : Ultrafilter ℕ} (g : ∀ n, IsGeodesic (Z n)) :
    IsGeodesic (MetricLimit.Space (U := ω) (X := Z) (o := o)) := by
  intro x y
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
  choose γ hγ using fun n ↦ g n (x.val n) (y.val n)
  let sec (t : ℝ) : Bounded ω Z o := if ht : t ∈ Icc (0 : ℝ) 1 then
    ⟨fun n ↦ γ n t, by
      obtain ⟨R, hR⟩ := x.bound
      obtain ⟨S, hS⟩ := bounded_dist x y
      refine ⟨R + S, fun n ↦ (dist_triangle _ (x.val n) _).trans ?_⟩
      rw [(hγ n).dist_from_source ht]
      exact add_le_add (hR n) ((mul_le_of_le_one_left dist_nonneg ht.2).trans (hS n).2)⟩
    else x
  have hsec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) : (sec t).val n = γ n t := by
    simp only [sec, dite_eq_left ht]
  refine ⟨fun t ↦ point (sec t), ?_, ?_, ?_⟩
  · apply congrArg SeparationQuotient.mk
    exact Bounded.ext (funext fun n ↦ (hsec (by norm_num) n).trans (hγ n).1)
  · apply congrArg SeparationQuotient.mk
    exact Bounded.ext (funext fun n ↦ (hsec (by norm_num) n).trans (hγ n).2.1)
  · intro s hs t ht
    apply tendsto_nhds_unique (tendsto_point_dist _ _)
    apply ((tendsto_point_dist x y).const_mul |s-t|).congr
    intro n
    simp only [hsec hs, hsec ht, (hγ n).2.2 s hs t ht]

/-- The common ambient space of all limiting rays is geodesic. -/
theorem isGeodesic (g : IsGeodesic X) (o : X) : IsGeodesic (Space o) :=
  limit_isGeodesic (fun n ↦ scaled_isGeodesic g (inv_pos.mpr (scale_pos n)))

end CurvatureBlowup

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Comparison.lean
section

/-! # The squared midpoint comparison from tangent sectors

On a Euclidean sector the squared distance from a point of one boundary ray to
a fixed point of the other is a quadratic polynomial. For opposite boundary rays the
triangle inequality forces a sign on the sum of the linear coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set HyperbolicObstruction

/-- The boundary distance formula in the Euclidean sector with edge speeds
`A`, `B` and equal-parameter separation speed `c`, including degenerate sectors. -/
def QuadraticRaySectors (X : Type*) [MetricSpace X] : Prop :=
  ∀ (a b : ℝ → X) (A B c : ℝ), a 0 = b 0 →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (a s) (a t) = |s - t| * A) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (b s) (b t) = |s - t| * B) →
    (∀ t : ℝ, 0 ≤ t → dist (a t) (b t) = t * c) →
    ∀ T : ℝ, 0 < T → dist (a T) (b 1) ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2)

/-- Opposite rays with Euclidean sectors obey squared midpoint comparison at scale one.
Squaring the triangle inequality first gives the sign without an angle or a division
by either of the ray speeds. -/
theorem midpoint_bound_of_opposite_sectors {Y : Type*} [MetricSpace Y]
    (a b : ℝ → Y) (z : Y) (A B c d : ℝ)
    (hab : ∀ T : ℝ, 0 < T → dist (a T) (b T) = 2 * T * A)
    (hac : ∀ T : ℝ, 0 < T → dist (a T) z ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (c ^ 2 - A ^ 2 - B ^ 2))
    (hbc : ∀ T : ℝ, 0 < T → dist (b T) z ^ 2 =
      (T * A) ^ 2 + B ^ 2 + T * (d ^ 2 - A ^ 2 - B ^ 2)) :
    2 * A ^ 2 + 2 * B ^ 2 ≤ c ^ 2 + d ^ 2 := by
  by_contra! hfail
  let gap := 2 * A ^ 2 + 2 * B ^ 2 - (c ^ 2 + d ^ 2)
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let T := 1 + 2 * B ^ 2 / gap
  have hT : 0 < T := by dsimp [T]; positivity
  have hlarge : T * gap = gap + 2 * B ^ 2 := by
    dsimp [T]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hgap.ne']
  have htri := dist_triangle (a T) z (b T)
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr htri
  rw [hab T hT, dist_comm z (b T)] at hsq
  have hs : (2 * T * A) ^ 2 ≤
      2 * (dist (a T) z ^ 2 + dist (b T) z ^ 2) := by
    nlinarith [sq_nonneg (dist (a T) z - dist (b T) z)]
  rw [hac T hT, hbc T hT] at hs
  dsimp only [gap] at hlarge
  nlinarith

variable {X : Type*} [MetricSpace X]

/-- Geodesics from a metric midpoint toward the two endpoints stay opposite. -/
theorem opposite_segment_separation {x y m : X} {a b : ℝ → X}
    (ha : IsSegment a m x) (hb : IsSegment b m y)
    (hm : dist m x + dist m y = dist x y) {s : ℝ} (hs : s ∈ Icc 0 1) :
    dist (a s) (b s) = s * dist x y := by
  have hax := ha.2.2 s hs 1 (by norm_num)
  have hby := hb.2.2 s hs 1 (by norm_num)
  rw [ha.2.1, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hax
  rw [hb.2.1, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hby
  have h := dist_triangle (a s) m (b s)
  rw [dist_comm (a s) m, ha.dist_from_source hs, hb.dist_from_source hs] at h
  have h' := dist_triangle4 x (a s) (b s) y
  rw [dist_comm x (a s), hax, hby] at h'
  rw [← hm]
  nlinarith

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Midpoint.lean
section

/-! # Midpoint comparison in a spectral geodesic space

The blow-up at a midpoint supplies opposite rays and a third ray. The quadratic
distance law on its two sectors gives the midpoint inequality. At equality the
two original equal-parameter separation ratios already attained their infima.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set CurvatureBlowup

variable {X : Type*} [MetricSpace X]

/-- The midpoint estimate and its equality case for three segments out of a
midpoint, using the quadratic sector law in its pointed blow-up. -/
theorem midpoint_comparison_of_quadratic_blowup
    (hB : RadialBusemann X) {m x y z : X} (hsec : QuadraticRaySectors (Space m))
    {a b w : ℝ → X} (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2) :
    2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2 ∧
    (2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2 →
      ∀ s ∈ Icc (0 : ℝ) 1,
        dist (a s) (w s) = s * dist x z ∧ dist (b s) (w s) = s * dist y z) := by
  obtain ⟨c, hc, hcx, hcr, hcw⟩ := dist_pair hB ha hw
  obtain ⟨d, hd, hdy, hdr, hdw⟩ := dist_pair hB hb hw
  have hop (T : ℝ) (hT : 0 < T) : dist (ray ha T) (ray hb T) = 2 * T * dist m x := by
    rw [dist_opposite ha hb (fun _ hs ↦ opposite_segment_separation ha hb (by linarith) hs) hT.le]
    rw [hmx]
    ring
  have poly {p : X} {r : ℝ → X} (hr : IsSegment r m p) {e : ℝ}
      (he : ∀ t, 0 ≤ t → dist (ray hr t) (ray hw t) = t * e) :=
    hsec (ray hr) (ray hw) (dist m p) (dist m z) e (ray_zero hr hw)
      (fun _ _ hs ht ↦ dist_same hr hs ht) (fun _ _ hs ht ↦ dist_same hw hs ht) he
  have hbpoly := poly hb hdw
  rw [show dist m y = dist m x by linarith] at hbpoly
  have hmid := midpoint_bound_of_opposite_sectors (ray ha) (ray hb) (ray hw 1)
    (dist m x) (dist m z) c d hop (poly ha hcw) hbpoly
  rw [hmx] at hmid
  rw [dist_comm z m, dist_comm z x, dist_comm z y]
  have hc₂ := (sq_le_sq₀ hc dist_nonneg).mpr hcx
  have hd₂ := (sq_le_sq₀ hd dist_nonneg).mpr hdy
  refine ⟨by linarith, ?_⟩
  intro heq s hs
  have hceq : c = dist x z := by nlinarith
  have hdeq : d = dist y z := by nlinarith
  subst c d
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · simp [ha.1, hb.1, hw.1]
  · exact ⟨le_antisymm (hB m x z a w ha hw s hs)
        (by simpa [mul_comm] using (le_div_iff₀ hspos).mp (hcr s ⟨hspos, hs.2⟩)),
      le_antisymm (hB m y z b w hb hw s hs)
        (by simpa [mul_comm] using (le_div_iff₀ hspos).mp (hdr s ⟨hspos, hs.2⟩))⟩

/-- Quadratic sectors at every tangent midpoint give the CAT(0) inequality
on every whole geodesic segment. -/
theorem catZero_of_quadratic_blowups (g : IsGeodesic X) (hB : RadialBusemann X)
    (hsec : ∀ o : X, QuadraticRaySectors (Space o)) : CATZero X := by
  apply catZero_of_segment_midpoint g
  intro γ x y hγ z
  let m := γ (1 / 2)
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmx : dist m x = dist x y / 2 := by
    rw [dist_comm]
    simpa [m, div_eq_mul_inv, mul_comm] using hγ.dist_from_source ht
  have hmy : dist m y = dist x y / 2 := by
    have h := hγ.2.2 _ ht 1 (by norm_num)
    rw [hγ.2.1] at h
    norm_num at h
    simpa [m, div_eq_mul_inv, mul_comm] using h
  obtain ⟨a, ha⟩ := g m x
  obtain ⟨b, hb⟩ := g m y
  obtain ⟨w, hw⟩ := g m z
  have h := (midpoint_comparison_of_quadratic_blowup hB (hsec m) ha hb hw hmx hmy).1
  change dist z m ^ 2 ≤ _
  linarith

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarFace/PlanarFaceCertificate.lean
section

/-!
# Local certificates for the face permutation of a planar map

Order the ports by vertex name and port number. Each port reports the least
port on its face cycle and the forward distance to that port. The local
successor equations force both reports. Counting one minimum per orbit
recovers the face count in the Euler test.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarFace

open Equiv Equiv.Perm
open HyperbolicObstruction.PictureSwitch

variable {D : Type*} [LinearOrder D] [Fintype D] (φ : Perm D)

/-- Ports visited on the face through `d`. -/
def orbit (d : D) : Finset D := Finset.univ.filter (φ.SameCycle d)

@[simp] theorem mem_orbit {d e : D} : e ∈ orbit φ d ↔ φ.SameCycle d e := by
  simp [orbit]

theorem orbit_congr {d e : D} (h : φ.SameCycle d e) : orbit φ d = orbit φ e := by
  ext a
  exact (mem_orbit φ).trans (Iff.trans ⟨h.symm.trans, h.trans⟩ (mem_orbit φ).symm)

theorem self_mem_orbit (d : D) : d ∈ orbit φ d := (mem_orbit φ).2 .rfl

/-- True least port on the directed face cycle. -/
def leastPort (d : D) : D := (orbit φ d).min' ⟨d, self_mem_orbit φ d⟩

theorem sameCycle_leastPort (d : D) : φ.SameCycle d (leastPort φ d) :=
  (mem_orbit φ).1 (Finset.min'_mem ..)

theorem leastPort_le {d e : D} (h : φ.SameCycle d e) : leastPort φ d ≤ e :=
  Finset.min'_le _ _ ((mem_orbit φ).2 h)

theorem leastPort_congr {d e : D} (h : φ.SameCycle d e) : leastPort φ d = leastPort φ e :=
  le_antisymm (leastPort_le φ (h.trans (sameCycle_leastPort φ e)))
    (leastPort_le φ (h.symm.trans (sameCycle_leastPort φ d)))

@[simp] theorem leastPort_apply (d : D) : leastPort φ (φ d) = leastPort φ d :=
  leastPort_congr φ SameCycle.rfl.apply_left

/-- The number of forward steps to the first visit to the least port. -/
def forwardDistance (d : D) : ℕ := Nat.find (sameCycle_leastPort φ d).exists_nat_pow_eq

theorem forwardDistance_hits (d : D) : (φ ^ forwardDistance φ d) d = leastPort φ d :=
  Nat.find_spec (sameCycle_leastPort φ d).exists_nat_pow_eq

theorem forwardDistance_le {d : D} {k : ℕ} (h : (φ ^ k) d = leastPort φ d) :
    forwardDistance φ d ≤ k := Nat.find_min' _ h

theorem forwardDistance_zero_iff {d : D} : forwardDistance φ d = 0 ↔ leastPort φ d = d := by
  constructor
  · intro h
    have hf := forwardDistance_hits φ d
    simpa [h] using hf.symm
  · intro h
    exact Nat.eq_zero_of_le_zero (forwardDistance_le φ (k := 0) (by simpa using h.symm))

theorem forwardDistance_succ {d : D} (h : leastPort φ d ≠ d) :
    forwardDistance φ d = forwardDistance φ (φ d) + 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt (forwardDistance_zero_iff φ).1 h)
  have hhit := forwardDistance_hits φ d
  rw [hk, pow_succ, mul_apply, ← leastPort_apply φ d] at hhit
  have h₁ := forwardDistance_le φ hhit
  have h₂ := forwardDistance_hits φ (φ d)
  rw [leastPort_apply, ← mul_apply, ← pow_succ] at h₂
  have h₃ := forwardDistance_le φ h₂
  omega

theorem forwardDistance_lt_card (d : D) : forwardDistance φ d < Fintype.card D := by
  have hcycle : φ.IsCycleOn (orbit φ d) := by
    constructor
    · refine ⟨fun x hx => (mem_orbit φ).2 ((mem_orbit φ).1 hx).apply_right,
        φ.injective.injOn, ?_⟩
      exact fun y hy => ⟨φ.symm y, (mem_orbit φ).2 ((mem_orbit φ).1 hy).symm_apply_right,
        φ.apply_symm_apply y⟩
    · exact fun _ hx _ hy => ((mem_orbit φ).1 hx).symm.trans ((mem_orbit φ).1 hy)
  have hm := (mem_orbit φ).2 (sameCycle_leastPort φ d)
  obtain ⟨k, hk, hhit⟩ := hcycle.exists_pow_eq (self_mem_orbit φ d) hm
  exact lt_of_le_of_lt (forwardDistance_le φ hhit) (hk.trans_le (Finset.card_le_univ _))

/-- The manuscript's local tests involve only the port and its face successor. -/
structure Valid (record : D → D × ℕ) : Prop where
  constant : ∀ d, (record (φ d)).1 = (record d).1
  lower : ∀ d, (record d).1 ≤ d
  zero : ∀ d, (record d).1 = d → (record d).2 = 0
  step : ∀ d, (record d).1 ≠ d → (record d).2 = (record (φ d)).2 + 1

/-- The true orbit minimum and first hitting distance pass the local checks. -/
theorem canonical_valid : Valid φ (fun d => (leastPort φ d, forwardDistance φ d)) :=
  ⟨leastPort_apply φ, fun _ => leastPort_le φ .rfl, fun _ => (forwardDistance_zero_iff φ).2,
    fun _ => forwardDistance_succ φ⟩

variable {φ} {record : D → D × ℕ}

omit [Fintype D] in
theorem Valid.constant_pow (h : Valid φ record) (d : D) (k : ℕ) :
    (record ((φ ^ k) d)).1 = (record d).1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, h.constant, ih]

omit [Fintype D] in
/-- Following the stated number of forward steps actually attains the claimed
minimum. -/
theorem Valid.hits (h : Valid φ record) (d : D) : (φ ^ (record d).2) d = (record d).1 := by
  generalize hn : (record d).2 = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hd : (record d).1 = d
    · rw [← hn, h.zero d hd, pow_zero, one_apply, hd]
    · have hs := h.step d hd
      have hrec := ih (record (φ d)).2 (by omega) (φ d) rfl
      rw [← hn, hs, pow_succ, mul_apply, hrec, h.constant]

theorem Valid.eq_leastPort (h : Valid φ record) (d : D) : (record d).1 = leastPort φ d := by
  have hhit := h.hits d
  have hin : φ.SameCycle d (record d).1 := hhit ▸ SameCycle.rfl.pow_right
  refine le_antisymm ?_ (leastPort_le φ hin)
  rw [← forwardDistance_hits φ d, ← h.constant_pow d (forwardDistance φ d)]
  exact h.lower _

/-- The tests have exactly one accepted record at every port. -/
theorem Valid.eq_canonical (h : Valid φ record) (d : D) :
    record d = (leastPort φ d, forwardDistance φ d) := by
  refine Prod.ext (h.eq_leastPort d) ?_
  generalize hn : (record d).2 = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hd : (record d).1 = d
    · rw [← hn, h.zero d hd, (forwardDistance_zero_iff φ).2 ((h.eq_leastPort d).symm.trans hd)]
    · have hs := h.step d hd
      have hrec := ih (record (φ d)).2 (by omega) (φ d) rfl
      rw [← hn, hs, forwardDistance_succ φ (fun h' => hd ((h.eq_leastPort d).trans h')), hrec]

variable (φ)

/-- Ports witnessing one face each. -/
def minima : Finset D := Finset.univ.filter fun d => leastPort φ d = d

@[simp] theorem mem_minima {d : D} : d ∈ minima φ ↔ leastPort φ d = d := by simp [minima]

/-- The least ports are in bijection with the cycles, including one-port cycles. -/
def classEquivMinima : Quotient (SameCycle.setoid φ) ≃ ↥(minima φ) where
  toFun := Quotient.lift (fun d => ⟨leastPort φ d,
    (mem_minima φ).2 (leastPort_congr φ (sameCycle_leastPort φ d).symm)⟩)
    (fun _ _ h => Subtype.ext (leastPort_congr φ h))
  invFun d := Quotient.mk _ d.val
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h d => exact Quotient.sound (sameCycle_leastPort φ d).symm
  right_inv d := Subtype.ext ((mem_minima φ).1 d.property)

theorem card_minima : ((minima φ).card : ℤ) = cycles φ := by
  rw [cycles_eq_card_classes]
  have h : (minima φ).card = Nat.card (VertexClasses φ) := by
    simpa only [Nat.card_eq_fintype_card (α := ↥(minima φ)), Fintype.card_coe] using
      (Nat.card_congr (classEquivMinima φ)).symm
  exact_mod_cast h

/-- The reported face count uses the single exterior face for an edgeless,
one-vertex connected map. -/
def faceCount (record : D → D × ℕ) : ℕ :=
  if Fintype.card D = 0 then 1 else (Finset.univ.filter fun d => (record d).1 = d).card

theorem faceCount_dartless [IsEmpty D] (record : D → D × ℕ) : faceCount record = 1 := by
  simp [faceCount]

variable {φ} in
theorem faceCount_eq_cycles [Nonempty D] (h : Valid φ record) :
    (faceCount record : ℤ) = cycles φ := by
  classical
  unfold faceCount
  simp only [Fintype.card_ne_zero, ↓reduceIte]
  have he : (Finset.univ.filter fun d => (record d).1 = d) = minima φ := by
    ext d
    simp [h.eq_leastPort]
  rw [he, card_minima]

omit [LinearOrder D] [Fintype D] in
/-- Cross each port to its partner before taking the cyclic successor at
that vertex. In the side-pairing API this is exactly the face permutation. -/
theorem crossThenSuccessor (M : PictureMap D) : M.vertex * M.edge = M.face := by
  rw [PictureMap.vertex, mul_assoc, M.edge_sq, mul_one]

/-- For a connected map with ports the local face count yields exactly the
combinatorial genus-zero Euler test on its oriented side pairing. -/
theorem euler_test_iff [Nonempty D] (M : PictureMap D)
    (hconn : Nat.card (Quotient M.components) = 1)
    (h : Valid (M.vertex * M.edge) record) :
    cycles M.vertex - (Fintype.card D : ℤ) / 2 + faceCount record = 2 ↔ M.GenusZero := by
  rw [crossThenSuccessor] at h
  rw [faceCount_eq_cycles h, PictureMap.GenusZero, hconn, PictureMap.euler]
  push_cast
  omega

/-- The connected map with no ports has one vertex and one face. -/
theorem euler_test_dartless [IsEmpty D] (record : D → D × ℕ) :
    (1 : ℤ) - (Fintype.card D : ℤ) / 2 + faceCount record = 2 := by
  simp [faceCount_dartless]

end PlanarFace

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarSurgery/PlanarPatchContour.lean
section

/-! # Spanning-tree boundary orders in the patch replacement

Run Kruskal on the actual internal edges in dart order. Its retained bands and
the vertex disks have one boundary walk per connected patch. Filtering that
walk to the external darts gives the stub list, with every stub appearing once.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D P : Type*} [LinearOrder D] [Fintype D] [DecidableEq P] (M : PictureMap D)
  (patch : M.GraphVertex → P)

/-- Ordered internal pairs. Both directions may be offered to Kruskal. -/
def internalPairs : List (D × D) :=
  ((Finset.univ.filter fun d => patch (M.vertexClass d) = patch (M.vertexClass (M.edge d))).sort
    (· ≤ ·)).map fun d => (d, M.edge d)

@[simp] theorem mem_internalPairs {x y : D} : (x, y) ∈ internalPairs M patch ↔
    M.edge x = y ∧ patch (M.vertexClass x) = patch (M.vertexClass y) := by
  simp [internalPairs]
  grind

private theorem joins_pair_mem {A : Type*} (s : Setoid A) (l : List (A × A)) {x y : A}
    (h : (x, y) ∈ l) : joins s l x y := by
  induction l generalizing s with
  | nil => simp at h
  | cons ab l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_joins (glue s x y) l (glue_pair s x y)
    · exact ih _ h

private theorem patch_joins (hc : ∀ i, (M.underlyingGraph.induce {v | patch v = i}).Preconnected) :
    joins (SameCycle.setoid M.vertex) (internalPairs M patch) =
      Setoid.ker (fun d => patch (M.vertexClass d)) := by
  let s := joins (SameCycle.setoid M.vertex) (internalPairs M patch)
  apply le_antisymm
  · apply joins_le
    · intro x y h
      exact congrArg patch ((M.vertexClass_eq_iff x y).mpr h)
    · intro ⟨x, y⟩ h
      exact (mem_internalPairs M patch).mp h |>.2
  · intro x y he
    let f : M.GraphVertex → Quotient s := Quotient.map id (fun _ _ h => le_joins _ _ h)
    let i := patch (M.vertexClass x)
    have move {v w : {v : M.GraphVertex // patch v = i}}
        (h : (M.underlyingGraph.induce {v | patch v = i}).Adj v w) : f v = f w := by
      change M.underlyingGraph.Adj v.val w.val at h
      obtain ⟨_, z, hz, hz'⟩ := h
      rw [← hz, ← hz']
      apply Quotient.sound
      apply joins_pair_mem
      exact (mem_internalPairs M patch).mpr ⟨rfl, by simp only [id_eq, hz, hz', v.property, w.property]⟩
    obtain ⟨walk⟩ := hc i ⟨M.vertexClass x, rfl⟩ ⟨M.vertexClass y, he.symm⟩
    have eq_end {v w : {v : M.GraphVertex // patch v = i}}
        (p : (M.underlyingGraph.induce {v | patch v = i}).Walk v w) : f v = f w := by
      induction p with
      | nil => rfl
      | cons h p ih => exact (move h).trans ih
    exact Quotient.exact (eq_end walk)

/-- Turning around the tree neighborhood means crossing a retained edge when
one is present, then turning at the incident vertex. -/
def contour : Perm D := M.vertex * swaps (forestEdges (SameCycle.setoid M.vertex) (internalPairs M patch))

/-- A connected patch has exactly one boundary cycle after retaining its
spanning tree, even if it surrounds another patch in the full map. -/
theorem contour_sameCycle (hc : ∀ i, (M.underlyingGraph.induce {v | patch v = i}).Preconnected)
    (x y : D) : (contour M patch).SameCycle x y ↔ patch (M.vertexClass x) = patch (M.vertexClass y) := by
  let s := SameCycle.setoid M.vertex
  let l := internalPairs M patch
  have hle : SameCycle.setoid (contour M patch) ≤ joins s l := by
    rw [← forestEdges_joins s l]
    exact sameCycle_joins le_rfl _
  have heq : SameCycle.setoid (contour M patch) = joins s l := by
    apply setoid_eq_of_card_eq hle
    have hCycle := forestEdges_cycles M.vertex s le_rfl l
    have hCard := forestEdges_card s l
    change cycles (contour M patch) = cycles M.vertex - _ at hCycle
    rw [cycles_eq_card_classes, cycles_eq_card_classes] at hCycle
    change (Nat.card (Quotient (joins s l)) : ℤ) + (forestEdges s l).length =
      Nat.card (Quotient (SameCycle.setoid M.vertex)) at hCard
    change (Nat.card (Quotient (SameCycle.setoid (contour M patch))) : ℤ) =
      Nat.card (Quotient (SameCycle.setoid M.vertex)) - (forestEdges s l).length at hCycle
    omega
  change SameCycle.setoid (contour M patch) x y ↔ _
  rw [heq, patch_joins M patch hc]
  rfl

/-- Enumerate the boundary in its positive orientation, based at the chosen
port. Fixed ports give a singleton boundary. -/
def boundaryWalk (x : D) : List D :=
  let f := contour M patch
  if f x = x then [x] else f.toList x

theorem boundaryWalk_spec (x : D) :
    IsBoundary (contour M patch) (boundaryWalk M patch x) ∧ x ∈ boundaryWalk M patch x := by
  let f := contour M patch
  change IsBoundary f (if f x = x then [x] else f.toList x) ∧ _
  by_cases h : f x = x
  · simp only [h, ite_true, boundaryWalk, ← show f = contour M patch from rfl,
      List.mem_singleton, and_true]
    refine ⟨by simp, ?_⟩
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    simpa only [List.formPerm_singleton, one_apply] using h
  · have hx := mem_support.mpr h
    have hlist : x ∈ f.toList x := mem_toList_iff.mpr ⟨SameCycle.rfl, hx⟩
    rw [ite_eq_right h]
    refine ⟨⟨f.nodup_toList x, ?_⟩, ?_⟩
    · intro y hy
      rw [formPerm_toList, cycleOf_apply, ite_eq_left (mem_toList_iff.mp hy).1]
    · simpa only [boundaryWalk, ← show f = contour M patch from rfl, ite_eq_right h] using hlist

/-- Drop all internal ports after traversing the chosen tree. -/
def stubOrder (x : D) : List D := (boundaryWalk M patch x).filter
  (fun y => decide (patch (M.vertexClass y) ≠ patch (M.vertexClass (M.edge y))))

theorem stubOrder_nodup (x : D) : (stubOrder M patch x).Nodup :=
  (boundaryWalk_spec M patch x).1.nodup.filter _

theorem mem_stubOrder (hc : ∀ i, (M.underlyingGraph.induce {v | patch v = i}).Preconnected)
    (x y : D) : y ∈ stubOrder M patch x ↔ patch (M.vertexClass x) = patch (M.vertexClass y) ∧
      patch (M.vertexClass y) ≠ patch (M.vertexClass (M.edge y)) := by
  obtain ⟨h, hx⟩ := boundaryWalk_spec M patch x
  simp only [stubOrder, List.mem_filter, decide_eq_true_eq]
  refine and_congr_left fun _ => ?_
  exact (Iff.intro (h.sameCycle hx) (h.mem_of_sameCycle hx)).trans (contour_sameCycle M patch hc x y)

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarSurgery/PlanarForestEuler.lean
section

/-! # Euler's equation after retaining patch forests

A forest band joins two vertex cycles. Each such band decreases the number of
vertices by one and accounts for two darts. In the disk contour model the
only other retained bands are the exterior wires. Counting with these literal
subpairings works even when redundant edges of the old patch were loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D : Type*} [DecidableEq D] [Fintype D]

private theorem swap_count_lower (p : Perm D) (l : List (D × D)) :
    cycles p - l.length ≤ cycles (p * swaps l) := by
  induction l generalizing p with
  | nil => simp [swaps]
  | cons ab l ih =>
    have h := ih (p * swap ab.1 ab.2)
    have hstep : cycles p - 1 ≤ cycles (p * swap ab.1 ab.2) := by
      by_cases he : ab.1 = ab.2
      · rw [he,show swap ab.2 ab.2 = 1 from swap_self _, mul_one]
        omega
      by_cases hs : p.SameCycle ab.1 ab.2
      · rw [cycles_split_right p he hs]
        omega
      · have := cycles_merge_right p hs
        omega
    change cycles p - _ ≤ cycles (p * (swap ab.1 ab.2 * swaps l))
    rw [← mul_assoc]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem swaps_support_le (l : List (D × D)) :
    (swaps l).support.card ≤ 2 * l.length := by
  induction l with
  | nil => simp [swaps]
  | cons ab l ih =>
    have hb : (swap ab.1 ab.2).support.card ≤ 2 := by
      by_cases he : ab.1 = ab.2
      · simp [he]
      · rw [card_support_swap he]
    have h := (Finset.card_le_card (support_mul_le (swap ab.1 ab.2) (swaps l))).trans
      (Finset.card_union_le _ _)
    change (swap ab.1 ab.2 * swaps l).support.card ≤ _
    simp only [List.length_cons]
    omega

omit [Fintype D] in
/-- Any product of actual paired-wire swaps fixes a dart or sends it to its partner. -/
theorem swaps_paired_sub (q : Perm D) (sq : q*q = 1) (l : List (D × D))
    (paired : ∀ ab ∈ l, q ab.1 = ab.2) (x : D) : swaps l x = x ∨ swaps l x = q x := by
  have inv (a : D) : q (q a) = a := congrArg (fun f : Perm D => f a) sq
  have one {a b : D} (hab : q a = b) (z : D) : swap a b z = z ∨ swap a b z = q z := by
    by_cases ha : z = a
    · subst z; exact Or.inr ((swap_apply_left a b).trans hab.symm)
    by_cases hb : z = b
    · subst z; exact Or.inr ((swap_apply_right a b).trans (hab ▸ inv a).symm)
    exact Or.inl (swap_apply_of_ne_of_ne ha hb)
  induction l with
  | nil => exact Or.inl rfl
  | cons ab l ih =>
    have h := one (paired ab List.mem_cons_self) (swaps l x)
    change swap ab.1 ab.2 (swaps l x) = x ∨ swap ab.1 ab.2 (swaps l x) = q x
    rcases ih (fun cd hm => paired cd (List.mem_cons_of_mem _ hm)) with he | he
    · simpa only [he] using h
    · rw [he] at h ⊢
      exact (h.imp_right fun hh => hh.trans (inv x)).symm

omit [Fintype D] in
/-- The paired ports may include fixed stubs. Every partial product of the
actual wire swaps remains an involution on the same named ports. -/
theorem swaps_paired_sq (q : Perm D) (sq : q*q = 1) (l : List (D × D))
    (paired : ∀ ab ∈ l, q ab.1 = ab.2) : swaps l * swaps l = 1 := by
  ext x
  have inv : q (q x) = x := congrArg (fun f : Perm D => f x) sq
  rcases swaps_paired_sub q sq l paired x with he | he
  · simp [mul_apply,he]
  · change swaps l (swaps l x) = x
    rw [he]
    rcases swaps_paired_sub q sq l paired (q x) with hh | hh
    · exact hh.trans ((swaps l).injective (he.trans hh.symm)).symm
    · exact hh.trans inv

/-- Each retained edge joins distinct vertex cycles. If its swaps are
disjoint actual edge pairs, the cycle drop counts exactly half the support. -/
theorem forest_support_card_of_sq (v : Perm D) (l : List (D × D))
    (sq : let f := swaps (forestEdges (SameCycle.setoid v) l); f*f = 1) :
    (swaps (forestEdges (SameCycle.setoid v) l)).support.card =
      2 * (forestEdges (SameCycle.setoid v) l).length := by
  let t := forestEdges (SameCycle.setoid v) l
  let f := swaps t
  obtain ⟨pairs, hp, hn, _⟩ := involution_pairs f sq
  change swaps pairs = f at hp
  have lower := swap_count_lower v pairs
  rw [hp] at lower
  have upper := forestEdges_cycles v (SameCycle.setoid v) le_rfl l
  change cycles (v * f) = cycles v - t.length at upper
  have small := swaps_support_le t
  change f.support.card ≤ 2 * t.length at small
  change f.support.card = 2 * t.length
  omega

/-- For a list of paired darts retained by Kruskal, the support of the
resulting involution has exactly two darts for each retained edge. -/
theorem forest_support_card (M : PictureMap D) (l : List (D × D))
    (paired : ∀ ab ∈ l, M.edge ab.1 = ab.2) :
    (swaps (forestEdges (SameCycle.setoid M.vertex) l)).support.card =
      2 * (forestEdges (SameCycle.setoid M.vertex) l).length :=
  forest_support_card_of_sq M.vertex l (swaps_paired_sq M.edge M.edge_sq _
    (fun ab h => paired ab ((forestEdges_sublist _ _).subset h)))

omit [DecidableEq D] in
private theorem setoid_disjoint_mul {f e : Perm D} (dis : f.Disjoint e) :
    SameCycle.setoid (f*e) = SameCycle.setoid f ⊔ SameCycle.setoid e := by
  apply le_antisymm (sameCycle_mul_le le_sup_left le_sup_right)
  have left {s t : Perm D} (hst : s.Disjoint t) : SameCycle.setoid s ≤ SameCycle.setoid (s*t) := by
    apply sameCycle_le_of_apply
    intro x
    rcases hst x with h | h
    · rw [h]
    · have h' : (s*t) x = s x := by simp only [mul_apply,h]
      rw [← h']
      exact SameCycle.rfl.apply_right
  exact sup_le (left dis) (dis.commute.eq ▸ left dis.symm)

variable (M : PictureMap D)

/-- Algebraic form of forest contraction for disjoint forest and exterior
subpairings. The contracted vertex cycles are the components of the forest. -/
theorem subpairing_forest_euler (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x) (he : ∀ x, e x = x ∨ e x = M.edge x)
    (dis : f.Disjoint e)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2)
    (hspan : SameCycle.setoid (M.vertex*f) = SameCycle.setoid M.vertex ⊔ SameCycle.setoid f)
    (hs : M.GenusZero) :
    cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient (SameCycle.setoid (M.vertex*f) ⊔ SameCycle.setoid e)) : ℤ) := by
  have h := M.subpairing_euler (f*e) (M.subpairing_mul f e hf he) hs
  obtain ⟨l,_,hl,_⟩ := involution_pairs f (M.subpairing_sq f hf)
  rw [setoid_disjoint_mul dis,← sup_assoc,← hspan,dis.card_support_mul,Nat.cast_add,
    ← mul_assoc] at h
  omega

/-- An exhaustive disjoint subpairing crosses every original edge. -/
theorem full_pairing_of_support_card (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x) (he : ∀ x, e x = x ∨ e x = M.edge x)
    (dis : f.Disjoint e) (hc : Fintype.card D ≤ f.support.card + e.support.card) :
    f*e = M.edge := by
  have hcard : (f*e).support.card = Fintype.card D :=
    le_antisymm (Finset.card_le_univ _) (dis.card_support_mul ▸ hc)
  have hu := Finset.eq_univ_of_card _ hcard
  ext x
  exact (M.subpairing_mul f e hf he x).resolve_left
    (mem_support.mp (hu ▸ Finset.mem_univ x))

/-- If every internal edge is a forest edge, the contour Euler equation
also implies sphericity of the original ribbon map. -/
theorem forest_euler_iff_of_full (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x) (dis : f.Disjoint e) (full : f*e = M.edge)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2) :
    (cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient M.components) : ℤ)) ↔ M.GenusZero := by
  have hD : M.edge.support = Finset.univ := by ext x; simp [mem_support,M.edge_ne]
  have hadd := dis.card_support_mul
  rw [full, hD, Finset.card_univ] at hadd
  obtain ⟨l,_,hl,_⟩ := involution_pairs f (M.subpairing_sq f hf)
  have hface : (M.vertex*f)*e = M.face := by
    rw [mul_assoc,full,PictureMap.vertex,mul_assoc,M.edge_sq,mul_one]
  rw [hface,hcy,PictureMap.GenusZero,PictureMap.euler]
  omega

variable {P : Type*} [DecidableEq P] (k : D → P)

/-- Inputs in occurrence coordinates: the contour has one cycle per
occurrence, forest darts stay in their occurrence, and the exterior
pairing crosses exactly at the old cut wires. -/
theorem forest_euler_of_fibers (f e : Perm D)
    (hf : ∀ x, f x = x ∨ f x = M.edge x)
    (hv : ∀ x, k (M.vertex x) = k x) (hk : ∀ x, k (f x) = k x)
    (he : ∀ x, e x = if k x = k (M.edge x) then x else M.edge x)
    (orbit : ∀ x y, (M.vertex*f).SameCycle x y ↔ k x = k y)
    (hcy : cycles (M.vertex*f) = cycles M.vertex - (f.support.card : ℤ)/2)
    (hs : M.GenusZero) :
    cycles (M.vertex*f) + cycles ((M.vertex*f)*e) - (e.support.card : ℤ)/2 =
      2 * (Nat.card (Quotient M.components) : ℤ) := by
  have esub (x : D) : e x = x ∨ e x = M.edge x := by rw [he]; split <;> simp
  have dis : f.Disjoint e := by
    intro x
    rcases hf x with h | h
    · exact Or.inl h
    · have heq := hk x
      rw [h] at heq
      exact Or.inr (by simp [he,heq.symm])
  have span : SameCycle.setoid (M.vertex*f) = SameCycle.setoid M.vertex ⊔ SameCycle.setoid f := by
    apply le_antisymm (sameCycle_mul_le le_sup_left le_sup_right)
    exact sup_le (sameCycle_le_of_apply fun x => (orbit _ _).mpr (hv x).symm)
      (sameCycle_le_of_apply fun x => (orbit _ _).mpr (hk x).symm)
  have sub {q : Perm D} (h : ∀ x, q x = x ∨ q x = M.edge x) : SameCycle.setoid q ≤ M.components := by
    apply sameCycle_le_of_apply
    intro x
    rcases h x with h | h <;> rw [h]
    exact M.edge_le_components SameCycle.rfl.apply_right
  have hcomp : SameCycle.setoid (M.vertex*f) ⊔ SameCycle.setoid e = M.components := by
    apply le_antisymm
    · rw [span]
      exact sup_le (sup_le M.vertex_le_components (sub hf)) (sub esub)
    · apply sup_le
      · rw [span]
        exact le_sup_of_le_left le_sup_left
      · apply sameCycle_le_of_apply
        intro x
        by_cases h : k x = k (M.edge x)
        · exact (show SameCycle.setoid (M.vertex*f) ≤ _ from le_sup_left) ((orbit x _).mpr h)
        · have hx : e x = M.edge x := by simp [he,h]
          exact (show SameCycle.setoid e ≤ _ from le_sup_right)
            (hx ▸ SameCycle.rfl.apply_right (f := e) (x := x))
  rw [← hcomp]
  exact subpairing_forest_euler M f e hf esub dis hcy span hs

omit [DecidableEq P] in
/-- One boundary cycle for each occurrence actually represented by a dart. -/
theorem cycles_eq_occurrences (t : Perm D) (orbit : ∀ x y, t.SameCycle x y ↔ k x = k y) :
    cycles t = Nat.card (Set.range k) := by
  have h : SameCycle.setoid t = Setoid.ker k := Setoid.ext (fun _ _ => orbit _ _)
  rw [cycles_eq_card_classes]
  change (Nat.card (Quotient (SameCycle.setoid t)) : ℤ) = _
  rw [h,Nat.card_congr (Setoid.quotientKerEquivRange k)]

end PlanarSurgery
end

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch
variable {D P : Type*} [LinearOrder D] [Fintype D] [DecidableEq P] (M : PictureMap D) (patch : M.GraphVertex → P)

/-- The old spanning-forest bands determining the contour. -/
def forestPairing : Perm D :=
  swaps (forestEdges (SameCycle.setoid M.vertex) (internalPairs M patch))

/-- Pair precisely those old darts whose endpoints are in distinct patches. -/
def exteriorPairing : Perm D :=
  Function.Involutive.toPerm
    (fun x => if patch (M.vertexClass x) = patch (M.vertexClass (M.edge x)) then x else M.edge x)
    (by
      intro x
      by_cases h : patch (M.vertexClass x) = patch (M.vertexClass (M.edge x))
      · simp [h]
      · simp [h, Ne.symm h, M.edge_edge])

omit [LinearOrder D] [Fintype D] in
theorem exteriorPairing_apply (x : D) :
    exteriorPairing M patch x =
      if patch (M.vertexClass x) = patch (M.vertexClass (M.edge x)) then x else M.edge x := rfl

omit [LinearOrder D] [Fintype D] in
theorem exteriorPairing_sub (x : D) :
    exteriorPairing M patch x = x ∨ exteriorPairing M patch x = M.edge x := by
  rw [exteriorPairing_apply]
  split <;> simp

theorem forestPairing_sub (x : D) :
    forestPairing M patch x = x ∨ forestPairing M patch x = M.edge x :=
  M.swaps_subpairing _ (fun _ h => ((mem_internalPairs M patch).mp
    ((forestEdges_sublist _ _).subset h)).1) x

theorem forestPairing_preserves (x : D) :
    patch (M.vertexClass (forestPairing M patch x)) = patch (M.vertexClass x) := by
  let k := fun x : D => patch (M.vertexClass x)
  have step {a b : D} (h : k a = k b) (x : D) : k (swap a b x) = k x := by
    by_cases hx : x = a
    · simpa [hx] using h.symm
    by_cases hx' : x = b
    · simpa [hx'] using h
    rw [swap_apply_of_ne_of_ne hx hx']
  have all (l : List (D × D)) (h : ∀ ab ∈ l, k ab.1 = k ab.2) : ∀ x, k (swaps l x) = k x := by
    induction l with
    | nil => intro x; rfl
    | cons ab l ih =>
      intro x
      exact (step (h ab (by simp)) _).trans (ih (fun cd hm => h cd (List.mem_cons_of_mem _ hm)) x)
  exact all _ (fun _ h => ((mem_internalPairs M patch).mp ((forestEdges_sublist _ _).subset h)).2) x

theorem forest_disjoint_exterior : (forestPairing M patch).Disjoint (exteriorPairing M patch) := by
  intro x
  rcases forestPairing_sub M patch x with h | h
  · exact Or.inl h
  · have hm := forestPairing_preserves M patch x
    rw [h] at hm
    exact Or.inr (by simp [exteriorPairing_apply,hm.symm])

theorem contour_cycle_cost : cycles (contour M patch) =
    cycles M.vertex - ((forestPairing M patch).support.card : ℤ)/2 := by
  have h := forestEdges_cycles M.vertex (SameCycle.setoid M.vertex) le_rfl (internalPairs M patch)
  have hp := forest_support_card M (internalPairs M patch) (fun ab ha => ((mem_internalPairs M patch).mp ha).1)
  change (forestPairing M patch).support.card = _ at hp
  change cycles (contour M patch) = _ at h
  omega

variable (hc : ∀ i, (M.underlyingGraph.induce {v | patch v = i}).Preconnected)

include hc in
theorem contour_setoid : SameCycle.setoid (contour M patch) =
    SameCycle.setoid M.vertex ⊔ SameCycle.setoid (forestPairing M patch) := by
  apply le_antisymm (sameCycle_mul_le le_sup_left le_sup_right)
  apply sup_le
  · intro x y h
    exact (contour_sameCycle M patch hc x y).mpr (congrArg patch ((M.vertexClass_eq_iff x y).mpr h))
  · apply sameCycle_le_of_apply
    intro x
    exact (contour_sameCycle M patch hc x _).mpr (forestPairing_preserves M patch x).symm

include hc in
theorem contour_components : SameCycle.setoid (contour M patch) ⊔ SameCycle.setoid (exteriorPairing M patch)
    = M.components := by
  apply le_antisymm
  · rw [contour_setoid M patch hc]
    have sub {p : Perm D} (h : ∀ x, p x = x ∨ p x = M.edge x) : SameCycle.setoid p ≤ M.components := by
      apply sameCycle_le_of_apply
      intro x
      rcases h x with h | h <;> rw [h]
      exact M.edge_le_components (SameCycle.rfl.apply_right)
    exact sup_le (sup_le M.vertex_le_components (sub (forestPairing_sub M patch))) (sub (exteriorPairing_sub M patch))
  · apply sup_le
    · rw [contour_setoid M patch hc]
      exact le_sup_of_le_left le_sup_left
    · apply sameCycle_le_of_apply
      intro x
      by_cases h : patch (M.vertexClass x) = patch (M.vertexClass (M.edge x))
      · exact (show SameCycle.setoid (contour M patch) ≤ _ from le_sup_left)
          ((contour_sameCycle M patch hc x _).mpr h)
      · have he : exteriorPairing M patch x = M.edge x := by simp [exteriorPairing_apply,h]
        exact (show SameCycle.setoid (exteriorPairing M patch) ≤ _ from le_sup_right)
          (he ▸ SameCycle.rfl.apply_right (f := exteriorPairing M patch) (x := x))

include hc in
/-- Euler's equation for the actual contour and exterior pairing of a
spherical map. All original internal edges outside the forest have vanished. -/
theorem contour_exterior_euler (hs : M.GenusZero) :
    cycles (contour M patch) + cycles (contour M patch * exteriorPairing M patch) -
      ((exteriorPairing M patch).support.card : ℤ)/2 = 2 * (Nat.card (Quotient M.components) : ℤ) := by
  rw [← contour_components M patch hc]
  exact subpairing_forest_euler M _ _ (forestPairing_sub M patch) (exteriorPairing_sub M patch)
    (forest_disjoint_exterior M patch) (contour_cycle_cost M patch) (contour_setoid M patch hc) hs

include hc in
/-- The contour cycles count exactly the nonempty dart fibers. -/
theorem contour_patch_count :
    cycles (contour M patch) = Nat.card (Set.range (fun d => patch (M.vertexClass d))) :=
  cycles_eq_occurrences _ _ (contour_sameCycle M patch hc)

/-- For an assembly already made of trees, the contour identity reflects
sphericity as well as following from it. -/
theorem contour_euler_iff_of_full
    (full : forestPairing M patch * exteriorPairing M patch = M.edge) :
    (cycles (contour M patch) + cycles (contour M patch * exteriorPairing M patch) -
      ((exteriorPairing M patch).support.card : ℤ)/2 =
        2 * (Nat.card (Quotient M.components) : ℤ)) ↔ M.GenusZero :=
  forest_euler_iff_of_full M _ _ (forestPairing_sub M patch) (forest_disjoint_exterior M patch)
    full (contour_cycle_cost M patch)

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarSurgery/PlanarFirstReturn.lean
section

/-! # Face cycles after suppressing the internal ports of a patch

Each patch contour encounters a genuine stub. Collapse a walk of unmarked
ports to the first stub reached in the forward direction. When the actual
external edges are paired, this gives a bijection between the face cycles on
all darts and the face cycles of the stub permutation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarSurgery

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D S : Type*} [Fintype D] (p : Perm D) (j : S ↪ D)

/-- Each contour has a marked port. -/
def Covers : Prop := ∀ x : D, ∃ s : S, p.SameCycle x (j s)

variable (hc : Covers p j)

include hc in
private theorem eventually_marked (x : D) : ∃ n : ℕ, (p ^ n) x ∈ Set.range j := by
  obtain ⟨s, hs⟩ := hc x
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  exact ⟨n,s,hn.symm⟩

open scoped Classical in
def arrivalTime (x : D) := Nat.find (eventually_marked p j hc x)

theorem arrival_mem (x : D) : (p ^ arrivalTime p j hc x) x ∈ Set.range j := by
  classical
  exact Nat.find_spec (eventually_marked p j hc x)

theorem arrival_min {x : D} {n : ℕ} (h : (p ^ n) x ∈ Set.range j) :
    arrivalTime p j hc x ≤ n := by
  classical
  exact Nat.find_min' (eventually_marked p j hc x) h

/-- The first marked stub at or after the specified dart. -/
def firstStub (x : D) : S := (arrival_mem p j hc x).choose

theorem firstStub_spec (x : D) :
    j (firstStub p j hc x) = (p ^ arrivalTime p j hc x) x := (arrival_mem p j hc x).choose_spec

@[simp] theorem arrivalTime_mark (s : S) : arrivalTime p j hc (j s) = 0 :=
  Nat.eq_zero_of_le_zero (arrival_min p j hc (n := 0) (by simp))

@[simp] theorem firstStub_mark (s : S) : firstStub p j hc (j s) = s := by
  apply j.injective
  simp [firstStub_spec]

theorem arrivalTime_advance {x : D} (hx : x ∉ Set.range j) :
    arrivalTime p j hc x = arrivalTime p j hc (p x) + 1 := by
  have hn : arrivalTime p j hc x ≠ 0 := by
    intro h
    have := arrival_mem p j hc x
    exact hx (by simpa [h] using this)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hl := arrival_mem p j hc x
  rw [hk, pow_succ, mul_apply] at hl
  have h₁ := arrival_min p j hc hl
  have h₂ := arrival_min p j hc (n := arrivalTime p j hc (p x) + 1) (x := x)
    (by simpa only [pow_succ, mul_apply] using arrival_mem p j hc (p x))
  omega

theorem firstStub_advance {x : D} (hx : x ∉ Set.range j) :
    firstStub p j hc (p x) = firstStub p j hc x := by
  apply j.injective
  rw [firstStub_spec, firstStub_spec, arrivalTime_advance p j hc hx, pow_succ, mul_apply]

variable [Fintype S]

private theorem nextSurjective : Function.Surjective (fun s : S => firstStub p j hc (p (j s))) := by
  let f := fun s : S => firstStub p j hc (p (j s))
  have closed (x : D) (hin : firstStub p j hc x ∈ Set.range f) : firstStub p j hc (p x) ∈ Set.range f := by
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      exact ⟨s,rfl⟩
    · rwa [firstStub_advance p j hc h]
  intro s
  have start : firstStub p j hc (p (j s)) ∈ Set.range f := ⟨s,rfl⟩
  have iter (n : ℕ) : firstStub p j hc ((p ^ n) (p (j s))) ∈ Set.range f := by
    induction n with
    | zero => simpa only [pow_zero, one_apply] using start
    | succ n ih => simpa only [pow_succ', mul_apply] using closed _ ih
  obtain ⟨n, hn⟩ := (SameCycle.rfl (f := p) (x := j s)).apply_right.symm.exists_nat_pow_eq
  change s ∈ Set.range f
  simpa only [hn, firstStub_mark] using iter n

/-- First positive return on marked ports, in the orientation of the contour. -/
def onStubs : Perm S := Equiv.ofBijective (fun s => firstStub p j hc (p (j s)))
  ⟨(Finite.surjective_iff_bijective.mp (nextSurjective p j hc)).1, nextSurjective p j hc⟩

@[simp] theorem onStubs_apply (s : S) : onStubs p j hc s = firstStub p j hc (p (j s)) := rfl

variable (e : Perm S) (g : Perm D) (hedge : ∀ s, g (j s) = p (j (e s)))
  (hghost : ∀ x, x ∉ Set.range j → g x = p x)

include hghost in
private theorem full_firstStub (x : D) : g.SameCycle x (j (firstStub p j hc x)) := by
  induction x using (measure (arrivalTime p j hc)).wf.induction with
  | h x ih =>
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      rw [firstStub_mark]
    · have hdecr : arrivalTime p j hc (p x) < arrivalTime p j hc x := by
        rw [arrivalTime_advance p j hc h]
        exact Nat.lt_succ_self _
      have hi := ih (p x) hdecr
      rw [firstStub_advance p j hc h] at hi
      apply (SameCycle.rfl (f := g) (x := x)).apply_right.trans
      rwa [hghost x h]

include hedge hghost in
/-- Close up the external stubs using their prescribed pairing. Ports in the
interior of an arc encounter the same next stub before and after closing. -/
def faceEquiv : Quotient (SameCycle.setoid g) ≃ Quotient (SameCycle.setoid (onStubs p j hc * e)) := by
  let q := onStubs p j hc * e
  have forward : SameCycle.setoid g ≤ (SameCycle.setoid q).comap (firstStub p j hc) := by
    apply sameCycle_le_of_apply
    intro x
    change q.SameCycle (firstStub p j hc x) (firstStub p j hc (g x))
    by_cases h : x ∈ Set.range j
    · obtain ⟨s,rfl⟩ := h
      rw [firstStub_mark, hedge]
      exact (SameCycle.rfl (f := q) (x := s)).apply_right
    · rw [hghost x h, firstStub_advance p j hc h]
  have backward : SameCycle.setoid q ≤ (SameCycle.setoid g).comap j := by
    apply sameCycle_le_of_apply
    intro s
    apply (SameCycle.rfl (f := g) (x := j s)).apply_right.trans
    rw [hedge]
    exact full_firstStub p j hc g hghost _
  refine ⟨Quotient.map (firstStub p j hc) (fun _ _ h => forward h),
    Quotient.map j (fun _ _ h => backward h), ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | h x => exact Quotient.sound (full_firstStub p j hc g hghost x).symm
  · intro s
    induction s using Quotient.inductionOn with
    | h s => exact congrArg (Quotient.mk _) (firstStub_mark p j hc s)

include hedge hghost in
theorem cycles_close [DecidableEq D] [DecidableEq S] :
    cycles g = cycles (onStubs p j hc * e) := by
  rw [cycles_eq_card_classes, cycles_eq_card_classes]
  exact_mod_cast Nat.card_congr (faceEquiv p j hc e g hedge hghost)

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarSurgery/PlanarReturnWord.lean
section

/-! # The boundary word of a first-return permutation

Filter the oriented contour word to its named stubs. At every surviving
letter the next surviving letter is the first marked port reached after
a positive step. Rotating the word treats its closing gap in the same way.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D S : Type*} [DecidableEq D] [Fintype D]
    (p : Perm D) (j : S ↪ D) (hc : Covers p j)
    (read : D → Option S) (hr : Function.IsPartialInv j read)

include hr in
omit [DecidableEq D] [Fintype D] in
private theorem filter_nodup {w : List D} (hw : w.Nodup) : (w.filterMap read).Nodup :=
  hw.filterMap fun x y s hx hy => ((hr s x).mp hx).symm.trans ((hr s y).mp hy)

include hr in
/-- Along an arc ending at a marked dart, the scan stops at the first
surviving letter. The unscanned suffix closes the cyclic word. -/
private theorem firstStub_arc (s : S) (xs tail : List D)
    (h : IsBoundary p (xs ++ j s :: tail)) :
    firstStub p j hc (xs.headD (j s)) = (xs.filterMap read).headD s := by
  induction xs generalizing tail with
  | nil => simp
  | cons x xs ih =>
    rw [List.headD_cons]
    cases hx : read x with
    | some t =>
      obtain rfl := (hr t x).mp hx
      simp [hx]
    | none =>
      have hnot : x ∉ Set.range j := by
        rintro ⟨t,rfl⟩
        rw [hr.eq] at hx
        contradiction
      have step : p x = xs.headD (j s) := by
        cases xs with
        | nil => exact (h.turn x List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
        | cons y ys => exact (h.turn x List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
      have hturn : IsBoundary p (xs ++ j s :: (tail ++ [x])) := by
        simpa only [List.append_assoc, List.cons_append] using
          IsBoundary.rotate_append (l := [x]) (r := xs ++ j s :: tail) h
      rw [← firstStub_advance p j hc hnot, step, ih _ hturn]
      simp [hx]

variable [Fintype S] [DecidableEq S]

include hr in
omit [DecidableEq S] in
private theorem firstStub_after_head (s : S) (xs : List D) (h : IsBoundary p (j s :: xs)) :
    onStubs p j hc s = (xs.filterMap read).headD s := by
  rw [onStubs_apply]
  cases xs with
  | nil =>
    have hfix : p (j s) = j s := by simpa using h.turn (j s) List.mem_cons_self
    simp [hfix]
  | cons x xs =>
    have step := (h.turn (j s) List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
    rw [step]
    exact firstStub_arc p j hc read hr s (x::xs) []
      (IsBoundary.rotate_append (l := [j s]) (r := x::xs) h)

include hr in
/-- Reading just the named stubs gives a boundary of the first-return
permutation in the original orientation, including empty and singleton words. -/
theorem onStubs_boundary_of_read {w : List D} (h : IsBoundary p w) :
    IsBoundary (onStubs p j hc) (w.filterMap read) := by
  have hn := filter_nodup j read hr h.nodup
  refine ⟨hn, ?_⟩
  intro s hs
  obtain ⟨x,hx,hread⟩ := List.mem_filterMap.mp hs
  obtain rfl := (hr s x).mp hread
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
  let tail := r ++ l
  have hb : IsBoundary p (j s :: tail) :=
    IsBoundary.rotate_append (l := l) (r := j s :: r) h
  have rot : (List.filterMap read (l ++ j s :: r)) ~r (s :: tail.filterMap read) := by
    simp only [List.filterMap_append,List.filterMap_cons,hr.eq,tail]
    exact List.isRotated_append
  rw [List.formPerm_eq_of_isRotated hn rot, firstStub_after_head p j hc read hr s tail hb]
  have hnod := rot.nodup_iff.mp hn
  cases he : tail.filterMap read with
  | nil => simp
  | cons a as =>
    rw [he] at hnod
    exact (List.formPerm_apply_head _ _ _ hnod).symm

/-- Restricting an enumerated boundary along an embedding needs only its
partial inverse to read the surviving letters. -/
theorem onStubs_boundary {w : List D} (h : IsBoundary p w) :
    IsBoundary (onStubs p j hc) (w.filterMap (Function.partialInv (j : S → D))) :=
  onStubs_boundary_of_read p j hc _ j.injective.isPartialInv h

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI

end
