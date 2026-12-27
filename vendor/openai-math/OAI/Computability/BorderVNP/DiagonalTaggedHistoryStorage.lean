-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.CrossingCellBox
import OAI.Computability.BorderVNP.CoverLorentzTile
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.PackedInitialLayout
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology

-- OAI/Computability/BorderVNP/ShortenEpochSewnLocality.lean
section

/-!
# Midpoint locality for the quotient profile

No common lift of the pack is required. The seed's inserted sites share
one local chart, and each old endpoint has its own close lift. The quotient
projection contracts distances. These facts place each new midpoint in the
bounded deck neighborhood of the seed's donor tile, independently of the
profile and of the number of slots in the old cable interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Cover Crossing Finset
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] {D : ℕ} {d : ℕ}

/-- Any internal profile cable, including selector and feeder cables,
has its quotient midpoint within twice the radius of the projected center. -/
theorem SeedChart.internal_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v w : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π (c.atSite w)) / 2) :
    dist mid (π c.center) ≤ 2*c.radius := by
  have h1 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)
  have h2 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr w hw)
  simpa using midpoint_near_center (err := 0) h1 (by simpa using h2) hm

/-- A hook joins an inserted site to the projection of a separately lifted
old endpoint. Its midpoint is in the same bounded deck neighborhood. -/
theorem SeedChart.hook_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (terminal : Fin D × Bool)
    (lift : HyperbolicHost I) {err : ℝ} (hclose : dist lift (c.atTerminal terminal) ≤ err)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π lift) / 2) :
    dist mid (π c.center) ≤ 2*c.radius + err/2 := by
  apply midpoint_near_center ((hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)) _ hm
  apply (hπ _ _).trans
  have h := dist_triangle lift (c.atTerminal terminal) c.center
  rw [Epoch.SeedChart.dist_atTerminal_center c hr] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- For a fixed locality radius, both the degree of the tile-address relation
and its reverse degree have uniform bounds at all quotient levels. Any chosen
pair of points in this radius automatically meets the membership requirement
of the sewn-profile concentration theorem. -/
theorem quotient_seed_neighbors (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1)) × B),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ → ∀ b : B,
        (productTileName d x,b) ∈ near (productTileName d y) := by
  obtain ⟨M,hM⟩ := exists_local_deck_moves (I := I) ρ
  refine ⟨M,?_⟩
  intro d
  obtain ⟨moves,hcard,h⟩ := hM d
  refine ⟨donorNeighbors moves,fun o => (donorNeighbors_card moves o).trans
    (Nat.mul_le_mul_right _ hcard),?_,?_⟩
  · intro a
    convert! (donorNeighbors_fanOut moves a).trans hcard using 2
    ext o
    simp
  · intro x y hxy b
    obtain ⟨m,hm,he⟩ := h x y hxy
    exact mem_donorNeighbors moves hm he

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochPhysicalMidpoints.lean
section

/-!
# Actual midpoint support of the three classes of output cables

The input direction bins may use any geodesic midpoints of the moved cables.
The output tile names use the chosen quotient midpoints of the physical
output endpoints. The proof therefore also covers nonunique geodesics in a
quotient. Each hook is compared to its own original lifted endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m d : ℕ} [NeZero D] {K : Type*} [Field K]
    {P : Type*} {bits : P → ℕ} {I B : Type} [Fintype I] [Fintype B]

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B)))
    (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B))) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm)

/-- Genuine quotient midpoint of a physical sewn output cable. -/
noncomputable def Placement.outputMidpoint (x : (physical p bin perm e positive q).Edge) :=
  let N := physical p bin perm e positive q
  let s := g.postSites p bin perm e positive q
  surfaceMidpoint (s (N.src x)) (s (N.dst x))

/-- The actual midpoints of new hooks and internal profile cables are at
bounded distance from the common seed center. -/
theorem Placement.new_midpoints_near_center {h ν : ℝ} (hν : 0 ≤ ν) (fits : g.fits p bin perm positive h ν) :
    let t := partition p.layout bin perm m
    let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
    (∀ a (k : (layout p.layout bin perm m).CutPorts (t.part a)),
      dist (g.outputMidpoint p bin perm e positive q (.inl (t.includePort a k)))
        (g.project a (g.chart a).center) ≤ 2*h + ν/8*h) ∧
    ∀ a (x : (G a).Edge), dist (g.outputMidpoint p bin perm e positive q (.inr (.inr ⟨a,x⟩)))
      (g.project a (g.chart a).center) ≤ 2*h := by
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  let N := physical p bin perm e positive q
  let pos := g.postSites p bin perm e positive q
  let mid := g.outputMidpoint p bin perm e positive q
  let site (a : ((I → Deck (d+1)) × B)) (v : (G a).Site) := g.project a ((g.chart a).atSite ((G a).position v))
  have halves (x : N.Edge) : dist (mid x) (pos (N.src x)) = dist (pos (N.src x)) (pos (N.dst x)) / 2 ∧
      dist (mid x) (pos (N.dst x)) = dist (pos (N.src x)) (pos (N.dst x)) / 2 := surfaceMidpoint_dist _ _
  constructor
  · intro a k
    let x : N.Edge := .inl (t.includePort a k)
    have hs : pos (N.src x) = g.project a (g.lift a k) := by rw [g.projects]; cases k <;> rfl
    have hd : pos (N.dst x) = site a ((G a).attach k) := by
      change t.parallelSites G site ((t.parallel G).attach (t.includePort a k)) = _
      exact congrArg (t.parallelSites G site) (t.attach_include G a k)
    have hm := (halves x).2
    rw [hs,hd,dist_comm (g.project a (g.lift a k))] at hm
    have hd0 := (g.chart a).hook_midpoint_distance (fits.1 a).1 (g.project a) (g.nonexpanding a) _
      ((G a).in_ball ((G a).attach k)) _ _ (fits.2 a k) hm.le
    have hν8 : 0 ≤ ν/8 := by positivity
    have hh := mul_le_mul_of_nonneg_left (fits.1 a).2 hν8
    linarith only [hd0,(fits.1 a).2,hh]
  · intro a x
    let y : N.Edge := .inr (.inr ⟨a,x⟩)
    have hd0 := (g.chart a).internal_midpoint_distance (fits.1 a).1 (g.project a) (g.nonexpanding a)
      _ _ ((G a).in_ball ((G a).src x)) ((G a).in_ball ((G a).dst x)) (halves y).1.le
    linarith only [hd0,(fits.1 a).2]

/-- All three midpoint support implications required by the second row of
(6.3) follow from the chart fit and the actual tile addresses of input
midpoints and seed centers. The neighborhood sizes are uniform in the depth. -/
theorem physical_midpoint_support (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset (((I → Deck (d+1)) × B)),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option (((I → Deck (d+1)) × B))) (perm : Fin D → Equiv.Perm (((I → Deck (d+1)) × B)))
        (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
      g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ q : Counts e p bin perm,
      let t := partition p.layout bin perm m
      let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
      (∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ t.selected}),
        g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o) ∧
      (∀ o a k, g.inTile p bin perm e positive q tile o (.inl (t.includePort a k)) → perm 0 a ∈ near o) ∧
      ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o := by
  obtain ⟨M,hM⟩ := quotient_seed_neighbors (I := I) (B := B) (2*h + ν/8*h)
  refine ⟨M,?_⟩
  intro d
  obtain ⟨near,hin,hout,hmem⟩ := hM d
  refine ⟨near,hin,hout,?_⟩
  intro P bits p bin perm positive g fits oldMid addr hbin hctr q t tile
  have hr : 0 ≤ ν/8*h := by positivity
  let mid := g.outputMidpoint p bin perm e positive q
  have seed (a : ((I → Deck (d+1)) × B)) (x : (physical p bin perm e positive q).Edge)
      (hd : dist (mid x) (g.project a (g.chart a).center) ≤ 2*h + ν/8*h) :
      perm 0 a ∈ near (tile x) := by
    have H := hmem _ _ ((dist_comm _ _).le.trans hd) (perm 0 a).2
    rw [←hctr a] at H
    exact H
  have hdist := g.new_midpoints_near_center p bin perm e positive q hν fits
  constructor
  · intro o c hc
    obtain ⟨hc,_,rfl⟩ := hc
    have hact : (bin c.val.1).isSome = true := hc
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hact
    obtain ⟨he,ht,hd⟩ := hbin _ _ ha
    let x : (physical p bin perm e positive q).Edge := .inr (.inl c)
    have hm : dist (mid x) (g.old (p.layout.src c.val.1)) =
        dist (g.old (p.layout.src c.val.1)) (g.old (p.layout.dst c.val.1))/2 := (surfaceMidpoint_dist _ _).1
    have htri := dist_triangle (oldMid c.val.1) (g.old (p.layout.src c.val.1)) (mid x)
    rw [dist_comm (g.old (p.layout.src c.val.1)) (mid x),hm] at htri
    have hclose : dist (oldMid c.val.1) (mid x) ≤ 2*h + ν/8*h := by
      linarith only [htri,hd,g.bin_length _ _ ha,(fits.1 a).2,hr]
    have H := hmem _ _ hclose a.2
    rw [← ht] at H
    simpa only [he] using H
  · constructor
    · intro o a k hc
      rw [←hc.2.2]; exact seed _ _ (hdist.1 a k)
    · intro o a x hc
      rw [←hc.2.2]; exact seed _ _ ((hdist.2 a x).trans (by linarith only [hr]))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPhysicalRows.lean
section

/-!
# Both shortening estimates on the actual output at a quotient level

The paid identity fixes a length-saving factor and a scale before any
round is prepared. After choosing the round's relative bins, minimum length
and motion list, its coefficient is independent of the absolute tile count,
input fan-in, and profile counts. The only additive term is proportional to
the number of tiles, from discarding the incomplete pools.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch Cover SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]

/-- Tile-normalized Euclidean norm of a finite population. -/
noncomputable def tileNorm {T : Type*} [Fintype T] (f : T → ℝ) :=
  Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f)

/-- Dividing each population by the positive input multiplicity divides
the actual concentration by the same multiplicity. -/
theorem tileNorm_div {T : Type*} [Fintype T] (f : T → ℝ) {k : ℝ} (hk : 0 < k) :
    tileNorm (fun t => f t / k) = tileNorm f / k := by
  have hE : binEnergy (fun t => f t / k) = binEnergy f / k^2 := by
    simp only [binEnergy, div_pow, sum_div]
  rw [tileNorm, tileNorm, hE, Real.sqrt_div (show 0 ≤ binEnergy f from sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hk.le,
    mul_div_assoc]

variable {B : Type} [Fintype B] {d : ℕ} {P : Type*} {bits : P → ℕ}

/-- The output coordinate X, using only positive-length charged cables,
counted in tiles of their physical quotient midpoints. -/
noncomputable def Placement.outputConcentration
    (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1)))
    (q : Counts e p bin perm) : ℝ :=
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  tileNorm fun o => testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o)

set_option maxHeartbeats 1500000 in
/-- A uniform coefficient for both lines of (6.3) at one prepared round.
The mean factor may be the inverse of its minimum positive segment
length, and the motion factor comes from its bounded tile predecessors.
The same estimates hold on every realized branch in every sufficiently
deep quotient satisfying the displayed input midpoint and bin identities. -/
theorem physical_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {B : Type} [Fintype B]
      (meanFactor motionFactor : ℝ), 0 ≤ meanFactor → 0 ≤ motionFactor →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (d k : ℕ), 0 < k → ∀ {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
      (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (positive : p.layout.Edge → Bool)
      (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))), g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)) (addr : p.layout.Edge → ((I → Deck (d+1)) × B)),
      (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (mean : ((I → Deck (d+1)) × B) → ℝ) (Xmax V : ℝ), 0 ≤ Xmax →
        (Fintype.card (I → Deck (d+1)) : ℝ) ≤ V →
        let W := g.input p bin perm / k
        W / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius) mean →
        Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (binEnergy mean) ≤ meanFactor * W →
        Real.sqrt (Fintype.card (I → Deck (d+1))) *
          Real.sqrt (binEnergy fun a => count p.layout bin a / k - mean a) ≤ motionFactor * Xmax / Real.sqrt k →
        ∀ q : Counts e p bin perm,
        g.result e p bin perm positive q / k ≤ max 0 (1-(ν/2)/2) * W +
          C * (Real.sqrt k)⁻¹ * Xmax + C * V ∧
        g.outputConcentration p bin perm e positive q / k ≤ C * (W + (Real.sqrt k)⁻¹ * Xmax) := by
  obtain ⟨ν,hν,h,hh,length⟩ := normalized_length (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨M,locality⟩ := physical_midpoint_support (I := I) (B := B) e h ν hh.le hν.le
  let G : ℝ := ((1 + profileWidthBound e : ℕ) : ℝ) *
    Real.sqrt (((M * Fintype.card B : ℕ) : ℝ) * M)
  let E := (ν/2) * ((D : ℝ) * (2*h * Real.sqrt (Fintype.card B)))
  let R := (ν/2) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))
  let C := max (max (E*v) R) (max (G*u) (G*v))
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ C := (mul_nonneg hE hv).trans ((le_max_left ..).trans (le_max_left ..))
  have hEv : E*v ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hR : R ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hGu : G*u ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hGv : G*v ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro d k hk P bits p bin perm positive g fits oldMid addr hbin hctr mean X V hX hV W half hmean dev q
  let T := I → Deck (d+1)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  let t := (Real.sqrt k)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hw : 0 ≤ W := by
    apply div_nonneg _ hk'.le
    unfold Placement.input chargedLength
    apply sum_nonneg
    intro x _; split_ifs <;> positivity
  obtain ⟨near,hin,hout,hs⟩ := locality d
  obtain ⟨hret,hhook,hnew⟩ := hs p bin perm positive g fits oldMid addr hbin hctr q
  let tile := fun x => productTileName d (g.outputMidpoint p bin perm e positive q x)
  have hlen := length p bin perm positive g fits k hk' mean _ half dev q
  have hconc := normalized_concentration p bin perm e hm positive g q tile addr
    (fun c a hc => (hbin c a hc).1) near hret hhook hnew (M*Fintype.card B) M hin (fun a => by
      apply le_trans _ (hout a)
      apply Nat.le_of_eq
      apply congrArg Finset.card
      ext o
      simp) mean hk' hmean dev
  let n := fun o => (testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) : ℝ)
  change tileNorm (fun o => n o / k) ≤ G * (u*W + v*X/Real.sqrt k) at hconc
  rw [tileNorm_div n hk'] at hconc
  have hsum : (∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) ≤
      (Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ))) := by
    calc
      _ ≤ ∑ _ : T × B, 2*h * (D*m : ℕ) := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)) (Nat.cast_nonneg _)
      _ = _ := by simp [Fintype.card_prod]; ring
  have hsum0 : 0 ≤ ∑ a, (2*(g.chart a).radius) * (D*m : ℕ) :=
    sum_nonneg fun a _ => mul_nonneg (mul_nonneg (by norm_num) (fits.1 a).1) (Nat.cast_nonneg _)
  have hround : (ν/2) * ((∑ a, (2*(g.chart a).radius) * (D*m : ℕ)) / k) ≤ C*V := by
    have hr0 : 0 ≤ R := by dsimp [R]; positivity
    calc
      _ ≤ (ν/2) * ((Fintype.card T : ℝ) * ((Fintype.card B : ℝ) * (2*h * (D*m : ℕ)))) :=
        mul_le_mul_of_nonneg_left ((div_le_self hsum0 hk1).trans hsum) (by positivity)
      _ = R * Fintype.card T := by dsimp [R]; ring
      _ ≤ R * V := mul_le_mul_of_nonneg_left hV hr0
      _ ≤ C * V := mul_le_mul_of_nonneg_right hR ((Nat.cast_nonneg _).trans hV)
  constructor
  · refine hlen.trans (add_le_add (add_le_add ?_ ?_) hround)
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) hw
    · calc
        _ = E*v * t * X := by dsimp [E,t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEv ht) hX
  · change tileNorm n / k ≤ _
    refine hconc.trans ?_
    calc
      _ = G*u * W + (G*v)*(t*X) := by dsimp [t]; ring
      _ ≤ C * W + C*(t*X) :=
        add_le_add (mul_le_mul_of_nonneg_right hGu hw) (mul_le_mul_of_nonneg_right hGv (mul_nonneg ht hX))
      _ = _ := by ring

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPlacedStep.lean
section

/-!
# Placed packs and one physical node of an epoch

A node combines the concrete valued networks of its children. Its selector
histogram indexes the output and its measured coordinates are evaluated
from the same quotient placements and edge widths used to prove the two
shortening estimates. Input midpoints may be specified by the geodesic
subdivision, and new midpoints are chosen on the sewn quotient segments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch Packing CombiningStep Finset
open scoped Classical

/-- A pack at a specified cover level with its actual quotient sites, public
charge mask, and midpoints for the tile population. -/
structure PlacedPack (D : ℕ) (P : Type) (bits : P → ℕ) (K : Type*) (I : Type) [Fintype I] (d : ℕ) where
  /-- The physical layout and its local coefficient tables. -/
  pack : Pack D P bits K
  /-- Quotient sites occupied by its vertices. -/
  site : pack.layout.Site → SurfaceHost I (d+1)
  /-- All designated charged edges, including coincident ones. -/
  charged : pack.layout.Edge → Bool
  /-- The chosen midpoint of each cable. -/
  midpoint : pack.layout.Edge → SurfaceHost I (d+1)

variable {D m d d' k : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {I : Type} [Fintype I]

namespace PlacedPack

variable (p : PlacedPack D P bits K I d)

/-- Unnormalized total charged length W. -/
noncomputable def length : ℝ := chargedLength p.pack.layout p.site p.charged

/-- Only positive-length charged edges contribute to the population of
the tile of their chosen midpoint. -/
def occupies (t : I → Deck (d+1)) (c : p.pack.layout.Edge) : Prop :=
  p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) ∧
    productTileName d (p.midpoint c) = t

/-- The unnormalized intermediate concentration X of this pack. -/
noncomputable def concentration : ℝ := tileNorm fun t => testedWidth p.pack.layout.width (p.occupies t)

/-- Both measured quantities are nonnegative on every actual branch. -/
theorem nonneg : 0 ≤ p.length ∧ 0 ≤ p.concentration := by
  refine ⟨sum_nonneg fun c _ => ?_,mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩
  split_ifs <;> positivity

end PlacedPack

variable [NeZero D] [Field K] {B : Type} [Fintype B]

/-- An actual combining operation on the disjoint union of the child packs.
Its data may depend on all the previously selected public histories. -/
structure PlacedStep (m : ℕ) (B : Type) [Fintype B] (d' : ℕ) (child : Fin k → PlacedPack D P bits K I d) where
  /-- Measured bin tag of each cable after moving the disjoint children. -/
  bin : (parallelPacks (fun i => (child i).pack)).layout.Edge → Option ((I → Deck (d'+1)) × B)
  /-- Signed direction permutations used by the pool allocation. -/
  perm : Fin D → Equiv.Perm ((I → Deck (d'+1)) × B)
  /-- The carried orientation of each cable in this union. -/
  positive : (parallelPacks (fun i => (child i).pack)).layout.Edge → Bool
  /-- Input placements after the chosen motions and the new seed charts. -/
  placed : Placement (m := m) (parallelPacks fun i => (child i).pack) bin perm I (SurfaceHost I (d'+1))

namespace PlacedStep

variable {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
variable (e : PaidIdentity K D m)

/-- This operation's attained joint histogram indices. -/
abbrev Index := Counts e (parallelPacks fun i => (child i).pack) s.bin s.perm

/-- The measured pack of a public output histogram. -/
noncomputable def result (q : s.Index e) : PlacedPack D (Fin k × P) (fun z => bits z.2) K I d' where
  pack := output e _ s.bin s.perm s.positive (0,false) q
  site := s.placed.postSites _ s.bin s.perm e s.positive q
  charged := postMask _ s.bin s.perm e s.positive q
  midpoint := s.placed.outputMidpoint _ s.bin s.perm e s.positive q

/-- The measured length agrees with the first physical row's coordinate. -/
theorem length_result (q : s.Index e) : (s.result e q).length =
    s.placed.result e _ s.bin s.perm s.positive q := rfl

set_option maxHeartbeats 1200000 in
/-- The midpoint concentration agrees with the second physical row's coordinate. -/
theorem concentration_result (q : s.Index e) : (s.result e q).concentration =
    s.placed.outputConcentration _ s.bin s.perm e s.positive q := rfl

set_option maxHeartbeats 1200000 in
/-- Summing these very same measured output packs preserves the arbitrary
tensor of the disjoint input children, with arbitrary outside connections. -/
theorem tensor_sum (x : Ports fun z : Fin k × P => bits z.2) :
    (parallelPacks (fun i => (child i).pack)).tensor x =
      ∑ q : s.Index e, (s.result e q).pack.tensor x :=
  by
    refine (exact_sum e _ s.bin s.perm s.positive (0,false) x).trans ?_
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp

/-- Geometric conservation for each oriented child cable. Motion may discard
a charge tag on a coincident cable, whose contribution to length is zero. -/
def KeepsLength : Prop :=
  ∀ i (c : (child i).pack.layout.Edge),
    (if (s.bin ⟨i,c⟩).isSome then
      dist (s.placed.old ⟨i,(child i).pack.layout.src c⟩) (s.placed.old ⟨i,(child i).pack.layout.dst c⟩)
    else 0) = (if (child i).charged c then dist ((child i).site ((child i).pack.layout.src c))
      ((child i).site ((child i).pack.layout.dst c)) else 0)

omit [Field K] in
/-- Cablewise preservation identifies the moved union's total W with
the sum of the lengths of the actual children. -/
theorem input_length (keeps : s.KeepsLength) :
    s.placed.input _ s.bin s.perm = ∑ i, (child i).length := by
  unfold Placement.input PlacedPack.length chargedLength
  let cost (c : Σ i, (child i).pack.layout.Edge) : ℝ :=
    if (s.bin c).isSome then ((child c.1).pack.layout.width c.2 : ℝ) *
      dist (s.placed.old ⟨c.1,(child c.1).pack.layout.src c.2⟩)
        (s.placed.old ⟨c.1,(child c.1).pack.layout.dst c.2⟩) else 0
  refine (Fintype.sum_sigma cost).trans ?_
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro c _
  dsimp only [cost]
  simpa only [mul_ite, mul_zero] using congrArg (((child i).pack.layout.width c : ℝ) * ·) (keeps i c)

end PlacedStep
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPlacedMeasurements.lean
section

/-!
# Measured inputs to a physical shortening node

A verified motion contributes its bin mean, matching guarantee, midpoint
tile names, and measured deviation. These data give the two recurrence
rows with the actual arithmetic average and maximum over the node's own
children. All these hypotheses concern the motion and the original wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover CombiningStep Epoch SeedIntervals Packing Finset
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I : Type} [Fintype I]
    {P B : Type} {bits : P → ℕ} [Fintype B] {child : Fin k → PlacedPack D P bits K I d}

/-- The largest midpoint concentration among the actual children. -/
noncomputable def childMaximum (child : Fin k → PlacedPack D P bits K I d) (hk : 0 < k) : ℝ :=
  univ.sup' ⟨⟨0,hk⟩,mem_univ _⟩ fun i => (child i).concentration

/-- Measurements and exact geometric identifications for the publicly
chosen motions, before sorting or inserting any profile. -/
structure Measurements (s : PlacedStep m B d' child) (hk : 0 < k) (h ν u v : ℝ) where
  /-- Actual integer-count bin means, including the uniform deck shift. -/
  mean : ((I → Deck (d'+1)) × B) → ℝ
  /-- Chosen midpoints of the moved input cables, used for address lookup. -/
  oldMid : (parallelPacks fun i => (child i).pack).layout.Edge → SurfaceHost I (d'+1)
  /-- Public address of each moved cable when it participates in the matching. -/
  addr : (parallelPacks fun i => (child i).pack).layout.Edge → ((I → Deck (d'+1)) × B)
  /-- The selected motions preserve all width-weighted distances cable by cable. -/
  keeps : s.KeepsLength
  /-- Endpoint lifts in the selected bins fit the canonical chart. -/
  fits : s.placed.fits _ s.bin s.perm s.positive h ν
  /-- The midpoint tag agrees with the actual address and is within half the cable length. -/
  midpoint : ∀ c a, s.bin c = some a → addr c = a ∧ a.1 = productTileName d' (oldMid c) ∧
    dist (oldMid c) (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c)) ≤
    dist (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c))
      (s.placed.old ((parallelPacks fun i => (child i).pack).layout.dst c)) / 2
  /-- A seed and its signed direction permutations retain the same center tile. -/
  center : ∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)
  /-- The true motion mean covers at least half of the input's average length. -/
  half : (s.placed.input _ s.bin s.perm / k) / 2 ≤ matchedLength s.perm
    (fun a => 2*(s.placed.chart a).radius) mean
  /-- The exact tile marginal and minimum segment length bound the mean norm. -/
  norm : Real.sqrt (Fintype.card (I → Deck (d'+1))) * Real.sqrt (binEnergy mean) ≤
    u * (s.placed.input _ s.bin s.perm / k)
  /-- Equation (6.2) for the publicly chosen motions of these children. -/
  deviation : Real.sqrt (Fintype.card (I → Deck (d'+1))) *
    Real.sqrt (binEnergy fun a => count (parallelPacks fun i => (child i).pack).layout s.bin a / k - mean a) ≤
      v * childMaximum child hk / Real.sqrt k

/-- A stage coefficient chosen before the quotient levels, the fan-in, the
child states and all their histograms. -/
def Calibration (e : PaidIdentity K D m) (I B : Type) [Fintype I] [Fintype B] (h ν u v C : ℝ) : Prop :=
      ∀ {P : Type} {bits : P → ℕ} {d d' k : ℕ} (hk : 0 < k)
      (child : Fin k → PlacedPack D P bits K I d) (s : PlacedStep m B d' child),
      Measurements s hk h ν u v → ∀ (V : ℝ), (Fintype.card (I → Deck (d'+1)) : ℝ) ≤ V →
      ∀ q : s.Index e,
      let W := (∑ i, (child i).length) / k
      let X := childMaximum child hk
      (s.result e q).length / k ≤ max 0 (1-(ν/2)/2) * W + C * (Real.sqrt k)⁻¹ * X + C * V ∧
      (s.result e q).concentration / k ≤ C * (W + (Real.sqrt k)⁻¹ * X)

/-- The two exact recurrence rows for measured physical nodes, with the
saving and scale chosen before the relative bins and before all levels. -/
theorem measured_rows (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (B : Type) [Fintype B]
      (u v : ℝ), 0 ≤ u → 0 ≤ v → ∃ C : ℝ, 0 ≤ C ∧
      Calibration e I B h ν u v C := by
  obtain ⟨ν,hν,h,hh,uniform⟩ := physical_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro B _ u v hu hv
  obtain ⟨C,hC,bound⟩ := uniform (B := B) u v hu hv
  refine ⟨C,hC,?_⟩
  intro P bits d d' k hk child s data V hV q W X
  let z : Fin k := ⟨0,hk⟩
  have hX : 0 ≤ childMaximum child hk := by
    unfold childMaximum
    exact (PlacedPack.nonneg (child z)).2.trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin k))) (fun i => (child i).concentration) (mem_univ z))
  have h := bound d' k hk _ s.bin s.perm s.positive s.placed data.fits
    data.oldMid data.addr data.midpoint data.center data.mean _ V hX hV data.half data.norm data.deviation q
  rw [s.input_length data.keeps] at h
  exact h

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPhysicalTree.lean
section

/-!
# Physical adaptive trees and their measured predecessor coordinates

The program at each finite stage acts on the actual K child packs. Its
state can also carry the public relative catalogs, layouts and capacity
proofs needed by the next stage. Reindexing a physical output is allowed
when it preserves its tensor, charged length and midpoint counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Packing PlacedStep
open scoped Classical

universe u

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ}

variable (e : PaidIdentity K D m)
variable (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Actual histogram type above an indexed tuple of child states. Specifying
the finite bin instance here also fixes the template used in all saved rows. -/
def StepIndex (i : Fin b) (c : Fin k → A i.val)
    (s : PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))) :=
  PlacedStep.Index (B := B i) (P := Port k P i.val) (bits := width bits k i.val)
    (child := fun a => view i.val (c a)) s e

set_option maxHeartbeats 2000000 in
/-- The geometry and public state of an actual combining node. -/
structure Program where
  /-- The chosen physical step at each realized child tuple. -/
  step : ∀ (i : Fin b) (c : Fin k → A i.val), PlacedStep m (B i) (depth (i.val+1)) (fun a => view i.val (c a))
  /-- Save the new physical pack and its public relative information for the next step. -/
  advance : ∀ (i : Fin b) (c : Fin k → A i.val), StepIndex (B := B) e view i c (step i c) → A (i.val+1)
  /-- Storage, including any reindexing, preserves the actual tensor. -/
  tensor : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)) (x : Ports (width bits k (i.val+1))),
    (view (i.val+1) (advance i c q)).pack.tensor x = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).pack.tensor x
  /-- Storage preserves the charged length. -/
  length : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).length = (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).length
  /-- Storage preserves the concentration of positive-length cable widths by tile. -/
  concentration : ∀ (i : Fin b) (c : Fin k → A i.val) (q : StepIndex (B := B) e view i c (step i c)), (view (i.val+1) (advance i c q)).concentration =
    (PlacedStep.result (child := fun a => view i.val (c a)) (B := B i) (step i c) e q).concentration

namespace Program

variable {e view} (F : Program (B := B) e view)

/-- The actual joint histogram is the index of each chosen successor. -/
noncomputable def system : System k b A where
  choose n hn c := ⟨(F.step ⟨n,hn⟩ c).Index e,inferInstance,F.advance ⟨n,hn⟩ c⟩

/-- Every node in the physical program computes the exact pointwise tensor
identity obtained by sorting intervals and applying the paid crossing. -/
theorem exact : F.system.Exact (fun n a => (view n a).pack) := by
  intro n hn c x
  let i : Fin b := ⟨n,hn⟩
  refine ((F.step i c).tensor_sum e x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (F.tensor i c q x).symm)
  ext q
  constructor <;> intro _ <;> exact Finset.mem_univ _

/-- Every particular input tuple and its adaptive node histories satisfy the
pointwise expansion with all leaf ports retained. -/
theorem tensor_histories (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) (x : Ports (width bits k n)) :
    (parallelLeaves (fun a => (view 0 a).pack) n a).tensor x =
      ∑ q, (view n ((F.system.layer n).state ((F.system.histories n hn a).term q))).pack.tensor x :=
  F.system.tensor_histories _ F.exact n hn a x

/-- Use the actual state coordinates and predecessor projections of the same
node histories that occur in the exact tensor expansion. -/
noncomputable def batch : Batch k := F.system.batch (fun n a => (view n a).length)
  (fun n a => (view n a).concentration)

/-- Both finite-stage inequalities propagate to the batch of the concrete
node histories. Here the input condition is precisely the measured physical
pair for each public histogram above the listed child states. -/
theorem stageBounds {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      let W := (∑ j, (view i.val (c j)).length) / k
      let X := childMaximum (fun j => view i.val (c j)) hk
      ((F.step i c).result e q).length / k ≤ r*W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
      ((F.step i c).result e q).concentration / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)) :
    F.batch.StageBounds hk r V C := by
  intro i z
  let c := fun j => (F.system.layer i.val).state (z.1 j)
  let q : (F.step i c).Index e := z.2.2
  change (view (i.val+1) (F.advance i c q)).length / k ≤ _ ∧
    (view (i.val+1) (F.advance i c q)).concentration / k ≤ _
  rw [F.length i c q,F.concentration i c q]
  exact rows i c q

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPhysicalClosed.lean
section

/-!
# Direct physical storage of every prepared histogram

When a finite pattern is preserved by every measured output, the placed
pack itself is the successor state. Its full layout and every local table
are retained definitionally. This supplies the direct program used when
replaying the public interval choices on arbitrary coefficient tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open Crossing

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Subtype state of actual placed packs whose relative and resource
invariants have been established at this stage. -/
abbrev Prepared (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (n : ℕ) := {p // good n p}

/-- Build the physical program from the closure of the chosen stage
preparations under actual histogram successors. There is no reindexing
in this constructor. -/
noncomputable def ofClosed (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (closed : ∀ (i : Fin b) (c : Fin k → Prepared good i.val) (q : (step i c).Index e),
      good (i.val+1) ((step i c).result e q)) :
    Program (B := B) e (fun n (p : Prepared good n) => p.val) where
  step := step
  advance i c q := ⟨(step i c).result e q,closed i c q⟩
  tensor _ _ _ _ := rfl
  length _ _ _ := rfl
  concentration _ _ _ := rfl

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPhysicalEpoch.lean
section

/-!
# Quantitative contraction on the actual physical histories of one epoch

The fixed crossing determines the saving and wire scale. The number of
rounds is chosen next. Each round may use its own relative bins, minimum
length and motion list. Only after these data are fixed are the site weight
and the fan-in chosen. Every attained public histogram over a given tuple
of original leaves satisfies the bound with the maximum cost of that tuple.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Filter Topology PlacedStep
open scoped Classical

universe u

variable {I P : Type} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K]

/-- The normalized length and concentration of every actual adaptive history.
The initial coefficients L and A are independent of the number of rounds.
The measurements are on the chosen input motions, before any matching or
profile expansion, and the bound is on the installed output networks. -/
theorem exists_physical_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ (L A : ℝ), 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ) (Cin Cout : ℝ),
    (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ n, states n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
      (F : Program (B := B) e view) (M V : ℝ), 0 ≤ M → 0 ≤ V →
      (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Measurements (F.step i c) hk h ν (u i) (v i))) →
      ∀ a : Leaves k (states 0) b,
      allLeaves (fun z => (view 0 z).length ≤ M * L ∧ (view 0 z).concentration ≤ M * (Cin/weight)) b a →
      ∀ q : (F.system.histories b le_rfl a).Index,
        let p := view b ((F.system.layer b).state ((F.system.histories b le_rfl a).term q))
        (A*p.length + weight*Cout*p.concentration) / (k : ℝ)^b ≤ M/2 + E*V := by
  obtain ⟨ν,hν,h,hh,calibrate⟩ := measured_rows (I := I) e hm
  refine ⟨ν,hν,h,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,bound⟩ := exists_epoch_of_stage_bounds hν hL hA
  refine ⟨b,hb,?_⟩
  intro B _ u v Cin Cout hu hv hin hout
  choose C hC rows using fun i : Fin b => calibrate (B i) (u i) (v i) (hu i) (hv i)
  obtain ⟨weight,hw,E,hE,late⟩ := bound C Cin Cout hC hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [late] with k atK
  obtain ⟨hk,atK⟩ := atK
  refine ⟨hk,?_⟩
  intro P bits states depth view F M V hM hV htiles measure a ha q
  let W := fun n x => (view n x).length
  let X := fun n x => (view n x).concentration
  let test := fun z : states 0 => W 0 z ≤ M*L ∧ X 0 z ≤ M*(Cin/weight)
  let T := F.system.batchFrom W X test
  have stage := F.stageBounds (hk := hk) (C := C) (V := V)
    (r := max 0 (1-(ν/2)/2)) (fun i c q => rows i hk (fun j => view i.val (c j))
      (F.step i c) (measure i c).some V (htiles i) q)
  have restricted := F.system.stageBounds_batchFrom W X test stage
  let t := (F.system.histories b le_rfl a).term q
  let node : T.Packs b := ⟨t,F.system.fromInputs_histories test b le_rfl a ha q⟩
  exact atK T M V hM hV (fun j _ z => (view j ((F.system.layer j).state z.val)).nonneg)
    restricted (fun z => z.property) node

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStageSchedule.lean
section

/-!
# Preparing a finite chain of catalogs and choosing all quotient levels

The data of the next stage may depend on the current finite relative
catalog. The entire chain is fixed before the fan-in and initial packs.
Each chosen Hecke word length causes a drop of twice that length, including
the final motion back to sites. A single lower threshold on the initial
level guarantees every individual stage threshold and bounds all intermediate
product tile counts by the original count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

/-- Successive relative catalogs and the fixed preparation selected at
each of the finitely many rounds. -/
structure PreparedPath (b : ℕ) {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S) where
  /-- The catalog at the input of each stage and at the final output. -/
  catalog : ℕ → S
  /-- The single fixed preparation for every attained branch at this stage. -/
  pattern : ∀ i : Fin b, Step (catalog i.val)
  /-- The successor catalog is exactly the one prepared by this step. -/
  next : ∀ i : Fin b, catalog (i.val+1) = advance (catalog i.val) (pattern i)

/-- Independent per-catalog existence selects a whole finite path before
any of the actual packs, levels, or profile choices are supplied. -/
theorem exists_prepared_path {S : Type u} (Step : S → Type v) (advance : ∀ s, Step s → S)
    (prepare : ∀ s, Nonempty (Step s)) (b : ℕ) (initial : S) :
    ∃ path : PreparedPath b Step advance, path.catalog 0 = initial := by
  let select := fun s => (prepare s).some
  let catalog (n : ℕ) : S := Nat.rec initial (fun _ s => advance s (select s)) n
  exact ⟨⟨catalog,fun i => select (catalog i.val),fun _ => rfl⟩,rfl⟩

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- Remaining intermediate cover drop at the input of stage j. -/
def remaining (j : ℕ) : ℕ := ∑ i : Fin b, if j ≤ i.val then 2*word i else 0

/-- Passing one prepared stage removes exactly its chosen twice-word-length drop. -/
theorem remaining_step (i : Fin b) : remaining word i.val = remaining word (i.val+1) + 2*word i := by
  unfold remaining
  calc
    _ = ∑ j : Fin b, ((if i.val+1 ≤ j.val then 2*word j else 0) + (if i = j then 2*word i else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j; simp
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        by_cases h : i.val ≤ j.val
        · simp [h,hij,show i.val+1 ≤ j.val by omega]
        · simp [h,hij,show ¬ i.val+1 ≤ j.val by omega]
    _ = _ := by rw [sum_add_distrib]; simp

/-- Intermediate depth indexed by the final rounded depth and the last
motion's word length. Surface packs use the quotient at one plus this depth. -/
def level (terminal last j : ℕ) : ℕ := terminal + 2*last + remaining word j

/-- Exact depth difference in the index used by PlacedPack. -/
theorem step_depth (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val = level word terminal last (i.val+1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- The exact input-output quotient equation for each finite stage. -/
theorem step (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val + 1 = (level word terminal last (i.val+1) + 1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- After all intermediate stages, precisely the final rounding drop remains. -/
theorem finish (terminal last : ℕ) : level word terminal last b = terminal + 2*last := by
  simp [level,remaining,show ∀ i : Fin b, ¬ b ≤ i.val from fun i => Nat.not_le.mpr i.isLt]

/-- Total drop, fixed by the preparation and including the final site motion. -/
def totalDrop (last : ℕ) : ℕ := 2*last + ∑ i, 2*word i

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

/-- The product quotient at each output level is a surjective image of the
starting one, so the same V controls the additive tile loss everywhere. -/
theorem tiles_le_start (I : Type*) [Fintype I] (terminal last j : ℕ) :
    Fintype.card (I → Deck (level word terminal last j + 1)) ≤
      Fintype.card (I → Deck (level word terminal last 0 + 1)) := by
  let hl := Nat.succ_le_succ (le_start word terminal last j)
  let f := fun (x : I → Deck (level word terminal last 0 + 1)) i => deckReduction hl (x i)
  exact Fintype.card_le_of_surjective f (Function.Surjective.piMap (fun _ => deckReduction_surjective hl))

/-- Given the starting level, one explicit threshold enforces all the chosen
output-depth floors and the final rounding floor at once. -/
theorem of_start (last lastFloor : ℕ) (floor : Fin b → ℕ) {high : ℕ}
    (hhigh : totalDrop word last + (lastFloor + ∑ i, floor i) ≤ high) :
    let terminal := high - totalDrop word last
    level word terminal last 0 = high ∧ lastFloor ≤ terminal ∧
    ∀ i : Fin b, floor i ≤ level word terminal last (i.val+1) := by
  intro terminal
  have hl : lastFloor + ∑ i, floor i ≤ terminal := by dsimp [terminal]; omega
  refine ⟨by rw [start]; dsimp [terminal]; omega,by omega,?_⟩
  intro i
  have hi : floor i ≤ ∑ i, floor i := single_le_sum (f := floor) (fun i _ => Nat.zero_le _) (mem_univ _)
  exact (show floor i ≤ terminal by omega).trans (terminal_le word _ _ _)

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenRetable.lean
section

/-! # Replaying a public geometric step after specialization

A placed pack has quotient coordinates, charged wires and midpoints that
are independent of its scalar tables. The fixed geometric program can
choose its moves on reference-field packs and the finite field can use
those very choices on the same public layouts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Shortening

open Crossing Epoch CombiningStep
open scoped Classical

variable {D d next k m : ℕ} {P I B : Type} [Fintype I] [Fintype B] {bits : P → ℕ}
variable {K E : Type*}

/-- Give a publicly placed pack new scalar tables on its existing layout. -/
def PlacedPack.retable (p : PlacedPack D P bits K I d) (t : p.pack.layout.Tables E) :
    PlacedPack D P bits E I d where
  pack := ⟨p.pack.layout,t⟩
  site := p.site
  charged := p.charged
  midpoint := p.midpoint

variable [Field K] [Field E] [NeZero D] {child : Fin k → PlacedPack D P bits K I d}
variable (step : PlacedStep m B next child) (t : ∀ i, (child i).pack.layout.Tables E)

/-- Retain the chosen bin, permutation, orientation and quotient charts on
every old wire, including the selected lifts at both ends of each seed. -/
noncomputable def PlacedStep.retable : PlacedStep m B next (fun i => (child i).retable (t i)) where
  bin := step.bin
  perm := step.perm
  positive := step.positive
  placed := ⟨step.placed.old,step.placed.chart,step.placed.project,step.placed.lift,
    step.placed.nonexpanding,step.placed.projects,step.placed.bin_length,step.placed.invariant⟩

variable (e : PaidIdentity K D m) (y : e.Entry → E)
variable (hy : ∀ f : MvPolynomial e.Entry ℤ,
  MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)

/-- A reduction keeps the entire original geometric output on each attained
histogram. Only the scalar tables are replaced. -/
theorem PlacedStep.retable_result (q : step.Index e) :
    (step.retable t).result (e.specialize y hy) q =
      (step.result e q).retable ((step.retable t).result (e.specialize y hy) q).pack.table := rfl

/-- Hence the same charge and concentration estimates apply over the
selected finite field, using the original reference-field constants. -/
theorem PlacedStep.retable_measures (q : step.Index e) :
    ((step.retable t).result (e.specialize y hy) q).length = (step.result e q).length ∧
    ((step.retable t).result (e.specialize y hy) q).concentration = (step.result e q).concentration :=
  ⟨rfl,rfl⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicScheduleLevels.lean
section

/-!
# Congruence levels for every executed public histogram

An epoch's input depth is the preceding epoch's terminal depth. Within that
epoch the prepared word lengths determine each intermediate level, including
the two-word descent used by the executable segment and seed lookup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- Depth of the rounded site table after the indicated epoch. -/
def terminalDepth (start epoch : ℕ) :=
  start - Levels.totalDrop word last * (epoch+1)

/-- Congruence level of the seed directory at one combining node. -/
def seedDepth (start epoch : ℕ) (j : Fin rounds) :=
  Levels.level word (terminalDepth word last start epoch) last (j.val+1)+1

/-- At the actual rounded initial depth, all seed levels fit the initial
quotient. Every executed node has a positive auxiliary depth, satisfies its
fixed decoding cutoff, and uses the high input prescribed by the stage path. -/
theorem eventually_schedule_levels (I : Type*) [Fintype I] [Nonempty I] (cut : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ)
    (hg : τ*Real.logb 2 ((CoverScale.factor I : ℝ)^Levels.totalDrop word last) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth I r n
      (∀ t j, seedDepth word last start t j ≤ start+1) ∧
      ∀ t < epochs τ n, ∀ j : Fin rounds,
        ∃ d : ℕ, 1 ≤ d ∧ d+2*word j = seedDepth word last start t j ∧
          cut ≤ d+2*word j+2*word j ∧
          d+2*word j+2*word j = Levels.level word (terminalDepth word last start t) last j.val+1 := by
  let loss := Levels.totalDrop word last
  let bound := max loss (cut+2*Finset.univ.sup word)
  filter_upwards [CoverScale.eventually_depths I loss bound hτ hg hα] with n depth
  intro r hr start
  obtain ⟨hfloor,hstart,_,_,_⟩ := depth r hr
  change bound+1 ≤ start-loss*epochs τ n at hfloor
  change (start-loss*epochs τ n)+loss*epochs τ n = start at hstart
  have hls : loss ≤ start := (le_max_left _ _ : loss ≤ bound).trans (by omega)
  constructor
  · intro t j
    have once : loss ≤ loss*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have boundHigh : terminalDepth word last start t+loss ≤ start := by
      change start-loss*(t+1)+loss ≤ start
      omega
    have atStart := Levels.le_start word (terminalDepth word last start t) last (j.val+1)
    rw [Levels.start] at atStart
    exact Nat.succ_le_succ (atStart.trans boundHigh)
  · intro t ht j
    have used := Nat.mul_le_mul_left loss (show t+1 ≤ epochs τ n by omega)
    have terminal : bound+1 ≤ terminalDepth word last start t := by
      change bound+1 ≤ start-loss*(t+1)
      omega
    have wordCap := Finset.le_sup (f := word) (Finset.mem_univ j)
    have floorCap : cut+2*word j ≤ bound :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 wordCap) cut).trans (le_max_right _ _)
    have low := Levels.terminal_le word (terminalDepth word last start t) last (j.val+1)
    have step := Levels.step word (terminalDepth word last start t) last j
    let s := seedDepth word last start t j
    change _ = s+2*word j at step
    have good : cut+2*word j+1 ≤ s := by
      change _ ≤ Levels.level word (terminalDepth word last start t) last (j.val+1)+1
      omega
    exact ⟨s-2*word j,by omega,by omega,by omega,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTaggedStep.lean
section

/-! # Conditioned input entries on the very same step as the physical pack geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing PlacedStep
open scoped BigOperators Classical

variable {D b m : ℕ} {P : Type} {bits : P → ℕ} {Team Param Gadget E : Type*}
    [Fintype Team] [Fintype Param]

/-- The conditioned table and its original power words, on a prescribed
public network. The choice of the underlying network is external to the
private entries and is fixed by the adaptive geometry. -/
structure Tracked (Team Param Gadget : Type*) [Fintype Team] [Fintype Param] (b : ℕ)
    (N : Network D P bits) where
  /-- The passing or rejection record and scalar counts at every local input. -/
  tags : N.Tables (Entry Param Gadget)
  /-- Individual original power positions remain available at their owning boxes. -/
  words : PowerWords Team Param Gadget b N tags

namespace Tracked

variable {N : Network D P bits}

private theorem univ_eq {X : Type*} (f g : Fintype X) :
    @Finset.univ X f = @Finset.univ X g :=
  congrArg (@Fintype.elems X) (Subsingleton.elim f g)

/-- A conditioned public pack interpreted over its true parameter ring. -/
noncomputable def valued [CommSemiring E] (values : Gadget → E)
    (t : Tracked Team Param Gadget b N) : Pack D P bits (MvPolynomial Param E) :=
  ⟨N, fun v z x => interpret values (t.tags v z x)⟩

variable {k : ℕ} {I : Type} [Fintype I] {B : Type} [Fintype B] {l l' : ℕ}
    [Field E] [NeZero D] (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    {child : Fin k → PlacedPack D P bits E I l} (step : PlacedStep m B l' child)
    (input : ∀ i, Tracked Team Param Gadget b (child i).pack.layout)

/-- The same move, permuted bins, selected prefixes and profile choices as
the given physical step, now evaluating the conditioned private tables. -/
noncomputable def output (q : step.Index e) :
    Tracked (Fin k × Team) Param Gadget b (step.result e q).pack.layout := by
  let src := parallelPacks (fun i => (⟨(child i).pack.layout,(input i).tags⟩ :
    Pack D P bits (Entry Param Gadget)))
  let w := PowerWords.parallel (fun i => (input i).tags) (fun i => (input i).words)
  exact ⟨(roundTags src step.bin step.perm e position step.positive (0,false) q).table,
    roundWords src step.bin step.perm e position step.positive (0,false) w q⟩

set_option maxHeartbeats 1500000 in
/-- Each attained histogram gets exactly its mathematical weight after
conditioning. In particular the admissible histogram indices do not depend
on the private factors, the live pin, or the scalar values they read. -/
theorem sum_output (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : step.Index e, ((output e position step input q).valued values).tensor x := by
  let src := parallelPacks (fun i => (⟨(child i).pack.layout,(input i).tags⟩ :
    Pack D P bits (Entry Param Gadget)))
  refine (Network.parallel_value (fun i => (child i).pack.layout)
    (fun i v z y => interpret values ((input i).tags v z y)) x).symm.trans ?_
  refine (roundTags_sum src step.bin step.perm e position step.positive (0,false) values lookup x).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact univ_eq _ _

end Tracked
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTaggedHistoryStorage.lean
section

/-! # Saving tagged tables at adaptive shortening nodes

The public placement can renumber the occupied cable rows before the next
round reads them. The map on assignments records the actual bits at those
rows. It therefore transports arbitrary local tables, including both the
gadget counters and the selected unary power bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening Packing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- An actual renumbering of a layout. Vacant slots may be present in the
saved array, provided a word assignment on the saved rows is uniquely
determined by its bits on the occupied rows. -/
structure Storage (N M : Network D P bits) where
  /-- The physical host address of every original site. -/
  site : N.Site ≃ M.Site
  /-- The occupied saved row for every original cable. -/
  edge : N.Edge ↪ M.Edge
  src : ∀ e, M.src (edge e) = site (N.src e)
  dst : ∀ e, M.dst (edge e) = site (N.dst e)
  width : ∀ e, M.width (edge e) = N.width e
  attach : ∀ p, M.attach p = site (N.attach p)
  position : ∀ v, M.position (site v) = N.position v
  /-- The complete original cable words determined by the saved rows. -/
  assignment : M.Assignment ≃ N.Assignment
  bit : ∀ (a : M.Assignment) e j, assignment a e j = a (edge e) (Fin.cast (width e).symm j)

namespace Storage

variable {N M L : Network D P bits}

/-- A node that retains the just-computed pack at its original addresses. -/
def id (N : Network D P bits) : Storage N N where
  site := Equiv.refl _
  edge := Function.Embedding.refl _
  src _ := rfl
  dst _ := rfl
  width _ := rfl
  attach _ := rfl
  position _ := rfl
  assignment := Equiv.refl _
  bit _ _ _ := rfl

/-- A bijective renumbering of the physical vertices and edges. The
assignment equivalence is derived from the cable permutation and widths. -/
def renumber (vertices : N.Site ≃ M.Site) (cables : N.Edge ≃ M.Edge)
    (source : ∀ e, M.src (cables e) = vertices (N.src e))
    (target : ∀ e, M.dst (cables e) = vertices (N.dst e))
    (width : ∀ e, M.width (cables e) = N.width e)
    (ports : ∀ p, M.attach p = vertices (N.attach p))
    (placed : ∀ v, M.position (vertices v) = N.position v) : Storage N M where
  site := vertices
  edge := cables.toEmbedding
  src := source
  dst := target
  width := width
  attach := ports
  position := placed
  assignment := (Equiv.piCongrLeft (fun e => Fin (M.width e) → Bool) cables).symm.trans
    (Equiv.piCongrRight fun e => (finCongr (width e)).arrowCongr (Equiv.refl Bool))
  bit _ _ _ := rfl

/-- Two successive renumberings compose on sites, physical cable addresses,
and the binary words read there. -/
def trans (s : Storage N M) (t : Storage M L) : Storage N L where
  site := s.site.trans t.site
  edge := s.edge.trans t.edge
  src e := (t.src _).trans (congrArg t.site (s.src e))
  dst e := (t.dst _).trans (congrArg t.site (s.dst e))
  width e := (t.width _).trans (s.width e)
  attach p := (t.attach p).trans (congrArg t.site (s.attach p))
  position v := (t.position _).trans (s.position v)
  assignment := t.assignment.trans s.assignment
  bit a e j := (s.bit _ e j).trans (t.bit a _ _)

/-- Save real cables in designated public rows, with zero-width dummy loops
in any remaining slots. -/
noncomputable def rows (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) :
    Storage N (Names.layout N number dummy) where
  site := Equiv.refl _
  edge := ⟨Names.slot N number, fun {e f} h => number.injective (Fin.ext <|
    (Names.cableName_slot N number dummy e).symm.trans <|
      (congrArg (SeedIntervals.cableName (Names.layout N number dummy)) h).trans
        (Names.cableName_slot N number dummy f))⟩
  src := Names.src_slot N number dummy
  dst := Names.dst_slot N number dummy
  width := Names.width_slot N number dummy
  attach _ := rfl
  position _ := rfl
  assignment := Names.assignmentEquiv N number dummy
  bit _ _ _ := rfl

/-- The actual dense presentation ordered by its stable public row numbers. -/
noncomputable def dense (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) :
    Storage N (Names.denseLayout N number) :=
  rows N (Names.denseRank N number).toEmbedding (fun i => N.src ((Names.denseRank N number).symm i))

/-- A dense save uses exactly the allocator's occupied edge address. -/
theorem dense_edge (N : Network D P bits) {r : ℕ} (number : N.Edge ↪ Fin r) (e : N.Edge) :
    (dense N number).edge e = Names.denseSlot N number e := rfl

variable (s : Storage N M)

/-- Relabel each local incidence by the actual stored edge. Both endpoints
continue to read the same bit position. -/
def tables {R : Type*} (T : N.Tables R) : M.Tables R := fun v z x =>
  T (s.site.symm v)
    (fun e j => z ⟨s.edge e.val, e.property.imp
      (fun h => (s.src e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))
      (fun h => (s.dst e.val).trans ((congrArg s.site h).trans (s.site.apply_symm_apply v)))⟩
      (Fin.cast (s.width e.val).symm j))
    (fun p => x ⟨p.val, (s.attach p.val).trans
      ((congrArg s.site p.property).trans (s.site.apply_symm_apply v))⟩)

/-- The generic local transport is the packed row reader used by the
physical layout. -/
theorem tables_rows {R : Type*} (N : Network D P bits) {r : ℕ}
    (number : N.Edge ↪ Fin r) (dummy : Fin r → N.Site) (T : N.Tables R) :
    (rows N number dummy).tables T = Names.tables N number dummy T := rfl

/-- Pointwise interpretation commutes with renumbering, for arbitrary local
entries and any interpretation function. -/
theorem tables_map {R S : Type*} (f : R → S) (T : N.Tables R) :
    s.tables (fun v z x => f (T v z x)) = fun v z x => f (s.tables T v z x) := rfl

/-- Restricting a complete stored assignment reads the original site on
the corresponding old assignment. -/
theorem read {R : Type*} (T : N.Tables R) (a : M.Assignment) (x : Ports bits) (v : M.Site) :
    M.read (s.tables T) a x v = N.read T (s.assignment a) x (s.site.symm v) := by
  unfold Network.read tables
  congr 1
  funext e j
  exact (s.bit a e.val j).symm

/-- Tensor preservation for *every* family of local tables, with the same
external ports and the exact finite sum over cable words. -/
theorem value {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    M.value (s.tables T) x = N.value T x := by
  unfold Network.value
  refine Fintype.sum_equiv s.assignment _ _ fun a => ?_
  exact Fintype.prod_equiv s.site.symm _ _ fun v => s.read T a x v

/-- Reading a stored power bit uses the renumbered host of that same
original unary factor. -/
def words {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}
    {tags : N.Tables (Entry Param Gadget)} (w : PowerWords Team Param Gadget b N tags) :
    PowerWords Team Param Gadget b M (s.tables tags) where
  site i := s.site (w.site i)
  selected := s.tables w.selected
  located v _ _ i h := (congrArg s.site (w.located (s.site.symm v) _ _ i h)).trans
    (s.site.apply_symm_apply v)
  exact v _ _ := w.exact (s.site.symm v) _ _

/-- Renumbering the stored integer tags commutes with polynomial contraction
for all gadget values, including vanishing values. -/
theorem interpret_tensor {Param Gadget E : Type*} [Field E]
    (values : Gadget → E) (tags : N.Tables (Entry Param Gadget)) (x : Ports bits) :
    (interpretPack values ⟨M,s.tables tags⟩).tensor x = (interpretPack values ⟨N,tags⟩).tensor x :=
  s.value (fun v z p => interpret values (tags v z p)) x

section TrackedStorage

variable {P : Type} {bits : P → ℕ} {N M : Network D P bits} (s : Storage N M)
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Store the conditioned factors and the original unary positions together
on precisely the same saved layout. -/
def tracked (t : Tracked Team Param Gadget b N) : Tracked Team Param Gadget b M :=
  ⟨s.tables t.tags, s.words t.words⟩

/-- Every interpretation of a stored conditioned pack gives the original
contraction for each exterior bit assignment. -/
theorem tracked_tensor {E : Type*} [CommSemiring E] (t : Tracked Team Param Gadget b N)
    (values : Gadget → E) (x : Ports bits) :
    ((s.tracked t).valued values).tensor x = (t.valued values).tensor x :=
  s.value (fun v z p => interpret values (t.tags v z p)) x

end TrackedStorage
end Storage

universe u

open Shortening.Adaptive

variable {m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I]
    {bits : P → ℕ} {A : ℕ → Type u} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}

/-- The explicit saved layout at every attained step of this adaptive program. -/
abbrev ProgramStorage (F : Adaptive.Program (B := B) e view) :=
  ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
    Storage ((F.step i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

/-- Storing the direct result of every step needs only equality of the
physical layouts. All table and word preservation then follows from the
identity address map. -/
noncomputable def ProgramStorage.ofLayoutEq (F : Adaptive.Program (B := B) e view)
    (direct : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      ((F.step i c).result e q).pack.layout = (view (i.val+1) (F.advance i c q)).pack.layout) :
    ProgramStorage F :=
  fun i c q => (direct i c q) ▸ Storage.id _

/-- The concrete closed geometric recursion stores each newly sewn pack
itself, hence transports every tag and every power bit by the identity. -/
noncomputable def ProgramStorage.ofClosed (e : PaidIdentity K D m)
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (step : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val))
    (closed : ∀ (i : Fin b) (c : Fin k → Adaptive.Program.Prepared good i.val)
      (q : (step i c).Index e), good (i.val+1) ((step i c).result e q)) :
    ProgramStorage (Adaptive.Program.ofClosed e good step closed) :=
  fun _ _ _ => Storage.id _

/-- Store a node by its dense live row order. The witness uses the actual
sparse cable numbers chosen at that node and only requires identifying the
resulting layout with the successor's physical layout. -/
noncomputable def ProgramStorage.ofDense (F : Adaptive.Program (B := B) e view)
    (size : ∀ (i : Fin b) (c : Fin k → A i.val), (F.step i c).Index e → ℕ)
    (number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      ((F.step i c).result e q).pack.layout.Edge ↪ Fin (size i c q))
    (saved : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.step i c).Index e),
      Names.denseLayout ((F.step i c).result e q).pack.layout (number i c q) =
        (view (i.val+1) (F.advance i c q)).pack.layout) : ProgramStorage F :=
  fun i c q => (saved i c q) ▸ Storage.dense _ (number i c q)

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end
