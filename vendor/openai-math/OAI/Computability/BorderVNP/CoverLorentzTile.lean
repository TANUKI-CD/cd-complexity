-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CoverLorentzFrames
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Covering.Basic
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic
import Mathlib.Data.Prod.Lex

-- OAI/Computability/BorderVNP/CoverLorentzPlane.lean
section

/-!
# Proper and cocompact congruence actions on the hyperbolic plane

The geometric tile host in §5.1 uses the curvature-minus-one upper half-plane.
The integral matrix representation acts properly, cocompactly and freely at
every positive level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped MatrixGroups Pointwise

/-- The integral units at a level taking some point of `A` into `B`. -/
def movers (l : ℕ) (A B : Set ℍ) : Set (gamma l) :=
  {u | ((gammaSL l u) • A ∩ B).Nonempty}

/-- Properness of the real special-linear action and discreteness of the quaternion order give
finitely many possible translates intersecting any two fixed compact regions. -/
theorem finite_movers (l : ℕ) {A B : Set ℍ} (hA : IsCompact A) (hB : IsCompact B) :
    (movers l A B).Finite := by
  let S := {g : SL(2,ℝ) | (g • A ∩ B).Nonempty}
  have hc : IsCompact S := ProperSMul.isCompact_setOfPred_inter_nonempty hA hB
  let v (u : gamma l) := u.val.val
  have hi : Function.Injective v := Units.val_injective.comp Subtype.val_injective
  apply ((split_preimage_compact_finite (hc.image continuous_subtype_val)).preimage hi.injOn).subset
  intro u hu
  exact ⟨gammaSL l u,hu,rfl⟩

/-- Freeness of the action of each positive congruence level. -/
theorem eq_one_of_fix {l : ℕ} (u : gamma (l+1)) (z : ℍ) (hf : gammaSL (l+1) u • z = z) :
    u = 1 := by
  classical
  have hpow (k : ℕ) : gammaSL (l+1) (u^k) • z = z := by
    induction k with
    | zero => simp
    | succ k h => rw [pow_succ,map_mul,mul_smul,hf,h]
  have hfins := finite_movers (l+1) (isCompact_singleton (x := z)) (isCompact_singleton (x := z))
  let := hfins.fintype
  let f (k : ℕ) : movers (l+1) {z} {z} :=
    ⟨u^k, z, ⟨z,rfl,hpow k⟩,rfl⟩
  have hfin : IsOfFinOrder u := by
    by_contra hn
    apply not_injective_infinite_finite f
    intro i j hij
    exact (injective_pow_iff_not_isOfFinOrder.mpr hn) (congrArg Subtype.val hij)
  obtain ⟨k,hk,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  apply Subtype.ext
  exact eq_one_of_finite_order (gamma_le_one l u.2)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,congrArg Subtype.val he⟩)

/-- In particular no central sign is collapsed on passing to the projective special linear group. -/
theorem gammaPSL_injective (l : ℕ) :
    Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2,ℝ))).comp (gammaSL (l+1))) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u hu
  have hc : gammaSL (l+1) u ∈ Subgroup.center SL(2,ℝ) := (QuotientGroup.eq_one_iff _).mp hu
  obtain ⟨a,ha,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hg : (gammaSL (l+1) u)^2 = 1 := by
    apply Subtype.ext
    change ((gammaSL (l+1) u).val)^2 = (1 : Mat)
    rw [← he,← map_pow]
    have h2 : a^2 = 1 := by simpa using ha
    rw [h2,map_one]
  have hpow : u^2 = 1 := gammaSL_injective _ (by rw [map_pow,hg,map_one])
  exact Subtype.ext (eq_one_of_finite_order (gamma_le_one l u.2)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,congrArg Subtype.val hpow⟩))

/-- Every point lies within one uniform radius of some translate of the base site. -/
theorem orbit_covers_balls (l : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℍ,
    ∃ u : gamma l, dist z (gammaSL l u • I) ≤ R := by
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  have hi : IsCompact ((fun g : SL(2,ℝ) => g • I) '' K) := hK.image (by fun_prop)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall I).mp hi.isBounded
  refine ⟨max r 0,le_max_right _ _,?_⟩
  intro z
  obtain ⟨u,hu⟩ := hmeet z.toSL2R
  have hm := hr ⟨gammaSL l u * z.toSL2R,hu,rfl⟩
  change dist ((gammaSL l u * z.toSL2R) • I) I ≤ r at hm
  rw [mul_smul,toSL2R_smul_I] at hm
  refine ⟨u⁻¹,?_⟩
  rw [← dist_smul (gammaSL l u) z, map_inv,smul_inv_smul]
  exact hm.trans (le_max_left _ _)

/-- A compact set of plane points has only finitely many orbit-site addresses. -/
theorem finite_sites (l : ℕ) {K : Set ℍ} (hK : IsCompact K) :
    {u : gamma l | gammaSL l u • I ∈ K}.Finite :=
  (finite_movers l (isCompact_singleton (x := I)) hK).subset
    (fun u hu => ⟨gammaSL l u • I,⟨I,rfl,rfl⟩,hu⟩)

/-- The closed Dirichlet tile about the base site. Boundary ties are included. -/
def dirichlet (l : ℕ) : Set ℍ := {z | ∀ u : gamma l, dist z I ≤ dist z (gammaSL l u • I)}

/-- The closed tile is contained in a uniform ball. -/
theorem dirichlet_bounded (l : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ dirichlet l ⊆ Metric.closedBall I R := by
  obtain ⟨R,hR,hc⟩ := orbit_covers_balls l
  refine ⟨R,hR,?_⟩
  intro z hz
  obtain ⟨u,hu⟩ := hc z
  exact (hz u).trans hu

/-- Compactness of each closed Dirichlet tile in the hyperbolic metric. -/
theorem dirichlet_compact (l : ℕ) : IsCompact (dirichlet l) := by
  obtain ⟨R,_,h⟩ := dirichlet_bounded l
  apply (ProperSpace.isCompact_closedBall I R).of_isClosed_subset _ h
  rw [show dirichlet l = ⋂ u : gamma l, {z : ℍ | dist z I ≤ dist z (gammaSL l u • I)} by
    ext z; simp [dirichlet]]
  exact isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop))

/-- Every orbit meets the compact tile, by minimizing over finitely many possible nearest sites. -/
theorem exists_mem_dirichlet (l : ℕ) (z : ℍ) : ∃ u : gamma l, gammaSL l u • z ∈ dirichlet l := by
  classical
  let K := Metric.closedBall z (dist z I)
  have hfin := finite_sites l (ProperSpace.isCompact_closedBall z (dist z I))
  let s := hfin.toFinset
  have hone : (1 : gamma l) ∈ s := by
    apply hfin.mem_toFinset.mpr
    simp [Metric.mem_closedBall,dist_comm]
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun v => dist z (gammaSL l v • I)) ⟨1,hone⟩
  have best (v : gamma l) : dist z (gammaSL l u • I) ≤ dist z (gammaSL l v • I) := by
    by_cases hv : v ∈ s
    · exact hmin v hv
    · have hv' : ¬ dist z (gammaSL l v • I) ≤ dist z I := by
        intro he
        apply hv
        exact hfin.mem_toFinset.mpr (by simpa [Metric.mem_closedBall,dist_comm] using he)
      have he := hmin 1 hone
      simp only [map_one,one_smul] at he
      exact he.trans (le_of_not_ge hv')
  refine ⟨u⁻¹,?_⟩
  intro v
  rw [← dist_smul (gammaSL l u) (gammaSL l u⁻¹ • z),map_inv,smul_inv_smul]
  rw [← dist_smul (gammaSL l u) ((gammaSL l u)⁻¹ • z),smul_inv_smul,← mul_smul,← map_mul]
  exact best (u*v)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzInjectivity.lean
section

/-!
# Uniform local injectivity of the congruence covers

The base group brings any center into one compact Dirichlet tile. Normality of
each deeper level preserves the subgroup under this conjugation. Properness of
the action bounds the conjugates moving points of the tile a fixed distance,
and the nested congruence groups eventually exclude all those except the identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- For any fixed displacement bound, all sufficiently deep levels exclude nonidentity
translations of that size uniformly over the centers in the hyperbolic plane. -/
theorem eventually_no_short_move (r : ℝ) :
    ∃ l, ∀ d ≥ l, ∀ (u : gamma d) (z : ℍ), dist (gammaSL d u • z) z ≤ r → u = 1 := by
  obtain ⟨R,_,hR⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (r+R)
  let S := {g : SL(2,ℝ) | (g • dirichlet 1 ∩ B).Nonempty}
  have hS : IsCompact S := ProperSMul.isCompact_setOfPred_inter_nonempty (dirichlet_compact 1)
    (ProperSpace.isCompact_closedBall I (r+R))
  obtain ⟨l,hl⟩ := eventually_identity_on_compact (hS.image continuous_subtype_val)
  refine ⟨l,?_⟩
  intro d hd u z hu
  obtain ⟨v,hv⟩ := exists_mem_dirichlet 1 z
  let w : gamma d := ⟨v.val * u.val * v.val⁻¹, (gammaNormal d).conj_mem _ u.2 _⟩
  have hw : gammaSL d w * gammaSL 1 v = gammaSL 1 v * gammaSL d u := by
    apply Subtype.ext
    change split (↑(v.val*u.val*v.val⁻¹) : Order) * split v.val.val = split v.val.val * split u.val.val
    rw [← map_mul,← map_mul]
    apply congrArg split
    change (((v.val*u.val)*v.val⁻¹)*v.val : Orderˣ).val = (v.val*u.val).val
    rw [mul_assoc (v.val*u.val),inv_mul_cancel,mul_one]
  have hm : gammaSL d w ∈ S := by
    let y := gammaSL 1 v • z
    refine ⟨gammaSL d w • y,⟨y,hv,rfl⟩,?_⟩
    change dist (gammaSL d w • y) I ≤ r+R
    have he : gammaSL d w • y = gammaSL 1 v • (gammaSL d u • z) := by
      change gammaSL d w • (gammaSL 1 v • z) = _
      rw [← mul_smul,hw,mul_smul]
    have he' : dist (gammaSL d w • y) y ≤ r := by
      rw [he]
      exact (dist_smul (gammaSL 1 v) (gammaSL d u • z) z) ▸ hu
    exact (dist_triangle _ y I).trans (add_le_add he' (hR hv))
  have he := hl d hd w ⟨gammaSL d w,hm,rfl⟩
  change v.val * u.val * v.val⁻¹ = 1 at he
  exact Subtype.ext (by simpa [mul_assoc] using congrArg (fun a : Orderˣ => v.val⁻¹*a*v.val) he)

/-- In sufficiently deep quotients no translated copy of an endpoint shortens a distance
inside a ball of a prescribed radius. This is the distance-preservation part of lifting balls. -/
theorem eventually_ball_distances (r : ℝ) :
    ∃ l, ∀ d ≥ l, ∀ (o x y : ℍ), x ∈ Metric.closedBall o r → y ∈ Metric.closedBall o r →
      ∀ u : gamma d, dist x y ≤ dist x (gammaSL d u • y) := by
  obtain ⟨l,hl⟩ := eventually_no_short_move (4*r)
  refine ⟨l,?_⟩
  intro d hd o x y hx hy u
  by_contra! h
  have he : dist x y ≤ r+r := (dist_triangle x o y).trans
    (add_le_add hx (by simpa [dist_comm] using hy))
  have hm : dist (gammaSL d u • y) y ≤ 4*r := by
    have hh := dist_triangle (gammaSL d u • y) x y
    rw [dist_comm (gammaSL d u • y) x] at hh
    linarith
  have h1 := hl d hd u y hm
  simp [h1] at h

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzSurface.lean
section

/-!
# The metric on the congruence surfaces

The distance between two orbits is the smallest hyperbolic distance from a
representative to a translate of the other. Properness gives an attained minimum.
At large depth the quotient projection restricts to an isometric bijection from
each ball onto the ball with the same radius downstairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- Points of the hyperbolic plane identified by the congruence group. -/
def planeRel (l : ℕ) : Setoid ℍ where
  r x y := ∃ u : gamma l, gammaSL l u • x = y
  iseqv := ⟨fun _ => ⟨1,by simp⟩,by
    rintro x _ ⟨u,rfl⟩
    exact ⟨u⁻¹,by rw [map_inv,inv_smul_smul]⟩,by
    rintro x _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨v*u,by rw [map_mul,mul_smul]⟩⟩

/-- The quotient surface at the given level. -/
def Surface (l : ℕ) := Quotient (planeRel l)

/-- The covering projection from the upper half-plane to its congruence quotient. -/
def projectPoint (l : ℕ) (z : ℍ) : Surface l := Quotient.mk (planeRel l) z

private theorem closest_exists (l : ℕ) (x y : ℍ) : ∃ g : gamma l, ∀ u : gamma l,
    dist x (gammaSL l g • y) ≤ dist x (gammaSL l u • y) := by
  classical
  have hf := finite_movers l (isCompact_singleton (x := y)) (ProperSpace.isCompact_closedBall x (dist x y))
  let s := hf.toFinset
  have hm (u : gamma l) : u ∈ s ↔ dist x (gammaSL l u • y) ≤ dist x y := by
    rw [hf.mem_toFinset]
    simp [movers,Metric.mem_closedBall,dist_comm x]
  have h1 := (hm 1).mpr (by simp)
  obtain ⟨g,hg,hmin⟩ := s.exists_min_image (fun u => dist x (gammaSL l u • y)) ⟨1,h1⟩
  refine ⟨g,fun u => ?_⟩
  by_cases hu : u ∈ s
  · exact hmin _ hu
  · exact ((hm _).mp hg).trans (le_of_not_ge (fun he => hu ((hm _).mpr he)))

/-- Minimum hyperbolic distance between two congruence orbits. -/
noncomputable def orbitDistance (l : ℕ) (x y : ℍ) :=
  dist x (gammaSL l (closest_exists l x y).choose • y)

/-- A translate attains the orbit distance. -/
theorem orbitDistance_attained (l : ℕ) (x y : ℍ) :
    ∃ u : gamma l, orbitDistance l x y = dist x (gammaSL l u • y) :=
  ⟨(closest_exists l x y).choose,rfl⟩

/-- Every representative distance bounds the quotient distance from above. -/
theorem orbitDistance_le (l : ℕ) (x y : ℍ) (u : gamma l) :
    orbitDistance l x y ≤ dist x (gammaSL l u • y) := (closest_exists l x y).choose_spec u

private theorem orbitDistance_le_reindex (l : ℕ) (x y : ℍ) (a b : gamma l) :
    orbitDistance l x y ≤ orbitDistance l (gammaSL l a • x) (gammaSL l b • y) := by
  obtain ⟨c,hc⟩ := orbitDistance_attained l (gammaSL l a • x) (gammaSL l b • y)
  rw [hc]
  have h := orbitDistance_le l x y (a⁻¹*c*b)
  simpa only [map_mul,map_inv,mul_smul, ← dist_smul (gammaSL l a) x
    ((gammaSL l a)⁻¹ • (gammaSL l c • (gammaSL l b • y))),smul_inv_smul] using h

private theorem orbitDistance_invariant {l : ℕ} {x x' y y' : ℍ}
    (hx : (planeRel l).r x x') (hy : (planeRel l).r y y') : orbitDistance l x y = orbitDistance l x' y' := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  apply le_antisymm (orbitDistance_le_reindex _ _ _ a b)
  simpa only [map_inv,inv_smul_smul] using
    orbitDistance_le_reindex l (gammaSL l a • x) (gammaSL l b • y) a⁻¹ b⁻¹

private theorem orbitDistance_comm_le (l : ℕ) (x y : ℍ) : orbitDistance l x y ≤ orbitDistance l y x := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l y x
  rw [ha,dist_comm,← dist_smul ((gammaSL l a)⁻¹),inv_smul_smul]
  simpa only [map_inv] using orbitDistance_le l x y a⁻¹

private theorem orbitDistance_triangle (l : ℕ) (x y z : ℍ) :
    orbitDistance l x z ≤ orbitDistance l x y + orbitDistance l y z := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l x y
  obtain ⟨b,hb⟩ := orbitDistance_attained l y z
  rw [ha,hb,← dist_smul (gammaSL l a) y (gammaSL l b • z)]
  calc
    _ ≤ dist x (gammaSL l (a*b) • z) := orbitDistance_le _ _ _ _
    _ ≤ _ := by rw [map_mul,mul_smul]; exact dist_triangle _ _ _

/-- The genuine quotient metric, using minimization over integral congruence translates. -/
noncomputable instance surfaceMetric (l : ℕ) : MetricSpace (Surface l) where
  dist x y := Quotient.liftOn₂ (s₁ := planeRel l) (s₂ := planeRel l) x y (orbitDistance l)
    (fun _ _ _ _ hx hy => orbitDistance_invariant hx hy)
  dist_self x := Quotient.inductionOn x fun z => by
    change orbitDistance l z z = 0
    exact le_antisymm (by simpa only [map_one,one_smul,dist_self] using orbitDistance_le l z z 1) dist_nonneg
  dist_comm x y := Quotient.inductionOn₂ x y fun a b =>
    le_antisymm (orbitDistance_comm_le l a b) (orbitDistance_comm_le l b a)
  dist_triangle x y z := Quotient.inductionOn₃ x y z (orbitDistance_triangle l)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨a,ha⟩ := orbitDistance_attained l x y
    have he : x = gammaSL l a • y := dist_eq_zero.mp (ha.symm.trans h)
    exact Quotient.sound ((planeRel l).symm ⟨a,he.symm⟩)

/-- The orbit projection contracts distances. -/
theorem dist_projectPoint_le (l : ℕ) (x y : ℍ) :
    dist (projectPoint l x) (projectPoint l y) ≤ dist x y := by
  change orbitDistance l x y ≤ dist x y
  simpa only [map_one,one_smul] using orbitDistance_le l x y 1

/-- Closed balls downstairs are exactly the images of the corresponding balls upstairs. -/
theorem project_closedBall (l : ℕ) (x : ℍ) (r : ℝ) :
    projectPoint l '' Metric.closedBall x r = Metric.closedBall (projectPoint l x) r := by
  ext y
  induction y using Quotient.inductionOn with
  | _ z =>
    constructor
    · rintro ⟨w,hw,he⟩
      change dist (projectPoint l z) (projectPoint l x) ≤ r
      change projectPoint l w = projectPoint l z at he
      rw [← he]
      exact (dist_projectPoint_le l w x).trans hw
    · intro hz
      obtain ⟨a,ha⟩ := orbitDistance_attained l x z
      refine ⟨gammaSL l a • z,?_,?_⟩
      · change dist (gammaSL l a • z) x ≤ r
        rw [dist_comm,← ha]
        change dist (projectPoint l x) (projectPoint l z) ≤ r
        rwa [dist_comm]
      · exact Quotient.sound ((planeRel l).symm ⟨a,rfl⟩)

/-- At each fixed radius, all sufficiently deep covering projections give isometric bijections
on all closed balls simultaneously. -/
theorem eventually_isometry_closedBall (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : ℍ,
    Isometry (fun x : Metric.closedBall o r => projectPoint d x.val) ∧
      projectPoint d '' Metric.closedBall o r = Metric.closedBall (projectPoint d o) r := by
  obtain ⟨l,hl⟩ := eventually_ball_distances r
  refine ⟨l,fun d hd o => ⟨Isometry.of_dist_eq ?_,project_closedBall _ _ _⟩⟩
  intro x y
  obtain ⟨u,hu⟩ := orbitDistance_attained d x.val y.val
  change orbitDistance d x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  rw [hu]
  exact hl d hd o x.val y.val x.2 y.2 u

/-- The projection of the universal cover is continuous for the quotient metric. -/
theorem continuous_projectPoint (l : ℕ) : Continuous (projectPoint l) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using dist_projectPoint_le l x y

/-- Each quotient surface is compact for its hyperbolic quotient metric. -/
noncomputable instance surfaceCompact (l : ℕ) : CompactSpace (Surface l) := by
  have he : projectPoint l '' dirichlet l = univ := by
    apply eq_univ_iff_forall.mpr
    rintro ⟨z⟩
    obtain ⟨u,hu⟩ := exists_mem_dirichlet l z
    exact ⟨gammaSL l u • z,hu,Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)⟩
  exact ⟨he ▸ (dirichlet_compact l).image (continuous_projectPoint l)⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzPolygon.lean
section

/-!
# Geodesic sides of the compact Dirichlet tile

On a bounded neighborhood of the closed tile, only finitely many translates of
the base site can contribute a bisector. The hyperbolic bisectors in upper
half-plane coordinates are vertical lines or circles with center on the real axis.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set UpperHalfPlane

/-- The boundary of the tile lies on finitely many bisectors to distinct translated sites. -/
theorem dirichlet_frontier_bisectors (l : ℕ) :
    ∃ s : Finset (gamma (l+1)), (∀ u ∈ s, u ≠ 1) ∧
      ∀ z ∈ frontier (dirichlet (l+1)), ∃ u ∈ s, dist z I = dist z (gammaSL (l+1) u • I) := by
  classical
  obtain ⟨r,_,hr⟩ := dirichlet_bounded (l+1)
  let b := r + 1
  let K := Metric.closedBall I (2*b)
  have hf := finite_sites (l+1) (ProperSpace.isCompact_closedBall I (2*b))
  let s := hf.toFinset.erase 1
  have hs (u : gamma (l+1)) : u ∈ s ↔ u ≠ 1 ∧ dist (gammaSL (l+1) u • I) I ≤ 2*b := by
    rw [Finset.mem_erase,hf.mem_toFinset]; rfl
  refine ⟨s,fun u hu => (hs u).mp hu |>.1,?_⟩
  intro z hz
  have hzD : z ∈ dirichlet (l+1) := by
    have h := frontier_subset_closure hz
    rwa [(dirichlet_compact _).isClosed.closure_eq] at h
  by_contra! no
  let U : Set ℍ := Metric.ball I b ∩ ⋂ u ∈ s, {v : ℍ | dist v I < dist v (gammaSL (l+1) u • I)}
  have hopen : IsOpen U := Metric.isOpen_ball.inter (s.finite_toSet.isOpen_biInter
    (fun _ _ => isOpen_lt (by fun_prop) (by fun_prop)))
  have hmem : z ∈ U := by
    refine ⟨(hr hzD).trans_lt (lt_add_one r),?_⟩
    exact mem_iInter₂.mpr fun u hu => lt_of_le_of_ne (hzD u) (no u hu)
  have hsub : U ⊆ dirichlet (l+1) := by
    intro v hv u
    by_cases hu : u ∈ s
    · exact (mem_iInter₂.mp hv.2 u hu).le
    by_cases he : u = 1
    · simp [he]
    have hd : 2*b < dist (gammaSL (l+1) u • I) I :=
      lt_of_not_ge (fun h => hu ((hs _).2 ⟨he,h⟩))
    have ht := dist_triangle I v (gammaSL (l+1) u • I)
    have hball : dist v I < b := hv.1
    rw [dist_comm I v,dist_comm I (gammaSL (l+1) u • I)] at ht
    linarith
  exact hz.2 (interior_maximal hsub hopen hmem)

private theorem bisector_equation {w z : ℍ} (h : dist z I = dist z w) :
    w.im*(z.re^2+z.im^2+1) = (z.re-w.re)^2 + z.im^2 + w.im^2 := by
  have e := congrArg Real.cosh h
  rw [cosh_dist',cosh_dist',I_re,I_im,sub_zero,one_pow,mul_one] at e
  field_simp [z.im_ne_zero,w.im_ne_zero] at e
  linarith only [e]

/-- Distinct-site bisectors are geodesic lines in the upper half-plane model. -/
theorem bisector_line_or_circle {w : ℍ} (hw : w ≠ I) :
    (∃ a : ℝ, ∀ z : ℍ, dist z I = dist z w → z.re = a) ∨
    (∃ a R : ℝ, 0 < R ∧ ∀ z : ℍ, dist z I = dist z w →
      (z.re-a)^2 + z.im^2 = R^2) := by
  by_cases hy : w.im = 1
  · left
    have hx : w.re ≠ 0 := by
      intro h
      apply hw
      exact UpperHalfPlane.ext (Complex.ext (h.trans I_re.symm) (hy.trans I_im.symm))
    refine ⟨w.re/2,fun z h => ?_⟩
    have e := bisector_equation h
    rw [hy] at e
    have prod : w.re * (z.re - w.re/2) = 0 := by linarith only [e]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hx)
  · right
    let t := w.im - 1
    let k := w.re/t
    have ht : t ≠ 0 := sub_ne_zero.mpr hy
    have hp : 0 < w.im*(1+k^2) := mul_pos w.im_pos (by positivity)
    refine ⟨-k,Real.sqrt (w.im*(1+k^2)),Real.sqrt_pos.mpr hp,?_⟩
    intro z h
    rw [Real.sq_sqrt hp.le]
    have e := bisector_equation h
    dsimp [k]
    field_simp [ht]
    dsimp [t]
    linear_combination (w.im-1) * e

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverHeckeDenominators.lean
section

/-!
# Denominators and congruence levels in the quaternion frame motions

The rational element of §5.2 and its inverse have denominator seven. Products
add denominator exponents, and conjugation can use the denominator twice.
Consequently the images of level `l+2a` under such conjugation land in level `l`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix BorderVNP.Hecke
open scoped Matrix

/-- Multiplying a motion and its inverse by `7^a` gives integral quaternions. -/
def Clears (g : SL) (a : ℕ) : Prop :=
  (∃ x : Order, (7:ℝ)^a • (g : Mat) = split x) ∧
    (∃ y : Order, (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split y)

/-- Inversion preserves the same denominator exponent. -/
theorem Clears.inv {g : SL} {a : ℕ} (h : Clears g a) : Clears g⁻¹ a :=
  ⟨h.2, by simpa using h.1⟩

/-- Multiplying motions adds the two denominator exponents. -/
theorem Clears.mul {g h : SL} {a b : ℕ} (hg : Clears g a) (hh : Clears h b) :
    Clears (g*h) (a+b) := by
  rcases hg with ⟨⟨s,hs⟩,⟨s',hs'⟩⟩
  rcases hh with ⟨⟨t,ht⟩,⟨t',ht'⟩⟩
  refine ⟨⟨s*t, ?_⟩, ⟨t'*s', ?_⟩⟩
  · change (7:ℝ)^(a+b) • ((g : Mat)*(h : Mat)) = _
    rw [map_mul,← hs,← ht,pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  · rw [_root_.mul_inv_rev]
    change (7:ℝ)^(a+b) • (((h⁻¹:SL):Mat)*((g⁻¹:SL):Mat)) = _
    rw [map_mul,← ht',← hs',pow_add,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm ((7:ℝ)^a)]

/-- The lattice elements and their inverses are integral. -/
theorem clears_lattice (d : ℕ) {g : SL} (hg : g ∈ (gammaSL d).range) : Clears g 0 := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨⟨u.val.val, by simp; rfl⟩, ⟨u⁻¹.val.val, ?_⟩⟩
  rw [pow_zero,one_smul,← map_inv]
  rfl

/-- The denominator of the elliptic quaternion and its conjugate is at most seven. -/
theorem clears_elliptic : Clears elliptic 1 := by
  refine ⟨⟨_, by simpa using elliptic_numerator⟩, ⟨⟨-5,0,0,-2⟩, ?_⟩⟩
  rw [pow_one]
  change (7:ℝ) • (((rotation _)⁻¹ : SL) : Mat) = _
  rw [← rotation_neg]
  have h := elliptic_numerator
  ext i j
  have he := congrArg (fun M : Mat => M i j) h
  fin_cases i <;> fin_cases j <;> simp [elliptic,rotation,split, neg_div] at he ⊢ <;> linarith

/-- The level represented in the frame group. -/
noncomputable abbrev lattice (d : ℕ) : Subgroup SL := (gammaSL d).range

private theorem split_depth (d : ℕ) (b : Order) :
    split (atDepth d b) = 1 + (7:ℝ)^d • split b := by
  simp only [atDepth,map_add,map_one,map_zsmul]
  ext i j
  simp [← Int.cast_smul_eq_zsmul ℝ]

/-- Two occurrences of the denominator suffice for conjugation of every element of
the deeper congruence subgroup. -/
theorem conjugate_lattice {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    {u : SL} (hu : u ∈ lattice (d+2*a)) : g*u*g⁻¹ ∈ lattice d := by
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hg
  obtain ⟨_, b, hb⟩ := v.property
  let x := atDepth d (s*b*t)
  have hm : split x = ((g * gammaSL (d+2*a) v * g⁻¹ : SL) : Mat) := by
    change split (atDepth d (s*b*t)) = (g : Mat) * split v.val.val * ((g⁻¹ : SL) : Mat)
    rw [hb,split_depth,split_depth,map_mul,map_mul,← hs,← ht]
    have h1 : (g : Mat) * ((g⁻¹ : SL) : Mat) = 1 := congrArg (fun a : SL => (a : Mat)) (mul_inv_cancel g)
    simp only [mul_add, add_mul, mul_one, h1, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [pow_add, two_mul, pow_add]
  have hn : norm x = 1 := by
    have hd := det_split x
    rw [hm,(g * gammaSL (d+2*a) v * g⁻¹).property] at hd
    exact_mod_cast hd.symm
  exact ⟨⟨normUnit x hn,hn,s*b*t,rfl⟩,Subtype.ext hm⟩

/-- A chosen Hecke step uses just one denominator seven. -/
theorem clears_step (i : Cosets (intersection (lattice 1) elliptic)) :
    Clears (step (lattice 1) elliptic i) 1 := by
  exact clears_elliptic.mul (clears_lattice 1 i.out.property)

/-- A motion sampled from the j-fold operator uses denominator at most `7^j`. -/
theorem clears_motion (j : ℕ) (w : Fin j → Cosets (intersection (lattice 1) elliptic)) :
    Clears (motion (step (lattice 1) elliptic) j w) j := by
  induction j with
  | zero => exact clears_lattice 1 (Subgroup.one_mem _)
  | succ j ih => exact (ih _).mul (clears_step _)

/-- The subgroup indexing the Hecke branches has finite index for a motion with denominator seven. -/
theorem finite_intersection_of_clears {g : SL} (hg : Clears g 1) :
    Finite (Cosets (intersection (lattice 1) g)) := by
  let e : gamma 1 ≃* lattice 1 := MonoidHom.ofInjective (gammaSL_injective 1)
  let S := (gamma 3).subgroupOf (gamma 1)
  have hs : S.FiniteIndex := by
    constructor
    change tileCount 3 ≠ 0
    rw [tileCount_eq 1]
    exact mul_ne_zero (by norm_num) tileCount_two_bounds.1.ne'
  have hm : (S.map e.toMonoidHom).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective S e.surjective
  have hle : S.map e.toMonoidHom ≤ intersection (lattice 1) g := by
    rintro _ ⟨a, ha, rfl⟩
    change g * gammaSL 1 a * g⁻¹ ∈ lattice 1
    apply conjugate_lattice hg 1
    exact ⟨⟨a.val,ha⟩, rfl⟩
  let : (intersection (lattice 1) g).FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

/-- Both correspondence indices for the specific quaternion are finite. -/
theorem finite_elliptic_indices :
    Finite (Cosets (intersection (lattice 1) elliptic)) ∧
      Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) :=
  ⟨finite_intersection_of_clears clears_elliptic, finite_intersection_of_clears clears_elliptic.inv⟩

/-- Any larger common denominator exponent also clears the motion. -/
theorem Clears.mono {g : SL} {a b : ℕ} (h : Clears g a) (hle : a ≤ b) : Clears g b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hc {M : Mat} {s : Order} (hs : (7:ℝ)^a • M = split s) :
      ∃ x : Order, (7:ℝ)^(a+c) • M = split x := by
    refine ⟨(7:ℤ)^c • s, ?_⟩
    rw [map_zsmul, ← hs, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, pow_add]
    push_cast
    rw [mul_comm]
  exact ⟨h.1.elim fun _ hs => hc hs, h.2.elim fun _ hs => hc hs⟩

/-- Mapping a lattice and motion through a homomorphism preserves finiteness of
the set of Hecke branches, including when the map has a central kernel. -/
theorem finite_map_branches {G P : Type*} [Group G] [Group P] (Γ : Subgroup G) (z : G)
    (p : G →* P) [Finite (Cosets (intersection Γ z))] :
    Finite (Cosets (intersection (Γ.map p) (p z))) := by
  let S := intersection Γ z
  have hq : Finite (Γ ⧸ S) := Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)
  have hs : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hm : (S.map (p.subgroupMap Γ)).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective S (p.subgroupMap_surjective Γ)
  have hle : S.map (p.subgroupMap Γ) ≤ intersection (Γ.map p) (p z) := by
    rintro _ ⟨a, ha, rfl⟩
    change p z * p a.val * (p z)⁻¹ ∈ Γ.map p
    exact ⟨z*a.val*z⁻¹,ha,by simp⟩
  let : (intersection (Γ.map p) (p z)).FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

/-- Projection from the double cover to the actual projective frame group. -/
abbrev project : SL →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ :=
  QuotientGroup.mk' (Subgroup.center SL)

/-- The integral lattice and its projective image are countable. -/
theorem countable_projective_lattice (d : ℕ) : Countable ((lattice d).map project) := by
  let : Countable Order := (QuaternionAlgebra.equivProd (2:ℤ) 0 3).injective.countable
  let : Countable Orderˣ := Units.val_injective.countable
  let : Countable (lattice d) := (gammaSL d).rangeRestrict_surjective.countable
  exact (project.subgroupMap_surjective _).countable

/-- Finite degree of both projective frame correspondences for the quaternion. -/
theorem finite_projective_indices :
    Finite (Cosets (intersection ((lattice 1).map project) (project elliptic))) ∧
    Finite (Cosets (intersection ((lattice 1).map project) (project elliptic)⁻¹)) := by
  have h₁ := finite_elliptic_indices.1
  have h₂ := finite_elliptic_indices.2
  exact ⟨finite_map_branches _ _ project, by
    rw [← map_inv]
    exact finite_map_branches _ _ project⟩

/-- Every sample in the projective frame correspondence lifts to a rational motion
with both denominators bounded by the common averaging length exponent. -/
theorem lift_projective_sample (n : ℕ)
    (s : Samples (Cosets (intersection ((lattice 1).map project) (project elliptic))) n) :
    ∃ g : SL, Clears g n ∧ project g =
      motion (step ((lattice 1).map project) (project elliptic)) s.1.val s.2 := by
  let I := Cosets (intersection ((lattice 1).map project) (project elliptic))
  have letters (i : I) : ∃ g : SL, Clears g 1 ∧
      project g = step ((lattice 1).map project) (project elliptic) i := by
    obtain ⟨v,hv,e⟩ := i.out.property
    exact ⟨elliptic*v,clears_elliptic.mul (clears_lattice 1 hv),by rw [map_mul,e]; rfl⟩
  have words (j : ℕ) (w : Fin j → I) : ∃ g : SL, Clears g j ∧ project g =
      motion (step ((lattice 1).map project) (project elliptic)) j w := by
    induction j with
    | zero => exact ⟨1, clears_lattice 1 (Subgroup.one_mem _), map_one project⟩
    | succ j ih =>
      obtain ⟨g,hg,eg⟩ := ih (Fin.tail w)
      obtain ⟨v,hv,ev⟩ := letters (w 0)
      exact ⟨g*v,hg.mul hv,by rw [map_mul,eg,ev]; rfl⟩
  obtain ⟨g,h,e⟩ := words s.1.val s.2
  exact ⟨g,h.mono (Nat.le_of_lt_succ s.1.isLt),e⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzMotion.lean
section

/-!
# The induced motion on quotient surfaces

A norm-one rational quaternion whose denominator clears at depth `a` acts by an
isometry upstairs. Its conjugation sends the input level group into the output
level group with depth loss `2a`. The induced surjection is distance-nonincreasing
and maps every sufficiently small ball isometrically onto the corresponding ball.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped MatrixGroups

/-- The surface map induced by a motion with denominator cleared by `7^a`. -/
noncomputable def surfaceMotion {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Surface (d+2*a) → Surface d :=
  Quotient.map (g • ·) (by
    intro x y h
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    exact ⟨v,by rw [hv,mul_smul,mul_smul,inv_smul_smul]⟩)

/-- Motion of a represented point is the projected isometric translate of its lift. -/
theorem surfaceMotion_project {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (x : ℍ) :
    surfaceMotion hg d (projectPoint (d+2*a) x) = projectPoint d (g • x) := rfl

/-- Every point on the shallower surface has a preimage. -/
theorem surfaceMotion_surjective {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Function.Surjective (surfaceMotion hg d) := by
  rintro ⟨x⟩
  exact ⟨projectPoint _ (g⁻¹ • x),by rw [surfaceMotion_project,smul_inv_smul]; rfl⟩

/-- Conjugating a closest representative gives a distance bound on the output surface. -/
theorem surfaceMotion_dist_le {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : Surface (d+2*a)) : dist (surfaceMotion hg d x) (surfaceMotion hg d y) ≤ dist x y := by
  induction x,y using Quotient.inductionOn₂ with
  | _ x y =>
    change orbitDistance d (g • x) (g • y) ≤ orbitDistance (d+2*a) x y
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+2*a) x y
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    have h := orbitDistance_le d (g • x) (g • y) v
    rwa [hv,mul_smul,mul_smul,inv_smul_smul,dist_smul,← hu] at h

/-- The image of a closed ball is the closed ball of the same radius. -/
theorem surfaceMotion_closedBall {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : Surface (d+2*a)) (r : ℝ) :
    surfaceMotion hg d '' Metric.closedBall x r = Metric.closedBall (surfaceMotion hg d x) r := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change surfaceMotion hg d '' Metric.closedBall (projectPoint _ x) r =
      Metric.closedBall (surfaceMotion hg d (projectPoint _ x)) r
    rw [surfaceMotion_project,← project_closedBall,← project_closedBall, image_image]
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨g • w,by change dist (g • w) (g • x) ≤ r; rwa [dist_smul],rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨g⁻¹ • w,?_,?_⟩
      · change dist (g⁻¹ • w) x ≤ r
        rw [← dist_smul g,smul_inv_smul]
        exact hw
      · change surfaceMotion hg d (projectPoint _ (g⁻¹ • w)) = projectPoint _ w
        rw [surfaceMotion_project,smul_inv_smul]

/-- At every prescribed radius, the quotient motion is isometric on each ball at
all sufficiently deep output levels. The threshold is independent of its denominator. -/
theorem eventually_surfaceMotion_isometry (r : ℝ) : ∃ l, ∀ d ≥ l,
    ∀ {g : SL} {a : ℕ} (hg : Clears g a) (o : Surface (d+2*a)),
      Isometry (fun x : Metric.closedBall o r => surfaceMotion hg d x.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd g a hg o
  induction o using Quotient.inductionOn with
  | _ o =>
    refine Isometry.of_dist_eq ?_
    intro x y
    have hin := (hl (d+2*a) (by omega) o).1
    have hout := (hl d hd (g • o)).1
    have lift (v : Metric.closedBall (projectPoint (d+2*a) o) r) :
        ∃ w ∈ Metric.closedBall o r, projectPoint (d+2*a) w = v.val :=
      (project_closedBall _ o r).ge v.2
    obtain ⟨p,hp,he⟩ := lift x
    obtain ⟨q,hq,hf⟩ := lift y
    change dist (surfaceMotion hg d x.val) (surfaceMotion hg d y.val) = dist x.val y.val
    rw [← he,← hf,surfaceMotion_project,surfaceMotion_project]
    have hp' : g • p ∈ Metric.closedBall (g • o) r := by
      change dist (g • p) (g • o) ≤ r; rwa [dist_smul]
    have hq' : g • q ∈ Metric.closedBall (g • o) r := by
      change dist (g • q) (g • o) ≤ r; rwa [dist_smul]
    exact (hout.dist_eq ⟨_,hp'⟩ ⟨_,hq'⟩).trans ((dist_smul g p q).trans (hin.dist_eq ⟨p,hp⟩ ⟨q,hq⟩).symm)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverMotionAddress.lean
section

/-!
# Moving a frame with a finite tile-address table

A denominator-`7^a` motion can consult the fixed low residue of an input tile,
move one chosen representative, and multiply the resulting frame by an integral
correction. Its correction at output depth `d` depends only on the input
address at depth `d + 2a`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

/-- Right cosets of a congruence subgroup within the base lattice. -/
abbrev Tile (d : ℕ) := Cosets ((lattice d).subgroupOf (lattice 1))

/-- Tile address of a member of the base lattice. -/
noncomputable abbrev tile (d : ℕ) (x : lattice 1) : Tile d := coset _ x

/-- The right-coset address criterion, evaluated in the real matrix group. -/
theorem tile_eq_iff (d : ℕ) (x y : lattice 1) :
    tile d x = tile d y ↔ (y:SL) * (x:SL)⁻¹ ∈ lattice d := by
  exact Quotient.eq.trans QuotientGroup.rightRel_apply

/-- Congruence levels in the real matrix group are nested. -/
theorem lattice_antitone : Antitone lattice := by
  intro i j hij x hx
  obtain ⟨u,rfl⟩ := hx
  exact ⟨⟨u.val,Cover.gamma_antitone hij u.property⟩,rfl⟩

/-- The representative from the fixed low-level table. -/
noncomputable def lowRepresentative (a : ℕ) (x : lattice 1) : lattice 1 :=
  (tile (1+2*a) x).out

/-- A finite-residue correction before passage to its output address. -/
noncomputable def correction {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) : lattice 1 :=
  ⟨g * ((x:SL) * ((lowRepresentative a x : lattice 1):SL)⁻¹) * g⁻¹,
    conjugate_lattice hg 1 <| (tile_eq_iff _ _ _).mp
      (show tile (1+2*a) (lowRepresentative a x) = tile (1+2*a) x from Quotient.out_eq _)⟩

/-- The low-level motion and the deck correction implement the same motion as the full matrix. -/
theorem correction_formula {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) :
    (correction hg x : SL) * (g * (lowRepresentative a x : SL)) = g * (x:SL) := by
  change g * ((x:SL) * (lowRepresentative a x : SL)⁻¹) * g⁻¹ * (g * (lowRepresentative a x : SL)) = _
  group

/-- The correction at output depth `d` is determined by the input residue at `d+2a`. -/
theorem correction_residue {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (x y : lattice 1) (h : tile (d+2*a) x = tile (d+2*a) y) :
    tile d (correction hg x) = tile d (correction hg y) := by
  have hr := (tile_eq_iff _ _ _).mp h
  have hl : lowRepresentative a x = lowRepresentative a y :=
    congrArg Quotient.out ((tile_eq_iff _ _ _).mpr (lattice_antitone (by omega) hr))
  apply (tile_eq_iff _ _ _).mpr
  change (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹ ∈ lattice d
  rw [hl, show (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹ =
      g*((y:SL)*(x:SL)⁻¹)*g⁻¹ from by group]
  exact conjugate_lattice hg d hr

/-- A motion implemented on addresses alone. The output is the address of the
integral correction, to be composed with the finite precomputed low-residue table. -/
noncomputable def motionAddress {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Tile (d+2*a) → Tile d :=
  Quotient.lift (fun x => tile d (correction hg x)) (fun x y h =>
    correction_residue hg hd x y (Quotient.sound h))

/-- Computing on the finite address agrees with the full representative. -/
theorem motionAddress_tile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : lattice 1) :
    motionAddress hg hd (tile (d+2*a) x) = tile d (correction hg x) := rfl

/-- The motion on a whole frame descends to the advertised level. -/
noncomputable def moveFrame {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Cosets (lattice (d+2*a)) → Cosets (lattice d) :=
  Quotient.lift (fun x => coset _ (g*x)) fun x y h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [show g*y*(g*x)⁻¹ = g*(y*x⁻¹)*g⁻¹ from by group]
    exact conjugate_lattice hg d (QuotientGroup.rightRel_apply.mp h)

/-- The lifted frame law transports every point of a network by the very same motion. -/
theorem moveFrame_tile_frame {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : lattice 1) (frame : SL) :
    moveFrame hg d (coset _ ((x:SL)*frame)) =
    coset _ ((correction hg x : SL) * ((g*(lowRepresentative a x : SL))*frame)) := by
  change coset _ (g*((x:SL)*frame)) = _
  rw [← mul_assoc (correction hg x : SL), correction_formula, mul_assoc]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzProduct.lean
section

/-!
# Placing wires in products of congruence surfaces

The host has the Riemannian ℓ² product metric, also for the quotient surfaces.
A collection of endpoint slots in a bounded ball admits a common local lift.
Different collections can use different lifts, even when two of their old sites
coincide in the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane BorderVNP.Cover.Frame BorderVNP.Epoch
open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The tiled product surface with the ℓ² metric of §6. -/
abbrev SurfaceHost (I : Type*) (l : ℕ) := PiLp 2 (fun _ : I => Surface l)

/-- Coordinatewise projection of the product universal cover. -/
def productProjection (l : ℕ) (x : HyperbolicHost I) : SurfaceHost I l :=
  WithLp.toLp 2 (fun i => projectPoint l (x i))

/-- Squared distances in the tiled host sum across the surface factors. -/
theorem surfaceHost_dist_sq {l : ℕ} (x y : SurfaceHost I l) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i)^2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Projection to the tiled product host cannot increase any wire length. -/
theorem productProjection_dist_le (l : ℕ) (x y : HyperbolicHost I) :
    dist (productProjection l x) (productProjection l y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ dist_nonneg (dist_projectPoint_le l (x i) (y i)) 2)

/-- Each quotient point admits a lift realizing exactly its distance to a fixed lifted center. -/
theorem productProjection_closest_lift {l : ℕ} (o : HyperbolicHost I) (x : SurfaceHost I l) :
    ∃ y : HyperbolicHost I, productProjection l y = x ∧ dist o y = dist (productProjection l o) x := by
  have hc (i : I) : ∃ p : ℍ, projectPoint l p = x i ∧ dist (o i) p = dist (projectPoint l (o i)) (x i) := by
    obtain ⟨q,hq⟩ : ∃ q : ℍ, projectPoint l q = x i := Quotient.exists_rep (x i)
    obtain ⟨u,hu⟩ := orbitDistance_attained l (o i) q
    refine ⟨gammaSL l u • q,(Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)).trans hq,?_⟩
    rw [← hq]
    exact hu.symm
  choose p hp he using hc
  let y : HyperbolicHost I := WithLp.toLp 2 p
  refine ⟨y,PiLp.ext hp,?_⟩
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,host_dist_sq,surfaceHost_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (he i))

/-- The product projection eventually preserves distances throughout every fixed-radius ball. -/
theorem eventually_productProjection_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : HyperbolicHost I,
    Isometry (fun z : Metric.closedBall o r => productProjection d z.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productProjection d x.val) (productProjection d y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le x.val o i).trans x.2
  have hy : y.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le y.val o i).trans y.2
  exact ((hl d hd (o i)).1.dist_eq ⟨_,hx⟩ ⟨_,hy⟩)

/-- A whole seed's endpoint slots in one ball have simultaneous lifts preserving all pair
distances. The lift is local to that seed. -/
theorem eventually_lift_slots (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ (o : HyperbolicHost I)
    {P : Type*} (x : P → SurfaceHost I d),
    (∀ i, dist (x i) (productProjection d o) ≤ r) →
    ∃ y : P → HyperbolicHost I, (∀ i, productProjection d (y i) = x i) ∧
      (∀ i, dist (y i) o = dist (x i) (productProjection d o)) ∧
      ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) r
  refine ⟨l,?_⟩
  intro d hd o P x hx
  choose y hp he using (fun i => productProjection_closest_lift o (x i))
  have hball (i : P) : y i ∈ Metric.closedBall o r := by
    change dist (y i) o ≤ r
    rw [dist_comm,he,dist_comm]
    exact hx i
  refine ⟨y,hp,fun i => by simpa only [dist_comm (y i) o,dist_comm (x i) (productProjection d o)] using he i,?_⟩
  intro i j
  rw [← hp i,← hp j]
  exact ((hl d hd o).dist_eq ⟨y i,hball i⟩ ⟨y j,hball j⟩).symm

/-- Product motion with a prescribed permutation of the surface factors. -/
noncomputable def productMotion {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (x : SurfaceHost I (d+2*a)) : SurfaceHost I d :=
  WithLp.toLp 2 (fun i => surfaceMotion (hg i) d (x (e i)))

/-- Whole-network product motion is globally distance-nonincreasing, including factor permutations. -/
theorem productMotion_dist_le {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a)
    (x y : SurfaceHost I (d+2*a)) : dist (productMotion d e hg x) (productMotion d e hg y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  calc
    _ ≤ ∑ i, dist (x (e i)) (y (e i))^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ dist_nonneg (surfaceMotion_dist_le (hg i) d _ _) 2)
    _ = _ := e.sum_comp (fun j => dist (x j) (y j)^2)

/-- Whole-network motions preserve distances on every prescribed ball at sufficiently large
levels, uniformly over motions and permutations. -/
theorem eventually_productMotion_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ {a : ℕ} (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (o : SurfaceHost I (d+2*a)),
    Isometry (fun z : Metric.closedBall o r => productMotion d e hg z.val) := by
  obtain ⟨l,hl⟩ := eventually_surfaceMotion_isometry r
  refine ⟨l,?_⟩
  intro d hd a e g hg o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productMotion d e hg x.val) (productMotion d e hg y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  rw [← e.sum_comp (fun j => dist (x.val j) (y.val j)^2)]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val (e i) ∈ Metric.closedBall (o (e i)) r := (PiLp.dist_apply_le x.val o (e i)).trans x.2
  have hy : y.val (e i) ∈ Metric.closedBall (o (e i)) r := (PiLp.dist_apply_le y.val o (e i)).trans y.2
  exact (hl d hd (hg i) (o (e i))).dist_eq ⟨_,hx⟩ ⟨_,hy⟩

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzCovering.lean
section

/-!
# The covering property at every positive output level

A fixed level has a strictly positive local injectivity radius at each point:
only finitely many units move that point a distance at most one, and none of the
nonidentity units fix it. The surjective quaternion motion is locally isometric,
open, and (between compact surfaces) a topological covering map.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane Topology BorderVNP.Cover.Frame

private theorem positive_displacement (l : ℕ) (o : ℍ) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : gamma (l+1), u ≠ 1 → t ≤ dist (gammaSL (l+1) u • o) o := by
  classical
  let f (u : gamma (l+1)) := dist (gammaSL (l+1) u • o) o
  have hf := finite_movers (l+1) (isCompact_singleton (x := o)) (ProperSpace.isCompact_closedBall o 1)
  let s := hf.toFinset.erase 1
  let t := insert (1 : ℝ) (s.image f)
  have h1 : (1 : ℝ) ∈ t := Finset.mem_insert_self _ _
  have hne : t.Nonempty := ⟨1,h1⟩
  have hpos (y : ℝ) (hy : y ∈ t) : 0 < y := by
    rcases Finset.mem_insert.mp hy with rfl|hs
    · norm_num
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
      exact dist_pos.mpr (fun h => (Finset.mem_erase.mp hu).1 (eq_one_of_fix u o h))
  refine ⟨t.min' hne,hpos _ (t.min'_mem hne),?_⟩
  intro u hu
  by_cases h : f u ≤ 1
  · have hmem : u ∈ s := Finset.mem_erase.mpr ⟨hu,hf.mem_toFinset.mpr ⟨gammaSL (l+1) u • o,
        ⟨o,rfl,rfl⟩,h⟩⟩
    exact t.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
  · exact (t.min'_le _ h1).trans (le_of_not_ge h)

/-- Each point of each positive level has a ball lifted isometrically from the plane. -/
theorem exists_isometry_projectPoint (l : ℕ) (o : ℍ) : ∃ r : ℝ, 0 < r ∧
    Isometry (fun z : Metric.closedBall o r => projectPoint (l+1) z.val) := by
  obtain ⟨t,ht,hm⟩ := positive_displacement l o
  refine ⟨t/5,by positivity,Isometry.of_dist_eq ?_⟩
  intro x y
  change orbitDistance (l+1) x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  obtain ⟨u,hu⟩ := orbitDistance_attained (l+1) x.val y.val
  rw [hu]
  by_cases h : u = 1
  · simp [h]
  · by_contra! hc
    have hx : dist x.val o ≤ t/5 := x.2
    have hy : dist y.val o ≤ t/5 := y.2
    have hxy := dist_triangle x.val o y.val
    rw [dist_comm o y.val] at hxy
    have hmove := dist_triangle (gammaSL (l+1) u • o) (gammaSL (l+1) u • y.val) o
    rw [dist_smul,dist_comm o y.val] at hmove
    have hshort := dist_triangle (gammaSL (l+1) u • y.val) x.val o
    rw [dist_comm (gammaSL (l+1) u • y.val) x.val] at hshort
    linarith [hm _ h]

/-- The induced motion is a local isometry at every positive output level. -/
theorem surfaceMotion_local_isometry {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (o : Surface (d+1+2*a)) : ∃ r : ℝ, 0 < r ∧
    Isometry (fun z : Metric.closedBall o r => surfaceMotion hg (d+1) z.val) := by
  induction o using Quotient.inductionOn with
  | _ o =>
    obtain ⟨r,hr,hiso⟩ := exists_isometry_projectPoint d (g • o)
    refine ⟨r,hr,Isometry.of_dist_eq ?_⟩
    intro x y
    obtain ⟨p,hp,he⟩ := (project_closedBall _ o r).ge x.property
    obtain ⟨q,hq,hf⟩ := (project_closedBall _ o r).ge y.property
    change dist (surfaceMotion hg (d+1) x.val) (surfaceMotion hg (d+1) y.val) = dist x.val y.val
    refine le_antisymm (surfaceMotion_dist_le _ _ _ _) ?_
    rw [← he,← hf,surfaceMotion_project,surfaceMotion_project]
    have hp' : g • p ∈ Metric.closedBall (g • o) r := by change dist (g • p) (g • o) ≤ r; rwa [dist_smul]
    have hq' : g • q ∈ Metric.closedBall (g • o) r := by change dist (g • q) (g • o) ≤ r; rwa [dist_smul]
    exact (dist_projectPoint_le _ _ _).trans_eq ((dist_smul g p q).symm.trans
      (hiso.dist_eq ⟨_,hp'⟩ ⟨_,hq'⟩).symm)

/-- The induced quotient motion is open at every level. -/
theorem surfaceMotion_open {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    IsOpenMap (surfaceMotion hg d) := by
  intro s hs
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hsr⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨r/2,half_pos hr,?_⟩
  intro z hz
  have hm := (surfaceMotion_closedBall hg d x (r/2)).ge (Metric.ball_subset_closedBall hz)
  obtain ⟨w,hw,rfl⟩ := hm
  exact ⟨w,hsr ((Metric.closedBall_subset_ball (half_lt_self hr)) hw),rfl⟩

/-- The local isometries define an actual covering map of compact surfaces. -/
theorem surfaceMotion_covering {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    IsCoveringMap (surfaceMotion hg (d+1)) := by
  have hc : Continuous (surfaceMotion hg (d+1)) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    simpa using surfaceMotion_dist_le hg (d+1)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨r,hr,hi⟩ := surfaceMotion_local_isometry hg d x
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ ((surfaceMotion_open hg (d+1)).domRestrict Metric.isOpen_ball)⟩
  intro u v he
  have h := hi.injective (a₁ := ⟨u.val,Metric.ball_subset_closedBall u.2⟩)
    (a₂ := ⟨v.val,Metric.ball_subset_closedBall v.2⟩) he
  exact Subtype.ext (congrArg (fun w : Metric.closedBall x r => w.val) h)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochQuotientMidpoint.lean
section

/-! # Midpoints of actual quotient wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Epoch

variable {I : Type*} [Fintype I]

/-- Every product-surface endpoint pair admits a genuine distance midpoint,
including zero-length feeders and pairs separated by a nontrivial deck move. -/
theorem exists_surface_midpoint {d : ℕ} (x y : SurfaceHost I d) :
    ∃ u : SurfaceHost I d, dist u x = dist x y / 2 ∧ dist u y = dist x y / 2 := by
  by_cases h : x = y
  · subst y; exact ⟨x,by simp,by simp⟩
  obtain ⟨a,ha,_⟩ := productProjection_closest_lift (productChart (0 : PiLp 2 (fun _ : I => ℂ))) x
  obtain ⟨b,hb,hd⟩ := productProjection_closest_lift a y
  rw [ha] at hd
  have hab : a ≠ b := fun he => h (ha.symm.trans ((congrArg _ he).trans hb))
  obtain ⟨c,v,hv,hl,hr⟩ := exists_product_midpoint_line a b hab
  let z := shiftTo c (productLine v 0)
  have hz (t : ℝ) : dist z (shiftTo c (productLine v t)) = |t| := by
    rw [shiftTo_isometry c |>.dist_eq,dist_productLine,zero_sub,abs_neg,hv,mul_one]
  have da : dist (productProjection d z) x ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d a) := by rw [ha]
      _ ≤ dist z a := productProjection_dist_le d z a
      _ = dist x y / 2 := by rw [← hl,hz,abs_neg,abs_of_nonneg (by positivity),hd]
  have db : dist (productProjection d z) y ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d b) := by rw [hb]
      _ ≤ dist z b := productProjection_dist_le d z b
      _ = dist x y / 2 := by rw [← hr,hz,abs_of_nonneg (by positivity),hd]
  have tri := dist_triangle x (productProjection d z) y
  rw [dist_comm x (productProjection d z)] at tri
  exact ⟨productProjection d z,by linarith only [da,db,tri],by linarith only [da,db,tri]⟩

/-- A fixed midpoint for each quotient endpoint pair. -/
noncomputable def surfaceMidpoint {d : ℕ} (x y : SurfaceHost I d) :=
  (exists_surface_midpoint x y).choose

/-- Both incident half-lengths of the chosen midpoint. -/
theorem surfaceMidpoint_dist {d : ℕ} (x y : SurfaceHost I d) :
    dist (surfaceMidpoint x y) x = dist x y / 2 ∧ dist (surfaceMidpoint x y) y = dist x y / 2 :=
  (exists_surface_midpoint x y).choose_spec

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverHeckeCorrespondenceDomain.lean
section

/-!
# Fundamental domains for the two finite covering maps

Given a tile with boundary representatives already assigned as in §5.1, taking
one translated copy for each right coset gives a fundamental domain for the
smaller group. Conjugation gives the second domain in the Hecke correspondence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] (Γ : Subgroup G)

/-- Boundary ties are resolved so that every orbit meets the chosen domain exactly once. -/
def ExactTile (D : Set G) : Prop := ∀ x : G, ∃! a : Γ, (a : G) * x ∈ D

/-- The domain for a subgroup is assembled from translates indexed by its right cosets. -/
noncomputable def expandedTile (S : Subgroup Γ) (D : Set G) : Set G :=
  ⋃ i : Cosets S, (i.out : G) • D

private theorem mem_expanded (S : Subgroup Γ) (D : Set G) (x : G) :
    x ∈ expandedTile Γ S D ↔ ∃ i : Cosets S, (i.out : G)⁻¹ * x ∈ D := by
  simp [expandedTile, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- The translates making up the expanded domain are disjoint as sets. -/
theorem disjoint_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) :
    Pairwise (fun i j : Cosets S => Disjoint ((i.out : G) • D) ((j.out : G) • D)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hi hj
  have e : i.out⁻¹ = j.out⁻¹ := (hd x).unique hi hj
  exact hij (Quotient.out_injective (inv_inj.mp e))

/-- The expanded domain has a unique representative for the action of the smaller group. -/
theorem exact_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) (x : G) :
    ∃! h : S, ((h : Γ) : G) * x ∈ expandedTile Γ S D := by
  obtain ⟨a, ha, hu⟩ := hd x
  let i := coset S a⁻¹
  have hi : i.out * a ∈ S := by
    have e : coset S a⁻¹ = coset S i.out := (Quotient.out_eq i).symm
    simpa using QuotientGroup.rightRel_apply.mp (Quotient.exact e)
  let h : S := ⟨i.out * a, hi⟩
  refine ⟨h, (mem_expanded Γ S D _).mpr ⟨i, ?_⟩, ?_⟩
  · change (i.out : G)⁻¹ * (((i.out : G) * a) * x) ∈ D
    simpa [mul_assoc] using ha
  · intro k hk
    obtain ⟨j, hj⟩ := (mem_expanded Γ S D _).mp hk
    have he : j.out⁻¹ * (k : Γ) = a := hu _ (by simpa [mul_assoc] using hj)
    have hkj : (k : Γ) = j.out * a := by rw [← he]; simp
    have hji : j = i := by
      rw [← Quotient.out_eq j]
      apply Eq.symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simp [← hkj]
    apply Subtype.ext
    simpa [h, hji] using hkj

variable [MeasurableSpace G] [MeasurableMul₂ G]

/-- The expanded domain is Borel whenever the chosen tile is Borel. -/
theorem measurableSet_expandedTile (S : Subgroup Γ) [Countable (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) : MeasurableSet (expandedTile Γ S D) :=
  MeasurableSet.iUnion fun _ => hD.const_smul _

/-- The expanded domain is a measure-theoretic fundamental domain. -/
theorem fundamental_expandedTile (S : Subgroup Γ) [Countable (Cosets S)] {D : Set G}
    (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain S (expandedTile Γ S D) μ :=
  IsFundamentalDomain.mk' (measurableSet_expandedTile Γ S hD).nullMeasurableSet
    (exact_expandedTile Γ S hd)

/-- Conjugation identifies the two intersection subgroups. -/
def conjugateIndex (z : G) : intersection Γ z ≃* intersection Γ z⁻¹ where
  toFun h := ⟨⟨z * ((h : Γ) : G) * z⁻¹, h.property⟩, by
    change z⁻¹ * (z * ((h : Γ) : G) * z⁻¹) * z⁻¹⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  invFun h := ⟨⟨z⁻¹ * ((h : Γ) : G) * z, by
    have hp := h.property
    change z⁻¹ * ((h : Γ) : G) * z⁻¹⁻¹ ∈ Γ at hp
    rwa [inv_inv] at hp⟩, by
    change z * (z⁻¹ * ((h : Γ) : G) * z) * z⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  left_inv h := by ext; change z⁻¹ * (z * _ * z⁻¹) * z = _; simp [mul_assoc]
  right_inv h := by ext; change z * (z⁻¹ * _ * z) * z⁻¹ = _; simp [mul_assoc]
  map_mul' a b := by ext; change z * (_ * _) * z⁻¹ = (z * _ * z⁻¹) * (z * _ * z⁻¹); simp [mul_assoc]

/-- Translating the domain by `z` turns a domain for `H` into one for `z H z⁻¹`. -/
theorem fundamental_translatedTile (z : G) [Countable (Cosets (intersection Γ z))]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain (intersection Γ z⁻¹) (z • expandedTile Γ (intersection Γ z) D) μ := by
  apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ _ hD).const_smul z).nullMeasurableSet
  intro x
  obtain ⟨a, ha, hu⟩ := exact_expandedTile Γ (intersection Γ z) hd (z⁻¹ * x)
  let e := conjugateIndex Γ z
  have he (b : intersection Γ z) :
      e b • x ∈ z • expandedTile Γ (intersection Γ z) D ↔
        ((b : Γ) : G) * (z⁻¹ * x) ∈ expandedTile Γ (intersection Γ z) D := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change z⁻¹ * ((z * _ * z⁻¹) * x) ∈ _ ↔ _
    simp [mul_assoc]
  refine ⟨e a, (he a).mpr ha, ?_⟩
  intro b hb
  obtain ⟨b, rfl⟩ := e.surjective b
  exact congrArg e (hu b ((he b).mp hb))

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzTile.lean
section

/-!
# Measurable fundamental tiles for the frame action

A compact window meets every orbit, and the window contains only finitely many
representatives of a given orbit. Taking the lexicographically least matrix in
each such finite set produces a bounded Borel tile with exact boundary choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set MeasureTheory
open scoped MatrixGroups

/-- The Borel σ-algebra on the real frame group. -/
local instance frameMeasurableSpace : MeasurableSpace SL(2,ℝ) := borel _
/-- The frame-group measurable structure is its topological Borel structure. -/
local instance frameBorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

/-- Countability of the integral quaternion group follows from its four integer coordinates. -/
instance countableGamma (l : ℕ) : Countable (gamma l) := by
  apply Function.Injective.countable (f := fun u : gamma l => QuaternionAlgebra.equivTuple 2 0 3 u.val.val)
  exact (QuaternionAlgebra.equivTuple 2 0 3).injective.comp
    (Units.val_injective.comp Subtype.val_injective)

private def rankMatrix (g : SL(2,ℝ)) : ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (g 0 0,toLex (g 0 1,toLex (g 1 0,g 1 1)))

private theorem rankMatrix_inj : Function.Injective rankMatrix := by
  intro g h he
  apply Subtype.ext
  have e : (g 0 0,(g 0 1,(g 1 0,g 1 1))) = (h 0 0,(h 0 1,(h 1 0,h 1 1))) := he
  simp only [Prod.mk.injEq] at e
  ext i j; fin_cases i <;> fin_cases j
  exacts [e.1,e.2.1,e.2.2.1,e.2.2.2]

private theorem rank_le_measurable (a : SL(2,ℝ)) :
    MeasurableSet {g : SL(2,ℝ) | rankMatrix g ≤ rankMatrix (a*g)} := by
  have hlt (i j : Fin 2) : MeasurableSet {g : SL(2,ℝ) | g i j < (a*g) i j} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have heq (i j : Fin 2) : MeasurableSet {g : SL(2,ℝ) | g i j = (a*g) i j} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hle : MeasurableSet {g : SL(2,ℝ) | g 1 1 ≤ (a*g) 1 1} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  simp only [rankMatrix,Prod.Lex.toLex_le_toLex]
  exact (hlt 0 0).union ((heq 0 0).inter ((hlt 0 1).union ((heq 0 1).inter
    ((hlt 1 0).union ((heq 1 0).inter hle)))))

private theorem finite_window (l : ℕ) {K : Set SL(2,ℝ)} (hK : IsCompact K) (g : SL(2,ℝ)) :
    {u : gamma l | gammaSL l u * g ∈ K}.Finite := by
  let L := (fun a : SL(2,ℝ) => (a*g⁻¹).val) '' K
  have hL : IsCompact L := hK.image (by fun_prop)
  let v (u : gamma l) := u.val.val
  have hi : Function.Injective v := Units.val_injective.comp Subtype.val_injective
  apply ((split_preimage_compact_finite hL).preimage hi.injOn).subset
  intro u hu
  refine ⟨gammaSL l u*g,hu,?_⟩
  change (gammaSL l u*g*g⁻¹).val = (gammaSL l u).val
  rw [mul_inv_cancel_right]

/-- A bounded Borel fundamental set for the actual right cosets of each quaternion level group. -/
theorem exists_measurable_frame_tile (l : ℕ) :
    ∃ K D : Set SL(2,ℝ), IsCompact K ∧ D ⊆ K ∧ MeasurableSet D ∧
      BorderVNP.Hecke.ExactTile (frameGroup l) D := by
  classical
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  let D := {g : SL(2,ℝ) | g ∈ K ∧ ∀ u : gamma l,
    gammaSL l u*g ∈ K → rankMatrix g ≤ rankMatrix (gammaSL l u*g)}
  refine ⟨K,D,hK,fun _ h => h.1,?_,?_⟩
  · change MeasurableSet (K ∩ {g : SL(2,ℝ) | ∀ u : gamma l, _})
    apply hK.isClosed.measurableSet.inter
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    change MeasurableSet {g : SL(2,ℝ) | g ∈ (fun z => gammaSL l u*z) ⁻¹' K →
      rankMatrix g ≤ rankMatrix (gammaSL l u*g)}
    rw [show {g : SL(2,ℝ) | g ∈ (fun z => gammaSL l u*z) ⁻¹' K →
      rankMatrix g ≤ rankMatrix (gammaSL l u*g)} =
      ((fun z => gammaSL l u*z) ⁻¹' K)ᶜ ∪ {g | rankMatrix g ≤ rankMatrix (gammaSL l u*g)} by
        ext; simp [imp_iff_not_or]]
    exact ((hK.isClosed.preimage (by fun_prop)).measurableSet.compl).union (rank_le_measurable _)
  · intro g
    let s := (finite_window l hK g).toFinset
    obtain ⟨j,hj⟩ := hmeet g
    have hs : s.Nonempty := ⟨j,(finite_window l hK g).mem_toFinset.mpr hj⟩
    obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun u => rankMatrix (gammaSL l u*g)) hs
    have hD : gammaSL l u*g ∈ D := by
      refine ⟨(finite_window l hK g).mem_toFinset.mp hu,?_⟩
      intro v hv
      have hmem : v*u ∈ s := (finite_window l hK g).mem_toFinset.mpr
        (by change gammaSL l (v*u)*g ∈ K; simpa only [map_mul,mul_assoc] using hv)
      simpa only [map_mul,mul_assoc] using hmin _ hmem
    refine ⟨⟨gammaSL l u,u,rfl⟩,hD,?_⟩
    rintro ⟨a,v,rfl⟩ hv
    change gammaSL l v*g ∈ D at hv
    have huv := hD.2 (v*u⁻¹)
    have hvu := hv.2 (u*v⁻¹)
    simp only [map_mul,map_inv,mul_assoc,inv_mul_cancel_left] at huv hvu
    exact Subtype.ext (mul_right_cancel (rankMatrix_inj (le_antisymm (hvu hD.1) (huv hv.1))))

end Cover

end BorderVNP
end Computability
end OAI

end
