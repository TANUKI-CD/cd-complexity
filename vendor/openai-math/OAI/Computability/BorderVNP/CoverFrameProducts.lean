-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.FiniteEvaluatorHistories
import OAI.Computability.BorderVNP.PackedDirectoryBudget
import OAI.Computability.BorderVNP.CoverLorentzTile
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import Mathlib.MeasureTheory.Measure.Haar.Basic
import OAI.Computability.BorderVNP.ParseBatchVerifierCountRanks
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import OAI.Computability.BorderVNP.PackedCuts
import OAI.Computability.BorderVNP.CrossingCellBox
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

-- OAI/Computability/BorderVNP/DiagonalExternalFreeGroups.lean
section

/-! # The real literal and pin fields as one public word per team and grid tile

The coordinate includes the gap occupied by the exterior fields. The sparse
delivery writer and the unchanged local factors use the same position inside
the site's input word. Unused positions may take arbitrary values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Packing.Directory Function

variable {R r w link V g : ℕ}

/-- One surviving input word per team and original site, in team-major order. -/
abbrev FreeBlock (R V : ℕ) := Fin (R+1) × Fin V

/-- Original public row and slot within the team, including exterior fields. -/
def teamOrdinal (p : PublicPort R r w link) : Fin (r*(2*w+R*link)) := finProdFinEquiv p.2

/-- The numerical slot in a team's processor array. -/
theorem teamOrdinal_val (p : PublicPort R r w link) :
    (teamOrdinal p).val = p.2.1.val*(2*w+R*link)+p.2.2.val := by
  simp only [teamOrdinal,finProdFinEquiv_apply_val]
  ac_rfl

/-- Split a team's original processor ordinals at the grid site block boundaries. -/
def publicLane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) :
    PublicPort R r w link ↪ Σ _ : FreeBlock R V, Fin g where
  toFun p :=
    let a := (teamOrdinal p).val
    ⟨(p.1,⟨a/g,(Nat.div_lt_iff_lt_mul hg).mpr ((teamOrdinal p).isLt.trans_le room)⟩),
      ⟨a%g,Nat.mod_lt _ hg⟩⟩
  inj' := by
    intro p q h
    have ht := congrArg (fun a : Σ _ : FreeBlock R V, Fin g => a.1.1) h
    have hs := congrArg (fun a : Σ _ : FreeBlock R V, Fin g => a.1.2.val*g+a.2.val) h
    change (teamOrdinal p).val/g*g+(teamOrdinal p).val%g =
      (teamOrdinal q).val/g*g+(teamOrdinal q).val%g at hs
    simp only [Nat.div_add_mod'] at hs
    exact Prod.ext ht (finProdFinEquiv.injective (Fin.ext hs))

/-- The literal and pin slots alone are injected into the same padded site words. -/
def freeLane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) :
    FreePort R r w ↪ Σ _ : FreeBlock R V, Fin g :=
  (Embedding.inl.trans (publicPortEquiv R r w link).toEmbedding).trans (publicLane hg room)

/-- The literal and the additional pin field select the physical offsets used by
the native placement writer. -/
def freeFieldOrdinal (p : Fin r) (f : Fin 2) (j : Fin w) (R link : ℕ) :=
  p.val*(2*w+R*link)+f.val*(w+R*link)+j.val

/-- The free port selected by the placement writer's field index. -/
def fromField (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) : FreePort R r w :=
  (t,p,if f=0 then .inl j else .inr j)

/-- The actual ordinal has the original processor offset, even when its site
contains both exterior and free fields. -/
theorem fromField_ordinal (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) (link : ℕ) :
    (teamOrdinal (publicPortEquiv R r w link (.inl (fromField t p f j)))).val =
      freeFieldOrdinal p f j R link := by
  rw [teamOrdinal_val]
  fin_cases f <;> simp [fromField,freeFieldOrdinal,publicPortEquiv_literal,publicPortEquiv_pin,Nat.add_assoc]

/-- Team, site and lane of either field, in the stable row-major storage order. -/
theorem freeLane_field (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    let a := freeLane hg room (fromField t p f j)
    a.1.1 = t ∧ a.1.2.val = freeFieldOrdinal p f j R link/g ∧ a.2.val = freeFieldOrdinal p f j R link%g := by
  refine ⟨?_,?_,?_⟩
  · change (publicPortEquiv R r w link (.inl (fromField t p f j))).1 = t
    fin_cases f <;> simp [fromField,publicPortEquiv_literal,publicPortEquiv_pin]
  · exact congrArg (· /g) (fromField_ordinal t p f j link)
  · exact congrArg (· %g) (fromField_ordinal t p f j link)

/-- Fill only the addressed free coordinates. The exterior and trailing padding lanes
retain their chosen initial values. -/
noncomputable def fillFree (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) :
    Crossing.Ports (fun _ : FreeBlock R V => g) :=
  fun a j => Function.extend (freeLane hg room) input unused ⟨a,j⟩

/-- Restricting the grouped words recovers every individual literal and pin bit. -/
theorem fillFree_read (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (input : FreePort R r w → Bool) (unused : (Σ _ : FreeBlock R V, Fin g) → Bool) (p : FreePort R r w) :
    let a := freeLane hg room p
    fillFree hg room input unused a.1 a.2 = input p :=
  (freeLane hg room).injective.extend_apply ..

/-- Directory dimensions of the two free fields, with one supplied word per original
team and site and the real processor spacing. -/
def freeDirectory (R r w link V g entries desc : ℕ) : Packing.Directory.Layout :=
  { teams := R+1, processors := r, literal := w, link := link, fields := 2, sites := V,
    block := g, entries := entries, description := desc }

/-- Every physical free lane belongs to an actual emitted delivery. The receiver
reads its group's cell-local base plus exactly the surviving lane number. -/
theorem freeLane_delivered (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) (entries desc : ℕ)
    (pp lp : ℕ → ℕ × ℕ) (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin w) :
    let D := freeDirectory R r w link V g entries desc
    let a := freeLane hg room (fromField t p f j)
    let dest := lp (a.1.1.val*V+a.1.2.val)
    ∃ row ∈ D.directory pp lp, ∃ off < row.width, row.team = t.val ∧ row.processor = p.val ∧
      row.field = f.val ∧ row.offset+off = j.val ∧ row.cell = dest.1 ∧ row.slot+off = dest.2+a.2.val := by
  intro D a dest
  obtain ⟨team,site,lane⟩ := freeLane_field hg room t p f j
  change a.1.1 = t at team
  change a.1.2.val = _ at site
  change a.2.val = _ at lane
  dsimp only [dest]
  rw [team,site,lane]
  exact D.live_delivered pp lp t p f hg j

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverHeckeCorrespondenceHaar.lean
section

/-!
# Haar stationarity of the finite Hecke correspondence

For a Borel tile with boundary choices, the normalized quotient Haar measure is
the image of ambient Haar restricted to the tile. The integral comparison uses
the two explicit domains for the subgroup conjugated by `z`; it does not
require measure preservation of any individual branch on the base quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Finset Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (μ : Measure G) [μ.IsMulLeftInvariant]

private theorem integral_expanded (S : Subgroup Γ) [Fintype (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (f : G → ℝ≥0∞) :
    ∫⁻ x in expandedTile Γ S D, f x ∂μ =
      ∑ i : Cosets S, ∫⁻ x in D, f ((i.out : G) * x) ∂μ := by
  rw [expandedTile, lintegral_iUnion (fun i : Cosets S => hD.const_smul (i.out : G))
    (disjoint_expandedTile Γ S hd), tsum_fintype]
  apply sum_congr rfl
  intro i _
  exact ((measurePreserving_smul (i.out : G) μ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul _) f D).symm

variable (z : G) [Countable Γ] [Fintype (Cosets (intersection Γ z))]
    [Fintype (Cosets (intersection Γ z⁻¹))]

private theorem integral_correspondence {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (f : G → ℝ≥0∞) (hf : ∀ (a : Γ) x, f ((a : G) * x) = f x) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (step Γ z i * x) ∂μ =
      (Fintype.card (Cosets (intersection Γ z⁻¹)) : ℝ≥0∞) * ∫⁻ x in D, f x ∂μ := by
  let E := expandedTile Γ (intersection Γ z) D
  let E' := expandedTile Γ (intersection Γ z⁻¹) D
  have hi := integral_expanded Γ μ (intersection Γ z) hD hd (fun x => f (z * x))
  have ht : ∫⁻ x in E, f (z * x) ∂μ = ∫⁻ x in z • E, f x ∂μ :=
    (measurePreserving_smul z μ).setLIntegral_comp_emb (measurableEmbedding_const_smul _) f E
  have he : ∫⁻ x in z • E, f x ∂μ = ∫⁻ x in E', f x ∂μ :=
    (fundamental_translatedTile Γ z hD hd μ).setLIntegral_eq
      (fundamental_expandedTile Γ _ hD hd μ) f (fun a x => hf a.val x)
  have hj := integral_expanded Γ μ (intersection Γ z⁻¹) hD hd f
  simpa [step, mul_assoc, hf, E, E', nsmul_eq_mul] using hi.symm.trans (ht.trans (he.trans hj))

/-- Conjugate subgroups in the Hecke correspondence have equal indices in the lattice.
Here the ambient Haar measure is scaled to assign mass one to the base tile. -/
theorem card_intersection_inv {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) :
    Fintype.card (Cosets (intersection Γ z)) = Fintype.card (Cosets (intersection Γ z⁻¹)) := by
  have h := integral_correspondence Γ μ z hD hd (fun _ => 1) (fun _ _ => rfl)
  simpa [hn] using h

/-- Integrating the unnormalized Hecke sum over a fundamental domain multiplies the
integral of a nonnegative observable by the covering index. -/
theorem stationary_branch_integrals {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) (f : Cosets Γ → ℝ≥0∞) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (branch Γ z x i) ∂μ =
      (Fintype.card (Cosets (intersection Γ z)) : ℝ≥0∞) * ∫⁻ x in D, f (coset Γ x) ∂μ := by
  simp_rw [branch_step]
  rw [card_intersection_inv Γ μ z hD hd hn]
  apply integral_correspondence Γ μ z hD hd (fun x => f (coset Γ x))
  intro a x
  apply congrArg f
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp

/-- The Haar measure on the frame quotient obtained from a fundamental tile. -/
noncomputable def tileHaar (D : Set G) : Measure (Cosets Γ) :=
  (μ.restrict D).map (coset Γ)

/-- The finite branch images of a tile, counted with multiplicity, give exactly
the index times the quotient Haar measure. -/
theorem sum_map_branches {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) :
    ∑ i : Cosets (intersection Γ z), (μ.restrict D).map (fun x => branch Γ z x i) =
      Fintype.card (Cosets (intersection Γ z)) • tileHaar Γ μ D := by
  ext A hA
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hb (i : Cosets (intersection Γ z)) : Measurable (fun x => branch Γ z x i) := by
    simp_rw [branch_step]
    exact hc.comp (measurable_const_mul _)
  have hm := stationary_branch_integrals Γ μ z hD hd hn (A.indicator (fun _ => 1))
  have measure_preimage (g : G → Cosets Γ) (hg : Measurable g) :
      (∫⁻ x in D, A.indicator (fun _ => (1 : ℝ≥0∞)) (g x) ∂μ) =
        μ.restrict D (g ⁻¹' A) := by
    have eqfn : (fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (g x)) =
        (g ⁻¹' A).indicator (fun _ => 1) := by
      ext x
      by_cases h : g x ∈ A <;> simp [Set.indicator, h]
    rw [eqfn, lintegral_indicator (hA.preimage hg)]
    simp
  rw [measure_preimage (coset Γ) hc] at hm
  simp_rw [measure_preimage (fun x => branch Γ z x _) (hb _)] at hm
  simpa [Measure.finsetSum_apply, Measure.map_apply, hb, hc, hA, tileHaar, Measure.smul_apply,
    nsmul_eq_mul] using hm

/-- Haar stationarity for the actual normalized real Hecke operator. -/
theorem integral_average {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) (f : Cosets Γ → ℝ) (hf : Measurable f)
    (hi : Integrable f (tileHaar Γ μ D)) :
    ∫ x, average Γ z f x ∂(tileHaar Γ μ D) = ∫ x, f x ∂(tileHaar Γ μ D) := by
  let I := Cosets (intersection Γ z)
  let ψ (i : I) (x : G) := branch Γ z x i
  let ν (i : I) := (μ.restrict D).map (ψ i)
  let m := tileHaar Γ μ D
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hψ (i : I) : Measurable (ψ i) := by
    simp only [ψ, branch_step]
    exact hc.comp (measurable_const_mul _)
  have hmeas : Measurable (average Γ z f) := by
    apply measurable_from_quotient.mpr
    change Measurable (fun x => (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x))
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => hf.comp (hψ i)))
  have hsum : ∑ i, ν i = (Fintype.card I : ℝ≥0∞) • m := by
    rw [Nat.cast_smul_eq_nsmul]
    exact sum_map_branches Γ μ z hD hd hn
  have hiν (i : I) : Integrable f (ν i) := by
    have h := hi.smul_measure (ENNReal.natCast_ne_top (Fintype.card I))
    change Integrable f ((Fintype.card I : ℝ≥0∞) • m) at h
    rw [← hsum, integrable_finsetSum_measure] at h
    exact h i (mem_univ i)
  have hind : Nonempty I := ⟨coset (intersection Γ z) 1⟩
  have hnI : (Fintype.card I : ℝ) ≠ 0 := by positivity
  change ∫ x, average Γ z f x ∂((μ.restrict D).map (coset Γ)) = ∫ x, f x ∂m
  rw [integral_map hc.aemeasurable hmeas.aestronglyMeasurable]
  change ∫ x in D, (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x) ∂μ = _
  rw [integral_const_mul, integral_finsetSum (f := fun i x => f (ψ i x)) univ (fun i _ => (hiν i).comp_measurable (hψ i))]
  have hmap (i : I) : ∫ x in D, f (ψ i x) ∂μ = ∫ x, f x ∂(ν i) :=
    (integral_map (hψ i).aemeasurable (hiν i).aestronglyMeasurable).symm
  simp_rw [hmap]
  rw [← integral_finsetSum_measure (fun i _ => hiν i), hsum, integral_smul_measure]
  simp [hnI]

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverHeckeCoverDegree.lean
section

/-!
# Degree of the maps between congruence levels

A fixed denominator motion loses twice its denominator exponent in depth.
Conjugation in the opposite direction also has this loss, so the image
contains a still deeper principal congruence subgroup. Its index is bounded
independently of the starting depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

private theorem gamma_add_le (d k : ℕ) : gamma (d+k) ≤ gamma d := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (gamma_next _).trans ih

private theorem gamma_index (d k : ℕ) :
    (gamma (d+2+k)).relIndex (gamma (d+2)) = (7^3)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show d+2+(k+1) = d+2+k+1 by omega]
    rw [← Subgroup.relIndex_mul_relIndex _ (gamma (d+2+k)) _ (gamma_next _) (gamma_add_le _ _)]
    have h := layer_relIndex (d+k)
    have h₁ : d+k+3 = d+2+k+1 := by omega
    have h₂ : d+k+2 = d+2+k := by omega
    rw [h₁,h₂] at h
    rw [h,ih,pow_succ' (7^3) k]

/-- Exact relative index of the represented congruence subgroups in the stable range. -/
theorem lattice_index (d k : ℕ) :
    (lattice (d+2+k)).relIndex (lattice (d+2)) = (7^3)^k := by
  let e := MonoidHom.ofInjective (gammaSL_injective (d+2))
  let S := (gamma (d+2+k)).subgroupOf (gamma (d+2))
  have hm : S.map e.toMonoidHom = (lattice (d+2+k)).subgroupOf (lattice (d+2)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.val,hy⟩,rfl⟩
    · rintro ⟨y, hy⟩
      let t : gamma (d+2) := ⟨y.val, gamma_add_le _ _ y.property⟩
      exact ⟨t,y.property,Subtype.ext hy⟩
  change ((lattice (d+2+k)).subgroupOf (lattice (d+2))).index = _
  rw [← hm]
  exact (Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective S).trans (gamma_index d k)

/-- The image of the lattice for a motion whose input cover is at depth `l+2a`. -/
noncomputable def movedLattice (g : SL) (d : ℕ) : Subgroup SL :=
  (lattice d).map (MulAut.conj g).toMonoidHom

/-- The moved lattice is sandwiched between two principal levels separated by `4a`. -/
theorem movedLattice_bounds {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    lattice (l+4*a) ≤ movedLattice g (l+2*a) ∧ movedLattice g (l+2*a) ≤ lattice l := by
  constructor
  · intro x hx
    have hx' : x ∈ lattice (l+2*a+2*a) := by rwa [show l+2*a+2*a = l+4*a by omega]
    refine ⟨g⁻¹*x*g, ?_, ?_⟩
    · simpa using conjugate_lattice hg.inv (l+2*a) hx'
    · change g*(g⁻¹*x*g)*g⁻¹ = x
      simp [mul_assoc]
  · rintro _ ⟨x,hx,rfl⟩
    exact conjugate_lattice hg l hx

/-- The covering index is positive and bounded by a function of the denominator alone. -/
theorem movedLattice_index_bounds {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    0 < (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) ∧
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) ≤ (7^3)^(4*a) := by
  have hdiv := Subgroup.relIndex_dvd_of_le_left (lattice (d+2)) (movedLattice_bounds hg (d+2)).1
  rw [lattice_index] at hdiv
  have hpos : 0 < (7^3 : ℕ)^(4*a) := by positivity
  exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hpos.ne' hdiv), Nat.le_of_dvd hpos hdiv⟩

/-- The normalized frame at the deeper level is sent to the shallower one by left
multiplication by the motion. The conjugation estimate proves well-definedness. -/
noncomputable def descend {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Cosets (lattice (l+2*a)) → Cosets (lattice l) :=
  Quotient.map (g * ·) fun x y h => QuotientGroup.rightRel_apply.mpr (by
    have hi := conjugate_lattice hg l (QuotientGroup.rightRel_apply.mp h)
    simpa [mul_assoc] using hi)

/-- Every frame on the shallower cover has a preimage on the deeper cover. -/
theorem descend_surjective {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Function.Surjective (descend hg l) := by
  rintro ⟨x⟩
  exact ⟨coset _ (g⁻¹*x), by change coset _ (g*(g⁻¹*x)) = coset _ x; rw [mul_inv_cancel_left]⟩

private theorem map_relIndex_dvd {G Q : Type*} [Group G] [Group Q] (p : G →* Q)
    {A B : Subgroup G} (hAB : A ≤ B) :
    (A.map p).relIndex (B.map p) ∣ A.relIndex B := by
  have he : (A.map p).subgroupOf (B.map p) = (A.subgroupOf B).map (p.subgroupMap B) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y,hAB hy⟩,hy,Subtype.ext h⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  rw [Subgroup.relIndex, he]
  exact Subgroup.index_map_dvd _ (p.subgroupMap_surjective B)

/-- In the projective frame group the covering index is also positive and bounded
independently of the base depth. -/
theorem projective_index_bounds {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    let D := ((movedLattice g (d+2+2*a)).map project).relIndex ((lattice (d+2)).map project)
    0 < D ∧ D ≤ (7^3)^(4*a) := by
  have hdiv := map_relIndex_dvd project (movedLattice_bounds hg (d+2)).2
  have hb := movedLattice_index_bounds hg d
  exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hb.1.ne' hdiv),
    (Nat.le_of_dvd hb.1 hdiv).trans hb.2⟩

/-- Left multiplication gives the frame map between the actual projective covers. -/
noncomputable def projectiveDescend {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Cosets ((lattice (l+2*a)).map project) → Cosets ((lattice l).map project) :=
  Quotient.map (project g * ·) fun x y h => QuotientGroup.rightRel_apply.mpr (by
    obtain ⟨v,hv,e⟩ := QuotientGroup.rightRel_apply.mp h
    refine ⟨g*v*g⁻¹,conjugate_lattice hg l hv,?_⟩
    simp [map_mul,e,mul_assoc])

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameNormalizedHaar.lean
section

/-! # Normalized Haar measure with full support on the quaternion frame quotient -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set Hecke
open scoped ENNReal Pointwise

/-- The normalized measure of a tile induces a probability measure on frame cosets. -/
theorem tileHaar_probability (l : ℕ) (μ : Measure SL) {D : Set SL} (hmass : μ D = 1) :
    IsProbabilityMeasure (tileHaar (frameGroup l) μ D) := by
  constructor
  have hq : Measurable (coset (frameGroup l)) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup l))
  simp [tileHaar, Measure.map_apply hq, hmass]

private theorem preimage_invariant (l : ℕ) (U : Set (Cosets (frameGroup l)))
    (a : frameGroup l) : a • (coset (frameGroup l) ⁻¹' U) = coset (frameGroup l) ⁻¹' U := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change coset (frameGroup l) ((a : SL)⁻¹ * x) ∈ U ↔ coset (frameGroup l) x ∈ U
  have e : coset (frameGroup l) ((a : SL)⁻¹ * x) = coset (frameGroup l) x := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp
  rw [e]

/-- Every nonempty open set of frames has positive measure, for any Borel exact tile and
any nonzero Haar normalization on the ambient group. -/
theorem tileHaar_openPos (l : ℕ) (μ : Measure SL) [μ.IsHaarMeasure] {D : Set SL}
    (hD : MeasurableSet D) (hd : ExactTile (frameGroup l) D) :
    (tileHaar (frameGroup l) μ D).IsOpenPosMeasure := by
  constructor
  intro U hU hne hz
  let A := coset (frameGroup l) ⁻¹' U
  have hA : IsOpen A := hU.preimage (coset_openQuotient _).continuous
  have hn : A.Nonempty := hne.preimage (coset_openQuotient _).surjective
  apply hA.measure_ne_zero μ hn
  have hfund : IsFundamentalDomain (frameGroup l) D μ := .mk' hD.nullMeasurableSet hd
  apply hfund.measure_zero_of_invariant A (preimage_invariant l U)
  have hq : Measurable (coset (frameGroup l)) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup l))
  change (μ.restrict D).map (coset (frameGroup l)) U = 0 at hz
  rw [Measure.map_apply hq hU.measurableSet] at hz
  change (μ.restrict D) A = 0 at hz
  rwa [Measure.restrict_apply hA.measurableSet] at hz

/-- A normalized Haar measure and exact Borel tile for every level of the compact frame
quotient. In particular all measure hypotheses of the finite Hecke correspondence and its
uniform convergence theorem are available at the base level. -/
theorem exists_normalized_frameHaar (l : ℕ) :
    ∃ (μ : Measure SL) (D : Set SL), μ.IsHaarMeasure ∧ MeasurableSet D ∧
      ExactTile (frameGroup l) D ∧ μ D = 1 ∧ IsProbabilityMeasure (tileHaar (frameGroup l) μ D) ∧
      (tileHaar (frameGroup l) μ D).IsOpenPosMeasure := by
  obtain ⟨K,D,hK,hDK,hD,hd⟩ := exists_measurable_frame_tile l
  let μ : Measure SL := Measure.haar
  have hfund : IsFundamentalDomain (frameGroup l) D μ := .mk' hD.nullMeasurableSet hd
  have hp : μ D ≠ 0 := hfund.measure_ne_zero (NeZero.ne μ)
  have hf : μ D ≠ ∞ := ((measure_mono hDK).trans_lt (hK.measure_lt_top (μ := μ))).ne
  let ν := (μ D)⁻¹ • μ
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.smul μ
    (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hp)
  have hm : ν D = 1 := by
    simpa only [ν, Measure.smul_apply, smul_eq_mul] using ENNReal.inv_mul_cancel hp hf
  exact ⟨ν, D, hν, hD, hd, hm, tileHaar_probability l ν hm, tileHaar_openPos l ν hD hd⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverHeckeCoverArea.lean
section

/-!
# Exact covering degree by normalized Haar area

Counting the tiles in a fundamental domain gives the relative index.
Translating such a domain gives a domain for the conjugated subgroup,
with exactly the same Haar volume. The central quotient preserves the
index because every positive-level lattice injects into the projective group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Hecke MeasureTheory Set Finset
open scoped ENNReal Pointwise

private theorem index_eq_card_cosets {G : Type*} [Group G] (S : Subgroup G)
    [Fintype (Cosets S)] : S.index = Fintype.card (Cosets S) :=
  (Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).symm).trans
    Nat.card_eq_fintype_card

private theorem area_expanded {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (S : Subgroup Γ) [Fintype (Cosets S)] (μ : Measure G)
    [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (hμ : μ D = 1) :
    μ (expandedTile Γ S D) = S.index := by
  rw [expandedTile, measure_iUnion (disjoint_expandedTile Γ S hd)
    (fun i : Cosets S => hD.const_smul (i.out : G)), tsum_fintype]
  simp [measure_smul, hμ, index_eq_card_cosets]

private theorem equal_index_by_area {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) [Countable Γ] (S T : Subgroup Γ) [Fintype (Cosets S)] [Fintype (Cosets T)]
    (z : G) (e : S ≃* T) (he : ∀ b : S, (((e b : T) : Γ) : G) = z * ((b : Γ) : G) * z⁻¹)
    (μ : Measure G) [μ.IsMulLeftInvariant] {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hμ : μ D = 1) : S.index = T.index := by
  let E := expandedTile Γ S D
  have hzt : IsFundamentalDomain T (z • E) μ := by
    apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ S hD).const_smul z).nullMeasurableSet
    intro x
    obtain ⟨b,hb,hu⟩ := exact_expandedTile Γ S hd (z⁻¹*x)
    have heq (a : S) : e a • x ∈ z • E ↔ ((a : Γ) : G) * (z⁻¹*x) ∈ E := by
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      change z⁻¹ * ((((e a : T) : Γ) : G)*x) ∈ E ↔ _
      rw [he]; simp [mul_assoc]
    refine ⟨e b,(heq b).mpr hb,?_⟩
    intro t ht
    obtain ⟨t,rfl⟩ := e.surjective t
    exact congrArg e (hu t ((heq t).mp ht))
  have h := hzt.measure_eq (fundamental_expandedTile Γ T hD hd μ)
  rw [measure_smul,area_expanded Γ S μ hD hd hμ,area_expanded Γ T μ hD hd hμ] at h
  exact_mod_cast h

/-- The degree of the moved lattice is the exact tile-count ratio, hence equals
`(7³)^(2a)` at every stable depth. -/
theorem movedLattice_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) = (7^3)^(2*a) := by
  let l := d+2
  let Γ := lattice l
  let A := lattice (l+2*a)
  let B := movedLattice g (l+2*a)
  have ha : A ≤ Γ := by
    rintro _ ⟨v,rfl⟩
    have hn : gamma (l+2*a) ≤ gamma l := by
      have h (k : ℕ) : gamma (l+k) ≤ gamma l := by
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (gamma_next _).trans ih
      exact h _
    exact ⟨⟨v.val, hn v.property⟩, rfl⟩
  have hb : B ≤ Γ := (movedLattice_bounds hg l).2
  let S := A.subgroupOf Γ
  let T := B.subgroupOf Γ
  have hfin (L : Subgroup Γ) (hL : L.index ≠ 0) : Fintype (Cosets L) := by
    have : Finite (Γ ⧸ L) := Nat.finite_of_card_ne_zero hL
    exact Fintype.ofFinite (Γ ⧸ L) |>.ofEquiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm
  let : Fintype (Cosets S) := hfin S (by change A.relIndex Γ ≠ 0; rw [lattice_index]; positivity)
  let : Fintype (Cosets T) := hfin T (movedLattice_index_bounds hg d).1.ne'
  let e : S ≃* T := ((Subgroup.subgroupOfEquivOfLe ha).trans ((MulAut.conj g).subgroupMap A)).trans
    (Subgroup.subgroupOfEquivOfLe hb).symm
  obtain ⟨μ,D,hμ,hD,hd,hm,_⟩ := exists_normalized_frameHaar l
  have he := equal_index_by_area Γ S T g e (fun _ => rfl) μ hD hd hm
  exact he.symm.trans (lattice_index d (2*a))

/-- Passing to the projective frame group keeps the exact degree of the covering. -/
theorem projective_index_eq {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    ((movedLattice g (d+2+2*a)).map project).relIndex ((lattice (d+2)).map project) =
      (7^3)^(2*a) := by
  let B := lattice (d+2)
  let A := movedLattice g (d+2+2*a)
  have hAB : A ≤ B := (movedLattice_bounds hg (d+2)).2
  have he : (A.map project).subgroupOf (B.map project) =
      (A.subgroupOf B).map (project.subgroupMap B) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y,hAB hy⟩,hy,Subtype.ext h⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  have hi : Function.Injective (project.subgroupMap B) := by
    rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ e
    apply Subtype.ext
    exact congrArg (gammaSL (d+2)) ((gammaPSL_injective (d+1)) (congrArg Subtype.val e))
  change ((A.map project).subgroupOf (B.map project)).index = _
  rw [he]
  exact (Subgroup.index_map_of_bijective ⟨hi,project.subgroupMap_surjective B⟩ _).trans
    (movedLattice_index_eq hg d)

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFramePositionLaw.lean
section

/-! # Normalized hyperbolic area on an exact position tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set UpperHalfPlane
open scoped ENNReal NNReal

/-- The real special linear group preserves the hyperbolic area density `dx dy / y²`. -/
theorem measurePreserving_plane_action (g : SL) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume :=
  measurePreserving_smul (g : GL (Fin 2) ℝ) volume

/-- Hyperbolic area is strictly positive on nonempty open subsets of the half plane. -/
instance planeVolume_openPos : (volume : Measure ℍ).IsOpenPosMeasure := by
  constructor
  intro U hU hn hzero
  rw [UpperHalfPlane.volume_def] at hzero
  let w (z : ℍ) : ℝ≥0∞ := ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)
  have hw : Measurable w := by unfold w; fun_prop
  have hp (z : ℍ) : w z ≠ 0 := by
    have h : (NNReal.mk z.im z.im_pos.le) ≠ 0 := fun e => z.im_ne_zero (congrArg NNReal.toReal e)
    exact ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero h))
  have hc := (withDensity_absolutelyContinuous' hw.aemeasurable (Filter.Eventually.of_forall hp)) hzero
  rw [Measure.comap_apply _ UpperHalfPlane.measurableEmbedding_coe.injective
    (fun _ => UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr) _ hU.measurableSet] at hc
  exact (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hU).measure_ne_zero volume (hn.image _) hc

/-- The canonical position tile has finite hyperbolic area. -/
theorem planeTile_volume_ne_top (l : ℕ) : (volume : Measure ℍ) (planeTile l) ≠ ∞ :=
  ((measure_mono (show planeTile l ⊆ dirichlet (l+1) from fun _ h => h.1)).trans_lt
    (dirichlet_compact (l+1)).measure_lt_top).ne

/-- The countably many translates of the position tile cover the upper half plane, hence
its hyperbolic area is positive. -/
theorem planeTile_volume_ne_zero (l : ℕ) : (volume : Measure ℍ) (planeTile l) ≠ 0 := by
  intro hzero
  let A (u : gamma (l+1)) := (fun z : ℍ => gammaSL (l+1) u • z) ⁻¹' planeTile l
  have h : ⋃ u, A u = Set.univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    obtain ⟨u,hu,_⟩ := existsUnique_mem_planeTile l z
    exact mem_iUnion.mpr ⟨u,hu⟩
  apply isOpen_univ.measure_ne_zero (volume : Measure ℍ) univ_nonempty
  rw [← h]
  apply measure_iUnion_null
  intro u
  exact ((measurePreserving_plane_action (gammaSL (l+1) u)).measure_preimage
    (planeTile_measurable l).nullMeasurableSet).trans hzero

/-- The position coordinate of a uniformly sampled frame in the chosen base tile. -/
noncomputable def positionLaw (l : ℕ) : Measure ℍ :=
  ((volume : Measure ℍ) (planeTile l))⁻¹ • volume.restrict (planeTile l)

instance positionLaw_probability (l : ℕ) : IsProbabilityMeasure (positionLaw l) := by
  constructor
  simp only [positionLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (planeTile_volume_ne_zero l) (planeTile_volume_ne_top l)

/-- The reciprocal tile area dominates the normalized position density everywhere. -/
theorem positionLaw_le (l : ℕ) :
    positionLaw l ≤ ((volume : Measure ℍ) (planeTile l))⁻¹ • volume := by
  intro S
  change ((volume : Measure ℍ) (planeTile l))⁻¹ * volume.restrict (planeTile l) S ≤
    ((volume : Measure ℍ) (planeTile l))⁻¹ * volume S
  gcongr
  exact Measure.restrict_le_self

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverSurfaceMotionDegree.lean
section

/-!
# Degree of the local isometry on the hyperbolic surfaces

The target lattice acts freely on every point of the hyperbolic plane. Thus
the fiber over a given surface point has one element for each right coset of
the conjugated source lattice in the target lattice. Combining this with
the Haar area calculation gives the exact stable covering degree of §5.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Hecke BorderVNP.Cover.Frame UpperHalfPlane

private theorem lattice_orbit_injective (d : ℕ) (y : ℍ) :
    Function.Injective (fun a : lattice (d+1) => (a : SL) • y) := by
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ he
  have hb : b⁻¹*a = 1 := eq_one_of_fix _ y (by
    rw [map_mul,map_inv,mul_smul]; change (gammaSL (d+1) b)⁻¹ • (gammaSL (d+1) a • y) = y
    rw [show gammaSL (d+1) a • y = gammaSL (d+1) b • y from he,inv_smul_smul])
  exact congrArg (fun v : gamma (d+1) => (gammaSL (d+1)).rangeRestrict v) ((eq_of_inv_mul_eq_one hb).symm)

/-- For positive base depth, each fiber of the surface map is parametrized by the
cosets of the conjugated lattice. -/
noncomputable def surfaceMotionFiber {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : ℍ) :
    Cosets ((movedLattice g (d+1+2*a)).subgroupOf (lattice (d+1))) ≃
      {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} := by
  let k := d+1+2*a
  let Γ := lattice (d+1)
  let T := (movedLattice g k).subgroupOf Γ
  let f (b : Γ) : {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} :=
    ⟨projectPoint k ((g⁻¹*(b : SL)) • y), by
      rw [surfaceMotion_project, mul_smul,smul_inv_smul]
      obtain ⟨v,hv⟩ := b.property
      exact Quotient.sound ((planeRel (d+1)).symm ⟨v,by rw [hv]⟩)⟩
  have he (b c : Γ) : f b = f c ↔ QuotientGroup.rightRel T b c := by
    rw [Subtype.ext_iff,QuotientGroup.rightRel_apply]
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k ((g⁻¹*(c : SL)) • y) ↔
      (c : SL)*(b : SL)⁻¹ ∈ movedLattice g k
    constructor
    · intro hbc
      obtain ⟨u,hu⟩ := Quotient.exact hbc
      let v : Γ := ⟨g*gammaSL k u*g⁻¹,conjugate_lattice hg (d+1) ⟨u,rfl⟩⟩
      have eq : v*b = c := lattice_orbit_injective d y (by
        have e := congrArg (fun z : ℍ => g • z) hu
        change ((g*gammaSL k u*g⁻¹)*(b : SL)) • y = (c : SL) • y
        simpa [mul_smul] using e)
      refine ⟨gammaSL k u,⟨u,rfl⟩,?_⟩
      change (v : SL) = (c : SL)*(b : SL)⁻¹
      rw [← eq,Subgroup.coe_mul,mul_inv_cancel_right]
    · rintro ⟨_,⟨u,rfl⟩,hu⟩
      change g * gammaSL k u * g⁻¹ = (c : SL)*(b : SL)⁻¹ at hu
      apply Quotient.sound
      refine ⟨u,?_⟩
      have eq : gammaSL k u * (g⁻¹*(b : SL)) = g⁻¹*(c : SL) := by
        calc
          _ = g⁻¹ * (g * gammaSL k u * g⁻¹) * (b : SL) := by group
          _ = _ := by rw [hu]; group
      exact (mul_smul _ _ _).symm.trans (congrArg (fun m : SL => m • y) eq)
  let F : Cosets T → _ := Quotient.lift f fun b c h => (he b c).mpr h
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨b⟩ ⟨c⟩ e
    exact Quotient.sound ((he b c).mp e)
  · rintro ⟨⟨w⟩, hw⟩
    obtain ⟨u,hu⟩ := Quotient.exact hw.symm
    let b : Γ := (gammaSL (d+1)).rangeRestrict u
    refine ⟨coset T b,Subtype.ext ?_⟩
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k w
    rw [mul_smul,show (b : SL) • y = g • w from hu,inv_smul_smul]

/-- Exact fiber cardinality of the paper's hyperbolic surface covering map, uniform
over every target point at stable depth. -/
theorem surfaceMotion_card {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : Surface (d+2)) :
    Nat.card {x // surfaceMotion hg (d+2) x = y} = (7^3)^(2*a) := by
  rcases y with ⟨y⟩
  let e := surfaceMotionFiber hg (d+1) y
  exact (Nat.card_congr (e.symm.trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _))).trans
    (movedLattice_index_eq hg d)

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameDisintegration.lean
section

/-!
# Product Haar law in position and angular coordinates

In the upper-half-plane trivialization, a left translation of the frame group acts by a
hyperbolic isometry on positions and by a position-dependent rotation on each circle.
Thus hyperbolic area times angular Haar pushes forward to a Haar measure on frames.
Restricting to the exact position tile and normalizing gives the independent laws used
for the ideal epoch counts in Section 6.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory UpperHalfPlane Hecke Set
open scoped ENNReal Pointwise

local instance angular_isHaar : Epoch.angularHaar.IsHaarMeasure := by
  unfold Epoch.angularHaar
  infer_instance

/-- Haar measure in upper-half-plane position and rotation coordinates, with normalized
circle fiber. -/
noncomputable def frameVolume : Measure SL :=
  ((volume : Measure ℍ).prod Epoch.angularHaar).map frameCoordinates.symm

/-- Left matrix multiplication preserves the product expression for frame Haar. -/
instance frameVolume_leftInvariant : frameVolume.IsMulLeftInvariant := by
  constructor
  intro g
  let T (p : ℍ × Circle) := (g • p.1, spinCoordinate (g * p.1.toSL2R) * p.2)
  have hp : MeasurePreserving T ((volume : Measure ℍ).prod Epoch.angularHaar)
      ((volume : Measure ℍ).prod Epoch.angularHaar) := by
    apply (measurePreserving_plane_action g).skew_product (g := fun (z : ℍ) (w : Circle) =>
      spinCoordinate (g * z.toSL2R) * w)
    · apply Continuous.measurable
      exact (continuous_spinCoordinate.comp (continuous_const.mul
        (continuous_toSL2R.comp continuous_fst))).mul continuous_snd
    · exact Filter.Eventually.of_forall fun x =>
        (measurePreserving_mul_left Epoch.angularHaar (spinCoordinate (g*x.toSL2R))).map_eq
  have hcomm : (g * ·) ∘ frameCoordinates.symm = frameCoordinates.symm ∘ T := by
    funext p
    apply frameCoordinates.injective
    exact (translate_frameCoordinates g p).trans (frameCoordinates.apply_symm_apply _).symm
  rw [frameVolume, Measure.map_map (measurable_const_mul _) frameCoordinates.symm.continuous.measurable,
    hcomm, ← Measure.map_map frameCoordinates.symm.continuous.measurable hp.measurable, hp.map_eq]

/-- The explicit product-coordinate measure is Haar on the real frame group. -/
instance frameVolume_isHaar : frameVolume.IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [frameVolume, Measure.map_apply frameCoordinates.symm.continuous.measurable hK.isClosed.measurableSet]
    exact (frameCoordinates.symm.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  toIsOpenPosMeasure := frameCoordinates.symm.continuous.isOpenPosMeasure_map frameCoordinates.symm.surjective

/-- The full frame tile with every angle at each of the selected positions. -/
def positionFrameTile (l : ℕ) : Set SL := (fun g : SL => g • I) ⁻¹' planeTile l

/-- Restriction and normalization of frame Haar on this tile gives precisely the product
of normalized hyperbolic area with the uniform angular coordinate. -/
theorem frameVolume_disintegration (l : ℕ) :
    (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume).restrict (positionFrameTile l) =
      ((positionLaw l).prod Epoch.angularHaar).map frameCoordinates.symm := by
  have htile : frameCoordinates.symm ⁻¹' positionFrameTile l = planeTile l ×ˢ univ := by
    ext p
    change (p.1.toSL2R * spin p.2) • I ∈ planeTile l ↔ p.1 ∈ planeTile l ∧ p.2 ∈ (univ : Set Circle)
    simp [mul_smul, spin_fixes_I]
  have hm : MeasurableSet (positionFrameTile l) := (exact_position_frame_tile l).1
  rw [Measure.restrict_smul, frameVolume, Measure.restrict_map frameCoordinates.symm.continuous.measurable
    hm, htile, ← Measure.prod_restrict, Measure.restrict_univ,
    positionLaw, Measure.prod_smul_left, Measure.map_smul _ frameCoordinates.symm.continuous.measurable.aemeasurable]

/-- The quotient measure is the image of independent position and circle samples, using
the actual tile representatives and the actual quaternion lattice. -/
theorem quotient_frame_disintegration (l : ℕ) :
    tileHaar (frameGroup (l+1)) (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume)
      (positionFrameTile l) =
      ((positionLaw l).prod Epoch.angularHaar).map (coset (frameGroup (l+1)) ∘ frameCoordinates.symm) := by
  have hq : Measurable (coset (frameGroup (l+1))) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup (l+1)))
  rw [tileHaar, frameVolume_disintegration, Measure.map_map hq frameCoordinates.symm.continuous.measurable]

/-- The normalized ambient Haar measure assigns mass one to the exact position frame tile. -/
theorem positionFrameTile_mass (l : ℕ) :
    (((volume : Measure ℍ) (planeTile l))⁻¹ • frameVolume) (positionFrameTile l) = 1 := by
  have h := congrArg (fun μ : Measure SL => μ univ) (frameVolume_disintegration l)
  simpa [Measure.map_apply frameCoordinates.symm.continuous.measurable] using h

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameTangentAngle.lean
section

/-! # Physical unit tangent angle and its Haar law in the frame coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix UpperHalfPlane
open scoped ComplexConjugate

/-- Squaring the circle parameter is onto, including the negative real direction. -/
theorem circle_square_surjective : Function.Surjective (fun w : Circle => w^2) := by
  intro w
  refine ⟨Circle.exp ((w : ℂ).arg / 2), ?_⟩
  change Circle.exp ((w : ℂ).arg / 2) ^ 2 = w
  rw [pow_two, ← Circle.exp_add, add_halves]
  apply Circle.coe_injective
  simpa using Complex.norm_mul_exp_arg_mul_I (w : ℂ)

/-- Passing from a spin frame to a physical direction preserves angular Haar probability. -/
theorem square_preserving : MeasurePreserving (fun w : Circle => w^2) Epoch.angularHaar Epoch.angularHaar := by
  have hH : Epoch.angularHaar.IsHaarMeasure := by unfold Epoch.angularHaar; infer_instance
  let p : Circle →* Circle := powMonoidHom 2
  have hp : Continuous p := continuous_id.pow 2
  have hH' := Measure.isHaarMeasure_map_of_isFiniteMeasure Epoch.angularHaar p hp circle_square_surjective
  have hP' := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure Epoch.angularHaar)
  exact ⟨hp.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure
    (Epoch.angularHaar.map p) Epoch.angularHaar⟩

/-- Position and physical orientation have independent laws in the product frame chart. -/
theorem physicalAngle_preserving (l : ℕ) : MeasurePreserving
    (fun p : ℍ × Circle => (p.1,p.2^2)) ((positionLaw l).prod Epoch.angularHaar)
    ((positionLaw l).prod Epoch.angularHaar) := (MeasurePreserving.id _).prod square_preserving

private theorem denom_spin_frame (z : ℍ) (w : Circle) :
    denom ((z.toSL2R * spin w : SL) : GL (Fin 2) ℝ) I = ((w⁻¹ : Circle) : ℂ) / ↑(Real.sqrt z.im) := by
  have ha : (z.toSL2R * spin w) 1 0 = (1/Real.sqrt z.im) * -(w : ℂ).im := by
    change ((z.toSL2R : Mat) * (spin w : Mat)) 1 0 = _
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : (z.toSL2R * spin w) 1 1 = (1/Real.sqrt z.im) * (w : ℂ).re := by
    change ((z.toSL2R : Mat) * (spin w : Mat)) 1 1 = _
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Circle.coe_inv_eq_conj]
  change (↑((z.toSL2R * spin w) 1 0) : ℂ) * Complex.I + ↑((z.toSL2R * spin w) 1 1) = _
  rw [ha,hb]
  apply Complex.ext <;>
    simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, mul_comm]

/-- The differential of the Möbius action maps the reference unit horizontal tangent
at `I` to the Euclidean vector `z.im * w²`. Dividing by the local metric scale `z.im`
therefore gives the physical unit direction `w²`. -/
theorem derivative_spin_frame (z : ℍ) (w : Circle) :
    deriv (fun x : ℂ => (((z.toSL2R * spin w) • ofComplex x : ℍ) : ℂ)) (I : ℍ) =
      ↑z.im * (w : ℂ)^2 := by
  let g := (z.toSL2R * spin w : SL)
  have h := deriv_smul (g := (g : GL (Fin 2) ℝ)) (by simp) I
  change deriv (fun x : ℂ => (((g : GL (Fin 2) ℝ) • ofComplex x : ℍ) : ℂ)) (I : ℍ) = _
  rw [h, show (g : GL (Fin 2) ℝ).val.det = 1 from g.property]
  rw [denom_spin_frame, div_pow, Circle.coe_inv, inv_pow]
  have hs : (↑(Real.sqrt z.im) : ℂ)^2 = ↑z.im := by exact_mod_cast Real.sq_sqrt z.im_pos.le
  simp [hs, div_eq_mul_inv, mul_comm]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochFramedSegments.lean
section

/-!
# Framed segments and factor-permuting motions

Each oriented product segment is represented by one actual determinant-one
frame and one scalar speed per factor. A single factor permutation followed
by componentwise Möbius motions transforms both ends by acting on these
frames. The transformed geodesic uses exactly the physical angles of the
frame mixing argument and the permuted speeds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane

variable {I : Type*} [Fintype I]

/-- Product segment formed by moving the reference horizontal geodesic
with an actual spin frame in each factor. -/
noncomputable def framePoint (speed : I → ℝ) (f : I → SL) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => f i • tangentLine 1 (t * speed i)

/-- The physical tangent coordinate of a framed product segment, including speeds. -/
noncomputable def frameVelocity (speed : I → ℝ) (f : I → SL) : PiLp 2 fun _ : I => ℂ :=
  WithLp.toLp 2 fun i => speed i • (((spinCoordinate (f i) : Circle) : ℂ)^2)

omit [Fintype I] in
/-- Actual frame action on the reference geodesic agrees with the full
geodesic in the squared-angle chart used to choose the bins. -/
theorem framePoint_chart (speed : I → ℝ) (hs : ∀ i, 0 ≤ speed i) (f : I → SL) (t : ℝ) :
    framePoint speed f t = shiftTo (WithLp.toLp 2 fun i => f i • UpperHalfPlane.I)
      (productLine (frameVelocity speed f) t) := by
  ext1 i
  let u : ℂ := ((spinCoordinate (f i) : Circle) : ℂ)^2
  have hu : ‖u‖ = 1 := by simp [u, norm_pow]
  change f i • tangentLine 1 (t * speed i) = shiftFactor _
    (tangentLine (unitDirection (speed i • u)) (t * ‖speed i • u‖))
  rw [factor_speed _ hu (hs i), frame_smul_tangentLine, mul_one]

/-- The chosen spin frame of a specified center and tangent direction. Its square
recovers the physical angle, including the fixed angle used at zero speed. -/
noncomputable def frameOfTangent (c : UpperHalfPlane) (v : ℂ) : SL :=
  c.toSL2R * spin ((circle_square_surjective
    (⟨unitDirection v, mem_sphere_zero_iff_norm.mpr (unitDirection_norm v)⟩ : Circle)).choose)

omit [Fintype I] in
/-- The chosen frame follows exactly the geodesic specified by the product tangent,
with the norm of each component as its speed. -/
theorem framePoint_ofTangent (c : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    framePoint (fun i => ‖v i‖) (fun i => frameOfTangent (c i) (v i)) t = shiftTo c (productLine v t) := by
  ext1 i
  let w : Circle := ⟨unitDirection (v i),mem_sphere_zero_iff_norm.mpr (unitDirection_norm _)⟩
  let root := (circle_square_surjective w).choose
  have hroot : root^2 = w := (circle_square_surjective w).choose_spec
  change ((c i).toSL2R * spin root) • tangentLine 1 (t*‖v i‖) =
    shiftFactor _ (tangentLine (unitDirection (v i)) (t*‖v i‖))
  rw [mul_smul,spin_tangentLine,section_smul_eq_shiftFactor,mul_one,← Circle.coe_pow,hroot]

/-- There is one tuple of frames and nonnegative component speeds for both
oppositely oriented endpoints of any nonzero-length product segment. -/
theorem exists_framed_segment (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (speed : I → ℝ) (f : I → SL), (∀ i, 0 ≤ speed i) ∧ (∑ i, (speed i)^2) = 1 ∧
      framePoint speed f (-(dist a b / 2)) = a ∧ framePoint speed f (dist a b / 2) = b := by
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line a b hab
  let f (i : I) := frameOfTangent (c i) (v i)
  let speed (i : I) := ‖v i‖
  have line (t : ℝ) : framePoint speed f t = shiftTo c (productLine v t) := framePoint_ofTangent c v t
  refine ⟨speed,f,fun i => norm_nonneg _,?_,(line _).trans ha,(line _).trans hb⟩
  rw [show (∑ i, (speed i)^2) = ‖v‖^2 from (PiLp.norm_sq_eq_of_L2 _ v).symm, hv,one_pow]

omit [Fintype I] in
/-- A factor permutation and independent frame motions act on both ends of
a whole network using the same choices, with exactly the permuted speeds. -/
theorem motion_framePoint (e : Equiv.Perm I) (g : I → SL) (speed : I → ℝ)
    (f : I → SL) (t : ℝ) :
    (WithLp.toLp 2 fun i => g i • framePoint speed f t (e i) : HyperbolicHost I) =
      framePoint (speed ∘ e) (fun i => g i * f (e i)) t := by
  ext1 i
  exact (mul_smul _ _ _).symm

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameConvergence.lean
section

/-!
# Ergodicity of the compact Hecke correspondence

For a compact frame quotient, preservation of full-support Haar measure and
density of the subgroup generated by the lattice and its commensurator element
force every harmonic continuous function to be constant. This identifies the
uniform limit of the actual Hecke Cesàro averages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction MeasureTheory Set Finset Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem branch_sum (f : Cosets Γ → ℝ) (x : G) :
    ∑ i, f (branch Γ z x i) = (Fintype.card (Cosets (intersection Γ z)) : ℝ) *
      average Γ z f (coset Γ x) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [average_coset, mul_inv_cancel_left₀ (by positivity)]

private def leftInvariants (f : Cosets Γ → ℝ) : Subgroup G where
  carrier := {a | ∀ x, f (coset Γ (a*x)) = f (coset Γ x)}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb x; rw [mul_assoc, ha, hb]
  inv_mem' := by intro a ha x; simpa using (ha (a⁻¹*x)).symm

private theorem invariants_closed (f : Cosets Γ →ᵇ ℝ) : IsClosed (leftInvariants Γ f : Set G) := by
  have h : (leftInvariants Γ f : Set G) = ⋂ x : G, {a | f (coset Γ (a*x)) = f (coset Γ x)} := by
    ext a; simp [leftInvariants]
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq (f.continuous.comp
    ((coset_openQuotient Γ).continuous.comp (continuous_id.mul continuous_const))) continuous_const

variable [CompactSpace (Cosets Γ)] [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]

/-- Harmonic functions of the finite Hecke correspondence are constant under density and stationarity. -/
theorem harmonic_const (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (f : Cosets Γ →ᵇ ℝ) (hfixed : operator Γ z f = f) :
    f = const (Cosets Γ) (f (coset Γ 1)) := by
  let value (x : Cosets Γ) i := f (branch Γ z x.out i)
  let card : ℝ := Fintype.card (Cosets (intersection Γ z))
  have hout (x : Cosets Γ) : coset Γ x.out = x := Quotient.out_eq x
  have hav (x : Cosets Γ) : ∑ i, value x i = card * f x := by
    rw [show (∑ i, value x i) = card * operator Γ z f (coset Γ x.out) from branch_sum Γ z _ _,
      hout, hfixed]
  have hs (x : Cosets Γ) : ∑ i, (value x i)^2 = card * operator Γ z (f*f) x := by
    calc
      _ = ∑ i, (f*f) (branch Γ z x.out i) := by simp [value, sq]
      _ = card * operator Γ z (f*f) (coset Γ x.out) := branch_sum Γ z _ _
      _ = _ := by rw [hout]
  have hv (x : Cosets Γ) (i) : value x i = f x := by
    apply CoverFrameMixing.branch_eq_of_stationary μ f value f.continuous hav
    · simp_rw [hs]
      exact continuous_const.mul (operator Γ z (f*f)).continuous
    · simp_rw [hs, integral_const_mul, hμ, sq, mul_apply]
      rfl
  have hzinv : z ∈ leftInvariants Γ f := by
    intro x
    have hx : coset Γ (coset Γ x).out = coset Γ x := Quotient.out_eq _
    obtain ⟨a,ha⟩ : ∃ a : Γ, x = (a:G) * (coset Γ x).out := by
      have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact hx)
      exact ⟨⟨x * (coset Γ x).out⁻¹, hmem⟩, by simp⟩
    have h := hv (coset Γ x) (coset (intersection Γ z) a)
    change f (coset Γ (z * a * (coset Γ x).out)) = f (coset Γ x) at h
    rwa [mul_assoc, ← ha] at h
  have hsub : Subgroup.closure ((Γ:Set G) ∪ {z}) ≤ leftInvariants Γ f := by
    rw [Subgroup.closure_le]
    rintro a (ha|rfl)
    · intro x
      apply congrArg f
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using Γ.inv_mem ha)
    · exact hzinv
  have hall : ∀ a : G, a ∈ leftInvariants Γ f := fun a =>
    closure_minimal hsub (invariants_closed Γ f) (hdense a)
  ext ⟨a⟩
  change f (coset Γ a) = f (coset Γ 1)
  simpa only [mul_one] using (hall a : ∀ x, f (coset Γ (a*x)) = f (coset Γ x)) 1

/-- Integration as a bounded linear observable on the compact quotient. -/
noncomputable def observable (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] ℝ :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := by
      intro f g
      exact integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    map_smul' := by intro c f; exact integral_const_mul c _ }
  L.mkContinuous (μ.real univ) (fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (f.norm_coe_le_norm)))

omit [IsTopologicalGroup G] in
/-- The observable gives the ordinary real integral against the quotient measure. -/
theorem observable_apply (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] (f : Cosets Γ →ᵇ ℝ) :
    observable Γ μ f = ∫ x, f x ∂μ := rfl

/-- Uniform convergence of the finite Hecke means to the Haar integral. -/
theorem frame_means_tendsto (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) (f : Cosets Γ →ᵇ ℝ) :
    Tendsto (CoverFrameMixing.mean (operator Γ z) f) atTop
      (𝓝 (const (Cosets Γ) (∫ x, f x ∂μ))) := by
  apply CoverFrameMixing.mean_tendsto _ (operator_norm_le Γ z) (observable Γ μ)
    (fun u => by simpa [observable_apply] using hμ u) _ _ (average_compact Γ z f)
  intro g hg hi
  have hc := harmonic_const Γ z μ hμ hdense g hg
  rw [observable_apply, observable_apply, hc] at hi
  exact hc.trans (congrArg (const (Cosets Γ)) (by simpa using hi))

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameBins.lean
section

/-!
# One rational distribution for all the frame bins

At every sufficiently large Cesàro length the finite rational distribution
on words approximates the Haar masses of every set in a prescribed finite
family of Borel continuity sets, uniformly in the starting frame. The upper
estimate uses a continuous thickening of the closure. The same estimate for
the complement gives the lower estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Finset Filter MeasureTheory Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

/-- Expectation over the actual finite rational word distribution. -/
noncomputable def wordMean (n : ℕ) (x : G) (f : Cosets Γ → ℝ) : ℝ :=
  ∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ) *
    f (coset Γ (motion (step Γ z) s.1 s.2 * x))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_mono {f h : Cosets Γ → ℝ} (le : f ≤ h) (n : ℕ) (x : G) :
    wordMean Γ z n x f ≤ wordMean Γ z n x h := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left (le _) (Rat.cast_nonneg.mpr (weight_pos _ s).le)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem wordMean_compl (n : ℕ) (x : G) (B : Set (Cosets Γ)) :
    wordMean Γ z n x (Bᶜ.indicator (fun _ => 1)) + wordMean Γ z n x (B.indicator (fun _ => 1)) = 1 := by
  classical
  have hind (y : Cosets Γ) :
      Bᶜ.indicator (fun _ => (1 : ℝ)) y + B.indicator (fun _ => (1 : ℝ)) y = 1 := by
    by_cases h : y ∈ B <;> simp [Set.indicator, h]
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp only [wordMean, ← sum_add_distrib, ← mul_add, hind, mul_one]
  exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n

variable [CompactSpace (Cosets Γ)]

/-- The bounded-function average and the finite rational word expectation agree at every frame. -/
theorem mean_eq_wordMean (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    CoverFrameMixing.mean (operator Γ z) f n (coset Γ x) = wordMean Γ z n x f := by
  have it (i : ℕ) : (fun y => (operator Γ z)^[i] f y) = (average Γ z)^[i] f := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (average Γ z)]
      exact congrArg (average Γ z) ih
  rw [wordMean, ← cesaro_words]
  simp only [CoverFrameMixing.mean, BoundedContinuousFunction.smul_apply, smul_eq_mul,
    BoundedContinuousFunction.sum_apply, sum_fin_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro j hj
  simpa only [dite_eq_left (mem_range.mp hj)] using congrFun (it j) (coset Γ x)

variable [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

private theorem eventually_upper [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : Set (Cosets Γ)) (hB : μ (frontier B) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : G, wordMean Γ z n x (B.indicator (fun _ => 1)) < μ.real B + ε := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Cosets Γ)
  have hpos (j : ℕ) : 0 < (1:ℝ) / (j+1) := by positivity
  let f (j : ℕ) : Cosets Γ →ᵇ ℝ := mkOfCompact
    ⟨fun y => (thickenedIndicator (hpos j) (closure B) y : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hpos j) (closure B)).continuous⟩
  have hconv : Tendsto (fun j => ∫ y, f j y ∂μ) atTop (𝓝 (μ.real B)) := by
    have h := tendsto_integral_thickenedIndicator_of_isClosed μ (isClosed_closure (s:=B))
      hpos tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Measure.real_def, measure_closure_of_null_frontier hB] at h
  obtain ⟨j,hj⟩ := (hconv.eventually_lt_const (by linarith : μ.real B < μ.real B + ε / 2)).exists
  have hdom : B.indicator (fun _ => (1:ℝ)) ≤ f j := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact NNReal.coe_le_coe.mpr (one_le_thickenedIndicator_apply _ (hpos j) (subset_closure hy))
    · rw [indicator_of_notMem hy]
      exact (thickenedIndicator (hpos j) (closure B) y).coe_nonneg
  have hnear := Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hdense (f j)) (ε/2) (by linarith)
  filter_upwards [hnear] with n hn x
  have h := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (coset Γ x)) hn
  change dist (CoverFrameMixing.mean (operator Γ z) (f j) n (coset Γ x)) (∫ y, f j y ∂μ) < ε/2 at h
  rw [mean_eq_wordMean, Real.dist_eq] at h
  linarith [(abs_lt.mp h).2, wordMean_mono Γ z hdom n x]

/-- Lemma 5.2's uniform bin estimate on a compact metrizable frame quotient.
The same finite rational sample distribution works for every starting frame and every listed bin. -/
theorem finite_frame_bins [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    {I : Type*} [Finite I] (B : I → Set (Cosets Γ)) (hB : ∀ i, MeasurableSet (B i))
    (hnull : ∀ i, μ (frontier (B i)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (i : I) (x : G),
      |wordMean Γ z n x ((B i).indicator (fun _ => 1)) - μ.real (B i)| < ε := by
  rw [Filter.eventually_all]
  intro i
  have hlo := eventually_upper Γ z μ hμ hdense (B i) (hnull i) hε
  have hhi := eventually_upper Γ z μ hμ hdense (B i)ᶜ (by simpa [frontier_compl] using hnull i) hε
  filter_upwards [hlo,hhi] with n lo hi x
  have hv := hi x
  rw [measureReal_compl (hB i), probReal_univ] at hv
  exact abs_lt.mpr ⟨by linarith [wordMean_compl Γ z n x (B i)], by linarith [lo x]⟩

end Hecke

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverFrameProducts.lean
section

/-!
# Independently moving the factors of the product host

The discrete law consists of genuine atoms at the images of a starting frame
under finite rational words. Its weak convergence is uniform in starting
frames. The product of independently sampled words converges weakly to the
product Haar law, which gives a simultaneous estimate on any finite collection
of continuity bins in the full product space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction Filter Finset Set MeasureTheory
open scoped Topology ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)]

/-- The finite atomic measure of rational motions of one specified frame. -/
noncomputable def wordLaw (n : ℕ) (x : G) : ProbabilityMeasure (Cosets Γ) :=
  ⟨∑ s : Samples (Cosets (intersection Γ z)) n,
      ENNReal.ofReal (weight _ n s) • Measure.dirac (coset Γ (motion (step Γ z) s.1 s.2 * x)),
    ⟨by
      have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
      simp only [Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => Rat.cast_nonneg.mpr (weight_pos n s).le)]
      have hs : (∑ s : Samples (Cosets (intersection Γ z)) n, (weight _ n s : ℝ)) = 1 := by
        exact_mod_cast sum_weight (I := Cosets (intersection Γ z)) n
      rw [hs, ENNReal.ofReal_one]⟩⟩

variable [OpensMeasurableSpace (Cosets Γ)]

omit [IsTopologicalGroup G] in
/-- Integrating a continuous observable against the word law gives its rational sample mean. -/
theorem integral_wordLaw (f : Cosets Γ →ᵇ ℝ) (n : ℕ) (x : G) :
    (∫ u, f u ∂(wordLaw Γ z n x).toMeasure) = wordMean Γ z n x f := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [wordLaw, ProbabilityMeasure.coe_mk, integral_finsetSum_measure]
  · simp only [wordMean, integral_smul_measure, integral_dirac' _ _ f.continuous.stronglyMeasurable,
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (weight_pos n _).le), smul_eq_mul]
  · intro s _
    exact (integrable_dirac' f.continuous.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top

variable [CompactSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- Weak convergence even if the starting frame varies arbitrarily with the sample length. -/
theorem wordLaw_tendsto {Y : Type*} {l : Filter Y} {N : Y → ℕ} (x : Y → G)
    (hN : Tendsto N l atTop)
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun y => wordLaw Γ z (N y) (x y)) l (𝓝 μ.toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [integral_wordLaw, ← mean_eq_wordMean]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN (Metric.tendsto_nhds.mp (frame_means_tendsto Γ z μ hμ hd f) ε hε)] with y hy
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
    (f := CoverFrameMixing.mean (operator Γ z) f (N y)) (g := const _ (∫ u, f u ∂μ))
    (coset Γ (x y))) hy

/-- Independent samples in all the factors of a product host. -/
noncomputable def productLaw {I : Type*} [Fintype I] (n : ℕ) (x : I → G) :
    ProbabilityMeasure (I → Cosets Γ) :=
  ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun i : I => wordLaw Γ z n (x i))

private theorem product_tendsto {I : Type*} [Fintype I]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) :
    Tendsto (fun s : ℕ × (I → G) => productLaw Γ z s.1 s.2)
      ((atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G)))
      (𝓝 (ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => μ.toProbabilityMeasure))) := by
  let F := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  have hcoord (i : I) : Tendsto (fun s : ℕ × (I → G) => wordLaw Γ z s.1 (s.2 i)) F
      (𝓝 μ.toProbabilityMeasure) :=
    wordLaw_tendsto Γ z μ (fun (s : ℕ × (I → G)) => s.2 i) tendsto_fst hμ hd
  have ht := tendsto_pi_nhds.mpr hcoord
  exact (ProbabilityMeasure.continuous_pi (α := fun _ : I => Cosets Γ)).continuousAt.tendsto.comp ht

/-- The joint error in any finite collection of product bins is uniformly small,
including bins that couple several coordinates. The product law corresponds
to independent choices for all the surface factors. -/
theorem product_bin_estimate {I J : Type*} [Fintype I] [Finite J]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (B : J → Set (I → Cosets Γ)) (hB : ∀ j, (Measure.pi (fun _ : I => μ)) (frontier (B j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (B j) -
        (Measure.pi (fun _ : I => μ)).real (B j)| < ε := by
  rw [Filter.eventually_all]
  intro j
  let L := (atTop : Filter ℕ) ×ˢ (⊤ : Filter (I → G))
  let target := ProbabilityMeasure.pi (α := fun _ : I => Cosets Γ) (fun _ : I => μ.toProbabilityMeasure)
  let law (s : ℕ × (I → G)) := productLaw Γ z s.1 s.2
  have ht : Tendsto law L (𝓝 target) :=
    product_tendsto Γ z μ hμ hd
  have he := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht (hB j)
  have hr := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp he
  have hab := Metric.tendsto_nhds.mp hr ε hε
  change {s : ℕ × (I → G) | dist ((law s).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε} ∈ L at hab
  exact (Filter.mem_prod_top.mp hab : ∀ᶠ n in atTop, ∀ x,
    dist ((law (n,x)).toMeasure (B j)).toReal (target.toMeasure (B j)).toReal < ε)

end Hecke

end BorderVNP
end Computability
end OAI

end
