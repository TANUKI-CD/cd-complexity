-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.BranchArithmetic
import OAI.Computability.BorderVNP.PackedDeckEnergyRun
import OAI.Computability.BorderVNP.PackedCuts
import OAI.Computability.BorderVNP.CrossingSplitRate
import OAI.Computability.VPVNP.ParseIncidenceDefs
import OAI.Computability.BorderVNP.ModelExtension
import OAI.Computability.BorderVNP.BranchCurveComponentField
import OAI.Computability.BorderVNP.CrossingCellBox

-- OAI/Computability/BorderVNP/BranchWeightedAffineEquation.lean
section

/-! # Reading the actual weighted affine equations

The affine equations produced from the finite graph cut can be evaluated using one
weighted table evaluation, a stored offset, and at most `h + 1` chart coordinates.
The formula is a polynomial identity and remains valid at a zero chart denominator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I E R : Type*} [Field E] [Field R] [Fintype I] {m : ℕ}

/-- Weighted offset from all prescribed coefficients and pinned parameter coordinates. -/
noncomputable def weightedOffset (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a : E) : E :=
  ∑ i, c i * a^e i + ∑ j : s, p j.val * a^(residualExponent e B s (.inr j))

omit [Fintype I] in
private theorem affineSlice_generic (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (r : MvPolynomial (Option (Fin m) ⊕ I) E) (hd : r.totalDegree ≤ 1) :
    algebraMap _ (ParameterField (Fin m) E) (affineSlice Y k r) =
      aeval (graphValues Y k) r * algebraMap _ _ (affineChartDen (K := E) k) := by
  let inc := algebraMap (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  have hu (j : Option (Fin m)) : inc (affineChartDen j) = homogeneousParameters (Fin m) E j := by
    cases j <;> simp [inc, affineChartDen, homogeneousParameters]
  have hn : inc (affineChartDen k) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [affineChartDen]
  have he (j) : graphValues Y k j * inc (affineChartDen k) = inc (affineGraphNums Y k j) := by
    cases j with
    | inl l =>
      change _ / _ * inc (affineChartDen k) = inc (affineChartDen l)
      rw [← hu, ← hu, div_mul_cancel₀ _ hn]
    | inr i =>
      change inc (eval₂Hom C Y (X i)) * _ = inc (Y i * _)
      rw [eval₂Hom_X', map_mul]
  rw [← eval_affineParameter, affineSlice, eval_clearedSubstitution _ (graphValues Y k) _ _
    (fun i => by simpa only [eval_affineParameter] using he i) _ hd, pow_one, eval_affineParameter]

/-- An equality of formal polynomials gives the compact affine numerator of the actual
weighted graph slice. In particular it holds at all points off and on the chart boundary. -/
theorem affineSlice_weighted (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a : E) :
    affineSlice Y k (graphSliceRow c s p e B a) =
      affineChartDen k * ((∑ i, Y i * C (a^e i)) - C (weightedOffset c s p e B a)) +
      ∑ j : s, affineChartDen ((_root_.finSuccEquiv m) j.val) * C (a^(residualExponent e B s (.inr j))) := by
  classical
  let inc := algebraMap (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  let emb := algebraMap E (ParameterField (Fin m) E)
  let den := affineChartDen (K := E) k
  have hconst (u) : inc (C u) = emb u := (IsScalarTower.algebraMap_apply E (MvPolynomial (Fin m) E) _ u).symm
  have ho (i : I) : graphValues Y k (.inr i) = inc (Y i) := by
    change inc (eval₂Hom C Y (X i)) = _
    rw [eval₂Hom_X']
  have hu (j : Option (Fin m)) : inc (affineChartDen j) = homogeneousParameters (Fin m) E j := by
    cases j <;> simp [inc, affineChartDen, homogeneousParameters]
  have hn : inc den ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [den, affineChartDen]
  have hp (l : Option (Fin m)) : graphValues Y k (.inl l) * inc den = inc (affineChartDen l) := by
    change _ / _ * inc den = _
    rw [← hu, ← hu, div_mul_cancel₀ _ hn]
  apply IsFractionRing.injective (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  change inc _ = inc _
  rw [show inc (affineSlice Y k (graphSliceRow c s p e B a)) =
    aeval (graphValues Y k) (graphSliceRow c s p e B a) * inc den from
      affineSlice_generic Y k _ (graphSliceRow_degree ..)]
  simp only [graphSliceRow, map_sum, map_mul, aeval_C, Fintype.sum_sum_type, fiberResiduals, Sum.elim_inl,
    Sum.elim_inr, map_sub, aeval_X, ho, weightedOffset, hconst, map_add, add_mul, Finset.sum_mul,
    mul_sub, Finset.mul_sum, residualExponent, mul_add]
  have hrow (j : s) (u : ParameterField (Fin m) E) :
      graphValues Y k (.inl ((_root_.finSuccEquiv m) j.val)) * u * inc den =
        inc (affineChartDen ((_root_.finSuccEquiv m) j.val)) * u := by
    rw [mul_right_comm, hp]
  simp only [sub_mul, Finset.sum_sub_distrib, hrow]
  dsimp only [den, emb]
  ring_nf
  have ht (i : I) : inc (Y i) * algebraMap E (ParameterField (Fin m) E) (a^e i) * inc (affineChartDen k) =
      inc (affineChartDen k) * inc (Y i) * algebraMap E (ParameterField (Fin m) E) (a^e i) := by ring
  simp_rw [ht]
  ring

/-- Division-free reader for the exact advice-field equation, including every input
where the chart denominator vanishes. The first sum is the single weighted table
evaluation and the offset is an advice scalar. -/
theorem eval_weighted_affineEquation (f : E →+* R) (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a v : Fin m → E) (i : Fin m) (t : R) (x : Fin m → R) :
    let value := eval₂Hom f x
    let den := value (affineChartDen (K := E) k)
    eval₂Hom f (fun o : Option (Fin m) => o.elim t x)
      (affineEquation Y k (fun j => graphSliceRow c s p e B (a j)) v i) =
      den * ((∑ j, value (Y j) * (f (a i))^(e j)) - f (weightedOffset c s p e B (a i))) +
      (∑ j : s, value (affineChartDen ((_root_.finSuccEquiv m) j.val)) * (f (a i))^(residualExponent e B s (.inr j))) +
      t * (value (affineChartNum k i) - f (v i) * den) := by
  intro value den
  have ev (r : MvPolynomial (Fin m) E) : eval₂Hom f (fun o : Option (Fin m) => o.elim t x)
      (rename some r) = value r := by rw [coe_eval₂Hom, eval₂_rename]; rfl
  simp only [affineEquation, map_add, map_mul, ev, eval₂Hom_X', Option.elim_none, affineSlice_weighted,
    map_sub, map_sum, eval₂Hom_C, map_pow, den, value]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchNumberedReader.lean
section

/-! # The numbered universal table in the affine-equation reader

The chart variables use the enumeration of production labels of the universal grammar.
For every assignment to these variables, the degree-component sum in the weighted
affine equation is exactly one dynamic-programming table entry. All degree-component
monomials are accounted for, even when a coefficient specializes to zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable

variable {E R : Type*} [Field E] [Field R] {v k s : ℕ}

/-- Read grammar production labels from the numbered parameter vector. -/
noncomputable def numberedGrammar (x : Fin (parameterCount v k s) → R) :
    ParseGrammar R (Fin v) (State (Fin v) s) (k+1) where
  terminal j i := x (Fintype.equivFin _ (.inl (j,i)))
  binary d j r l u := x (Fintype.equivFin _ (.inr ⟨d,j,r,l,u⟩))

/-- Evaluating any one coordinate of the numbered table reads the corresponding
coefficient of the specialized grammar polynomial. -/
theorem eval_numberedTable (f : E →+* R) (x : Fin (parameterCount v k s) → R)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    eval₂Hom f x (numberedTable E v k s ν) =
      ((numberedGrammar x).eval (Fin.last k) 0).coeff ν.val := by
  let G := numberedGrammar x
  have he : G.labelValue = x ∘ Fintype.equivFin _ := by
    funext j
    rcases j with ⟨j,i⟩ | ⟨d,j,r,l,u⟩ <;> rfl
  rw [numberedTable, coe_eval₂Hom, eval₂_rename, eval₂_map,
    show f.comp (Int.castRingHom E) = Int.castRingHom R from Subsingleton.elim .., ← he]
  exact G.specialize_coefficient _ _ _

/-- The full weighted sum of the numbered table's coordinates is one entry in the
shared layer-by-layer table, evaluated at the indicated powers of the slice scalar. -/
theorem numberedTable_weighted [Fintype (DegreeMonomial (Fin v) (k+1))] (f : E →+* R)
    (x : Fin (parameterCount v k s) → R) (a : R) :
    ∑ ν : DegreeMonomial (Fin v) (k+1), eval₂Hom f x (numberedTable E v k s ν) *
      a ^ digitExponent (k+2) ν.val =
    (tableRows (numberedGrammar x) (fun i => a^((k+2)^i.val)) (k+1) le_rfl)[k][0] := by
  classical
  rw [show (tableRows (numberedGrammar x) (fun i => a^((k+2)^i.val)) (k+1) le_rfl)[k][0] =
      eval (fun i => a^((k+2)^i.val)) ((numberedGrammar x).eval (Fin.last k) 0) from
    tableRows_correct _ _ _ _ (Fin.last k) 0, eval_at_digit_powers]
  simp_rw [eval_numberedTable]
  let p := (numberedGrammar x).eval (Fin.last k) 0
  have hh : p.IsHomogeneous (k+1) := (numberedGrammar x).eval_isHomogeneous (Fin.last k) 0
  let inc (i : p.support) : DegreeMonomial (Fin v) (k+1) :=
    ⟨i.val, Classical.byContradiction fun he => (mem_support_iff.mp i.property) (hh.coeff_eq_zero he)⟩
  have hi : Function.Injective inc := fun i j h => Subtype.ext (congrArg (fun q : DegreeMonomial (Fin v) (k+1) => q.val) h)
  change _ = ∑ i ∈ p.support, p.coeff i * a ^ digitExponent (k+2) i
  rw [← Finset.sum_coe_sort p.support]
  symm
  apply Fintype.sum_of_injective inc hi
  · intro ν hn
    have h : ν.val ∉ p.support := fun h => hn ⟨⟨ν.val, h⟩, Subtype.ext rfl⟩
    rw [notMem_support_iff.mp h, zero_mul]
  · intro i
    rfl

/-- Evaluation of the selected branch equation for the actual universal numbered
coefficient map. The only access to the output coefficient vector is via its scalar offset. -/
theorem eval_numbered_affineEquation [Fintype (DegreeMonomial (Fin v) (k+1))] (f : E →+* R)
    (chart : Option (Fin (parameterCount v k s))) (c : DegreeMonomial (Fin v) (k+1) → E)
    (pins : Finset (Fin (parameterCount v k s + 1))) (p : Fin (parameterCount v k s + 1) → E)
    (a target : Fin (parameterCount v k s) → E) (i : Fin (parameterCount v k s)) (t : R)
    (x : Fin (parameterCount v k s) → R) :
    let e := fun ν : DegreeMonomial (Fin v) (k+1) => digitExponent (k+2) ν.val
    let B := (k+2)^v
    let val := eval₂Hom f x
    let den := val (affineChartDen (K := E) chart)
    let row := fun j => graphSliceRow c pins p e B (a j)
    eval₂Hom f (fun o : Option (Fin (parameterCount v k s)) => o.elim t x)
      (affineEquation (numberedTable E v k s) chart row target i) =
      den * ((tableRows (numberedGrammar x) (fun j => (f (a i))^((k+2)^j.val)) (k+1) le_rfl)[k][0] -
        f (weightedOffset c pins p e B (a i))) +
      (∑ j : pins, val (affineChartDen ((_root_.finSuccEquiv _) j.val)) *
        (f (a i))^(residualExponent e B pins (.inr j))) +
      t * (val (affineChartNum chart i) - f (target i) * den) := by
  intro e B val den row
  rw [show eval₂Hom f (fun o : Option (Fin (parameterCount v k s)) => o.elim t x)
      (affineEquation (numberedTable E v k s) chart row target i) = _ from
    eval_weighted_affineEquation f _ chart c pins p e B a target i t x]
  rw [numberedTable_weighted f x]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchConstruction.lean
section

/-!
# From image closure to the finite advice-field branch

This is the curve construction of Proposition 9.2. The coefficient map and prescribed
point are defined over a finite field. The hypothesis is membership in the actual
image closure over its algebraic closure. The resulting system is in the original
affine parameters and one deformation variable, has bounded degree and uses the
weighted rows specified by finite scalar advice. Its generic point specializes all
prescribed output coordinates simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial

variable {E₀ : Type v} {K : Type u} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K]
  [Algebra E₀ K] {I : Type*} [Fintype I] {h : ℕ}

private theorem map_graphSliceRow {E L : Type*} [Field E] [Field L] (f : E →+* L)
    (c : I → E) (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    map f (graphSliceRow c s p e B a) = graphSliceRow (f ∘ c) s (f ∘ p) e B (f a) := by
  simp only [graphSliceRow, map_sum, map_mul, map_C, map_pow]
  apply Finset.sum_congr rfl
  intro j _
  cases j <;> simp [fiberResiduals]

/-- Advice data for the weighted slices and the affine deformation. -/
structure CurveAdvice (E : Type*) (h : ℕ) where
  /-- Index of the chosen standard projective chart. -/
  chart : Option (Fin h)
  /-- Parameter coordinates fixed during the first finite cut. -/
  pins : Finset (Fin (h+1))
  /-- Constants used in these coordinate hyperplanes. -/
  pinValue : Fin (h+1) → E
  /-- Scalars selecting the weighted slices. -/
  scalar : Fin h → E
  /-- Constant displacement yielding a generically nonsingular curve. -/
  target : Fin h → E

/-- The square branch system computed from the advice, before any specialization of t. -/
noncomputable def CurveAdvice.equations {E : Type*} [Field E] (advice : CurveAdvice E h)
    (Y : I → MvPolynomial (Fin h) E) (c : I → E) (e : I → ℕ) (B : ℕ) :
    Fin h → MvPolynomial (Option (Fin h)) E :=
  affineEquation Y advice.chart
    (fun i => graphSliceRow c advice.pins advice.pinValue e B (advice.scalar i)) advice.target

/-- Each full row has total degree at most the table degree plus two. -/
theorem CurveAdvice.equations_degree {E : Type*} [Field E] (advice : CurveAdvice E h)
    (Y : I → MvPolynomial (Fin h) E) (c : I → E) (e : I → ℕ) (d B : ℕ)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (j : Fin h) :
    (advice.equations Y c e B j).totalDegree ≤ d+2 :=
  affineEquation_degree Y advice.chart hd _ (fun _ => graphSliceRow_degree ..) advice.target j

set_option maxHeartbeats 2000000 in
/-- The finite field, bounded equations, geometric branch, arithmetic branch and finite
residue field arise from the full closure hypothesis. Both extension factors are explicit;
the number of field constants stored for the weighted rows is polynomial in the parameter
count. -/
theorem branches_of_imageClosure (Y : I → MvPolynomial (Fin h) E₀) (c : I → E₀)
    (e : I → ℕ) (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin h → K => fun i => eval x (map (algebraMap E₀ K) (Y i))))) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
        max (displacementDegree h d (d+1)) 1 ∧
      ∃ (advice : CurveAdvice E h),
        let YE := fun i => map (algebraMap E₀ E) (Y i)
        let cE := algebraMap E₀ E ∘ c
        let G := advice.equations YE cE e B
        (∀ i, (G i).totalDegree ≤ d+2) ∧
          Nonempty (GeometricBranch (fun i => map E.subtype (YE i)) (E.subtype ∘ cE)
            (fun i => genericRow (map E.subtype (G i)))) ∧
          ∃ branch : GeometricBranch YE cE (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  classical
  let T := DeformationField K
  have : Infinite T := Infinite.of_injective (algebraMap K T) (algebraMap K T).injective
  let t := algebraMap (Polynomial K) T Polynomial.X
  let yK := fun i => map (algebraMap E₀ K) (Y i)
  let cK := algebraMap E₀ K ∘ c
  have hyK (i) : (yK i).totalDegree ≤ d := (Finset.sup_mono (support_map_subset _ _)).trans (hY i)
  obtain ⟨k,E₁,hE₁,hcard₁,hk,s,p,a,hcut,z,hz⟩ := exists_finite_slices yK c e d B hh hyK he hB hc
  let := Fintype.ofFinite E₁
  let D₁ := fun i => graphSliceRow ((algebraMap E₀ E₁) ∘ c) s p e B (a i)
  let D := fun i => map E₁.subtype (D₁ i)
  have hD (i) : (D i).totalDegree ≤ 1 :=
    (Finset.sup_mono (support_map_subset E₁.subtype (D₁ i))).trans
      (graphSliceRow_degree (E := E₁) _ s p e B (a i))
  obtain ⟨E₂,hE₂,hcard₂,v,f,hv,q,heq⟩ := choose_affine_slice_target (T := T) E₁ yK k hyK D hD
  let E := E₂.restrictScalars E₀
  have : Finite E := hE₂
  let vv := E₂.subtype ∘ v
  obtain ⟨M⟩ := geometric_branch_of_finite_slice yK k hk D hD hyK hcut z cK hz.1 hz.2 vv f hv q heq
  let inc : E →+* K := E.subtype
  let inc₁ : E₁ →+* K := E₁.subtype
  let lift : E₁ →+* E := algebraMap E₁ E₂
  let vE : Fin h → E := v
  let advice : CurveAdvice E h := ⟨k,s,lift ∘ p,lift ∘ a,vE⟩
  let yE := fun i => map (algebraMap E₀ E) (Y i)
  let cE := algebraMap E₀ E ∘ c
  let G := advice.equations yE cE e B
  have yi : (fun i => map inc (yE i)) = yK := by
    funext i; rw [show yE i = map (algebraMap E₀ E) (Y i) from rfl, map_map]; rfl
  have ci : inc ∘ cE = cK := rfl
  have di (i) : map inc (graphSliceRow cE s (lift ∘ p) e B (lift (a i))) = D i := by
    change map inc _ = map inc₁ (graphSliceRow ((algebraMap E₀ E₁) ∘ c) s p e B (a i))
    rw [map_graphSliceRow inc, map_graphSliceRow inc₁]
    rfl
  have gi (i) : map (deformationMap inc) (genericRow (G i)) =
      affineRow k t (fun j => map (algebraMap K T) (affineSlice yK k (D j))) (algebraMap K T ∘ vv) i := by
    rw [genericRow_map]
    let D₂ := fun j => graphSliceRow cE s (lift ∘ p) e B (lift (a j))
    change genericRow (map inc (affineEquation yE k D₂ vE i)) = _
    rw [map_affineEquation inc, yi, show (fun j => map inc (D₂ j)) = D from funext di]
    change genericRow (affineEquation yK k D vv i) = _
    exact specialize_affineEquation (algebraMap K T) yK k D vv i t
  have m : GeometricBranch (fun i => map inc (yE i)) (inc ∘ cE)
      (fun i => map (deformationMap inc) (genericRow (G i))) := by
    rw [yi, ci, funext gi]
    exact M
  have geom : GeometricBranch (fun i => map inc (yE i)) (inc ∘ cE)
      (fun i => genericRow (map inc (G i))) := by
    rw [← funext (fun i => genericRow_map inc (G i))]
    exact m
  have hcard : Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
      max (displacementDegree h d (d+1)) 1 := by
    change Nat.card E₂ ≤ _
    rw [Nat.card_eq_fintype_card] at hcard₁
    exact hcard₂.trans (Nat.mul_le_mul_right _ hcard₁)
  exact ⟨E,hE₂,hcard,advice,advice.equations_degree yE cE e d B
    (fun i => (Finset.sup_mono (support_map_subset _ _)).trans (hY i)),
    ⟨geom⟩, advice_field_branch inc yE cE _ m⟩

/-- The finite field, bounded equations, generically nonsingular branch and arithmetic
residue field arise from the full closure hypothesis. Both extension factors are explicit;
the number of field constants stored for the weighted rows is polynomial in the parameter
count. -/
theorem branch_of_imageClosure (Y : I → MvPolynomial (Fin h) E₀) (c : I → E₀)
    (e : I → ℕ) (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin h → K => fun i => eval x (map (algebraMap E₀ K) (Y i))))) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
        max (displacementDegree h d (d+1)) 1 ∧
      ∃ (advice : CurveAdvice E h),
        let YE := fun i => map (algebraMap E₀ E) (Y i)
        let cE := algebraMap E₀ E ∘ c
        let G := advice.equations YE cE e B
        (∀ i, (G i).totalDegree ≤ d+2) ∧
          ∃ branch : GeometricBranch YE cE (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  obtain ⟨E, hE, hcard, advice, hdeg, _, branch⟩ :=
    branches_of_imageClosure Y c e d B hh hY he hB hc
  exact ⟨E, hE, hcard, advice, hdeg, branch⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchAdviceBits.lean
section

/-! # Bit lengths of the finite fields used to choose the branch

The parameter count and degree are polynomial in the paper's size parameter `M`.
The number of output coordinates and their scalar exponents can be exponential. Every
extension-cardinality threshold used to choose the slices and the displacement vector
has polynomial binary logarithm under precisely these bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP VPVNP.RadicalCertificate

private theorem clog_max {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded (fun m ↦ Nat.clog 2 (f m)))
    (hg : PolynomiallyBounded (fun m ↦ Nat.clog 2 (g m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (max (f m) (g m))) :=
  (PolynomiallyBounded.clog_add hf hg).of_le fun m ↦ Nat.clog_mono_right _ (by omega)

private theorem perron_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (perronSimplexBound (h m) (d m))) := by
  let c := fun k ↦ (PolynomiallyBounded.const k).clog
  exact PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_add hd (c 1))) hh)

private theorem fiber_pin_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (fiberPinBound (h m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hH := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul (c 2).clog hd)
    ((c 4).mul (hh.add (c 2)))
  exact PolynomiallyBounded.clog_mul (c 2).clog (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hH hd) (c 1).clog) hh)

private theorem mixture_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (mixtureBound (h m) (B m) (n m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hrad := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul
    (clog_max hB (c 1).clog) (((hh.add (c 1)).mul hd).add (c 1)).clog) hh
  exact PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog_mul hB hn)
    (PolynomiallyBounded.clog_mul (hh.add (c 1)).clog hrad)

/-- The finite constant grid for all fiber cuts has polynomial bit length, even with
exponentially many output coordinates and exponentially large slice exponents. -/
theorem sliceGridBound_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (n m))) := by
  let c := PolynomiallyBounded.const
  have hgeom := clog_max (c 3).clog (PolynomiallyBounded.clog_mul (c 2).clog
    (perron_clog (hh.add (c 2)) (hd.add (c 3)).clog))
  exact clog_max (fiber_pin_clog (hh.add (c 1)) hgeom) (mixture_clog hh (hd.add (c 1))
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hB hh.clog) (c 1).clog)
    (PolynomiallyBounded.clog_add (hh.add (c 1)).clog hn))

/-- The exceptional polynomial in the generic displacement variables has singly
exponential degree, measured in the same size parameter as the grid for the fiber. -/
theorem displacementDegree_clog {h d r : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (r m))) := by
  let c := PolynomiallyBounded.const
  exact perron_clog (hh.add (c 1))
    ((((hh.mul ((c 2).mul hr)).add (c 1)).mul (hd.add (c 1))).add (c 1)).clog

/-- Each extension produced by the grid construction keeps polynomial bit length. -/
theorem grid_field_card_clog {q e D : ℕ → ℕ}
    (hq : PolynomiallyBounded (fun m ↦ Nat.clog 2 (q m)))
    (hD : PolynomiallyBounded (fun m ↦ Nat.clog 2 (D m)))
    (he : ∀ m, e m ≤ q m * max (D m) 1) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (e m)) :=
  (PolynomiallyBounded.clog_mul hq (clog_max hD (PolynomiallyBounded.const 1).clog)).of_le
    fun m ↦ Nat.clog_mono_right _ (he m)

/-- The entire matrix of row advice (one scalar, offset, target and `h` slopes per row)
requires polynomially many bits over the final field. -/
theorem slice_advice_bits {h e : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (he : PolynomiallyBounded (fun m ↦ Nat.clog 2 (e m))) :
    PolynomiallyBounded (fun m ↦ h m * (h m + 3) * Nat.clog 2 (e m)) :=
  (hh.mul (hh.add (PolynomiallyBounded.const 3))).mul he

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchAdviceBitsTable.lean
section

/-! # The size bounds specialized to the universal homogeneous table

The paired family of degree `n` has `2n` variables, so all its coordinates fit in
`(n+1)^(2n)` digit slots. The table for a gate budget `s` uses the actual terminal and
binary-production labels from Lemma 2.2. Its degree in those parameters is at most
`2n−1`. Size estimates below are indexed by `M`, allowing `s` to grow faster than a
polynomial in `n` while `n,s ≤ M`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP

private theorem digit_le_of_degree {k n : ℕ} (ν : DegreeMonomial (Fin k) n) (i : Fin k) :
    ν.val i ≤ n := (Finsupp.le_degree i ν.val).trans ν.prop.le

/-- The number of formal coefficient coordinates is bounded by the full digit box. -/
theorem card_degreeMonomial_le (k n : ℕ) :
    Nat.card (DegreeMonomial (Fin k) n) ≤ (n+1)^k := by
  let enc (ν : DegreeMonomial (Fin k) n) (i : Fin k) : Fin (n+1) := ⟨ν.val i, Nat.lt_succ_of_le (digit_le_of_degree ν i)⟩
  have hinj : Function.Injective enc := fun x y eq ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg Fin.val (congrFun eq i)
  simpa only [Nat.card_eq_fintype_card (α := Fin k → Fin (n+1)), Fintype.card_fun, Fintype.card_fin]
    using Nat.card_le_card_of_injective enc hinj

/-- The paper's digit exponent on all degree-`n` monomials, including non-multilinear
monomials whose prescribed coefficient is zero. -/
def pairedDegreeExponent (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) : ℕ :=
  digitExponent (n+1) ν.val

/-- The slice coefficients occupy distinct slots, also at length zero. -/
theorem pairedDegreeExponent_injective (n : ℕ) : Function.Injective (pairedDegreeExponent n) := by
  cases n with
  | zero =>
    intro x y _
    apply Subtype.ext
    apply Finsupp.ext
    exact fun i ↦ Fin.elim0 (i.cast (by decide))
  | succ n =>
    intro x y eq
    exact Subtype.ext (DFunLike.coe_injective (digitExponent_inj (by omega)
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree x i))
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree y i)) eq))

/-- All original coefficient slots are below the first hyperplane exponent. -/
theorem pairedDegreeExponent_lt (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) :
    pairedDegreeExponent n ν < (n+1)^(2*n) := by
  cases n with
  | zero => simp [pairedDegreeExponent, digitExponent]
  | succ n => exact digitExponent_lt (by omega) (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree ν i))

/-- Number of advice input parameters in the genuine universal parse table. -/
def pairedTableParameters (n s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin (2*n)) (ParseTable.State (Fin (2*n)) s) n)

/-- The table has polynomially many labels in the length and gate budget. -/
theorem pairedTableParameters_le (n s : ℕ) :
    pairedTableParameters n s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
  cases n with
  | zero => simp [pairedTableParameters, ParseTable.State]
  | succ n =>
    simpa [pairedTableParameters] using ParseTable.parameter_count_le (Fin (2*(n+1))) n s

/-- The parameter count remains polynomial when both `n` and `s` are measured against `M`. -/
theorem pairedTableParameters_polynomial {n s : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded s) : PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m)) := by
  let c := PolynomiallyBounded.const
  have vars := (c 2).mul hn
  have states := (vars.add hs).add (c 1)
  exact ((states.mul vars).add ((hn.pow 2).mul (states.pow 3))).of_le fun m ↦ pairedTableParameters_le ..

/-- Actual simultaneous grid and displacement degree bounds for the paired table. -/
theorem pairedTable_choice_bits {n s : ℕ → ℕ} (hn : PolynomiallyBounded n) (hs : PolynomiallyBounded s) :
    let h := fun m ↦ pairedTableParameters (n m) (s m)
    let d := fun m ↦ 2 * n m - 1
    let B := fun m ↦ (n m + 1) ^ (2 * n m)
    let N := fun m ↦ Nat.card (DegreeMonomial (Fin (2 * n m)) (n m))
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (N m))) ∧
      PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (d m + 1))) := by
  let c := PolynomiallyBounded.const
  let vars := fun m ↦ 2 * n m
  have hv : PolynomiallyBounded vars := (c 2).mul hn
  have hd : PolynomiallyBounded (fun m ↦ 2 * n m - 1) := hv.of_le fun _ ↦ Nat.sub_le ..
  have hB := PolynomiallyBounded.clog_pow (hn.add (c 1)).clog hv
  have hh := pairedTableParameters_polynomial hn hs
  exact ⟨sliceGridBound_clog hh hd hB (hB.of_le fun m ↦ Nat.clog_mono_right _ (card_degreeMonomial_le ..)),
    displacementDegree_clog hh hd (hd.add (c 1))⟩

/-- Combined bit lengths of the two geometric choice thresholds at actual length and gate
budget, before extending the field of constants. -/
noncomputable def pairedChoiceBitBudget (n s : ℕ) : ℕ :=
  let h := pairedTableParameters n s
  let d := 2*n - 1
  Nat.clog 2 (sliceGridBound h d ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) +
    Nat.clog 2 (displacementDegree h d (d+1))

/-- One pair of constants works simultaneously for every length and gate budget below
`M`. They are chosen before the circuit, its size, its field, or its characteristic. -/
theorem uniform_paired_choice_bits :
    ∃ A c : ℕ, ∀ M n s : ℕ, n ≤ M → s ≤ M → pairedChoiceBitBudget n s ≤ A*(M+1)^c := by
  let budget (M : ℕ) (u : Fin (M+1) × Fin (M+1)) := pairedChoiceBitBudget u.1.val u.2.val
  have hmax (M : ℕ) := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (budget M)
  choose u _ hu using hmax
  have h₁ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).1.isLt
  have h₂ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).2.isLt
  obtain ⟨hgrid, hdisp⟩ := pairedTable_choice_bits h₁ h₂
  obtain ⟨A, c, hbound⟩ := (hgrid.add hdisp).exists_global_bound
  refine ⟨A, c, fun M n s hn hs ↦ ?_⟩
  let z : Fin (M+1) × Fin (M+1) := (⟨n, Nat.lt_succ_of_le hn⟩, ⟨s, Nat.lt_succ_of_le hs⟩)
  exact (Finset.le_sup (f := budget M) (Finset.mem_univ z)).trans ((hu M) ▸ hbound M)

/-- Both field extensions, and every scalar in the whole advised system of equations, fit
the polynomial-bit budget when the input length and gate budget are at most `M`. -/
theorem pairedTable_field_advice_bits (n s q₀ q₁ q₂ : ℕ → ℕ) (hn : ∀ m, n m ≤ m)
    (hs : ∀ m, s m ≤ m) (hq : PolynomiallyBounded (fun m ↦ Nat.clog 2 (q₀ m)))
    (first : ∀ m, q₁ m ≤ q₀ m * max (sliceGridBound (pairedTableParameters (n m) (s m))
      (2*n m-1) ((n m+1)^(2*n m)) (Nat.card (DegreeMonomial (Fin (2*n m)) (n m)))) 1)
    (second : ∀ m, q₂ m ≤ q₁ m * max (displacementDegree (pairedTableParameters (n m) (s m))
      (2*n m-1) (2*n m-1+1)) 1) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (q₂ m)) ∧
      PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m) *
        (pairedTableParameters (n m) (s m)+3) * Nat.clog 2 (q₂ m)) := by
  have hn' := PolynomiallyBounded.id.of_le hn
  have hs' := PolynomiallyBounded.id.of_le hs
  obtain ⟨h₁, h₂⟩ := pairedTable_choice_bits hn' hs'
  have he := grid_field_card_clog (grid_field_card_clog hq h₁ first) h₂ second
  exact ⟨he, slice_advice_bits (pairedTableParameters_polynomial hn' hs') he⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchTableConstruction.lean
section

/-!
# Proposition 9.2 for the degree-component universal circuit table

The coefficient vector includes every monomial of the prescribed total degree in the
paired variables. This theorem takes the image-closure inclusion obtained after the
common characteristic specialization and returns the finite arithmetic branch used by
the residue construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial ParseTable BranchSpecialization

set_option maxHeartbeats 2000000 in
/-- The actual paired table yields one branch over a finite extension of the already
chosen constant field. It realizes every prescribed coefficient in a single discrete
valuation ring, and every affine equation uses the weighted parse-table advice. -/
theorem numbered_branch_of_tableClosure (E₀ : Type v) (K : Type u) [Field E₀] [Fintype E₀]
    [Field K] [IsAlgClosed K] [Algebra E₀ K] (k s : ℕ) (p : MvPolynomial (Fin (2*(k+1))) ℤ)
    (hc : Int.castRingHom K ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable K (2*(k+1)) k s))) :
    let n := k+1
    let m := parameterCount (2*n) k s
    let _ := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
    ∃ E : IntermediateField E₀ K, Finite E ∧
      Nat.card E ≤ Fintype.card E₀ *
        max (sliceGridBound m (2*k+1) ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) 1 *
        max (displacementDegree m (2*k+1) (2*k+2)) 1 ∧
      ∃ advice : CurveAdvice E m,
        let Y := numberedTable E (2*n) k s
        let c := Int.castRingHom E ∘ coeffVector n p
        let G := advice.equations Y c (pairedDegreeExponent n) ((n+1)^(2*n))
        (∀ i, (G i).totalDegree ≤ 2*k+3) ∧
          ∃ branch : GeometricBranch Y c (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  classical
  intro n m inst
  let c := Int.castRingHom E₀ ∘ coeffVector n p
  have hcast {E : Type u} [Field E] (i : E₀ →+* E) : i ∘ c = Int.castRingHom E ∘ coeffVector n p := by
    have hc' : i.comp (Int.castRingHom E₀) = Int.castRingHom E := Subsingleton.elim _ _
    funext j
    exact RingHom.congr_fun hc' _
  have hclosure : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin m → K => fun i => eval x
        (map (algebraMap E₀ K) (numberedTable E₀ (2*n) k s i)))) := by
    change _ ∈ imageClosure (polynomialImage (fun i => map (algebraMap E₀ K) (numberedTable E₀ (2*n) k s i)))
    rw [hcast (algebraMap E₀ K), funext (numberedTable_map (algebraMap E₀ K) (2*n) k s)]
    exact hc
  obtain ⟨E,hE,hsize,a,hd,hg⟩ := branch_of_imageClosure (numberedTable E₀ (2*n) k s)
    c (pairedDegreeExponent n) (2*k+1) ((n+1)^(2*n)) (parameterCount_pos (by dsimp [n]; omega) k s)
    (numberedTable_degree E₀ (2*n) k s) (pairedDegreeExponent_injective n) (pairedDegreeExponent_lt n) hclosure
  have eqY := funext (numberedTable_map (algebraMap E₀ E) (2*n) k s)
  have eqc := hcast (algebraMap E₀ E)
  refine ⟨E,hE,?_,a,?_,?_⟩
  · rw [Nat.card_eq_fintype_card (α := DegreeMonomial (Fin (2*n)) n)]
    exact hsize
  · rw [← eqY, ← eqc]
    exact hd
  · rw [← eqY, ← eqc]
    exact hg

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueAdviceCircuit.lean
section

/-!
# Circuits for the actual branch equations

The polynomials used by the residue reader are the full cleared equations
produced by the chosen `CurveAdvice`. Their weighted sum of all degree-component
coordinates is computed by one shared grammar table. The coordinate pins and
affine deformation add only linearly many gates. This is a formal-polynomial
identity over the advice field, including when that field is finite.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable MvPolynomial
open scoped BigOperators Classical

variable {E : Type*} [Field E]

/-- Bound on the gate count of a selected full affine row, including its chart pins. -/
def adviceGateBudget (v k s : ℕ) :=
  tableGateBudget v (v+s+1) (k+1) + 2*(parameterCount v k s + 1) + 7

private theorem numbered_weightedTable (v k s : ℕ) (a : E)
    [Fintype (DegreeMonomial (Fin v) (k+1))] :
    (∑ i : DegreeMonomial (Fin v) (k+1), numberedTable E v k s i * C (a ^ digitExponent (k+2) i.val)) =
      weightedTable v (Fintype.card (Fin v)+s+1) (k+1) (Fintype.equivFin _)
        (fun i => a^((k+2)^i.val)) (Fin.last k) 0 := by
  rw [weightedTable_eq_coordinateSum]
  let P := (universalGrammar (Fin v) (State (Fin v) s) (k+1)).eval (Fin.last k) 0
  have hh : P.IsHomogeneous (k+1) := (universalGrammar ..).eval_isHomogeneous (Fin.last k) 0
  let inc (i : P.support) : DegreeMonomial (Fin v) (k+1) :=
    ⟨i.val, Classical.byContradiction fun h => (mem_support_iff.mp i.property) (hh.coeff_eq_zero h)⟩
  have hin : Function.Injective inc := fun i j he => Subtype.ext (congrArg (fun a : DegreeMonomial (Fin v) (k+1) => a.val) he)
  change _ = ∑ i ∈ P.support, rename _ (map (Int.castRingHom E) (P.coeff i)) * C _
  rw [← Finset.sum_coe_sort P.support]
  symm
  apply Fintype.sum_of_injective inc hin
  · intro i hi
    have h : i.val ∉ P.support := fun hm => hi ⟨⟨i.val,hm⟩,Subtype.ext rfl⟩
    change rename _ (map (Int.castRingHom E) (P.coeff i.val)) * C _ = 0
    rw [notMem_support_iff.mp h, map_zero, map_zero, zero_mul]
  · intro i
    rfl

private theorem chartDen_size {h : ℕ} (k : Option (Fin h)) :
    circuitSize (affineChartDen (K := E) k) = 0 := by
  cases k with
  | none => exact circuitSize_C (σ := Fin h) (1 : E)
  | some j => exact circuitSize_X j

private theorem chartRename_size {h : ℕ} (a : MvPolynomial (Fin h) E) :
    circuitSize (rename some a) ≤ circuitSize a := by
  rw [rename_eq_aeval]
  exact circuitSize_projection_le (fun j => Sum.inl (some j)) a

/-- The circuit bound for the literal equation of Proposition 9.2, not just its
evaluation on the finite coefficient field. -/
theorem CurveAdvice.equations_circuitSize (v k s : ℕ) [Fintype (DegreeMonomial (Fin v) (k+1))]
    (advice : CurveAdvice E (parameterCount v k s)) (c : DegreeMonomial (Fin v) (k+1) → E)
    (B : ℕ) (i : Fin (parameterCount v k s)) :
    circuitSize (advice.equations (numberedTable E v k s) c
      (fun ν => digitExponent (k+2) ν.val) B i) ≤ adviceGateBudget v k s := by
  let h := parameterCount v k s
  let a := advice.scalar i
  let out := weightedTable v (Fintype.card (Fin v)+s+1) (k+1) (Fintype.equivFin _)
    (fun j => a^((k+2)^j.val)) (Fin.last k) 0
  let den : MvPolynomial (Fin h) E := affineChartDen advice.chart
  let num : MvPolynomial (Fin h) E := affineChartNum advice.chart i
  let e (ν : DegreeMonomial (Fin v) (k+1)) := digitExponent (k+2) ν.val
  let offset := weightedOffset c advice.pins advice.pinValue e B a
  let term (j : advice.pins) : MvPolynomial (Fin h) E :=
    affineChartDen ((_root_.finSuccEquiv h) j.val) * C (a ^ residualExponent e B advice.pins (.inr j))
  have hout : circuitSize out ≤ tableGateBudget v (v+s+1) (k+1) := by
    simpa only [Fintype.card_fin] using circuitSize_weightedTable
      (n := k+1) (h := Fintype.card (Fin v)+s+1) (Fintype.equivFin _) (fun j => a^((k+2)^j.val))
      (Fin.last k) 0
  have hd : circuitSize den = 0 := chartDen_size _
  have hn : circuitSize num = 0 := chartDen_size _
  have hb : circuitSize (∑ j, term j) ≤ (h+1)*2 := by
    refine (HittingSet.circuitSize_finsetSum_le Finset.univ term 1 (fun j _ => ?_)).trans ?_
    · dsimp only [term]
      exact (circuitSize_binOp_le .mul ..).trans (by rw [chartDen_size, circuitSize_C])
    · rw [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right 2 (by simpa only [Fintype.card_fin] using advice.pins.card_le_univ)
  have ho := circuitSize_binOp_le .sub out (C offset)
  have hdo := circuitSize_binOp_le .mul den (out - C offset)
  have hrow := (chartRename_size _).trans (circuitSize_binOp_le .add (den*(out-C offset)) (∑ j, term j))
  have ht := circuitSize_binOp_le .mul (C (advice.target i)) den
  have hsub := (chartRename_size _).trans (circuitSize_binOp_le .sub num (C (advice.target i)*den))
  have hp := circuitSize_binOp_le .mul (X (none : Option (Fin h)))
    (rename some (num - C (advice.target i) * den))
  have hsum := circuitSize_binOp_le .add (rename some (den*(out-C offset) + ∑ j, term j))
    (X none * rename some (num - C (advice.target i)*den))
  rw [CurveAdvice.equations, affineEquation, affineSlice_weighted, numbered_weightedTable]
  change circuitSize (rename some (den*(out-C offset) + ∑ j, term j) +
    X none * rename some (num - C (advice.target i)*den)) ≤ _
  simp only [BinOp.apply, circuitSize_C, circuitSize_X, hd, hn] at ho hdo hrow ht hsub hp hsum
  unfold adviceGateBudget
  dsimp only [h] at *
  omega

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueAdviceBudget.lean
section

/-! # Uniform gate bound for the actual arithmetic-branch advice equations

Numbering the table coordinates and clearing its deformation parameter leaves a
degree-five bound, uniform in the advice field and the selected affine chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable

/-- A concrete common majorant for every arithmetic-branch advice equation. -/
theorem adviceGateBudget_le {v k s M : ℕ} (hv : v ≤ M) (hk : k ≤ M) (hs : s ≤ M) :
    adviceGateBudget v k s ≤ 64 * (M+1)^5 := by
  have hcount : parameterCount v k s ≤ (v+s+1)*v + (k+1)^2*(v+s+1)^3 := by
    simpa only [parameterCount, Fintype.card_fin] using parameter_count_le (Fin v) k s
  unfold adviceGateBudget tableGateBudget
  calc
    _ ≤ (k+1)*(v+s+1)*(2*v+3*((k+1)*(v+s+1)*(v+s+1))) +
        2*((v+s+1)*v + (k+1)^2*(v+s+1)^3 + 1) + 7 := by gcongr
    _ ≤ (M+1)*(M+M+1)*(2*M+3*((M+1)*(M+M+1)*(M+M+1))) +
        2*((M+M+1)*M + (M+1)^2*(M+M+1)^3 + 1) + 7 := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Polynomial coordinate, degree and circuit-size parameters give polynomial advice
gate counts, with the same exponent five in their common majorant. -/
theorem polynomiallyBounded_adviceGateBudget {v k s : ℕ → ℕ}
    (hv : PolynomiallyBounded v) (hk : PolynomiallyBounded k) (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => adviceGateBudget (v n) (k n) (s n)) := by
  let h := ((hv.add hk).add hs).add (.const 1)
  apply ((PolynomiallyBounded.const 64).mul (h.pow 5)).of_le
  intro n
  exact adviceGateBudget_le (M := v n+k n+s n) (by omega) (by omega) (by omega)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCommonBranch.lean
section

/-! # The arithmetic branch of the signed family in the common coefficient field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing Branch
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}

/-- The entire signed target vector, using the variable numbering of the actual branch. -/
noncomputable abbrev signedTarget (E : Type*) [Field E] (k : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :=
  Int.castRingHom E ∘ coeffVector (k+1) (rename ord (Pstar (k+1)))

/-- The advised chart equations on the full signed universal table. -/
noncomputable def signedEquations (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (advice : CurveAdvice E (pairedTableParameters (k+1) s)) :=
  let n := k+1
  letI := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
  advice.equations (numberedTable E (2*n) k s) (signedTarget E k ord)
    (pairedDegreeExponent n) ((n+1)^(2*n))

/-- The finite extension, scalar advice and actual nonsingular geometric branch
used for every query at this length. -/
structure AdvisedBranch (R : CommonField G aux q k s ord) where
  /-- Finite extension in which all the advised rows are defined. -/
  E : IntermediateField R.E₀ (AlgebraicClosure R.E₀)
  [finite : Finite E]
  /-- Chosen chart, slicing scalars, coordinate pins and displacement. -/
  advice : CurveAdvice E (pairedTableParameters (k+1) s)
  degree : ∀ i, (signedEquations E k s ord advice i).totalDegree ≤ 2*k+3
  /-- The nonsingular function-field branch through the prescribed coefficients. -/
  branch : GeometricBranch (numberedTable E (2*(k+1)) k s) (signedTarget E k ord)
    (fun i => genericRow (signedEquations E k s ord advice i))
  [finiteResidue : Finite (IsLocalRing.ResidueField branch.place)]

attribute [instance] AdvisedBranch.finite AdvisedBranch.finiteResidue

private theorem log_product_bound {a b c n : ℕ} (h : n ≤ a * max b 1 * max c 1) :
    Nat.clog 2 n ≤ Nat.clog 2 a + Nat.clog 2 b + Nat.clog 2 c := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add]
  refine h.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ?_) ?_)
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow

/-- The table closure from the common specialization supplies one finite branch.
Its field bit length costs only the initial constants and the two bounded
geometric choices. -/
theorem CommonField.exists_advisedBranch (R : CommonField G aux q k s ord) :
    ∃ chart : AdvisedBranch R, Nat.clog 2 (Nat.card chart.E) ≤
      Nat.clog 2 (Nat.card R.E₀) + pairedChoiceBitBudget (k+1) s := by
  let := Fintype.ofFinite R.E₀
  have hc := numbered_branch_of_tableClosure R.E₀ (AlgebraicClosure R.E₀)
    k s (rename ord (Pstar (k+1))) R.closure
  obtain ⟨E,hE,hcard,a,deg,b,hb⟩ := hc
  let chart : AdvisedBranch R := ⟨E,a,deg,b⟩
  refine ⟨chart,?_⟩
  have ht := log_product_bound hcard
  change Nat.clog 2 (Nat.card E) ≤ _
  rw [Nat.card_eq_fintype_card (α := R.E₀)]
  dsimp only [pairedChoiceBitBudget]
  rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*k+1+1 = 2*k+2 by omega, ← Nat.add_assoc]
  exact ht

/-- The same chosen entries, cast into the finite chart field, satisfy every
joint relation from the original shortening and cube. -/
theorem AdvisedBranch.preserves_tables {R : CommonField G aux q k s ord}
    (chart : AdvisedBranch R) :
    PreservesTables G aux (algebraMap R.E₀ chart.E ∘ R.entry) := by
  intro f hf
  have h := congrArg (algebraMap R.E₀ chart.E) (R.preserves f hf)
  rw [map_zero] at h
  have hc : (algebraMap R.E₀ chart.E).comp (Int.castRingHom R.E₀) =
      Int.castRingHom chart.E := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hc, Function.comp_def] using h

end Diagonal

end BorderVNP
end Computability
end OAI

end
