-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedCuts
import OAI.Computability.BorderVNP.CubeFirstMinimum
import Mathlib.RingTheory.Valuation.ValuationSubring
import OAI.Computability.BorderVNP.PackedDeckEnergyRun
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.GeneratorNormalization
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.CrossingProfileValue
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic
import OAI.Computability.BorderVNP.BranchCurveDimension
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Prod
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros

-- OAI/Computability/BorderVNP/ResidueOutputAtPlace.lean
section

/-!
# Reading prime-field boundary coordinates in the completed place

A regular coordinate which differs from a prime-field scalar by a nonunit at
the selected place has exactly that scalar as its Laurent constant coefficient.
This converts the output condition of Proposition 9.2 to the hypotheses of
the polynomial specialization and pin lemmas.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing HahnSeries MvPolynomial

variable {K : Type*} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V]
  (p : ℕ) [Fact p.Prime] [CharP V p] [CharP (ResidueField V) p]
  [Finite (ResidueField V)] [Algebra (ZMod p) K] [Algebra (ZMod p) (ResidueField V)]
  (s : V) (hs : Irreducible s)

/-- Regularity and value of a coefficient on the branch, expressed directly in
the Laurent completion used by the pin tests. -/
theorem completed_prime_output {y : K} (z : ZMod p) (hy : y ∈ V)
    (hz : y - algebraMap (ZMod p) K z ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    0 ≤ (ρ y).order ∧ (ρ y).coeff 0 = algebraMap (ZMod p) (ResidueField V) z := by
  let φ : ZMod p →+* V := ZMod.castHom (by rfl) V
  have hK : V.subtype.comp φ = algebraMap (ZMod p) K := RingHom.ext_zmod _ _
  have hκ : (residue V).comp φ = algebraMap (ZMod p) (ResidueField V) := RingHom.ext_zmod _ _
  let b : V := ⟨y, hy⟩
  have hb : b - φ z ∈ maximalIdeal V := by
    apply V.coe_mem_nonunits_iff.mp
    change y - (V.subtype.comp φ) z ∈ V.nonunits
    rwa [hK]
  have hres := (residue_eq_zero_iff _).mpr hb
  rw [map_sub, sub_eq_zero] at hres
  have he : branchLaurentExpansion p s hs K y =
      ofPowerSeries ℤ (ResidueField V) (branchExpansion p s hs b) :=
    branchLaurentExpansion_regular p s hs K b
  dsimp only
  rw [he]
  refine ⟨ofPowerSeries_nonnegative _, ?_⟩
  have hcoeff := ofPowerSeries_apply_coeff (Γ := ℤ) (branchExpansion p s hs b) 0
  rw [coeff_zero_branchExpansion, hres] at hcoeff
  exact hcoeff.trans (RingHom.congr_fun hκ z)

/-- The same completion evaluates the integer parse table, including coefficients
with repeated variables. -/
theorem completed_table_outputs {σ ι : Type*} (x : σ → K)
    (Y : ι → MvPolynomial σ ℤ) (c : ι → ZMod p)
    (hy : ∀ i, eval₂ (Int.castRingHom K) x (Y i) ∈ V)
    (hc : ∀ i, eval₂ (Int.castRingHom K) x (Y i) - algebraMap (ZMod p) K (c i) ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    ∀ i, let y := eval₂ (Int.castRingHom (LaurentSeries (ResidueField V))) (ρ ∘ x) (Y i)
         0 ≤ y.order ∧ y.coeff 0 = algebraMap (ZMod p) (ResidueField V) (c i) := by
  intro ρ i
  have h := completed_prime_output V p s hs (c i) (hy i) (hc i)
  change 0 ≤ (ρ ((eval₂Hom (Int.castRingHom K) x) (Y i))).order ∧
    (ρ ((eval₂Hom (Int.castRingHom K) x) (Y i))).coeff 0 = _ at h
  rw [map_eval₂Hom, Subsingleton.elim (ρ.comp (Int.castRingHom K)) (Int.castRingHom _)] at h
  exact h

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueNumberedQuery.lean
section

/-!
# The signed row on the numbered coefficient table

The geometric branch is constructed for a table on `2n` variables, with
every grammar label numbered. Reindexing the paired signed polynomial and
the requested monomials gives the signed live contraction over precisely
that table. The row degree is bounded before evaluation at any branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The full degree monomial obtained by numbering the paired input variables. -/
noncomputable def numberedMonomial {n : ℕ} (e : Fin n × Bool ≃ Fin (2*n))
    (d : DegreeMonomial (Fin n × Bool) n) : DegreeMonomial (Fin (2*n)) n :=
  ⟨d.val.mapDomain e, (Finsupp.degree_mapDomain _ _).trans d.property⟩

/-- Numbering both the queried degree monomial and the signed polynomial preserves
the coefficient value at every physical query. -/
theorem numbered_live_eq_eval {n : ℕ} {K : Type*} [CommRing K] (e : Fin n × Bool ≃ Fin (2*n))
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (rename e (Pstar n))))
        (queryPolynomial K (fun l r => numberedMonomial e (pairedQuery layout pins l r))) := by
  rw [live_eq_eval, eval_queryPolynomial, eval_queryPolynomial, map_rename]
  congr 1
  funext l
  apply Finset.prod_congr rfl
  intro r _
  exact (coeff_rename_mapDomain e e.injective _ _).symm

/-- The polynomial in the numbered parameters used by a substituted row. -/
noncomputable def numberedSubstituted (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E :=
  ∑ links, ∏ proc, numberedTable E _ k s (numberedMonomial e (pairedQuery layout pins links proc))

/-- The degree budget of the substituted row comes from one bounded-degree table
coordinate per live processor, independently of the number of shared wire assignments. -/
theorem numberedSubstituted_degree (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : (numberedSubstituted E k s e layout pins).totalDegree ≤
      Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun proc _ => numberedTable_degree E _ k s (numberedMonomial e (pairedQuery layout pins links proc)))

variable {β ι E κ : Type*} [Field E] [Field κ] [Fintype β] [Fintype ι]

/-- The exact pin row evaluated on the numbered system whose closure is used in §9. -/
theorem numbered_signed_pinRow (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (φ : E →+* LaurentSeries κ) (v : Fin (parameterCount (2*(k+1)) k s) → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (Ω : Index β (Fin (parameterCount (2*(k+1)) k s)) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order)
    (hc : ∀ a, (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a))
    (i : Index β (Fin (parameterCount (2*(k+1)) k s)) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (numberedSubstituted E k s e layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  let Q := queryPolynomial (ZMod p) (fun l r => numberedMonomial e (pairedQuery layout pins l r))
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v (numberedTable E _ k s) c hy hc Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) (numberedTable E _ k s) Q =
      numberedSubstituted E k s e layout pins := substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from
    (numbered_live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _
    ((numberedSubstituted_degree E k s e layout pins).trans hL) _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueNumberedExpansion.lean
section

/-!
# Relabeling the assigned terms of a substituted row

The production labels read by the physical network and the numbers read by the
residue evaluator index the same coefficient parameters. Numbering a complete
expansion preserves its weights and sends each exponent vector to the
correspondingly numbered exponent vector, including repeated occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Branch ParseTable
open scoped BigOperators Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]
variable {E : Type*} [Field E]

/-- The numbered contraction used at the geometric branch is precisely the relabeling
of the signed diagonal's substituted polynomial. -/
theorem numberedSubstituted_eq_rename (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    numberedSubstituted E k s e layout pins = rename (numberedLabelEquiv e k s)
      (substituted E k s layout pins) := by
  have hm (μ : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :
      numberedMonomial e μ = degreeEquiv e (k+1) μ :=
    Subtype.ext (degreeEquiv_val e μ).symm
  simp only [numberedSubstituted, substituted, map_sum, map_prod, hm, numberedTable_reindex]

/-- Any assignment expansion of the physical row yields the same assignment
expansion on the numbered variables after mapping every multiplicity vector. -/
theorem numberedSubstituted_expand {Path : Type*} [Fintype Path] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (μ : Path → PairedParameters k s →₀ ℕ) (a : Path → E)
    (hex : substituted E k s layout pins = ∑ i, monomial (μ i) (a i)) :
    numberedSubstituted E k s e layout pins =
      ∑ i, monomial ((μ i).mapDomain (numberedLabelEquiv e k s)) (a i) := by
  rw [numberedSubstituted_eq_rename, hex, map_sum]
  simp only [rename_monomial]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueNumberedClosure.lean
section

/-!
# Variable numbering before the border construction

Bijective renaming reorders the coefficient space, including all nonsquarefree
monomials, and reuses precisely the original shared arithmetic gates. It
therefore commutes with degree-component closure at the same gate budget.
This gives the §9.2 input directly from the border hypothesis for the signed
polynomial in paired variables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {V W K : Type*} [Field K]

private noncomputable def pullIndex (e : V ≃ W) (d : ℕ) (i : DegreeMonomial W d) : DegreeMonomial V d :=
  ⟨i.val.mapDomain e.symm, (Finsupp.degree_mapDomain _ _).trans i.property⟩

private theorem pull_coeff (e : V ≃ W) (d : ℕ) (P : MvPolynomial V K) (i : DegreeMonomial W d) :
    coeffVector d (rename e P) i = coeffVector d P (pullIndex e d i) := by
  have he : (i.val.mapDomain e.symm).mapDomain e = i.val := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  change (rename e P).coeff i.val = P.coeff (i.val.mapDomain e.symm)
  simpa only [he] using coeff_rename_mapDomain e e.injective P (i.val.mapDomain e.symm)

/-- Reordering variables transports the affine image closure at the same gate count. -/
theorem geometricApprox_rename_equiv (e : V ≃ W) {d s : ℕ} {P : MvPolynomial V K}
    (h : geometricApprox d s P) : geometricApprox d s (rename e P) := by
  let f (i : DegreeMonomial W d) : MvPolynomial (DegreeMonomial V d) K := X (pullIndex e d i)
  have hc := imageClosure_polynomial h f
  unfold geometricApprox
  rw [show coeffVector d (rename e P) = (fun i => eval (coeffVector d P) (f i)) from
    funext fun i => (pull_coeff e d P i).trans (eval_X _).symm]
  refine imageClosure_mono ?_ hc
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  let proj : VPVNP.Projection K V W := fun i => .inl (e i)
  have hp : proj.hom = (rename (R := K) e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [VPVNP.Projection.hom]
    · intro i
      simp [VPVNP.Projection.hom, proj]
  exact ⟨m, hm, c.subst proj id, by
    rw [VPVNP.Circuit.project_polynomial, hp]
    exact funext fun i => (pull_coeff e d c.polynomial i).trans (eval_X _).symm⟩

/-- Bijective numbering gives equivalent degree-component border approximations. -/
theorem borderApprox_rename_equiv_iff (e : V ≃ W) (d s : ℕ) (P : MvPolynomial V K) :
    BorderApprox d s (rename e P) ↔ BorderApprox d s P := by
  unfold BorderApprox
  rw [map_rename]
  constructor
  · intro h
    have h' := geometricApprox_rename_equiv e.symm h
    simpa only [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply] using h'
  · exact geometricApprox_rename_equiv e

/-- The full numbered-table closure needed to specialize the signed family. -/
theorem numbered_signed_tableClosure {F : Type*} [Field F] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (h : BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1)))) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) (rename e (Pstar (k+1))) ∈
      imageClosure (BranchSpecialization.polynomialImage
        (Branch.numberedTable (AlgebraicClosure F) (2*(k+1)) k s)) := by
  apply Branch.numbered_table_closure_of_borderApprox
  rw [map_rename, borderApprox_rename_equiv_iff]
  exact h

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReduction.lean
section

/-! # One finite characteristic for all inputs to the border diagonal

The fixed tables are chosen before the length. The prime, their joint reduction
and the closure of the full signed coefficient vector are then chosen together.
In characteristic zero the prime may depend on the length. In positive
characteristic the field of fixed constants can be chosen once for all lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing BranchSpecialization

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- The common tuple of shortening and auxiliary table entries preserves every
integral relation. In particular it can specialize each cube identity at fixed widths. -/
def PreservesTables (G : PaidIdentity K D m) (aux : ι → K)
    {E : Type*} [Field E] (y : G.Entry ⊕ ι → E) : Prop :=
  ∀ f : MvPolynomial (G.Entry ⊕ ι) ℤ,
    eval₂Hom (Int.castRingHom K) (Sum.elim G.entry aux) f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0

/-- All degree coefficients of the signed family lie in the same numbered image closure.
The degree here is the positive length `k+1`. -/
def NumberedClosure (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) : Prop :=
  Int.castRingHom (AlgebraicClosure E) ∘ coeffVector (k+1) (rename ord (Pstar (k+1))) ∈
    imageClosure (polynomialImage (Branch.numberedTable (AlgebraicClosure E) (2*(k+1)) k s))

/-- At a fixed positive characteristic the finite reduction and its table values
are chosen before the length, the circuit, and its ground field. -/
theorem fixed_prime_tables (p : ℕ) [Fact p.Prime] [CharP K p] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
      PreservesTables G aux y ∧
      ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F p],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) → NumberedClosure E k s ord := by
  obtain ⟨E, fE, cE, finiteE, y, _, preserve⟩ := G.finiteFieldWith aux p
  refine ⟨E, fE, cE, finiteE, y, preserve, ?_⟩
  intro k s ord F _ _ hp
  apply numbered_signed_tableClosure
  apply borderSize_le_iff.mp
  rw [borderSize_intCast_eq (K := E) (F := F) p]
  exact borderSize_le_iff.mpr hp

/-- In characteristic zero one prime works for the fixed layouts and every
coordinate in the coefficient vector, with bounded residue degree and polynomial
prime bit length. The exclusion size and residue-degree bound precede the length. -/
theorem varying_prime_tables [CharZero K] (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ e B : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharZero F],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e ∧
          ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
            Nat.card E ≤ p^B ∧ PreservesTables G aux y ∧ NumberedClosure E k s ord := by
  obtain ⟨z,B,hz,reduce⟩ := G.goodReductionWith aux
  let e := Nat.clog 2 z.natAbs
  refine ⟨e,B,?_⟩
  intro k s ord F _ _ hp
  have numbered : BorderApprox (k+1) s (map (Int.castRingHom F) (rename ord (Pstar (k+1)))) := by
    rw [map_rename, borderApprox_rename_equiv_iff]
    exact hp
  obtain ⟨p,prime,bitBound,avoid,closure⟩ := ParseTable.exists_prime_preserving_tableClosure
    (rename ord (Pstar (k+1))) k s e z hz (Nat.le_pow_clog (by decide) _) numbered
  obtain ⟨E,fE,cE,finiteE,y,cardE,_,preserve⟩ := reduce p prime avoid
  refine ⟨p,prime,bitBound,E,fE,cE,finiteE,y,cardE,preserve,?_⟩
  unfold NumberedClosure
  rw [Branch.numberedTable_image]
  exact closure (AlgebraicClosure E)

/-- The reduced shortening has the original number of terms, the very same
placed networks, and the same strict saving. -/
noncomputable def reducedIdentity (G : PaidIdentity K D m) (aux : ι → K) {E : Type*} [Field E]
    (y : G.Entry ⊕ ι → E) (h : PreservesTables G aux y) : PaidIdentity E D m :=
  G.specializeWith aux y h

omit [Fintype ι] in
/-- Integral relations in just the auxiliary table block survive in the common reduction. -/
theorem preserves_aux (G : PaidIdentity K D m) (aux : ι → K) {E : Type*} [Field E]
    (y : G.Entry ⊕ ι → E) (h : PreservesTables G aux y) (f : MvPolynomial ι ℤ)
    (hf : eval₂Hom (Int.castRingHom K) aux f = 0) :
    eval₂Hom (Int.castRingHom E) (y ∘ Sum.inr) f = 0 := by
  have hr := h (rename (Sum.inr : ι → G.Entry ⊕ ι) f)
  simpa [eval₂Hom_rename, Function.comp_def, hf] using hr

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCommonField.lean
section

/-! # Polynomial bit bounds for a common reduction of the whole signed diagonal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type}

/-- The common prime, finite field and scalar entries chosen before any live
or substituted pin in the diagonal program. -/
structure CommonField (G : PaidIdentity K D m) (aux : ι → K) (q k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) where
  /-- Characteristic of the finite computation. -/
  p : ℕ
  prime : p.Prime
  fixed : q = 0 ∨ p = q
  /-- Finite field containing the common scalar entries. -/
  E₀ : Type
  [field : Field E₀]
  [char_p : CharP E₀ p]
  [finite : Finite E₀]
  /-- Reduction of each fixed shortening and auxiliary table position. -/
  entry : G.Entry ⊕ ι → E₀
  preserves : PreservesTables G aux entry
  closure : NumberedClosure E₀ k s ord

attribute [instance] CommonField.field CommonField.char_p CommonField.finite

/-- One polynomial bounds the prime bit length, and one fixed exponent bounds
the residue field degree, for every length and every small circuit. The fields
in the border hypothesis may vary with the length. -/
theorem commonField_of_borderApprox [Fintype ι] (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ B A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ R : CommonField G aux q k s ord, Nat.card R.E₀ ≤ R.p ^ B ∧
          Nat.clog 2 R.p ≤ A * (2*(k+1)+s+1)^C := by
  rcases CharP.char_is_prime_or_zero K q with hq | rfl
  · let : Fact q.Prime := ⟨hq⟩
    obtain ⟨E, fE, cE, finiteE, y, hy, all⟩ := fixed_prime_tables.{u,v} q G aux
    refine ⟨Nat.card E, Nat.clog 2 q, 0, ?_⟩
    intro k s ord F _ _ hp
    let R : CommonField G aux q k s ord :=
      ⟨q,hq,Or.inr rfl,E,y,hy,all k s ord F hp⟩
    refine ⟨R, ?_, by simp [R]⟩
    exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq.two_le _))
  · let := CharP.charP_to_charZero K
    obtain ⟨e,B,all⟩ := varying_prime_tables.{u,v} G aux
    obtain ⟨A,C,bound⟩ := ParseTable.exists_uniform_tablePrimeExponent_bound
    refine ⟨B,A*(e+1)^C,C,?_⟩
    intro k s ord F _ _
    let := CharP.charP_to_charZero F
    intro hp
    obtain ⟨p,prime,hpSize,E,fE,cE,finiteE,y,hcard,hy,hclosure⟩ := all k s ord F hp
    let R : CommonField G aux 0 k s ord :=
      ⟨p,prime,Or.inl rfl,E,y,hy,hclosure⟩
    refine ⟨R,hcard,?_⟩
    let M := 2*(k+1)+s+e
    have hexp := bound (Fin (2*(k+1))) k s e M (by simp [M]; omega) (by dsimp [M]; omega)
      (by dsimp [M]; omega) (by dsimp [M]; omega)
    change Nat.clog 2 p ≤ _
    calc
      Nat.clog 2 p ≤ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e :=
        Nat.clog_le_of_le_pow hpSize
      _ ≤ A * (M+1)^C := hexp
      _ ≤ A * ((e+1)*(2*(k+1)+s+1))^C := by
        gcongr
        dsimp [M]
        nlinarith
      _ = _ := by rw [mul_pow]; ring

/-- The actual shortening over the chosen field. Its local tables read the first
block of the jointly chosen tuple, so later scalar extensions use those same values. -/
noncomputable def CommonField.shortening {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} (R : CommonField G aux q k s ord) :
    PaidIdentity R.E₀ D m := reducedIdentity G aux R.entry R.preserves

/-- Specialization leaves each concrete placed network available for the fixed compiler. -/
theorem CommonField.shortening_network {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} (R : CommonField G aux q k s ord)
    (a : Fin G.count) : R.shortening.net a = G.net a := rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNumberedTallies.lean
section

/-! # Number the actual subtotal words in the same order as the arithmetic branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial ParseTable
open scoped BigOperators Classical

variable {Team Team' Param Param' Gadget E : Type*} [Fintype Team] [Fintype Team']
    [Fintype Param] [Fintype Param'] [Fintype Gadget] [Field E] {b : ℕ}

namespace Tally

/-- Relabel both arrays without changing any occurrence. The team map is the
physical row-major enumeration and the parameter map is the chosen numbering
of the actual grammar labels. -/
def renumber (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) : Tally Team' Param' Gadget b where
  powers i p j := t.powers (teams.symm i) (params.symm p) j
  counts i g := t.counts (teams.symm i) g

omit [Fintype Gadget] in
/-- Numbering sends the formal exponent through the ordinary domain map. -/
theorem renumber_exponents (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) :
    (t.renumber teams params).exponents = t.exponents.mapDomain params := by
  simp only [exponents, Finsupp.mapDomain_finsetSum, batchExponent, Finsupp.mapDomain_single]
  apply Fintype.sum_equiv teams.symm
  intro i
  apply Fintype.sum_equiv params.symm
  intro p
  simp only [renumber, Equiv.apply_symm_apply]
  rfl

omit [Fintype Param] [Fintype Param'] in
/-- Scalar multiplicities use the identical table-position alphabet. -/
theorem renumber_coefficient (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) (values : Gadget → E) :
    (t.renumber teams params).coefficient values = t.coefficient values := by
  unfold coefficient
  apply Finset.prod_congr rfl
  intro g _
  exact congrArg (fun a : ℕ => values g ^ a) (teams.symm.sum_comp (fun i => t.counts i g))

end Tally

/-- The physical expansion, in the exact team and parameter coordinates
required by the numbered signed branch and the native subtotal reader. -/
theorem numbered_tally_expansion {Pin Wire Proc Path : Type*}
    [Fintype Wire] [Fintype Proc] [Fintype Path] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (teams : Team ≃ Team') (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) (values : Gadget → E)
    (t : Path → Tally Team (PairedParameters k s) Gadget b)
    (h : substituted E k s layout pins = ∑ j, monomial (t j).exponents ((t j).coefficient values)) :
    numberedSubstituted E k s ord layout pins =
      ∑ j, monomial ((t j).renumber teams (numberedLabelEquiv ord k s)).exponents
        (((t j).renumber teams (numberedLabelEquiv ord k s)).coefficient values) := by
  simp only [Tally.renumber_exponents, Tally.renumber_coefficient]
  exact numberedSubstituted_expand k s ord layout pins _ _ h

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochBins.lean
section

/-!
# Finite bins for moving and matching

A compact set of positions and directions admits arbitrarily fine finite
bins with null boundaries. Taking all finite-group translates of the
membership tests makes the bins equivariant, including at boundary ties.
The expected counts for any invariant ideal law are consequently constant
along the permuted bin addresses used in Lemma 6.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric MeasureTheory Set

variable {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A finite bin code carrying the action on the addresses of directions. -/
structure DirectionBins (G X : Type*) [Group G] [MulAction G X] where
  /-- Type of addresses, including empty bins. -/
  Address : Type
  finiteAddress : Fintype Address
  /-- Public address of a point, with a single outcome even on seams. -/
  code : X → Address
  /-- Action of a signed factor permutation on bin addresses. -/
  perm : G → Equiv.Perm Address
  equivariant : ∀ g x, code (g • x) = perm g (code x)

attribute [instance] DirectionBins.finiteAddress

private theorem null_frontier_finInter {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) {κ : Type*} (s : Finset κ) (A : κ → Set Y)
    (h : ∀ i ∈ s, μ (frontier (A i)) = 0) :
    μ (frontier (⋂ i ∈ s, A i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.set_biInter_insert]
    exact null_frontier_inter (h _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

/-- Arbitrarily small measurable bins with null boundary, permuted exactly by
the finite group. Compactness is needed only on the set of configurations
that can occur, which permits using a closed lifted tile in the full host. -/
theorem exists_directionBins (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {S : Set X} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ bins : DirectionBins G X,
      (∀ a, MeasurableSet (bins.code ⁻¹' {a}) ∧ μ (frontier (bins.code ⁻¹' {a})) = 0) ∧
      ∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < δ := by
  classical
  have radius (x : X) : ∃ r ∈ Ioo (0 : ℝ) (δ / 2), μ (frontier (ball x r)) = 0 := by
    simpa using exists_null_frontier_thickening μ {x} (show 0 < δ/2 by positivity)
  choose r hr hnull using radius
  obtain ⟨s, hcover⟩ := hS.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x).1⟩)
  let n := s.card
  let centers : Fin n → X := fun i => ((Fintype.equivFin s).symm (Fin.cast (by simp [n]) i)).val
  have hc (x : X) (hx : x ∈ S) : ∃ i, x ∈ ball (centers i) (r (centers i)) := by
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hcover hx)
    let i := (Fintype.equivFin s) ⟨c, hcs⟩
    exact ⟨Fin.cast (by simp [n]) i, by simpa [centers, i] using hxc⟩
  let code (x : X) : (Fin (Fintype.card G) × Fin n → Bool) := fun ji =>
    decide ((Fintype.equivFin G).symm ji.1 • x ∈ ball (centers ji.2) (r (centers ji.2)))
  let right (g : G) := (Fintype.equivFin G).symm.trans ((Equiv.mulRight g).trans (Fintype.equivFin G))
  let perm (g : G) : Equiv.Perm (Fin (Fintype.card G) × Fin n → Bool) :=
    ((right g).prodCongr (Equiv.refl (Fin n))).symm.arrowCongr (Equiv.refl Bool)
  let bins : DirectionBins G X := {
    Address := Fin (Fintype.card G) × Fin n → Bool
    finiteAddress := inferInstance
    code := code
    perm := perm
    equivariant := by
      intro g x
      funext ji
      simp [code, perm, right, mul_smul] }
  refine ⟨bins, ?_, ?_⟩
  · intro a
    let test (ji : Fin (Fintype.card G) × Fin n) : Set X :=
      (((Fintype.equivFin G).symm ji.1 • ·) : X → X) ⁻¹' ball (centers ji.2) (r (centers ji.2))
    let atom (ji : Fin (Fintype.card G) × Fin n) := if a ji then test ji else (test ji)ᶜ
    have hset : bins.code ⁻¹' {a} = ⋂ ji, atom ji := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      change code x = a ↔ ∀ ji, x ∈ atom ji
      rw [funext_iff]
      apply forall_congr'
      intro ji
      cases hj : a ji <;> simp [atom, test, code, hj]
    rw [hset]
    have htest (ji : Fin (Fintype.card G) × Fin n) : MeasurableSet (test ji) :=
      measurableSet_ball.preimage (continuous_const_smul _).measurable
    have hatom (ji : Fin (Fintype.card G) × Fin n) : μ (frontier (atom ji)) = 0 := by
      have hpre : μ (frontier (test ji)) = 0 :=
        measure_mono_null ((continuous_const_smul _).frontier_preimage_subset _)
          (measure_preimage_smul_null (hnull (centers ji.2)) _)
      cases hj : a ji <;> simp [atom, hj, hpre, frontier_compl]
    constructor
    · exact MeasurableSet.iInter fun ji => by cases hj : a ji <;> simp [atom, hj, htest]
    · simpa using null_frontier_finInter μ Finset.univ atom (fun i _ => hatom i)
  · intro x hx y he
    obtain ⟨i, hi⟩ := hc x hx
    have he' := congrFun he ((Fintype.equivFin G) 1, i)
    change code x _ = code y _ at he'
    simp only [code, Equiv.symm_apply_apply, one_smul, decide_eq_decide] at he'
    have hy := he'.mp hi
    change dist x (centers i) < r (centers i) at hi
    change dist y (centers i) < r (centers i) at hy
    calc
      _ ≤ dist x (centers i) + dist (centers i) y := dist_triangle _ _ _
      _ < δ := by rw [dist_comm (centers i) y]; linarith only [hi, hy, (hr (centers i)).2]

omit [Fintype G] [PseudoMetricSpace X] [BorelSpace X] [ContinuousConstSMul G X] in
/-- Invariant ideal law gives invariant bin counts, even if different bins
have different sizes. -/
theorem DirectionBins.ideal_mass (bins : DirectionBins G X) (μ : Measure X)
    [SMulInvariantMeasure G X μ] (g : G) (b : bins.Address) :
    μ (bins.code ⁻¹' {bins.perm g b}) = μ (bins.code ⁻¹' {b}) := by
  rw [← measure_preimage_smul μ g]
  congr 1
  ext x
  change bins.code (g • x) = bins.perm g b ↔ bins.code x = b
  rw [bins.equivariant, Equiv.apply_eq_iff_eq]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochIdeal.lean
section

/-!
# Ideal direction counts from independent Haar frames

Uniformly permute the speeds, then sample an independent Haar angle in every
surface factor. A sign change is a rotation by half a turn and preserves Haar
measure, and reordering an independent product of identical angular laws
preserves its law. Hence every signed coordinate permutation preserves the
ideal direction law, even if some speeds vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical

noncomputable section

/-- Haar probability for the component angle. -/
noncomputable def angularHaar : Measure Circle :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts Circle)

instance : IsProbabilityMeasure angularHaar :=
  ⟨Measure.haarMeasure_self (K₀ := ⟨⟨univ, isCompact_univ⟩, by simp⟩)⟩

instance : Measure.IsMulLeftInvariant angularHaar := by unfold angularHaar; infer_instance

variable {I : Type*} [Fintype I]

private noncomputable def angles (I : Type*) [Fintype I] := Measure.pi (fun _ : I => angularHaar)

private def rotateAngles (e : Equiv.Perm I) (s : I → Bool) (a : I → Circle) (i : I) : Circle :=
  (if s i then -1 else 1) * a (e i)

private theorem preserving_rotateAngles (e : Equiv.Perm I) (s : I → Bool) :
    MeasurePreserving (rotateAngles e s) (angles I) (angles I) := by
  have hperm : MeasurePreserving (fun (a : I → Circle) i => a (e i)) (angles I) (angles I) := by
    convert measurePreserving_piCongrLeft (α := fun _ : I => Circle)
      (fun _ : I => angularHaar) e.symm using 1
    · funext a i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    all_goals rfl
  have hrot : MeasurePreserving (fun (a : I → Circle) i => (if s i then -1 else 1) * a i)
      (angles I) (angles I) :=
    measurePreserving_pi (fun _ : I => angularHaar) (fun _ : I => angularHaar)
      (fun i => measurePreserving_mul_left angularHaar (if s i then -1 else 1))
  exact hrot.comp hperm

/-- Tangent vector in a chosen permutation of the speeds and component angles. -/
def fromAngles (speed : I → ℝ) (f : Equiv.Perm I) (a : I → Circle) :
    PiLp 2 fun _ : I => ℂ := WithLp.toLp 2 fun i => speed (f i) • (a i : ℂ)

omit [Fintype I] in
private theorem measurable_fromAngles (speed : I → ℝ) (f : Equiv.Perm I) :
    Measurable (fromAngles speed f) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i => by
    exact (measurable_const_smul (speed (f i))).comp
      (Circle.measurable_coe.comp (measurable_pi_apply (X := fun _ : I => Circle) i)))

omit [Fintype I] in
private theorem factorPerm_fromAngles (speed : I → ℝ) (e f : Equiv.Perm I) (s : I → Bool)
    (a : I → Circle) :
    factorPerm e s (fromAngles speed f a) =
      fromAngles speed (e.trans f) (rotateAngles e s a) := by
  ext1 i
  cases hs : s i
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]

/-- The mixture over all speed orderings of independent Haar component angles. -/
noncomputable def idealDirectionLaw (speed : I → ℝ) : Measure (PiLp 2 fun _ : I => ℂ) :=
  (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ •
    ∑ f : Equiv.Perm I, (angles I).map (fromAngles speed f)

instance (speed : I → ℝ) : IsProbabilityMeasure (idealDirectionLaw speed) := by
  classical
  constructor
  have hun (f : Equiv.Perm I) : ((angles I).map (fromAngles speed f)) univ = 1 := by
    rw [Measure.map_apply (measurable_fromAngles _ _) MeasurableSet.univ, preimage_univ]
    dsimp [angles]; simp
  simp [idealDirectionLaw, Measure.finsetSum_apply, hun]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

/-- The signed factor group preserves the manuscript's actual ideal law. -/
instance (speed : I → ℝ) : SMulInvariantMeasure (signedFactorGroup I) _
    (idealDirectionLaw speed) := by
  classical
  constructor
  intro g S hS
  obtain ⟨e, sign, hg⟩ := g.property
  change idealDirectionLaw speed (g.val ⁻¹' S) = _
  rw [hg]
  have hp := (factorPerm_isometry e sign).continuous.measurable
  have hterm (f : Equiv.Perm I) :
      ((angles I).map (fromAngles speed f)) ((factorPerm e sign) ⁻¹' S) =
        ((angles I).map (fromAngles speed (e.trans f))) S := by
    rw [Measure.map_apply (measurable_fromAngles _ _) (hS.preimage hp),
      Measure.map_apply (measurable_fromAngles _ _) hS]
    have he : (fromAngles speed f) ⁻¹' ((factorPerm e sign) ⁻¹' S) =
        (rotateAngles e sign) ⁻¹' (fromAngles speed (e.trans f) ⁻¹' S) := by
      ext a
      change (factorPerm e sign (fromAngles speed f a) ∈ S) ↔ _
      rw [factorPerm_fromAngles]
      rfl
    rw [he]
    exact (preserving_rotateAngles e sign).measure_preimage (hS.preimage (measurable_fromAngles _ _)).nullMeasurableSet
  simp only [idealDirectionLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    hterm]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight e) (fun f => (angles I).map (fromAngles speed f) S)

/-- The mean ideal bin counts are invariant for each of the crossing
permutations, for the actual Haar-angle mixture. -/
theorem ideal_bin_invariant (speed : I → ℝ)
    (bins : DirectionBins (signedFactorGroup I) (PiLp 2 fun _ : I => ℂ))
    (g : signedFactorGroup I) (b : bins.Address) :
    idealDirectionLaw speed (bins.code ⁻¹' {bins.perm g b}) =
      idealDirectionLaw speed (bins.code ⁻¹' {b}) :=
  bins.ideal_mass _ g b

end

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochEndpoints.lean
section

/-!
# Endpoint tolerance inside direction and position bins

For either orientation of a segment, two configurations in the same bin
give close terminal points. The proof uses the uniform hook estimate
between the spatial hyperboloid chart and the true geodesic, followed by
uniform continuity of the chart on the compact lifted configuration set.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric Set MeasureTheory

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- The placed chart varies continuously with both the center and the tangent
coordinate. This uses Mathlib's product and hyperbolic topologies. -/
theorem continuous_placed_chart :
    Continuous (fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
      shiftTo cv.1 (productChart cv.2)) := by
  have hc : Continuous tangentChart := (LipschitzWith.of_dist_le_mul (K := 1)
    (fun v w => by simpa using dist_tangentChart_le v w)).continuous
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hcenter := (PiLp.continuous_apply (p := 2) (β := fun _ : I => UpperHalfPlane) i).comp
    (continuous_fst (Y := PiLp 2 fun _ : I => ℂ))
  have hcoord := hc.comp ((PiLp.continuous_apply (p := 2) (β := fun _ : I => ℂ) i).comp
    (continuous_snd (X := HyperbolicHost I)))
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
    ((cv.1 i).re : ℂ) + (cv.1 i).im • ((tangentChart (cv.2 i) : UpperHalfPlane) : ℂ))
  exact (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.comp hcenter)).add
    ((UpperHalfPlane.continuous_im.comp hcenter).smul (UpperHalfPlane.continuous_coe.comp hcoord))

/-- At every positive, sufficiently small scale one can choose null-frontier
bins so that both true endpoints of each oriented segment are within
`η * s` of the corresponding endpoints of its representative, including
zero-speed surface components. -/
theorem exists_endpointBins {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] {S : Set X} (hS : IsCompact S)
    (center : X → HyperbolicHost I) (v : X → PiLp 2 (fun _ : I => ℂ))
    (hc : ContinuousOn center S) (hv : ContinuousOn v S) (hunit : ∀ x ∈ S, ‖v x‖ ≤ 1)
    {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hhook : ∀ d : PiLp 2 (fun _ : I => ℂ), ‖d‖ ≤ 1 →
      dist (productChart (s • d)) (productLine d s) ≤ η/3*s) :
    ∃ bins : DirectionBins G X,
      (∀ b, MeasurableSet (bins.code ⁻¹' {b}) ∧ μ (frontier (bins.code ⁻¹' {b})) = 0) ∧
      (∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, bins.code x = bins.code y → ∀ positive : Bool,
        let dir := fun z => if positive then v z else -v z
        dist (shiftTo (center x) (productLine (dir x) s))
          (shiftTo (center y) (productLine (dir y) s)) ≤ η * s := by
  let d (b : Bool) (x : X) := if b then v x else -v x
  let chart (b : Bool) (x : X) := shiftTo (center x) (productChart (s • d b x))
  let endpoint (b : Bool) (x : X) := shiftTo (center x) (productLine (d b x) s)
  have tol (b : Bool) (x : X) (hx : x ∈ S) :
      dist (chart b x) (endpoint b x) ≤ (η / 3) * s := by
    dsimp only [chart, endpoint]
    rw [(shiftTo_isometry (center x)).dist_eq]
    apply hhook
    cases b <;> simpa [d] using hunit x hx
  have cont (b : Bool) : ContinuousOn (chart b) S := by
    change ContinuousOn ((fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
      shiftTo cv.1 (productChart cv.2)) ∘ (fun z => (center z, s • d b z))) S
    apply continuous_placed_chart.continuousOn.comp (t := univ) _ (mapsTo_univ _ _)
    apply hc.prodMk
    apply (continuous_const_smul s).comp_continuousOn
    cases b <;> [exact hv.neg; exact hv]
  have scale (b : Bool) := uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous (cont b))
    (η/3*s) (mul_pos (by positivity) hs)
  choose δ hδ hdiam using scale
  obtain ⟨bins, hnull, hfine⟩ := exists_directionBins (G := G) μ hS
    (lt_min (lt_min (hδ true) (hδ false)) (show (0 : ℝ) < 1 by norm_num))
  refine ⟨bins, hnull, fun x hx y he => (hfine x hx y he).trans_le (min_le_right _ _), ?_⟩
  intro x hx y hy he b
  have hxy := (hfine x hx y he).trans_le (min_le_left _ _)
  have hxy' : dist x y < δ b := by cases b <;> exact lt_of_lt_of_le hxy (by simp)
  have hcxy := hdiam b x hx y hy hxy'
  have ht := dist_triangle4 (endpoint b x) (chart b x) (chart b y) (endpoint b y)
  change dist (endpoint b x) (endpoint b y) ≤ η*s
  rw [dist_comm (endpoint b x) (chart b x)] at ht
  linarith only [ht, hcxy, tol b x hx, tol b y hy]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochCrossingBins.lean
section

/-!
# Canonical endpoint bins for the signed directions

For a compact window of the hyperbolic product and a prescribed multiset
of component speeds, the ideal position law and independent Haar-angle law
supply finite addresses with the properties used in (6.3): signed flips
permute addresses, preserve their probabilities, and preserve null-boundary
tests. Actual segment endpoints in a common bin are uniformly close for
both orientations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory Set

variable {D : ℕ}

/-- The product of the ideal center law and the speed/angle law in one class. -/
noncomputable def configurationLaw (position : Measure (HyperbolicHost (Cube D)))
    (speed : Cube D → ℝ) := position.prod (idealDirectionLaw speed)

/-- Canonical bins on the actual hyperbolic configuration space, with each
`A_j` and the exact ideal probabilities exported together. -/
theorem canonical_crossing_bins {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0 : ℝ) h, ∀ (position : Measure (HyperbolicHost (Cube D))) [SFinite position]
      (speed : Cube D → ℝ) {K : Set (HyperbolicHost (Cube D))}, IsCompact K → ∃ (n : ℕ)
      (code : HyperbolicHost (Cube D) × Direction D ℂ → Fin n) (A : Fin D → Equiv.Perm (Fin n)),
      (∀ j c v, code (c, signedFlip j v) = A j (code (c,v))) ∧
      (∀ b, MeasurableSet (code ⁻¹' {b}) ∧ configurationLaw position speed (frontier (code ⁻¹' {b})) = 0) ∧
      (∀ j b, configurationLaw position speed (code ⁻¹' {A j b}) = configurationLaw position speed (code ⁻¹' {b})) ∧
      (∀ c ∈ K, ∀ v : Direction D ℂ, ‖v‖ = 1 → Function.Injective (fun j => A j (code (c,v)))) ∧
      ∀ c ∈ K, ∀ c' ∈ K, ∀ v v' : Direction D ℂ, ‖v‖ ≤ 1 → ‖v'‖ ≤ 1 →
        code (c,v) = code (c',v') → ∀ b : Bool,
          dist (shiftTo c (productLine (if b then v else -v) s))
            (shiftTo c' (productLine (if b then v' else -v') s)) ≤ η*s := by
  classical
  obtain ⟨h,hh,hhook⟩ := uniform_product_hooks (I := Cube D) (show 0 < η/3 by positivity)
  refine ⟨h,hh,?_⟩
  intro s hs position inst speed K hK
  let G := signedFactorGroup (Cube D)
  let H := HyperbolicHost (Cube D)
  let V := Direction D ℂ
  let μ := configurationLaw position speed
  let : Fintype G := Fintype.ofFinite _
  let : MulAction G H := {
    smul := fun _ c => c
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let : ContinuousConstSMul G H := ⟨fun _ => continuous_id⟩
  let : SFinite μ := by dsimp [μ, configurationLaw]; infer_instance
  let : SMulInvariantMeasure G (H × V) μ := {
    measure_preimage_smul := fun g {E} hE => by
      have hdir := measurePreserving_smul g (idealDirectionLaw speed)
      have h := (MeasurePreserving.id position).prod hdir
      exact h.measure_preimage hE.nullMeasurableSet }
  let S := K ×ˢ Metric.closedBall (0 : V) 1
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  obtain ⟨bins,hnull,hfine,hend⟩ := exists_endpointBins (G := G) μ hS Prod.fst Prod.snd
    continuous_fst.continuousOn continuous_snd.continuousOn
    (fun x hx => by simpa [Metric.mem_closedBall] using hx.2) hη hs.1 (hhook s ⟨hs.1.le,hs.2⟩)
  let e := Fintype.equivFin bins.Address
  choose g hg using (exists_signedFactor_smul (D := D))
  let perm (j : Fin D) := e.symm.trans ((bins.perm (g j)).trans e)
  let code := e ∘ bins.code
  have hcode (a : bins.Address) : code ⁻¹' {e a} = bins.code ⁻¹' {a} := by
    ext x
    exact e.injective.eq_iff
  refine ⟨_,code,perm,?_,?_,?_,?_,?_⟩
  · intro j c v
    have he := bins.equivariant (g j) (c,v)
    change bins.code (c, g j • v) = _ at he
    rw [hg] at he
    simpa only [code, perm, Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply] using congrArg e he
  · intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [hcode]
    exact hnull a
  · intro j b
    obtain ⟨a,rfl⟩ := e.surjective b
    simp only [perm, Equiv.trans_apply, Equiv.symm_apply_apply, hcode]
    exact bins.ideal_mass μ (g j) a
  · intro c hc v hu j k hjk
    by_contra hj
    let vj := signedFlip j v
    let vk := signedFlip k v
    have hjn : ‖vj‖ = 1 := (signedFlip_orthonormal v hu).1 j
    have hkn : ‖vk‖ = 1 := (signedFlip_orthonormal v hu).1 k
    have he : bins.code (c,vj) = bins.code (c,vk) := by
      have e1 := bins.equivariant (g j) (c,v)
      have e2 := bins.equivariant (g k) (c,v)
      change bins.code (c,g j • v) = _ at e1
      change bins.code (c,g k • v) = _ at e2
      rw [hg] at e1 e2
      have e3 := e.injective (by simpa only [perm, code, Equiv.trans_apply, Function.comp_apply,
        Equiv.symm_apply_apply] using hjk)
      exact e1.trans (e3.trans e2.symm)
    have hdist := hfine (c,vj) ⟨hc,by simpa [Metric.mem_closedBall] using hjn.le⟩ (c,vk) he
    rw [dist_prod_same_left, dist_eq_norm] at hdist
    have hs : ‖vj - vk‖^2 = 2 := by
      rw [norm_sub_sq_real, hjn, hkn, signedFlip_orthogonal hj]
      norm_num
    nlinarith only [hs, hdist, norm_nonneg (vj-vk)]
  · intro c hc c' hc' v v' hv hv' he b
    apply hend (c,v) ⟨hc,by simpa [Metric.mem_closedBall] using hv⟩
      (c',v') ⟨hc',by simpa [Metric.mem_closedBall] using hv'⟩ (e.injective he) b

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCanonicalChart.lean
section

/-!
# Choosing canonical representatives for occupied crossing bins

The seed bin itself can be empty in the moved pack. If any selected bin
`A_j b` contains a unit segment, involutivity of its signed flip nevertheless
provides a unit representative of `b` in the same center window. The choice
therefore works at every matched slot. Unoccupied seeds can use a fixed
fallback point and unit direction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Crossing Set
open scoped Classical

variable {D : ℕ}

/-- A public seed's actual signed endpoint, with the negative port denoted by `true`. -/
noncomputable def endpoint (c : HyperbolicHost (Cube D)) (v : Direction D ℂ) (s : ℝ) (neg : Bool) :=
  shiftTo c (productLine (if neg then -v else v) s)

/-- Finite relative tests and canonical seed sites at one scale and speed class. -/
structure BinChart (D : ℕ) (window : Set (HyperbolicHost (Cube D))) (s η : ℝ) where
  /-- Number of relative bin names. -/
  bins : ℕ
  /-- Actual bin test, evaluated on a center and its whole product direction. -/
  code : HyperbolicHost (Cube D) × Direction D ℂ → Fin bins
  /-- Direction action on the finite names. -/
  perm : Fin D → Equiv.Perm (Fin bins)
  /-- This code transforms under the actual signed axis maps. -/
  equivariant : ∀ j c v, code (c,signedFlip j v) = perm j (code (c,v))
  /-- Chosen center for every seed. -/
  center : Fin bins → HyperbolicHost (Cube D)
  /-- Chosen unit direction giving all the perpendicular axes at once. -/
  vector : Fin bins → Direction D ℂ
  /-- Each chosen direction has unit norm. -/
  unit : ∀ b, ‖vector b‖ = 1
  /-- Each slot in a matched direction has the correct signed terminal tolerance. -/
  close : ∀ b j, ∀ c ∈ window, ∀ v : Direction D ℂ, ‖v‖ = 1 → code (c,v) = perm j b →
    ∀ sign, dist (endpoint c v s sign) (endpoint (center b) (signedFlip j (vector b)) s sign) ≤ η*s

/-- The physical Euclidean gadget is embedded along the perpendicular signed-flip axes. -/
noncomputable def BinChart.seed {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) : SeedChart (Cube D) D :=
  ⟨s,crossingAxes (C.vector b) (C.unit b),C.center b⟩

/-- The terminal positions of the actual gadget are the two signed geodesic endpoints. -/
theorem BinChart.terminal_eq {window : Set (HyperbolicHost (Cube D))} {s η : ℝ}
    (C : BinChart D window s η) (b : Fin C.bins) (j : Fin D) (neg : Bool) :
    (C.seed b).atTerminal (j,neg) = endpoint (C.center b) (signedFlip j (C.vector b)) s neg := by
  cases neg <;> simp [SeedChart.atTerminal,BinChart.seed,antipodalPosition,endpoint,crossingAxes_axis]

/-- Canonical representatives exist at every sufficiently short scale, with the
Haar-null frontier and invariant masses of the same tests used in the motion law. -/
theorem exists_binChart_subset {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (allowed : Set (HyperbolicHost (Cube D))), allowed ⊆ window →
      ∀ (c₀ : HyperbolicHost (Cube D)) (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D allowed s η,
        (∀ b, C.center b ∈ allowed ∨ C.center b = c₀) ∧
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbins⟩ := canonical_crossing_bins (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin allowed hal c₀ u₀ hu₀
  obtain ⟨n,code,A,ha,hnull,hinv,_,hnear⟩ := hbins s hs pos speed hwin
  let good (b : Fin n) (x : HyperbolicHost (Cube D) × Direction D ℂ) :=
    x.1 ∈ allowed ∧ ‖x.2‖ = 1 ∧ code x = b
  let rep (b : Fin n) := if H : ∃ x, good b x then H.choose else (c₀,u₀)
  have hrs (b : Fin n) (H : ∃ x, good b x) : good b (rep b) := by simpa only [rep,dite_eq_left H] using H.choose_spec
  have hu (b : Fin n) : ‖(rep b).2‖ = 1 := by
    by_cases H : ∃ x, good b x
    · exact (hrs b H).2.1
    · simpa only [rep,dite_eq_right H] using hu₀
  refine ⟨⟨n,code,A,ha,fun b => (rep b).1,fun b => (rep b).2,hu,?_⟩,?_,hnull,hinv⟩
  swap
  · intro b
    by_cases H : ∃ x, good b x
    · exact Or.inl (hrs b H).1
    · exact Or.inr (by simp only [rep,dite_eq_right H])
  intro b j c hc v hv hcode sign
  have hx : code (c,signedFlip j v) = b := by
    apply (A j).injective
    rw [← ha, signedFlip_involutive]
    exact hcode
  have hr := hrs b ⟨(c,signedFlip j v),hc,(signedFlip_orthonormal v hv).1 j,hx⟩
  have hsame : code (c,v) = code ((rep b).1,signedFlip j (rep b).2) := by rw [ha,hr.2.2,hcode]
  have hterminal := hnear c (hal hc) (rep b).1 (hal hr.1) v (signedFlip j (rep b).2) hv.le
    ((signedFlip_orthonormal _ (hu b)).1 j).le hsame (!sign)
  cases sign <;> exact hterminal

/-- Canonical charts for the full compact center window. -/
theorem exists_binChart {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Ioc (0:ℝ) h, ∀ (position : MeasureTheory.Measure (HyperbolicHost (Cube D)))
      [MeasureTheory.SFinite position] (speed : Cube D → ℝ)
      (window : Set (HyperbolicHost (Cube D))), IsCompact window →
      ∀ (u₀ : Direction D ℂ), ‖u₀‖ = 1 →
      ∃ C : BinChart D window s η,
        (∀ b, MeasurableSet (C.code ⁻¹' {b}) ∧
          configurationLaw position speed (frontier (C.code ⁻¹' {b})) = 0) ∧
        (∀ j b, configurationLaw position speed (C.code ⁻¹' {C.perm j b}) =
          configurationLaw position speed (C.code ⁻¹' {b})) := by
  obtain ⟨h,hh,hbin⟩ := exists_binChart_subset (D := D) hη
  refine ⟨h,hh,?_⟩
  intro s hs pos inst speed window hwin u₀ hu₀
  obtain ⟨C,_,hreg,hinv⟩ := hbin s hs pos speed window hwin window Subset.rfl
    (WithLp.toLp 2 (fun _ => UpperHalfPlane.I)) u₀ hu₀
  exact ⟨C,hreg,hinv⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenAddressQuotient.lean
section

/-!
# Combining seeds in the quotient host

The old sites live in the quotient. For each seed we lift its endpoint slots
in a common neighborhood of the canonical crossing. Separate slots at a single
old site may use different lifts. Projecting the inserted profile back to the
quotient does not increase any interior or hook distance.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- A nonexpanding projection does not increase interior wire lengths. -/
theorem placedCost_project (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y) :
    placedCost G (π ∘ sites) ≤ placedCost G sites :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hπ _ _) (Nat.cast_nonneg _)

/-- A separate lift of every old endpoint bounds the corresponding hook. -/
theorem hookCost_project [Fintype P] (G : Network D P bits) (sites : G.Site → HyperbolicHost I)
    (π : HyperbolicHost I → Q) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (old : P → Q) (lifts : P → HyperbolicHost I) (hl : ∀ i, π (lifts i) = old i) :
    hookCost G (π ∘ sites) old ≤ hookCost G sites lifts := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← hl i]
  exact hπ _ _

variable {m : ℕ} {K : Type*} [Field K] {A : Type} [Fintype A]

/-- Actual charged length after projecting each seed's inserted sites into the quotient. -/
noncomputable def combinedQuotientLength (e : PaidIdentity K D m) (j : A → ℕ)
    (p : Pack D P bits K) (t : AddressPartition p.layout A)
    (b : ∀ a, Bundle p.layout (t.part a) (j a * m))
    (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
    (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D) (q : ProfileCounts e j) : ℝ :=
  let nets := seedNetwork e j t b q
  let atSeed := fun a v => π a ((charts a).atSite ((nets a).position v))
  chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets atSeed)) (profileCharges p.layout t.selected _ charged)

/-- All profiles save the same fraction of the matched length in the quotient.
The original segment lengths are measured there. The only lifts needed are
the individual hook endpoints for each seed. -/
theorem quotient_combining_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ h : ℝ, 0 < h ∧ ∀ {Q : Type*} [PseudoMetricSpace Q] {P : Type*} {bits : P → ℕ}
      (p : Pack D P bits K) {A : Type} [Fintype A] (t : AddressPartition p.layout A)
      (j : A → ℕ) (b : ∀ a, Bundle p.layout (t.part a) (j a*m))
      (old : p.layout.Site → Q) (charged : p.layout.Edge → Bool)
      (π : A → HyperbolicHost I → Q) (charts : A → SeedChart I D)
      (lifts : ∀ a, p.layout.CutPorts (t.part a) → HyperbolicHost I),
      (∀ a x y, dist (π a x) (π a y) ≤ dist x y) →
      (∀ a u, π a (lifts a u) = oldEndpoint p.layout (t.part a) old u) →
      (∀ a, (charts a).radius ∈ Set.Icc (0 : ℝ) h) →
      (∀ a c, c ∈ t.part a → charged c = true) →
      (∀ a (c : ↥(t.part a)), dist (old (p.layout.src c.val)) (old (p.layout.dst c.val)) =
        2*(charts a).radius) →
      (∀ a u, dist (lifts a u) ((charts a).atTerminal ((b a).terminal u)) ≤ ν/4*(charts a).radius) →
      ∀ q : ProfileCounts e j, combinedQuotientLength e j p t b old charged π charts q ≤
        chargedLength p.layout old charged - (ν/2) * ∑ a, selectedLength p.layout old (t.part a) := by
  obtain ⟨ν,hν,budget⟩ := e.profile_uniform_saving hD hm
  obtain ⟨h,hh,placeBound⟩ := place_profile_saving (I := I) hν
  refine ⟨ν,hν,h,hh,?_⟩
  intro Q _ P bits p A _ t j b old charged π charts lifts hπ hlift hr hc hlen hnear q
  let nets := seedNetwork e j t b q
  let up := fun a v => (charts a).atSite ((nets a).position v)
  let down := fun a => π a ∘ up a
  have hlocal (a : A) :
      placedCost (nets a) (down a) + hookCost (nets a) (down a) (oldEndpoint p.layout (t.part a) old) ≤
        (1-ν/2) * selectedLength p.layout old (t.part a) := by
    refine (add_le_add (placedCost_project _ _ (π a) (hπ a))
      (hookCost_project _ _ (π a) (hπ a) _ _ (hlift a))).trans ?_
    have hcost : (nets a).cost ≤ (1-ν) * ∑ u : p.layout.CutPorts (t.part a),
        (p.layout.cutWidths (t.part a) u : ℝ) := by
      rw [(b a).hookWidth, Nat.cast_mul]
      change (e.profile (j a) (q a).val).cost ≤ _
      convert budget (j a) (q a).val (profileCounts_total e j q a) using 1
      ring
    have hnear' (u : p.layout.CutPorts (t.part a)) : dist (lifts a u)
        (shiftTo (charts a).center (productLine ((charts a).axes ((nets a).position ((nets a).attach u)))
          (charts a).radius)) ≤ ν/4*(charts a).radius := by
      have hpos : (nets a).position ((nets a).attach u) = antipodalPosition ((b a).terminal u) :=
        e.profile_placedAt (j a) (q a).val ((b a).terminal u)
      rw [hpos]
      exact hnear a u
    have hx := placeBound (charts a).radius (hr a) (nets a) (charts a).axes (charts a).center
      (lifts a) hcost hnear'
    let V := ∑ u : p.layout.CutPorts (t.part a), (p.layout.cutWidths (t.part a) u : ℝ)
    have hraw : placedCost (nets a) (up a) + hookCost (nets a) (up a) (lifts a) ≤
        (1-ν/2) * (charts a).radius * V := hx
    rw [(b a).selectedLength_eq old (charts a).radius (hlen a)]
    exact hraw.trans_eq (mul_assoc _ _ _)
  change chargedLength ((p.layout.cut t.selected).sew (t.parallel nets))
    (Sum.elim old (t.parallelSites nets down)) (profileCharges p.layout t.selected _ charged) ≤ _
  apply (t.chargedLength_parallel old nets down charged hc).le.trans
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hlocal a
  rw [← Finset.mul_sum] at hsum
  linarith only [hsum]

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingCellBox.lean
section

/-!
# Reading one-copy gadget entries from a repeated private box

At a bank site of the physical profile, the tables read one row per
occurrence. A fixed directory lists the rows once, in little-endian
order. Repetitions of a box need only its starting address, stride and
copy count. The selected position is reported even when its scalar is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse
open scoped Classical BigOperators
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- All individual input lanes of one local table at a given site. -/
abbrev Lane (N : Network D P bits) (v : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val)) ⊕
  (Σ u : {u : P // N.attach u = v}, Fin (bits u.val))

/-- Recover the two port arguments of a site from its individual lanes. -/
def localRow {Y : Type*} (N : Network D P bits) (id : N.Tables Y) (v : N.Site)
    (bit : Lane N v → Bool) : Y :=
  id v (fun e k => bit (.inl ⟨e,k⟩)) (fun u k => bit (.inr ⟨u,k⟩))

/-- The fixed little-endian row directory for one site. -/
noncomputable def rows {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) : List ℕ :=
  List.ofFn fun k : Fin (2^d) =>
    localRow N id v fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l))

/-- A single sparse gadget factor. The row table and relative bit addresses are
independent of the number of times this one-copy box is invoked. -/
noncomputable def factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) : Factor :=
  .gadget (List.ofFn addr) (rows N id v order)

omit [Fintype P] in
/-- The sparse reader records exactly the position selected by the actual
local table when the advertised addresses hold its lane values. -/
theorem observe_factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) (bank : ℕ → Bool) (offset copy : ℕ) :
    (factor N id v order addr).observe bank offset copy =
      some (false, some (localRow N id v fun l => bank (offset + addr (order l)))) := by
  let f (i : Fin d) := finTwoEquiv.symm (bank (offset + addr i))
  let r : Fin (2 ^ d) := finFunctionFinEquiv f
  have hword : word bank ((List.ofFn addr).map (offset + ·)) = r.val := by
    rw [List.map_ofFn]
    exact word_ofFn _ _
  have he : (rows N id v order)[r.val]? =
      some (localRow N id v fun l => bank (offset + addr (order l))) := by
    rw [List.getElem?_eq_getElem (by simp [rows])]
    simp only [rows, List.getElem_ofFn, Fin.eta, r, Equiv.symm_apply_apply, f, Equiv.apply_symm_apply]
  simp only [factor, Factor.observe, hword, he, Option.map_some]

/-- The lanes used by a bank site are read at its own copy ordinal from the
actual bank cable and the forced terminal feeders. -/
def bankLanes {A j : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ)
    (y : (Profile.network N place hball j p).Assignment) (a : Fin A) (v : (N a).Site)
    (i : Fin (p a)) : Lane (N a) v → Bool
  | .inl ⟨e,k⟩ => Profile.blocks (y (.inr (.inr ⟨a,e.val⟩))) i k
  | .inr ⟨u,k⟩ => Profile.blocks (y (.inr (.inl (a,u.val)))) i k

/-- Repacking a site's lane values uses one consecutive word per occurrence. -/
def packedBank {d copies : ℕ} (b : Fin copies → Fin d → Bool) (k : ℕ) : Bool :=
  if h : k < copies * d then
    let ix := finProdFinEquiv.symm (⟨k,h⟩ : Fin (copies*d))
    b ix.1 ix.2
  else false

/-- The canonical repeated box layout has the advertised stride. -/
theorem packedBank_read {d copies : ℕ} (b : Fin copies → Fin d → Bool)
    (i : Fin copies) (l : Fin d) : packedBank b (i.val*d+l.val) = b i l := by
  have h : i.val*d+l.val = (finProdFinEquiv (i,l)).val := by
    simp [Nat.add_comm, Nat.mul_comm]
  rw [h]
  simp only [packedBank, (finProdFinEquiv (i,l)).isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]

/-- Reading each actual bank row by the same one-copy sparse box reports its
gadget ID. The table is fixed before the copy multiplicity or wire values. -/
theorem observe_bank {A j d : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
    (p : Fin A → ℕ) (y : (Profile.network N place hball j p).Assignment)
    (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d)
    (id : (N a).Tables ℕ) (i : Fin (p a)) :
    let lanes := bankLanes N place hball p y a v
    let bank := packedBank (fun l k => lanes l (order.symm k))
    (factor (N a) id v order Fin.val).observe bank (i.val*d) i.val =
      some (false, some (localRow (N a) id v (lanes i))) := by
  dsimp only
  rw [observe_factor]
  simp only [packedBank_read, Equiv.symm_apply_apply]

end Crossing.CellBox

end BorderVNP
end Computability
end OAI

end
