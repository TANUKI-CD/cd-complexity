-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
import OAI.Computability.BorderVNP.PackedCuts
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Log
import OAI.Computability.BorderVNP.CrossingProfileValue
import OAI.Computability.BorderVNP.ModelExtension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.GeneratorNormalization
import Mathlib.RingTheory.Derivation.Basic

-- OAI/Computability/BorderVNP/ResiduePins.lean
section

/-!
# The matrix eigenvector identity at a Laurent branch

The functional in Lemma 10.1 takes absolute trace of the residue after multiplying
by the test differential. The local input to the matrix construction is exactly
the curve-coordinate Cartier identity (10.2) and the bound on the poles of the tests.
The regularity requirement is on the complete polynomial sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]
variable (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
variable (η₀ : LaurentSeries κ)

/-- Absolute trace of residue as an additive map on the branch. -/
noncomputable def traceResidueHom : LaurentSeries κ →+ ZMod p :=
  (Algebra.trace (ZMod p) κ).toAddMonoidHom.comp (HahnSeries.coeff.addMonoidHom (-1))

/-- The prime-field functional on the Laurent arrays used as finite tests. -/
noncomputable def testFunctional : Laurent σ E →ₗ[ZMod p] ZMod p :=
  ((traceResidueHom p).comp ((AddMonoidHom.mulRight η₀).comp (evaluate φ x t))).toZModLinearMap p

/-- Definition of the pin functional in the branch coordinate. -/
theorem testFunctional_apply (f : Laurent σ E) :
    testFunctional p φ x t η₀ f = tracedRes p (evaluate φ x t f * η₀) := rfl

variable [CharP κ p] [PerfectRing κ p]

/-- Compatibility (10.2) at one Frobenius power for the actual mixed coordinate algebra. -/
def CartierCompatibility (u : ℕ) (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) : Prop :=
  ∀ f : Mixed σ E,
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (mixedEval φ x t f * η₀)

omit [Algebra (ZMod p) E] [Algebra (ZMod p) κ] in
private theorem compatibility_of_supported (u : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (root : E →+* E) (h : CartierCompatibility p φ x t η₀ u g root)
    (f : Laurent σ E) (hf : chartSupported f) :
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (evaluate φ x t f * η₀) := by
  have h' := h (restrictChart f)
  rwa [embed_restrictChart f hf] at h'

/-- The rows of (10.3) act on the traced residue pin as multiplication by the residue of
the complete regular polynomial, proving the eigenvector calculation of (10.1). -/
theorem eigenvector (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : Laurent σ E) (z : ZMod p)
    (hμ : ∀ μ ∈ A.coeff.support, μ none = 0 ∧ ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (hregular : 0 ≤ (evaluate φ x t A).order)
    (hvalue : (evaluate φ x t A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.coeff.support, weights B H (p ^ u) (by omega) g root μ (A.coeff μ)) *ᵥ Ω =
      z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let ℓ := testFunctional p φ x t η₀
  funext i
  let η := evaluate φ x t (test B i) * η₀
  have hi : chartSupported (test B i) :=
    chartSupported_single i.2.val (B i.1) fun j => (i.2.property.2 j).1
  have row (μ : Exponent σ) (hmem : μ ∈ A.coeff.support) :
      (weights B H (p ^ u) (by omega) g root μ (A.coeff μ) *ᵥ pin B H ℓ) i =
        traceResidueHom p (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) := by
    obtain ⟨ht, hpos⟩ := hμ μ hmem
    rw [weights_mul_pin B L (p ^ u) hq g root (A.coeff μ) μ ht hpos ℓ]
    change tracedRes p (evaluate φ x t (AddMonoidAlgebra.single μ (A.coeff μ) *
      extract (p ^ u) (by omega) root (test B i * equationProduct (p ^ u) g)) * η₀) = _
    have hTest : chartSupported (extract (p ^ u) (by omega) root
        (test B i * equationProduct (p ^ u) g)) :=
      chartSupported_extracted_test L _ hq g root (B i.1) i.2.val i.2.property
    rw [evaluate_mul φ x t _ _ (chartSupported_single μ (A.coeff μ) (fun j => (hpos j).1))
      hTest, mul_assoc,
      compatibility_of_supported p φ x t η₀ u g root hCartier (test B i) hi]
    rfl
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  calc
    _ = ∑ μ ∈ A.coeff.support, traceResidueHom p
        (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) :=
      Finset.sum_congr rfl row
    _ = tracedRes p (evaluate φ x t A * cartier p u η) := by
      rw [← map_sum, ← Finset.sum_mul, ← map_sum]
      exact congrArg (fun f => traceResidueHom p (evaluate φ x t f * cartier p u η))
        (AddMonoidAlgebra.sum_coeff_single A)
    _ = _ := tracedRes_mul_cartier_of_regular p u _ η z hvalue hregular (hpole i)

/-- A trace-one polynomial test, of any initial degree, implies that a coordinate of
the fixed finite pin vector is nonzero. Only this proof chooses a larger Frobenius power. -/
theorem nonzero_of_trace_one (B : Basis β (ZMod p) E) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : ℕ → (E →+* E))
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g (root u))
    (f : Mixed σ E) (hf : tracedRes p (mixedEval φ x t f * η₀) = 1) :
    ∃ i, pin B (radius L (∑ j, (g j).totalDegree)) (testFunctional p φ x t η₀) i ≠ 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨u, hu, hbox⟩ := exists_large_extraction hp L g (mixedToLaurent f) (chartSupported_embed f)
  let f' := extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) (root u)
    (mixedToLaurent f * equationProduct (p ^ u) g)
  apply exists_nonzero_pin B _ _ f' (hbox (root u))
  rw [testFunctional_apply, show evaluate φ x t f' * η₀ = cartier p u (mixedEval φ x t f * η₀)
    from hCartier u hu f, tracedRes_cartier, hf]
  exact one_ne_zero

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResiduePinsPolynomial.lean
section

/-! # Residue pins for an ordinary input polynomial

This is the coefficient indexing of (10.1): a monomial of the input polynomial has
zero exponent of the Laurent parameter. Its matrix is weighted by the coefficient
of that monomial. The degree bound on the complete polynomial supplies all coordinate
bounds needed by the finite test space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]

/-- The exponents of an ordinary polynomial in the mixed chart. -/
def polynomialIndex : (σ →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun d := (d, 0)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Embed a polynomial in the chart with no dependence on the invertible parameter. -/
noncomputable def polynomialChart : MvPolynomial σ E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialIndex

/-- Evaluating an ordinary polynomial in the chart agrees with formal polynomial evaluation. -/
theorem polynomialChart_eval {A : Type*} [CommRing A] (φ : E →+* A) (x : σ → A)
    (t : Aˣ) : (mixedEval φ x t).comp polynomialChart = MvPolynomial.eval₂Hom φ x := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialIndex (.single 0 c)) = φ c
    rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
    simp
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialIndex
      (.single (Finsupp.single i 1) 1)) = x i
    rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
    simp only [polynomialIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
      zpow_zero, Units.val_one]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- The eigenvector identity for every degree-bounded ordinary polynomial regular at the
branch with value in the prime field. The matrix indices on the left are its own monomials. -/
theorem polynomial_eigenvector (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]
    (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (η₀ : LaurentSeries κ) (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : MvPolynomial σ E) (hL : A.totalDegree ≤ L) (z : ZMod p)
    (hregular : 0 ≤ (MvPolynomial.eval₂ φ x A).order)
    (hvalue : (MvPolynomial.eval₂ φ x A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.support,
      weights B H (p ^ u) (by omega) g root (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω =
        z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let F := mixedToLaurent (polynomialChart A)
  let I := mixedIndex.comp (polynomialIndex (σ := σ))
  have hcoeff : F.coeff = A.coeff.mapDomain I := by
    change (A.coeff.mapDomain polynomialIndex).mapDomain mixedIndex = _
    exact Finsupp.mapDomain_comp.symm
  have hb (d : Exponent σ) (hd : d ∈ F.coeff.support) :
      d none = 0 ∧ ∀ i, 0 ≤ d (some i) ∧ d (some i) ≤ L := by
    rw [hcoeff] at hd
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
    refine ⟨rfl, fun i => ⟨Int.natCast_nonneg _, ?_⟩⟩
    change (μ i : ℤ) ≤ (L : ℤ)
    exact_mod_cast (MvPolynomial.le_degreeOf_of_mem_support i hμ).trans
      ((A.degreeOf_le_totalDegree i).trans hL)
  have heval : evaluate φ x t F = MvPolynomial.eval₂ φ x A := by
    rw [show F = mixedToLaurent (polynomialChart A) from rfl, evaluate_embed]
    exact RingHom.congr_fun (polynomialChart_eval φ x t) A
  have he := eigenvector p φ x t η₀ B L u hq g root hCartier F z hb
    (heval ▸ hregular) (heval ▸ hvalue) hpole
  let W := weights B H (p ^ u) (by omega) g root
  have hs : F.coeff.sum (fun d c => W d c) = A.coeff.sum (fun μ a => W (I μ) a) := by
    rw [hcoeff]
    exact Finsupp.sum_mapDomain_index_addMonoidHom (fun d => (W d).toAddMonoidHom)
  change F.coeff.sum (fun d c => W d c) *ᵥ _ = _ at he
  rw [hs] at he
  exact he

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResiduePinsFinite.lean
section

/-! # One bounded extraction power for all residue matrices

The pin vector is determined by the tests alone. The extraction power used by every matrix
can be selected once from the pole bound and the finite coefficient field. Being a power of
the field cardinality makes its inverse Frobenius the identity on every coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

/-- The exact number of rows (and of columns) in (10.1). -/
theorem pin_dimension {σ β E k : Type*} [Fintype σ] [Fintype β] [Field E] [Field k]
    [Algebra k E] (B : Basis β k E) (H : ℕ) :
    Fintype.card (Index β σ H) =
      Module.finrank k E * (H + 1) ^ Fintype.card σ * (2 * H + 1) := by
  change Fintype.card (β × {e : Exponent σ // InBox H e}) = _
  rw [Fintype.card_prod, box_card, Module.finrank_eq_card_basis B]
  ac_rfl

/-- The first positive power of the ground-field cardinality above a pole budget.
The integer exponent is expressed as a power of the characteristic to use Cartier. -/
theorem exists_pin_power (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Fintype E]
    [CharP E p] [PerfectRing E p] (D : ℕ) :
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧
      (iterateFrobeniusEquiv E p u).symm.toRingHom = RingHom.id E := by
  obtain ⟨e, _, he⟩ := FiniteField.card E p
  let m := Nat.log (Fintype.card E) D + 1
  have hpow : p ^ ((e : ℕ) * m) = Fintype.card E ^ m := by rw [he, pow_mul]
  refine ⟨(e : ℕ) * m, Nat.mul_pos e.pos (Nat.succ_pos _), ?_, ?_, ?_⟩
  · rw [hpow]
    exact Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  · rw [hpow, show m = Nat.log (Fintype.card E) D + 1 from rfl, pow_succ']
    apply Nat.mul_le_mul_left
    rcases D with _ | n
    · simp
    · exact (Nat.pow_log_le_self _ n.succ_ne_zero).trans (le_max_left ..)
  · ext a
    apply (iterateFrobeniusEquiv E p ((e : ℕ) * m)).injective
    change (iterateFrobeniusEquiv E p ((e : ℕ) * m))
      ((iterateFrobeniusEquiv E p ((e : ℕ) * m)).symm a) = a ^ p ^ ((e : ℕ) * m)
    rw [RingEquiv.apply_symm_apply, hpow, FiniteField.pow_card_pow]

/-- The finite residue-pin construction of Lemma 10.1 from the coordinate Cartier formula,
one trace-one test, and a common bound on the test poles. The fixed pin and power serve every
regular polynomial of the prescribed degree, and the matrices use the identity coefficient map. -/
theorem residue_pins_of_branch {σ ι β E κ : Type*} [Fintype σ] [Fintype ι] [Fintype β]
    [Field E] [Fintype E] [Field κ]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [CharP E p] [PerfectRing E p]
    [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]
    (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (η₀ : LaurentSeries κ) (B : Basis β (ZMod p) E) (L D : ℕ)
    (g : ι → MvPolynomial (Option σ) E)
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom)
    (htrace : ∃ f : Mixed σ E, tracedRes p (mixedEval φ x t f * η₀) = 1)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -(D : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ (A : MvPolynomial σ E), A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ x A).order →
        (MvPolynomial.eval₂ φ x A).coeff 0 = algebraMap (ZMod p) κ z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  obtain ⟨u, hu, hD, hbound, hroot⟩ := exists_pin_power p E D
  obtain ⟨f, hf⟩ := htrace
  have hpin := nonzero_of_trace_one p φ x t η₀ B L g _ hCartier f hf
  have hfix (a : E) : a ^ (p^u) = a := by
    have h := (iterateFrobeniusEquiv E p u).apply_symm_apply a
    have hs : (iterateFrobeniusEquiv E p u).symm a = a := RingHom.congr_fun hroot a
    rw [hs] at h
    exact h
  refine ⟨u, hu, hD, hbound, hfix, hpin, ?_⟩
  intro A hL z hr hz
  apply polynomial_eigenvector p φ x t η₀ B L u _ g (RingHom.id E) _ A hL z hr hz
  · exact fun i => le_trans (by exact_mod_cast (neg_le_neg (by exact_mod_cast hD.le : (D : ℤ) ≤ p ^ u))) (hpole i)
  · exact (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hu.ne' p)
  · exact hroot ▸ hCartier u hu

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueDiagonalRow.lean
section

/-!
# The row equation of the boundary diagonal

Each substituted signed contraction is a polynomial in the *regular outputs*
of the chart. Applying the branch pin to its monomials produces the row
equation with the actual signed live value. The residue is taken only after
the complete contraction has been formed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype β] [Fintype ι]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]

/-- A matrix equality from the residue construction gives the scalar equation
on any substituted row, in terms of the entry evaluator on that row. -/
theorem pinRow_of_action (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (Ω : Index β σ H → ZMod p)
    (A : MvPolynomial σ E) (z : ZMod p) (i : Index β σ H)
    (ha : (∑ μ ∈ A.support, weights B H q hq g (.id E)
      (Residue.mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h A * Ω h = z * Ω i := by
  have he := congrFun ha i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  have hμ : parameterShift = (fun μ : σ →₀ ℕ => Residue.mixedIndex (polynomialIndex μ)) := by
    funext μ i
    cases i <;> rfl
  simpa only [pinEntry_eq_support_sum, entryWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    hμ] using he

/-- Parameters of the full parse table for the paired signed family. -/
abbrev PairedParameters (k s : ℕ) :=
  VPVNP.GrammarLabel (Fin (k+1) × Bool) (ParseTable.State (Fin (k+1) × Bool) s) (k+1)

/-- Applying Lemma 10.1 to the actual polynomial of (11.1) gives the row tested
against the signed live contraction. The same chart and pin may be used for every
choice of layout and literal/pin bits. -/
theorem signed_pinRow {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] (k s : ℕ)
    (φ : E →+* LaurentSeries κ) (v : PairedParameters k s → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (PairedParameters k s)) E)
    (Ω : Index β (PairedParameters k s) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (PairedParameters k s) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : (substituted E k s layout pins).totalDegree ≤ L)
    (hy : ∀ e, 0 ≤ (eval₂ (Int.castRingHom (LaurentSeries κ)) v (ParseTable.table _ k s e)).order)
    (hc : ∀ e, (eval₂ (Int.castRingHom (LaurentSeries κ)) v (ParseTable.table _ k s e)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (Pstar (k+1))) e))
    (i : Index β (PairedParameters k s) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (substituted E k s layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let Y (e : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :=
    map (Int.castRingHom E) (ParseTable.table _ k s e)
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (Pstar (k+1)))
  let Q := queryPolynomial (ZMod p) (pairedQuery layout pins)
  have hY (e) : eval₂Hom φ v (Y e) = eval₂ (Int.castRingHom (LaurentSeries κ)) v
      (ParseTable.table _ k s e) := by
    change eval₂ φ v (map _ _) = _
    rw [eval₂_map, Subsingleton.elim (φ.comp (Int.castRingHom E)) (Int.castRingHom (LaurentSeries κ))]
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v Y c (fun e => (hY e).symm ▸ hy e) (fun e => (hY e).symm ▸ hc e) Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) Y Q = substituted E k s layout pins :=
    substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from (live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _ hL _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueCartierIteration.lean
section

/-!
# Iteration of the branch change-of-coordinates formula

Lemma 10.2 can be verified first for the characteristic power. At each successive
iteration, the pullout identity on the ambient chart adds the missing equation
powers. This gives exactly the exponent `p^u − 1` in every equation of the chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped LaurentSeries BigOperators

variable {σ ι E K : Type*} [Field E] [Field K]

/-- Two successive extractions on a branch have the product Frobenius power. -/
theorem branchCartier_comp (p u v : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p u (cartier p v D) = cartier p (u + v) D := by
  ext i
  simp only [cartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  simp only [pow_add, Nat.cast_mul]
  ring

/-- At the zeroth Frobenius iterate the Laurent polynomial coefficient operator is the identity. -/
theorem ambientCartier_iter_zero (p : ℕ) [ExpChar E p] [PerfectRing E p] (f : Laurent σ E) :
    ambientCartier p 0 f = f := by
  ext e
  rw [ambientCartier_coeff]
  apply (iterateFrobeniusEquiv E p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  congr 1
  funext i
  simp [sourceIndex]

/-- At the zeroth Frobenius iterate the Laurent series coefficient operator is the identity. -/
theorem branchCartier_iter_zero (p : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p 0 D = D := by
  ext i
  rw [cartier_coeff]
  apply (iterateFrobeniusEquiv K p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  simp

private theorem equationProduct_eq_pow [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) :
    equationProduct q g = (toLaurent (∏ i, g i)) ^ (q - 1) := by
  rw [equationProduct, Finset.prod_pow, map_pow]

/-- The two weights before two ambient extractions give precisely the equation product
for their combined exponent. -/
theorem ambientCartier_equations_comp [Fintype ι] (p u v : ℕ)
    [ExpChar E p] [PerfectRing E p] (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E) :
    ambientCartier p u (ambientCartier p v (f * equationProduct (p ^ v) g) *
      equationProduct (p ^ u) g) =
    ambientCartier p (u + v) (f * equationProduct (p ^ (u + v)) g) := by
  simp only [equationProduct_eq_pow]
  let G := toLaurent (∏ i, g i)
  let a := p ^ u - 1
  let b := p ^ v - 1
  change ambientCartier p u (ambientCartier p v (f * G^b) * G^a) =
    ambientCartier p (u + v) (f * G ^ (p ^ (u + v) - 1))
  have hexp : a * p ^ v + b = p ^ (u + v) - 1 := by
    have hu := expChar_pow_pos E p u
    have hv := expChar_pow_pos E p v
    have ha : a + 1 = p ^ u := Nat.sub_add_cancel hu
    have hb : b + 1 = p ^ v := Nat.sub_add_cancel hv
    rw [pow_add, ← ha, add_mul, one_mul]
    omega
  rw [mul_comm _ (G ^ a), ← ambientCartier_pow_mul, ambientCartier_comp, ← pow_mul, ← hexp,
    pow_add]
  ring_nf

/-- The characteristic-power case of (10.2) implies all positive iterates, for the same
branch differential, chart equations and coefficient embedding. -/
theorem branch_formula_iterate [Fintype σ] [Fintype ι] (p : ℕ)
    [ExpChar E p] [PerfectRing E p] [ExpChar K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) (f : Mixed σ E) : ∃ z : Mixed σ E,
      mixedToLaurent z = ambientCartier p u (mixedToLaurent f * equationProduct (p ^ u) g) ∧
      cartier p u (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  induction u with
  | zero => exact ⟨f, by simp [equationProduct_eq_pow, ambientCartier_iter_zero],
      by rw [branchCartier_iter_zero]⟩
  | succ u ih =>
    obtain ⟨z, hpoly, hbranch⟩ := ih
    obtain ⟨w, hpol', hbranch'⟩ := step z
    refine ⟨w, ?_, ?_⟩
    · rw [hpol', hpoly, ambientCartier_equations_comp, Nat.add_comm 1 u]
    · rw [Nat.add_comm u 1, ← branchCartier_comp, hbranch, hbranch']

/-- The iterated formula supplies the change-of-coordinates input to the actual matrix pins. -/
theorem pin_compatibility_iterate [Fintype σ] [Fintype ι] (p : ℕ) [Fact p.Prime]
    [CharP E p] [PerfectRing E p] [CharP K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) : ResiduePins.CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom := by
  intro f
  obtain ⟨z, hpoly, hbranch⟩ := branch_formula_iterate p g φ x t η₀ step u f
  change ResiduePins.evaluate φ x t (ambientCartier p u
    (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ = _
  rw [← hpoly, ResiduePins.evaluate_embed, hbranch]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenRecurrence.lean
section

/-!
# Iteration of the length and concentration estimates

In Lemma 6.1 every pack in round `j` represents `K^j` original packs. Equation (6.3)
averages the lengths of its children but uses the maximum of their concentrations.
The two coordinates therefore have to be bounded separately before combining them
in the final site cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology
open scoped BigOperators

/-- The packs and charged quantities in a sequence of combining rounds. -/
structure Batch (K : ℕ) where
  /-- Packs in a round, including any alternative summands that occur there. -/
  Packs : ℕ → Type*
  /-- The `K` input packs combined at a node. -/
  child : ∀ {j}, Packs (j + 1) → Fin K → Packs j
  /-- Total charged length with bit multiplicity. -/
  length : ∀ {j}, Packs j → ℝ
  /-- Tile concentration of positive-length bits. -/
  concentration : ∀ {j}, Packs j → ℝ

/-- Equation (6.3) through round `b`, with `V` a common upper bound on the tile counts. -/
def Batch.Estimates {K : ℕ} (T : Batch K) (hK : 0 < K) (b : ℕ) (r C V : ℝ) : Prop :=
  ∀ j < b, ∀ p : T.Packs (j + 1),
    let average := (∑ i, T.length (T.child p i)) / K
    let maximum := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun i => T.concentration (T.child p i))
    T.length p / K ≤ r * average + C * (Real.sqrt K)⁻¹ * maximum + C * V ∧
    T.concentration p / K ≤ C * (average + (Real.sqrt K)⁻¹ * maximum)

/-- Componentwise majorant for per-original-input length and concentration. -/
def envelope (r C t V w x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (w, x)
  | n + 1 =>
    let y := envelope r C t V w x n
    (r * y.1 + C * t * y.2 + C * V, C * (y.1 + t * y.2))

/-- Applying (6.3) to arbitrary children preserves both envelope bounds, with the
unnormalized totals at round `j` multiplied by exactly `K^j`. -/
theorem Batch.le_envelope {K b : ℕ} (T : Batch K) {hK : 0 < K} {r C V w x : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hV : 0 ≤ V) (hstep : T.Estimates hK b r C V)
    (hinput : ∀ p : T.Packs 0, T.length p ≤ w ∧ T.concentration p ≤ x) :
    ∀ j ≤ b, ∀ p : T.Packs j,
      let y := envelope r C (Real.sqrt K)⁻¹ V w x j
      T.length p ≤ (K : ℝ)^j * y.1 ∧ T.concentration p ≤ (K : ℝ)^j * y.2 := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have ht : 0 ≤ (Real.sqrt K)⁻¹ := by positivity
  intro j
  induction j with
  | zero => simpa [envelope] using fun (_ : 0 ≤ b) => hinput
  | succ j ih =>
    intro hj p
    let y := envelope r C (Real.sqrt K)⁻¹ V w x j
    let S := (K : ℝ)^j
    have inputs (i : Fin K) := ih (by omega) (T.child p i)
    have havg : (∑ i, T.length (T.child p i)) / K ≤ S * y.1 := by
      apply (div_le_iff₀ hk).2
      calc
        _ ≤ ∑ _ : Fin K, S * y.1 := Finset.sum_le_sum fun i _ => (inputs i).1
        _ = _ := by simp [mul_comm]
    have hmax : Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun i => T.concentration (T.child p i)) ≤ S * y.2 :=
      Finset.sup'_le _ _ fun i _ => (inputs i).2
    have hround : C * V ≤ S * (C * V) := le_mul_of_one_le_left (mul_nonneg hC hV)
      (one_le_pow₀ hk1)
    obtain ⟨hw, hx⟩ := hstep j (by omega) p
    have hlen := hw.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left havg hr)
      (mul_le_mul_of_nonneg_left hmax (mul_nonneg hC ht))) hround)
    have hconc := hx.trans (mul_le_mul_of_nonneg_left
      (add_le_add havg (mul_le_mul_of_nonneg_left hmax ht)) hC)
    constructor
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hlen
        _ = _ := by change _ = (K : ℝ)^(j+1) * (r * y.1 + C * (Real.sqrt K)⁻¹ * y.2 + C * V)
                    dsimp [S]; ring
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hconc
        _ = _ := by change _ = (K : ℝ)^(j+1) * (C * (y.1 + (Real.sqrt K)⁻¹ * y.2))
                    dsimp [S]; ring

private theorem envelope_linear (r C t V M w x : ℝ) (n : ℕ) :
    envelope r C t V (M * w) (M * x) n =
      (M * (envelope r C t 0 w x n).1 + V * (envelope r C t 1 0 0 n).1,
       M * (envelope r C t 0 w x n).2 + V * (envelope r C t 1 0 0 n).2) := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp only [envelope, ih, Prod.mk.injEq]; constructor <;> ring

private theorem continuous_envelope (r C V w x : ℝ) (n : ℕ) :
    Continuous (fun t => envelope r C t V w x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hf := ih.fst
    have hs := ih.snd
    change Continuous (fun t => (_, _))
    exact ((continuous_const.mul hf).add ((continuous_const.mul continuous_id).mul hs)
      |>.add continuous_const).prodMk (continuous_const.mul (hf.add (continuous_id.mul hs)))

private theorem envelope_zero_fst (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x n).1 = r^n * w := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp [envelope, ih, pow_succ', mul_assoc]

private theorem envelope_zero_snd (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x (n+1)).2 = C * (r^n * w) := by
  simp [envelope, envelope_zero_fst]

/-- The normalized output site cost has coefficient at most `1/2` on the maximum
input cost. The number of steps is chosen before the pattern constants `C`,
`Cin` and `Cout`; the site weight is chosen before the sufficiently large
integer fan-in. Here `A` bounds nonlocal rounded bits by charged length and `L`
bounds initial length by nonlocal bits. -/
theorem exists_shortening_epoch {r L A : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 0 ≤ L) (hA : 0 ≤ A) :
    ∃ b : ℕ, 0 < b ∧ ∀ C Cin Cout : ℝ, 0 ≤ C → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ K : ℕ in atTop, ∃ hK : 0 < K, ∀ (T : Batch K) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          T.Estimates hK b r C V →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (K : ℝ)^b ≤
              M / 2 + E * V := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (A * L)
  have hsmall : ∀ᶠ b : ℕ in atTop, A * L * r^b < 1/8 :=
    (by simpa using hlim : Tendsto (fun b : ℕ => A * L * r^b) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨b, hb⟩ := eventually_atTop.mp hsmall
  refine ⟨b+1, by omega, ?_⟩
  intro C Cin Cout hC _ hCout
  let D := Cout * (C * (r^b * L))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let weight := 1 / (8 * (D + 1))
  have hweight : 0 < weight := by dsimp [weight]; positivity
  have hweighted : weight * D < 1/8 := by
    dsimp [weight]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let cost := fun t V w x : ℝ =>
    A * (envelope r C t V w x (b+1)).1 + weight * Cout * (envelope r C t V w x (b+1)).2
  have cont (V w x : ℝ) : Continuous (fun t => cost t V w x) :=
    (continuous_const.mul (continuous_envelope _ _ _ _ _ _).fst).add
      (continuous_const.mul (continuous_envelope _ _ _ _ _ _).snd)
  have hcost : cost 0 0 L (Cin / weight) < 1/2 := by
    dsimp only [cost]
    rw [envelope_zero_fst, envelope_zero_snd]
    dsimp only [D] at hweighted
    linarith only [hb (b+1) (by omega), hweighted]
  let E := max 0 (cost 0 1 0 0) + 1
  have hE : 0 < E := by dsimp [E]; linarith [le_max_left 0 (cost 0 1 0 0)]
  have htiles : cost 0 1 0 0 < E := by dsimp [E]; linarith [le_max_right 0 (cost 0 1 0 0)]
  have ht : Tendsto (fun K : ℕ => (Real.sqrt K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have eventual (V w x e : ℝ) (he : cost 0 V w x < e) :
      ∀ᶠ K : ℕ in atTop, cost (Real.sqrt K)⁻¹ V w x < e :=
    ((cont V w x).continuousAt.tendsto.comp ht).eventually (gt_mem_nhds he)
  refine ⟨weight, hweight, E, hE, ?_⟩
  filter_upwards [eventual 0 L (Cin / weight) _ hcost, eventual 1 0 0 E htiles,
    eventually_gt_atTop 0] with K hinputCoeff htileCoeff hK
  refine ⟨hK, ?_⟩
  intro T M V hM hV hstep hinput p
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hw, hx⟩ := T.le_envelope hr hC hV hstep hinput _ le_rfl p
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hw hA)
    (mul_le_mul_of_nonneg_left hx (mul_nonneg hweight.le hCout))
  apply (div_le_iff₀ (pow_pos hk _)).mpr
  apply hbound.trans
  rw [envelope_linear]
  calc
    _ = (M * cost (Real.sqrt K)⁻¹ 0 L (Cin / weight) + V * cost (Real.sqrt K)⁻¹ 1 0 0) *
        (K : ℝ)^(b+1) := by dsimp only [cost]; ring
    _ ≤ (M * (1/2) + V * E) * (K : ℝ)^(b+1) :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hinputCoeff.le hM)
        (mul_le_mul_of_nonneg_left htileCoeff.le hV)) (pow_nonneg hk.le _)
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStageBounds.lean
section

/-!
# Uniformizing the coefficients of the finitely many shortening stages

The contraction factor is fixed by the crossing before the number of
rounds is chosen. Each subsequent preparation may enlarge the other
coefficient in (6.3). Summing these nonnegative coefficients after the
rounds have been prepared gives a uniform constant before the fan-in
and starting cover depth are chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology Finset

/-- Equation (6.3) on each node, with a separate coefficient for each of
the finitely many prepared relative catalogs. -/
def Batch.StageBounds {k b : ℕ} (T : Batch k) (hk : 0 < k) (r V : ℝ)
    (C : Fin b → ℝ) : Prop :=
  ∀ i : Fin b, ∀ p : T.Packs (i.val + 1),
    let W := (∑ j, T.length (T.child p j)) / k
    let X := univ.sup' ⟨⟨0, hk⟩, mem_univ _⟩ fun j => T.concentration (T.child p j)
    T.length p / k ≤ r * W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
    T.concentration p / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)

/-- Stage-by-stage estimates imply the hypothesis of the envelope iteration
uniformly over the children and all realized profile branches. -/
theorem Batch.estimates_of_stages {k b : ℕ} (T : Batch k) {hk : 0 < k} {r V : ℝ}
    (hV : 0 ≤ V) {C : Fin b → ℝ} (hC : ∀ i, 0 ≤ C i)
    (hpos : ∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p)
    (hstep : T.StageBounds hk r V C) : T.Estimates hk b r (∑ i, C i) V := by
  intro j hj p
  let i : Fin b := ⟨j,hj⟩
  obtain ⟨hw,hx⟩ := hstep i p
  have hc : C i ≤ ∑ i, C i := single_le_sum (f := C) (fun i _ => hC i) (mem_univ _)
  have ht : 0 ≤ (Real.sqrt k)⁻¹ := by positivity
  have ha : 0 ≤ (∑ a, T.length (T.child p a)) / k :=
    div_nonneg (sum_nonneg fun a _ => (hpos _ hj _).1) (Nat.cast_nonneg _)
  let zero : Fin k := ⟨0,hk⟩
  have hm : 0 ≤ univ.sup' ⟨zero, mem_univ _⟩ fun a => T.concentration (T.child p a) :=
    ((hpos _ hj (T.child p zero)).2).trans (le_sup' (fun a => T.concentration (T.child p a)) (mem_univ zero))
  exact ⟨hw.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) hm) _)
    (mul_le_mul_of_nonneg_right hc hV)),
    hx.trans (mul_le_mul_of_nonneg_right hc (add_nonneg ha (mul_nonneg ht hm)))⟩

/-- Finite-stage version of Lemma 6.1's arithmetic. The radius and saving
from the fixed crossing determine a single contraction; the round count
is chosen before all coefficients from the relative catalogs and motions. -/
theorem exists_epoch_of_stage_bounds {ν L A : ℝ} (hν : 0 < ν) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    let r := max 0 (1-(ν/2)/2)
    ∃ b : ℕ, 0 < b ∧ ∀ (C : Fin b → ℝ) (Cin Cout : ℝ),
      (∀ i, 0 ≤ C i) → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k, ∀ (T : Batch k) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          (∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p) →
          T.StageBounds hk r V C →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (k : ℝ)^b ≤
              M / 2 + E * V := by
  intro r
  have hr : 0 ≤ r := le_max_left ..
  have hr' : r < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨b,hb,bound⟩ := exists_shortening_epoch hr hr' hL hA
  refine ⟨b,hb,?_⟩
  intro C Cin Cout hC hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := bound (∑ i, C i) Cin Cout (sum_nonneg fun i _ => hC i) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro T M V hM hV hpos step input
  exact h T M V hM hV (T.estimates_of_stages hV hC hpos step) input

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenAdaptiveTree.lean
section

/-!
# The actual adaptive K-ary history tree inside one shortening epoch

Each node stores its K distinct predecessor histories and its new joint
profile. For an arbitrary tuple of initial packs the histories are finite.
The associated numerical batch is indexed by these same nodes and keeps
the exact predecessor projections used in the tensor expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing Finset
open scoped Classical

universe u

/-- The ordered original leaves of a single depth-n node. -/
def Leaves (k : ℕ) (A : Type u) : ℕ → Type u
  | 0 => A
  | n+1 => Fin k → Leaves k A n

/-- Public free ports after n stages, with each child's indices kept distinct. -/
def Port (k : ℕ) (P : Type) : ℕ → Type
  | 0 => P
  | n+1 => Fin k × Port k P n

/-- The bit width of a free port is inherited from its original leaf. -/
def width {P : Type} (bits : P → ℕ) (k : ℕ) : (n : ℕ) → Port k P n → ℕ
  | 0 => bits
  | n+1 => fun p => width bits k n p.2

/-- The independent tensor product of the given K^n input packs. -/
def parallelLeaves {D k : ℕ} {P : Type} {bits : P → ℕ} {R A : Type*}
    (leaf : A → Pack D P bits R) : (n : ℕ) → Leaves k A n → Pack D (Port k P n) (width bits k n) R
  | 0, x => leaf x
  | n+1, x => parallelPacks (fun i => parallelLeaves leaf n (x i))

/-- One bounded-height family of adaptive profile choices on the actual
child states. No stage is requested beyond the final round. -/
structure System (k b : ℕ) (A : ℕ → Type u) where
  /-- Profile enumeration and output state of a step after its inputs are known. -/
  choose : ∀ n, n < b → (Fin k → A n) → ProfileSum (A (n+1))

/-- A node history names a physical state at its stage. The set of all
possible starting states may be infinite; each fixed input tuple has
only finitely many attainable histories. -/
structure Layer (A : Type u) where
  /-- History and its initial leaf names. -/
  Name : Type u
  /-- The chosen output state. -/
  state : Name → A

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- Nodes store predecessor names and the attained profile of their actual child states. -/
def layer : (j : ℕ) → Layer (A j)
  | 0 => ⟨A 0,id⟩
  | n+1 =>
    let old := layer n
    { Name := Σ c : Fin k → old.Name, Σ h : PLift (n < b), (S.choose n h.down (fun i => old.state (c i))).Index
      state := fun z => (S.choose n z.2.1.down (fun i => old.state (z.1 i))).term z.2.2 }

/-- The true predecessor projections and measured state quantities give
the numerical Batch for the finite-stage recurrence. -/
def batch (W X : ∀ n, A n → ℝ) : Batch k where
  Packs := fun n => (S.layer n).Name
  child := fun p => p.1
  length := fun {n} p => W n ((S.layer n).state p)
  concentration := fun {n} p => X n ((S.layer n).state p)

/-- Lift a fixed parent profile into the global node history above the
specified child histories, retaining all those histories. -/
def nextNames (j : ℕ) (hj : j < b) (c : Fin k → (S.layer j).Name) : ProfileSum (S.layer (j+1)).Name :=
  let p := S.choose j hj (fun i => (S.layer j).state (c i))
  ⟨p.Index,p.finite,fun q => ⟨c,⟨⟨hj⟩,q⟩⟩⟩

/-- All attainable histories above an arbitrary fixed tuple of original
leaf states. Distinct profile choices retain separate summands. -/
def histories : (n : ℕ) → n ≤ b → Leaves k (A 0) n → ProfileSum (S.layer n).Name
  | 0, _, a => ⟨PUnit,inferInstance,fun _ => a⟩
  | n+1, hn, a => combineProfiles (fun i => histories n (by omega) (a i)) (S.nextNames n (by omega))

variable {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
variable (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R)

/-- A pointwise tensor identity on the concrete K child packs for each
attained next-stage profile. -/
def Exact : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j) (x : Ports (width bits k (j+1))),
    (parallelPacks (fun i => pack j (c i))).tensor x =
      ∑ q, (pack (j+1) ((S.choose j hj c).term q)).tensor x

set_option maxHeartbeats 1200000 in
/-- For every arbitrary input leaf tuple, the sum on the actual dependent
profile histories gives its full independent tensor product. -/
theorem tensor_histories (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (x : Ports (width bits k n)) :
    (parallelLeaves (pack 0) n a).tensor x =
      ∑ q, (pack n ((S.layer n).state ((S.histories n hn a).term q))).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (pack 0 a).tensor x)).symm
  | succ n ih =>
    let H := fun i : Fin k => S.histories n (by omega) (a i)
    let z := fun (i : Fin k) (t : (H i).Index) => (S.layer n).state ((H i).term t)
    refine (Network.parallel_value (fun i => (parallelLeaves (pack 0) n (a i)).layout)
      (fun i => (parallelLeaves (pack 0) n (a i)).table) x).trans ?_
    trans ∏ i : Fin k, ∑ h : (H i).Index, (pack n (z i h)).tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (a i) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ i, (H i).Index, (S.choose n (by omega) (fun i => z i (c i))).Index,
      (pack (n+1) ((S.choose n (by omega) (fun i => z i (y.1 i))).term y.2)).tensor x
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (pack n (z i (c i))).layout)
      (fun i => (pack n (z i (c i))).table) x).symm.trans (exact n (by omega) (fun i => z i (c i)) x)

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenAdaptiveInputs.lean
section

/-!
# Restricting the physical batch to its actual input leaves

An upper bound on the cost of the chosen K^b leaves bounds every
history above those leaves. Other admissible starting packs at the
same cover level may have arbitrarily larger cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Packing

universe u

/-- A predicate on every original input in a finite leaf tuple. -/
def allLeaves {k : ℕ} {A : Type u} (test : A → Prop) : (n : ℕ) → Leaves k A n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, allLeaves test n (a i)

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- A history passes the input bound precisely when each of its original
leaf states passes. -/
def fromInputs (test : A 0 → Prop) : (n : ℕ) → (S.layer n).Name → Prop
  | 0, a => test a
  | n+1, z => ∀ i, fromInputs test n (z.1 i)

/-- Every attained histogram history over a given leaf tuple has exactly
that tuple's admissible leaves. -/
theorem fromInputs_histories (test : A 0 → Prop) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (ha : allLeaves test n a) (q : (S.histories n hn a).Index) :
    S.fromInputs test n ((S.histories n hn a).term q) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact fun i => ih (by omega) (a i) (ha i) (q.1 i)

/-- The actual K-ary batch restricted to nodes satisfying the chosen initial predicate. -/
def batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop) : Batch k where
  Packs := fun n => {a : (S.layer n).Name // S.fromInputs test n a}
  child := fun z i => ⟨z.val.1 i,z.property i⟩
  length := fun {n} p => W n ((S.layer n).state p.val)
  concentration := fun {n} p => X n ((S.layer n).state p.val)

/-- Passing to the chosen input leaves preserves both stage bounds. -/
theorem stageBounds_batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop)
    {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : (S.batch W X).StageBounds hk r V C) :
    (S.batchFrom W X test).StageBounds hk r V C := fun i z => rows i z.val

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenAdaptiveFlatten.lean
section

/-!
# Flat port and leaf numbers of a complete shortening tree

The first branch digit is the most significant. A child number `i` and
local copy ordinal `j` have flat index `k^b * i + j`. Every flattened port
keeps its original width and every child pack keeps its own tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

/-- Row-major numbering of the children and their depth-`b` leaves. -/
def copyIndex (k b : ℕ) : Fin k × Fin (k^b) ≃ Fin (k^(b+1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))

/-- The first branch digit strides by the full number of copies beneath that branch. -/
theorem copyIndex_val (k b : ℕ) (i : Fin k) (j : Fin (k^b)) :
    (copyIndex k b (i,j)).val = k^b * i.val + j.val := Nat.add_comm _ _

private def singletonPort (P : Type) : P ≃ Fin 1 × P where
  toFun p := (0,p)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- Relabel the free ports by their flat leaf number and their original port. -/
def portEquiv (k : ℕ) (P : Type) : (b : ℕ) → Port k P b ≃ Fin (k^b) × P
  | 0 => singletonPort P
  | b+1 => ((Equiv.refl (Fin k)).prodCongr (portEquiv k P b)).trans
      ((Equiv.prodAssoc (Fin k) (Fin (k^b)) P).symm.trans ((copyIndex k b).prodCongr (Equiv.refl P)))

/-- The child and local ordinal give the row-major flat port exactly. -/
theorem portEquiv_succ (k : ℕ) (P : Type) (b : ℕ) (i : Fin k) (p : Port k P b) :
    portEquiv k P (b+1) (i,p) = (copyIndex k b (i,(portEquiv k P b p).1),(portEquiv k P b p).2) := rfl

/-- The relabelling keeps the original bit width of every external slot. -/
theorem width_portEquiv {P : Type} (bits : P → ℕ) (k : ℕ) (b : ℕ) (p : Port k P b) :
    width bits k b p = bits (portEquiv k P b p).2 := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih p.2

/-- A complete tree of arbitrary leaf values is bijective to an arbitrary flat array. -/
def leavesEquiv (k : ℕ) (A : Type*) : (b : ℕ) → (Fin (k^b) → A) ≃ Leaves k A b
  | 0 => Equiv.funUnique (Fin 1) A
  | b+1 => ((copyIndex k b).symm.arrowCongr (Equiv.refl A)).trans
      ((Equiv.curry (Fin k) (Fin (k^b)) A).trans (Equiv.piCongrRight fun _ => leavesEquiv k A b))

/-- A child receives exactly its contiguous row-major block of the input array. -/
theorem leavesEquiv_succ (k : ℕ) (A : Type*) (b : ℕ) (flat : Fin (k^(b+1)) → A) (i : Fin k) :
    leavesEquiv k A (b+1) flat i = leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))) := rfl

/-- Pull a flat external assignment onto the nested free ports. -/
def nestedPorts {P : Type} (bits : P → ℕ) (k b : ℕ)
    (x : Ports (fun p : Fin (k^b) × P => bits p.2)) : Ports (width bits k b) :=
  fun p t => x (portEquiv k P b p) (Fin.cast (width_portEquiv bits k b p) t)

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

/-- A physical output pack presented with one flat leaf number on each free port.
Its internal sites, cables and local tensors are retained. -/
def flattenPack (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R) :
    Pack D (Fin (k^b) × P) (fun q => bits q.2) R where
  layout := { p.layout with attach := fun q => p.layout.attach ((portEquiv k P b).symm q) }
  table v a x := p.table v a (fun q t =>
    x ⟨portEquiv k P b q.val, by
      change p.layout.attach ((portEquiv k P b).symm (portEquiv k P b q.val)) = v
      rw [Equiv.symm_apply_apply]; exact q.property⟩ (Fin.cast (width_portEquiv bits k b q.val) t))

/-- Relabelling free ports commutes with the contraction of the actual output network. -/
theorem tensor_flattenPack [CommSemiring R] (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R)
    (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b p).tensor x = p.tensor (nestedPorts bits k b x) := rfl

private theorem flat_product [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (parallelLeaves leaf b (leavesEquiv k A b flat)).tensor (nestedPorts bits k b x) =
      ∏ i, (leaf (flat i)).tensor (fun p => x (i,p)) := by
  induction b with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => (leaf (flat i)).tensor (fun p => x (i,p)))).symm
  | succ b ih =>
    let N := fun i : Fin k => parallelLeaves leaf b (leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))))
    have hprod := Network.parallel_value (fun i => (N i).layout) (fun i => (N i).table) (nestedPorts bits k (b+1) x)
    refine hprod.trans ?_
    let f (z : Fin (k^(b+1))) := (leaf (flat z)).tensor (fun p => x (z,p))
    have he := (copyIndex k b).prod_comp f
    rw [Fintype.prod_prod_type] at he
    apply Eq.trans _ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => flat (copyIndex k b (i,j)))
      (fun q => x (copyIndex k b (i,q.1),q.2))

/-- For every flat array of arbitrary input packs, nested parallel grouping has the same
tensor as their ordinary flat parallel union, with the exact free-port relabelling. -/
theorem tensor_parallelLeaves [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b (parallelLeaves leaf b (leavesEquiv k A b flat))).tensor x =
      (parallelPacks (fun i => leaf (flat i))).tensor x :=
  (flat_product leaf b flat x).trans (Network.parallel_value (fun i => (leaf (flat i)).layout)
    (fun i => (leaf (flat i)).table) x).symm

/-- The full dependent histogram sum for one inner epoch, exposed on the flat external ports
required by the next placement or sewing operation. -/
theorem System.tensor_flatHistories [CommSemiring R] {b : ℕ} {A : ℕ → Type*} (S : System k b A)
    (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R) (exact : S.Exact pack)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    (parallelPacks (fun i => pack 0 (flat i))).tensor x =
      ∑ q, (flattenPack n (pack n ((S.layer n).state ((S.histories n hn (leavesEquiv k (A 0) n flat)).term q)))).tensor x :=
  (tensor_parallelLeaves (pack 0) n flat x).symm.trans
    (S.tensor_histories pack exact n hn (leavesEquiv k (A 0) n flat) (nestedPorts bits k n x))

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryEquiv.lean
section

/-! # Fixed public profile slots for an adaptive dependent history

Slots depend only on the public tree shape and level. Their valid contents
may depend on all child choices. Encoding a summand preserves its entire
ordered tuple of child histories, even when different summands output the
same physical state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

/-- Public guess pins of a node: disjoint child transcripts and the local count words. -/
def Slot (k : ℕ) (G : ℕ → Type) : ℕ → Type
  | 0 => Empty
  | n+1 => (Fin k × Slot k G n) ⊕ G n

instance (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d : ℕ) : Fintype (Slot k G d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih => exact inferInstanceAs (Fintype ((Fin k × Slot k G n) ⊕ G n))

/-- The number of profile bits grows with the actual nodes, independently of the number of
mathematical histories. -/
theorem slot_card_le (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d M : ℕ)
    (cap : ∀ n < d, Fintype.card (G n) ≤ M) :
    Fintype.card (Slot k G d) ≤ historyTreeCost k 0 M d := by
  apply le_historyTreeCost (fun j => Fintype.card (Slot k G j)) d
  · change Fintype.card Empty ≤ 0
    simp
  · intro j hj
    change Fintype.card ((Fin k × Slot k G j) ⊕ G j) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_left (cap j hj) _

variable {k b : ℕ} {A : ℕ → Type*} {G : ℕ → Type}

/-- An injective, fixed-slot encoding of the actual local choice at each child tuple. -/
structure Codec (S : System k b A) (G : ℕ → Type) where
  /-- The bits written for the local term selected from the child-dependent sum. -/
  word : ∀ j (h : j<b) (c : Fin k → A j), (S.choose j h c).Index → G j → Bool
  /-- Local words uniquely identify each summand in that dependent profile enumeration. -/
  injective : ∀ j h c, Function.Injective (word j h c)

variable {S : System k b A} (C : Codec S G)

/-- The true physical output state for one indexed history of a fixed input leaf tuple. -/
def state (n : ℕ) (h : n ≤ b) (a : Leaves k (A 0) n) (q : (S.histories n h a).Index) : A n :=
  (S.layer n).state ((S.histories n h a).term q)

/-- The full transcript of an adaptive history. No fields are required at a bottom bundle. -/
def encode : (n : ℕ) → (h : n ≤ b) → (a : Leaves k (A 0) n) →
    (S.histories n h a).Index → Slot k G n → Bool
  | 0, _, _, _, j => j.elim
  | n+1, h, a, q, .inl (i,j) => encode n (by omega) (a i) (q.1 i) j
  | n+1, h, a, q, .inr j => C.word n (by omega) (fun i => state n (by omega) (a i) (q.1 i)) q.2 j

/-- Distinct adaptive histories have distinct complete public bit strings, even when some
choices lead to equal final layouts. -/
theorem encode_injective (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) :
    Function.Injective (encode C n hn a) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c=d := by
      funext i
      apply ih (by omega) (a i)
      exact funext (fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := C.injective n (by omega) (fun i => state n (by omega) (a i) (c i))
      (show C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) u =
          C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) v from
        funext (fun j => congrFun eq (.inr j)))
    subst v
    rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalRowTree.lean
section

/-! # Fixed numeric names of original ports in a physical row history

A combining node preserves a child's original port row with a fixed offset.
The history may change the physical state and the identities of all newly
allocated rows. The original port row is nevertheless a sum of the offsets
of its public child digits and its bottom row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Shortening Adaptive

variable {k b D : ℕ} {A : ℕ → Type*} {P : Type} {bits : P → ℕ}
    (S : System k b A)
    (layout : ∀ n, A n → Network D (Port k P n) (width bits k n))
    (cap : ℕ → ℕ) (offset : ℕ → Fin k → ℕ)

/-- The actual sparse rows produced by one attained histogram. Original
child ports keep their rows inside the child's public rectangle. -/
structure Step where
  /-- Build the successor embedding from the incoming physical site rows. -/
  emit : ∀ n (hn : n < b) (c : Fin k → A n)
    (_ : ∀ j, (layout n (c j)).Site ↪ Fin (cap n)) (q : (S.choose n hn c).Index),
    (layout (n+1) ((S.choose n hn c).term q)).Site ↪ Fin (cap (n+1))
  /-- Read the numeric row of the physical successor at an original child port. -/
  atPort : ∀ n hn c ids q (j : Fin k) (p : Port k P n),
    (emit n hn c ids q ((layout (n+1) ((S.choose n hn c).term q)).attach (j,p))).val =
      offset n j + (ids j ((layout n (c j)).attach p)).val

/-- The actual physical state at a selected history index. -/
noncomputable def state (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (q : (S.histories n hn a).Index) := (S.layer n).state ((S.histories n hn a).term q)

variable {S layout cap offset}
variable (step : Step S layout cap offset)

/-- Real sparse site rows after a history, starting from the given physical bottom rows. -/
noncomputable def historyRows :
    (n : ℕ) → (hn : n ≤ b) → (flat : Fin (k^n) → A 0) →
    (∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0)) →
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) →
    (layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).Site ↪ Fin (cap n)
  | 0, _, _, bottom, _ => bottom 0
  | n+1, hn, flat, bottom, q => by
    let hl := Nat.lt_of_succ_le hn
    let child := fun j : Fin k => fun i => flat (copyIndex k n (j,i))
    let c := fun j : Fin k => state S n hl.le (leavesEquiv k (A 0) n (child j)) (q.1 j)
    exact step.emit n hl c (fun j => historyRows n hl.le (child j)
      (fun i => bottom (copyIndex k n (j,i))) (q.1 j)) q.2

/-- Public offsets of the digits of a leaf number. Only the padded level
capacities and the row-major leaf ordinal enter this function. -/
def flatOffset (offset : ℕ → Fin k → ℕ) : (n : ℕ) → Fin (k^n) → ℕ
  | 0, _ => 0
  | n+1, u =>
    let d := (copyIndex k n).symm u
    offset n d.1 + flatOffset offset n d.2

/-- A leaf address is computed by placing its child rectangle at the public
offset and then applying the same lookup to the remaining digits. -/
theorem flatOffset_succ (offset : ℕ → Fin k → ℕ) (n : ℕ) (j : Fin k) (u : Fin (k^n)) :
    flatOffset offset (n+1) (copyIndex k n (j,u)) = offset n j + flatOffset offset n u := by
  simp only [flatOffset,Equiv.symm_apply_apply]

/-- The stable physical row at every original port is exactly its bottom
site number plus the public digit offsets. This holds for all actual profiles. -/
theorem historyRows_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (bottom : ∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0))
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) (p : Port k P n) :
    let key := portEquiv k P n p
    (historyRows step n hn flat bottom q
      ((layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).attach p)).val =
      flatOffset offset n key.1 + (bottom key.1 ((layout 0 (flat key.1)).attach key.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨j,p⟩
    let hl := Nat.lt_of_succ_le hn
    let child := fun u : Fin k => fun i => flat (copyIndex k n (u,i))
    let c := fun u : Fin k => state S n hl.le (leavesEquiv k (A 0) n (child u)) (q.1 u)
    let ids := fun u : Fin k => historyRows step n hl.le (child u)
      (fun i => bottom (copyIndex k n (u,i))) (q.1 u)
    have hs := step.atPort n hl c ids q.2 j p
    have hc := ih hl.le (child j) (fun i => bottom (copyIndex k n (j,i))) (q.1 j) p
    dsimp only at hc ⊢
    rw [portEquiv_succ,flatOffset_succ]
    exact hs.trans ((congrArg (offset n j + ·) hc).trans (Nat.add_assoc ..).symm)

/-- Reading a flattened port of the terminal pack uses the fixed arithmetic
lookup of its flat leaf number, followed by the original bottom site row. -/
theorem flat_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (bottom : ∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0))
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) (u : Fin (k^n)) (p : P) :
    (historyRows step n hn flat bottom q
      ((layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).attach ((portEquiv k P n).symm (u,p)))).val =
      flatOffset offset n u + (bottom u ((layout 0 (flat u)).attach p)).val := by
  let name (key : Fin (k^n) × P) :=
    flatOffset offset n key.1 + (bottom key.1 ((layout 0 (flat key.1)).attach key.2)).val
  exact (historyRows_attach step n hn flat bottom q ((portEquiv k P n).symm (u,p))).trans
    (congrArg name ((portEquiv k P n).apply_symm_apply (u,p)))

variable (S) (read : ∀ n, A n → Port k P n → ℕ) (offset)
    (next : ∀ n (hn : n < b) c (q : (S.choose n hn c).Index) j p,
      read (n+1) ((S.choose n hn c).term q) (j,p) = offset n j + read n (c j) p)

include next in
/-- A row read directly from each complete state follows the fixed child
offsets down its attained history. The original leaves may have different
physical layouts and assigned row numbers. -/
theorem assignedRows (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (p : Port k P n) :
    let z := portEquiv k P n p
    read n (state S n hn (leavesEquiv k _ n flat) q) p =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    obtain ⟨j,p⟩ := p
    let hl := Nat.lt_of_succ_le hn
    let child := fun j : Fin k => fun u => flat (copyIndex k n (j,u))
    let c := fun j => state S n hl.le (leavesEquiv k _ n (child j)) (q.1 j)
    have hs := next n hl c q.2 j p
    have hc := ih hl.le (child j) (q.1 j) p
    dsimp only at hc ⊢
    rw [portEquiv_succ,flatOffset_succ]
    exact hs.trans ((congrArg (offset n j + ·) hc).trans (Nat.add_assoc ..).symm)

include next in
/-- The final row in the physical history on the specified flat leaves,
read using the public copy number and original port. -/
theorem assignedRows_flat (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (z : Fin (k^n) × P) :
    read n (state S n hn (leavesEquiv k _ n flat) q) ((portEquiv k P n).symm z) =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 :=
  (assignedRows S offset read next n hn flat q ((portEquiv k P n).symm z)).trans
    (congrArg (fun y : Fin (k^n) × P => flatOffset offset n y.1 + read 0 (flat y.1) y.2)
      ((portEquiv k P n).apply_symm_apply z))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchChart.lean
section

/-!
# Parameter charts in the curve construction

On the intersection of the standard chart `(1 : X)` with the chart whose
denominator is `Xₖ`, the coordinate change interchanges the homogeneous
positions `0` and `k`. The same rule gives its inverse, and its differential
is invertible in every characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Chart coordinates obtained by moving the nonzero coordinate `x k` to the front. -/
def chart (k : ι) (x : ι → K) : ι → K :=
  fun i => (if i = k then 1 else x i) / x k

/-- The projective chart change is its own inverse on the overlap. -/
theorem chart_involutive (k : ι) (x : ι → K) (hx : x k ≠ 0) :
    chart k (chart k x) = x := by
  funext i
  by_cases hik : i = k
  · subst i
    simp [chart]
  · simp [chart, hik, hx]

/-- The differential of the chart change, acting on a vector of coordinate derivatives. -/
def chartTangent (k : ι) (x w : ι → K) : ι → K :=
  fun i => ((if i = k then 0 else w i) - chart k x i * w k) / x k

/-- Differentiation in any extension field gives the stated chart differential. -/
theorem derivation_chart {R : Type*} [CommRing R] [Algebra R K] (D : Derivation R K K)
    (k : ι) (x : ι → K) :
    (fun i => D (chart k x i)) = chartTangent k x (fun i => D (x i)) := by
  funext i
  by_cases hx : x k = 0
  · simp [chart, chartTangent, hx]
  by_cases hik : i = k
  · subst i
    simp [chart, chartTangent, D.leibniz_inv]
    ring
  · simp only [chart, chartTangent, hik, ite_false, D.leibniz_div, smul_eq_mul]
    field_simp

/-- The two chart differentials are inverse on the overlap, including in characteristic two. -/
theorem chartTangent_inverse (k : ι) (x w : ι → K) (hx : x k ≠ 0) :
    chartTangent k (chart k x) (chartTangent k x w) = w := by
  funext i
  by_cases hik : i = k
  · subst i
    simp [chartTangent, chart]
    field_simp
  · simp [chartTangent, chart, hik]
    field_simp
    ring

/-- The coordinate change in the proof of Proposition 9.2 has a bijective differential. -/
theorem chartTangent_bijective (k : ι) (x : ι → K) (hx : x k ≠ 0) :
    Function.Bijective (chartTangent k x) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨chartTangent k (chart k x), fun w => chartTangent_inverse k x w hx, ?_⟩
  intro w
  have hchart : chart k x k ≠ 0 := by simp [chart, hx]
  simpa only [chart_involutive k x hx] using chartTangent_inverse k (chart k x) w hchart

end Branch

end BorderVNP
end Computability
end OAI

end
