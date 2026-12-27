-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.TrivSqZeroExt.Basic
import OAI.LinearAlgebra.SpectralBooks.AffinePatch
import OAI.Geometry.HyperbolicGroups.TangentRay
import Mathlib.Tactic

-- OAI/LinearAlgebra/SpectralBooks/BorderCircuit.lean
section

/-!
# Degree-component border circuit size

The circuits are division-free straight-line programs with arbitrary fanout. Their scalar and
variable inputs are free, and each binary addition, subtraction or multiplication costs one.
Only coefficients of the specified total degree enter the affine space of the border model.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic MvPolynomial

variable {F σ ρ : Type*}

section PolynomialEvaluation

variable [CommRing F]

/-- Every formal polynomial occurs at an output register of a finite circuit. -/
theorem exists_registerPolynomial (f : MvPolynomial σ F) :
    ∃ (r : ℕ) (p : Program F σ r) (o : Fin r), registerPolynomial p o = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, Program.nil.step (.constant a), 0, rfl⟩
  | add f g hf hg =>
    obtain ⟨r, p, i, rfl⟩ := hf
    obtain ⟨s, q, j, rfl⟩ := hg
    refine ⟨_, (p.append q).step (.add (Program.oldIndex _ _ i) (Program.newIndex _ _ j)), 0, ?_⟩
    exact congrArg₂ (· + ·) (registerPolynomial_append_old p q i) (registerPolynomial_append_new p q j)
  | mul_X f j hf =>
    obtain ⟨r, p, i, rfl⟩ := hf
    exact ⟨_, (p.step (.input j)).step (.mul i.succ 0), 0, rfl⟩

end PolynomialEvaluation

variable [Field F]

/-- One coordinate for each monomial of total degree exactly `d`. -/
abbrev DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

/-- Coefficients of the degree-`d` homogeneous component in the monomial basis. -/
def degreeCoefficientVector {R : Type*} [CommSemiring R] (d : ℕ) (f : MvPolynomial σ R) :
    DegreeMonomial σ d → R :=
  fun m ↦ f.coeff m.val

@[simp] theorem degreeCoefficientVector_homogeneousComponent (d : ℕ) (f : MvPolynomial σ F) :
    degreeCoefficientVector d (homogeneousComponent d f) = degreeCoefficientVector d f := by
  funext m
  simp [degreeCoefficientVector, coeff_homogeneousComponent, m.property]

/-- Degree-`d` coefficient vectors of outputs with at most `s` arithmetic gates. -/
def circuitCoefficientVectors (F σ : Type*) [Field F] (d s : ℕ) : Set (DegreeMonomial σ d → F) :=
  {v | ∃ (r : ℕ) (p : Program F σ r) (o : Fin r),
    p.cost ≤ s ∧ degreeCoefficientVector d (registerPolynomial p o) = v}

/-- Membership in the Zariski closure of the degree-component circuit outputs over the algebraic
closure. This is the inequality `L̲_F^[d](f) ≤ s` for homogeneous `f`. -/
def DegreeBorderSizeAtMost (d s : ℕ) (f : MvPolynomial σ F) : Prop :=
  degreeCoefficientVector d (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∈
    zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
      (circuitCoefficientVectors (AlgebraicClosure F) σ d s))

theorem DegreeBorderSizeAtMost.mono {d s t : ℕ} {f : MvPolynomial σ F}
    (h : DegreeBorderSizeAtMost d s f) (hst : s ≤ t) : DegreeBorderSizeAtMost d t f := by
  apply zeroLocus_anti_mono (vanishingIdeal_anti_mono ?_) h
  rintro v ⟨r, p, o, hp, hv⟩
  exact ⟨r, p, o, hp.trans hst, hv⟩

theorem exists_degreeBorderSizeAtMost (d : ℕ) (f : MvPolynomial σ F) :
    ∃ s, DegreeBorderSizeAtMost d s f := by
  obtain ⟨r, p, o, hp⟩ := exists_registerPolynomial
    (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)
  refine ⟨p.cost, zeroLocus_vanishingIdeal_le _ ⟨r, p, o, le_rfl, ?_⟩⟩
  rw [hp]

/-- The least size of a circuit in the degree-component border model. -/
def degreeBorderSize (d : ℕ) (f : MvPolynomial σ F) : ℕ := by
  classical exact Nat.find (exists_degreeBorderSizeAtMost d f)

theorem degreeBorderSize_le_iff (d s : ℕ) (f : MvPolynomial σ F) :
    degreeBorderSize d f ≤ s ↔ DegreeBorderSizeAtMost d s f := by
  classical
  exact ⟨fun h ↦ (Nat.find_spec (exists_degreeBorderSizeAtMost d f)).mono h, Nat.find_min' (exists_degreeBorderSizeAtMost d f)⟩

/-- Lower bound with a real threshold, as used for the bound `2^(n^ε)`. -/
def DegreeBorderSizeAtLeast (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) : Prop :=
  b ≤ (degreeBorderSize d f : ℝ)

theorem degreeBorderSizeAtLeast_iff (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) :
    DegreeBorderSizeAtLeast d b f ↔ ∀ s : ℕ, DegreeBorderSizeAtMost d s f → b ≤ (s : ℝ) := by
  constructor
  · intro h s hs
    exact h.trans (by exact_mod_cast (degreeBorderSize_le_iff d s f).mpr hs)
  · intro h
    exact h _ ((degreeBorderSize_le_iff d _ f).mp le_rfl)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BorderCircuitShapes.lean
section

/-!
# Scalar parameters of a circuit shape

Erase the scalar labels of a division-free program. Restoring arbitrary labels gives a polynomial
map from a finite affine space to the space of degree-`d` coefficient vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {σ A B : Type*}

/-- Assign a scalar to an unlabelled gate when it is a scalar input. -/
private def labelGate (a : A) {ρ : Type*} : Gate Unit σ ρ → Gate A σ ρ
  | .constant _ => .constant a
  | .input i => .input i
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

/-- The scalar label of a register is used precisely when the register is a scalar input. -/
def labelProgram : {r : ℕ} → Program Unit σ r → (Fin r → A) → Program A σ r
  | 0, .nil, _ => .nil
  | _ + 1, .step p g, a => (labelProgram p (fun i ↦ a i.succ)).step (labelGate (a 0) g)

private theorem labelProgram_cost {r : ℕ} (p : Program Unit σ r) (a : Fin r → A) :
    (labelProgram p a).cost = p.cost := by
  induction p with
  | nil => rfl
  | step p g ih =>
    cases g <;> simp only [labelProgram, labelGate, Program.cost_step, ih, Gate.cost]

/-- Every labelled program is realized by its unlabelled shape. -/
private theorem exists_labelProgram [Zero A] {r : ℕ} (p : Program A σ r) :
    ∃ (q : Program Unit σ r) (a : Fin r → A), labelProgram q a = p := by
  induction p with
  | nil => exact ⟨.nil, Fin.elim0, rfl⟩
  | step p g ih =>
    obtain ⟨q, a, rfl⟩ := ih
    cases g with
    | constant c => exact ⟨q.step (.constant ()), Fin.cases c a, rfl⟩
    | input i => exact ⟨q.step (.input i), Fin.cases 0 a, rfl⟩
    | add i j => exact ⟨q.step (.add i j), Fin.cases 0 a, rfl⟩
    | sub i j => exact ⟨q.step (.sub i j), Fin.cases 0 a, rfl⟩
    | mul i j => exact ⟨q.step (.mul i j), Fin.cases 0 a, rfl⟩

/-- Mapping all scalar labels in a fixed circuit commutes with computing its formal output. -/
private theorem map_labelProgram_register [CommRing A] [CommRing B] (h : A →+* B)
    {r : ℕ} (q : Program Unit σ r) (a : Fin r → A) (i : Fin r) :
    MvPolynomial.map h (registerPolynomial (labelProgram q a) i) =
      registerPolynomial (labelProgram q (h ∘ a)) i := by
  induction q with
  | nil => exact Fin.elim0 i
  | step p g ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · cases g <;> simp [labelProgram, labelGate, gatePolynomial, ih, Function.comp_def]
    · exact ih (fun j ↦ a j.succ) j

/-- A size-bounded circuit shape with one designated output. The size bound counts binary
operations, so it is independent of scalar labels. -/
structure CircuitShape (σ : Type*) (s : ℕ) where
  registers : ℕ
  program : Program Unit σ registers
  output : Fin registers
  cost_le : program.cost ≤ s

/-- Polynomial map on the scalar labels of the registers of this shape. Coordinates corresponding
to variable inputs and arithmetic gates do not affect the map. -/
def circuitShapeCoordinates (K : Type*) [Field K] {s : ℕ} (d : ℕ) (q : CircuitShape σ s)
    (i : DegreeMonomial σ d) : MvPolynomial (Fin q.registers) K :=
  degreeCoefficientVector d (registerPolynomial (labelProgram q.program X) q.output) i

private theorem aeval_circuitShapeCoordinates {K L : Type*} [Field K] [Field L] [Algebra K L]
    {s : ℕ} (d : ℕ) (q : CircuitShape σ s) (a : Fin q.registers → L)
    (i : DegreeMonomial σ d) :
    aeval a (circuitShapeCoordinates K d q i) =
      degreeCoefficientVector d (registerPolynomial (labelProgram q.program a) q.output) i := by
  let h : MvPolynomial (Fin q.registers) K →+* L := (aeval a).toRingHom
  have hm := map_labelProgram_register h q.program X q.output
  have ha : h ∘ X = a := _root_.funext fun j ↦ aeval_X a j
  rw [ha] at hm
  simpa only [circuitShapeCoordinates, degreeCoefficientVector, coeff_map, h, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    using congrArg (fun f : MvPolynomial σ L ↦ f.coeff i.val) hm

/-- The union of parametrized circuit-shape images is exactly the family of degree-component
outputs, in any extension field. -/
theorem mem_circuitCoefficientVectors_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d s : ℕ} {v : DegreeMonomial σ d → L} :
    v ∈ circuitCoefficientVectors L σ d s ↔
      ∃ (q : CircuitShape σ s) (a : Fin q.registers → L),
        (fun i ↦ aeval a (circuitShapeCoordinates K d q i)) = v := by
  constructor
  · rintro ⟨r, p, o, hp, rfl⟩
    obtain ⟨q, a, rfl⟩ := exists_labelProgram p
    let shape : CircuitShape σ s := ⟨r, q, o, (labelProgram_cost q a) ▸ hp⟩
    exact ⟨shape, a, _root_.funext (aeval_circuitShapeCoordinates (K := K) d shape a)⟩
  · rintro ⟨q, a, rfl⟩
    refine ⟨q.registers, labelProgram q.program a, q.output,
      (labelProgram_cost q.program a).trans_le q.cost_le, ?_⟩
    exact (_root_.funext (aeval_circuitShapeCoordinates (K := K) d q a)).symm

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ParseTable.lean
section

/-! # Integral graded parse tables for homogeneous circuit outputs

Each node of an ordered parse chooses a variable at a leaf or an ordered pair of slots at
a product. Natural index `k` in `parseForm` denotes homogeneous degree `k + 1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial
open scoped Classical

noncomputable section

/-- A leaf weight or a product weight indexed by the parent slot, degree, split, and child slots. -/
abbrev ParseParameter (n : ℕ) (G σ : Type*) := (G × σ) ⊕ (G × Fin (n+1) × Fin (n+1) × G × G)

variable {n : ℕ} {G σ R S : Type*} [Fintype G] [Fintype σ] [CommSemiring R] [CommSemiring S]

/-- The form of degree `k+1` in the designated slot. At degrees up to `n` all degree and split
indices lie in the parameter format without wrapping. -/
def parseForm (x : ParseParameter n G σ → R) : ℕ → G → MvPolynomial σ R
  | 0, g => ∑ i, C (x (.inl (g,i))) * X i
  | k + 1, g => ∑ q : Fin (k+1) × G × G,
      C (x (.inr (g, Fin.ofNat (n+1) k, Fin.ofNat (n+1) q.1.val, q.2.1, q.2.2))) *
        parseForm x q.1.val q.2.1 * parseForm x (k-q.1.val) q.2.2
termination_by k _ => k
decreasing_by all_goals have := q.1.isLt; omega

theorem parseForm_zero (x : ParseParameter n G σ → R) (g : G) :
    parseForm x 0 g = ∑ i, C (x (.inl (g,i))) * X i := by rw [parseForm]

theorem parseForm_succ (x : ParseParameter n G σ → R) (k : ℕ) (g : G) :
    parseForm x (k+1) g = ∑ q : Fin (k+1) × G × G,
      C (x (.inr (g, Fin.ofNat (n+1) k, Fin.ofNat (n+1) q.1.val, q.2.1, q.2.2))) *
        parseForm x q.1.val q.2.1 * parseForm x (k-q.1.val) q.2.2 := by rw [parseForm]

/-- The universal parse polynomial specializes over every coefficient semiring. -/
theorem map_parseForm (f : R →+* S) (x : ParseParameter n G σ → R) (k : ℕ) (g : G) :
    map f (parseForm x k g) = parseForm (f ∘ x) k g := by
  induction k using Nat.strong_induction_on generalizing g with
  | h k ih =>
    cases k with
    | zero => simp only [parseForm_zero, map_sum, map_mul, map_C, map_X, Function.comp_apply]
    | succ k =>
      rw [parseForm_succ, parseForm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [map_mul, map_C, Function.comp_apply, ih _ q.1.isLt,
        ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _))]

/-- The integral coordinate map in the full space of homogeneous degree-`n` coefficients. -/
def parseCoordinates (n : ℕ) (g : G) (m : DegreeMonomial σ n) :
    MvPolynomial (ParseParameter n G σ) ℤ :=
  (parseForm (X : ParseParameter n G σ → MvPolynomial _ ℤ) (n - 1) g).coeff m.val

theorem eval₂_parseCoordinates {R : Type*} [CommRing R] (g : G) (m : DegreeMonomial σ n)
    (x : ParseParameter n G σ → R) :
    eval₂ (Int.castRingHom R) x (parseCoordinates n g m) = (parseForm x (n - 1) g).coeff m.val := by
  let f := eval₂Hom (Int.castRingHom R) x
  have hx : f ∘ (X : ParseParameter n G σ → MvPolynomial _ ℤ) = x := by
    funext j
    exact eval₂_X _ _ j
  have h := map_parseForm f (X : ParseParameter n G σ → MvPolynomial _ ℤ) (n - 1) g
  rw [hx] at h
  exact (coeff_map f _ _).symm.trans (congrArg (fun p : MvPolynomial σ R ↦ p.coeff m.val) h)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DivisionModel.lean
section

/-! # Straight-line programs with division

A program computes rational functions in independent matrix entries. A division gate is
valid exactly when its divisor is a nonzero rational function. Thus formal correctness
is meaningful over both finite and infinite fields.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators

/-- Straight-line programs over the field of rational functions in the inputs. -/
inductive RationalProgram (F I : Type*) : ℕ → Type _ where
  | nil : RationalProgram F I 0
  | step {r : ℕ} (p : RationalProgram F I r) (g : Gate F I (Fin r)) :
      RationalProgram F I (r + 1)
  | quot {r : ℕ} (p : RationalProgram F I r) (i j : Fin r) : RationalProgram F I (r + 1)

namespace RationalProgram

variable {F I R : Type*} {r : ℕ}

/-- Total number of scalar arithmetic operations. -/
def cost : {r : ℕ} → RationalProgram F I r → ℕ
  | _, .nil => 0
  | _, .step p g => p.cost + g.cost
  | _, .quot p _ _ => p.cost + 1

/-- Number of multiplications and divisions. -/
def productQuotientCount : {r : ℕ} → RationalProgram F I r → ℕ
  | _, .nil => 0
  | _, .step p (.mul _ _) => p.productQuotientCount + 1
  | _, .step p _ => p.productQuotientCount
  | _, .quot p _ _ => p.productQuotientCount + 1

theorem productQuotientCount_le_cost (p : RationalProgram F I r) :
    p.productQuotientCount ≤ p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => cases g <;> simp [productQuotientCount, cost, Gate.cost] <;> omega
  | quot p i j ih => exact Nat.succ_le_succ ih

/-- Regard a division-free program as a rational program with the same registers. -/
def ofDivisionFree : {r : ℕ} → Program F I r → RationalProgram F I r
  | _, .nil => .nil
  | _, .step p g => .step (ofDivisionFree p) g

@[simp] theorem cost_ofDivisionFree (p : Program F I r) : (ofDivisionFree p).cost = p.cost := by
  induction p <;> simp_all [ofDivisionFree, cost, Program.cost]

noncomputable section

variable [Field F]

/-- Interpret the ordinary gates in the rational function field. -/
def gateValue (g : Gate F I R) (v : R → FractionRing (MvPolynomial I F)) :
    FractionRing (MvPolynomial I F) :=
  g.casesOn (fun c => algebraMap _ _ (C c : MvPolynomial I F)) (fun i => algebraMap _ _ (X i : MvPolynomial I F))
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- The rational function recorded at a register. Register zero holds the latest gate. -/
def value : {r : ℕ} → RationalProgram F I r → Fin r → FractionRing (MvPolynomial I F)
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gateValue g p.value) p.value
  | _, .quot p i j => Fin.cases (p.value i / p.value j) p.value

/-- Every denominator occurring during the computation is generically nonzero. -/
def Valid : {r : ℕ} → RationalProgram F I r → Prop
  | _, .nil => True
  | _, .step p _ => p.Valid
  | _, .quot p _ j => p.Valid ∧ p.value j ≠ 0

@[simp] theorem valid_ofDivisionFree (p : Program F I r) : (ofDivisionFree p).Valid := by
  induction p <;> simp_all [ofDivisionFree, Valid]

@[simp] theorem value_ofDivisionFree (p : Program F I r) (i : Fin r) :
    (ofDivisionFree p).value i = algebraMap _ _ (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ ih i
    cases g <;> simp [ofDivisionFree, value, gateValue, gatePolynomial, ih]

end
end RationalProgram

/-- A rectangular matrix multiplication algorithm with division gates. -/
structure RationalMatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : RationalProgram F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

namespace RationalMatrixAlgorithm

variable {F : Type*} {a b c : ℕ}

def cost (P : RationalMatrixAlgorithm F a b c) : ℕ := P.program.cost

/-- Embed a division-free matrix multiplication algorithm in the division model. -/
def ofDivisionFree (P : MatrixAlgorithm F a b c) : RationalMatrixAlgorithm F a b c :=
  ⟨P.registers, RationalProgram.ofDivisionFree P.program, P.output⟩

@[simp] theorem cost_ofDivisionFree (P : MatrixAlgorithm F a b c) :
    (ofDivisionFree P).cost = P.cost := RationalProgram.cost_ofDivisionFree P.program

variable [Field F]

/-- Validity of the divisions and the formal identities for all output coordinates. -/
def Correct (P : RationalMatrixAlgorithm F a b c) : Prop :=
  P.program.Valid ∧ ∀ i k, P.program.value (P.output i k) = algebraMap _ _
    (∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k)) : MvPolynomial (MatrixInput a b c) F)

theorem correct_ofDivisionFree {P : MatrixAlgorithm F a b c} (h : FormalCorrect P) :
    (ofDivisionFree P).Correct :=
  ⟨RationalProgram.valid_ofDivisionFree _, fun i k =>
    (RationalProgram.value_ofDivisionFree _ _).trans (congrArg _ (h i k))⟩

/-- Entrywise matrix multiplication supplies a correct division-model algorithm at cubic cost. -/
theorem exists_correct_cost_eq_naive (F : Type*) [Field F] (a b c : ℕ) :
    ∃ P : RationalMatrixAlgorithm F a b c, P.Correct ∧ P.cost = 2 * a * b * c :=
  ⟨_, correct_ofDivisionFree (formalCorrect_naiveAlgorithm F a b c), by simp⟩

end RationalMatrixAlgorithm

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/RationalDerivative.lean
section

/-! # Formal partial derivatives at the generic input

The dual-number substitution sending a polynomial to its value and one formal
partial derivative extends to the rational function field. Every nonzero
polynomial has invertible constant component there. This lets us extract the two
cross products of a quotient gate simultaneously for all input coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open MvPolynomial
open scoped nonZeroDivisors BigOperators

variable {F I A B : Type*} [Field F]

private abbrev K (F I : Type*) [Field F] := FractionRing (MvPolynomial I F)

private def polynomialPerturb (i : I) :
    MvPolynomial I F →+* TrivSqZeroExt (K F I) (K F I) where
  toFun p := (algebraMap _ _ p, algebraMap _ _ (pderiv i p))
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by simp)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' p q := by
    apply Prod.ext (map_add _ _ _)
    change algebraMap _ _ (pderiv i (p + q)) = algebraMap _ _ (pderiv i p) + algebraMap _ _ (pderiv i q)
    simp
  map_mul' p q := by
    apply Prod.ext (map_mul _ _ _)
    change algebraMap _ _ (pderiv i (p * q)) =
      algebraMap _ _ p * algebraMap _ _ (pderiv i q) +
        algebraMap _ _ (pderiv i p) * algebraMap _ _ q
    simp only [pderiv_mul, map_add, map_mul]
    ring

private theorem polynomialPerturb_isUnit (i : I) (p : (MvPolynomial I F)⁰) :
    IsUnit (polynomialPerturb i p : TrivSqZeroExt (K F I) (K F I)) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (algebraMap _ (K F I) (p : MvPolynomial I F))
  exact IsLocalization.map_units (K F I) p

private def rationalPerturb (i : I) : K F I →+* TrivSqZeroExt (K F I) (K F I) :=
  IsLocalization.lift (polynomialPerturb_isUnit i)

private theorem rationalPerturb_polynomial (i : I) (p : MvPolynomial I F) :
    rationalPerturb i (algebraMap _ _ p) = polynomialPerturb i p :=
  IsLocalization.lift_eq _ _

private theorem rationalPerturb_fst (i : I) (p : K F I) : (rationalPerturb i p).fst = p := by
  let proj := (TrivSqZeroExt.fstHom (K F I) (K F I) (K F I)).toRingHom
  have h : proj.comp (rationalPerturb i) = RingHom.id (K F I) := by
    apply IsFractionRing.ringHom_ext (A := MvPolynomial I F)
    intro q
    change (rationalPerturb i (algebraMap _ _ q)).fst = _
    rw [rationalPerturb_polynomial]
    rfl
  exact DFunLike.congr_fun h p

/-- Formal partial differentiation on the rational function field in the input entries. -/
def ratPartial (i : I) (p : FractionRing (MvPolynomial I F)) : FractionRing (MvPolynomial I F) :=
  (rationalPerturb i p).snd

@[simp] theorem ratPartial_polynomial (i : I) (p : MvPolynomial I F) :
    ratPartial i (algebraMap _ (K F I) p) = algebraMap _ _ (pderiv i p) := by
  rw [ratPartial, rationalPerturb_polynomial]
  rfl

@[simp] theorem ratPartial_zero (i : I) : ratPartial i (0 : K F I) = 0 := by
  simp [ratPartial]

@[simp] theorem ratPartial_one (i : I) : ratPartial i (1 : K F I) = 0 := by
  simp [ratPartial]

@[simp] theorem ratPartial_add (i : I) (p q : K F I) :
    ratPartial i (p + q) = ratPartial i p + ratPartial i q :=
  congrArg TrivSqZeroExt.snd ((rationalPerturb i).map_add p q)

@[simp] theorem ratPartial_sub (i : I) (p q : K F I) :
    ratPartial i (p - q) = ratPartial i p - ratPartial i q := by
  unfold ratPartial
  rw [RingHom.map_sub, TrivSqZeroExt.snd_sub]

@[simp] theorem ratPartial_mul (i : I) (p q : K F I) :
    ratPartial i (p * q) = ratPartial i p * q + p * ratPartial i q := by
  simp only [ratPartial, map_mul, TrivSqZeroExt.snd_mul, rationalPerturb_fst]
  change p * _ + _ * q = _
  exact add_comm _ _

/-- The formal mixed derivative with respect to one left and one right entry. -/
def ratMixed (p : FractionRing (MvPolynomial (A ⊕ B) F)) (x : A) (y : B) :=
  ratPartial (.inr y) (ratPartial (.inl x) p)

@[simp] theorem ratMixed_C (c : F) (x : A) (y : B) :
    ratMixed (algebraMap (MvPolynomial (A ⊕ B) F) (K F (A ⊕ B)) (C c)) x y = 0 := by
  simp [ratMixed]

@[simp] theorem ratMixed_X (s : A ⊕ B) (x : A) (y : B) :
    ratMixed (algebraMap _ (K F (A ⊕ B)) (X s : MvPolynomial (A ⊕ B) F)) x y = 0 := by
  by_cases h : s = Sum.inl x
  · subst s
    simp [ratMixed]
  · rw [ratMixed, ratPartial_polynomial, ratPartial_polynomial, pderiv_X_of_ne h]
    simp

@[simp] theorem ratMixed_add (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p + q) x y = ratMixed p x y + ratMixed q x y := by simp [ratMixed]

@[simp] theorem ratMixed_sub (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p - q) x y = ratMixed p x y - ratMixed q x y := by simp [ratMixed]

theorem ratMixed_mul (p q : K F (A ⊕ B)) (x : A) (y : B) :
    ratMixed (p * q) x y = q * ratMixed p x y + p * ratMixed q x y +
      ratPartial (.inl x) p * ratPartial (.inr y) q +
      ratPartial (.inl x) q * ratPartial (.inr y) p := by
  simp only [ratMixed, ratPartial_mul, ratPartial_add]
  ring

theorem ratMixed_matrixEntry {a b c : ℕ} (i : Fin a) (k : Fin c)
    (x : Fin a × Fin b) (y : Fin b × Fin c) :
    ratMixed (∑ j : Fin b, algebraMap _ _ (X (.inl (i,j)) : MvPolynomial (Arithmetic.MatrixInput a b c) F) *
      algebraMap _ _ (X (.inr (j,k)) : MvPolynomial (Arithmetic.MatrixInput a b c) F)) x y =
        matrixTensor (K F (Arithmetic.MatrixInput a b c)) b c a x y (k,i) := by
  classical
  simp_rw [← map_mul]
  rw [← map_sum, ratMixed, ratPartial_polynomial, ratPartial_polynomial]
  rcases x with ⟨u, v⟩
  rcases y with ⟨w, z⟩
  simp [pderiv_X, Pi.single_apply, apply_ite, Foundation.Tensor.matrixCoefficients, Prod.ext_iff,
    ite_and, eq_comm]
  split_ifs <;> simp_all

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/QuotientCircuit.lean
section

/-! # Tensor rank from straight-line circuits with division

Formal mixed partial derivatives of all registers lie in one shared span of products
of first derivatives. For a quotient register `h = p / q`, we differentiate `h * q = p`.
Since the divisor is nonzero as a rational function, we can solve for the mixed partial
of `h` over the fraction field, adding two products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {K A B : Type*} [Field K]

/-- All coefficients of a mixed derivative are obtained by recombining a common
family of products indexed by the nonlinear gates seen so far. -/
private def HasExpansion {n : ℕ} (u : Fin n → A → K) (v : Fin n → B → K)
    (H : A → B → K) : Prop :=
  ∃ c : Fin n → K, ∀ x y, H x y = ∑ t, u t x * v t y * c t

private theorem hasExpansion_zero {n : ℕ} (u : Fin n → A → K) (v : Fin n → B → K) :
    HasExpansion u v 0 :=
  ⟨0, by simp⟩

private theorem hasExpansion_add {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G) :
    HasExpansion u v (H + G) := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  exact ⟨c + d, by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib, hc, hd]⟩

private theorem hasExpansion_sub {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G) :
    HasExpansion u v (H - G) := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  exact ⟨c - d, by simp [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hc, hd]⟩

private theorem hasExpansion_insert {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H : A → B → K} (hH : HasExpansion u v H) (a : A → K) (b : B → K) :
    HasExpansion (Fin.cons a u) (Fin.cons b v) H := by
  obtain ⟨c, hc⟩ := hH
  exact ⟨Fin.cons 0 c, by simp [Fin.sum_univ_succ, hc]⟩

private theorem hasExpansion_twoProducts {n : ℕ} {u : Fin n → A → K} {v : Fin n → B → K}
    {H G T : A → B → K} (hH : HasExpansion u v H) (hG : HasExpansion u v G)
    (a a' : A → K) (b b' : B → K) (s t w : K)
    (h : ∀ x y, T x y = s * H x y + t * G x y + w * (a x * b y + a' x * b' y)) :
    HasExpansion (Fin.cons a (Fin.cons a' u)) (Fin.cons b (Fin.cons b' v)) T := by
  obtain ⟨c, hc⟩ := hH
  obtain ⟨d, hd⟩ := hG
  refine ⟨Fin.cons w (Fin.cons w (fun j => s * c j + t * d j)), fun x y => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h, hc, hd, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

variable {F : Type*} [Field F]

private abbrev RatInputs (F A B : Type*) [Field F] := FractionRing (MvPolynomial (A ⊕ B) F)

private def leftDerivative (p : RatInputs F A B) (x : A) := ratPartial (.inl x) p

private def rightDerivative (p : RatInputs F A B) (y : B) := ratPartial (.inr y) p

private theorem expansion_mul {n : ℕ} {u : Fin n → A → RatInputs F A B}
    {v : Fin n → B → RatInputs F A B} {p q : RatInputs F A B}
    (hp : HasExpansion u v (ratMixed p)) (hq : HasExpansion u v (ratMixed q)) :
    HasExpansion (Fin.cons (leftDerivative p) (Fin.cons (leftDerivative q) u))
      (Fin.cons (rightDerivative q) (Fin.cons (rightDerivative p) v)) (ratMixed (p * q)) := by
  apply hasExpansion_twoProducts hp hq _ _ _ _ q p 1
  intro x y
  rw [ratMixed_mul]
  simp only [leftDerivative, rightDerivative, one_mul]
  abel

private theorem expansion_quot {n : ℕ} {u : Fin n → A → RatInputs F A B}
    {v : Fin n → B → RatInputs F A B} {p q : RatInputs F A B}
    (hp : HasExpansion u v (ratMixed p)) (hq : HasExpansion u v (ratMixed q)) (hne : q ≠ 0) :
    HasExpansion (Fin.cons (leftDerivative (p / q)) (Fin.cons (leftDerivative q) u))
      (Fin.cons (rightDerivative q) (Fin.cons (rightDerivative (p / q)) v)) (ratMixed (p / q)) := by
  apply hasExpansion_twoProducts hp hq _ _ _ _ q⁻¹ (-(q⁻¹ * (p / q))) (-q⁻¹)
  intro x y
  have h := ratMixed_mul (p / q) q x y
  rw [div_mul_cancel₀ _ hne] at h
  rw [h]
  simp only [leftDerivative, rightDerivative]
  field_simp
  ring

private theorem rationalRegisterProducts {r : ℕ} (p : RationalProgram F (A ⊕ B) r)
    (h : p.Valid) :
    ∃ (u : Fin (2 * p.productQuotientCount) → A → RatInputs F A B)
      (v : Fin (2 * p.productQuotientCount) → B → RatInputs F A B),
      ∀ i, HasExpansion u v (ratMixed (p.value i)) := by
  induction p with
  | nil => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
  | step p g ih =>
    obtain ⟨u, v, huv⟩ := ih h
    cases g with
    | constant z =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_zero u v
    | input i =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_zero u v
    | add i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_add (huv i) (huv j)
    | sub i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨u, v, Fin.cases ?_ huv⟩
      simpa [HasExpansion, RationalProgram.value, RationalProgram.gateValue] using hasExpansion_sub (huv i) (huv j)
    | mul i j =>
      simp only [RationalProgram.productQuotientCount]
      refine ⟨_, _, Fin.cases (expansion_mul (huv i) (huv j)) (fun k => ?_)⟩
      exact hasExpansion_insert (hasExpansion_insert (huv k) _ _) _ _
  | quot p i j ih =>
    obtain ⟨u, v, huv⟩ := ih h.1
    simp only [RationalProgram.productQuotientCount]
    refine ⟨_, _, Fin.cases (expansion_quot (huv i) (huv j) h.2) (fun k => ?_)⟩
    exact hasExpansion_insert (hasExpansion_insert (huv k) _ _) _ _

/-- The generic-input rank is at most twice the total number of products and
quotients in a correct straight-line algorithm over any ground field. -/
theorem matrixTensor_rank_le_twice_productQuotientCount {a b c : ℕ}
    {P : RationalMatrixAlgorithm F a b c} (h : P.Correct) :
    tensorRank (matrixTensor (FractionRing (MvPolynomial (MatrixInput a b c) F)) b c a) ≤
      2 * P.program.productQuotientCount := by
  classical
  obtain ⟨u, v, huv⟩ := rationalRegisterProducts P.program h.1
  choose w hw using huv
  apply tensorRank_le_of_rankAtMost
  refine ⟨u, v, fun t z => w (P.output z.2 z.1) t, ?_⟩
  funext x y z
  have hout := hw (P.output z.2 z.1) x y
  rw [h.2, map_sum] at hout
  simp only [map_mul, ratMixed_matrixEntry] at hout
  exact hout

/-- A total arithmetic operation bound also controls the generic-input tensor rank. -/
theorem matrixTensor_rank_le_twice_rationalCost {a b c : ℕ} {P : RationalMatrixAlgorithm F a b c}
    (h : P.Correct) :
    tensorRank (matrixTensor (FractionRing (MvPolynomial (MatrixInput a b c) F)) b c a) ≤
      2 * P.cost :=
  (matrixTensor_rank_le_twice_productQuotientCount h).trans
    (Nat.mul_le_mul_left 2 (P.program.productQuotientCount_le_cost))

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CircuitRankSpecialization.lean
section

/-! # Specializing a rational matrix multiplication circuit

The decomposition extracted at the generic input satisfies the matrix tensor's
coefficient equations. These equations have a solution of the same length over
the algebraic closure of the ground field, including when that field is finite.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

private theorem matrixTensor_map (F L : Type*) [Field F] [Field L] [Algebra F L]
    (a b c : ℕ) :
    (fun x y z => algebraMap F L (matrixTensor F a b c x y z)) = matrixTensor L a b c := by
  funext x y z
  simp [matrixTensor, Tensor.matrixCoefficients, apply_ite]

/-- The matrix tensor over the algebraic closure has rank at most its rank
over the rational function field of the input coordinates. -/
theorem matrix_tensorRank_algebraicClosure_le_fractionRing (F I : Type*) [Field F]
    (a b c : ℕ) :
    tensorRank (matrixTensor (AlgebraicClosure F) a b c) ≤
      tensorRank (matrixTensor (FractionRing (MvPolynomial I F)) a b c) := by
  let K := FractionRing (MvPolynomial I F)
  let : Algebra F K := ((algebraMap (MvPolynomial I F) K).comp MvPolynomial.C).toAlgebra
  have h : Tensor.RankAtMost (fun x y z => algebraMap F K (matrixTensor F a b c x y z))
      (tensorRank (matrixTensor K a b c)) := by
    rw [matrixTensor_map]
    exact rankAtMost_tensorRank _
  apply tensorRank_le_of_rankAtMost
  rw [← matrixTensor_map F (AlgebraicClosure F)]
  exact rankAtMost_of_extension_to_algClosed (AlgebraicClosure F) h

variable {F : Type*} [Field F] {a b c : ℕ} {P : RationalMatrixAlgorithm F a b c}

/-- Each product or quotient contributes at most two simple tensors after
specializing the generic-input decomposition to the algebraic closure. -/
theorem algebraicClosure_rank_le_twice_productQuotientCount (h : P.Correct) :
    tensorRank (matrixTensor (AlgebraicClosure F) b c a) ≤
      2 * P.program.productQuotientCount :=
  (matrix_tensorRank_algebraicClosure_le_fractionRing F (Arithmetic.MatrixInput a b c) b c a).trans
    (matrixTensor_rank_le_twice_productQuotientCount h)

/-- Ordinary rank over the algebraic closure is bounded by twice the formal
arithmetic cost, with division allowed. -/
theorem algebraicClosure_rank_le_twice_cost (h : P.Correct) :
    tensorRank (matrixTensor (AlgebraicClosure F) b c a) ≤ 2 * P.cost :=
  (algebraicClosure_rank_le_twice_productQuotientCount h).trans
    (Nat.mul_le_mul_left 2 P.program.productQuotientCount_le_cost)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Sector.lean
section

/-!
# Affine segments in a sector

For two constant-speed paths with exactly linear separation from one another,
interpolate between their equal-radius points as in the sector construction in
`curvature.tex`. Busemann convexity forces all parameter segments of this map
to be constant-speed geodesics. The radius domain may be a bounded interval
or the whole nonnegative half-line.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- Metric characterization of the point at parameter `t` on a segment. -/
def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b

/-- Busemann convexity in its metric-fraction form. -/
def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'

/-- Choose a metric segment in the geodesic space. -/
noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose

theorem sectorSegment_fraction (g : IsGeodesic X) (a b : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    SectorFraction a b (sectorSegment g a b t) t := by
  have h : IsSegment (sectorSegment g a b) a b := (g a b).choose_spec
  constructor
  · calc
      dist a _ = dist (sectorSegment g a b 0) (sectorSegment g a b t) := by rw [h.1]
      _ = _ := by simpa [abs_of_nonneg ht.1] using h.2.2 0 (by norm_num) t ht
  · calc
      dist _ b = dist (sectorSegment g a b t) (sectorSegment g a b 1) := by rw [h.2.1]
      _ = _ := by simpa [abs_of_nonpos (sub_nonpos.mpr ht.2)] using h.2.2 t ht 1 (by norm_num)

theorem SectorBusemann.fraction_unique (hB : SectorBusemann X) {a b z w : X} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hz : SectorFraction a b z t) (hw : SectorFraction a b w t) :
    z = w := by
  exact dist_le_zero.mp (by simpa using hB a b a b z w t ht hz hw)

/-- Parameter domain of the sector with allowable radii `D`. -/
def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}

private theorem sectorRatio_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v / (u+v) ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · simp [← h]
  exact ⟨div_nonneg hv h.le, (div_le_one h).mpr (by linarith)⟩

/-- The manuscript's sector map. At the origin the parameter `0/0` is zero. -/
noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))

/-- Distances to the two boundary rays at the radius of a sector point. -/
theorem sectorMap_boundary_dist (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c : ℝ}
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r) {p : ℝ × ℝ} (hp : p ∈ sectorDomain D) :
    dist (a (p.1+p.2)) (sectorMap g a b p) = c*p.2 ∧
    dist (sectorMap g a b p) (b (p.1+p.2)) = c*p.1 := by
  obtain ⟨hu, hv, hD⟩ := hp
  obtain ⟨ha, hb⟩ := sectorSegment_fraction g (a (p.1+p.2)) (b (p.1+p.2))
    (sectorRatio_mem hu hv)
  change dist _ (sectorMap g a b p) = _ at ha
  change dist (sectorMap g a b p) _ = _ at hb
  rw [hsep _ hD] at ha hb
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · have hu0 : p.1 = 0 := by linarith
    have hv0 : p.2 = 0 := by linarith
    simpa [hu0, hv0] using And.intro ha hb
  · constructor
    · rw [ha]
      field_simp
    · rw [hb]
      field_simp
      ring

/-- Constant-speed paths parametrized by radius take affine parameters to metric fractions. -/
private theorem radial_fraction {a : ℝ → X} {D : Set ℝ} {A : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    {r s t : ℝ} (hr : r ∈ D) (hs : s ∈ D) (ht : t ∈ Icc 0 1)
    (hi : (1-t)*r+t*s ∈ D) :
    SectorFraction (a r) (a s) (a ((1-t)*r+t*s)) t := by
  constructor
  · rw [ha _ hr _ hi, ha _ hr _ hs, show r-((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [ha _ hi _ hs, ha _ hr _ hs, show (1-t)*r+t*s-s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring

/-- The sector map intertwines affine interpolation with geodesic interpolation. -/
theorem sectorMap_affine (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {D : Set ℝ} (hD : Convex ℝ D) {A B c : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ D, ∀ s ∈ D, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain D) (hq : q ∈ sectorDomain D)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    sectorMap g a b ((1-t) • p + t • q) =
      sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t := by
  let k := (1-t) • p + t • q
  let w := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  have hw : SectorFraction (sectorMap g a b p) (sectorMap g a b q) w t :=
    sectorSegment_fraction g _ _ ht
  have hk₁ : k.1 = (1-t)*p.1+t*q.1 := rfl
  have hk₂ : k.2 = (1-t)*p.2+t*q.2 := rfl
  have hr : k.1+k.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [hk₁, hk₂]; ring
  have ht' := sub_nonneg.mpr ht.2
  have hsum : (1-t)*(p.1+p.2)+t*(q.1+q.2) ∈ D :=
    hD hp.2.2 hq.2.2 ht' ht.1 (by ring)
  have hk : k ∈ sectorDomain D := ⟨add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht.1 hq.1),
    add_nonneg (mul_nonneg ht' hp.2.1) (mul_nonneg ht.1 hq.2.1), hr ▸ hsum⟩
  have hp' := sectorMap_boundary_dist g hsep hp
  have hq' := sectorMap_boundary_dist g hsep hq
  have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
  have hright := hB _ _ _ _ _ _ t ht hw (radial_fraction hb hp.2.2 hq.2.2 ht hsum)
  rw [←hr, hp'.1, hq'.1] at hleft
  rw [←hr, hp'.2, hq'.2] at hright
  rw [show (1-t)*(c*p.2)+t*(c*q.2) = c*k.2 by rw [hk₂]; ring] at hleft
  rw [show (1-t)*(c*p.1)+t*(c*q.1) = c*k.1 by rw [hk₁]; ring] at hright
  have htr := dist_triangle (a (k.1+k.2)) w (b (k.1+k.2))
  rw [hsep _ hk.2.2] at htr
  have hval := sectorMap_boundary_dist g hsep hk
  have hfra := sectorSegment_fraction g (a (k.1+k.2)) (b (k.1+k.2)) (sectorRatio_mem hk.1 hk.2.1)
  apply hB.fraction_unique (sectorRatio_mem hk.1 hk.2.1) hfra
  constructor
  · rw [←hfra.1]
    change dist _ w = dist _ (sectorMap g a b k)
    rw [hval.1]
    linarith only [hleft, hright, htr]
  · rw [←hfra.2]
    change dist w _ = dist (sectorMap g a b k) _
    rw [hval.2]
    linarith only [hleft, hright, htr]

/-- Restrictions of the sector map to the two coordinate axes. -/
theorem sectorMap_axes (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c r : ℝ}
    (hsep : ∀ s ∈ D, dist (a s) (b s) = c*s) (hr : 0 ≤ r) (hrD : r ∈ D) :
    sectorMap g a b (r,0) = a r ∧ sectorMap g a b (0,r) = b r := by
  have h₁ := (sectorMap_boundary_dist g hsep (p := (r,0)) ⟨hr, le_rfl, by simpa⟩).1
  have h₂ := (sectorMap_boundary_dist g hsep (p := (0,r)) ⟨le_rfl, hr, by simpa⟩).2
  constructor
  · exact (dist_eq_zero.mp (by simpa using h₁)).symm
  · exact dist_eq_zero.mp (by simpa using h₂)

end SpectralBooks
end LinearAlgebra
end OAI

end
