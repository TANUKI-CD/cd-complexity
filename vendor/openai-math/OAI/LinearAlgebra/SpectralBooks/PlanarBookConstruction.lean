-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.RecursiveBlockPrograms
import Mathlib.Algebra.MvPolynomial.Monad
import OAI.LinearAlgebra.SpectralBooks.AffinePatch
import OAI.LinearAlgebra.SpectralBooks.NonTreePlane
import OAI.LinearAlgebra.SpectralBooks.Sector
import Mathlib
import OAI.Computability.QuantumFactoring.BooleanNetwork
import OAI.Computability.QuantumFactoring.WordResize
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.GridPlacementSum

-- OAI/LinearAlgebra/SpectralBooks/FormalPadding.lean
section

/-! # Zero padding preserves formal matrix identities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
noncomputable section

variable {F I J : Type*} [Field F]

/-- Replacing each circuit input by a variable or a scalar realizes the
corresponding substitution on its formal output polynomial. -/
theorem registerPolynomial_mapSource (f : I → J ⊕ F) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapSource f) i =
      aeval (fun j => Sum.elim X C (f j) : I → MvPolynomial J F) (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g with
    | input j =>
      cases h : f j <;> simp [Program.mapSource, Gate.mapSource, gatePolynomial, h]
    | constant z => simp [Program.mapSource, Gate.mapSource, gatePolynomial]
    | add a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | sub a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | mul a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]

theorem FormalCorrect.pad {a b c A B C : ℕ} {P : MatrixAlgorithm F A B C}
    (hP : FormalCorrect P) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    FormalCorrect (P.pad ha hb hc) := by
  intro i k
  change registerPolynomial (P.program.mapSource _) (P.output (i.castLE ha) (k.castLE hc)) = _
  rw [registerPolynomial_mapSource, hP, map_sum]
  simp only [map_mul, aeval_X]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hb) (fun a b hab => Fin.ext (congrArg (fun v : Fin B => v.val) hab))
    _ _ ?_ ?_
  · intro j hj
    have hlarge : ¬ j.val < b := fun hsmall => hj ⟨⟨j.val, hsmall⟩, Fin.ext rfl⟩
    simp [padSource, hlarge, i.isLt]
  · intro j
    simp [padSource, i.isLt, j.isLt, k.isLt]

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FormalSubstitute.lean
section

/-! # Formal polynomial semantics of program substitution -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

variable {F I J : Type*} [Field F]

private theorem registerPolynomial_substitute_all {r s : ℕ} (p : Program F I r)
    (q : Program F J s) (inputs : J → Fin r) :
    (∀ i, registerPolynomial (p.substitute q inputs).program
      ((p.substitute q inputs).oldOutput i) = registerPolynomial p i) ∧
    (∀ i, registerPolynomial (p.substitute q inputs).program
      ((p.substitute q inputs).output i) =
      bind₁ (fun j => registerPolynomial p (inputs j)) (registerPolynomial q i)) := by
  induction q with
  | nil => exact ⟨fun _ => rfl, fun i => i.elim0⟩
  | step q g ih =>
    obtain ⟨hold, hnew⟩ := ih
    constructor
    · intro i
      cases g <;> exact hold i
    · intro i
      cases g <;> refine Fin.cases ?_ (fun j => hnew j) i <;> simp [gatePolynomial]
      case constant => rfl
      case input j => exact hold (inputs j)
      case add j k => exact congrArg₂ (· + ·) (hnew j) (hnew k)
      case sub j k => exact congrArg₂ (· - ·) (hnew j) (hnew k)
      case mul j k => exact congrArg₂ (· * ·) (hnew j) (hnew k)

/-- Substitution into a program acts on its register polynomials by polynomial substitution. -/
theorem registerPolynomial_substitute {r s : ℕ} (p : Program F I r)
    (q : Program F J s) (inputs : J → Fin r) (j : Fin s) :
    registerPolynomial (p.substitute q inputs).program ((p.substitute q inputs).output j) =
      bind₁ (fun i => registerPolynomial p (inputs i)) (registerPolynomial q j) :=
  (registerPolynomial_substitute_all p q inputs).2 j

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FormalLinearExpr.lean
section

/-! # Formal polynomials computed by families of linear expressions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped BigOperators

noncomputable section

variable {F I O : Type*} [Field F]

private theorem expressionPolynomial_linear_sumFin (n : ℕ) (f : Fin n → Expression F I) :
    expressionPolynomial (LinearExpression.sumFin n f) = ∑ i, expressionPolynomial (f i) := by
  induction n with
  | zero => simp [LinearExpression.sumFin, expressionPolynomial]
  | succ n ih => simp [LinearExpression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

/-- A linear expression compiles to its coefficient-weighted sum of input variables. -/
theorem expressionPolynomial_linear {Term : Type*} [Fintype Term]
    (a : Term → F) (wire : Term → I) :
    expressionPolynomial (LinearExpression.linear a wire) = ∑ i, C (a i) * X (wire i) := by
  rw [LinearExpression.linear, expressionPolynomial_linear_sumFin]
  exact (Fintype.equivFin Term).symm.sum_comp (fun i => C (a i) * X (wire i))

/-- The output polynomial of a compiled family is the polynomial of the selected expression. -/
theorem registerPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    registerPolynomial (Family.expressions e).program ((Family.expressions e).output o) =
      expressionPolynomial (e o) :=
  registerPolynomial_compileFamily e o

/-- Each output may sum over its own finite set of input terms. -/
theorem registerPolynomial_expressions_linear [Fintype O] {Term : O → Type*}
    [∀ o, Fintype (Term o)] (a : (o : O) → Term o → F) (wire : (o : O) → Term o → I) (o : O) :
    let p := Family.expressions (fun j => LinearExpression.linear (a j) (wire j))
    registerPolynomial p.program (p.output o) = ∑ i, C (a o i) * X (wire o i) :=
  (registerPolynomial_expressions _ o).trans (expressionPolynomial_linear _ _)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FormalBlockFamily.lean
section

/-! # Polynomial output of recursive block program families -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
noncomputable section

variable {F I J O : Type*} [Field F]

/-- The formal polynomial at a designated output of a circuit family. -/
def familyPolynomial (p : Family F I O) (o : O) : MvPolynomial I F :=
  registerPolynomial p.program (p.output o)

/-- Composition of circuit families substitutes the inner output polynomials. -/
theorem familyPolynomial_compose (p : Family F I J) (q : Family F J O) (o : O) :
    familyPolynomial (p.compose q) o =
      bind₁ (familyPolynomial p) (familyPolynomial q o) :=
  registerPolynomial_substitute p.program q.program p.output (q.output o)

theorem registerPolynomial_mapInput (f : I → J) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapInput f) i = rename f (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g <;> simp [Program.mapInput, Gate.mapInput, gatePolynomial, ih]

private theorem familyPolynomial_parallel (r : ℕ) (p : Fin r → Family F I O)
    (o : Fin r × O) :
    familyPolynomial (Family.parallel r p) o = familyPolynomial (p o.1) o.2 := by
  induction r with
  | zero => exact o.1.elim0
  | succ r ih =>
    rcases o with ⟨i, o⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact registerPolynomial_append_old _ _ _
    · exact (registerPolynomial_append_new _ _ _).trans (ih _ (j, o))

/-- A copy of a circuit renames each variable by attaching its copy index. -/
theorem familyPolynomial_copies (r : ℕ) (p : Family F I O) (o : Fin r × O) :
    familyPolynomial (Family.copies r p) o =
      rename (fun i => (o.1, i)) (familyPolynomial p o.2) := by
  rw [Family.copies, familyPolynomial_parallel]
  exact registerPolynomial_mapInput _ _ _

theorem familyPolynomial_ofMatrix {a b c : ℕ} (p : MatrixAlgorithm F a b c)
    (o : Fin a × Fin c) :
    familyPolynomial (Family.ofMatrix p) o = registerPolynomial p.program (p.output o.1 o.2) :=
  rfl

/-- Compiling a family of expressions computes their formal polynomials. -/
theorem familyPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    familyPolynomial (Family.expressions e) o = expressionPolynomial (e o) :=
  registerPolynomial_expressions e o

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

theorem familyPolynomial_inputFamily_left
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (s : Fin m₁) (t : Fin m₂) :
    familyPolynomial (inputFamily (m₃ := m₃) a b) (q, .inl (s, t)) =
      ∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

theorem familyPolynomial_inputFamily_right
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (t : Fin m₂) (u : Fin m₃) :
    familyPolynomial (inputFamily (m₁ := m₁) a b) (q, .inr (t, u)) =
      ∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

/-- Substitution into the output linear combinations joins the two output indices. -/
theorem bind₁_outputFamily {V : Type*} (c : Fin r → Fin n₃ × Fin n₁ → F)
    (v : Fin r × (Fin m₁ × Fin m₃) → MvPolynomial V F)
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    bind₁ v (familyPolynomial (outputFamily c) (join i s, join k u)) =
      ∑ q, C (c q (k, i)) * v (q, (s, u)) := by
  simp only [outputFamily, familyPolynomial_expressions, outputExpressions,
    expressionPolynomial_linear, join, Equiv.symm_apply_apply, map_sum, map_mul,
    bind₁_C_right, bind₁_X_right]

/-- The formal products of the input block linear combinations computed by recursive copies. -/
theorem familyPolynomial_recursiveProducts
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P)
    (q : Fin r) (s : Fin m₁) (u : Fin m₃) :
    familyPolynomial (recursiveProducts a b P) (q, (s, u)) =
      ∑ t : Fin m₂,
        (∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t))) *
        (∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u))) := by
  rw [recursiveProducts, familyPolynomial_compose, familyPolynomial_copies,
    familyPolynomial_ofMatrix, hP, bind₁_rename, map_sum]
  simp only [map_mul, bind₁_X_right, Function.comp_apply, familyPolynomial_inputFamily_left,
    familyPolynomial_inputFamily_right]

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FormalBlockStep.lean
section

/-! # Formal correctness of one rank-based block recursion -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock Foundation MvPolynomial
open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

private theorem polynomial_block_identity {I : Type*}
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (A : Matrix (Fin (n₁ * m₁)) (Fin (n₂ * m₂)) (MvPolynomial I F))
    (B : Matrix (Fin (n₂ * m₂)) (Fin (n₃ * m₃)) (MvPolynomial I F))
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    (∑ q, C (c q (k,i)) * ∑ t : Fin m₂,
      (∑ x, C (a q x) * A (join x.1 s) (join x.2 t)) *
      (∑ y, C (b q y) * B (join y.1 t) (join y.2 u))) =
      ∑ j, A (join i s) j * B j (join k u) := by
  let K := FractionRing (MvPolynomial I F)
  let ι := algebraMap (MvPolynomial I F) K
  let φ : F →+* K := ι.comp C
  have hK : Tensor.matrixCoefficients (K := K) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (φ ∘ a q) (φ ∘ b q) (φ ∘ c q) x y z := by
    funext x y z
    have he := congrArg φ (congrFun (congrFun (congrFun h x) y) z)
    simpa [Tensor.matrixCoefficients, Tensor.rankOne, apply_ite] using he
  apply IsFractionRing.injective (MvPolynomial I F) K
  simp only [map_sum, map_mul]
  exact block_identity (fun q => φ ∘ a q) (fun q => φ ∘ b q) (fun q => φ ∘ c q) hK
    (fun x y => ι (A x y)) (fun x y => ι (B x y)) i k s u

/-- Composing the three block linear maps with a correct smaller multiplication
algorithm preserves correctness as a polynomial identity over the ground field. -/
theorem formalCorrect_blockAlgorithm (a : Fin r → Fin n₁ × Fin n₂ → F)
    (b : Fin r → Fin n₂ × Fin n₃ → F) (c : Fin r → Fin n₃ × Fin n₁ → F)
    (h : Tensor.matrixCoefficients (K := F) (Fin n₁) (Fin n₂) (Fin n₃) =
      fun x y z => ∑ q, Tensor.rankOne (a q) (b q) (c q) x y z)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P) :
    FormalCorrect (algorithm a b c P) := by
  intro i k
  obtain ⟨⟨i,s⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k,u⟩,rfl⟩ := finProdFinEquiv.surjective k
  change familyPolynomial ((recursiveProducts a b P).compose (outputFamily c)) (join i s, join k u) = _
  rw [familyPolynomial_compose, bind₁_outputFamily]
  simp_rw [familyPolynomial_recursiveProducts a b P hP]
  exact polynomial_block_identity (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    (I := MatrixInput (n₁*m₁) (n₂*m₂) (n₃*m₃)) a b c h
    (fun x y => X (.inl (x,y))) (fun x y => X (.inr (x,y))) i k s u

/-- A square rank formula produces a formally correct recursion step with linear
combination overhead proportional to the smaller matrices' area. -/
theorem square_formal_block_step {n m r : ℕ}
    (hr : Tensor.RankAtMost (matrixTensor F n n n) r) (P : MatrixAlgorithm F m m m)
    (hP : FormalCorrect P) : ∃ Q : MatrixAlgorithm F (n*m) (n*m) (n*m),
    FormalCorrect Q ∧ Q.cost ≤ r * P.cost + 6 * r * n ^ 2 * m ^ 2 := by
  obtain ⟨a,b,c,h⟩ := hr
  refine ⟨algorithm a b c P, formalCorrect_blockAlgorithm a b c h P hP, ?_⟩
  rw [algorithm_cost]
  exact le_of_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/HomogeneousCircuit.lean
section

/-! # Extracting homogeneous components with shared registers

At every gate the circuit retains one register per degree through `D`.
The Cauchy product at a multiplication gate costs at most `2*(D+1)^2`
operations for all its components together.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial

noncomputable section

variable {F σ : Type*} [Field F]

private abbrev ComponentState (σ : Type*) (r D : ℕ) := σ ⊕ Fin r × Fin (D + 1)

private def componentGate {r D : ℕ} (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    Expression F (ComponentState σ r D) :=
  match g with
  | .constant c => .constant (if k.val = 0 then c else 0)
  | .input i => if k.val = 1 then .input (.inl i) else .constant 0
  | .add i j => .add (.input (.inr (i,k))) (.input (.inr (j,k)))
  | .sub i j => .sub (.input (.inr (i,k))) (.input (.inr (j,k)))
  | .mul i j => LinearExpression.sumFin (k.val+1) fun t =>
      .mul (.input (.inr (i, ⟨t.val, by omega⟩)))
        (.input (.inr (j, ⟨k.val-t.val, by omega⟩)))

private def componentStep {r D : ℕ} (g : Gate F σ (Fin r)) :
    ComponentState σ (r+1) D → Expression F (ComponentState σ r D)
  | .inl i => .input (.inl i)
  | .inr (i,k) => Fin.cases (componentGate g k) (fun j => .input (.inr (j,k))) i

private def statePolynomial {r D : ℕ} (p : Program F σ r) :
    ComponentState σ r D → MvPolynomial σ F
  | .inl i => X i
  | .inr (i,k) => homogeneousComponent k.val (registerPolynomial p i)

private theorem poly_sumFin {I : Type*} (n : ℕ) (f : Fin n → Expression F I) :
    expressionPolynomial (LinearExpression.sumFin n f) = ∑ t, expressionPolynomial (f t) := by
  induction n with
  | zero => simp [LinearExpression.sumFin, expressionPolynomial]
  | succ n ih => simp only [LinearExpression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

private theorem componentGate_correct {r D : ℕ} (p : Program F σ r)
    (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    bind₁ (statePolynomial p) (expressionPolynomial (componentGate g k)) =
      homogeneousComponent k.val (gatePolynomial g (registerPolynomial p)) := by
  cases g with
  | constant c =>
    by_cases hk : k.val = 0 <;> simp [componentGate, expressionPolynomial, gatePolynomial,
      homogeneousComponent_of_mem (isHomogeneous_C σ c), hk]
  | input i =>
    by_cases hk : k.val = 1 <;> simp [componentGate, expressionPolynomial, gatePolynomial,
      homogeneousComponent_of_mem (isHomogeneous_X F i), hk, statePolynomial]
  | add i j => simp [componentGate, expressionPolynomial, gatePolynomial, statePolynomial]
  | sub i j => simp [componentGate, expressionPolynomial, gatePolynomial, statePolynomial]
  | mul i j =>
    simp only [componentGate, poly_sumFin, map_sum, expressionPolynomial, map_mul, bind₁_X_right,
      statePolynomial, gatePolynomial, homogeneousComponent_product]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]

private theorem componentGate_cost {r D : ℕ} (g : Gate F σ (Fin r)) (k : Fin (D+1)) :
    (componentGate g k).cost ≤ 2*(D+1)*g.cost := by
  cases g with
  | constant c => simp [componentGate, Expression.cost, Gate.cost]
  | input i =>
    by_cases hk : k.val = 1 <;> simp [componentGate, Expression.cost, Gate.cost, hk]
  | add i j => simp [componentGate, Expression.cost, Gate.cost]; omega
  | sub i j => simp [componentGate, Expression.cost, Gate.cost]; omega
  | mul i j =>
    simp [componentGate, LinearExpression.cost_sumFin, Expression.cost, Gate.cost]
    omega

private theorem componentStep_cost [Fintype σ] {r D : ℕ} (g : Gate F σ (Fin r)) :
    (Family.expressions (@componentStep F σ _ r D g)).cost ≤ 2*(D+1)^2*g.cost := by
  classical
  rw [Family.cost_expressions, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [componentStep, Expression.cost, Finset.sum_const_zero, zero_add, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, add_zero]
  rw [← Fin.sum_univ_succ (fun k : Fin (D+1) => (componentGate g k).cost)]
  calc
    _ ≤ ∑ _k : Fin (D+1), 2*(D+1)*g.cost := Finset.sum_le_sum fun k _ => componentGate_cost g k
    _ = 2*(D+1)^2*g.cost := by simp; ring

/-- One division-free program computes all homogeneous components through the
cutoff at all registers of the original program, charging the old gates once. -/
theorem exists_homogeneousComponent_program [Fintype σ] (D : ℕ) {r : ℕ}
    (p : Program F σ r) :
    ∃ (s : ℕ) (q : Program F σ s) (out : Fin r → Fin (D+1) → Fin s),
      (∀ i k, registerPolynomial q (out i k) =
        homogeneousComponent k.val (registerPolynomial p i)) ∧
      q.cost ≤ 2*(D+1)^2*p.cost := by
  classical
  suffices ∃ q : Family F σ (ComponentState σ r D),
      (∀ i, familyPolynomial q i = statePolynomial p i) ∧ q.cost ≤ 2*(D+1)^2*p.cost by
    obtain ⟨q, hq, hc⟩ := this
    exact ⟨q.registers, q.program, fun i k => q.output (.inr (i,k)),
      fun i k => hq (.inr (i,k)), hc⟩
  induction p with
  | nil =>
    let e : ComponentState σ 0 D → Expression F σ := Sum.elim Expression.input (fun j => j.1.elim0)
    refine ⟨Family.expressions e, ?_, ?_⟩
    · rintro (i|⟨i,k⟩)
      · exact familyPolynomial_expressions e (.inl i)
      · exact i.elim0
    · simp [Family.cost_expressions, e, Fintype.sum_sum_type, Expression.cost, Program.cost]
  | @step r p g ih =>
    obtain ⟨q, hq, hc⟩ := ih
    refine ⟨q.compose (Family.expressions (componentStep g)), ?_, ?_⟩
    · intro i
      rw [familyPolynomial_compose, familyPolynomial_expressions, funext hq]
      rcases i with i | ⟨i,k⟩
      · simp [componentStep, expressionPolynomial, statePolynomial]
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact componentGate_correct p g k
        · simp [componentStep, expressionPolynomial, statePolynomial]
    · rw [Family.cost_compose, Program.cost_step, Nat.mul_add]
      exact Nat.add_le_add hc (componentStep_cost g)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BorderCircuitProjection.lean
section

/-! # Polynomial projections in the degree-component border model

Taking a degree component before substituting variables and constants induces
a linear map on coefficient vectors. Homogenizing each exact circuit first
makes this map compatible with the quadratic gate bound, which then passes to
the Zariski closure over the algebraic closure of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {F σ τ : Type*} [Field F]

private theorem homogeneousComponent_expand (D : ℕ) [Fintype (DegreeMonomial σ D)]
    (f : MvPolynomial σ F) :
    homogeneousComponent D f = ∑ m : DegreeMonomial σ D, C (f.coeff m.val) * monomial m.val 1 := by
  classical
  ext1 v
  simp only [coeff_homogeneousComponent, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  by_cases hv : v.degree = D
  · let m : DegreeMonomial σ D := ⟨v, hv⟩
    rw [ite_eq_left_iff.mpr (by simp [hv]), Finset.sum_eq_single m]
    · simp [m]
    · intro j _ hj
      simp [show j.val ≠ v from fun he => hj (Subtype.ext he)]
    · simp
  · simp only [hv, reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro m _
    simp [show m.val ≠ v from fun he => hv (he ▸ m.property)]

private def projectionCoordinates (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (z : σ → MvPolynomial τ F) (t : DegreeMonomial τ d) : MvPolynomial (DegreeMonomial σ D) F :=
  ∑ m : DegreeMonomial σ D, X m * C ((aeval z (monomial m.val (1 : F))).coeff t.val)

private theorem eval_projectionCoordinates (D d : ℕ) [Fintype (DegreeMonomial σ D)]
    (z : σ → MvPolynomial τ F) (f : MvPolynomial σ F) (t : DegreeMonomial τ d) :
    aeval (degreeCoefficientVector D f) (projectionCoordinates D d z t) =
      degreeCoefficientVector d (aeval z (homogeneousComponent D f)) t := by
  rw [homogeneousComponent_expand]
  simp [projectionCoordinates, degreeCoefficientVector, coeff_C_mul, aeval_eq_bind₁]

private theorem closure_projection [Fintype σ] (D d s : ℕ) (p : σ → τ ⊕ F)
    (f : MvPolynomial σ F)
    (hf : degreeCoefficientVector D f ∈ zeroLocus F (vanishingIdeal F (circuitCoefficientVectors F σ D s))) :
    degreeCoefficientVector d (aeval (fun i => Sum.elim X C (p i)) (homogeneousComponent D f)) ∈
      zeroLocus F (vanishingIdeal F (circuitCoefficientVectors F τ d (2*(D+1)^2*s))) := by
  classical
  let : Fintype (DegreeMonomial σ D) := (Finsupp.finite_of_degree_eq (σ := σ) D).fintype
  let z (i : σ) : MvPolynomial τ F := Sum.elim X C (p i)
  let a := projectionCoordinates D d z
  have ha (g : MvPolynomial σ F) :
      (fun t => aeval (degreeCoefficientVector D g) (a t)) =
        degreeCoefficientVector d (aeval z (homogeneousComponent D g)) :=
    funext (eval_projectionCoordinates D d z g)
  intro b hb
  change aeval (degreeCoefficientVector d (aeval z (homogeneousComponent D f))) b = 0
  rw [← ha, ← aeval_bind₁]
  apply hf
  rintro _ ⟨r, q, o, hcost, rfl⟩
  change aeval _ (bind₁ a b) = 0
  rw [aeval_bind₁, ha]
  apply hb
  obtain ⟨r', q', out, hout, hbound⟩ := exists_homogeneousComponent_program D q
  let k : Fin (D+1) := ⟨D, by omega⟩
  refine ⟨r', q'.mapSource p, out o k, ?_, ?_⟩
  · simpa only [Program.cost_mapSource] using hbound.trans (Nat.mul_le_mul_left _ hcost)
  · rw [registerPolynomial_mapSource, hout]

/-- A projection of a degree-`D` homogeneous polynomial, with arbitrary
variables and field constants, costs at most `2*(D+1)^2` times its
degree-`D` border size. The projected degree `d` can be chosen arbitrarily. -/
theorem degreeBorderSize_projection_le [Fintype σ] (D d : ℕ) (p : σ → τ ⊕ F)
    (f : MvPolynomial σ F) (hf : f.IsHomogeneous D) :
    degreeBorderSize d (aeval (fun i => Sum.elim X C (p i)) f) ≤
      2*(D+1)^2*degreeBorderSize D f := by
  let K := AlgebraicClosure F
  let h : F →+* K := algebraMap F K
  let q (i : σ) : τ ⊕ K := (p i).map id h
  have hq (i : σ) :
      map h (Sum.elim X C (p i) : MvPolynomial τ F) = Sum.elim X C (q i) := by
    cases e : p i <;> simp [q, e]
  have hmap : homogeneousComponent D (map h f) = map h f := by
    ext1 m
    have hcoeff := congrArg (fun g : MvPolynomial σ F => h (g.coeff m)) (homogeneousComponent_eq_self hf)
    simpa only [coeff_homogeneousComponent, coeff_map, apply_ite h, map_zero] using hcoeff
  apply (degreeBorderSize_le_iff ..).mpr
  change degreeCoefficientVector d (map h (aeval _ f)) ∈ _
  rw [aeval_eq_bind₁, map_bind₁, funext hq, ← aeval_eq_bind₁, ← hmap]
  exact closure_projection D d _ q (map h f) ((degreeBorderSize_le_iff D _ f).mp le_rfl)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetCubic/IndependentSetSignedPath.lean
section

/-! # The signed length-three paths in the cubic independent-set reduction

Summing the two internal occupation bits on a path forces equal endpoint
occupations. The negative sign for vacant endpoints occurs an even number
of times in each vertex chain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped BigOperators Classical

abbrev Copies {V : Type*} (d : V → ℕ) := (v : V) × Fin (2 * d v + 1)
abbrev Links {V : Type*} (d : V → ℕ) := (v : V) × Fin (2 * d v)

variable {V R : Type*} {d : V → ℕ}

def prev (j : Links d) : Copies d := ⟨j.1, j.2.castSucc⟩
def nextCopy (j : Links d) : Copies d := ⟨j.1, j.2.succ⟩

def pathCompatible (a l r b : Bool) : Prop :=
  (a = true → l ≠ true) ∧ (l = true → r ≠ true) ∧ (r = true → b ≠ true)

variable [CommRing R]

def signWeight (b : Bool) : R := if b then -1 else 1

theorem signed_path (a b : Bool) :
    (∑ l : Bool, ∑ r : Bool, if pathCompatible a l r b then
      signWeight (R := R) l * signWeight r else 0) =
      if a = b then (if a then 1 else -1) else 0 := by
  cases a <;> cases b <;> simp [pathCompatible, signWeight]

private theorem contraction_at_copy [Fintype V] (c : Copies d → Bool) (v : R) :
    (∑ l : Links d → Bool, ∑ r : Links d → Bool,
      if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        v * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
    v * ∏ j : Links d, (if c (prev j) = c (nextCopy j) then
      (if c (prev j) then 1 else -1) else 0) := by
  let table (j : Links d) (a b : Bool) : R :=
    if pathCompatible (c (prev j)) a b (c (nextCopy j))
    then signWeight a * signWeight b else 0
  have factor (l r : Links d → Bool) :
      (if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        v * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
      v * ∏ j, table j (l j) (r j) := by
    by_cases h : ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j))
    · simp [table, h, Finset.prod_mul_distrib, mul_assoc]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [table, hj]), mul_zero]
  simp_rw [factor, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ l : Links d → Bool, ∏ j, ∑ b : Bool, table j (l j) b := by
      apply Finset.sum_congr rfl
      intro l _
      exact (Fintype.prod_sum (fun j b => table j (l j) b)).symm
    _ = ∏ j : Links d, ∑ a : Bool, ∑ b : Bool, table j a b :=
      (Fintype.prod_sum (fun j a => ∑ b : Bool, table j a b)).symm
    _ = _ := Finset.prod_congr rfl fun j _ => signed_path _ _

/-- The signed internal vertices contract every even path chain to a single
bit, leaving an arbitrary remaining factor on the copies. -/
theorem contract_paths [Fintype V] (d : V → ℕ) (F : (Copies d → Bool) → R) :
    (∑ c : Copies d → Bool, ∑ l : Links d → Bool, ∑ r : Links d → Bool,
      if ∀ j, pathCompatible (c (prev j)) (l j) (r j) (c (nextCopy j)) then
        F c * (∏ j, signWeight (l j)) * ∏ j, signWeight (r j) else 0) =
    ∑ x : V → Bool, F (fun j => x j.1) := by
  simp_rw [contraction_at_copy]
  let fill (x : V → Bool) (j : Copies d) := x j.1
  symm
  apply Fintype.sum_of_injective fill
  · intro x y he
    funext v
    exact congrFun he ⟨v, 0⟩
  · intro c hc
    have hbad : ¬ ∀ j : Links d, c (prev j) = c (nextCopy j) := by
      intro hagree
      apply hc
      refine ⟨fun v => c ⟨v, 0⟩, ?_⟩
      funext ⟨v, i⟩
      exact Fin.inductionOn i rfl fun j ih => ih.trans (hagree ⟨v,j⟩)
    obtain ⟨j, hj⟩ := not_forall.mp hbad
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  · intro x
    simp only [fill, prev, nextCopy, ite_true]
    rw [Fintype.prod_sigma]
    have heven (v : V) : (∏ _i : Fin (2 * d v), if x v then (1 : R) else -1) = 1 := by
      cases hx : x v <;> simp [pow_mul]
    change _ = F (fun j => x j.1) * ∏ v : V, ∏ _i : Fin (2 * d v), if x v then (1 : R) else -1
    rw [Finset.prod_eq_one (fun i _ => heven i), mul_one]

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetCubic/IndependentSetCubicPorts.lean
section

/-! # Ports for the cubic independent-set reduction

Enumerating the incident ends at each vertex assigns every end to a different
copy in that vertex's chain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace IndependentSetCubic

open scoped Classical BigOperators

variable {V E : Type*} {d : V → ℕ}

theorem prev_injective : Function.Injective (prev (d := d)) :=
  (Function.Embedding.sigmaMap (β := fun v => Fin (2 * d v)) (β' := fun v => Fin (2 * d v + 1))
    (Function.Embedding.refl V) (fun v => Fin.castSuccEmb (n := 2 * d v))).injective

theorem nextCopy_injective : Function.Injective (nextCopy (d := d)) :=
  (Function.Embedding.sigmaMap (β := fun v => Fin (2 * d v)) (β' := fun v => Fin (2 * d v + 1))
    (Function.Embedding.refl V) (fun v => Fin.succEmb (2 * d v))).injective

def flagVertex (l r : E → V) : E ⊕ E → V := Sum.elim l r

variable [Fintype E]

def incidenceDegree (l r : E → V) (v : V) : ℕ :=
  Fintype.card {p : E ⊕ E // flagVertex l r p = v}

/-- Number the ends at each vertex, then embed their numbers into its copy chain. -/
def port (l r : E → V) : E ⊕ E ↪ Copies (incidenceDegree l r) :=
  (Equiv.sigmaFiberEquiv (flagVertex l r)).symm.toEmbedding.trans <|
    Function.Embedding.sigmaMap (Function.Embedding.refl V) fun v =>
      (Fintype.equivFin {p : E ⊕ E // flagVertex l r p = v}).toEmbedding.trans
        (Fin.castLEEmb (show incidenceDegree l r v ≤ 2 * incidenceDegree l r v + 1 by omega))

@[simp] theorem port_fst (l r : E → V) (p : E ⊕ E) :
    (port l r p).1 = flagVertex l r p := rfl

theorem sum_incidenceDegree [Fintype V] (l r : E → V) :
    ∑ v, incidenceDegree l r v = 2 * Fintype.card E := by
  simpa [Fintype.card_sigma, Fintype.card_sum, two_mul, incidenceDegree] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv (flagVertex l r))

theorem incidenceDegree_eq_card_incident (l r : E → V) (hloop : ∀ e, l e ≠ r e) (v : V) :
    incidenceDegree l r v = Fintype.card {e : E // l e = v ∨ r e = v} := by
  have hd : Disjoint (fun e => l e = v) (fun e => r e = v) := by
    intro t hl hr e he
    exact hloop e ((hl e he).trans (hr e he).symm)
  exact Fintype.card_congr (Equiv.subtypeSum.trans <| (subtypeOrEquiv _ _ hd).symm)

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentSetCubic/IndependentSetCubicShape.lean
section

/-! # The graph of degree at most three obtained by splitting every vertex -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic
open scoped Classical BigOperators

variable {V E : Type*} [Fintype E] (l r : E → V)

abbrev Vertex := Copies (incidenceDegree l r) ⊕ (Links (incidenceDegree l r) ⊕ Links (incidenceDegree l r))
abbrev Edge := E ⊕ (Links (incidenceDegree l r) ⊕ (Links (incidenceDegree l r) ⊕ Links (incidenceDegree l r)))

/-- Keep the original edges at distinct ports and insert three edges on each link. -/
def left : Edge l r → Vertex l r :=
  Sum.elim (fun e => .inl (port l r (.inl e))) <|
    Sum.elim (fun j => .inl (prev j)) (Sum.elim (fun j => .inr (.inl j)) (fun j => .inr (.inr j)))

def right : Edge l r → Vertex l r :=
  Sum.elim (fun e => .inl (port l r (.inr e))) <|
    Sum.elim (fun j => .inr (.inl j)) (Sum.elim (fun j => .inr (.inr j)) (fun j => .inl (nextCopy j)))

theorem loopless (e : Edge l r) : left l r e ≠ right l r e := by
  rcases e with e | j | j | j <;> simp [left, right]

/-- Color the old edges and all middle edges alike. The two outer edges of each
link have their own colors. Incident edges have distinct colors. -/
private def color : Edge l r → Fin 3 :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 1) <| Sum.elim (fun _ => 0) (fun _ => 2)

variable [Fintype V]

theorem degree_le_three (v : Vertex l r) :
    Fintype.card {e : Edge l r // left l r e = v ∨ right l r e = v} ≤ 3 := by
  let f (e : {e : Edge l r // left l r e = v ∨ right l r e = v}) := color l r e.1
  suffices hf : Function.Injective f by simpa using Fintype.card_le_of_injective f hf
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  apply Subtype.ext
  change color l r a = color l r b at h
  rcases v with v | v | v <;> rcases a with a | a | a | a <;> rcases b with b | b | b | b <;>
    simp [color, left, right] at h ha hb ⊢
  all_goals first
    | exact prev_injective (ha.trans hb.symm)
    | exact nextCopy_injective (ha.trans hb.symm)
    | exact ha.trans hb.symm
    | rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simpa using (port l r).injective (ha.trans hb.symm)

private theorem card_links : Fintype.card (Links (incidenceDegree l r)) = 4 * Fintype.card E := by
  simp only [Links, Fintype.card_sigma, Fintype.card_fin, ← Finset.mul_sum, sum_incidenceDegree]
  omega

private theorem card_copies : Fintype.card (Copies (incidenceDegree l r)) =
    Fintype.card V + 4 * Fintype.card E := by
  simp only [Copies, Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_incidenceDegree, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

theorem card_vertex : Fintype.card (Vertex l r) = Fintype.card V + 12 * Fintype.card E := by
  simp only [Vertex, Fintype.card_sum, card_copies, card_links]
  omega

theorem card_edge : Fintype.card (Edge l r) = 13 * Fintype.card E := by
  simp only [Edge, Fintype.card_sum, card_links]
  omega

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BooleanChoice/BooleanTraceRules.lean
section

/-! # Local equations for a Boolean circuit trace

Each gate gives one ternary constraint on the final wire assignment. A
constant gate may have no earlier wires, so its unused arguments refer to its
own output. The solutions are exactly the evaluations on the input wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace BooleanChoice

open ExactQuantumFactoring

structure TraceRule (w : ℕ) where
  out : Fin w
  left : Fin w
  right : Fin w
  op : Bool → Bool → Bool

private def liftRule {w : ℕ} (g : TraceRule w) : TraceRule (w+1) :=
  ⟨g.out.castSucc, g.left.castSucc, g.right.castSucc, g.op⟩

private def finalRule {w : ℕ} : BoolNode w → TraceRule (w+1)
  | .constant b => ⟨Fin.last w, Fin.last w, Fin.last w, fun _ _ => b⟩
  | .copy i => ⟨Fin.last w, i.castSucc, Fin.last w, fun x _ => x⟩
  | .neg i => ⟨Fin.last w, i.castSucc, Fin.last w, fun x _ => !x⟩
  | .conj i j => ⟨Fin.last w, i.castSucc, j.castSucc, fun x y => x && y⟩

/-- The local gate equations in the order in which the network creates its wires. -/
def rules {n w : ℕ} (net : BoolNet n w) : Fin net.count → TraceRule w :=
  match net with
  | .input => Fin.elim0
  | .add p o => Fin.snoc (fun i => liftRule (rules p i)) (finalRule o)

private def agrees {w : ℕ} (v : Fin w → Bool) (g : TraceRule w) : Prop :=
  v g.out = g.op (v g.left) (v g.right)

private theorem agrees_final {w : ℕ} (v : Fin (w+1) → Bool) (o : BoolNode w) :
    agrees v (finalRule o) ↔ v (Fin.last w) = o.eval (fun i => v i.castSucc) := by
  cases o <;> rfl

/-- Checking every gate equation is equivalent to evaluating the network on the
restriction of the proposed trace to its input wires. -/
theorem trace_iff {n w : ℕ} (net : BoolNet n w) (v : Fin w → Bool) :
    (∀ i, let g := rules net i; v g.out = g.op (v g.left) (v g.right)) ↔
      v = net.eval (fun i => v (i.castLE net.input_le)) := by
  change (∀ i, agrees v (rules net i)) ↔ _
  induction net with
  | input => exact ⟨fun _ => rfl, fun _ i => Fin.elim0 i⟩
  | @add k p o ih =>
    let old : Fin k → Bool := fun i => v i.castSucc
    let x : Fin n → Bool := fun i => v (i.castLE (p.add o).input_le)
    change (∀ i : Fin (p.count + 1), agrees v (Fin.snoc (α := fun _ => TraceRule (k+1)) (fun j => liftRule (rules p j)) (finalRule o) i)) ↔
      v = (p.add o).eval x
    rw [Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, agrees_final]
    change (∀ i, agrees old (rules p i)) ∧ v (Fin.last k) = o.eval old ↔ _
    rw [ih]
    change old = p.eval x ∧ v (Fin.last k) = o.eval old ↔ v = (p.add o).eval x
    constructor
    · rintro ⟨ho, hl⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [BoolNet.eval_add_last, ← ho] using hl
      · simpa only [BoolNet.eval_add_castSucc] using congrFun ho j
    · intro h
      have ho : old = p.eval x := by
        funext j
        simpa only [BoolNet.eval_add_castSucc] using congrFun h j.castSucc
      refine ⟨ho, ?_⟩
      simpa only [ho, BoolNet.eval_add_last] using congrFun h (Fin.last k)

end BooleanChoice

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SignedFrame/SignedFrameUnroll.lean
section

/-! # Unrolling signed-verifier circuits on shrinking frames

A circuit of radius `r+1` takes the immutable bits, one chronological guess,
and the current frame, and emits the frame of radius `r`. Register selection
carries all immutable bits and future guesses at zero gate cost.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedFrame
open ExactQuantumFactoring
open scoped BigOperators

variable {I W O : ℕ} (F : ℕ → ℕ)

/-- Evaluation of the ticks in decreasing radius and increasing guess position. -/
def run (tick : (r : ℕ) → (Fin I → Bool) → Bool → (Fin (F (r+1)) → Bool) → (Fin (F r) → Bool))
    (imm : Fin I → Bool) :
    (t : ℕ) → (Fin t → Bool) → (Fin (F t) → Bool) → Fin (F 0) → Bool
  | 0, _, frame => frame
  | t+1, bits, frame => run tick imm t (Fin.tail bits) (tick t imm (bits 0) frame)

variable (step : ∀ r, BooleanNetwork ((I+1) + F (r+1)) (F r))

/-- Use external input wires directly for the immutable and guess registers.
The initial frame can itself be computed by an arbitrary circuit on those inputs. -/
def compile : (t : ℕ) → (Fin I → Fin W) → (Fin t → Fin W) →
    BooleanNetwork W (F t) → BooleanNetwork W (F 0)
  | 0, _, _, start => start
  | t+1, imm, bits, start =>
    let immutableBit := BooleanNetwork.select (Fin.append imm (fun _ : Fin 1 => bits 0))
    compile t imm (Fin.tail bits) ((immutableBit.pair start).comp (step t))

def tickEval (r : ℕ) (imm : Fin I → Bool) (bit : Bool) (frame : Fin (F (r+1)) → Bool) :
    Fin (F r) → Bool :=
  (step r).eval (Fin.append (Fin.append imm (fun _ : Fin 1 => bit)) frame)

theorem compile_eval (t : ℕ) (imm : Fin I → Fin W) (bits : Fin t → Fin W)
    (start : BooleanNetwork W (F t)) (x : Fin W → Bool) :
    (compile F step t imm bits start).eval x =
      run F (tickEval F step) (x ∘ imm) t (x ∘ bits) (start.eval x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [compile, ih, BooleanNetwork.eval_comp, BooleanNetwork.eval_pair, BooleanNetwork.eval_select]
    have hp : x ∘ Fin.append imm (fun _ : Fin 1 => bits 0) =
        Fin.append (x ∘ imm) (fun _ : Fin 1 => x (bits 0)) := by
      funext i
      induction i using Fin.addCases <;> simp
    rw [hp]
    rfl

theorem compile_count (t : ℕ) (imm : Fin I → Fin W) (bits : Fin t → Fin W)
    (start : BooleanNetwork W (F t)) :
    (compile F step t imm bits start).net.count =
      start.net.count + ∑ r : Fin t, (step r.val).net.count := by
  induction t with
  | zero => simp [compile]
  | succ t ih =>
    rw [compile, ih, BooleanNetwork.count_comp, BooleanNetwork.count_pair, BooleanNetwork.count_select,
      Fin.sum_univ_castSucc]
    simp [Nat.add_assoc, Nat.add_comm]

/-- The complete verifier initializes on the immutable input, consumes its
guess bits, and reads out the last frame together with the immutable input. -/
def verifier (t : ℕ) (start : BooleanNetwork I (F t)) (readout : BooleanNetwork (I+F 0) O) :
    BooleanNetwork (I+t) O :=
  let imm := BooleanNetwork.select (Fin.castAdd t : Fin I → Fin (I+t))
  let c := compile F step t (Fin.castAdd t) (Fin.natAdd I) (imm.comp start)
  (imm.pair c).comp readout

theorem verifier_eval (t : ℕ) (start : BooleanNetwork I (F t)) (readout : BooleanNetwork (I+F 0) O)
    (imm : Fin I → Bool) (bits : Fin t → Bool) :
    (verifier F step t start readout).eval (Fin.append imm bits) =
      readout.eval (Fin.append imm (run F (tickEval F step) imm t bits (start.eval imm))) := by
  have hl : Fin.append imm bits ∘ Fin.castAdd t = imm := by funext i; simp
  have hr : Fin.append imm bits ∘ Fin.natAdd I = bits := by funext i; simp
  simp only [verifier, BooleanNetwork.eval_comp, BooleanNetwork.eval_pair, BooleanNetwork.eval_select,
    compile_eval, hl, hr]

theorem verifier_count (t : ℕ) (start : BooleanNetwork I (F t)) (readout : BooleanNetwork (I+F 0) O) :
    (verifier F step t start readout).net.count =
      start.net.count + (∑ r : Fin t, (step r.val).net.count) + readout.net.count := by
  simp [verifier, BooleanNetwork.count_comp, BooleanNetwork.count_pair, compile_count]

theorem verifier_count_le (t : ℕ) (start : BooleanNetwork I (F t)) (readout : BooleanNetwork (I+F 0) O)
    (B : ℕ) (hb : ∀ r < t, (step r).net.count ≤ B) :
    (verifier F step t start readout).net.count ≤ start.net.count + t*B + readout.net.count := by
  rw [verifier_count]
  have h : (∑ r : Fin t, (step r.val).net.count) ≤ ∑ _ : Fin t, B :=
    Finset.sum_le_sum fun i _ => hb i i.isLt
  exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa using h) start.net.count) readout.net.count

end SignedFrame

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CrossDistance.lean
section

/-! # Distances across the two outward slabs

The reflected path gives an upper bound from the two page metrics. The
squared-distance support inequality on the other page makes it an equality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [PseudoMetricSpace X]

private theorem dist_normal_translate {p q e : E} {r : ℝ} (he : ‖e‖ = 1)
    (hperp : ⟪p, e⟫ = ⟪q, e⟫) :
    dist (p + r • e) q ^ 2 = dist p q ^ 2 + r ^ 2 := by
  simp only [dist_eq_norm, show p + r • e - q = (p - q) + r • e by abel,
    norm_add_sq_real, real_inner_smul_right, inner_sub_left, hperp, sub_self, mul_zero, add_zero,
    norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]

/-- If the two charts are isometric over the facet and the squared-distance
support inequality holds at the foot of the first tip, then the cross distance
is exactly the reflected Euclidean distance. -/
theorem chart_sq_cross_distance {F C : Set E} {p q e : E} {r s : ℝ} (he : ‖e‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hF : Convex ℝ F) (hp : p ∈ F) (hq : q ∈ F)
    (hplane : ∀ z ∈ F, ⟪z, e⟫ = ⟪p, e⟫)
    (hFC : F ⊆ C) (hx : p + r • e ∈ C) (hy : q + s • e ∈ C)
    {b c : E → X} (hb : ∀ x ∈ C, ∀ y ∈ C, dist (b x) (b y) = dist x y)
    (hc : ∀ x ∈ C, ∀ y ∈ C, dist (c x) (c y) = dist x y)
    (hbc : F.EqOn b c)
    (hlower : r ^ 2 + 2 * r * ⟪e, (q + s • e) - p⟫ + ‖(q + s • e) - p‖ ^ 2 ≤
      dist (c (q + s • e)) (b (p + r • e)) ^ 2) :
    dist (b (p + r • e)) (c (q + s • e)) ^ 2 = dist p q ^ 2 + (r + s) ^ 2 := by
  have hseg := hF.segment_subset hp hq
  have hbz (z) (hz : z ∈ segment ℝ p q) :
      dist (b (p + r • e)) (c z) = Real.sqrt (dist p z ^ 2 + r ^ 2) := by
    rw [← hbc (hseg hz), hb _ hx _ (hFC (hseg hz)), ← dist_normal_translate he (hplane z (hseg hz)).symm,
      Real.sqrt_sq dist_nonneg]
  have hcz (z) (hz : z ∈ segment ℝ p q) :
      dist (c z) (c (q + s • e)) = Real.sqrt (dist z q ^ 2 + s ^ 2) := by
    rw [dist_comm (c z), hc _ hy _ (hFC (hseg hz)), dist_comm z q,
      ← dist_normal_translate he ((hplane q hq).trans (hplane z (hseg hz)).symm),
      Real.sqrt_sq dist_nonneg]
  have hu := dist_le_reflected_path hr hs c hbz hcz
  have hU := (Real.le_sqrt dist_nonneg (by positivity)).mp hu
  have hi : ⟪e, (q + s • e) - p⟫ = s := by
    rw [real_inner_comm, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, hplane q hq]
    ring
  have hd : ‖(q + s • e) - p‖ ^ 2 = dist p q ^ 2 + s ^ 2 := by
    rw [← dist_eq_norm, dist_comm p q]
    exact dist_normal_translate he (hplane q hq)
  rw [hi, hd, dist_comm (c _)] at hlower
  linarith only [hU, hlower, show (r + s) ^ 2 = r ^ 2 + 2 * r * s + s ^ 2 by ring]

open Book MeasureTheory

/-- Exact cross distances of the outward slabs in the doubled coordinate cubes,
from the outward-increment integral at the relative interior feet. -/
theorem doubled_cube_cross_distance {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [MeasurableSpace (LiftSphere (EuclideanSpace ℝ ι))] [BorelSpace (LiftSphere (EuclideanSpace ℝ ι))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ ι))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (hX : SharpIntegralFillings.IsCAT0 X) {b c : EuclideanSpace ℝ ι → X} {i : ι}
    (hb : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube ι 2, ∀ v ∈ coordinateCube ι 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube ι 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet i, (∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1) →
      ∀ r ∈ Ioc (0 : ℝ) 1, FacetOutwardComparison σ i
        (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single i 1))))
    {p q : EuclideanSpace ℝ ι} (hp : p ∈ upperUnitCubeFacet i) (hq : q ∈ upperUnitCubeFacet i)
    {r s : ℝ} (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    dist (b (p + r • EuclideanSpace.single i 1)) (c (q + s • EuclideanSpace.single i 1)) ^ 2 =
      dist p q ^ 2 + (r + s) ^ 2 := by
  have hF : Convex ℝ (upperUnitCubeFacet i) := by
    intro u hu v hv a a₁ ha ha₁ hsum
    refine ⟨(convex_coordinateCube (ι := ι) (zero_le_one : (0 : ℝ) ≤ 1)) hu.1 hv.1 ha ha₁ hsum,
      ?_⟩
    simpa [PiLp.add_apply, PiLp.smul_apply, hu.2, hv.2] using hsum
  have hsub : upperUnitCubeFacet i ⊆ coordinateCube ι 2 := fun _ hz ↦
    interior_subset (coordinateCube_one_subset_interior_two hz.1)
  apply chart_sq_cross_distance (by simp) hr.1 hs.1 hF hp hq _ hsub
    (outward_tip_mem_coordinateCube_two hp hr) (outward_tip_mem_coordinateCube_two hq hs) hb hc
    (fun _ hz ↦ hbc hz.1)
  · exact chart_sq_cross_distance_lower_bound σ hX hb hc hbc hcmp hp hr
      (outward_tip_mem_coordinateCube_two hq hs)
  · intro z hz
    simp [EuclideanSpace.inner_single_right, hz.2, hp.2]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookConstruction.lean
section

/-!
# A three-page Euclidean book from doubled cubes

The normal-cone integral comparison gives the reflected distance between the
outward slabs. Together with the common inward slab this realizes a bounded
book. Magnifying about its spine gives an entire Euclidean book in a pointed
ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Book Filter MeasureTheory Set

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]

variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    [BorelSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ (Option ι)))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (hX : SharpIntegralFillings.IsCAT0 X) {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet (none : Option ι),
      (∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) → ∀ r ∈ Ioc (0 : ℝ) 1,
        FacetOutwardComparison σ none (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single none 1))))

include σ hX hb hc hbc hcmp

/-- Two doubled cube charts in a CAT(0) space with the manuscript's
normal-cone comparison contain the bounded three-page book over the unit
spine ball. -/
theorem exists_boundedBook_of_outward_comparison :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f := by
  apply exists_isometry_boundedBook_of_cross_distances hb hc hbc
  intro p q hp hq r s hr hs
  exact doubled_cube_cross_distance σ hX hb hc hbc hcmp hp hq hr hs

/-- Along every ultrafilter tending to infinity, magnifications of the doubled
charts about the common spine center contain an isometric copy of the entire
three-page book. -/
theorem exists_book_blowup_of_outward_comparison (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f ∧
      ∃ g : Book (EuclideanSpace ℝ ι) → IntegerBlowup U (f boundedBookOrigin), Isometry g := by
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison σ hX hb hc hbc hcmp
  exact ⟨f, hf, isometry_integerBlowup_of_boundedBook f hf U hU⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarBookConstruction.lean
section

/-! # Spectral placement prices on the planar book

In the square case the tangent coordinate of the common facet is scalar.
The singleton orthonormal basis identifies it with the real line, preserving
the unit spine ball. The bounded book inside the two squares therefore
induces placement prices for every finite tensor on the full planar book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Book MeasureTheory Set

/-- Scalar coordinates on a Euclidean space with one axis. -/
private def singletonSpineEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    ℝ ≃ᵢ EuclideanSpace ℝ ι where
  toFun := EuclideanSpace.single default
  invFun := (· default)
  left_inv x := by simp
  right_inv x := by
    apply PiLp.ext
    intro i
    rw [Unique.eq_default i]
    simp
  isometry_toFun := Isometry.of_dist_eq (PiLp.dist_single_same 2 (fun _ : ι ↦ ℝ) default)

/-- Identifying the singleton Euclidean spine with the real line leaves all
three rays and their heights fixed. -/
def planarBookEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    Book ℝ ≃ᵢ Book (EuclideanSpace ℝ ι) :=
  IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl Tripod)
    (singletonSpineEquiv ι)

/-- The singleton-coordinate identification carries the bounded planar book
onto the bounded Euclidean-coordinate book. -/
def boundedPlanarBookEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    boundedBook ℝ ≃ᵢ boundedBook (EuclideanSpace ℝ ι) where
  toEquiv := (planarBookEquiv ι).toEquiv.subtypeEquiv (fun x ↦ by
    change (‖x.fst.val‖ ≤ 1 ∧ ‖x.snd‖ ≤ 1) ↔
      (‖x.fst.val‖ ≤ 1 ∧ ‖EuclideanSpace.single (ι := ι) default x.snd‖ ≤ 1)
    rw [PiLp.norm_single])
  isometry_toFun := fun x y ↦ (planarBookEquiv ι).isometry x.val y.val

/-- Spectral placement prices over the original field on the planar book,
obtained from two doubled squares obeying the normal-cone comparison. -/
theorem exists_planarBook_prices_of_outward_comparison {K ι X : Type*}
    [Field K] [Unique ι] [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [MeasurableSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    [BorelSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ (Option ι)))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (P : SpectralPlacementPrices K X) (hX : SharpIntegralFillings.IsCAT0 X)
    {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet (none : Option ι),
      (∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) → ∀ r ∈ Ioc (0 : ℝ) 1,
        FacetOutwardComparison σ none (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single none 1)))) :
    Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison σ hX hb hc hbc hcmp
  exact ⟨P.bookOfIsometry (f ∘ boundedPlanarBookEquiv ι) (hf.comp (boundedPlanarBookEquiv ι).isometry)⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
