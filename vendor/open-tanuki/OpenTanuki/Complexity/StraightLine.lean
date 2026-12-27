import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Lattice.Nat

/-! Straight-line programs over a commutative ring `F`, with formal semantics. Each
instruction is a constant of `F`, a sum or difference of two earlier wires, a multiple of an
earlier wire by a scalar of `F`, or a product of two earlier wires. New wires are appended.
A program runs in every commutative `F`-algebra, and it computes a family of polynomials
when running it on the variables gives those polynomials. Formal semantics matters over
finite fields, where distinct polynomials can agree as functions. Each instruction kind
carries a weight, and the cost of a program is the total weight. Multiplicative complexity
counts only products of two wires. Total complexity counts every operation except
constants. -/

namespace OpenTanuki

namespace StraightLine

open MvPolynomial

/-- One instruction on `m` earlier wires. -/
inductive Instr (F : Type*) (m : ℕ) where
  | const (c : F)
  | add (i j : Fin m)
  | sub (i j : Fin m)
  | smul (c : F) (i : Fin m)
  | mul (i j : Fin m)

/-- A straight-line program on `n` inputs that ends with `m` wires. -/
inductive Program (F : Type*) (n : ℕ) : ℕ → Type _ where
  | input : Program F n n
  | step {m : ℕ} (prev : Program F n m) (ins : Instr F m) : Program F n (m + 1)

/-- Weights for the five instruction kinds. Sums and differences share a weight. -/
structure Costs where
  const : ℕ
  add : ℕ
  smul : ℕ
  mul : ℕ

/-- Only products of two wires count. -/
def Costs.multiplicative : Costs := ⟨0, 0, 0, 1⟩

/-- Only sums and differences count. -/
def Costs.additive : Costs := ⟨0, 1, 0, 0⟩

/-- Only scalar multiplications count. -/
def Costs.scalar : Costs := ⟨0, 0, 1, 0⟩

/-- Every operation except constants counts once. -/
def Costs.total : Costs := ⟨0, 1, 1, 1⟩

variable {F : Type*} [CommRing F] {n m d : ℕ}

/-- The value of an instruction on the earlier wires. -/
def Instr.eval {A : Type*} [CommRing A] [Algebra F A] (v : Fin m → A) : Instr F m → A
  | .const c => algebraMap F A c
  | .add i j => v i + v j
  | .sub i j => v i - v j
  | .smul c i => c • v i
  | .mul i j => v i * v j

/-- The weight of an instruction. -/
def Instr.cost (w : Costs) : Instr F m → ℕ
  | .const _ => w.const
  | .add _ _ => w.add
  | .sub _ _ => w.add
  | .smul _ _ => w.smul
  | .mul _ _ => w.mul

/-- The values of all wires on the inputs `x`. -/
def Program.run {A : Type*} [CommRing A] [Algebra F A] (x : Fin n → A) :
    {m : ℕ} → Program F n m → Fin m → A
  | _, .input => x
  | _, .step prev ins => Fin.snoc (prev.run x) (ins.eval (prev.run x))

/-- The total weight of the instructions. -/
def Program.cost (w : Costs) : {m : ℕ} → Program F n m → ℕ
  | _, .input => 0
  | _, .step prev ins => prev.cost w + ins.cost w

theorem Instr.eval_algHom {A B : Type*} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (φ : A →ₐ[F] B) (v : Fin m → A) (ins : Instr F m) :
    φ (ins.eval v) = ins.eval (φ ∘ v) := by
  cases ins <;> simp [Instr.eval]

/-- Running a program commutes with homomorphisms of `F`-algebras. -/
theorem Program.run_algHom {A B : Type*} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (φ : A →ₐ[F] B) (x : Fin n → A) : ∀ {m : ℕ} (P : Program F n m) (i : Fin m),
    φ (P.run x i) = P.run (φ ∘ x) i
  | _, .input, _ => rfl
  | _, .step prev ins, i => by
    have ih : φ ∘ prev.run x = prev.run (φ ∘ x) := funext fun j => Program.run_algHom φ x prev j
    induction i using Fin.lastCases with
    | last => simp [Program.run, Instr.eval_algHom, ih]
    | cast j => simp [Program.run, Program.run_algHom φ x prev j]

/-- `P` computes the polynomials `f` at the wires `outs`. -/
def Program.Computes (P : Program F n m) (outs : Fin d → Fin m)
    (f : Fin d → MvPolynomial (Fin n) F) : Prop :=
  ∀ k, P.run X (outs k) = f k

/-- A program that computes `f` evaluates `f` in every commutative `F`-algebra. -/
theorem Program.Computes.run_eq {P : Program F n m} {outs : Fin d → Fin m}
    {f : Fin d → MvPolynomial (Fin n) F} (h : P.Computes outs f) {A : Type*} [CommRing A]
    [Algebra F A] (x : Fin n → A) (k : Fin d) : P.run x (outs k) = aeval x (f k) := by
  rw [← h k, Program.run_algHom (aeval x) X P (outs k)]
  congr 1
  funext i
  simp

/-- Some program computes `f` with cost at most `c`. -/
def ComputableWithin (w : Costs) (f : Fin d → MvPolynomial (Fin n) F) (c : ℕ) : Prop :=
  ∃ m, ∃ P : Program F n m, ∃ outs, P.Computes outs f ∧ P.cost w ≤ c

/-- Some program computes `f` with exactly the costs `p` and `g` under the weights `wp` and `wg`.
This is the two-cost model for fronts. -/
def AtCosts (wp wg : Costs) (f : Fin d → MvPolynomial (Fin n) F) (p g : ℕ) : Prop :=
  ∃ m, ∃ P : Program F n m, ∃ outs, P.Computes outs f ∧ P.cost wp = p ∧ P.cost wg = g

/-- The least cost of a program that computes `f`. -/
noncomputable def complexity (w : Costs) (f : Fin d → MvPolynomial (Fin n) F) : ℕ :=
  sInf {c | ComputableWithin w f c}

/-- The multiplicative complexity: the least number of products of two wires. -/
noncomputable def multiplicativeComplexity (f : Fin d → MvPolynomial (Fin n) F) : ℕ :=
  complexity Costs.multiplicative f

/-- The total complexity: the least number of operations other than constants. -/
noncomputable def totalComplexity (f : Fin d → MvPolynomial (Fin n) F) : ℕ :=
  complexity Costs.total f

theorem ComputableWithin.mono {w : Costs} {f : Fin d → MvPolynomial (Fin n) F} {c c' : ℕ}
    (h : ComputableWithin w f c) (hc : c ≤ c') : ComputableWithin w f c' := by
  obtain ⟨m, P, outs, hP, hcost⟩ := h
  exact ⟨m, P, outs, hP, hcost.trans hc⟩

theorem complexity_le_cost {w : Costs} {f : Fin d → MvPolynomial (Fin n) F} {P : Program F n m}
    {outs : Fin d → Fin m} (h : P.Computes outs f) : complexity w f ≤ P.cost w :=
  Nat.sInf_le ⟨m, P, outs, h, le_rfl⟩

theorem complexity_le_iff {w : Costs} {f : Fin d → MvPolynomial (Fin n) F} {c : ℕ}
    (hne : ∃ c₀, ComputableWithin w f c₀) : complexity w f ≤ c ↔ ComputableWithin w f c := by
  constructor
  · intro hc
    exact ComputableWithin.mono (Nat.sInf_mem hne) hc
  · exact fun h => Nat.sInf_le h

/-- A lower bound on the complexity holds when every program that computes `f` costs at least
`c`, provided some program computes `f`. -/
theorem le_complexity {w : Costs} {f : Fin d → MvPolynomial (Fin n) F} {c : ℕ}
    (hne : ∃ c₀, ComputableWithin w f c₀)
    (h : ∀ m (P : Program F n m) outs, P.Computes outs f → c ≤ P.cost w) : c ≤ complexity w f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne : ComputableWithin w f (complexity w f))
  exact (h m P outs hP).trans hcost

end StraightLine

end OpenTanuki
