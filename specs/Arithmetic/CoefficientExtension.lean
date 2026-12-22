module

public import specs.Arithmetic.Bilinear

/-!
# Ordered coefficient extension of separated scalar programs

Source: `sources/quasilinear-loop-algebras/main.tex`, Lemma
`lem:coefficient-extension` and the scalar schedule preceding Algorithm
`alg:signed`. The coefficient module needs only a bilinear product.
Neither associativity, commutativity, nor a multiplicative identity is used.
Constant assignments are normalized to zero; the constant part of every
register function is removed. Separated product operands are linear, so
this normalization preserves every bilinear output and every product's order.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.Arithmetic
universe u v w z t
variable {R : Type u} [CommRing R] {I : Type v} [Fintype I] [DecidableEq I]
variable {B : Type t} [AddCommGroup B] [Module R B]

/-- Evaluation of a scalar register function at a fixed pair of operands. -/
def pairEvaluation (x y : I → R) : PairFunction R I →ₗ[R] R where
  toFun f := f x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension of a scalar linear form to coefficient-valued rows,
the maps `L̃_i,M̃_i` in Lemma `lem:coefficient-extension`. -/
def extendLinear (L : (I → R) →ₗ[R] R) (U : I → B) : B :=
  ∑ i, L (Pi.single i 1) • U i

/-- Canonical extension of the unary and mixed coefficients of a register.
Its constant coefficient is discarded. For bilinear outputs only the last
sum survives. This also handles scalar schedules containing constant loads. -/
def extendRegister (β : B →ₗ[R] B →ₗ[R] B) (U V : I → B) : PairFunction R I →ₗ[R] B :=
  (∑ i, (pairEvaluation (R := R) (Pi.single i 1) 0 - pairEvaluation (R := R) 0 0).smulRight (U i)) +
  (∑ i, (pairEvaluation (R := R) 0 (Pi.single i 1) - pairEvaluation (R := R) 0 0).smulRight (V i)) +
  ∑ i, ∑ j, (pairEvaluation (R := R) (Pi.single i 1) (Pi.single j 1) -
    pairEvaluation (R := R) (Pi.single i 1) 0 - pairEvaluation (R := R) 0 (Pi.single j 1) +
    pairEvaluation (R := R) 0 0).smulRight (β (U i) (V j))

/-- Coefficient extension of an arbitrary scalar bilinear map, in its
standard basis. The order of the two arguments of `β` is fixed. -/
def extendBilinear {O : Type w} (β : B →ₗ[R] B →ₗ[R] B)
    (f : (I → R) → (I → R) → O → R) (U V : I → B) : O → B :=
  fun o => ∑ i, ∑ j, f (Pi.single i 1) (Pi.single j 1) o • β (U i) (V j)

/-- One scalar instruction acting on coefficient-valued registers.
Fixed multipliers act through the module structure; variable products use
the supplied ordered bilinear product; constant loads become zero. -/
def Instruction.coefficientStep {S : Type w} {K : Type z} [DecidableEq S]
    (constants : K → R) (β : B →ₗ[R] B →ₗ[R] B) (state : (Bool × I) ⊕ S → B) :
    Instruction (Bool × I) S K → ((Bool × I) ⊕ S → B)
  | .constant d _ => Function.update state (.inr d) 0
  | .copy d a => Function.update state (.inr d) (state a)
  | .add d a b => Function.update state (.inr d) (state a + state b)
  | .subtract d a b => Function.update state (.inr d) (state a - state b)
  | .multiply d a b => Function.update state (.inr d) (β (state a) (state b))
  | .scale d c a => Function.update state (.inr d) (constants c • state a)

/-- The original scalar schedule evaluated with coefficient-valued registers. -/
def Schedule.coefficientExecute {S : Type w} {K : Type z} [DecidableEq S]
    (constants : K → R) (β : B →ₗ[R] B →ₗ[R] B)
    (code : Schedule (Bool × I) S K) (state : (Bool × I) ⊕ S → B) :
    (Bool × I) ⊕ S → B := code.foldl (Instruction.coefficientStep constants β) state

/-- Algorithm `alg:signed` at the row level, before expansion of each row
operation into scalar instructions. Writable rows start at zero. -/
def Program.coefficientRun {O : Type w} [DecidableEq O]
    (p : Program R (Bool × I) O) (β : B →ₗ[R] B →ₗ[R] B) (U V : I → B) : O → B :=
  fun o => Schedule.coefficientExecute p.constants β p.code
    (Sum.elim (fun j => if j.1 then V j.2 else U j.2) (fun _ => 0)) (.inr (.inl o))

namespace Statements

/-- The displayed coefficient-extension identity, in standard coordinates.
It applies to every finite bilinear identity, with no algebra laws on `B`. -/
abbrev CoefficientExtensionIdentity : Prop :=
  ∀ (β : B →ₗ[R] B →ₗ[R] B) {O : Type w} {K : Type z} [Fintype K]
    (f : (I → R) → (I → R) → O → R)
    (L M : K → (I → R) →ₗ[R] R) (weights : K → O → R),
    (∀ x y o, f x y o = ∑ k, (L k x * M k y) * weights k o) →
    ∀ U V o, extendBilinear β f U V o =
      ∑ k, weights k o • β (extendLinear (L k) U) (extendLinear (M k) V)

/-- A first-operand linear register extends to the corresponding row form. -/
abbrev ExtendRegisterLeft : Prop := ∀ (β : B →ₗ[R] B →ₗ[R] B) (U V : I → B)
  (L : (I → R) →ₗ[R] R), extendRegister β U V (fun x _ => L x) = extendLinear L U

/-- A second-operand linear register extends to the corresponding row form. -/
abbrev ExtendRegisterRight : Prop := ∀ (β : B →ₗ[R] B →ₗ[R] B) (U V : I → B)
  (M : (I → R) →ₗ[R] R), extendRegister β U V (fun _ y => M y) = extendLinear M V

/-- Ordered products of the two linear forms extend through any bilinear `β`. -/
abbrev ExtendRegisterProduct : Prop := ∀ (β : B →ₗ[R] B →ₗ[R] B) (U V : I → B)
  (L M : (I → R) →ₗ[R] R),
  extendRegister β U V (fun x y => L x * M y) =
    β (extendLinear L U) (extendLinear M V)

/-- The coefficient interpretation commutes with each separated scalar
instruction, including constant removal and fixed multipliers. -/
abbrev CoefficientInstructionCorrect {S : Type w} {K : Type z} [DecidableEq S] : Prop :=
  ∀ (constants : K → R) (β : B →ₗ[R] B →ₗ[R] B) (U V : I → B)
    (states : (Bool × I) ⊕ S → PairFunction R I) (op : Instruction (Bool × I) S K),
    (∀ d a b, op = .multiply d a b → ∃ L M : (I → R) →ₗ[R] R,
      states a = (fun x _ => L x) ∧ states b = (fun _ y => M y)) →
    ∀ r, extendRegister β U V (fun x y => Instruction.step constants (fun a => states a x y) op r) =
      Instruction.coefficientStep constants β (fun a => extendRegister β U V (states a)) op r

/-- The coefficient interpretation holds at every actual program prefix,
including input registers and zero-initialized writable registers. -/
abbrev CoefficientPrefixCorrect {O : Type w} [DecidableEq O] : Prop :=
  ∀ (p : Program R (Bool × I) O), p.SeparatedProducts →
    ∀ (β : B →ₗ[R] B →ₗ[R] B) (U V : I → B) k, k ≤ p.code.length → ∀ r,
      Schedule.coefficientExecute p.constants β (p.code.take k)
        (Sum.elim (fun j => if j.1 then V j.2 else U j.2) (fun _ => 0)) r =
      extendRegister β U V (p.registerFunction k r)

/-- Actual execution of a separated scalar program extends its bilinear
output. The instruction list, product order, and number of operations are
preserved; no dense evaluation of the extracted forms is performed. -/
abbrev CoefficientProgramCorrect {O : Type w} [DecidableEq O] : Prop :=
  ∀ (p : Program R (Bool × I) O), p.SeparatedProducts →
    ∀ (f : (I → R) →ₗ[R] (I → R) →ₗ[R] (O → R)),
      p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) →
    ∀ (β : B →ₗ[R] B →ₗ[R] B) U V,
      p.coefficientRun β U V = extendBilinear β (fun x y => f x y) U V

end Statements
end MachineProofs.Arithmetic
