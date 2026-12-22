module

public import specs.«2609.11588».Main
public import specs.«2609.11588».Coefficients
public import specs.LoopAlgebras.Main
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The fixed quadratic coefficient algebra for the standard tower

Source: `sources/quasilinear-loop-algebras/main.tex`, the paragraph
immediately before Algorithm `alg:loop`: `S=R[t]/(t²+1)`, its two
coordinate projections, and its three-product multiplication formula.
`QuadraticAlgebra R (-1) 0` is Mathlib's concrete two-coordinate model
of this quotient, valid for every commutative ring, including rings with
zero divisors. Its agreement with the literal polynomial quotient,
including its generator and basis `{1,ι}`, is stated explicitly below.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

universe u
variable {R : Type u} [CommRing R]

/-- The source's fixed algebra `S=R[t]/(t²+1)`, in its explicit
two-coordinate representation. Mathlib provides its commutative ring,
`R`-algebra, and finite-module structures. -/
abbrev LoopCoefficientAlgebra (R : Type u) [CommRing R] := QuadraticAlgebra R (-1) 0

/-- The source's defining polynomial t²+1 over the base ring. -/
noncomputable def loopCoefficientPolynomial (R : Type u) [CommRing R] : Polynomial R :=
  Polynomial.X ^ 2 + 1

/-- The literal source quotient R[t]/(t²+1). Mathlib's
AdjoinRoot is defined as Polynomial R modulo the ideal generated
by the displayed polynomial. -/
abbrev LoopCoefficientQuotient (R : Type u) [CommRing R] :=
  AdjoinRoot (loopCoefficientPolynomial R)

/-- The residue class of t in the literal polynomial quotient. -/
noncomputable def loopCoefficientQuotientRoot : LoopCoefficientQuotient R :=
  AdjoinRoot.root (loopCoefficientPolynomial R)

/-- The common square root `ρ_k=ι` of every standard parameter `μ_k=-1`. -/
def loopCoefficientRoot : LoopCoefficientAlgebra R := QuadraticAlgebra.omega

/-- The projection onto `1`, denoted `π` or `π₀` in the sources. -/
def loopCoefficientReal : LoopCoefficientAlgebra R →ₗ[R] R := QuadraticAlgebra.reₗ (-1) 0

/-- The projection onto `ι`, denoted `π₁` in the one-call root formula. -/
def loopCoefficientImaginary : LoopCoefficientAlgebra R →ₗ[R] R := QuadraticAlgebra.imₗ (-1) 0

namespace Statements

/-- The finite quadratic algebra has the required square root and
the two projections required by Corollary `cor:one-call` of `2609.11588`. -/
abbrev LoopCoefficientProperties : Prop :=
  loopCoefficientRoot (R := R) * loopCoefficientRoot =
    algebraMap R (LoopCoefficientAlgebra R) (-1) ∧
  loopCoefficientReal (R := R) 1 = 1 ∧
  ∀ r s : R,
    loopCoefficientReal (algebraMap R (LoopCoefficientAlgebra R) r +
      loopCoefficientRoot * algebraMap R (LoopCoefficientAlgebra R) s) = r ∧
    loopCoefficientImaginary (algebraMap R (LoopCoefficientAlgebra R) r +
      loopCoefficientRoot * algebraMap R (LoopCoefficientAlgebra R) s) = s

/-- The defining relation holds for the actual residue class
of t, without a field or irreducibility assumption. -/
abbrev LoopCoefficientQuotientRelation : Prop :=
  loopCoefficientQuotientRoot (R := R) * loopCoefficientQuotientRoot = -1

/-- The literal source quotient and the two-coordinate algebra
are isomorphic as unital R-algebras. The isomorphism carries
the residue class of t to ι and preserves both source coordinates. -/
abbrev LoopCoefficientQuotientEquivalence : Prop :=
  ∃ E : LoopCoefficientQuotient R ≃ₐ[R] LoopCoefficientAlgebra R,
    E loopCoefficientQuotientRoot = loopCoefficientRoot ∧
    ∀ r s : R,
      E (algebraMap R (LoopCoefficientQuotient R) r +
        algebraMap R (LoopCoefficientQuotient R) s * loopCoefficientQuotientRoot) =
      algebraMap R (LoopCoefficientAlgebra R) r +
        algebraMap R (LoopCoefficientAlgebra R) s * loopCoefficientRoot

/-- The source basis {1,ι} is a basis of the actual quotient,
not only of its two-coordinate model. This holds over every
commutative base ring and requires no invertibility of two. -/
abbrev LoopCoefficientQuotientBasis : Prop :=
  ∃ b : Module.Basis (Fin 2) R (LoopCoefficientQuotient R),
    b 0 = 1 ∧ b 1 = loopCoefficientQuotientRoot

/-- The displayed three-product formula before Algorithm `alg:loop`.
The only variable products in `R` are `a₁b₁`, `a₂b₂`, and
`(a₁+a₂)(b₁+b₂)`; the algebra factors multiplying them are fixed. -/
abbrev LoopCoefficientThreeProducts : Prop := ∀ a₁ a₂ b₁ b₂ : R,
  (algebraMap R (LoopCoefficientAlgebra R) a₁ +
    algebraMap R (LoopCoefficientAlgebra R) a₂ * loopCoefficientRoot) *
  (algebraMap R (LoopCoefficientAlgebra R) b₁ +
    algebraMap R (LoopCoefficientAlgebra R) b₂ * loopCoefficientRoot) =
  algebraMap R (LoopCoefficientAlgebra R) (a₁ * b₁) * (1 - loopCoefficientRoot) +
  algebraMap R (LoopCoefficientAlgebra R) (a₂ * b₂) * (-1 - loopCoefficientRoot) +
  algebraMap R (LoopCoefficientAlgebra R) ((a₁ + a₂) * (b₁ + b₂)) * loopCoefficientRoot

/-- The standard-tower instance of the counted Cayley–Dickson
subroutine used by Algorithm `alg:loop`. Its constants are uniform in `n`. -/
abbrev StandardCDResources : Prop := IsUnit (2 : R) →
  ∃ C_time C_space : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ p : Arithmetic.Program R (Bool × Index n) (Index n),
      p.Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
        (fun i => input (false, i)) (fun i => input (true, i))) ∧
      p.SeparatedProducts ∧ p.cost ≤ C_time * n * 2 ^ n ∧
      p.auxiliaryStorage ≤ C_space * 2 ^ n

/-- The reduction cited immediately before Algorithm `alg:loop`:
the general Cayley–Dickson resource theorem applies to every standard
tower using this one fixed quadratic algebra. The implication keeps
that resource theorem explicit as the independently proved input. -/
abbrev StandardCDFromGeneral : Prop :=
  CayleyDickson.Statements.QuasilinearMultiplication (R := R) (LoopCoefficientAlgebra R) →
    StandardCDResources (R := R)

end Statements
end MachineProofs.LoopAlgebras
