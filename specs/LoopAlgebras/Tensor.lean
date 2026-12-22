module

public import specs.LoopAlgebras.CentralProduct
public import specs.Arithmetic.CoefficientExtension
public import specs.«2609.11588».CoordinateModules
public import specs.«2609.11588».Bilinear
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Genuine tensor products and ordered coefficient extension

Source: `sources/quasilinear-loop-algebras/main.tex`, equation
`eq:central-tensor-product` and Lemma `lem:coefficient-extension`.
The tensor products here are Mathlib's module tensor products. Their
products are `TensorProduct.map₂` of the two supplied bilinear products,
which imposes no associativity or commutativity on either factor.
-/

set_option autoImplicit false

@[expose] public section
namespace MachineProofs.LoopAlgebras
universe u v w
variable {R : Type u} [CommRing R]

/-- The source's literal `A_n ⊗_R A_m`, before choosing coordinates. -/
abbrev CentralTensor (R : Type u) [CommRing R] (n m : ℕ) :=
  TensorProduct R (CayleyDickson.Coordinates R n) (CayleyDickson.Coordinates R m)

/-- Standard tensor basis `ξ_(p,q)=e_p⊗e_q`. -/
noncomputable def centralTensorBasis (R : Type u) [CommRing R] (n m : ℕ) :
    Module.Basis (Index n × Index m) R (CentralTensor R n m) :=
  (CayleyDickson.coordinateModuleBasis R n).tensorProduct (CayleyDickson.coordinateModuleBasis R m)

/-- The canonical flattened coordinates in the tensor basis, with the
same index map `h` as the central-product loop algebra. -/
noncomputable def centralTensorCoordinates (R : Type u) [CommRing R] (n m : ℕ) :
    CentralTensor R n m ≃ₗ[R] CayleyDickson.Coordinates R (n+m) :=
  (centralTensorBasis R n m).equivFun.trans
    (LinearEquiv.funCongrLeft R R (centralIndex n m).symm)

/-- The maps `L̃_i` in the coefficient-extension lemma, on the literal
tensor product; on `a⊗b` this sends the tensor to `L_i(a) • b`. -/
noncomputable def tensorExtendLinear {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (L : A →ₗ[R] R) : TensorProduct R A B →ₗ[R] B :=
  (TensorProduct.lid R B).toLinearMap.comp (TensorProduct.map L LinearMap.id)

namespace Statements

/-- Theorem `thm:central-decomposition` on the genuine tensor product,
with `E = (κ_{n,m}, ε_{n,m})` given by equation `eq:central-split`.
The two bilinear factor maps are existentially supplied with proofs of
their CD meaning, so no multiplication or literature premise is assumed. -/
abbrev CentralTensorDecomposition : Prop := ∀ half : R, half*2=1 → ∀ n m,
  ∃ (f : CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n)
    (g : CayleyDickson.Coordinates R m →ₗ[R] CayleyDickson.Coordinates R m →ₗ[R] CayleyDickson.Coordinates R m)
    (E : CentralLoopCoordinates R n m ≃ₗ[R] (CayleyDickson.Coordinates R (n+m) × CentralTensor R n m)),
  (∀ a b, f a b = CayleyDickson.multiply (fun _ => (-1 : R)) n a b) ∧
  (∀ a b, g a b = CayleyDickson.multiply (fun _ => (-1 : R)) m a b) ∧
  (∀ x, E x = (quotientCoordinates x,(centralTensorCoordinates R n m).symm (evaluationCoordinates x))) ∧
  (∀ z, E.symm z = joinCoordinates half z.1 (centralTensorCoordinates R n m z.2)) ∧
  ∀ x y, E (centralLoopProduct n m x y) =
    (xorProduct (n+m) (E x).1 (E y).1,TensorProduct.map₂ f g (E x).2 (E y).2)

/-- The final isomorphism in Theorem `thm:central-decomposition`, with
pointwise multiplication on `R^D` and the genuine signed tensor factor. -/
abbrev CentralDiagonalizedDecomposition : Prop := ∀ half : R, half*2=1 → ∀ n m,
  ∃ (f : CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n)
    (g : CayleyDickson.Coordinates R m →ₗ[R] CayleyDickson.Coordinates R m →ₗ[R] CayleyDickson.Coordinates R m)
    (E : CentralLoopCoordinates R n m ≃ₗ[R] (CayleyDickson.Coordinates R (n+m) × CentralTensor R n m)),
  (∀ a b, f a b = CayleyDickson.multiply (fun _ => (-1 : R)) n a b) ∧
  (∀ a b, g a b = CayleyDickson.multiply (fun _ => (-1 : R)) m a b) ∧
  (∀ x, E x = (hadamard (n+m) (quotientCoordinates x),
    (centralTensorCoordinates R n m).symm (evaluationCoordinates x))) ∧
  (∀ z, E.symm z = joinCoordinates half ((half^(n+m)) • hadamard (n+m) z.1)
    (centralTensorCoordinates R n m z.2)) ∧
  ∀ x y, E (centralLoopProduct n m x y) =
    (coordinateProduct (n+m) (E x).1 (E y).1,TensorProduct.map₂ f g (E x).2 (E y).2)

/-- Lemma `lem:coefficient-extension` in full, on actual tensor products
and for any coefficient module with any bilinear product. -/
abbrev TensorCoefficientExtension {A : Type v} {B : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] : Prop :=
  ∀ (f : A →ₗ[R] A →ₗ[R] A) (β : B →ₗ[R] B →ₗ[R] B)
    (k : ℕ) (L M : Fin k → A →ₗ[R] R) (weights : Fin k → A),
    (∀ a a', f a a' = ∑ i, (L i a * M i a') • weights i) →
    ∀ U V : TensorProduct R A B,
      TensorProduct.map₂ f β U V =
        ∑ i, TensorProduct.tmul R (weights i)
          (β (tensorExtendLinear (L i) U) (tensorExtendLinear (M i) V))

/-- Flattened coordinates of a pure tensor: `a_p b_q` at `h(p,q)`. -/
abbrev CentralTensorPureCoordinates : Prop := ∀ n m (a : CayleyDickson.Coordinates R n)
  (b : CayleyDickson.Coordinates R m) (p : Index n) (q : Index m),
  centralTensorCoordinates R n m (TensorProduct.tmul R a b) (centralIndex n m (p,q)) = a p * b q

/-- The actual tensor product is free on the displayed `D` basis tensors. -/
abbrev CentralTensorBasis : Prop := ∀ n m (p : Index n) (q : Index m),
  centralTensorBasis R n m (p,q) = TensorProduct.tmul R
    (CayleyDickson.coordinateModuleBasis R n p) (CayleyDickson.coordinateModuleBasis R m q)

/-- Equation `eq:central-tensor-product`: the actual tensor product's
bilinear multiplication has exactly the central signed structure constants.
The hypotheses identify the two supplied maps with standard CD products. -/
abbrev CentralTensorProduct : Prop := ∀ n m
  (f : CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n)
  (g : CayleyDickson.Coordinates R m →ₗ[R] CayleyDickson.Coordinates R m →ₗ[R] CayleyDickson.Coordinates R m),
  (∀ a b, f a b = CayleyDickson.multiply (fun _ => (-1 : R)) n a b) →
  (∀ a b, g a b = CayleyDickson.multiply (fun _ => (-1 : R)) m a b) →
  ∀ U V, centralTensorCoordinates R n m (TensorProduct.map₂ f g U V) =
    centralSignedProduct n m (centralTensorCoordinates R n m U) (centralTensorCoordinates R n m V)

/-- The signed-component coordinate formula is obtained by extending
the outer CD multiplication to ordered rows with the inner CD product. -/
abbrev CentralSignedExtension : Prop := ∀ n m
  (f : CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n →ₗ[R] CayleyDickson.Coordinates R n)
  (g : CayleyDickson.Coordinates R m →ₗ[R] CayleyDickson.Coordinates R m →ₗ[R] CayleyDickson.Coordinates R m),
  (∀ a b, f a b = CayleyDickson.multiply (fun _ => (-1 : R)) n a b) →
  (∀ a b, g a b = CayleyDickson.multiply (fun _ => (-1 : R)) m a b) →
  ∀ U V k,
    Arithmetic.extendBilinear g (fun a b => f a b)
      (fun p q => U (centralIndex n m (p,q)))
      (fun p q => V (centralIndex n m (p,q)))
      ((centralIndex n m).symm k).1 ((centralIndex n m).symm k).2 =
    centralSignedProduct n m U V k

end Statements
end MachineProofs.LoopAlgebras
