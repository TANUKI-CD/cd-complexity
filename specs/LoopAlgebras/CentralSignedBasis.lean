module

public import specs.LoopAlgebras.Tensor
public import specs.LoopAlgebras.SignedLoop
public import specs.«2609.11588».StandardBasisGeometry

/-!
# The central product as signed basis tensors

Source: `sources/quasilinear-loop-algebras/main.tex`, Section 3.1
(`The central product`), Definition `def:central-product` and the
paragraph after it.

The source defines `Q_n * Q_m` as the set of the `2D` signed basis
tensors `±e_p ⊗ e_q` in `A_n(ℤ) ⊗_ℤ A_m(ℤ)` with the product of the
tensor product algebra. Its elements are indexed by signed words
`(s, h(p,q))`, and `integerCentralBasis` is the corresponding tensor.
The statements below identify these tensors with the signed indices
and the product `centralMultiply`, which defines the loop algebra
`R[Q_n * Q_m]` (`centralLoopProduct`), and record the other claims of
the paragraph: the product map from `Q_n × Q_m`, its fibers, the order
`2D`, the interchange isomorphism, and the centre `{±1}` of `Q_n` for
`n ≥ 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.LoopAlgebras

open TensorProduct

/-- Definition `def:central-product`: the signed basis tensor
`(-1)^s e_p ⊗ e_q` in `A_n(ℤ) ⊗_ℤ A_m(ℤ)`, for the signed word
`(s, h(p,q))`. -/
noncomputable def integerCentralBasis (n m : ℕ) (a : SignedIndex (n + m)) :
    CentralTensor ℤ n m :=
  let pq := (centralIndex n m).symm a.2
  if a.1 then -(integerBasis n pq.1 ⊗ₜ[ℤ] integerBasis m pq.2)
  else integerBasis n pq.1 ⊗ₜ[ℤ] integerBasis m pq.2

/-- The map `(x, y) ↦ x ⊗ y` from `Q_n × Q_m` to `Q_n * Q_m`, on the
signed basis elements of the two factors. -/
noncomputable def integerTensorOfPair (n m : ℕ) (a : SignedIndex n × SignedIndex m) :
    CentralTensor ℤ n m :=
  integerSignedBasis n a.1 ⊗ₜ[ℤ] integerSignedBasis m a.2

/-- The interchange `x ⊗ y ↦ y ⊗ x`, on signed words. -/
def centralInterchange (n m : ℕ) (a : SignedIndex (n + m)) : SignedIndex (m + n) :=
  (a.1, centralIndex m n (((centralIndex n m).symm a.2).2, ((centralIndex n m).symm a.2).1))

namespace Statements

/-- Definition `def:central-product`: the `2D` signed basis tensors are
distinct, and their products in `A_n(ℤ) ⊗_ℤ A_m(ℤ)`, whose
multiplication `f ⊗ g` is that of the tensor product algebra, are the
signed basis tensors given by `centralMultiply`. -/
abbrev CentralSignedBasisRule : Prop := ∀ n m : ℕ,
  Function.Injective (integerCentralBasis n m) ∧
  ∀ (f : CayleyDickson.Coordinates ℤ n →ₗ[ℤ] CayleyDickson.Coordinates ℤ n →ₗ[ℤ]
      CayleyDickson.Coordinates ℤ n)
    (g : CayleyDickson.Coordinates ℤ m →ₗ[ℤ] CayleyDickson.Coordinates ℤ m →ₗ[ℤ]
      CayleyDickson.Coordinates ℤ m),
    (∀ a b, f a b = CayleyDickson.multiply (fun _ => (-1 : ℤ)) n a b) →
    (∀ a b, g a b = CayleyDickson.multiply (fun _ => (-1 : ℤ)) m a b) →
    ∀ a b : SignedIndex (n + m),
      TensorProduct.map₂ f g (integerCentralBasis n m a) (integerCentralBasis n m b) =
        integerCentralBasis n m (centralMultiply n m a b)

/-- The paragraph after Definition `def:central-product`: the map
`(x, y) ↦ x ⊗ y` from `Q_n × Q_m` onto `Q_n * Q_m` preserves products,
and `x ⊗ y = x' ⊗ y'` exactly when `(x',y') ∈ {(x,y), (-x,-y)}`. -/
abbrev CentralPairMap : Prop := ∀ n m : ℕ,
  (∀ a : SignedIndex n × SignedIndex m,
    integerTensorOfPair n m a = integerCentralBasis n m (centralNormalize n m a)) ∧
  (∀ a b : SignedIndex n × SignedIndex m,
    centralNormalize n m (signedMultiply n a.1 b.1, signedMultiply m a.2 b.2) =
      centralMultiply n m (centralNormalize n m a) (centralNormalize n m b)) ∧
  (∀ a b : SignedIndex n × SignedIndex m,
    integerTensorOfPair n m a = integerTensorOfPair n m b ↔
      b = a ∨ b = ((!a.1.1, a.1.2), (!a.2.1, a.2.2)))

/-- The order of `Q_n * Q_m` is `2D`. -/
abbrev CentralSignedOrder : Prop := ∀ n m : ℕ,
  Fintype.card (SignedIndex (n + m)) = 2 * (2 ^ n * 2 ^ m)

/-- The interchange `(x, y) ↦ (y, x)` induces an isomorphism
`Q_n * Q_m ≅ Q_m * Q_n`. -/
abbrev CentralInterchangeIsomorphism : Prop := ∀ n m : ℕ,
  Function.Bijective (centralInterchange n m) ∧
  ∀ a b : SignedIndex (n + m), centralInterchange n m (centralMultiply n m a b) =
    centralMultiply m n (centralInterchange n m a) (centralInterchange n m b)

/-- For `n ≥ 2`, the elements of `Q_n` commuting with all of `Q_n` are
`±1`, so `{±1}` is the common centre used by the central product. -/
abbrev SignedLoopCenter : Prop := ∀ n : ℕ, 2 ≤ n → ∀ a : SignedIndex n,
  (∀ b : SignedIndex n, signedMultiply n a b = signedMultiply n b a) ↔ a.2 = indexZero n

end Statements
end MachineProofs.LoopAlgebras
