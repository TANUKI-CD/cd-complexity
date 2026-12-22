module

public import specs.LoopAlgebras.CentralProduct
public import proofs.LoopAlgebras.Structure
public import Mathlib.Tactic

/-! The literal diagonal-sign quotient, its canonical representatives,
and the multiplicative central-product decomposition. -/

set_option autoImplicit false

public section
namespace MachineProofs.LoopAlgebras.Proofs

theorem central_index_xor : Statements.CentralIndexXor := by
  intro n m p r q s
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [centralIndex, Fin.appendEquiv, xorIndex]

theorem central_cosets : Statements.CentralCosets := by
  intro n m a b
  change centralNormalize n m a = centralNormalize n m b ↔ _
  constructor
  · intro h
    have hi := (centralIndex n m).injective (congrArg Prod.snd h)
    have hs := congrArg Prod.fst h
    refine ⟨Bool.xor b.1.1 a.1.1, ?_⟩
    have hp : b.1.2 = a.1.2 := (congrArg Prod.fst hi).symm
    have hq : b.2.2 = a.2.2 := (congrArg Prod.snd hi).symm
    dsimp [centralNormalize] at hs
    rcases a with ⟨⟨sa,p⟩,⟨ta,q⟩⟩
    rcases b with ⟨⟨sb,r⟩,⟨tb,s⟩⟩
    dsimp at hp hq ⊢
    subst r; subst s
    cases sa <;> cases ta <;> cases sb <;> cases tb <;> simp_all
  · rintro ⟨s,rfl⟩
    rcases a with ⟨⟨a,p⟩,⟨b,q⟩⟩
    cases s <;> cases a <;> cases b <;> rfl

theorem central_coordinate_equivalence : Statements.CentralCoordinateEquivalence := by
  intro n m
  refine ⟨{ toFun := centralCoordinates n m
            invFun := fun a => Quotient.mk _ (centralRepresentative n m a)
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · intro a
    refine Quotient.inductionOn a (fun a => ?_)
    apply Quotient.sound
    change centralNormalize n m (centralRepresentative n m (centralNormalize n m a)) =
      centralNormalize n m a
    simp [centralRepresentative, centralNormalize]
  · rintro ⟨s,p⟩
    change centralNormalize n m (centralRepresentative n m (s,p)) = (s,p)
    simp [centralRepresentative, centralNormalize]

theorem central_quotient_product : Statements.CentralQuotientProduct := by
  intro n m a b
  apply Quotient.sound
  change centralNormalize n m (centralRepresentative n m
    (centralMultiply n m (centralNormalize n m a) (centralNormalize n m b))) = _
  have hn (k : SignedIndex (n+m)) : centralNormalize n m (centralRepresentative n m k) = k := by
    simp [centralNormalize, centralRepresentative]
  rw [hn]
  rcases a with ⟨⟨sa,p⟩,⟨ta,q⟩⟩
  rcases b with ⟨⟨sb,r⟩,⟨tb,s⟩⟩
  simp only [centralMultiply, signedMultiplyWith, centralNormalize, centralTwist,
    Equiv.symm_apply_apply, signedMultiply]
  rw [central_index_xor]
  congr 1
  cases sa <;> cases ta <;> cases sb <;> cases tb <;>
    cases twist n p r <;> cases twist m q s <;> rfl

theorem central_order : Statements.CentralOrder := by
  intro n m
  obtain ⟨E,_,_⟩ := central_coordinate_equivalence n m
  rw [Nat.card_congr E]
  simp [SignedIndex, Index, Nat.card_eq_fintype_card, pow_add]

universe u
variable {R : Type u} [CommRing R]

theorem twisted_decomposition_multiplicative : Statements.TwistedDecompositionMultiplicative (R := R) := by
  intro l σ x y
  have hpos (k : Index l) : loopProductWith σ x y (false,k) =
      ∑ p : Index l, ∑ q : Index l, if xorIndex p q = k then
        (if σ p q then x (false,p)*y (true,q)+x (true,p)*y (false,q)
         else x (false,p)*y (false,q)+x (true,p)*y (true,q)) else 0 := by
    simp only [loopProductWith, Fintype.sum_prod_type, Fintype.sum_bool,
      Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    cases hs : σ p q <;> by_cases hi : xorIndex p q = k <;>
      simp [signedMultiplyWith,hs,hi]; ring
  have hneg (k : Index l) : loopProductWith σ x y (true,k) =
      ∑ p : Index l, ∑ q : Index l, if xorIndex p q = k then
        (if σ p q then x (false,p)*y (false,q)+x (true,p)*y (true,q)
         else x (false,p)*y (true,q)+x (true,p)*y (false,q)) else 0 := by
    simp only [loopProductWith, Fintype.sum_prod_type, Fintype.sum_bool,
      Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    cases hs : σ p q <;> by_cases hi : xorIndex p q = k <;>
      simp [signedMultiplyWith,hs,hi]; ring
  constructor <;> funext k
  · change loopProductWith σ x y (false,k) + loopProductWith σ x y (true,k) = _
    rw [hpos,hneg]
    simp only [xorProduct,quotientCoordinates,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    cases hs : σ p q <;> by_cases hi : xorIndex p q = k <;> simp [hi] <;> ring
  · change loopProductWith σ x y (false,k) - loopProductWith σ x y (true,k) = _
    rw [hpos,hneg]
    simp only [coordinateProductWith,evaluationCoordinates,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    cases hs : σ p q <;> by_cases hi : xorIndex p q = k <;>
      simp [hi,signCoefficient] <;> ring

theorem central_decomposition : Statements.CentralDecomposition (R := R) := by
  intro half hh n m
  obtain ⟨E,hE,hinv,_⟩ := loop_decomposition_equivalence half hh (n+m)
  refine ⟨E,hE,hinv,?_⟩
  intro x y
  rw [hE,hE,hE]
  exact Prod.ext (twisted_decomposition_multiplicative (n+m) (centralTwist n m) x y).1
    (twisted_decomposition_multiplicative (n+m) (centralTwist n m) x y).2

end MachineProofs.LoopAlgebras.Proofs
