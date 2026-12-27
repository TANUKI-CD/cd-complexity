-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.FiniteFourier.Transform
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basic

-- OAI/LinearAlgebra/FiniteFourier/BatchedGram.lean
section

/-! # The Gram matrix of the doubled Fourier list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Matrix

variable {K : Type*} [Field K] {R C : Type*} [Fintype R] [DecidableEq R]

/-- Pairing two copies of the list of input and output columns produces both
orientations of the Fourier matrix in its off-diagonal blocks. -/
theorem augmented_gram (H : Matrix R C K) :
    (Matrix.fromCols 1 H)ᵀ * Matrix.fromCols 1 H =
      Matrix.fromBlocks 1 H Hᵀ (Hᵀ * H) := by
  simp [Matrix.transpose_fromCols]

/-- Fourier orthogonality gives a permutation of the point labels in the lower
diagonal block. The bilinear pairing works in any admissible characteristic. -/
theorem fourier_gram_entry (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : Admissible G K) (x y : G) :
    ((fourierMatrix G K)ᵀ * fourierMatrix G K) x y =
      if -x = y then (Fintype.card G : K) else 0 := by
  have h := congrFun (congrFun (inverse_mul_fourier G K a) (-x)) y
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [inverseFourierMatrix, fourierMatrix, Matrix.of_apply, neg_neg, mul_assoc,
    ← Finset.mul_sum] at h
  rw [Matrix.mul_apply]
  change (∑ χ : Character G K, (χ (.ofAdd x) : K) * (χ (.ofAdd y) : K)) = _
  have hn := a.1
  split_ifs at h ⊢ with heq
  · calc
      _ = (Fintype.card G : K) * ((Fintype.card G : K)⁻¹ *
        ∑ χ : Character G K, (χ (.ofAdd x) : K) * (χ (.ofAdd y) : K)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      _ = _ := by rw [h, mul_one]
  · exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hn)

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/CharacterBasis.lean
section

/-!
# Character bases for translations

The positive Fourier transform diagonalizes every additive translation of a finite abelian
group. A symmetric identification of a group with its character group lets the same character
table act with either register as control in the two-phase construction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable (G K : Type*) [AddCommGroup G] [Field K] [Fintype G]

/-- Fourier change of coordinates between the standard basis and the character basis. -/
def fourierEquiv (h : Admissible G K) : (G → K) ≃ₗ[K] (Character G K → K) :=
  { (fourierMatrix G K).mulVecLin with
    invFun := inverseTransform G K
    left_inv := inverseTransform_transform G K h
    right_inv := transform_inverseTransform G K h }

/-- In coordinates the translation sending the standard vector at `y` to the vector at
`y + x` pulls a coefficient function back along subtraction of `x`. -/
def translate (x : G) : (G → K) ≃ₗ[K] (G → K) :=
  LinearEquiv.funCongrLeft K K (Equiv.subRight x)

omit [Fintype G] in
@[simp] theorem translate_apply (x : G) (v : G → K) (y : G) :
    translate G K x v y = v (y - x) := rfl

/-- All translations are diagonal in Fourier coordinates, with nonzero character eigenvalues. -/
theorem fourierEquiv_translate (h : Admissible G K) (x : G) (v : G → K) (χ : Character G K) :
    fourierEquiv G K h (translate G K x v) χ =
      (χ (Multiplicative.ofAdd x) : K) * fourierEquiv G K h v χ := by
  change (∑ g : G, (χ (Multiplicative.ofAdd g) : K) * v (g - x)) = _ * ∑ g : G, _ * v g
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun g : G => (χ (Multiplicative.ofAdd g) : K) * v (g - x))]
  simp [fourierMatrix, Finset.mul_sum, mul_left_comm, mul_comm]

/-- The inverse Fourier images of the standard vectors form the simultaneous eigenbasis. -/
def characterBasis (h : Admissible G K) : Module.Basis (Character G K) K (G → K) :=
  (Pi.basisFun K (Character G K)).map (fourierEquiv G K h).symm

/-- The basis vector indexed by a character is its negative-character column divided by the group order. -/
theorem characterBasis_apply (h : Admissible G K) (χ : Character G K) (g : G) :
    characterBasis G K h χ g =
      (Fintype.card G : K)⁻¹ * (χ (Multiplicative.ofAdd (-g)) : K) := by
  classical
  change inverseTransform G K (Pi.basisFun K (Character G K) χ) g = _
  rw [inverseTransform_apply]
  simp [Pi.basisFun_apply, Pi.single_apply]

/-- The eigenvalue of translation by `x` on a character column is the character evaluated at `x`. -/
theorem translate_characterBasis (h : Admissible G K) (x : G) (χ : Character G K) :
    translate G K x (characterBasis G K h χ) =
      (χ (Multiplicative.ofAdd x) : K) • characterBasis G K h χ := by
  funext g
  simp [characterBasis_apply, sub_eq_add_neg, mul_left_comm]

private theorem primitiveRoot_of_separates (hsep : ∀ x y : Multiplicative G,
    (∀ χ : Character G K, χ x = χ y) → x = y) :
    ∃ ζ : K, IsPrimitiveRoot ζ (AddMonoid.exponent G) := by
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent
    (G := Multiplicative G) Monoid.ExponentExists.of_finite
  let E : Character G K →* Kˣ := MonoidHom.eval g
  have : Finite E.range := Finite.of_surjective E.rangeRestrict E.rangeRestrict_surjective
  obtain ⟨z, hz⟩ := Monoid.exists_orderOf_eq_exponent
    (G := E.range) Monoid.ExponentExists.of_finite
  refine ⟨((z : Kˣ) : K), IsPrimitiveRoot.coe_units_iff.mpr
    (IsPrimitiveRoot.coe_submonoidClass_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr ?_))⟩
  change orderOf z = Monoid.exponent (Multiplicative G)
  rw [← hg, hz]
  apply Nat.dvd_antisymm
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun a => Subtype.ext ?_
    obtain ⟨χ, hχ⟩ := MonoidHom.mem_range.mp a.2
    change (a : Kˣ) ^ orderOf g = 1
    change χ g = (a : Kˣ) at hχ
    rw [← hχ, ← map_pow, pow_orderOf_eq_one, map_one]
  · apply orderOf_dvd_of_pow_eq_one
    refine hsep _ _ fun χ => ?_
    rw [map_pow, map_one]
    exact congrArg Subtype.val (Monoid.pow_exponent_eq_one (E.rangeRestrict χ))

/-- The splitting-field condition of the paper's introduction is equivalent to the exact
hypotheses of the two-phase lemma: the group order is invertible and the field affords every
character. An invertible Fourier matrix separates group elements. Evaluating all characters
at an element of maximal order then gives a group of values having that same exponent. -/
theorem admissible_iff_card_character : Admissible G K ↔
    (Fintype.card G : K) ≠ 0 ∧ Fintype.card (Character G K) = Fintype.card G := by
  classical
  refine ⟨fun h => ⟨h.1, card_character G K h⟩, ?_⟩
  rintro ⟨hN, hcard⟩
  refine ⟨hN, primitiveRoot_of_separates G K ?_⟩
  have hright : inverseFourierMatrix G K * fourierMatrix G K = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp
      (fourier_mul_inverse_of_card_ne_zero G K hN)
  have hinj : Function.Injective (fourierMatrix G K).mulVec := by
    intro u v huv
    have heq := congrArg (inverseFourierMatrix G K).mulVec huv
    simpa only [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec] using heq
  intro x y hxy
  apply (Matrix.mulVec_injective_iff.mp hinj).injective (a₁ := x.toAdd) (a₂ := y.toAdd)
  exact funext fun χ => congrArg Units.val (hxy χ)

private theorem cyclic_pairing_symmetric {A B : Type*} [CommGroup A] [IsCyclic A]
    [CommGroup B] (E : A ≃* (A →* B)) (x y : A) : E x y = E y x := by
  obtain ⟨a, h⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨i, rfl⟩ := h x
  obtain ⟨j, rfl⟩ := h y
  simp [← zpow_mul, mul_comm]

/-- On every admissible finite abelian group the character table admits a symmetric
enumeration. On a cyclic factor every isomorphism with its dual gives a symmetric pairing;
taking the product of the factor pairings proves the result for the whole group. -/
theorem exists_symmetric_character_equiv (h : Admissible G K) :
    ∃ e : Multiplicative G ≃* Character G K, ∀ x y : G,
      e (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) =
      e (Multiplicative.ofAdd y) (Multiplicative.ofAdd x) := by
  classical
  let : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨h.2, rootsOfUnity.isCyclic _ _⟩
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite (Multiplicative G)
  let A (i : ι) := Multiplicative (ZMod (n i))
  have (i : ι) : NeZero (n i) := NeZero.of_gt (hn i)
  have (i : ι) : HasEnoughRootsOfUnity K (Nat.card (A i)) := by
    have he : n i = orderOf (e.symm (Pi.mulSingle i (.ofAdd 1))) := by
      simpa only [MulEquiv.orderOf_eq, orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf]
        using (ZMod.addOrderOf_one (n i)).symm
    apply HasEnoughRootsOfUnity.of_dvd K (n := Monoid.exponent (Multiplicative G))
    change Nat.card (Multiplicative (ZMod (n i))) ∣ _
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, he]
    exact Monoid.order_dvd_exponent (e.symm (Pi.mulSingle i (.ofAdd 1)))
  let E (i : ι) : A i ≃* (A i →* Kˣ) := (IsCyclic.monoidHom_equiv_self (A i) K).some.symm
  let toDual := ((MulEquiv.piCongrRight E).trans (Pi.monoidHomMulEquiv A Kˣ).symm).trans
    e.symm.monoidHomCongrLeft
  refine ⟨e.trans toDual, fun x y => ?_⟩
  change ((∏ i, (E i (e (.ofAdd x) i)).comp (Pi.evalMonoidHom A i)) (e (.ofAdd y))) =
    ((∏ i, (E i (e (.ofAdd y) i)).comp (Pi.evalMonoidHom A i)) (e (.ofAdd x)))
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  exact Finset.prod_congr rfl fun i _ => cyclic_pairing_symmetric (E i) _ _

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/Swap.lean
section

/-!
# Two character-table phases implement a weighted swap

A state is its coefficient function on the ordered pair of register labels.
Each local map below is a product of two invertible changes of coordinates.
The controlled phase acts diagonally by the entries of its matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

variable {G K : Type*} [Field K]

/-- Apply a change of coordinates to the first register. -/
def onFirst (Q : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) (p : G × G) : K :=
  Q (fun x ↦ v (x, p.2)) p.1

/-- Apply a change of coordinates to the second register. -/
def onSecond (Q : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) (p : G × G) : K :=
  Q (fun y ↦ v (p.1, y)) p.2

/-- The product of independent maps on the two registers. -/
def localProduct (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) : G × G → K :=
  onSecond B (onFirst A v)

/-- The controlled diagonal phase of a matrix. -/
def controlledPhase (M : Matrix G G K) (v : G × G → K) (p : G × G) : K :=
  M p.1 p.2 * v p

/-- Two occurrences of the indicated phase, interleaved with local products,
send each standard basis vector to a nonzero multiple of its swapped vector. -/
def TwoPhasesGiveWeightedSwap (M : Matrix G G K) : Prop :=
  ∃ (A₀ B₀ A₁ B₁ A₂ B₂ : (G → K) ≃ₗ[K] (G → K)) (w : G × G → Kˣ),
    ∀ (v : G × G → K) (p : G × G),
      localProduct A₂ B₂ (controlledPhase M
        (localProduct A₁ B₁ (controlledPhase M (localProduct A₀ B₀ v)))) p =
        (w p : K) * v p.swap

variable [Fintype G]

/-- Product maps acting on different registers commute. -/
theorem onSecond_onFirst (A B : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    onSecond B (onFirst A v) = onFirst A (onSecond B v) := by
  classical
  have applyMatrix (Q : (G → K) ≃ₗ[K] (G → K)) (u : G → K) (i : G) :
      Q u i = ∑ j, Q.toLinearMap.toMatrix' i j * u j :=
    congrFun (LinearMap.toMatrix'_mulVec Q.toLinearMap u).symm i
  funext p
  simp only [onFirst, onSecond, applyMatrix A, applyMatrix B, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

variable [AddCommGroup G]

omit [Fintype G] in
private theorem controlledAddition (Q : (G → K) ≃ₗ[K] (G → K)) (M : Matrix G G K)
    (hQ : ∀ (s : G) (u : G → K) y, Q (translate G K s u) y = M s y * Q u y)
    (v : G × G → K) :
    onSecond Q.symm (controlledPhase M (onSecond Q v)) = fun p ↦ v (p.1, p.2 - p.1) := by
  funext p
  have he := funext (hQ p.1 (fun y ↦ v (p.1, y)))
  change Q.symm (fun y ↦ M p.1 y * Q _ y) p.2 = _
  rw [← he, Q.symm_apply_apply]
  rfl

omit [Fintype G] in
private theorem controlledAddition_left (Q : (G → K) ≃ₗ[K] (G → K)) (M : Matrix G G K)
    (hM : ∀ x y, M x y = M y x)
    (hQ : ∀ (s : G) (u : G → K) y, Q (translate G K s u) y = M s y * Q u y)
    (v : G × G → K) :
    onFirst Q.symm (controlledPhase M (onFirst Q v)) = fun p ↦ v (p.1 - p.2, p.2) := by
  funext p
  have he := funext (hQ p.2 (fun x ↦ v (x, p.2)))
  change Q.symm (fun x ↦ M x p.2 * Q _ x) p.1 = _
  simp_rw [hM _ p.2]
  rw [← he, Q.symm_apply_apply]
  rfl

omit [AddCommGroup G] in
/-- Composition of two register products acts by composing the two maps on each register. -/
theorem localProduct_trans (A B C D : (G → K) ≃ₗ[K] (G → K)) (v : G × G → K) :
    localProduct (A.trans C) (B.trans D) v = localProduct C D (localProduct A B v) := by
  unfold localProduct
  rw [← onSecond_onFirst C B (onFirst A v)]
  rfl

omit [AddCommGroup G] in
/-- Independent row and column permutations can be absorbed in the neighboring
local changes of coordinates of both phases. -/
theorem TwoPhasesGiveWeightedSwap.reindex {M : Matrix G G K}
    (hM : TwoPhasesGiveWeightedSwap M) (a b : G ≃ G) :
    TwoPhasesGiveWeightedSwap (M.submatrix a b) := by
  obtain ⟨A₀, B₀, A₁, B₁, A₂, B₂, w, hw⟩ := hM
  let R := LinearEquiv.funCongrLeft K K a
  let S := LinearEquiv.funCongrLeft K K b
  have hconj (v : G × G → K) :
      controlledPhase (M.submatrix a b) (localProduct R S v) = localProduct R S (controlledPhase M v) := rfl
  have hinv (v : G × G → K) : localProduct R.symm S.symm (localProduct R S v) = v := by
    funext p
    change v (a (a.symm p.1), b (b.symm p.2)) = v p
    simp
  refine ⟨A₀.trans R, B₀.trans S, (R.symm.trans A₁).trans R, (S.symm.trans B₁).trans S,
    R.symm.trans A₂, S.symm.trans B₂, w, ?_⟩
  intro v p
  simp only [localProduct_trans, hconj, hinv, hw]

/-- A finite abelian character table, with its rows enumerated by a symmetric
identification with the dual, implements a weighted swap in exactly two phases.
This is Lemma `geo:swap`. -/
theorem twoPhases_fourier_weightedSwap (h : Admissible G K) :
    ∃ e : G ≃ Character G K, TwoPhasesGiveWeightedSwap ((fourierMatrix G K).submatrix e id) := by
  obtain ⟨e₀, hsymm⟩ := exists_symmetric_character_equiv G K h
  let e := Multiplicative.ofAdd.trans e₀.toEquiv
  let M := (fourierMatrix G K).submatrix e id
  let Q := (fourierEquiv G K h).trans (LinearEquiv.funCongrLeft K K e)
  let negR := LinearEquiv.funCongrLeft K K (Equiv.neg G)
  have hM : ∀ x y, M x y = M y x := fun x y ↦ congrArg (Units.val) (hsymm x y)
  have hQ (s : G) (u : G → K) (y : G) : Q (translate G K s u) y = M s y * Q u y := by
    change fourierEquiv G K h (translate G K s u) (e y) = M s y * fourierEquiv G K h u (e y)
    rw [fourierEquiv_translate, hM s y]
    rfl
  refine ⟨e, Q.symm, Q, negR.trans Q, Q.symm, Q.symm, Q,
    fun p ↦ e p.1 (Multiplicative.ofAdd p.2), ?_⟩
  intro v p
  let u := onFirst Q.symm v
  have hmid (w : G × G → K) :
      localProduct (negR.trans Q) Q.symm w = onFirst Q (onFirst negR (onSecond Q.symm w)) := by
    rw [localProduct, onSecond_onFirst]
    rfl
  change onSecond Q (onFirst Q.symm (controlledPhase M
    (localProduct (negR.trans Q) Q.symm (controlledPhase M (onSecond Q u))))) p =
    M p.1 p.2 * v p.swap
  rw [hmid, controlledAddition Q M hQ u, controlledAddition_left Q M hM hQ]
  have hperm : (fun y ↦ (onFirst negR (fun a : G × G ↦ u (a.1, a.2 - a.1)))
      (p.1 - y, y)) = translate G K p.1 (Q.symm (fun x ↦ v (x, p.1))) := by
    funext y
    change u (-(p.1 - y), y - -(p.1 - y)) = Q.symm (fun x ↦ v (x, p.1)) (y - p.1)
    rw [neg_sub, sub_sub_cancel]
    rfl
  change Q _ p.2 = _
  rw [hperm, hQ, Q.apply_symm_apply]
  rfl

/-- For every enumeration of a full character table the two phases give a
weighted swap, under the cardinal and invertibility hypotheses of the lemma. -/
theorem twoPhases_characterTable_weightedSwap
    (horder : (Fintype.card G : K) ≠ 0)
    (hfull : Fintype.card (Character G K) = Fintype.card G) (e : G ≃ Character G K) :
    TwoPhasesGiveWeightedSwap ((fourierMatrix G K).submatrix e id) := by
  obtain ⟨c, hc⟩ := twoPhases_fourier_weightedSwap ((admissible_iff_card_character G K).mpr ⟨horder, hfull⟩)
  have h := hc.reindex (e.trans c.symm) (Equiv.refl G)
  convert! h using 1
  ext i j
  simp [Matrix.submatrix_apply]

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/CharacterExtension.lean
section

/-! # Character tables after extending a splitting field -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {G K L : Type*} [AddCommGroup G] [Fintype G] [Field K] [Field L]

/-- A field extension preserves both splitting assumptions on `G`. -/
theorem Admissible.map (h : Admissible G K) (f : K →+* L) : Admissible G L := by
  obtain ⟨hN, z, hz⟩ := h
  exact ⟨by simpa only [map_natCast, map_zero] using (f.injective.ne hN), ⟨f z, hz.map_of_injective f.injective⟩⟩

/-- Extending a character means applying the field embedding to each of its unit values. -/
def extendCharacter (f : K →+* L) (χ : Character G K) : Character G L :=
  (Units.map f.toMonoidHom).comp χ

omit [Fintype G] in
theorem injective_extendCharacter (f : K →+* L) : Function.Injective (extendCharacter (G := G) f) := by
  intro a b h
  apply DFunLike.ext
  intro x
  apply Units.map_injective (f := f.toMonoidHom) f.injective
  exact DFunLike.congr_fun h x

/-- In a splitting field all the characters are already present. -/
noncomputable def characterExtensionEquiv (h : Admissible G K) (f : K →+* L) :
    Character G K ≃ Character G L :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective_extendCharacter f, (card_character G K h).trans (card_character G L (h.map f)).symm⟩)

/-- Extending every entry of a Fourier matrix agrees with evaluating the extended characters. -/
theorem fourierMatrix_map (h : Admissible G K) (f : K →+* L) :
    (fourierMatrix G K).map f = (fourierMatrix G L).submatrix (characterExtensionEquiv h f) id := rfl

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/SlotMatrix.lean
section

/-! # Grouping the row and column indices of powered matrices -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O : Type*} [Zero K]

/-- Group the row and column labels of several matrix slots. -/
def slotMatrix {j : ℕ} (a : (Fin j → O × I) → K) : Matrix (Fin j → O) (Fin j → I) K :=
  fun row col ↦ a (fun l ↦ (row l, col l))

/-- The slot-array and matrix presentations have identical entries in both directions. -/
theorem slotMatrix_eq_zero_iff {j : ℕ} {a : (Fin j → O × I) → K} : slotMatrix a = 0 ↔ a = 0 := by
  constructor
  · intro h
    funext x
    exact congrFun (congrFun h (fun t ↦ (x t).1)) (fun t ↦ (x t).2)
  · rintro rfl
    rfl

end FiniteFourier
end LinearAlgebra
end OAI

end
