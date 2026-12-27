import CDComplexity.Border.Selection
import CDComplexity.RankReduction

/-!
# Specialization to one Laurent parameter

The first motion is polynomial after cancellation. Each coefficient
has the required constant term for all sufficiently large exponents M
in δ = u^M. Using an eventual statement lets a single M work for any
finite family of triples.
-/

set_option autoImplicit false
noncomputable section
open scoped Ring
namespace CDComplexity.Border
open MachineProofs.CayleyDickson Filter

variable {n : ℕ} {A : Type*} [CommRing A] {ι half : A}

def deform (F : Fractions (Slot n) A) (T : Node n → Node n → A) (ι half : A)
    (x y z : Coordinates A n) (δ : A) :=
  (1 - (δ^4)⁻¹ʳ) * (realPart x * realPart y * realPart z) +
    (δ^4)⁻¹ʳ * average F T ι half x y z δ

theorem cancel (F : Fractions (Slot n) A) (T : Node n → Node n → A)
    (hh : half*2 = 1) (x y z : Coordinates A n) :
    ∃ P : Polynomial A, ∀ δ : A, IsUnit δ →
      deform F T ι half x y z δ = firstValue F T ι half x y z + δ * P.eval δ := by
  obtain ⟨P,hP⟩ := first_expansion F T ι half hh x y z
  refine ⟨P,fun δ hu => ?_⟩
  have he := hP δ
  dsimp only at he
  unfold deform
  rw [sub_eq_iff_eq_add.mp he, mul_add (δ^4)⁻¹ʳ, Ring.inverse_mul_cancel_left _ _ (hu.pow _)]
  ring

def family (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (half : A)
    (x y z : Coordinates A n) (k : ℤ) :=
  deform (poles hi htwo n) (turns half) (seriesC ι) (seriesC half)
    (seriesC ∘ x) (seriesC ∘ y) (seriesC ∘ z) (mon A k)

/-- The two limits of Section 8, with a common parameter. -/
theorem family_limit (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (hh : half*2 = 1)
    (x y z : Coordinates A n) :
    ∀ᶠ k : ℤ in atTop, Lead 0 (family hi htwo half x y z k) (triple x y (conjugate n z)) := by
  obtain ⟨P,hP⟩ := cancel (ι := seriesC ι) (poles hi htwo n) (turns half)
    (map_half seriesC hh) (seriesC ∘ x) (seriesC ∘ y) (seriesC ∘ z)
  filter_upwards [Lead.polynomial P] with k hk
  rw [family, hP _ (mon_unit k)]
  exact ((firstValue_lead hi htwo hh x y z).add hk).congr rfl (add_zero _)

/-- Index the scalar correction separately from the evaluation nodes. -/
abbrev Terms (n : ℕ) := Option (Samples n)

theorem terms_card (n : ℕ) : Fintype.card (Terms n) = 3 * 2^n - 1 := by
  rw [Fintype.card_option, count_terms]

def multiplier (F : Fractions (Slot n) A) (δ : A) : Terms n → A
  | none => 1 - (δ^4)⁻¹ʳ
  | some v => (δ^4)⁻¹ʳ * F.μ (Pi.single v 1)

def component (F : Fractions (Slot n) A) (T : Node n → Node n → A) (ι half δ : A)
    (m : Fin 3) (x : Coordinates A n) : Terms n → A
  | none => realPart x
  | some v => factor F T ι half m x δ v

theorem deform_sum (F : Fractions (Slot n) A) (T : Node n → Node n → A)
    (x y z : Coordinates A n) (δ : A) :
    deform F T ι half x y z δ =
      ∑ v : Terms n, multiplier F δ v * component F T ι half δ 0 x v *
        component F T ι half δ 1 y v * component F T ι half δ 2 z v := by
  rw [deform, average, Fintype.sum_option, F.μ_sum, Finset.mul_sum]
  simp only [multiplier, component, Pi.mul_apply, mul_assoc]

end CDComplexity.Border
