module

public import specs.«2609.11588».ImplementationClaims
public import proofs.LoopAlgebras.Decomposition
public import proofs.LoopAlgebras.Coefficients
public import proofs.«2609.11588».Fields

/-! Proofs of the implementation-section facts specified in
`specs/2609.11588/ImplementationClaims.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open LoopAlgebras
universe u

theorem complex_schedule_product_counts : Statements.ComplexScheduleProductCounts := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem standard_zero_divisor_pair (R : Type u) [CommRing R] :
    Statements.StandardZeroDivisorPair R := by
  intro n hn
  have hcons (m p : ℕ) (hp : p < 2 ^ m) :
      standardIndex (m + 1) p = Fin.cons false (standardIndex m p) := by
    funext i
    induction i using Fin.cases with
    | zero =>
      simp only [standardIndex, Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      exact Nat.testBit_lt_two_pow hp
    | succ i =>
      simp only [standardIndex, Fin.cons_succ, Fin.val_succ]
      congr 1
      omega
  have htwist (m : ℕ) (p q : Index m) :
      twist (m + 1) (Fin.cons false p) (Fin.cons false q) = twist m p q := by
    simp [twist]
  have hxor (m : ℕ) (p q : Index m) :
      xorIndex (Fin.cons false p : Index (m + 1)) (Fin.cons false q) =
        Fin.cons false (xorIndex p q) := by
    funext i
    induction i using Fin.cases with
    | zero => simp [xorIndex]
    | succ i => simp [xorIndex]
  have hlift : ∀ j : ℕ, ∀ p q : ℕ, p < 16 → q < 16 →
      twist (j + 4) (standardIndex (j + 4) p) (standardIndex (j + 4) q) =
        twist 4 (standardIndex 4 p) (standardIndex 4 q) ∧
      ∀ r : ℕ, r < 16 → xorIndex (standardIndex 4 p) (standardIndex 4 q) = standardIndex 4 r →
        xorIndex (standardIndex (j + 4) p) (standardIndex (j + 4) q) = standardIndex (j + 4) r := by
    intro j
    induction j with
    | zero => intro p q _ _; exact ⟨rfl, fun r _ h => h⟩
    | succ j ih =>
      intro p q hp hq
      have hpow : 16 ≤ 2 ^ (j + 4) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (j + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show j + 1 + 4 = (j + 4) + 1 by omega, hcons _ p (lt_of_lt_of_le hp hpow),
        hcons _ q (lt_of_lt_of_le hq hpow), htwist]
      refine ⟨(ih p q hp hq).1, fun r hr h => ?_⟩
      rw [hxor, (ih p q hp hq).2 r hr h, hcons _ r (lt_of_lt_of_le hr hpow)]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 4 := ⟨n - 4, by omega⟩
  have h14 := hlift j 1 4 (by norm_num) (by norm_num)
  have h115 := hlift j 1 15 (by norm_num) (by norm_num)
  have h104 := hlift j 10 4 (by norm_num) (by norm_num)
  have h1015 := hlift j 10 15 (by norm_num) (by norm_num)
  have x14 := h14.2 5 (by norm_num) (by decide)
  have x115 := h115.2 14 (by norm_num) (by decide)
  have x104 := h104.2 14 (by norm_num) (by decide)
  have x1015 := h1015.2 5 (by norm_num) (by decide)
  have s₁ : twist 4 (standardIndex 4 1) (standardIndex 4 4) =
      twist 4 (standardIndex 4 10) (standardIndex 4 15) := by decide
  have s₂ : twist 4 (standardIndex 4 1) (standardIndex 4 15) =
      twist 4 (standardIndex 4 10) (standardIndex 4 4) := by decide
  have hb := LoopAlgebras.Proofs.coefficient_basis_product (R := R) (j + 4)
  rw [sub_eq_add_neg, add_multiply, multiply_add, multiply_add, multiply_neg, multiply_neg,
    hb, hb, hb, hb, x14, x115, x104, x1015, h14.1, h115.1, h104.1, h1015.1, ← s₁, ← s₂]
  abel

theorem finite_field_coefficient_algebra (F : Type u) [Field F] [Finite F] :
    Statements.FiniteFieldCoefficientAlgebra F := by
  intro hchar
  obtain ⟨b, hb0, hb1⟩ := LoopAlgebras.Proofs.loop_coefficient_quotient_basis (R := F)
  have hrel : loopCoefficientQuotientRoot (R := F) * loopCoefficientQuotientRoot = -1 :=
    LoopAlgebras.Proofs.loop_coefficient_quotient_relation (R := F)
  have hcoord (x : LoopCoefficientQuotient F) : x = algebraMap F _ (b.coord 0 x) +
      algebraMap F _ (b.coord 1 x) * loopCoefficientQuotientRoot := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fin.sum_univ_two, hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one]
    simp [Module.Basis.coord_apply]
  have hindep (a : F) : loopCoefficientQuotientRoot (R := F) ≠ algebraMap F _ a := by
    intro h
    have h1 := congrArg (b.coord 1) h
    rw [← hb1, Algebra.algebraMap_eq_smul_one, ← hb0, _root_.map_smul] at h1
    simp [Module.Basis.coord_apply] at h1
  have hfield : IsField (LoopCoefficientQuotient F) ↔ ¬IsSquare (-1 : F) := by
    constructor
    · rintro hf ⟨a, ha⟩
      have h0 : (loopCoefficientQuotientRoot - algebraMap F _ a) *
          (loopCoefficientQuotientRoot + algebraMap F _ a) = (0 : LoopCoefficientQuotient F) := by
        have hm : algebraMap F (LoopCoefficientQuotient F) a * algebraMap F _ a = -1 := by
          rw [← _root_.map_mul, ← ha, _root_.map_neg, _root_.map_one]
        linear_combination hrel - hm
      have hne : loopCoefficientQuotientRoot - algebraMap F (LoopCoefficientQuotient F) a ≠ 0 :=
        fun h => hindep a (sub_eq_zero.mp h)
      obtain ⟨c, hc⟩ := hf.mul_inv_cancel hne
      have hz : loopCoefficientQuotientRoot + algebraMap F (LoopCoefficientQuotient F) a = 0 := by
        calc _ = (c * (loopCoefficientQuotientRoot - algebraMap F _ a)) *
              (loopCoefficientQuotientRoot + algebraMap F _ a) := by rw [mul_comm c, hc, one_mul]
          _ = c * ((loopCoefficientQuotientRoot - algebraMap F _ a) *
              (loopCoefficientQuotientRoot + algebraMap F _ a)) := by ring
          _ = 0 := by rw [h0, mul_zero]
      exact hindep (-a) (by rw [_root_.map_neg]; exact eq_neg_of_add_eq_zero_left hz)
    · intro hns
      refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, fun {x} hx => ?_⟩
      · have h1 := congrArg (b.coord 0) h
        rw [← hb0] at h1
        simp [Module.Basis.coord_apply] at h1
      · obtain ⟨c₀, c₁, rfl⟩ : ∃ c₀ c₁ : F, x = algebraMap F _ c₀ +
            algebraMap F _ c₁ * loopCoefficientQuotientRoot := ⟨_, _, hcoord x⟩
        have hn : c₀ * c₀ + c₁ * c₁ ≠ 0 := by
          intro h
          by_cases h1 : c₁ = 0
          · apply hx
            have h0 : c₀ = 0 := by
              rw [h1, mul_zero, add_zero] at h
              exact mul_self_eq_zero.mp h
            simp [h0, h1]
          · exact hns ⟨c₀ / c₁, by field_simp; linear_combination (-1 : F) * h⟩
        have hprod : (algebraMap F (LoopCoefficientQuotient F) c₀ +
            algebraMap F _ c₁ * loopCoefficientQuotientRoot) *
            (algebraMap F _ c₀ - algebraMap F _ c₁ * loopCoefficientQuotientRoot) =
            algebraMap F _ (c₀ * c₀ + c₁ * c₁) := by
          rw [_root_.map_add, _root_.map_mul, _root_.map_mul]
          linear_combination (-(algebraMap F (LoopCoefficientQuotient F) c₁ *
            algebraMap F _ c₁)) * hrel
        refine ⟨(algebraMap F _ c₀ - algebraMap F _ c₁ * loopCoefficientQuotientRoot) *
          algebraMap F _ (c₀ * c₀ + c₁ * c₁)⁻¹, ?_⟩
        rw [← mul_assoc, hprod, ← _root_.map_mul, mul_inv_cancel₀ hn, _root_.map_one]
  have hneg := finite_field_neg_one_square F hchar
  refine ⟨Module.Finite.of_basis b, ⟨b.coord 0, ?_⟩, ?_, isUnit_iff_ne_zero.mpr (Ring.two_ne_zero hchar),
    hfield.trans hneg.2, ?_⟩
  · rw [← hb0]
    simp [Module.Basis.coord_apply]
  · rw [hrel, _root_.map_neg, _root_.map_one]
  · rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 2),
      Fintype.card_fin]

end MachineProofs.CayleyDickson.Proofs
