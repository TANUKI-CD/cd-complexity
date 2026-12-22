module

public import specs.«2609.11588».TowerScaling
public import proofs.«2609.11588».Imaginary

/-! Proofs of the source diagonal coordinate changes specified in
`specs/2609.11588/TowerScaling.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u
variable {S : Type u} [CommRing S]

theorem rescale_tower_linear : Statements.RescaleTowerLinear (S := S) := by
  intro τ n
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    constructor
    · intro x y
      apply halves_ext n
      · simp only [rescaleTower, left_add, right_add, left_pair, ih.1]
      · simp only [rescaleTower, left_add, right_add, right_pair, ih.1, smul_add]
    · intro r x
      apply halves_ext n
      · simp only [rescaleTower, left_smul, left_pair, ih.2]
      · simp only [rescaleTower, right_smul, right_pair, ih.2]
        exact smul_comm _ _ _

theorem rescale_tower_conjugate : Statements.RescaleTowerConjugate (S := S) := by
  intro τ n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    have hn (z : Coordinates S n) : rescaleTower τ n (-z) = -rescaleTower τ n z := by
      simpa only [neg_one_smul] using (rescale_tower_linear τ n).2 (-1) z
    simp only [rescaleTower, conjugate, left_pair, right_pair, ih, hn, smul_neg]

theorem rescale_tower_scalar : Statements.RescaleTowerScalar (S := S) := by
  intro τ n
  induction n with
  | zero => intro r; rfl
  | succ n ih =>
    intro r
    have hz : rescaleTower τ n 0 = 0 := by
      simpa only [zero_smul] using (rescale_tower_linear τ n).2 0 0
    simp only [rescaleTower, scalar, left_pair, right_pair, ih, hz, smul_zero]

theorem rescale_tower_real_part : Statements.RescaleTowerRealPart (S := S) := by
  intro τ n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simpa only [rescaleTower, real_part_pair, real_part_left] using ih (left x)

theorem rescale_tower_imaginary : Statements.RescaleTowerImaginary (S := S) := by
  intro τ n x hx
  have hn : rescaleTower τ n (-x) = -rescaleTower τ n x := by
    simpa only [neg_one_smul] using (rescale_tower_linear τ n).2 (-1) x
  change conjugate n (rescaleTower τ n x) = -rescaleTower τ n x
  rw [← rescale_tower_conjugate, hx, hn]

theorem rescale_tower_multiply : Statements.RescaleTowerMultiply (S := S) := by
  intro τ μ ν n
  induction n with
  | zero => intro _ x y; rfl
  | succ n ih =>
    intro h x y
    have hlo : ∀ k : ℕ, 1 ≤ k → k ≤ n → ν k * (τ k * τ k) = μ k :=
      fun k hk hn => h k hk (by omega)
    have hc := h (n + 1) (by omega) (by omega)
    have hi := ih hlo
    apply halves_ext n
    all_goals
      simp only [rescaleTower, multiply, left_pair, right_pair,
        (rescale_tower_linear τ n).1, (rescale_tower_linear τ n).2, hi,
        rescale_tower_conjugate, conjugate_smul, smul_multiply, multiply_smul,
        smul_add, smul_smul, hc]

theorem rescale_tower_pairing : Statements.RescaleTowerPairing (S := S) := by
  intro τ μ ν n
  induction n with
  | zero => intro _ x y; rfl
  | succ n ih =>
    intro h x y
    have hlo : ∀ k : ℕ, 1 ≤ k → k ≤ n → ν k * (τ k * τ k) = μ k :=
      fun k hk hn => h k hk (by omega)
    have hc := h (n + 1) (by omega) (by omega)
    simp only [rescaleTower, pairing, left_pair, right_pair,
      (pairing_homogeneous ν n).1, (pairing_homogeneous ν n).2, ih hlo]
    rw [← hc]
    ring

theorem rescale_tower_alternating : Statements.RescaleTowerAlternating (S := S) := by
  intro τ μ ν half n h x y
  have hn : rescaleTower τ n (-multiply μ n y x) = -rescaleTower τ n (multiply μ n y x) := by
    simpa only [neg_one_smul] using (rescale_tower_linear τ n).2 (-1) (multiply μ n y x)
  simp only [alternating, (rescale_tower_linear τ n).2, sub_eq_add_neg,
    (rescale_tower_linear τ n).1, hn, rescale_tower_multiply τ μ ν n h]

theorem rescale_tower_inverse : Statements.RescaleTowerInverse (S := S) := by
  intro τ τinv n
  induction n with
  | zero => intro _ x; rfl
  | succ n ih =>
    intro h x
    have hlo : ∀ k : ℕ, 1 ≤ k → k ≤ n → τ k * τinv k = 1 :=
      fun k hk hn => h k hk (by omega)
    have hc : τinv (n + 1) * τ (n + 1) = 1 := by
      simpa only [mul_comm] using h (n + 1) (by omega) (by omega)
    simp only [rescaleTower, left_pair, right_pair, (rescale_tower_linear τinv n).2,
      ih hlo, smul_smul, hc, one_smul]
    exact pair_halves n x

theorem rescale_tower_equivalence : Statements.RescaleTowerEquivalence (S := S) := by
  intro τ τinv μ ν n hinv hμ
  have hinv' : ∀ k : ℕ, 1 ≤ k → k ≤ n → τinv k * τ k = 1 := by
    intro k hk hn
    simpa only [mul_comm] using hinv k hk hn
  let e : Coordinates S n ≃ₗ[S] Coordinates S n :=
    { toFun := rescaleTower τ n
      map_add' := (rescale_tower_linear τ n).1
      map_smul' := (rescale_tower_linear τ n).2
      invFun := rescaleTower τinv n
      left_inv := rescale_tower_inverse τ τinv n hinv
      right_inv := rescale_tower_inverse τinv τ n hinv' }
  exact ⟨e, fun _ => rfl, fun _ => rfl, rescale_tower_conjugate τ n,
    rescale_tower_multiply τ μ ν n hμ⟩

theorem complex_split_tower_equivalence : Statements.ComplexSplitTowerEquivalence := by
  intro n
  have hinv : ∀ k : ℕ, 1 ≤ k → k ≤ n → Complex.I * -Complex.I = 1 := by
    intros
    simp
  have hparam : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (1 : ℂ) * (Complex.I * Complex.I) = -1 := by
    intros
    simp
  obtain ⟨E, hE, hEinv, hconj, hmul⟩ := rescale_tower_equivalence
    (fun _ => Complex.I) (fun _ => -Complex.I) (fun _ => (-1 : ℂ))
    (fun _ => (1 : ℂ)) n hinv hparam
  refine ⟨E, hE, hEinv, ?_, ?_, hconj, hmul, ?_, ?_⟩
  · rw [hE]
    exact rescale_tower_scalar (fun _ => Complex.I) n 1
  · intro x
    rw [hE]
    exact rescale_tower_real_part (fun _ => Complex.I) n x
  · intro x y
    simpa only [hE] using rescale_tower_pairing (fun _ => Complex.I)
      (fun _ => (-1 : ℂ)) (fun _ => (1 : ℂ)) n hparam x y
  · intro x y
    simpa only [hE] using rescale_tower_alternating (fun _ => Complex.I)
      (fun _ => (-1 : ℂ)) (fun _ => (1 : ℂ)) (1 / 2) n hparam x y

end MachineProofs.CayleyDickson.Proofs
