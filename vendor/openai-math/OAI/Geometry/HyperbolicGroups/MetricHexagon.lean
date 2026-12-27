-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib
import OAI.Geometry.HyperbolicGroups.GeometricAction

-- OAI/Geometry/HyperbolicGroups/FiniteLaw.lean
section

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
open scoped BigOperators

namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

theorem expect_comm (μ : FiniteLaw α) (ν : FiniteLaw β) (f : α → β → ℝ) :
    μ.expect (fun a => ν.expect (f a)) = ν.expect (fun b => μ.expect (fun a => f a b)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expect_le_of_totalVariation (μ ν : FiniteLaw α) (f : α → ℝ) {B η : ℝ}
    (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B) (hη : μ.totalVariation ν ≤ η) :
    μ.expect f ≤ ν.expect f + 2 * B * η := by
  have hh := (abs_le.mp (μ.expect_sub_bound ν f hf)).2
  have hm := mul_le_mul_of_nonneg_left hη (show (0 : ℝ) ≤ 2 * B by positivity)
  linarith

theorem totalVariation_comm (μ ν : FiniteLaw α) : μ.totalVariation ν = ν.totalVariation μ := by
  unfold totalVariation
  simp_rw [abs_sub_comm (μ.mass _) (ν.mass _)]

end FiniteLaw

namespace ConeData
variable {X : Type*} [MetricSpace X] (T : ConeData X)

theorem abs_pairing_le (x y : X) :
    |T.pairing x y| ≤ dist T.vertex x * dist T.vertex y := by
  have ha := dist_nonneg (x := T.vertex) (y := x)
  have hb := dist_nonneg (x := T.vertex) (y := y)
  have hd := dist_nonneg (x := x) (y := y)
  have hab : dist x y ≤ dist T.vertex x + dist T.vertex y := by
    simpa [dist_comm] using dist_triangle x T.vertex y
  have hba : |dist T.vertex x - dist T.vertex y| ≤ dist x y := by
    have h₁ := dist_triangle T.vertex x y
    have h₂ := dist_triangle T.vertex y x
    rw [dist_comm y x] at h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := sq_le_sq₀ (abs_nonneg (dist T.vertex x - dist T.vertex y)) hd |>.mpr hba
  have hs' := sq_le_sq₀ hd (add_nonneg ha hb) |>.mpr hab
  rw [sq_abs] at hs
  unfold pairing normSq
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem normSq_inductiveMean_le (h : CATZero X) {M : ℝ} (hM : 0 ≤ M)
    (n : ℕ) (v : Fin n → X) (hv : ∀ i, dist T.vertex (v i) ≤ M) :
    T.normSq (T.inductiveMean h n v) ≤ M ^ 2 := by
  induction n with
  | zero => simpa [inductiveMean] using sq_nonneg M
  | succ n ih =>
    have hi := ih (fun i => v i.castSucc) (fun i => hv i.castSucc)
    have hl : T.normSq (v (Fin.last n)) ≤ M ^ 2 :=
      (sq_le_sq₀ dist_nonneg hM).mpr (hv _)
    have ht := reciprocal_mem n
    have hc := T.normSq_segment h (T.inductiveMean h n (fun i => v i.castSucc))
      (v (Fin.last n)) ht
    have hh := add_le_add (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hl ht.1)
    have hd := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      (sq_nonneg (dist (T.inductiveMean h n (fun i => v i.castSucc)) (v (Fin.last n))))
    change T.normSq (CATZero.segment h _ _ _) ≤ _
    nlinarith

theorem dist_inductiveMean_le (h : CATZero X) {M : ℝ} (hM : 0 ≤ M)
    (n : ℕ) (v : Fin n → X) (hv : ∀ i, dist T.vertex (v i) ≤ M) :
    dist T.vertex (T.inductiveMean h n v) ≤ M := by
  have hh := T.normSq_inductiveMean_le h hM n v hv
  unfold normSq at hh
  nlinarith [dist_nonneg (x := T.vertex) (y := T.inductiveMean h n v)]

/-- The manuscript's quantitative conditional test. The hypotheses describe
an actual finite coupling, with all of its branch and leaf errors explicit.
The action-dependent function is not required to be independent of the law. -/
theorem conditional_test {α β ι : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [Nonempty ι] (h : CATZero X)
    (μ : FiniteLaw α) (κ : FiniteLaw β) (v : ι → X)
    (hbar : ∀ u, (𝔼 i, T.pairing u (v i)) ≤ 0)
    (hen : (𝔼 i, T.normSq (v i)) = 1)
    (test : α → X) (letter : α → ι) (n : ℕ)
    (branch : Fin (n + 1) → β → α)
    (agree : ∀ j b, test (branch j b) = test (branch 0 b))
    {M B η : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hv : ∀ i, dist T.vertex (v i) ≤ M)
    (htest : ∀ a, dist T.vertex (test a) ≤ B)
    (hbranch : ∀ j, (κ.map (branch j)).totalVariation μ ≤ η)
    (hleaf : (κ.map (fun b j => letter (branch j b))).totalVariation
      (FiniteLaw.uniform : FiniteLaw (Fin (n + 1) → ι)) ≤ η) :
    μ.expect (fun a => T.pairing (test a) (v (letter a))) ≤
      B * Real.sqrt (1 / (n + 1 : ℝ) + 2 * M ^ 2 * η) + 2 * B * M * η := by
  let f : α → ℝ := fun a => T.pairing (test a) (v (letter a))
  let ℓ : β → (Fin (n + 1) → ι) := fun b j => letter (branch j b)
  let mean : (Fin (n + 1) → ι) → X := fun a => T.inductiveMean h (n + 1) (v ∘ a)
  let U : FiniteLaw (Fin (n + 1)) := FiniteLaw.uniform
  have hf : ∀ a, |f a| ≤ B * M := by
    intro a
    exact (T.abs_pairing_le _ _).trans
      (mul_le_mul (htest a) (hv _) dist_nonneg hB)
  have hb : μ.expect f ≤ κ.expect (fun b => U.expect (fun j => f (branch j b))) +
      2 * B * M * η := by
    have hh : ∀ j, μ.expect f ≤ κ.expect (fun b => f (branch j b)) + 2 * (B * M) * η := by
      intro j
      have hj := μ.expect_le_of_totalVariation (κ.map (branch j)) f (η := η) (mul_nonneg hB hM) hf
        (by rw [FiniteLaw.totalVariation_comm]; exact hbranch j)
      rw [FiniteLaw.expect_map] at hj
      exact hj
    have he := U.expect_mono hh
    rw [U.expect_const, U.expect_add, U.expect_const, FiniteLaw.expect_comm] at he
    nlinarith
  have hmean : κ.expect (fun b => T.normSq (mean (ℓ b))) ≤
      1 / (n + 1 : ℝ) + 2 * M ^ 2 * η := by
    have hh := (κ.map ℓ).expect_le_of_totalVariation FiniteLaw.uniform
      (fun a => T.normSq (mean a)) (sq_nonneg M)
      (fun a => by
        rw [abs_of_nonneg (T.normSq_nonneg _)]
        exact T.normSq_inductiveMean_le h hM _ _ (fun i => hv _)) hleaf
    rw [FiniteLaw.expect_map, FiniteLaw.expect_uniform] at hh
    have hi := T.expected_inductiveMean h v hbar hen n
    exact hh.trans (add_le_add hi le_rfl)
  have hp : ∀ b, U.expect (fun j => f (branch j b)) ≤
      B * dist T.vertex (mean (ℓ b)) := by
    intro b
    have hi := T.pairing_inductiveMean h (test (branch 0 b)) (n + 1) (v ∘ ℓ b)
    have hd : (0 : ℝ) < n + 1 := by positivity
    have hc : U.expect (fun j => f (branch j b)) ≤ T.pairing (test (branch 0 b)) (mean (ℓ b)) := by
      rw [FiniteLaw.expect_uniform, Fintype.expect_eq_sum_div_card]
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      apply (div_le_iff₀ hd).mpr
      have he : (∑ j, f (branch j b)) = ∑ j, T.pairing (test (branch 0 b)) (v (ℓ b j)) := by
        apply Finset.sum_congr rfl
        intro j _
        change T.pairing (test (branch j b)) (v _) = _
        rw [agree j b]
      rw [he]
      simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_comm] using hi
    exact hc.trans ((le_abs_self _).trans ((T.abs_pairing_le _ _).trans
      (mul_le_mul_of_nonneg_right (htest _) dist_nonneg)))
  have hs := κ.expect_le_sqrt (fun b => dist T.vertex (mean (ℓ b)))
  have hs' := Real.sqrt_le_sqrt hmean
  have hfinal := κ.expect_mono hp
  rw [κ.expect_mul] at hfinal
  calc
    _ ≤ κ.expect (fun b => U.expect (fun j => f (branch j b))) + 2 * B * M * η := hb
    _ ≤ B * κ.expect (fun b => dist T.vertex (mean (ℓ b))) + 2 * B * M * η :=
      add_le_add hfinal le_rfl
    _ ≤ B * Real.sqrt (1 / (n + 1 : ℝ) + 2 * M ^ 2 * η) + 2 * B * M * η :=
      add_le_add (mul_le_mul_of_nonneg_left (hs.trans hs') hB) le_rfl

end ConeData
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
open scoped BigOperators
open Filter Topology

/-- Passing to the limit in the quantitative conditional test, first with
sample size fixed and then letting it tend to infinity. -/
theorem conditional_test_eventually {a : ℕ → ℝ} {B M : ℝ}
    (hbound : ∀ n : ℕ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ ν in atTop, a ν ≤ B * Real.sqrt (1 / (n + 1 : ℝ) + 2 * M ^ 2 * η ν) +
        2 * B * M * η ν) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ ν in atTop, a ν < ε := by
  intro ε hε
  have hz : Tendsto (fun n : ℕ => B * Real.sqrt (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0 : ℝ) |>.comp
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul B
  obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  obtain ⟨η, hη, hineq⟩ := hbound n
  have ht : Tendsto (fun ν => B * Real.sqrt (1 / (n + 1 : ℝ) + 2 * M ^ 2 * η ν) +
      2 * B * M * η ν) atTop (𝓝 (B * Real.sqrt (1 / (n + 1 : ℝ)))) := by
    have hsum : Tendsto (fun ν => 1 / (n + 1 : ℝ) + 2 * M ^ 2 * η ν) atTop
        (𝓝 (1 / (n + 1 : ℝ) + 2 * M ^ 2 * 0)) :=
      tendsto_const_nhds.add (hη.const_mul (2 * M ^ 2))
    have hh := ((Real.continuous_sqrt.tendsto _).comp hsum).const_mul B
    simpa using hh.add (hη.const_mul (2 * B * M))
  filter_upwards [hineq, ht.eventually (gt_mem_nhds hn)] with ν hν hν'
  exact hν.trans_lt hν'

namespace FiniteLaw
variable {α β : Type*} [Fintype α] [Fintype β]

theorem expect_le_density (μ ν : FiniteLaw α) {R : ℝ}
    (hm : ∀ a, μ.mass a ≤ R * ν.mass a) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    μ.expect f ≤ R * ν.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hm a) (hf a)

theorem expect_map_le_uniform [Nonempty β] (μ : FiniteLaw α) (e : α → β) {R : ℝ}
    (hm : ∀ b, (μ.map e).mass b ≤ R / Fintype.card β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    μ.expect (f ∘ e) ≤ R * (𝔼 b, f b) := by
  have hh := (μ.map e).expect_le_density uniform (R := R)
    (fun b => by simpa [uniform, div_eq_mul_inv] using hm b) f hf
  rwa [expect_map, expect_uniform] at hh

end FiniteLaw

namespace GeometricAction
variable {G X : Type*} [Group G] [MetricSpace X]

theorem displacement_inv (A : GeometricAction G X) (x : X) (g : G) :
    dist x (A.act g⁻¹ x) = dist x (A.act g x) := by
  have hh := (A.act g).isometry.dist_eq x (A.act g⁻¹ x)
  have he : A.act g (A.act g⁻¹ x) = x := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he, dist_comm] at hh
  exact hh.symm

theorem displacement_mul_le (A : GeometricAction G X) (x : X) (g k : G) :
    dist x (A.act (g * k) x) ≤ dist x (A.act g x) + dist x (A.act k x) := by
  calc
    _ ≤ dist x (A.act g x) + dist (A.act g x) (A.act (g * k) x) := dist_triangle _ _ _
    _ = _ := by rw [map_mul, IsometryEquiv.mul_apply, (A.act g).isometry.dist_eq]

theorem displacement_prod_le (A : GeometricAction G X) (x : X) (w : List G) :
    dist x (A.act w.prod x) ≤ (w.map (fun g => dist x (A.act g x))).sum := by
  induction w with
  | nil => simp
  | cons g w ih =>
    simpa only [List.prod_cons, List.map_cons, List.sum_cons] using
      (A.displacement_mul_le x g w.prod).trans (add_le_add le_rfl ih)

/-- Averaging the actual six-letter relations gives the uniform displacement
bound. Marginal domination is pointwise, so no independence of the action
chosen after the rows is needed. -/
theorem six_letter_displacement_bound {α ι : Type*} [Fintype α] [Fintype ι]
    [Nonempty ι] (A : GeometricAction G X) (x : X) (letter : ι → G)
    (hen : (𝔼 i, dist x (A.act (letter i) x) ^ 2) = 1)
    (a : G) (κ : FiniteLaw α) (row : α → Fin 5 → ι)
    (hrow : ∀ b, (List.ofFn (letter ∘ row b)).prod = a⁻¹)
    {R : ℝ} (hmarg : ∀ j i, (κ.map (fun b => row b j)).mass i ≤ R / Fintype.card ι) :
    dist x (A.act a x) ^ 2 ≤ 25 * R := by
  have hb : ∀ b, dist x (A.act a x) ^ 2 ≤ 5 * ∑ j, dist x (A.act (letter (row b j)) x) ^ 2 := by
    intro b
    have hp := A.displacement_prod_le x (List.ofFn (letter ∘ row b))
    rw [hrow b, A.displacement_inv x a, List.map_ofFn, List.sum_ofFn] at hp
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin 5 => dist x (A.act (letter (row b j)) x))
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hc
    have hs := (sq_le_sq₀ dist_nonneg (Finset.sum_nonneg (fun _ _ => dist_nonneg))).mpr hp
    exact hs.trans hc
  have hh := κ.expect_mono hb
  rw [κ.expect_const, κ.expect_mul, κ.expect_sum] at hh
  have hj : ∀ j : Fin 5, κ.expect (fun b => dist x (A.act (letter (row b j)) x) ^ 2) ≤ R := by
    intro j
    have he := κ.expect_map_le_uniform (fun b => row b j) (hmarg j)
      (fun i => dist x (A.act (letter i) x) ^ 2) (fun _ => sq_nonneg _)
    simpa only [Function.comp_def, hen, mul_one] using he
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => hj j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  linarith

end GeometricAction
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

/-- The exact equality case of the quadrilateral inequality, also used for
hexagons whose diagonals have squared length at least three. -/
theorem quadrilateral_saturation (h : CATZero X) (a b c d : X) (r s : ℝ)
    (hac : r ≤ dist a c ^ 2) (hbd : s ≤ dist b d ^ 2)
    (hsides : dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 = r + s) :
    dist a c ^ 2 = r ∧ dist b d ^ 2 = s ∧ mid h a c = mid h b d := by
  have hq := quadrilateral h a b c d
  rw [hsides] at hq
  have hn := sq_nonneg (dist (mid h a c) (mid h b d))
  refine ⟨by linarith, by linarith, ?_⟩
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := mid h a c) (y := mid h b d)]

end CATZero

/-- Six cyclic vertices, with exactly the path information obtained from the
square decorations and admissible three-edge paths. -/
structure MetricHexagon {X : Type*} [MetricSpace X] (z : Fin 6 → X) : Prop where
  side : ∀ i, dist (z i) (z (i + 1)) ^ 2 = 1
  twoStep : ∀ i, dist (z i) (z (i + 2)) ^ 2 = 2
  opposite : ∀ i, 3 ≤ dist (z i) (z (i + 3)) ^ 2

/-- The squared distances, by cyclic separation, not planar hexagon angles. -/
def hexDistSq (i j : Fin 6) : ℕ :=
  (![![0,1,2,3,2,1], ![1,0,1,2,3,2], ![2,1,0,1,2,3],
      ![3,2,1,0,1,2], ![2,3,2,1,0,1], ![1,2,3,2,1,0]] : Fin 6 → Fin 6 → ℕ) i j

lemma hexDistSq_opposite_sum : ∀ i j : Fin 6,
    hexDistSq i j + hexDistSq i (j + 3) = 3 := by
  decide

lemma hexDistSq_opposite : ∀ j : Fin 6, hexDistSq j (j + 3) = 3 := by
  decide

namespace MetricHexagon
variable {X : Type*} [MetricSpace X] {z : Fin 6 → X}

theorem rigidity (D : MetricHexagon z) (h : CATZero X) :
    (∀ i j, dist (z i) (z j) ^ 2 = hexDistSq i j) ∧
    (∀ j, CATZero.mid h (z j) (z (j + 3)) = CATZero.mid h (z 0) (z 3)) := by
  have hs0 : dist (z 0) (z 1) ^ 2 = 1 := D.side 0
  have hs1 : dist (z 1) (z 2) ^ 2 = 1 := D.side 1
  have hs2 : dist (z 2) (z 3) ^ 2 = 1 := D.side 2
  have hs3 : dist (z 3) (z 4) ^ 2 = 1 := D.side 3
  have hs4 : dist (z 4) (z 5) ^ 2 = 1 := D.side 4
  have hs5 : dist (z 5) (z 0) ^ 2 = 1 := D.side 5
  have ht0 : dist (z 0) (z 2) ^ 2 = 2 := D.twoStep 0
  have ht1 : dist (z 1) (z 3) ^ 2 = 2 := D.twoStep 1
  have ht2 : dist (z 2) (z 4) ^ 2 = 2 := D.twoStep 2
  have ht3 : dist (z 3) (z 5) ^ 2 = 2 := D.twoStep 3
  have ht4 : dist (z 4) (z 0) ^ 2 = 2 := D.twoStep 4
  have ht5 : dist (z 5) (z 1) ^ 2 = 2 := D.twoStep 5
  have ho0 : 3 ≤ dist (z 0) (z 3) ^ 2 := D.opposite 0
  have ho1 : 3 ≤ dist (z 1) (z 4) ^ 2 := D.opposite 1
  have ho2 : 3 ≤ dist (z 2) (z 5) ^ 2 := D.opposite 2
  have hq0 := CATZero.quadrilateral_saturation h (z 0) (z 1) (z 3) (z 4) 3 3
    ho0 ho1 (by rw [hs0, ht1, hs3, ht4]; norm_num)
  have hq1 := CATZero.quadrilateral_saturation h (z 1) (z 2) (z 4) (z 5) 3 3
    ho1 ho2 (by rw [hs1, ht2, hs4, ht5]; norm_num)
  have hd0 := hq0.1
  have hd1 := hq0.2.1
  have hd2 := hq1.2.1
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · change dist (z 0) (z 0) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 0) (z 1) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs0
    · change dist (z 0) (z 2) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht0
    · change dist (z 0) (z 3) ^ 2 = (3 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd0
    · change dist (z 0) (z 4) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht4
    · change dist (z 0) (z 5) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs5
    · change dist (z 1) (z 0) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs0
    · change dist (z 1) (z 1) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 1) (z 2) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs1
    · change dist (z 1) (z 3) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht1
    · change dist (z 1) (z 4) ^ 2 = (3 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd1
    · change dist (z 1) (z 5) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht5
    · change dist (z 2) (z 0) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht0
    · change dist (z 2) (z 1) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs1
    · change dist (z 2) (z 2) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 2) (z 3) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs2
    · change dist (z 2) (z 4) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht2
    · change dist (z 2) (z 5) ^ 2 = (3 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd2
    · change dist (z 3) (z 0) ^ 2 = (3 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd0
    · change dist (z 3) (z 1) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht1
    · change dist (z 3) (z 2) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs2
    · change dist (z 3) (z 3) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 3) (z 4) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs3
    · change dist (z 3) (z 5) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht3
    · change dist (z 4) (z 0) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht4
    · change dist (z 4) (z 1) ^ 2 = (3 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd1
    · change dist (z 4) (z 2) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht2
    · change dist (z 4) (z 3) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs3
    · change dist (z 4) (z 4) ^ 2 = (0 : ℕ)
      simp
    · change dist (z 4) (z 5) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs4
    · change dist (z 5) (z 0) ^ 2 = (1 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs5
    · change dist (z 5) (z 1) ^ 2 = (2 : ℕ)
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht5
    · change dist (z 5) (z 2) ^ 2 = (3 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hd2
    · change dist (z 5) (z 3) ^ 2 = (2 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using ht3
    · change dist (z 5) (z 4) ^ 2 = (1 : ℕ)
      rw [dist_comm]
      simpa only [Nat.cast_ofNat, Nat.cast_one] using hs4
    · change dist (z 5) (z 5) ^ 2 = (0 : ℕ)
      simp
  · intro j
    fin_cases j
    · rfl
    · exact hq0.2.2.symm
    · exact hq1.2.2.symm.trans hq0.2.2.symm
    · exact CATZero.mid_swap h (z 0) (z 3)
    · exact (CATZero.mid_swap h (z 1) (z 4)).trans hq0.2.2.symm
    · exact (CATZero.mid_swap h (z 2) (z 5)).trans (hq1.2.2.symm.trans hq0.2.2.symm)

/-- The radius squared at the common opposite-pair midpoint. -/
theorem radius (D : MetricHexagon z) (h : CATZero X) (j : Fin 6) :
    dist (CATZero.mid h (z 0) (z 3)) (z j) ^ 2 = 3 / 4 := by
  obtain ⟨hd, hc⟩ := D.rigidity h
  rw [← hc j, dist_comm, CATZero.dist_left_mid, div_pow, hd, hexDistSq_opposite]
  norm_num

end MetricHexagon
end HyperbolicObstruction

noncomputable section

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end

-- OAI/Geometry/HyperbolicGroups/MetricHexagon.lean
section

namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section

namespace HyperbolicObstruction
namespace MetricHexagon
variable {X : Type*} [MetricSpace X] {z : Fin 6 → X}

/-- Central log comparison is equality for every pair of hexagon vertices.
This proves the exact flatness used by the obstruction without assuming a
flat-sector theorem or treating the tangent cone as a vector space. -/
theorem log_dist (D : MetricHexagon z) (h : CATZero X) (i j : Fin 6) :
    dist (TangentCone.log h (CATZero.mid h (z 0) (z 3)) (z i))
      (TangentCone.log h (CATZero.mid h (z 0) (z 3)) (z j)) = dist (z i) (z j) := by
  let c := CATZero.mid h (z 0) (z 3)
  let T := TangentCone.coneData h c
  let L := TangentCone.log h c
  obtain ⟨hd, hc⟩ := D.rigidity h
  have hr (k : Fin 6) : dist c (z k) ^ 2 = 3 / 4 := D.radius h k
  have hop : T.Opposite (L (z j)) (L (z (j + 3))) := by
    have hh := TangentCone.opposite_mid_logs h (z j) (z (j + 3))
    rw [hc j] at hh
    exact hh
  have hupper := T.opposite_pairing (TangentCone.catZero h c) hop (L (z i))
  rw [T.pairing_comm (L (z j)), T.pairing_comm (L (z (j + 3)))] at hupper
  have hl := TangentCone.pairing_log_ge h c (z i) (z j)
  have hl' := TangentCone.pairing_log_ge h c (z i) (z (j + 3))
  have hsum : dist (z i) (z j) ^ 2 + dist (z i) (z (j + 3)) ^ 2 = 3 := by
    rw [hd, hd]
    exact_mod_cast hexDistSq_opposite_sum i j
  rw [hr i, hr j] at hl
  rw [hr i, hr (j + 3)] at hl'
  change (3 / 4 + 3 / 4 - dist (z i) (z j) ^ 2) / 2 ≤
    T.pairing (L (z i)) (L (z j)) at hl
  change (3 / 4 + 3 / 4 - dist (z i) (z (j + 3)) ^ 2) / 2 ≤
    T.pairing (L (z i)) (L (z (j + 3))) at hl'
  have hp : T.pairing (L (z i)) (L (z j)) =
      (3 / 2 - dist (z i) (z j) ^ 2) / 2 := by linarith
  have hn (k : Fin 6) : T.normSq (L (z k)) = 3 / 4 := by
    exact (TangentCone.normSq_log h c (z k)).trans (hr k)
  unfold ConeData.pairing at hp
  rw [hn i, hn j] at hp
  change dist (L (z i)) (L (z j)) = dist (z i) (z j)
  nlinarith [dist_nonneg (x := L (z i)) (y := L (z j)), dist_nonneg (x := z i) (y := z j)]

/-- Every central midpoint comparison in the core hexagon is an equality. -/
theorem central_mid (D : MetricHexagon z) (h : CATZero X) (i j : Fin 6) :
    dist (CATZero.mid h (z 0) (z 3)) (CATZero.mid h (z i) (z j)) ^ 2 =
      3 / 4 - (hexDistSq i j : ℝ) / 4 := by
  have he := TangentCone.cn_eq_of_log_dist h (CATZero.mid h (z 0) (z 3)) (z i) (z j)
    (D.log_dist h i j) (t := 1 / 2) (by norm_num)
  rw [D.radius h i, D.radius h j, (D.rigidity h).1 i j] at he
  change dist _ (CATZero.mid h (z i) (z j)) ^ 2 = _ at he
  linarith

end MetricHexagon
end HyperbolicObstruction


noncomputable section
namespace HyperbolicObstruction
namespace IncidenceTemplate
open scoped BigOperators

/-- Points A,B,C,D followed by the three remaining nonzero vectors. -/
def vector : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![1,1,0], ![1,0,1], ![0,1,1]]

/-- Lines are the kernels of the seven nonzero linear functionals. -/
def Incident (i l : Fin 7) : Prop := ∑ j, vector i j * vector l j = 0

instance (i l : Fin 7) : Decidable (Incident i l) := inferInstanceAs (Decidable (_ = _))

/-- X representatives occupy 0,...,6 and the four Y representatives 7,...,10. -/
def pointOfRepresentative (r : Fin 11) : Fin 7 :=
  if h : r.val < 7 then ⟨r.val, h⟩ else ⟨r.val - 7, by omega⟩

end IncidenceTemplate
namespace CoreGeometry
open IncidenceTemplate
abbrev Vertex := Fin 11 ⊕ Fin 7
instance : DecidableEq Vertex := instDecidableEqSum

def Adjacent : Vertex → Vertex → Prop
  | .inl r, .inr l => Incident (pointOfRepresentative r) l ∧ (r,l) ≠ (10,4)
  | .inr l, .inl r => Incident (pointOfRepresentative r) l ∧ (r,l) ≠ (10,4)
  | _, _ => False
instance (v w : Vertex) : Decidable (Adjacent v w) := by
  cases v <;> cases w <;> unfold Adjacent <;> infer_instance

def Opposite : Vertex → Vertex → Prop
  | .inl r, .inr l => ¬Incident (pointOfRepresentative r) l
  | .inr l, .inl r => ¬Incident (pointOfRepresentative r) l
  | _, _ => False
instance (v w : Vertex) : Decidable (Opposite v w) := by
  cases v <;> cases w <;> unfold Opposite <;> infer_instance

structure HexagonCode where
  a : Fin 11
  ab : Fin 7
  b : Fin 11
  bc : Fin 7
  c : Fin 11
  ca : Fin 7

def HexagonCode.vertices (H : HexagonCode) : Fin 6 → Vertex :=
  ![.inl H.a, .inr H.ab, .inl H.b, .inr H.bc, .inl H.c, .inr H.ca]

def Valid (H : HexagonCode) : Prop :=
  (∀ i : Fin 6, Adjacent (H.vertices i) (H.vertices (i+1))) ∧
  (∀ i : Fin 6, H.vertices i ≠ H.vertices (i+2)) ∧
  (∀ i : Fin 6, Opposite (H.vertices i) (H.vertices (i+3)))
instance (H : HexagonCode) : Decidable (Valid H) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def centerPair : Fin 44 → Fin 11 × Fin 7 :=
  ![(0,0), (1,1), (1,6), (2,2), (2,6), (2,5), (3,2), (3,0), (3,1), (4,1), (4,0), (4,6), (4,5), (5,2), (5,0), (5,4), (5,6), (6,2), (6,1), (6,5), (6,4), (7,0), (7,5), (7,4), (7,3), (8,1), (8,6), (8,4), (8,3), (9,2), (9,6), (9,5), (9,3), (10,2), (10,0), (10,1), (10,3), (0,5), (0,4), (0,3), (1,4), (1,3), (2,3), (3,3)]

def centerParent : Fin 44 → Fin 44 :=
  ![0, 0, 0, 0, 0, 1, 2, 2, 4, 3, 3, 6, 6, 1, 1, 5, 8, 0, 0, 2, 4, 1, 2, 4, 9, 0, 0, 5, 12, 0, 0, 1, 9, 2, 2, 16, 16, 2, 4, 9, 5, 12, 9, 12]

def centerHex : Fin 44 → HexagonCode :=
  ![⟨0, 2, 1, 0, 2, 1⟩, ⟨1, 2, 0, 1, 2, 0⟩, ⟨1, 2, 0, 6, 6, 0⟩, ⟨2, 1, 0, 2, 1, 0⟩, ⟨2, 1, 0, 6, 6, 0⟩, ⟨2, 0, 1, 5, 5, 1⟩, ⟨3, 5, 1, 2, 0, 6⟩, ⟨3, 5, 1, 0, 6, 6⟩, ⟨3, 4, 2, 1, 0, 6⟩, ⟨4, 4, 2, 1, 0, 2⟩, ⟨4, 4, 2, 0, 1, 2⟩, ⟨4, 4, 3, 6, 0, 2⟩, ⟨4, 4, 3, 5, 1, 2⟩, ⟨5, 5, 1, 2, 0, 1⟩, ⟨5, 5, 1, 0, 2, 1⟩, ⟨5, 1, 2, 4, 3, 5⟩, ⟨5, 5, 3, 6, 0, 1⟩, ⟨6, 6, 0, 2, 1, 0⟩, ⟨6, 6, 0, 1, 2, 0⟩, ⟨6, 0, 1, 5, 3, 6⟩, ⟨6, 0, 2, 4, 3, 6⟩, ⟨7, 2, 1, 0, 2, 1⟩, ⟨7, 2, 1, 5, 3, 6⟩, ⟨7, 1, 2, 4, 3, 6⟩, ⟨7, 2, 4, 3, 5, 1⟩, ⟨8, 2, 0, 1, 2, 0⟩, ⟨8, 2, 0, 6, 6, 0⟩, ⟨8, 0, 2, 4, 3, 5⟩, ⟨8, 2, 4, 3, 5, 5⟩, ⟨9, 1, 0, 2, 1, 0⟩, ⟨9, 1, 0, 6, 6, 0⟩, ⟨9, 0, 1, 5, 5, 1⟩, ⟨9, 4, 4, 3, 5, 1⟩, ⟨10, 5, 1, 2, 0, 6⟩, ⟨10, 5, 1, 0, 6, 6⟩, ⟨10, 5, 5, 1, 0, 6⟩, ⟨10, 5, 5, 3, 6, 6⟩, ⟨0, 2, 1, 5, 3, 6⟩, ⟨0, 1, 2, 4, 3, 6⟩, ⟨0, 2, 4, 3, 5, 1⟩, ⟨1, 0, 2, 4, 3, 5⟩, ⟨1, 2, 4, 3, 5, 5⟩, ⟨2, 4, 4, 3, 5, 1⟩, ⟨3, 4, 4, 3, 5, 5⟩]

def pointIndex : Fin 11 → Fin 44 :=
  ![0, 1, 3, 6, 9, 13, 17, 21, 25, 29, 33]

def lineIndex : Fin 7 → Fin 44 :=
  ![0, 1, 3, 24, 15, 5, 2]

def lineHex : Fin 7 → Fin 7 → HexagonCode :=
  ![![⟨0, 2, 1, 0, 2, 1⟩, ⟨2, 0, 1, 2, 0, 1⟩, ⟨1, 0, 2, 1, 0, 2⟩, ⟨6, 0, 1, 2, 4, 3⟩, ⟨2, 0, 1, 5, 3, 4⟩, ⟨1, 0, 2, 4, 3, 5⟩, ⟨6, 0, 1, 2, 0, 6⟩], ![⟨2, 1, 0, 2, 1, 0⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨0, 1, 2, 0, 1, 2⟩, ⟨5, 1, 0, 2, 4, 3⟩, ⟨2, 1, 0, 6, 3, 4⟩, ⟨5, 1, 0, 2, 1, 5⟩, ⟨0, 1, 2, 4, 3, 6⟩], ![⟨1, 2, 0, 1, 2, 0⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨4, 2, 0, 1, 5, 3⟩, ⟨4, 2, 0, 1, 2, 4⟩, ⟨1, 2, 0, 6, 3, 5⟩, ⟨0, 2, 1, 5, 3, 6⟩], ![⟨6, 3, 4, 2, 1, 0⟩, ⟨5, 3, 4, 2, 0, 1⟩, ⟨4, 3, 5, 1, 0, 2⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨4, 3, 5, 1, 2, 4⟩, ⟨5, 3, 4, 2, 1, 5⟩, ⟨6, 3, 4, 2, 0, 6⟩], ![⟨2, 4, 3, 5, 1, 0⟩, ⟨2, 4, 3, 6, 0, 1⟩, ⟨4, 4, 2, 1, 0, 2⟩, ⟨4, 4, 2, 1, 5, 3⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨3, 4, 2, 0, 1, 5⟩, ⟨3, 4, 2, 1, 0, 6⟩], ![⟨1, 5, 3, 4, 2, 0⟩, ⟨5, 5, 1, 2, 0, 1⟩, ⟨1, 5, 3, 6, 0, 2⟩, ⟨5, 5, 1, 2, 4, 3⟩, ⟨3, 5, 1, 0, 2, 4⟩, ⟨0, 2, 1, 0, 2, 1⟩, ⟨3, 5, 1, 2, 0, 6⟩], ![⟨6, 6, 0, 2, 1, 0⟩, ⟨0, 6, 3, 4, 2, 1⟩, ⟨0, 6, 3, 5, 1, 2⟩, ⟨6, 6, 0, 2, 4, 3⟩, ⟨3, 6, 0, 1, 2, 4⟩, ⟨3, 6, 0, 2, 1, 5⟩, ⟨0, 2, 1, 0, 2, 1⟩]]


lemma centerHex_valid (n : Fin 44) : Valid (centerHex n) := by
  fin_cases n <;> decide

lemma centerHex_pair (n : Fin 44) :
    (centerHex n).a = (centerPair n).1 ∧ (centerHex n).bc = (centerPair n).2 := by
  fin_cases n <;> decide

lemma centerHex_parent (n : Fin 44) (hn : n ≠ 0) :
    centerParent n < n ∧ (centerHex n).b = (centerPair (centerParent n)).1 ∧
      (centerHex n).ca = (centerPair (centerParent n)).2 := by
  fin_cases n <;> first | contradiction | decide

lemma centerPair_complete : ∀ r l, ¬Incident (pointOfRepresentative r) l →
    ∃ n : Fin 44, centerPair n = (r,l) := by
  decide

lemma pointIndex_correct : ∀ r, (centerPair (pointIndex r)).1 = r := by decide
lemma lineIndex_correct : ∀ l, (centerPair (lineIndex l)).2 = l := by decide

lemma lineHex_valid (l m : Fin 7) (hne : l ≠ m) : Valid (lineHex l m) := by
  fin_cases l <;> fin_cases m <;> first | contradiction | decide

lemma lineHex_coordinates (l m : Fin 7) (hne : l ≠ m) :
    (lineHex l m).ab = l ∧ (lineHex l m).ca = m := by
  fin_cases l <;> fin_cases m <;> first | contradiction | decide

end CoreGeometry
end HyperbolicObstruction


noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry
open IncidenceTemplate

/-- Membership of an (unoriented) core edge in the fan over `i`. Adjacency is
imposed separately. The exceptional loose edge belongs to no fan. -/
def InFan (i : Fin 7) : Vertex → Vertex → Prop
  | .inl r, .inr l => pointOfRepresentative r = i ∧ (r,l) ≠ (3,4)
  | .inr l, .inl r => pointOfRepresentative r = i ∧ (r,l) ≠ (3,4)
  | _, _ => False

instance (i : Fin 7) (a b : Vertex) : Decidable (InFan i a b) := by
  cases a <;> cases b <;> unfold InFan <;> infer_instance

lemma Adjacent.symm {a b : Vertex} (hab : Adjacent a b) : Adjacent b a := by
  cases a <;> cases b <;> exact hab

lemma Opposite.symm {a b : Vertex} (hab : Opposite a b) : Opposite b a := by
  cases a <;> cases b <;> exact hab

lemma Adjacent.not_opposite {a b : Vertex} (hab : Adjacent a b) : ¬ Opposite a b := by
  cases a <;> cases b <;> simp_all [Adjacent, Opposite]

/-- The three-edge fan quota, expressed without choosing an orientation for
its fields. With distinct successive fields this says at most two per fan. -/
def ThreeQuota (a b c d : Vertex) : Prop :=
  ∀ i, ¬ (InFan i a b ∧ InFan i b c ∧ InFan i c d)

instance (a b c d : Vertex) : Decidable (ThreeQuota a b c d) :=
  inferInstanceAs (Decidable (∀ _i, ¬ (_ ∧ _ ∧ _)))

lemma threeQuota_of_opposite {a b c d : Vertex}
    (hab : Adjacent a b) (hbc : Adjacent b c) (hcd : Adjacent c d)
    (had : Opposite a d) : ThreeQuota a b c d := by
  intro i hi
  rcases hi with ⟨hi₁, hi₂, hi₃⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [Adjacent, Opposite, InFan]

/-- Exactly the core path distances in Proposition `configuration` (i).
The third condition uses distinct fields and the actual fan quota; the
exceptional loose edge is not charged to the D fan. -/
structure MetricCore {X : Type*} [MetricSpace X] (z : Vertex → X) : Prop where
  side : ∀ a b, Adjacent a b → dist (z a) (z b) ^ 2 = 1
  twoStep : ∀ a b c, Adjacent a b → Adjacent b c → a ≠ c →
    dist (z a) (z c) ^ 2 = 2
  threeStep : ∀ a b c d, Adjacent a b → Adjacent b c → Adjacent c d →
    a ≠ c → b ≠ d → ThreeQuota a b c d → 3 ≤ dist (z a) (z d) ^ 2

namespace MetricCore
variable {X : Type*} [MetricSpace X] {z : Vertex → X} (D : MetricCore z)
include D

theorem three_of_opposite {a b c d : Vertex}
    (hab : Adjacent a b) (hbc : Adjacent b c) (hcd : Adjacent c d)
    (had : Opposite a d) : 3 ≤ dist (z a) (z d) ^ 2 := by
  apply D.threeStep a b c d hab hbc hcd
  · intro he
    subst c
    exact hcd.not_opposite had
  · intro he
    subst d
    exact hab.not_opposite had
  · exact threeQuota_of_opposite hab hbc hcd had

theorem hexagon (H : HexagonCode) (hH : Valid H) : MetricHexagon (z ∘ H.vertices) := by
  constructor
  · intro i
    exact D.side _ _ (hH.1 i)
  · intro i
    apply D.twoStep _ (H.vertices (i + 1)) _ (hH.1 i)
    · simpa [add_assoc] using hH.1 (i + 1)
    · exact hH.2.1 i
  · intro i
    apply D.three_of_opposite (hH.1 i)
    · exact hH.1 (i + 1)
    · convert hH.1 (i + 2) using 1 <;> fin_cases i <;> rfl
    · exact hH.2.2 i

/-- A fixed actual opposite pair defines the common center. -/
def center (h : CATZero X) : X := CATZero.mid h (z (.inl 0)) (z (.inr 0))

theorem centerPairs (h : CATZero X) (n : Fin 44) :
    CATZero.mid h (z (.inl (centerPair n).1)) (z (.inr (centerPair n).2)) =
      center (z := z) h := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rfl
    · obtain ⟨hlt, ha, hb⟩ := centerHex_parent n hn
      have hh := ((D.hexagon (centerHex n) (centerHex_valid n)).rigidity h).2 (2 : Fin 6)
      change CATZero.mid h (z (.inl (centerHex n).b)) (z (.inr (centerHex n).ca)) =
        CATZero.mid h (z (.inl (centerHex n).a)) (z (.inr (centerHex n).bc)) at hh
      rw [ha, hb, (centerHex_pair n).1, (centerHex_pair n).2] at hh
      exact hh.symm.trans (ih (centerParent n) hlt)

theorem hexagon_center (h : CATZero X) (H : HexagonCode) (hH : Valid H) :
    CATZero.mid h (z (H.vertices 0)) (z (H.vertices 3)) = center (z := z) h := by
  have ho := hH.2.2 (0 : Fin 6)
  change ¬ Incident (pointOfRepresentative H.a) H.bc at ho
  obtain ⟨n, hn⟩ := centerPair_complete H.a H.bc ho
  have he := D.centerPairs h n
  rw [hn] at he
  exact he

theorem radius_point (h : CATZero X) (r : Fin 11) :
    dist (center (z := z) h) (z (.inl r)) ^ 2 = 3 / 4 := by
  let H := centerHex (pointIndex r)
  have he := (D.hexagon H (centerHex_valid _)).radius h (0 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (centerHex_valid _)] at he
  change dist (center (z := z) h) (z (.inl (centerHex (pointIndex r)).a)) ^ 2 = _ at he
  rw [(centerHex_pair _).1, pointIndex_correct] at he
  exact he

theorem radius_line (h : CATZero X) (l : Fin 7) :
    dist (center (z := z) h) (z (.inr l)) ^ 2 = 3 / 4 := by
  let H := centerHex (lineIndex l)
  have he := (D.hexagon H (centerHex_valid _)).radius h (3 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (centerHex_valid _)] at he
  change dist (center (z := z) h) (z (.inr (centerHex (lineIndex l)).bc)) ^ 2 = _ at he
  rw [(centerHex_pair _).2, lineIndex_correct] at he
  exact he

theorem line_dist (h : CATZero X) (l m : Fin 7) (hne : l ≠ m) :
    dist (z (.inr l)) (z (.inr m)) ^ 2 = 2 := by
  have he := ((D.hexagon (lineHex l m) (lineHex_valid l m hne)).rigidity h).1
    (1 : Fin 6) (5 : Fin 6)
  change dist (z (.inr (lineHex l m).ab)) (z (.inr (lineHex l m).ca)) ^ 2 = (2 : ℕ) at he
  rw [(lineHex_coordinates _ _ hne).1, (lineHex_coordinates _ _ hne).2] at he
  exact_mod_cast he

theorem line_flat (h : CATZero X) (l m : Fin 7) (hne : l ≠ m) :
    dist (center (z := z) h) (CATZero.mid h (z (.inr l)) (z (.inr m))) ^ 2 = 1 / 4 := by
  let H := lineHex l m
  have he := (D.hexagon H (lineHex_valid l m hne)).central_mid h (1 : Fin 6) (5 : Fin 6)
  simp only [Function.comp_apply] at he
  rw [D.hexagon_center h H (lineHex_valid l m hne)] at he
  change dist (center (z := z) h)
    (CATZero.mid h (z (.inr (lineHex l m).ab)) (z (.inr (lineHex l m).ca))) ^ 2 =
      3 / 4 - (2 : ℕ) / 4 at he
  rw [(lineHex_coordinates _ _ hne).1, (lineHex_coordinates _ _ hne).2] at he
  norm_num at he ⊢
  exact he

end MetricCore
end CoreGeometry
end HyperbolicObstruction

noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry

def xRep : Fin 4 → Fin 11 := ![0,1,2,3]
def yRep : Fin 4 → Fin 11 := ![7,8,9,10]
/-- AB, AC, AD, BC, BD, CD in the fixed linear-functional indexing. -/
def sixLine : Fin 6 → Fin 7 := ![2,1,6,0,5,4]

lemma sixLine_injective : Function.Injective sixLine := by decide
lemma xy_distinct (i : Fin 4) : xRep i ≠ yRep i := by fin_cases i <;> decide
lemma fullLines_x (i : Fin 4) (a : Fin 6) (ha : a ∈ fullLines i) :
    Adjacent (.inl (xRep i)) (.inr (sixLine a)) := by
  fin_cases i <;> fin_cases a <;> first | (solve | simp [fullLines] at ha) | decide
lemma fullLines_y (i : Fin 4) (a : Fin 6) (ha : a ∈ fullLines i) :
    Adjacent (.inl (yRep i)) (.inr (sixLine a)) := by
  fin_cases i <;> fin_cases a <;> first | (solve | simp [fullLines] at ha) | decide

/-- The three-field, two-fractional-geodesic inequality in the source's
configuration proposition, at the exceptional missing incidence. -/
def ExceptionalTest {X : Type*} [MetricSpace X] (h : CATZero X) (z : Vertex → X) : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    t ^ 2 * (1 / 2 + 1) ≤
      dist (CATZero.segment h (z (.inr 4)) (CATZero.mid h (z (.inl 2)) (z (.inl 9))) t)
        (CATZero.segment h (z (.inr 4)) (z (.inl 3)) t) ^ 2

namespace MetricCore
variable {X : Type*} [MetricSpace X] {z : Vertex → X} (D : MetricCore z)

/-- Assemble the source's actual graph configuration, rather than assuming
common centers or tangent-cone distances, into the proved obstruction. -/
def toObstruction (h : CATZero X) (he : ExceptionalTest h z) : FiniteObstructionData h where
  c := center (z := z) h
  x := fun i => z (.inl (xRep i))
  y := fun i => z (.inl (yRep i))
  line := fun i => z (.inr (sixLine i))
  radiusX := fun i => D.radius_point h (xRep i)
  radiusY := fun i => D.radius_point h (yRep i)
  radiusLine := fun i => D.radius_line h (sixLine i)
  lineDist := fun a b hab => D.line_dist h _ _ (sixLine_injective.ne hab)
  lineFlat := fun a b hab => D.line_flat h _ _ (sixLine_injective.ne hab)
  square := by
    intro i a b ha hb hab
    constructor
    · exact D.side _ _ (fullLines_x i a ha)
    · exact D.side _ _ (fullLines_y i a ha).symm
    · exact D.side _ _ (fullLines_y i b hb)
    · exact D.side _ _ (fullLines_x i b hb).symm
    · exact D.twoStep _ _ _ (fullLines_x i a ha) (fullLines_y i a ha).symm
        (by simpa only [ne_eq, Sum.inl.injEq] using xy_distinct i)
    · exact D.line_dist h _ _ (sixLine_injective.ne hab)
  twoStepX := D.twoStep (.inl 2) (.inr 4) (.inl 3) (by decide) (by decide) (by decide)
  twoStepY := D.twoStep (.inl 9) (.inr 4) (.inl 3) (by decide) (by decide) (by decide)
  loose := D.side (.inr 4) (.inl 3) (by decide)
  missing := D.threeStep (.inl 10) (.inr 6) (.inl 3) (.inr 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  fractional := he

include D

/-- No CAT(0) space contains the exact limiting core configuration of
Proposition `configuration`, including its exceptional fractional test. -/
theorem impossible (h : CATZero X) (he : ExceptionalTest h z) : False :=
  no_finite_obstruction h (D.toObstruction h he)

end MetricCore
end CoreGeometry
end HyperbolicObstruction


noncomputable section
open scoped BigOperators ENNReal
namespace HyperbolicObstruction
namespace MetricScale
universe u
@[ext] structure Space (r : ℝ) (hr : 0 < r) (X : Type u) where
  val : X

variable {r : ℝ} {hr : 0 < r} {X : Type u} [MetricSpace X]

instance : MetricSpace (Space r hr X) where
  dist x y := r * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp only [dist_comm]
  dist_triangle x y z := by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left
      (dist_triangle x.val y.val z.val) hr.le
  eq_of_dist_eq_zero {x y} h := by
    apply Space.ext
    exact dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr.ne')

lemma dist_eq (x y : Space r hr X) : dist x y = r * dist x.val y.val := rfl

variable (h : CATZero X)
include h

theorem catZero : CATZero (Space r hr X) := by
  intro x y
  refine ⟨fun t => ⟨CATZero.segment h x.val y.val t⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).1
  · apply Space.ext
    exact (CATZero.segment_spec h _ _).2.1
  · intro s hs t ht
    change r * dist (CATZero.segment h x.val y.val s) (CATZero.segment h x.val y.val t) =
      |s - t| * (r * dist x.val y.val)
    rw [CATZero.segment_dist h _ _ hs ht]
    ring
  · intro z t ht
    have hi := mul_le_mul_of_nonneg_left (CATZero.segment_cn h x.val y.val z.val ht)
      (sq_nonneg r)
    simp only [dist_eq]
    nlinarith only [hi]

lemma val_segment (x y : Space r hr X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (CATZero.segment (catZero h) x y t).val = CATZero.segment h x.val y.val t := by
  let z : Space r hr X := ⟨CATZero.segment h x.val y.val t⟩
  have he : z = CATZero.segment (catZero h) x y t := by
    apply CATZero.eq_segment_of_dist (catZero h) ht
    · change r * dist x.val (CATZero.segment h x.val y.val t) = t * (r * dist x.val y.val)
      rw [CATZero.segment_left h _ _ ht]
      ring
    · change r * dist (CATZero.segment h x.val y.val t) y.val = (1 - t) * (r * dist x.val y.val)
      rw [CATZero.segment_right h _ _ ht]
      ring
  exact congrArg Space.val he.symm

end MetricScale


end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI

end
