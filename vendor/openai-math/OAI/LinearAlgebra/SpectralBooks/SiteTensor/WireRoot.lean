-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.StudentThreshold
import OAI.LinearAlgebra.SpectralBooks.StudentOptimizer
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.IncrementLimit
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat

-- OAI/LinearAlgebra/SpectralBooks/SpectralPlacementPrices/ShortenPrice.lean
section

/-! # Placement prices used in the two-cut comparison -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {E K : Type*} [MetricSpace E] [Field K]
    (P : SpectralPlacementPrices K E)

/-- A single price normalization applies to all formats at a fixed placement.
The constant placement has price zero on all tensors. -/
theorem all_zero_or_normalized_at (p : I → E) :
    (∀ T : Raw.{0} I K, P.price T p = 0) ∨
      ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ),
        0 < c ∧ ∀ T : Raw.{0} I K, P.price T p = rawLogPrice φ c T := by
  obtain ⟨g, hg, hp⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · exact Or.inl fun T => (hp T).trans (classPrice_zero _)
  · exact Or.inr ⟨φ, c, hc, fun T => (hp T).trans (classPrice_scaled_log φ c _)⟩

theorem placed_mono (p : I → E) {X Y : Raw.{0} I K} (h : X.Restricts Y) :
    P.price X p ≤ P.price Y p := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, hc, hp⟩
  · simp [hz]
  · simpa only [hp] using rawLogPrice_mono φ hc.le h

theorem placed_product (p : I → E) {X Y : Raw.{0} I K} (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) :
    P.price (X.mul Y) p = P.price X p + P.price Y p := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  · simp only [hp, rawLogPrice_mul φ c X Y hx hy]

/-- A fixed placement costs at most one constant extra for a sum of two tensors,
independently of all leg dimensions. -/
theorem exists_binary_sum_overhead (p : I → E) : ∃ C : ℝ,
    ∀ {A : I → Type} [∀ i, Fintype (A i)] (T U : (∀ i, A i) → K), T + U ≠ 0 →
      P.price ⟨A, inferInstance, T + U⟩ p ≤
        max (P.price ⟨A, inferInstance, T⟩ p) (P.price ⟨A, inferInstance, U⟩ p) + C := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, hc, hp⟩
  · exact ⟨0, fun _ _ _ => by simp [hz]⟩
  refine ⟨c, ?_⟩
  intro A _ T U h
  let H : Fin 2 → (∀ i, A i) → K := ![T,U]
  have hs : ∑ i, H i = T + U := by simp [Fin.sum_univ_two, H]
  obtain ⟨j, _, hj⟩ := ordinary_sum_logb_le φ H (hs ▸ h) hc.le
  rw [hs] at hj
  simp only [hp]
  fin_cases j <;> simp [H] at hj
  · exact hj.trans (add_le_add_left (le_max_left _ _) _)
  · exact hj.trans (add_le_add_left (le_max_right _ _) _)

/-- A two-terminal identity wire of dimension q. -/
theorem placed_diagonal_pair (p : Fin 2 → E) (q : ℕ) :
    P.price (Raw.diagonal (Fin 2) K (Fin q)) p = dist (p 0) (p 1) * Real.logb 2 q := by
  rw [← P.wire p]
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  simp only [hp, rawLogPrice, ofRaw_diagonal_fin_eq_natCast, Nat.cast_ofNat]
  have he (n : ℕ) : φ.val (n : TensorClass.{0} (Fin 2) K) = n :=
    map_natCast (normalizedSpectrum.toRingHom φ) n
  rw [he q, show (2 : TensorClass.{0} (Fin 2) K) = ((2 : ℕ) : TensorClass.{0} (Fin 2) K) from rfl,
      he 2]
  norm_num [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ShiftedCrossing/ShortenTensor.lean
section

/-! # The four-terminal tensor and its two opposite cuts -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ShiftedCrossing

open SiteTensor

local instance (priority := 4000) {α : Type*} : DecidableEq α := Classical.decEq α

abbrev Site := Fin 2 ⊕ Fin 2

/-- Each wire carries its own dimension at both ends. -/
def Leg (dX dY : ℕ) : Site → Type := Sum.elim (fun _ ↦ Fin dX) (fun _ ↦ Fin dY)

instance (dX dY : ℕ) : ∀ i, Fintype (Leg dX dY i)
  | .inl _ => inferInstanceAs (Fintype (Fin dX))
  | .inr _ => inferInstanceAs (Fintype (Fin dY))

variable {K : Type*} [Field K] {dX dY r : ℕ}

def target (K : Type*) [Field K] (dX dY : ℕ) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then 1 else 0⟩

/-- On the minus cut the second pair of terminals is exchanged. -/
def partner : Bool → Fin 2 → Fin 2
  | false => id
  | true => Fin.rev

@[simp] theorem partner_partner (b : Bool) (i : Fin 2) : partner b (partner b i) = i := by
  cases b <;> simp [partner]

def cut (b : Bool) : Site → Fin 2 := Sum.elim id (partner b)

def term (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    ∑ k, ∏ j, W j (a (.inl j)) (a (.inr (partner b j))) k⟩

/-- At the two centers, the matrices of the stated factorization are precisely the
two local maps from the diagonal on the shared index. -/
theorem term_group_restricts (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) :
    ((term b W).group (cut b)).Restricts (Raw.diagonal (Fin 2) K (Fin r)) := by
  let M (j : Fin 2) (z : ((term b W).group (cut b)).Leg j) (k : Fin r) :=
    W j (z ⟨.inl j, rfl⟩) (z ⟨.inr (partner b j), partner_partner b j⟩) k
  refine ⟨M, fun x => ?_⟩
  change _ = ∑ a : Fin 2 → Fin r, (∑ k, if a = fun _ => k then (1 : K) else 0) *
    ∏ j, M j (x j) (a j)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp only [Raw.group, term]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [M]
  cases b <;> fin_cases j <;> rfl

/-- Ordinary sum decomposition into two factorizations on their respective cuts. -/
structure Factorization (K : Type*) [Field K] (dX dY rp rm : ℕ) where
  plus : Fin 2 → Fin dX → Fin dY → Fin rp → K
  minus : Fin 2 → Fin dX → Fin dY → Fin rm → K
  identity : ∀ x : ∀ i, Leg dX dY i, (target K dX dY).coeff x =
    (term false plus).coeff x + (term true minus).coeff x

theorem target_ne_zero (hx : 0 < dX) (hy : 0 < dY) : (target K dX dY).coeff ≠ 0 := by
  let a : ∀ j, Leg dX dY j
    | .inl _ => ⟨0,hx⟩
    | .inr _ => ⟨0,hy⟩
  intro h
  have hh := congrFun h a
  change (if _ then (1 : K) else 0) = 0 at hh
  rw [ite_eq_left ⟨rfl, rfl⟩] at hh
  exact one_ne_zero hh

/-- The integral matrix identity yields exactly the two fixed-format tensors over each field. -/
def Factorization.ofInt {rp rm : ℕ}
    (Lp Rp : Fin dX → Fin dY → Fin rp → ℤ) (Lm Rm : Fin dX → Fin dY → Fin rm → ℤ)
    (h : ∀ i j a b, (if i = j ∧ a = b then (1 : ℤ) else 0) =
      (∑ k, Lp i a k * Rp j b k) + ∑ k, Lm i b k * Rm j a k) :
    Factorization K dX dY rp rm where
  plus j i a k := (![Lp,Rp] j i a k : ℤ)
  minus j i a k := (![Lm,Rm] j i a k : ℤ)
  identity := by
    intro x
    let i : Fin dX := x (.inl 0)
    let j : Fin dX := x (.inl 1)
    let a : Fin dY := x (.inr 0)
    let b : Fin dY := x (.inr 1)
    have p := h i j a b
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, ∏ s, ((![Lp,Rp] s (x (.inl s)) (x (.inr (partner false s))) k : ℤ) : K)) +
        ∑ k, ∏ s, ((![Lm,Rm] s (x (.inl s)) (x (.inr (partner true s))) k : ℤ) : K)
    simp only [Fin.prod_univ_two]
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, (Lp i a k : K) * (Rp j b k : K)) + ∑ k, (Lm i b k : K) * (Rm j a k : K)
    split_ifs at p ⊢ with he
    · simpa using congrArg (Int.castRingHom K) p
    · simpa using congrArg (Int.castRingHom K) p

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ShiftedCrossing/ShortenLimits.lean
section

/-! # Passing to normalized rates in the shifted crossing

The two cuts can use different channels. Only upper bounds on their normalized
logarithms are needed. The additive price of the ordinary sum disappears after
division by the size parameter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ShiftedCrossing

open Filter Real
open scoped Topology

/-- The two wire dimensions converge at their prescribed logarithmic rates, while
the channel dimensions obey the shifted square-root bounds. -/
def AsymptoticFactorizations (K : Type*) [Field K] : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    ∃ (dx dy rp rm : ℕ → ℕ) (bp bm : ℕ → ℝ),
      (∀ᶠ n in atTop, 0 < dx n ∧ 0 < dy n ∧ Nonempty (Factorization K (dx n) (dy n) (rp n) (rm n))) ∧
      Tendsto (fun n => logb 2 (dx n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n => logb 2 (dy n) / n) atTop (𝓝 u) ∧
      (∀ᶠ n in atTop, logb 2 (rp n) / n ≤ bp n ∧ logb 2 (rm n) / n ≤ bm n) ∧
      Tendsto bp atTop (𝓝 (√(t ^ 2 + u ^ 2 + δ))) ∧
      Tendsto bm atTop (𝓝 (√(t ^ 2 + u ^ 2 - δ)))

/-- Normalizing a bound by the larger of the two finite cut costs preserves
the maximum in the limit, even if the winning cut changes with `n`. -/
theorem cost_limit {X Y Rp Rm Bp Bm : ℕ → ℝ}
    {t u bp bm xp yp dp xm ym dm C : ℝ} (hdp : 0 ≤ dp) (hdm : 0 ≤ dm)
    (hx : Tendsto (fun n => X n / n) atTop (𝓝 t)) (hy : Tendsto (fun n => Y n / n) atTop (𝓝 u))
    (hbp : Tendsto Bp atTop (𝓝 bp)) (hbm : Tendsto Bm atTop (𝓝 bm))
    (hr : ∀ᶠ n in atTop, Rp n / n ≤ Bp n ∧ Rm n / n ≤ Bm n)
    (hc : ∀ᶠ n in atTop, 2 * (X n + Y n) ≤
      max (2 * (X n * xp + Y n * yp + dp * Rp n))
        (2 * (X n * xm + Y n * ym + dm * Rm n)) + C) :
    t + u ≤ max (t * xp + u * yp + dp * bp) (t * xm + u * ym + dm * bm) := by
  have hp := ((hx.mul_const xp).add (hy.mul_const yp)).add (hbp.const_mul dp)
  have hm := ((hx.mul_const xm).add (hy.mul_const ym)).add (hbm.const_mul dm)
  have ho : Tendsto (fun n : ℕ => (C / 2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (hx.add hy)
    (by simpa only [add_zero] using (hp.max hm).add ho)
  filter_upwards [hr, hc, eventually_gt_atTop 0] with n hrn hcn hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  change X n / n + Y n / n ≤
    max (X n / n * xp + Y n / n * yp + dp * Bp n)
      (X n / n * xm + Y n / n * ym + dm * Bm n) + (C / 2) / n
  let k : ℝ := (2 * (n : ℝ))⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h := mul_le_mul_of_nonneg_right hcn hk
  rw [add_mul, max_mul_of_nonneg _ _ hk] at h
  calc
    _ = 2 * (X n + Y n) * k := by dsimp [k]; field_simp
    _ ≤ _ := h
    _ = max (X n / n * xp + Y n / n * yp + dp * (Rp n / n))
         (X n / n * xm + Y n / n * ym + dm * (Rm n / n)) + (C / 2) / n := by
       dsimp [k]
       congr 1
       · congr 1 <;> field_simp
       · ring
    _ ≤ _ := by
       gcongr
       · exact hrn.1
       · exact hrn.2

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/FermionTensor.lean
section

/-! # The two integral fermionic channels over every coefficient field -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Fermion

open scoped BigOperators Classical

/-- Reindex the ordered states and both channels by finite ordinals, then
reduce the integral identity over the chosen field. -/
def Factors.toFactorization {I A P M : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Fintype P] [Fintype M]
    (F : Factors I A P M) (hF : ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0)
    (K : Type*) [Field K] : ShiftedCrossing.Factorization K
      (Fintype.card I) (Fintype.card A) (Fintype.card P) (Fintype.card M) := by
  let c (T : Type) [Fintype T] := (Fintype.equivFin T).symm
  apply ShiftedCrossing.Factorization.ofInt
    (fun i α k ↦ F.plusLeft (c I i) (c A α) (c P k))
    (fun j β k ↦ F.plusRight (c I j) (c A β) (c P k))
    (fun i β k ↦ F.minusLeft (c I i) (c A β) (c M k))
    (fun j α k ↦ F.minusRight (c I j) (c A α) (c M k))
  intro i j α β
  have h := hF (c I i) (c I j) (c A α) (c A β)
  simp only [Equiv.apply_eq_iff_eq, Factors.entry] at h
  by_cases he : i = j ∧ α = β <;> simp only [he, ↓reduceIte] at h ⊢ <;> rw [← h] <;> congr 1
  all_goals
    apply Fintype.sum_equiv (Fintype.equivFin _) _ _
    simp [c]

/-- Integer channel sizes for input doubled energies `H,E` and integer shift `s`. -/
theorem finite_factorization {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y) (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    (H E : ℕ) (s : ℤ) (B : Matrix (Label H) (Label H) ℤ)
    (hB : B * (Matrix.of fun i j : Label H ↦ C i.val j.val) = 1) (K : Type*) [Field K] :
    Nonempty (ShiftedCrossing.Factorization K ((states H).card-1) (states E).card
      ((H+1)^3 * (states (E+H+2*s)).card) ((H+1)^3 * (states (E+H-2*s)).card)) := by
  obtain ⟨F, hF⟩ := exists_integral_factors h hzero H E s B hB
  simpa only [Finset.card_erase_of_mem (empty_mem_states_nat H), card_channel, PlusStates, MinusStates, Fintype.card_coe] using
    (⟨F.toFactorization hF K⟩ : Nonempty _)

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ShiftedCrossing/ShortenWires.lean
section

/-! # The price of the two original opposite wires -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace ShiftedCrossing

open SiteTensor

variable {K E : Type*} [Field K] [MetricSpace E]

private abbrev wireX (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inl

private abbrev wireY (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inr

private def pairLegEquiv (dX dY : ℕ) : ∀ i : Site,
    Leg dX dY i ≃ ((wireX K dX).mul (wireY K dY)).Leg i
  | .inl j =>
    { toFun := fun x => (fun _ => x, fun h => nomatch h.property)
      invFun := fun w => w.1 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext ⟨i,hi⟩
          cases Sum.inl.inj hi
          rfl
        · funext h
          exact nomatch h.property }
  | .inr j =>
    { toFun := fun x => ((fun h => nomatch h.property), fun _ => x)
      invFun := fun w => w.2 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext h
          exact nomatch h.property
        · funext ⟨i,hi⟩
          cases Sum.inr.inj hi
          rfl }

private theorem wire_coeff {q : ℕ} (v : Fin 2 → Fin q) :
    (Raw.diagonal (Fin 2) K (Fin q)).coeff v = if v 0 = v 1 then 1 else 0 := by
  have h (a : Fin q) : v = (fun _ => a) ↔ v 0 = a ∧ v 1 = a := by
    constructor
    · rintro rfl; simp
    · intro he
      funext i
      fin_cases i <;> simp [he]
  simp only [Raw.diagonal, h, ite_and]
  simp [eq_comm]

private theorem target_product (dX dY : ℕ) : (target K dX dY).Equivalent
    ((wireX K dX).mul (wireY K dY)) := by
  apply Raw.reindex_equivalent (pairLegEquiv dX dY)
  intro a
  change (if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then (1 : K) else 0) =
    (Raw.diagonal (Fin 2) K (Fin dX)).coeff (fun j => a (.inl j)) *
    (Raw.diagonal (Fin 2) K (Fin dY)).coeff (fun j => a (.inr j))
  erw [wire_coeff (K := K) (fun j => a (.inl j)), wire_coeff (K := K) (fun j => a (.inr j))]
  have h (v : Fin 2 → Fin dX) (w : Fin 2 → Fin dY) :
      (if v 0 = v 1 ∧ w 0 = w 1 then (1 : K) else 0) =
      (if v 0 = v 1 then 1 else 0) * (if w 0 = w 1 then 1 else 0) := by
    split_ifs <;> simp_all
  convert! h (fun j => a (.inl j)) (fun j => a (.inr j))

private theorem wire_ne_zero {q : ℕ} (hq : 0 < q) :
    (Raw.diagonal (Fin 2) K (Fin q)).coeff ≠ 0 := by
  intro h
  have hh := congrFun h (fun _ => (⟨0,hq⟩ : Fin q))
  rw [wire_coeff, ite_eq_left rfl] at hh
  exact one_ne_zero hh

theorem target_price (P : SpectralPlacementPrices K E) (p : Site → E)
    {dX dY : ℕ} (hX : 0 < dX) (hY : 0 < dY) :
    P.price (target K dX dY) p =
      dist (p (.inl 0)) (p (.inl 1)) * Real.logb 2 dX +
      dist (p (.inr 0)) (p (.inr 1)) * Real.logb 2 dY := by
  have eqv := target_product (K := K) dX dY
  rw [le_antisymm (P.placed_mono p eqv.1) (P.placed_mono p eqv.2), P.placed_product p
    ((Raw.group_ne_zero_iff _ _).mpr (wire_ne_zero hX))
    ((Raw.group_ne_zero_iff _ _).mpr (wire_ne_zero hY))]
  rw [← P.group, ← P.group, P.placed_diagonal_pair, P.placed_diagonal_pair]
  rfl

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ShiftedCrossing/ShortenFinite.lean
section

/-! # The finite two-center estimate for shifted crossing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace ShiftedCrossing

open SiteTensor

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

private def ends (v : E) : Fin 2 → E := ![v,-v]

private def terminals (x y : E) : Site → E := Sum.elim (ends x) (ends y)

private theorem dist_opposite (v : E) : dist v (-v) = 2 * ‖v‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul]
  norm_num

private theorem cost_of_term {dx dy r : ℕ} (P : SpectralPlacementPrices K E)
    (x y z : E) (b : Bool) (W : Fin 2 → Fin dx → Fin dy → Fin r → K) :
    P.price (term b W) (terminals x y) ≤
      2 * (Real.logb 2 dx * ‖x-z‖ + Real.logb 2 dy * ‖(if b then -y else y)-z‖ +
        ‖z‖ * Real.logb 2 r) := by
  let T := term b W
  have hr := P.placed_mono (ends z) (term_group_restricts b W)
  rw [P.placed_diagonal_pair] at hr
  have ht := P.transport T (terminals x y) (ends z ∘ cut b)
  rw [Real.dist_eq, P.group] at ht
  have hu := (abs_le.mp ht).2
  have hd : dist (ends z 0) (ends z 1) = 2 * ‖z‖ := dist_opposite z
  rw [hd] at hr
  have hsum : (∑ i : Site, dist (terminals x y i) ((ends z ∘ cut b) i) *
      Real.logb 2 (Fintype.card (T.Leg i))) =
      2 * (Real.logb 2 dx * ‖x-z‖ + Real.logb 2 dy * ‖(if b then -y else y)-z‖) := by
    have cardX (j : Fin 2) : Fintype.card (T.Leg (.inl j)) = dx := Fintype.card_fin dx
    have cardY (j : Fin 2) : Fintype.card (T.Leg (.inr j)) = dy := Fintype.card_fin dy
    have hd (v w : E) : dist v (-w) = dist (-v) w := by rw [← dist_neg_neg v (-w), neg_neg]
    cases b <;> simp [Fintype.sum_sum_type, Fin.sum_univ_two, terminals, cut, partner, ends,
      cardX, cardY, ← dist_eq_norm, hd y z] <;> ring
  rw [hsum] at hu
  dsimp only [T] at hu
  linarith

/-- The two cut costs bound the original wires up to one placement-dependent
constant. The same constant works for every choice of dimensions and factors. -/
theorem exists_finite_placement_bound (P : SpectralPlacementPrices K E) (x y p m : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ C : ℝ, ∀ {dx dy rp rm : ℕ}, 0 < dx → 0 < dy → Factorization K dx dy rp rm →
    2 * (Real.logb 2 dx + Real.logb 2 dy) ≤
      max (2 * (Real.logb 2 dx * ‖x-p‖ + Real.logb 2 dy * ‖y-p‖ + ‖p‖ * Real.logb 2 rp))
        (2 * (Real.logb 2 dx * ‖x-m‖ + Real.logb 2 dy * ‖-y-m‖ + ‖m‖ * Real.logb 2 rm)) + C := by
  obtain ⟨C, hC⟩ := P.exists_binary_sum_overhead (terminals x y)
  refine ⟨C, ?_⟩
  intro dx dy rp rm hdx hdy F
  let U : (∀ i, Leg dx dy i) → K := (term false F.plus).coeff
  let V : (∀ i, Leg dx dy i) → K := (term true F.minus).coeff
  have hid : (target K dx dy).coeff = U + V := funext F.identity
  have hs := hC U V (hid ▸ target_ne_zero hdx hdy)
  have heq : (⟨Leg dx dy, inferInstance, U + V⟩ :
      Raw Site K) = target K dx dy := by
    exact congrArg (fun f => (⟨Leg dx dy, inferInstance, f⟩ : Raw Site K)) hid.symm
  rw [heq, target_price P _ hdx hdy] at hs
  change dist x (-x) * _ + dist y (-y) * _ ≤
    max (P.price (term false F.plus) _) (P.price (term true F.minus) _) + C at hs
  rw [dist_opposite, dist_opposite, hx, hy, mul_one, ← mul_add] at hs
  exact hs.trans <| add_le_add_left (max_le_max (cost_of_term P x y p false F.plus)
    (cost_of_term P x y m true F.minus)) C

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ShiftedCrossing/ShiftedCost.lean
section

/-! # The limiting shifted crossing in a normed spectral space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace ShiftedCrossing

open Real Filter
open scoped Topology

/-- Apply the two-cut tensor bound at each admissible size and take normalized
logarithmic rates. The sum overhead depends only on the placement. -/
theorem AsymptoticFactorizations.shiftedCrossingCost {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : AsymptoticFactorizations K) (P : SpectralPlacementPrices K E) :
    ShiftedCrossingCost E := by
  intro x y hx hy t u δ ht hu hlo hhi p m
  obtain ⟨dx, dy, rp, rm, bp, bm, hfac, hdx, hdy, hr, hbp, hbm⟩ :=
    h t u δ ht hu hlo hhi
  obtain ⟨C, finite⟩ := exists_finite_placement_bound P x y p m hx hy
  apply cost_limit (C := C) (Rp := fun n => Real.logb 2 (rp n))
    (Rm := fun n => Real.logb 2 (rm n)) (norm_nonneg p) (norm_nonneg m) hdx hdy hbp hbm hr
  filter_upwards [hfac] with n hn
  obtain ⟨hx, hy, ⟨F⟩⟩ := hn
  exact finite hx hy F

end ShiftedCrossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/Split.lean
section

/-! # Local restrictions for the two exterior factorizations

The background indices carry arbitrary coefficients and arbitrary placements.
The three additional indices of a child are the fresh mark, exterior column,
and exterior row in that order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Relocation

variable {I J Q H M : Type} {K : Type*} {A : I → Type}
variable [Fintype I] [Fintype J] [∀ i, Fintype (A i)]
variable [Fintype Q] [Fintype H] [Fintype M] [CommSemiring K]

/-- A coefficient array with one distinguished factor. -/
def marked (A : I → Type) [∀ i, Fintype (A i)] (Q : Type) [Fintype Q]
    (T : (∀ i, A i) → Q → K) : Raw (I ⊕ Unit) K where
  Leg := Sum.elim A (fun _ => Q)
  finiteLeg := fun k => by
    rcases k with i | _
    · exact inferInstanceAs (Fintype (A i))
    · exact inferInstanceAs (Fintype Q)
  coeff x := T (fun i => x (.inl i)) (x (.inr ()))

/-- A split coefficient array with independent mark, column, and row factors. -/
def split (A : I → Type) [∀ i, Fintype (A i)] (Q H : Type) [Fintype Q] [Fintype H]
    (S : (∀ i, A i) → Q → H → H → K) : Raw (I ⊕ Fin 3) K where
  Leg := Sum.elim A ![Q,H,H]
  finiteLeg := fun k => by
    rcases k with i | t
    · exact inferInstanceAs (Fintype (A i))
    · change Fintype (![Q,H,H] t)
      exact Fin.cases (motive := fun k => Fintype (![Q,H,H] k)) (inferInstanceAs (Fintype Q))
        (fun t => Fin.cases (motive := fun k => Fintype (![H,H] k)) (inferInstanceAs (Fintype H))
          (fun t => Fin.cases (motive := fun k => Fintype (![H] k)) (inferInstanceAs (Fintype H))
            (fun t => t.elim0) t) t) t
  coeff x := S (fun i => x (.inl i)) (x (.inr 0)) (x (.inr 1)) (x (.inr 2))

/-- Place just the marked factor, preserving all background sites. -/
def placeMark (σ : I → J) (p : J) : I ⊕ Unit → J := Sum.elim σ (fun _ => p)

/-- Place the marked factor and its exterior column and row. -/
def placeSplit (σ : I → J) (c a b : J) : I ⊕ Fin 3 → J := Sum.elim σ ![c,a,b]

/-- The first exterior factorization, in operator order DL. -/
def plusCoeff (T : (∀ i, A i) → Q → K) (L : Q → M → H → K) (D : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) : K :=
  ∑ j, ∑ m, T x j * L i m α * D j β m

/-- The second exterior factorization, in operator order LD. -/
def minusCoeff (T : (∀ i, A i) → Q → K) (D : Q → M → H → K) (L : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) : K :=
  ∑ j, ∑ m, T x j * D j m α * L i β m

/-- The wire supplying the common intermediate label for a local contraction. -/
def wire (K : Type*) (M : Type) [CommSemiring K] [Fintype M] (p q : J) : Raw J K :=
  (Raw.diagonal (Fin 2) K M).group ![p,q]

private def markTupleEquiv (A : I → Type) (Q : Type) :
    ((∀ i, A i) × Q) ≃ (∀ k : I ⊕ Unit, Sum.elim A (fun _ => Q) k) where
  toFun w k := match k with
    | .inl i => w.1 i
    | .inr _ => w.2
  invFun x := (fun i => x (.inl i), x (.inr ()))
  left_inv _ := rfl
  right_inv x := by funext k; rcases k with i | ⟨⟩ <;> rfl

/-- Two local matrices sharing a wire index, while all background indices are
copied at their own sites. This also permits the two matrices to act together. -/
theorem restricts_contraction (T : (∀ i, A i) → Q → K) (σ : I → J)
    (p q : J) (S : Raw J K) (readBg : ∀ i, S.Leg (σ i) → A i)
    (P : S.Leg p → M → K) (R : S.Leg q → Q → M → K)
    (hs : ∀ x, S.coeff x = ∑ j, ∑ m, T (fun i => readBg i (x (σ i))) j *
        P (x p) m * R (x q) j m) :
    S.Restricts (((marked A Q T).group (placeMark σ q)).mul (wire K M p q)) := by
  classical
  let U := (marked A Q T).group (placeMark σ q)
  let W := wire K M p q
  let V := U.mul W
  let E : (((∀ i, A i) × Q) × (Fin 2 → M)) ≃ (∀ k, V.Leg k) :=
    ((markTupleEquiv A Q).trans (groupIndexEquiv (placeMark σ q) (marked A Q T).Leg)).prodCongr
      (groupIndexEquiv ![p,q] (fun _ => M)) |>.trans
      (Equiv.arrowProdEquivProdArrow J U.Leg W.Leg).symm
  let ok (k : J) (x : S.Leg k) (y : V.Leg k) :=
    ∀ (i : I) (h : σ i = k), y.1 ⟨.inl i, h⟩ = readBg i (h ▸ x)
  let F (k : J) (x : S.Leg k) (y : V.Leg k) : K :=
    (if ok k x y then 1 else 0) *
      (if hp : p = k then P (hp ▸ x) (y.2 ⟨0,hp⟩) else 1) *
      (if hq : q = k then R (hq ▸ x) (y.1 ⟨.inr (),hq⟩) (y.2 ⟨1,hq⟩) else 1)
  refine ⟨F, fun x => ?_⟩
  rw [← E.sum_comp]
  let b (i : I) := readBg i (x (σ i))
  have term (s : ((∀ i, A i) × Q) × (Fin 2 → M)) :
      V.coeff (E s) * ∏ k, F k (x k) (E s k) =
        ∑ m : M, if s.1.1 = b ∧ s.2 = fun _ => m then
          T b s.1.2 * P (x p) m * R (x q) s.1.2 m else 0 := by
    have hok : (∀ k, ok k (x k) (E s k)) ↔ s.1.1 = b := by
      constructor
      · intro h
        exact funext fun i => h (σ i) i rfl
      · intro h k i hi
        subst k
        exact congrFun h i
    have hp : (∏ k, if hp : p = k then
        P (hp ▸ x k) ((E s k).2 ⟨0,hp⟩) else 1) = P (x p) (s.2 0) := by
      rw [Finset.prod_eq_single p]
      · simp only; rfl
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hq : (∏ k, if hq : q = k then
        R (hq ▸ x k) ((E s k).1 ⟨.inr (),hq⟩) ((E s k).2 ⟨1,hq⟩) else 1) =
        R (x q) s.1.2 (s.2 1) := by
      rw [Finset.prod_eq_single q]
      · simp only; rfl
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    have hcoeff : V.coeff (E s) = T s.1.1 s.1.2 * (∑ m : M, if s.2 = fun _ => m then 1 else 0) := by
      change _ * _ = _ * _
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      congr 1
    rw [hcoeff]
    change (T s.1.1 s.1.2 * (∑ m : M, if s.2 = fun _ => m then 1 else 0)) * _ = _
    have hbprod : (∏ k, if ok k (x k) (E s k) then (1 : K) else 0) =
        if s.1.1 = b then 1 else 0 := Fintype.prod_boole.trans (if_congr hok rfl rfl)
    simp only [F, Finset.prod_mul_distrib, hbprod, hp, hq]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hb : s.1.1 = b <;> by_cases hm : s.2 = fun _ => m <;>
      simp [hb, hm, mul_assoc]
  change S.coeff x = ∑ s, V.coeff (E s) * ∏ k, F k (x k) (E s k)
  simp_rw [term]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [hs]
  symm
  rw [Finset.sum_eq_single b]
  · simp [Finset.sum_comm (f := fun (z : Fin 2 → M) (m : M) => _), b]
  · intro a _ ha; simp [ha]
  · simp

/-- For DL the fresh mark and column meet at the first end, while the old
mark and row meet at the second end of the intermediate wire. -/
theorem plus_restricts_opposite (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (c b : J) :
    ((split A Q H (plusCoeff T L D)).group (placeSplit σ c c b)).Restricts
      (((marked A Q T).group (placeMark σ b)).mul (wire K M c b)) :=
  restricts_contraction T σ c b _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => L (x ⟨.inr 0,rfl⟩) m (x ⟨.inr 1,rfl⟩))
    (fun x j m => D j (x ⟨.inr 2,rfl⟩) m) (fun _ => rfl)

/-- For LD the fresh mark and row meet at the first end, and the old mark
and column meet at the second. -/
theorem minus_restricts_opposite (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (c a : J) :
    ((split A Q H (minusCoeff T D L)).group (placeSplit σ c a c)).Restricts
      (((marked A Q T).group (placeMark σ a)).mul (wire K M c a)) := by
  refine restricts_contraction T σ c a _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => L (x ⟨.inr 0,rfl⟩) (x ⟨.inr 2,rfl⟩) m)
    (fun x j m => D j m (x ⟨.inr 1,rfl⟩)) ?_
  intro x
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro m _
  exact mul_right_comm _ _ _

/-- Supplying the exterior column from an arbitrary third site. -/
theorem plus_restricts (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (c a b : J) :
    ((split A Q H (plusCoeff T L D)).group (placeSplit σ c a b)).Restricts
      ((((marked A Q T).group (placeMark σ b)).mul (wire K M c b)).mul (wire K H c a)) := by
  let S := split A Q H (plusCoeff T L D)
  have h := Raw.move_restricts_with_wire S (placeSplit σ c c b) (placeSplit σ c a b)
    (.inr 1) (by
      intro t ht
      rcases t with i | t
      · rfl
      · fin_cases t <;> first | rfl | exact (ht rfl).elim)
  exact restrict_trans h (Raw.mul_restricts (plus_restricts_opposite T L D σ c b) (restrict_refl _))

/-- Supplying the exterior row from an arbitrary third site. -/
theorem minus_restricts (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (c a b : J) :
    ((split A Q H (minusCoeff T D L)).group (placeSplit σ c a b)).Restricts
      ((((marked A Q T).group (placeMark σ a)).mul (wire K M c a)).mul (wire K H c b)) := by
  let S := split A Q H (minusCoeff T D L)
  have h := Raw.move_restricts_with_wire S (placeSplit σ c a c) (placeSplit σ c a b)
    (.inr 2) (by
      intro t ht
      rcases t with i | t
      · rfl
      · fin_cases t <;> first | rfl | exact (ht rfl).elim)
  exact restrict_trans h (Raw.mul_restricts (minus_restricts_opposite T D L σ c a) (restrict_refl _))

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/Nodes.lean
section

/-! # Placed tensors in the two-endpoint coupling proof

A wire split keeps the first mark free and appends an exterior column and row
at fixed sites. Keeping the other free index among the background legs allows
one tensor to be evaluated at all four choices of the two endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

/-- A nonzero node of the binary-wire splitting argument. Both marks can
be moved independently. The offset is the cost of exterior wires added by
earlier splits. -/
structure WireNode (K : Type*) [Field K] (J : Type) (Q : ℕ) where
  I : Type
  [finiteI : Fintype I]
  A : I → Type
  [finiteA : ∀ i, Fintype (A i)]
  other : I
  site : I → J
  T : (∀ i, A i) → Fin Q → K
  nonzero : (marked A (Fin Q) T).coeff ≠ 0
  offset : ℝ

attribute [instance] WireNode.finiteI WireNode.finiteA

namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

def cost (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (N : WireNode K J Q) (p v : J) : ℝ :=
  rawLogPrice φ c ((marked N.A (Fin Q) N.T).group
    (placeMark (Function.update N.site N.other v) p)) - N.offset

end WireNode
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/Collocation.lean
section

/-! # Collocated exterior operators in the endpoint-coupling recursion

A single exterior wire supplies the row or column at the other endpoint,
regardless of the dimension of the intermediate operator level.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Relocation

variable {I J Q H M : Type} {K : Type*} {A : I → Type}
variable [Fintype I] [Fintype J] [∀ i, Fintype (A i)]
variable [Fintype Q] [Fintype H] [Fintype M] [CommSemiring K]

private theorem copy_entry (f : H → K) (z : H) (w : K) :
    w * f z = ∑ m, (w * if m = z then 1 else 0) * f m := by
  simp [mul_ite, ite_mul]

/-- At the column endpoint, compute the entire marked matrix locally and
use one wire to supply its row to the other endpoint. -/
theorem split_restricts_at_column (T : (∀ i, A i) → Q → K)
    (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β)
    (σ : I → J) (a b : J) :
    ((split A Q H S).group (placeSplit σ a a b)).Restricts
      (((marked A Q T).group (placeMark σ a)).mul (wire K H b a)) := by
  refine restricts_contraction T σ b a _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => if m = x ⟨.inr 2,rfl⟩ then 1 else 0)
    (fun x j m => f (x ⟨.inr 0,rfl⟩) j (x ⟨.inr 1,rfl⟩) m) ?_
  intro x
  refine (hS _ _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact copy_entry (K := K) (H := H) (fun m => f (x a ⟨.inr 0,rfl⟩) j (x a ⟨.inr 1,rfl⟩) m) _ _

/-- At the row endpoint, the same computation uses the wire for the column. -/
theorem split_restricts_at_row (T : (∀ i, A i) → Q → K)
    (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β)
    (σ : I → J) (a b : J) :
    ((split A Q H S).group (placeSplit σ b a b)).Restricts
      (((marked A Q T).group (placeMark σ b)).mul (wire K H a b)) := by
  refine restricts_contraction T σ a b _ (fun i x => x ⟨.inl i, rfl⟩)
    (fun x m => if m = x ⟨.inr 1,rfl⟩ then 1 else 0)
    (fun x j m => f (x ⟨.inr 0,rfl⟩) j m (x ⟨.inr 2,rfl⟩)) ?_
  intro x
  refine (hS _ _ _ _).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  exact copy_entry (K := K) (H := H) (fun m => f (x b ⟨.inr 0,rfl⟩) j m (x b ⟨.inr 2,rfl⟩)) _ _

omit [Fintype I] [∀ i, Fintype (A i)] [Fintype H] in
theorem plusCoeff_eq (T : (∀ i, A i) → Q → K) (L : Q → M → H → K) (D : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) :
    plusCoeff T L D x i α β = ∑ j, T x j * ∑ m, L i m α * D j β m := by
  simp only [plusCoeff, Finset.mul_sum, mul_assoc]

omit [Fintype I] [∀ i, Fintype (A i)] [Fintype H] in
theorem minusCoeff_eq (T : (∀ i, A i) → Q → K) (D : Q → M → H → K) (L : Q → H → M → K)
    (x : ∀ i, A i) (i : Q) (α β : H) :
    minusCoeff T D L x i α β = ∑ j, T x j * ∑ m, D j m α * L i β m := by
  simp only [minusCoeff, Finset.mul_sum, mul_assoc]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/EndpointPrices.lean
section

/-! # Endpoint costs for one exterior split

For each child both unchanged-mark costs are bounded by the price of the
middle exterior level. Moving the mark to the other endpoint instead costs
the upper level for DL or the lower level for LD. These statements include
vanishing children and coincident endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

variable {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) {c : ℝ}

/-- The product log-price upper bound extends to zero tensors under the
convention that the price of the zero tensor is zero. -/
theorem rawLogPrice_mul_le (hc : 0 ≤ c) (X Y : Raw.{0} J K) :
    rawLogPrice φ c (X.mul Y) ≤ rawLogPrice φ c X + rawLogPrice φ c Y := by
  by_cases hx : X.coeff = 0
  · have h : (X.mul Y).coeff = 0 := funext fun x => by
      change X.coeff _ * Y.coeff _ = 0
      rw [hx]; exact zero_mul _
    rw [rawLogPrice_zero φ c _ h, rawLogPrice_zero φ c _ hx, zero_add]
    exact rawLogPrice_nonneg φ hc _
  by_cases hy : Y.coeff = 0
  · have h : (X.mul Y).coeff = 0 := funext fun x => by
      change X.coeff _ * Y.coeff _ = 0
      rw [hy]; exact mul_zero _
    rw [rawLogPrice_zero φ c _ h, rawLogPrice_zero φ c _ hy, add_zero]
    exact rawLogPrice_nonneg φ hc _
  exact (rawLogPrice_mul φ c X Y hx hy).le

namespace Relocation

variable {I Q H M : Type} {A : I → Type}
variable [Fintype I] [∀ i, Fintype (A i)] [Fintype Q] [Fintype H] [Fintype M]
variable [Nonempty H] [Nonempty M]

private theorem price_le_add_wire {D : Type} [Fintype D] [Nonempty D] (hc : 0 ≤ c)
    {X Y : Raw.{0} J K} (p q : J) (h : X.Restricts (Y.mul (wire K D p q))) :
    rawLogPrice φ c X ≤ rawLogPrice φ c Y +
      rawWireDistance φ c p q * Real.logb 2 (Fintype.card D) := by
  have hw : rawLogPrice φ c (wire K D p q) =
      rawWireDistance φ c p q * Real.logb 2 (Fintype.card D) :=
    rawLogPrice_group_diagonal φ ![p,q] c
  exact (rawLogPrice_mono φ hc h).trans ((rawLogPrice_mul_le φ hc Y _).trans_eq (by rw [hw]))

/-- Same-endpoint prices for an arbitrary single matrix acting on the mark. -/
theorem collocated_prices (hc : 0 ≤ c)
    (T : (∀ i, A i) → Q → K) (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H S).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) := by
  refine ⟨?_, price_le_add_wire φ hc a b (split_restricts_at_row T S f hS σ a b)⟩
  have h := price_le_add_wire φ hc b a (split_restricts_at_column T S f hS σ a b)
  rwa [rawWireDistance_symm φ c b a] at h

/-- All three endpoint bounds for the DL child. -/
theorem plus_endpoint_prices (hc : 0 ≤ c) (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H (plusCoeff T L D)).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) ∧
    child a ≤ parent b + t * Real.logb 2 (Fintype.card M) := by
  have h := collocated_prices φ hc T _ _ (plusCoeff_eq T L D) σ a b
  exact ⟨h.1, h.2, price_le_add_wire φ hc a b (plus_restricts_opposite T L D σ a b)⟩

/-- All three endpoint bounds for the LD child. -/
theorem minus_endpoint_prices (hc : 0 ≤ c) (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H (minusCoeff T D L)).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent a + t * Real.logb 2 (Fintype.card M) := by
  have h := collocated_prices φ hc T _ _ (minusCoeff_eq T D L) σ a b
  refine ⟨h.1, h.2, ?_⟩
  have h' := price_le_add_wire φ hc b a (minus_restricts_opposite T D L σ b a)
  rwa [rawWireDistance_symm φ c b a] at h'

end Relocation
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MarkedPower.lean
section

/-! # A finite marked basis for tensor powers

Writing the powered marked leg as a single finite type supplies precisely
the basis labels used by the exterior operators.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J Q : Type} {A : I → Type} [Fintype I] [Fintype J] [Fintype Q]
variable [∀ i, Fintype (A i)] {K : Type*} [Field K]

/-- Coefficients of a tensor power in background and marked coordinates. -/
def powerCoeff (n : ℕ) (T : (∀ i, A i) → Q → K) (x : ∀ i, Fin n → A i) (q : Fin n → Q) : K :=
  ∏ k, T (fun i => x i k) (q k)

/-- Enumerate the powered marked basis. -/
def powerMarkEquiv (Q : Type) [Fintype Q] (n : ℕ) : Fin ((Fintype.card Q)^n) ≃ (Fin n → Q) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- Coefficients of the marked power with its marked basis enumerated. -/
def finPowerCoeff (n : ℕ) (T : (∀ i, A i) → Q → K) (x : ∀ i, Fin n → A i)
    (q : Fin ((Fintype.card Q)^n)) : K :=
  powerCoeff n T x (powerMarkEquiv Q n q)

variable (n : ℕ) (T : (∀ i, A i) → Q → K)

/-- The marked power with any equivalent marking basis has the tensor power's class. -/
theorem marked_power_equivalent {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) :
    (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Equivalent
      ((marked A Q T).powerTensor n) := by
  let f (i : I ⊕ Unit) :
      (marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).Leg i ≃
        ((marked A Q T).powerTensor n).Leg i := by
    rcases i with i | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  rfl

variable [Nonempty J] (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

private theorem price_power_basis {D : Type} [Fintype D] (e : D ≃ (Fin n → Q)) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) D (fun x q => powerCoeff n T x (e q))).group σ) =
      n * rawLogPrice φ c ((marked A Q T).group σ) := by
  have h := congrArg (groupClass (K := K) σ) (ofRaw_eq_iff.mpr (marked_power_equivalent n T e))
  change ofRaw _ = ofRaw _ at h
  rw [← rawLogPrice_group_powerTensor φ c (marked A Q T) σ n]
  exact congrArg (fun S => c * Real.logb 2 (φ.val S : ℝ)) h

/-- The price of the powered coefficient array at any placement. -/
theorem rawLogPrice_marked_power (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (n : ℕ) (T : (∀ i, A i) → Q → K) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) (Fin n → Q) (powerCoeff n T)).group σ) =
      n * rawLogPrice φ c ((marked A Q T).group σ) :=
  price_power_basis n T φ c (Equiv.refl _) σ

/-- Enumerating the powered marked basis preserves the price at every placement. -/
theorem rawLogPrice_marked_finPower (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (n : ℕ) (T : (∀ i, A i) → Q → K) (σ : I ⊕ Unit → J) :
    rawLogPrice φ c ((marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n))
      (finPowerCoeff n T)).group σ) = n * rawLogPrice φ c ((marked A Q T).group σ) :=
  price_power_basis n T φ c (powerMarkEquiv Q n) σ

/-- The enumerated marked power of a nonzero tensor is nonzero. -/
theorem marked_finPower_ne_zero (hT : (marked A Q T).coeff ≠ 0) :
    (marked (fun i => Fin n → A i) (Fin ((Fintype.card Q)^n)) (finPowerCoeff n T)).coeff ≠ 0 := by
  have h := ofRaw_eq_iff.mpr (marked_power_equivalent n T (powerMarkEquiv Q n))
  intro hz
  have he := (ofRaw_eq_zero_iff _).mpr hz
  exact (Raw.powerTensor_ne_zero _ hT n) ((ofRaw_eq_zero_iff _).mp (h.symm.trans he))

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/MarkedRelocation.lean
section

/-! # Separating a distinguished factor of a placed tensor

Splitting off an arbitrary index preserves the restriction class after grouping
at the occupied sites. This allows the exterior factorizations to apply to an
update of any single index in a placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J]

/-- Coefficients of the tensor with factor `i` separated from its complement. -/
def markCoeff (T : Raw.{0} I K) (i : I)
    (x : ∀ j : {j // j ≠ i}, T.Leg j.1) (q : T.Leg i) : K :=
  T.coeff (fun j => if h : j = i then h.symm ▸ q else x ⟨j,h⟩)

/-- Placing the separated factor back at its original index restores the tensor. -/
theorem marked_group_equivalent [DecidableEq I] [CommSemiring K] (T : Raw.{0} I K) (i : I) :
    ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
      (placeMark Subtype.val i)).Equivalent T := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let p := placeMark (Subtype.val : {j // j ≠ i} → I) i
  let e (j : I) : (U.group p).Leg j ≃ T.Leg j := {
    toFun := fun z => if h : j = i then h.symm ▸ z ⟨.inr (), h.symm⟩
      else z ⟨.inl ⟨j,h⟩, rfl⟩
    invFun := fun x t => match t with
      | ⟨.inl ⟨k,_⟩,h⟩ => cast (congrArg T.Leg (show j = k from h.symm)) x
      | ⟨.inr (),h⟩ => cast (congrArg T.Leg (show j = i from h.symm)) x
    left_inv := by
      intro z
      funext t
      rcases t with ⟨⟨k,hk⟩ | ⟨⟩,h⟩
      · change k = j at h
        subst j
        simp [hk]
        rfl
      · change i = j at h
        subst j
        simp
        rfl
    right_inv := by
      intro x
      by_cases h : j = i
      · subst j
        simp
        rfl
      · simp [h]
        rfl }
  apply Raw.reindex_equivalent (X := U.group p) (Y := T) e
  intro x
  apply congrArg T.coeff
  funext j
  by_cases h : j = i
  · subst j
    simp [e]
    rfl
  · simp [e,h]
    rfl

/-- The two groupings have the same class at any update of the marked index. -/
theorem ofRaw_update_eq_mark [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    (σ : I → J) (p : J) :
    ofRaw (T.group (Function.update σ i p)) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).group
        (placeMark (σ ∘ Subtype.val) p)) := by
  classical
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  have hp : (Function.update σ i p) ∘ q = placeMark (σ ∘ Subtype.val) p := by
    funext j
    rcases j with ⟨j,h⟩ | ⟨⟩
    · exact Function.update_of_ne h _ _
    · exact Function.update_self ..
  let f := groupClass (K := K) (Function.update σ i p)
  have h : f (ofRaw (U.group q)) = f (ofRaw T) := congrArg f
    (ofRaw_eq_iff.mpr (marked_group_equivalent T i))
  calc
    _ = f (ofRaw (U.group q)) := h.symm
    _ = ofRaw (U.group ((Function.update σ i p) ∘ q)) :=
      ofRaw_eq_iff.mpr (Raw.group_group_equivalent U q (Function.update σ i p))
    _ = _ := congrArg (fun s => ofRaw (U.group s)) hp

/-- Log price at an updated placement, expressed using a separate marked leg. -/
theorem rawLogPrice_update_eq_mark [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (i : I) (σ : I → J) (p : J) :
    rawLogPrice φ c (T.group (Function.update σ i p)) =
      rawLogPrice φ c ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i)
        (markCoeff T i)).group (placeMark (σ ∘ Subtype.val) p)) := by
  simp only [rawLogPrice, ofRaw_update_eq_mark T i σ p]

/-- Changing the basis of the marked leg alone preserves mutual restriction. -/
theorem marked_reindex {A : I → Type} [∀ j, Fintype (A j)] {Q D : Type}
    [Fintype Q] [Fintype D] [CommSemiring K] (T : (∀ j, A j) → Q → K) (e : Q ≃ D) :
    (marked A Q T).Equivalent (marked A D (fun x d => T x (e.symm d))) := by
  let f (k : I ⊕ Unit) : (marked A Q T).Leg k ≃ (marked A D (fun x d => T x (e.symm d))).Leg k := by
    rcases k with k | ⟨⟩
    · exact Equiv.refl _
    · exact e
  apply Raw.reindex_equivalent f
  intro x
  exact congrArg (T (fun j => x (.inl j))) (e.symm_apply_apply _).symm

/-- For any placement, enumerate the selected factor with a finite ordinal. -/
theorem ofRaw_group_eq_markFin [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I)
    {n : ℕ} (e : T.Leg i ≃ Fin n) (σ : I → J) :
    ofRaw (T.group σ) =
      ofRaw ((marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
        (fun x q => markCoeff T i x (e.symm q))).group (placeMark (σ ∘ Subtype.val) (σ i))) := by
  have h := ofRaw_update_eq_mark T i σ (σ i)
  rw [Function.update_eq_self] at h
  exact h.trans (congrArg (groupClass (K := K) (placeMark (σ ∘ Subtype.val) (σ i)))
    (ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)))

/-- Separating the marked leg preserves nonvanishing. -/
theorem marked_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)).coeff ≠ 0 := by
  let : Nonempty I := ⟨i⟩
  let U := marked (fun j : {j // j ≠ i} => T.Leg j.1) (T.Leg i) (markCoeff T i)
  let q := placeMark (Subtype.val : {j // j ≠ i} → I) i
  apply (U.group_ne_zero_iff q).mp
  intro hz
  exact hT ((ofRaw_eq_zero_iff T).mp ((ofRaw_eq_iff.mpr (marked_group_equivalent T i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr hz)))

/-- Enumerating a marked factor preserves nonvanishing. -/
theorem marked_fin_ne_zero [DecidableEq I] [Field K] (T : Raw.{0} I K) (i : I) {n : ℕ}
    (e : T.Leg i ≃ Fin n) (hT : T.coeff ≠ 0) :
    (marked (fun j : {j // j ≠ i} => T.Leg j.1) (Fin n)
      (fun x q => markCoeff T i x (e.symm q))).coeff ≠ 0 := by
  intro hz
  exact marked_ne_zero T i hT ((ofRaw_eq_zero_iff _).mp
    ((ofRaw_eq_iff.mpr (marked_reindex (markCoeff T i) e)).trans ((ofRaw_eq_zero_iff _).mpr hz)))

/-- One enumerated marked power gives the powered prices for all placements of
the selected leg, while the background placement stays fixed. -/
theorem exists_finPower_update [DecidableEq I] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (i : I) (x : I → J) (n : ℕ) :
    ∃ S : (∀ j : {j // j ≠ i}, Fin n → T.Leg j.1) → Fin ((Fintype.card (T.Leg i))^n) → K,
      (marked _ _ S).coeff ≠ 0 ∧ ∀ p : J,
        rawLogPrice φ c ((marked _ _ S).group (placeMark (x ∘ Subtype.val) p)) =
          n * rawLogPrice φ c (T.group (Function.update x i p)) := by
  refine ⟨finPowerCoeff n (markCoeff T i), marked_finPower_ne_zero n _ (marked_ne_zero T i hT), ?_⟩
  intro p
  rw [rawLogPrice_marked_finPower, rawLogPrice_update_eq_mark φ c T i x p]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/NodeChild.lean
section

/-! # Reindexing an exterior child as a new two-mark node -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation
namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

/-- Treat the exterior row and column of a split array as new background
coordinates, fixing their sites. The fresh mark replaces the old one. -/
def child {H : Type} [Fintype H] (N : WireNode K J Q)
    (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) :
    WireNode K J Q := by
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit N.site a a b
  let A' := fun i : {i : N.I ⊕ Fin 3 // i ≠ m} => W.Leg i.1
  let S' := markCoeff W m
  refine { I := {i : N.I ⊕ Fin 3 // i ≠ m}, A := A', other := ⟨.inl N.other, by simp [m]⟩,
           site := σ ∘ Subtype.val, T := S', nonzero := ?_, offset := N.offset + loss }
  exact marked_ne_zero W m hS

theorem cost_child {H : Type} [Fintype H]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (N : WireNode K J Q) (S : (∀ i, N.A i) → Fin Q → H → H → K)
    (hS : (split N.A (Fin Q) H S).coeff ≠ 0) (a b : J) (loss : ℝ) (p v : J) :
    cost φ c (N.child S hS a b loss) p v =
      rawLogPrice φ c ((split N.A (Fin Q) H S).group
        (placeSplit (Function.update N.site N.other v) p a b)) - (N.offset + loss) := by
  classical
  let W := split N.A (Fin Q) H S
  let m : N.I ⊕ Fin 3 := .inr 0
  let σ := placeSplit (Function.update N.site N.other v) p a b
  have hp : Function.update σ m p = σ := by
    apply Function.update_eq_self_iff.mpr
    rfl
  have h := rawLogPrice_update_eq_mark φ c W m σ p
  rw [hp] at h
  unfold cost
  apply congrArg (· - (N.offset + loss))
  refine Eq.trans ?_ h.symm
  apply congrArg (fun s => rawLogPrice φ c ((marked _ _ (markCoeff W m)).group (placeMark s p)))
  let o : {i : N.I ⊕ Fin 3 // i ≠ m} := ⟨.inl N.other, by simp [m]⟩
  let : DecidableEq {i : N.I ⊕ Fin 3 // i ≠ m} := fun _ _ => Classical.propDecidable _
  change Function.update (placeSplit N.site a a b ∘ Subtype.val) o v = σ ∘ Subtype.val
  funext i
  rcases i with ⟨i | k, hi⟩
  · by_cases he : i = N.other
    · subst i
      change Function.update (placeSplit N.site a a b ∘ Subtype.val) o v o = Function.update N.site N.other v N.other
      simp
    · have hne : (⟨Sum.inl i, hi⟩ : {i : N.I ⊕ Fin 3 // i ≠ m}) ≠ o :=
        fun h => he (Sum.inl.inj (congrArg Subtype.val h))
      rw [Function.update_of_ne hne]
      exact (Function.update_of_ne he _ _).symm
  · have hne : (⟨Sum.inr k, hi⟩ : {i : N.I ⊕ Fin 3 // i ≠ m}) ≠ o := by
      intro h
      have hv := congrArg Subtype.val h
      cases hv
    rw [Function.update_of_ne hne]
    fin_cases k
    · exact (hi rfl).elim
    all_goals rfl

end WireNode
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/WireRoot.lean
section

/-! # The identity wire at the root of the relocation tree

Mark one end of a binary wire of width `n`, leaving the other end as the
only background index. Its value at arbitrary placements of the two ends
is exactly `n` times their wire distance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation.WireNode

variable {K : Type*} [Field K] {J : Type}

/-- Initial node of width `n`, before any exterior splitting. -/
def root (base : J) (n : ℕ) : WireNode K J (2^n) := by
  let W := Raw.diagonal (Fin 2) K (Fin (2^n))
  let i : Fin 2 := 0
  refine ⟨{j : Fin 2 // j ≠ i}, fun j => W.Leg j.1,
    ⟨1, by decide⟩, fun _ => base, markCoeff W i, ?_, 0⟩
  intro hz
  have hW : ofRaw W = 0 := (ofRaw_eq_iff.mpr (marked_group_equivalent W i)).symm.trans
    ((ofRaw_eq_zero_iff _).mpr (funext fun x => congrFun hz (fun k => x ((placeMark Subtype.val i) k) ⟨k, rfl⟩)))
  let label : Fin (2^n) := ⟨0, pow_pos (by decide) _⟩
  have h := congrFun ((ofRaw_eq_zero_iff W).mp hW) (fun _ => label)
  change (Raw.diagonal (Fin 2) K (Fin (2^n))).coeff (fun _ => label) = 0 at h
  simp [Raw.diagonal_coeff_at i] at h

variable [Fintype J] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

/-- The exponent table at the root consists of the pairwise distances times
the wire width, at every choice of the two marked locations. -/
theorem cost_root (c : ℝ) (base : J) (n : ℕ) (p q : J) :
    cost φ c (root base n) p q = n * rawWireDistance φ c p q := by
  let W := Raw.diagonal (Fin 2) K (Fin (2^n))
  let σ : Fin 2 → J := ![p,q]
  have hup : Function.update σ 0 p = σ := Function.update_eq_self_iff.mpr rfl
  have hg := rawLogPrice_update_eq_mark φ c W 0 σ p
  rw [hup] at hg
  let : DecidableEq {j : Fin 2 // j ≠ 0} := fun _ _ => Classical.propDecidable _
  have hb : Function.update (fun _ : {j : Fin 2 // j ≠ 0} => base) ⟨1, by decide⟩ q =
      σ ∘ Subtype.val := by
    funext j
    obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact (hj rfl).elim
    · exact Function.update_self ..
  unfold cost root
  dsimp only
  rw [sub_zero]
  erw [hb, ← hg]
  have : Nonempty (Fin (2^n)) := ⟨⟨0, pow_pos (by decide) _⟩⟩
  rw [rawLogPrice_group_diagonal φ σ c]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact mul_comm _ _

end SiteTensor.Relocation.WireNode

end

end SpectralBooks
end LinearAlgebra
end OAI

end
