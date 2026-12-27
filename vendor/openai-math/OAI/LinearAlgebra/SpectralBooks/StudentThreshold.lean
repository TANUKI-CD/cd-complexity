-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
import OAI.LinearAlgebra.SpectralBooks.StudentOptimizer
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import OAI.LinearAlgebra.SpectralBooks.MachineLookup
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

-- OAI/LinearAlgebra/SpectralBooks/Fermion/Pascal.lean
section

/-! # Pascal minors in the integral fermion pairing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Matrix Finset

/-- Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities. -/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else 0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- Sign contributed by interleaving the fermions and differentiating the
first field of each contracted pair. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (I.card.choose 2 + ∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i+j).choose i : ℤ)) I J

/-- The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices. -/
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N) :
    (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN : (∑ k ∈ range N, i.choose k * j.choose k) =
      ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/PascalTriangular.lean
section

/-! # The energy filtration of the exterior Pascal matrix -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset Matrix

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp] theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dite_eq_left rfl]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

private theorem weight_enumeration (S : Finset ℕ) {k : ℕ} (h : S.card = k) :
    weight S = ∑ i : Fin k, (2 * S.orderEmbOfFin h i + 1) := by
  calc
    weight S = ∑ j ∈ univ.map (S.orderEmbOfFin h).toEmbedding, (2*j + 1) := by
      rw [S.map_orderEmbOfFin_univ]
      rfl
    _ = _ := sum_map _ _ _

/-- In any nonzero Pascal minor, either the occupation sets coincide or the
column occupation has strictly smaller energy than the row occupation. -/
theorem eq_or_weight_lt_of_pascalMinor_ne_zero {I J : Finset ℕ} (h : pascalMinor I J ≠ 0) :
    I = J ∨ weight J < weight I := by
  classical
  by_cases hc : J.card = I.card
  · simp only [pascalMinor, stateMinor, dite_eq_left hc, Matrix.det_apply', Matrix.of_apply] at h
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
    have hle (i : Fin I.card) : J.orderEmbOfFin hc i ≤ I.orderEmbOfFin rfl (σ i) := by
      by_contra! hn
      have hz := prod_eq_zero (s := univ) (mem_univ i)
        (f := fun j : Fin I.card ↦ (((I.orderEmbOfFin rfl (σ j)).choose (J.orderEmbOfFin hc j)) : ℤ))
        (by simp [Nat.choose_eq_zero_of_lt hn])
      exact hσ (by simp [hz])
    by_cases heq : ∀ i, J.orderEmbOfFin hc i = I.orderEmbOfFin rfl (σ i)
    · left
      symm
      apply eq_of_subset_of_card_le _ hc.ge
      intro n hn
      obtain ⟨i, hi⟩ := (J.orderIsoOfFin hc).surjective ⟨n, hn⟩
      have hi' : J.orderEmbOfFin hc i = n := congrArg Subtype.val hi
      rw [← hi', heq]
      exact I.orderEmbOfFin_mem rfl _
    · right
      push Not at heq
      obtain ⟨i, hi⟩ := heq
      rw [weight_enumeration J hc, weight_enumeration I rfl,
        ← Equiv.sum_comp σ (fun j ↦ 2 * I.orderEmbOfFin rfl j + 1)]
      apply sum_lt_sum (fun j _ ↦ by have := hle j; omega)
      exact ⟨i, mem_univ i, by have := hle i; omega⟩
  · simp [pascalMinor, stateMinor, hc] at h

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/FermionCutoff.lean
section

/-!
# Finite truncations of the fermionic coefficient identity

For each multiplier monomial the matrix product in one order uses an
intermediate state of doubled energy at most `E+H+2s`. The reversed order
uses at most `E+H-2s`. These estimates apply directly to the integral field
coefficients, including cutoffs below zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset Filter
open scoped BigOperators

/-- The entrywise field identity after a sufficiently large finite cutoff
on occupied modes. The threshold may depend on the specific coefficients. -/
def TruncatedIdentity : Prop :=
  ∀ (i j α β : State) (_ : i.Nonempty) (_ : i.card = j.card) (s : ℤ),
    let L := order (weight i) (weight j)
    ∀ᶠ N : ℕ in atTop,
      pairing i j * (if α = β then 1 else 0) =
        ∑ a ∈ range (L+1), multiplier L a *
          ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
            (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
              blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

private theorem states_subset {B : ℤ} {N : ℕ} (hN : B ≤ N) :
    states B ⊆ (range N).powerset := by
  intro S hS
  apply mem_powerset.mpr
  intro i hi
  have hw := mem_states.mp hS
  exact mem_range.mpr ((mode_lt_weight hi).trans_le (by omega))

/-- Mode cutoff and intermediate-energy cutoff give the same weighted matrix
entry. Only modes occupied by the field inputs and outputs can contribute. -/
theorem coefficientIdentity_of_truncated (h : TruncatedIdentity) :
    CoefficientIdentity pairing blockMode := by
  intro H E s i j hij α β
  have hi := label_weight_le i
  have hj := label_weight_le j
  have hβ := mem_states.mp β.property
  let L := order (weight i.val) (weight j.val)
  have hL : L ≤ H := by dsimp [L, order]; omega
  obtain ⟨N, hN, hN'⟩ := ((h i.val j.val α.val β.val (label_nonempty i) hij s).and
    (eventually_ge_atTop (max (E+H+2*s).toNat (E+H-2*s).toNat))).exists
  let term (U V : Finset State) (a : ℕ) : ℤ := multiplier L a *
    ((∑ k ∈ U, blockMode i.val (-s-1-L+a) α.val k * blockMode j.val (s-a) k β.val) -
      (-1)^(i.val.card*j.val.card) * ∑ k ∈ V,
        blockMode j.val (s-a) α.val k * blockMode i.val (-s-1-L+a) k β.val)
  have hc : α = β ↔ α.val = β.val := Subtype.ext_iff
  rw [if_congr hc rfl rfl, hN]
  dsimp only
  trans ∑ a : Fin (H+1), term (states (E+H+2*s)) (states (E+H-2*s)) a.val
  swap
  · apply sum_congr rfl
    intro a _
    dsimp only [term]
    rw [sum_coe_sort (states (E+H+2*s)) (fun k ↦ blockMode i.val (-s-1-L+a) α.val k *
      blockMode j.val (s-a) k β.val),
      sum_coe_sort (states (E+H-2*s)) (fun k ↦ blockMode j.val (s-a) α.val k *
        blockMode i.val (-s-1-L+a) k β.val)]
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ hL))
  · intro a ha
    have hla : L < a := by
      have hn := (mem_sdiff.mp ha).2
      simpa only [mem_range, not_lt, Nat.succ_le_iff] using hn
    simp [term, multiplier, Nat.choose_eq_zero_of_lt hla]
  · intro a ha
    have haL := mem_range_succ_iff.mp ha
    dsimp only [term]
    congr 1
    congr 1
    · apply (sum_subset (states_subset (B := E+H+2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode j.val (s-a) k β.val = 0
      · simp [hmk]
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega
    · congr 1
      apply (sum_subset (states_subset (B := E+H-2*s) (by omega)) ?_).symm
      intro k _ hk
      rw [mem_states] at hk
      by_cases hmk : blockMode i.val (-s-1-L+a) k β.val = 0
      · exact mul_eq_zero_of_right _ hmk
      · have hw := weight_eq_of_blockMode_ne_zero hmk
        omega

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Fermion/FermionBalanced.lean
section

/-! # Energy conservation in the truncated crossing identity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset
open scoped BigOperators

/-- The finite supercommutator entry, including its binomial multiplier. -/
noncomputable def truncatedRhs (i j α β : State) (s : ℤ) (N : ℕ) : ℤ :=
  let L := order (weight i) (weight j)
  ∑ a ∈ range (L+1), multiplier L a *
    ((∑ k ∈ (range N).powerset, blockMode i (-s-1-L+a) α k * blockMode j (s-a) k β) -
      (-1)^(i.card*j.card) * ∑ k ∈ (range N).powerset,
        blockMode j (s-a) α k * blockMode i (-s-1-L+a) k β)

/-- The two field weights determine the multiplier degree exactly. -/
theorem two_mul_order_add {i j : State} (hi : i.Nonempty) (hij : i.card = j.card) :
    2 * (order (weight i) (weight j) : ℤ) + 2 = (weight i : ℤ) + weight j := by
  have hw (S : State) : weight S = 2 * ∑ k ∈ S, k + S.card := by
    simp [weight, sum_add_distrib, mul_sum]
  have hp := card_pos.mpr hi
  simp only [order, hw]
  omega

/-- Each product order preserves total energy after extracting the two modes. -/
theorem truncatedRhs_eq_zero_of_weight_ne {i j α β : State}
    (hi : i.Nonempty) (hij : i.card = j.card) (hαβ : weight α ≠ weight β)
    (s : ℤ) (N : ℕ) : truncatedRhs i j α β s N = 0 := by
  let L := order (weight i) (weight j)
  have hL : 2 * (L : ℤ) + 2 = (weight i : ℤ) + weight j := two_mul_order_add hi hij
  have hz {I J : State} {b c : ℤ} (h : (weight I : ℤ) + weight J + 2*(b+c) = 0) :
      ∑ k ∈ (range N).powerset, blockMode I b α k * blockMode J c k β = 0 := by
    apply sum_eq_zero
    intro k _
    by_contra hne
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    have hα := weight_eq_of_blockMode_ne_zero h₁
    have hβ := weight_eq_of_blockMode_ne_zero h₂
    omega
  unfold truncatedRhs
  dsimp only
  apply sum_eq_zero
  intro a _
  change multiplier L a * _ = 0
  rw [hz (I := i) (J := j) (b := -s-1-L+a) (c := s-a) (by omega),
      hz (I := j) (J := i) (b := s-a) (c := -s-1-L+a) (by omega)]
  simp

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Shorten.lean
section

/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : r < ‖L‖) : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z, h⟩
  · exact ⟨-z, by simpa using h⟩

private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε

/-- Equation (crossing-dual) at the smooth unit vectors. A failed inequality provides
a single shift and directions along which both placement costs strictly decrease. -/
theorem ShiftedCrossingCost.smooth_dual {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S + δ by linarith), show S + δ < A ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S + δ)]
  have hminus : Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith), show S - δ < B ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SectorChord.lean
section

/-!
# Comparing affine chords with parallel displacements

Contract one chord toward a center chosen to land its initial point at the
interior base of the other chord. At a sufficiently small scale this center
lies in the parameter domain, so Busemann convexity compares the two speeds.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter
open scoped Topology

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q))

include hseg hcon

/-- Comparing proportional chords when the chord on the left starts in the interior. -/
theorem convex_chord_dist_le {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s - r)) : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont (mem_interior_iff_mem_nhds.1 ?_)
    simpa [z] using hp
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  have htc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hz,ht₁,htc,ht₀⟩ := (hz.and (ht₁.and (htc.and ht₀))).exists
  have hbase : (1-t) • z t + t • r = p := by
    simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have htI : t / c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le, (div_le_one hc).2 htc.le⟩
  have htq : (t / c) • (q - p) = t • (s - r) := by
    rw [he, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hend : (1-t) • z t + t • s = (1 - t/c) • p + (t/c) • q := by
    calc
      (1-t) • z t + t • s = ((1-t) • z t + t • r) + t • (s-r) := by rw [smul_sub]; abel
      _ = p + (t / c) • (q - p) := by rw [hbase, htq]
      _ = _ := by rw [smul_sub, sub_smul, one_smul]; abel
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase, hend, hseg p (interior_subset hp) q hq _ htI] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h'
  apply le_of_mul_le_mul_left _ ht₀
  convert h' using 1
  ring

/-- Proportional chords with both bases in the interior have equal rescaled lengths. -/
theorem convex_chord_dist_eq {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ interior C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s-r)) : dist (H p) (H q) = c * dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hp hq (interior_subset hr) hs hc he) ?_
  have he' : s - r = c⁻¹ • (q-p) := by rw [he, inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hr hs (interior_subset hp) hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SectorTriangleSeminorm.lean
section

/-!
# A seminorm from parallel chords of a convex domain

An interior neighborhood contains a homothetic copy of each finite
configuration. Proportionality for parallel chords makes the rescaled distance
independent of the copy and turns the triangle inequality into subadditivity.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

private theorem seminorm_of_interior_chords {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (H : E → X)
    (hchord : ∀ {p q r s : E}, p ∈ U → q ∈ U → r ∈ U → s ∈ U →
      ∀ {c : ℝ}, 0 < c → q - p = c • (s - r) → dist (H p) (H q) = c * dist (H r) (H s)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ U, ∀ q ∈ U, dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o, ho⟩ := hne
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ U := by
    have hlim : Tendsto (fun t : ℝ ↦ o + t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (hU.mem_nhds ho)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ U) (hq : q ∈ U) {c : ℝ} (hc : 0 < c) (v : E)
      (he : q - p = c • v) : dist (H p) (H q) = c * f v := by
    calc
      _ = (c / k v) * dist (H o) (H (o + k v • v)) := by
        apply hchord hp hq ho (hkU v) (div_pos hc (hk v))
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
      _ = _ := by dsimp [f]; ring
  have fzero : f 0 = 0 := by simp [f]
  have fneg (v : E) : f (-v) = f v := by
    have h := rep (hkU v) ho (hk v) (-v) (by simp)
    rw [dist_comm, rep ho (hkU v) (hk v) v (by simp)] at h
    exact (mul_left_cancel₀ (hk v).ne' h).symm
  have fpos (a : ℝ) (ha : 0 < a) (v : E) : f (a • v) = a * f v := by
    let t := k (a • v)
    have ht : 0 < t := hk _
    have h : o + t • (a • v) ∈ U := hkU _
    have hd := rep ho h ht (a • v) (by simp)
    rw [rep ho h (mul_pos ht ha) v (by rw [add_sub_cancel_left, smul_smul]), mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp), rep ho hv ht v (by simp),
      rep hv hvw ht w (by simp [smul_add]), ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_), fun p hp q hq ↦ ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := fpos (-a) (neg_pos.mpr ha) v
      rw [neg_smul, fneg] at h
      simpa [Real.norm_eq_abs, abs_of_neg ha] using h
    · simp [fzero]
    · rw [Real.norm_of_nonneg ha.le, fpos a ha]
  · change dist (H p) (H q) = f (p-q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p-q) (by simp)

/-- A constant-speed affine parametrization of a convex domain with nonempty
interior in a Busemann convex space induces a seminorm on its difference space. -/
theorem convex_seminorm_of_affine {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨N, hN⟩ := seminorm_of_interior_chords isOpen_interior hI H
    (fun {_ _ _ _} hp hq hr hs {_} hc he ↦ convex_chord_dist_eq H hseg hcon hp (interior_subset hq)
      hr (interior_subset hs) hc he)
  exact ⟨N, convex_chord_dist_boundary hC hI H hseg N hN⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SectorSeminorm.lean
section

/-! # The seminorm on the parameter quadrant of an unbounded sector -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set

variable {X : Type*} [PseudoMetricSpace X]

/-- The distance on a Busemann convex affine sector extends to a seminorm
on the difference space of its parameters. -/
theorem quadrant_seminorm_of_affine (H : (ℝ × ℝ) → X)
    (hseg : ∀ p q : ℝ × ℝ, 0 ≤ p → 0 ≤ q → ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z p q : ℝ × ℝ, 0 ≤ z → 0 ≤ p → 0 ≤ q → ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p - q) := by
  have hC : Convex ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (convex_Ici _).prod (convex_Ici _)
  have hI : (interior (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))).Nonempty := by
    refine ⟨(1,1), ?_⟩
    rw [interior_prod_eq, interior_Ici]
    change 0 < (1 : ℝ) ∧ 0 < (1 : ℝ)
    norm_num
  obtain ⟨N, hN⟩ := convex_seminorm_of_affine hC hI H
    (fun p hp q hq ↦ hseg p q hp hq) (fun z hz p hp q hq ↦ hcon z p q hz hp hq)
  exact ⟨N, fun p q hp hq ↦ hN p hp q hq⟩

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Levels.lean
section

/-! # Adjacent exterior dimensions

Choosing the integer degree nearest from below to `(Q+1)/(1+Q^s)`, with
the top endpoint clamped to `Q-1`, controls both successive binomial ratios.
The resulting bounds are uniform in the prescribed exponent `s ∈ [-1,1]`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real

private theorem interior_floor {Q : ℕ} (hQ : 2 ≤ Q) {x : ℝ} (h₁ : 1 ≤ x) (h₂ : x ≤ Q) :
    ∃ b : ℕ, b + 2 ≤ Q ∧ (b : ℝ) + 1 ≤ x ∧ x ≤ (b : ℝ) + 2 := by
  by_cases htop : ⌊x⌋₊ < Q
  · have hb := (Nat.one_le_floor_iff x).mpr h₁
    obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊x⌋₊ ≠ 0)
    refine ⟨b, by omega, ?_, ?_⟩
    · simpa [hb'] using Nat.floor_le (by linarith : 0 ≤ x)
    · have := Nat.lt_floor_add_one x
      rw [hb', Nat.cast_succ] at this
      linarith
  · have hb : Q - 2 + 2 = Q := by omega
    refine ⟨Q - 2, hb.le, ?_, ?_⟩
    · have hx := Nat.floor_le (by linarith : 0 ≤ x)
      have h : Q ≤ ⌊x⌋₊ := by omega
      have : (Q : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h
      rw [Nat.cast_sub hQ]
      push_cast
      linarith
    · rw [Nat.cast_sub hQ]
      push_cast
      linarith

private theorem choose_adjacent {Q : ℕ} (b : ℕ) (hb : b + 1 ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q : ℝ) - b) / ((b : ℝ) + 1) := by
  have hc : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ Q)
  apply (div_eq_div_iff hc.ne' (by positivity)).mpr
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq Q b)
  push_cast [Nat.cast_sub (by omega : b ≤ Q)] at h
  linarith only [h]

/-- The logarithmic forms of `H₊/H = Q^(s+o(1))` and `H₋/H = Q^(-s+o(1))`.
The three degrees are `b`, `b+1`, and `b+2`, with the central degree `b+1`.
Both upper bounds are exact, and both lower bounds have additive error two. -/
theorem relocation_level_bounds {Q : ℕ} (hQ : 2 ≤ Q) {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    ∃ b : ℕ, b + 2 ≤ Q ∧
      logb 2 (Q.choose (b + 2)) - logb 2 (Q.choose (b + 1)) ∈
        Set.Icc (s * logb 2 Q - 2) (s * logb 2 Q) ∧
      logb 2 (Q.choose b) - logb 2 (Q.choose (b + 1)) ∈
        Set.Icc (-(s * logb 2 Q) - 2) (-(s * logb 2 Q)) := by
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ₀ : (0 : ℝ) < Q := by linarith
  let r := (Q : ℝ) ^ s
  have hr : 0 < r := Real.rpow_pos_of_pos hQ₀ _
  have hr₁ : (Q : ℝ)⁻¹ ≤ r := by
    simpa [r, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Q) hs.1
  have hr₂ : r ≤ Q := by
    simpa [r, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Q) hs.2
  have hQr : 1 ≤ (Q : ℝ) * r := by simpa [mul_comm] using (inv_le_iff_one_le_mul₀ hQ₀).mp hr₁
  have hden : 0 < 1 + r := by linarith
  obtain ⟨b, hb, hbx, hxb⟩ := interior_floor hQ
    ((le_div_iff₀ hden).mpr (by linarith : 1 * (1 + r) ≤ (Q : ℝ) + 1))
    ((div_le_iff₀ hden).mpr (by linarith))
  have hbx' := (le_div_iff₀ hden).mp hbx
  have hxb' := (div_le_iff₀ hden).mp hxb
  let A := (Q : ℝ) - b - 1
  let B := (b : ℝ) + 1
  have hA : 1 ≤ A := by
    have : (b : ℝ) + 2 ≤ Q := by exact_mod_cast hb
    dsimp [A]
    linarith
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) b]
  let p := A / (B + 1)
  let m := B / (A + 1)
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  have hPu : p ≤ r := by
    apply (div_le_iff₀ (by linarith : 0 < B + 1)).mpr
    dsimp [A, B]
    linarith only [hxb']
  have hMu : m ≤ r⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by linarith : 0 < A + 1) hr]
    dsimp [A, B]
    linarith only [hbx']
  have hprod : 1 / 4 ≤ p * m := by
    dsimp [p, m]
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  have hlprod := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 4) hprod
  have hlog : logb 2 (1 / 4) = -2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog, Real.logb_mul hp.ne' hm.ne'] at hlprod
  have hpl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp hPu
  have hml := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm hMu
  have hlr : logb 2 r = s * logb 2 Q := Real.logb_rpow_eq_mul_logb_of_pos hQ₀
  rw [hlr] at hpl
  rw [Real.logb_inv, hlr] at hml
  have hc (k : ℕ) (hk : k ≤ Q) : (0 : ℝ) < Q.choose k := by exact_mod_cast Nat.choose_pos hk
  have hp' : (Q.choose (b+2) : ℝ) / Q.choose (b+1) = p := by
    convert choose_adjacent (b + 1) hb using 1
    dsimp [p, A, B]
    push_cast
    ring
  have hm' : (Q.choose b : ℝ) / Q.choose (b+1) = m := by
    rw [← inv_div, choose_adjacent b (by omega), inv_div]
    dsimp [m, A, B]
    ring
  refine ⟨b, hb, ?_, ?_⟩
  · rw [← Real.logb_div (hc _ hb).ne' (hc _ (by omega)).ne', hp']
    exact ⟨by linarith, hpl⟩
  · rw [← Real.logb_div (hc _ (by omega)).ne' (hc _ (by omega)).ne', hm']
    exact ⟨by linarith, hml⟩

/-- A dyadic dimension realizes any threshold in the interval of permitted
logarithmic price slopes, including the zero-cost case. -/
theorem relocation_level_bounds_for_threshold {n : ℕ} (hn : 0 < n) {t c : ℝ}
    (ht : 0 ≤ t) (hc : |c| ≤ n * t) :
    ∃ b : ℕ, b + 2 ≤ 2^n ∧
      t * (logb 2 ((2^n : ℕ).choose (b + 2)) - logb 2 ((2^n : ℕ).choose (b + 1))) ≤ c ∧
      t * (logb 2 ((2^n : ℕ).choose b) - logb 2 ((2^n : ℕ).choose (b + 1))) ≤ -c := by
  have hQ : 2 ≤ (2 : ℕ)^n := Nat.le_pow hn
  have hlog : logb 2 ((2^n : ℕ) : ℝ) = n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  obtain ⟨s, hs, hcs⟩ : ∃ s ∈ Set.Icc (-1 : ℝ) 1, t * (s * n) = c := by
    rcases ht.eq_or_lt with rfl | ht'
    · have hc' : c = 0 := by simpa using hc
      exact ⟨0, by constructor <;> norm_num, by simp [hc']⟩
    have hnt : 0 < (n : ℝ) * t := by positivity
    refine ⟨c / (n * t), ⟨(le_div_iff₀ hnt).mpr ?_, (div_le_iff₀ hnt).mpr ?_⟩, ?_⟩
    · linarith [(abs_le.mp hc).1]
    · linarith [(abs_le.mp hc).2]
    · field_simp
  obtain ⟨b, hb, hp, hm⟩ := relocation_level_bounds hQ hs
  rw [hlog] at hp hm
  refine ⟨b, hb, (mul_le_mul_of_nonneg_left hp.2 ht).trans_eq hcs, ?_⟩
  exact (mul_le_mul_of_nonneg_left hm.2 ht).trans_eq (by rw [mul_neg, hcs])

open Filter
open scoped Topology

private theorem ratio_slope_limit {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, f n ∈ Set.Icc (n * a - 2) (n * a)) :
    Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 a) := by
  have hl : Tendsto (fun n : ℕ ↦ a - 2 / (n : ℝ)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0, h] with n hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ hn').mpr
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [h.1]
  · filter_upwards [eventually_gt_atTop 0, h] with n hn h
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by linarith only [h.2])

/-- Choosing adjacent degrees at every tensor power realizes the two
opposite slopes in the limit, after division by the power. -/
theorem relocation_level_limits {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : s ∈ Set.Icc (-1) 1) :
    ∃ b : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, b n + 2 ≤ q^n) ∧
      Tendsto (fun n : ℕ ↦ (logb 2 ((q^n).choose (b n + 2)) -
        logb 2 ((q^n).choose (b n + 1))) / n) atTop (𝓝 (logb 2 q * s)) ∧
      Tendsto (fun n : ℕ ↦ (logb 2 ((q^n).choose (b n)) -
        logb 2 ((q^n).choose (b n + 1))) / n) atTop (𝓝 (-(logb 2 q * s))) := by
  classical
  choose f hf using fun (n : ℕ) (hn : 0 < n) ↦ relocation_level_bounds (hq.trans (Nat.le_pow hn)) hs
  let b (n : ℕ) := if hn : 0 < n then f n hn else 0
  refine ⟨b, ?_, ratio_slope_limit ?_, ratio_slope_limit ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [b, hn] using (hf n hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (hf n hn).2.1
    rw [Nat.cast_pow, Real.logb_pow] at h
    simpa [b, hn, mul_comm, mul_left_comm, mul_assoc] using h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := (hf n hn).2.2
    rw [Nat.cast_pow, Real.logb_pow] at h
    simpa [b, hn, mul_comm, mul_left_comm, mul_assoc] using h

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Coupling.lean
section

/-! # Endpoint couplings in the exterior-algebra wire decomposition

The exponent table records the four placements of two marked indices. Splitting
the first index reduces the range of the two column gaps by an exact factor
of two in each child. Consequently the independent endpoint cost at each leaf
is controlled by the cost of any coupling of the initial marginals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

abbrev EndpointTable := Fin 2 → Fin 2 → ℝ

namespace EndpointTable

noncomputable section

/-- Endpoint masses of a point at fraction `u` along an interval. -/
def bernoulliWeight (u : ℝ) : Fin 2 → ℝ := ![1 - u, u]

/-- Product distribution of the two endpoint choices. -/
def independent (u v : ℝ) : EndpointTable := fun i j ↦ bernoulliWeight u i * bernoulliWeight v j

/-- Cost of the endpoint coupling `w` on the table `N`. -/
def cost (w N : EndpointTable) : ℝ := ∑ i, ∑ j, w i j * N i j

/-- A coupling of the two prescribed Bernoulli distributions. -/
structure IsCoupling (w : EndpointTable) (u v : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  row_sum : ∀ i, ∑ j, w i j = bernoulliWeight u i
  col_sum : ∀ j, ∑ i, w i j = bernoulliWeight v j

theorem independent_isCoupling {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    IsCoupling (independent u v) u v := by
  have hnonneg {a : ℝ} (ha : a ∈ Set.Icc 0 1) (i : Fin 2) : 0 ≤ bernoulliWeight a i := by
    fin_cases i
    · exact sub_nonneg.mpr ha.2
    · exact ha.1
  refine ⟨fun i j ↦ mul_nonneg (hnonneg hu i) (hnonneg hv j), ?_, ?_⟩
  · intro i
    change (∑ j, bernoulliWeight u i * bernoulliWeight v j) = _
    rw [← Finset.mul_sum]
    simp [Fin.sum_univ_two, bernoulliWeight]
  · intro j
    change (∑ i, bernoulliWeight u i * bernoulliWeight v j) = _
    rw [← Finset.sum_mul]
    simp [Fin.sum_univ_two, bernoulliWeight]

/-- The coupling supported on synchronized choices of endpoints. -/
def synchronized (u : ℝ) : EndpointTable := fun i j ↦ if i = j then bernoulliWeight u i else 0

theorem synchronized_isCoupling {u : ℝ} (hu : u ∈ Set.Icc 0 1) : IsCoupling (synchronized u) u u := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold synchronized
    split_ifs
    · fin_cases i
      · exact sub_nonneg.mpr hu.2
      · exact hu.1
    · rfl
  · intro i
    simp [synchronized]
  · intro j
    simp [synchronized]

theorem cost_synchronized (u : ℝ) (M : EndpointTable) :
    cost (synchronized u) M = (1-u) * M 0 0 + u * M 1 1 := by
  simp [cost, Fin.sum_univ_two, synchronized, bernoulliWeight]

/-- Difference of the upper and lower entries in a column. -/
def gap (N : EndpointTable) (j : Fin 2) : ℝ := N 0 j - N 1 j

/-- Width of the two column gaps. -/
def width (N : EndpointTable) : ℝ := |gap N 0 - gap N 1|

/-- The threshold for the two exterior levels at a node. -/
def midpoint (N : EndpointTable) : ℝ := (gap N 0 + gap N 1) / 2

/-- Exponent tables of the two children in the exterior decomposition. -/
def plus (N : EndpointTable) : EndpointTable := ![fun j ↦ min (N 0 j) (N 1 j + midpoint N), N 1]

def minus (N : EndpointTable) : EndpointTable := ![N 0, fun j ↦ min (N 1 j) (N 0 j - midpoint N)]

theorem plus_le (N : EndpointTable) : plus N ≤ N := by
  intro i j
  fin_cases i
  · exact min_le_left _ _
  · rfl

theorem minus_le (N : EndpointTable) : minus N ≤ N := by
  intro i j
  fin_cases i
  · rfl
  · exact min_le_left _ _

theorem gap_plus (N : EndpointTable) (j : Fin 2) : gap (plus N) j = min (gap N j) (midpoint N) := by
  change min (N 0 j) (N 1 j + midpoint N) - N 1 j = _
  rw [← min_sub_sub_right, add_sub_cancel_left]
  rfl

theorem gap_minus (N : EndpointTable) (j : Fin 2) : gap (minus N) j = max (gap N j) (midpoint N) := by
  change N 0 j - min (N 1 j) (N 0 j - midpoint N) = _
  rw [← max_sub_sub_left, sub_sub_cancel]
  rfl

private theorem midpoint_width (x y : ℝ) :
    |min x ((x+y)/2) - min y ((x+y)/2)| = |x-y| / 2 ∧
    |max x ((x+y)/2) - max y ((x+y)/2)| = |x-y| / 2 := by
  rcases le_total x y with h | h
  · have hx : x ≤ (x+y)/2 := by linarith
    have hy : (x+y)/2 ≤ y := by linarith
    rw [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy,
      abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · have hx : (x+y)/2 ≤ x := by linarith
    have hy : y ≤ (x+y)/2 := by linarith
    rw [min_eq_right hx, min_eq_left hy, max_eq_left hx, max_eq_right hy,
      abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

theorem width_plus (N : EndpointTable) : width (plus N) = width N / 2 := by
  simpa only [width, gap_plus, midpoint] using (midpoint_width (gap N 0) (gap N 1)).1

theorem width_minus (N : EndpointTable) : width (minus N) = width N / 2 := by
  simpa only [width, gap_minus, midpoint] using (midpoint_width (gap N 0) (gap N 1)).2

/-- The mixed difference is the only part of the table detected by changing
a coupling while keeping its marginals. -/
theorem cost_sub_cost {w π : EndpointTable} {u v : ℝ} (hw : IsCoupling w u v)
    (hπ : IsCoupling π u v) (N : EndpointTable) :
    cost w N - cost π N = (w 0 0 - π 0 0) * (gap N 0 - gap N 1) := by
  have hr0 := (hw.row_sum 0).trans (hπ.row_sum 0).symm
  have hr1 := (hw.row_sum 1).trans (hπ.row_sum 1).symm
  have hc0 := (hw.col_sum 0).trans (hπ.col_sum 0).symm
  simp only [Fin.sum_univ_two] at hr0 hr1 hc0
  have h01 : w 0 1 = π 0 1 - (w 0 0 - π 0 0) := by linarith
  have h10 : w 1 0 = π 1 0 - (w 0 0 - π 0 0) := by linarith
  have h11 : w 1 1 = π 1 1 + (w 0 0 - π 0 0) := by linarith
  simp only [cost, Fin.sum_univ_two, gap, h01, h10, h11]
  ring

theorem cost_le_cost_add_width {w π : EndpointTable} {u v : ℝ} (hw : IsCoupling w u v)
    (hπ : IsCoupling π u v) (hu : 0 ≤ u) (N : EndpointTable) :
    cost w N ≤ cost π N + width N := by
  have hbound {p : EndpointTable} (hp : IsCoupling p u v) : p 0 0 ≤ 1 := by
    have h := hp.row_sum 0
    simp [Fin.sum_univ_two, bernoulliWeight] at h
    linarith [hp.nonneg 0 1]
  have ha : |w 0 0 - π 0 0| ≤ 1 := abs_le.mpr
    ⟨by linarith [hw.nonneg 0 0, hbound hπ], by linarith [hπ.nonneg 0 0, hbound hw]⟩
  have h : |cost w N - cost π N| ≤ width N := by
    rw [cost_sub_cost hw hπ, abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (one_mul _)
  linarith [(abs_le.mp h).2]

theorem cost_mono {π : EndpointTable} {u v : ℝ} (hπ : IsCoupling π u v) {M N : EndpointTable}
    (h : M ≤ N) : cost π M ≤ cost π N :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (h i j) (hπ.nonneg i j)

/-- The largest independent endpoint cost among the leaves after `a` splits. -/
def maxLeafCost (w : EndpointTable) : ℕ → EndpointTable → ℝ
  | 0, N => cost w N
  | a+1, N => max (maxLeafCost w a (plus N)) (maxLeafCost w a (minus N))

/-- The independent endpoint bound after a finite number of splits has error
at most the original gap width divided by two at each level. -/
theorem maxLeafCost_le {w π : EndpointTable} {u v : ℝ} (hw : IsCoupling w u v)
    (hπ : IsCoupling π u v) (hu : 0 ≤ u) (a : ℕ) (N : EndpointTable) :
    maxLeafCost w a N ≤ cost π N + width N / 2^a := by
  induction a generalizing N with
  | zero => simpa [maxLeafCost] using cost_le_cost_add_width hw hπ hu N
  | succ a ih =>
    rw [maxLeafCost]
    apply max_le
    · refine (ih (plus N)).trans ?_
      rw [width_plus, pow_succ', div_div]
      exact add_le_add_left (cost_mono hπ (plus_le N)) _
    · refine (ih (minus N)).trans ?_
      rw [width_minus, pow_succ', div_div]
      exact add_le_add_left (cost_mono hπ (minus_le N)) _

theorem cost_independent (u v : ℝ) (N : EndpointTable) :
    cost (independent u v) N =
      (1-u)*(1-v)*N 0 0 + (1-u)*v*N 0 1 + u*(1-v)*N 1 0 + u*v*N 1 1 := by
  simp [Fin.sum_univ_two, cost, independent, bernoulliWeight, add_assoc]

/-- The initial gap bound follows from the two triangle inequalities for an
endpoint wire, and remains valid through all splits. -/
def GapBound (t : ℝ) (N : EndpointTable) : Prop := ∀ j, |gap N j| ≤ t

theorem GapBound.midpoint_le {N : EndpointTable} {t : ℝ} (h : GapBound t N) :
    |midpoint N| ≤ t := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  unfold midpoint
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem GapBound.width_le {N : EndpointTable} {t : ℝ} (h : GapBound t N) : width N ≤ 2*t := by
  exact (abs_sub _ _).trans (by linarith [h 0, h 1])

theorem GapBound.plus {N : EndpointTable} {t : ℝ} (h : GapBound t N) : GapBound t N.plus := by
  intro j
  rw [gap_plus]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h j)
  exact abs_le.mpr ⟨le_min hlo (abs_le.mp h.midpoint_le).1, (min_le_left _ _).trans hhi⟩

theorem GapBound.minus {N : EndpointTable} {t : ℝ} (h : GapBound t N) : GapBound t N.minus := by
  intro j
  rw [gap_minus]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h j)
  exact abs_le.mpr ⟨hlo.trans (le_max_left _ _), max_le hhi (abs_le.mp h.midpoint_le).2⟩

/-- All actual endpoint exponents lie within the specified one-sided slack
of an ideal exponent table. -/
def BoundedBy (actual ideal : EndpointTable) (slack : ℝ) : Prop :=
  ∀ i j, actual i j ≤ ideal i j + slack

/-- Restrictions using the same endpoint and the opposite endpoint give the
plus table, up to accumulated error of the wire-dimension estimates. -/
theorem boundedBy_plus {P N Y : EndpointTable} {σ ε : ℝ} (hP : BoundedBy P N σ)
    (hsame : ∀ i j, Y i j ≤ P i j + ε)
    (hcross : ∀ j, Y 0 j ≤ P 1 j + N.midpoint + ε) : BoundedBy Y N.plus (σ+ε) := by
  intro i j
  fin_cases i
  · change Y 0 j ≤ min (N 0 j) (N 1 j + N.midpoint) + _
    rw [← min_add_add_right]
    exact le_min (by linarith [hP 0 j, hsame 0 j]) (by linarith [hP 1 j, hcross j])
  · change Y 1 j ≤ N 1 j + _
    linarith [hP 1 j, hsame 1 j]

/-- The second exterior restriction gives the minus table. -/
theorem boundedBy_minus {P N Y : EndpointTable} {σ ε : ℝ} (hP : BoundedBy P N σ)
    (hsame : ∀ i j, Y i j ≤ P i j + ε)
    (hcross : ∀ j, Y 1 j ≤ P 0 j - N.midpoint + ε) : BoundedBy Y N.minus (σ+ε) := by
  intro i j
  fin_cases i
  · change Y 0 j ≤ N 0 j + _
    linarith [hP 0 j, hsame 0 j]
  · change Y 1 j ≤ min (N 1 j) (N 0 j - N.midpoint) + _
    rw [← min_add_add_right]
    exact le_min (by linarith [hP 1 j, hsame 1 j]) (by linarith [hP 0 j, hcross j])

/-- Total mass one makes an additive uniform bound on entries transfer
without amplification to any endpoint coupling. -/
theorem IsCoupling.cost_le_of_boundedBy {w N M : EndpointTable} {u v σ : ℝ} (hw : IsCoupling w u v)
    (h : BoundedBy N M σ) : cost w N ≤ cost w M + σ := by
  have ht : (∑ i, ∑ j, w i j) = 1 := by simp [hw.row_sum, Fin.sum_univ_two, bernoulliWeight]
  calc
    cost w N ≤ ∑ i, ∑ j, w i j * (M i j + σ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (h i j) (hw.nonneg i j)
    _ = cost w M + σ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht,
      one_mul, cost]

variable {X : Type*}

/-- A depth-`a` path selected by retaining a child almost as large as its parent.
The ideal tables carry exact gap widths, while the actual exponents incur
at most `ε` of error per split. -/
theorem selectedPath (endpoint : X → EndpointTable) (interior : X → ℝ)
    {t ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ x N σ, GapBound t N → 0 ≤ σ → BoundedBy (endpoint x) N σ →
      ∃ (y : X) (C : EndpointTable), (C = N.plus ∨ C = N.minus) ∧
        interior x ≤ interior y + ε ∧ BoundedBy (endpoint y) C (σ+ε))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    ∃ y N, GapBound t N ∧ N ≤ M ∧ width N = width M / 2^a ∧
      interior root ≤ interior y + a*ε ∧ BoundedBy (endpoint y) N (a*ε) := by
  induction a with
  | zero =>
    exact ⟨root, M, hM, le_rfl, by simp, by simp,
      fun i j ↦ by simpa using hroot i j⟩
  | succ a ih =>
    obtain ⟨x, N, hN, hNM, hw, hv, hb⟩ := ih
    obtain ⟨y, C, hC, hxy, hy⟩ := step x N (a*ε) hN (by positivity) hb
    have hs : GapBound t C ∧ C ≤ N ∧ C.width = N.width / 2 := by
      rcases hC with rfl | rfl
      · exact ⟨hN.plus, plus_le _, width_plus _⟩
      · exact ⟨hN.minus, minus_le _, width_minus _⟩
    refine ⟨y, C, hs.1, hs.2.1.trans hNM, ?_, ?_, ?_⟩
    · rw [hs.2.2, hw, div_div, pow_succ]
    · push_cast
      linarith
    · simpa [Nat.cast_succ, add_mul] using hy

/-- Independent relocation at the selected leaf converts its two accumulated
errors (the interior value and the endpoint exponents) into an arbitrary
coupling bound for the root. -/
theorem selectedPath_coupling_bound (endpoint : X → EndpointTable) (interior : X → ℝ)
    {t ε u v : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (π : EndpointTable) (hπ : IsCoupling π u v)
    (hinter : ∀ y, interior y ≤ cost (independent u v) (endpoint y))
    (step : ∀ x N σ, GapBound t N → 0 ≤ σ → BoundedBy (endpoint x) N σ →
      ∃ (y : X) (C : EndpointTable), (C = N.plus ∨ C = N.minus) ∧
        interior x ≤ interior y + ε ∧ BoundedBy (endpoint y) C (σ+ε))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    interior root ≤ cost π M + width M / 2^a + 2*a*ε := by
  obtain ⟨y, N, _, hNM, hw, hroot', hy⟩ := selectedPath endpoint interior hε step root M hM hroot a
  have hind := independent_isCoupling hu hv
  linarith [hinter y, hind.cost_le_of_boundedBy hy, cost_le_cost_add_width hind hπ hu.1 N,
    cost_mono hπ hNM]

end
end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/EndpointTable/Recursion.lean
section

/-! # Passing from exterior splits of finite wires to a coupled distance bound

At wire dimension `2^n` the root exponents have size `n`. The cost of
choosing a summand and the error in the two adjacent exterior dimensions
are bounded independently of `n`. Their total cost at a fixed depth thus
vanishes after division by `n`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace EndpointTable

open Filter
open scoped Topology

/-- Four endpoint distances of the two intervals. -/
def distances {X : Type*} [PseudoMetricSpace X] (A B : Fin 2 → X) : EndpointTable :=
  fun i j ↦ dist (A i) (B j)

theorem gapBound_distances {X : Type*} [PseudoMetricSpace X] (A B : Fin 2 → X) :
    GapBound (dist (A 0) (A 1)) (distances A B) := by
  intro j
  change |dist (A 0) (B j) - dist (A 1) (B j)| ≤ dist (A 0) (A 1)
  exact abs_dist_sub_le _ _ _

/-- The same gap bound applies directly to a spectral wire pseudodistance
before passing to its metric quotient. -/
theorem gapBound_of_triangle {X : Type*} (d : X → X → ℝ)
    (symm : ∀ x y, d x y = d y x) (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (A B : Fin 2 → X) : GapBound (d (A 0) (A 1)) (fun i j ↦ d (A i) (B j)) := by
  intro j
  change |d (A 0) (B j) - d (A 1) (B j)| ≤ d (A 0) (A 1)
  exact abs_le.mpr ⟨by linarith [triangle (A 1) (A 0) (B j), symm (A 0) (A 1)],
    by linarith [triangle (A 0) (A 1) (B j)]⟩

private theorem gap_smul (k : ℝ) (M : EndpointTable) (j : Fin 2) :
    gap (k • M) j = k * gap M j := by simp [gap, mul_sub]

private theorem width_smul {k : ℝ} (hk : 0 ≤ k) (M : EndpointTable) :
    width (k • M) = k * width M := by simp [width, gap_smul, ← mul_sub, abs_mul, abs_of_nonneg hk]

private theorem cost_smul (w M : EndpointTable) (k : ℝ) : cost w (k • M) = k * cost w M := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr! 2 with i _ j
  ring

private theorem gapBound_smul {t k : ℝ} {M : EndpointTable} (h : GapBound t M) (hk : 0 ≤ k) :
    GapBound (k*t) (k • M) := by
  intro j
  rw [gap_smul, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (h j) hk

/-- The concrete finite split estimates for the two possible orderings of
the exterior operators. All exponents include the ancestor wire normalization. -/
def HasSplit {X : Type*} (endpoint : X → EndpointTable) (interior : X → ℝ) (t e : ℝ) : Prop :=
  ∀ x c, |c| ≤ t → ∃ y, interior x ≤ interior y + e ∧ endpoint y ≤ endpoint x ∧
    ((∀ j, endpoint y 0 j ≤ endpoint x 1 j + c + e) ∨
     (∀ j, endpoint y 1 j ≤ endpoint x 0 j - c + e))

/-- Finite-dimensional estimate obtained by following a largest-price
child at each step and keeping the exact ideal exponent table. -/
theorem HasSplit.finite_coupling_bound {X : Type*} {endpoint : X → EndpointTable} {interior : X → ℝ}
    {t e u v : ℝ} (split : HasSplit endpoint interior t e) (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) {π : EndpointTable} (hπ : IsCoupling π u v)
    (hind : ∀ x, interior x ≤ cost (independent u v) (endpoint x))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    interior root ≤ cost π M + width M / 2^a + 2*a*e := by
  apply selectedPath_coupling_bound endpoint interior he hu hv π hπ hind _ root M hM hroot a
  intro x N σ hN _ hactual
  obtain ⟨y, hy, hweak, hstrong⟩ := split x N.midpoint hN.midpoint_le
  have hs (i j) : endpoint y i j ≤ endpoint x i j + e :=
    (hweak i j).trans (le_add_of_nonneg_right he)
  rcases hstrong with hp | hm
  · exact ⟨y, N.plus, Or.inl rfl, hy, boundedBy_plus hactual hs hp⟩
  · exact ⟨y, N.minus, Or.inr rfl, hy, boundedBy_minus hactual hs hm⟩

/-- Exact coupling from finite exterior splittings with dimension-independent
error. The index `n` is the base-two logarithm of wire dimension. -/
theorem coupling_of_exterior_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → EndpointTable)
    (interior : ∀ n, X n → ℝ) {t e u v d : ℝ} (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) {π : EndpointTable} (hπ : IsCoupling π u v)
    (M : EndpointTable) (hM : GapBound t M)
    (split : ∀ n : ℕ, 1 ≤ n → HasSplit (endpoint n) (interior n) (n*t) e)
    (hind : ∀ n : ℕ, 1 ≤ n → ∀ x, interior n x ≤ cost (independent u v) (endpoint n x))
    (hroot : ∀ n : ℕ, 1 ≤ n → ∃ x, n*d ≤ interior n x ∧ endpoint n x ≤ (n : ℝ) • M) :
    d ≤ cost π M := by
  apply relocation_width_limit (w := width M)
  intro a
  have herr : Tendsto (fun n : ℕ ↦ 2*(a:ℝ)*e/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply ge_of_tendsto (by simpa using herr.const_add (cost π M + width M / 2^a))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨x, hx, htab⟩ := hroot n hn
  have h := hx.trans ((split n hn).finite_coupling_bound he hu hv hπ (hind n hn) x _
    (gapBound_smul hM hn'.le) htab a)
  rw [cost_smul, width_smul hn'.le] at h
  have h' : (n:ℝ) * (d - (cost π M + width M / 2^a)) ≤ 2*a*e := by
    rw [mul_sub, mul_add, ← mul_div_assoc]
    linarith only [h]
  have h'' : d - (cost π M + width M / 2^a) ≤ 2*(a:ℝ)*e/n :=
    (le_div_iff₀ hn').mpr (by simpa [mul_comm] using h')
  linarith only [h'']

/-- Synchronized endpoint transport is the diagonal choice of coupling. -/
theorem synchronized_of_exterior_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → EndpointTable)
    (interior : ∀ n, X n → ℝ) {t e u d : ℝ} (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (M : EndpointTable) (hM : GapBound t M)
    (split : ∀ n : ℕ, 1 ≤ n → HasSplit (endpoint n) (interior n) (n*t) e)
    (hind : ∀ n : ℕ, 1 ≤ n → ∀ x, interior n x ≤ cost (independent u u) (endpoint n x))
    (hroot : ∀ n : ℕ, 1 ≤ n → ∃ x, n*d ≤ interior n x ∧ endpoint n x ≤ (n : ℝ) • M) :
    d ≤ (1-u) * M 0 0 + u * M 1 1 := by
  simpa only [cost_synchronized] using coupling_of_exterior_splits endpoint interior he hu hu
    (synchronized_isCoupling hu) M hM split hind hroot

end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Limit.lean
section

/-! # Limiting the two exterior relocation bounds

The adjacent exterior levels contribute opposite slopes to the normalized
log prices of the creation-first and contraction-first restrictions. With the
slope chosen from the endpoint prices, the two limits agree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

/-- Divide the ordinary two-summand bound by the power and pass to its limit.
Here `plus` and `minus` are the base-two logs of the two adjacent level ratios. -/
theorem relocation_le_of_ratio_limits {wA wB wC u d c slope : ℝ}
    (plus minus : ℕ → ℝ)
    (hplus : Tendsto (fun n : ℕ ↦ plus n / n) atTop (𝓝 slope))
    (hminus : Tendsto (fun n : ℕ ↦ minus n / n) atTop (𝓝 (-slope)))
    (hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) * wC ≤ c +
      max (n * wB + ((1 - u) * d) * plus n) (n * wA + (u * d) * minus n)) :
    wC ≤ max (wB + ((1 - u) * d) * slope) (wA + (u * d) * (-slope)) := by
  have hl := (tendsto_const_div_atTop_nhds_zero_nat c).add <|
    ((hplus.const_mul ((1 - u) * d)).const_add wB).max
      ((hminus.const_mul (u * d)).const_add wA)
  rw [zero_add] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop 0, hbound] with n hn h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change wC ≤ c / n + max (wB + ((1 - u) * d) * (plus n / n)) (wA + (u * d) * (minus n / n))
  apply (mul_le_mul_iff_of_pos_right hn').mp
  rw [add_mul, max_mul_of_nonneg _ _ hn'.le]
  convert h using 1 <;> field_simp

/-- A price difference of at most `d * logb 2 q` is realized by a slope
`logb 2 q * s` with `s ∈ [-1,1]`. Using these levels makes both branches
converge to the linear interpolation of the endpoint prices. -/
theorem relocation_le_of_two_bounds {wA wB wC u d c : ℝ} {q : ℕ}
    (hd : 0 < d) (hq : 2 ≤ q)
    (hmove : |wA - wB| ≤ d * logb 2 q)
    (hbranches : ∀ s : ℝ, s ∈ Set.Icc (-1) 1 → ∃ plus minus : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ plus n / n) atTop (𝓝 (logb 2 q * s)) ∧
      Tendsto (fun n : ℕ ↦ minus n / n) atTop (𝓝 (-(logb 2 q * s))) ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) * wC ≤ c +
        max (n * wB + ((1 - u) * d) * plus n) (n * wA + (u * d) * minus n)) :
    wC ≤ (1 - u) * wA + u * wB := by
  have hlog : 0 < logb 2 q := Real.logb_pos (by norm_num) (by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two hq)
  have hden := mul_pos hd hlog
  let s := (wA - wB) / (d * logb 2 q)
  have hs : s ∈ Set.Icc (-1) 1 := by
    have h := abs_le.mp hmove
    exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩
  obtain ⟨plus, minus, hplus, hminus, h⟩ := hbranches s hs
  have hbal : d * logb 2 q * s = wA - wB := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hden.ne'
  apply (relocation_le_of_ratio_limits plus minus hplus hminus h).trans
  apply max_le <;> linarith only [hbal, congrArg (u * ·) hbal]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IndependentRelocation.lean
section

/-! # Independent endpoint choices in placement interpolation

Successive one-index relocation gives the product-law bound for any finite
set of marked indices. The other indices retain their original placements.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset Function

/-- The two-coordinate product law as the four entries of an endpoint table.
The first coordinate indexes rows and the second indexes columns. -/
theorem independent_relocation_two {X Y : Type*} (H : X → Y → ℝ)
    (a b z : X) (c d w : Y) {t u : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hrow : ∀ y, H z y ≤ (1 - t) * H a y + t * H b y)
    (hcol : ∀ x, H x w ≤ (1 - u) * H x c + u * H x d) :
    H z w ≤ (1 - t) * (1 - u) * H a c + (1 - t) * u * H a d +
      t * (1 - u) * H b c + t * u * H b d := by
  calc
    H z w ≤ (1 - t) * H a w + t * H b w := hrow w
    _ ≤ (1 - t) * ((1 - u) * H a c + u * H a d) +
        t * ((1 - u) * H b c + u * H b d) :=
      add_le_add (mul_le_mul_of_nonneg_left (hcol a) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (hcol b) ht.1)
    _ = _ := by ring

/-- If each marked coordinate satisfies one-index relocation in every
background placement, the price is bounded by the expected endpoint price
when the marked coordinates make independent Bernoulli choices. The subset
`U` consists of the coordinates placed at their second endpoint. -/
theorem independent_relocation {I X : Type*} [DecidableEq I] (H : (I → X) → ℝ)
    (a b z : I → X) (t : I → ℝ) (s : Finset I) (p : I → X)
    (ht : ∀ i ∈ s, t i ∈ Set.Icc 0 1)
    (hmove : ∀ i ∈ s, ∀ q : I → X, H (update q i (z i)) ≤
      (1 - t i) * H (update q i (a i)) + t i * H (update q i (b i))) :
    H (s.piecewise z p) ≤ ∑ U ∈ s.powerset,
      (∏ i ∈ s, if i ∈ U then t i else 1 - t i) *
        H (s.piecewise (U.piecewise b a) p) := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert i s hi ih =>
    have ht' := fun j (hj : j ∈ s) ↦ ht j (mem_insert_of_mem hj)
    have hmove' := fun j (hj : j ∈ s) ↦ hmove j (mem_insert_of_mem hj)
    rw [piecewise_insert, sum_powerset_insert hi]
    refine (hmove i (mem_insert_self ..) _).trans ?_
    simp only [update_piecewise_of_notMem _ _ _ hi]
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (ih (update p i (a i)) ht' hmove')
        (sub_nonneg.mpr (ht i (mem_insert_self ..)).2))
      (mul_le_mul_of_nonneg_left (ih (update p i (b i)) ht' hmove')
        (ht i (mem_insert_self ..)).1)).trans_eq
    simp only [mul_sum]
    congr 1
    · apply sum_congr rfl
      intro U hU
      have hiU := notMem_mono (mem_powerset.mp hU) hi
      rw [prod_insert hi, ite_eq_right hiU, piecewise_insert,
        U.piecewise_eq_of_notMem b a hiU, update_piecewise_of_notMem _ _ _ hi, mul_assoc]
    · apply sum_congr rfl
      intro U _
      have hprod : (∏ j ∈ s, if j ∈ insert i U then t j else 1 - t j) =
          ∏ j ∈ s, if j ∈ U then t j else 1 - t j := by
        apply prod_congr rfl
        intro j hj
        simp [ne_of_mem_of_not_mem hj hi]
      have hcorner : s.piecewise ((insert i U).piecewise b a) p =
          s.piecewise (U.piecewise b a) p := by
        apply s.piecewise_congr _ (fun _ _ ↦ rfl)
        intro j hj
        exact piecewise_insert_of_ne _ _ _ (ne_of_mem_of_not_mem hj hi)
      rw [prod_insert hi, ite_eq_left (mem_insert_self ..), hprod, piecewise_insert,
        piecewise_insert_self, hcorner, update_piecewise_of_notMem _ _ _ hi, mul_assoc]

/-- The product-law inequality indexed by the Boolean cube of all endpoint choices. -/
theorem independent_relocation_cube {I X : Type*} [Fintype I] [DecidableEq I]
    (H : (I → X) → ℝ) (a b z : I → X) (t : I → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hmove : ∀ i, ∀ q : I → X, H (update q i (z i)) ≤
      (1 - t i) * H (update q i (a i)) + t i * H (update q i (b i))) :
    H z ≤ ∑ e : I → Bool, (∏ i, if e i then t i else 1 - t i) *
      H (fun i ↦ if e i then b i else a i) := by
  classical
  have h := independent_relocation H a b z t univ z (fun i _ ↦ ht i) (fun i _ ↦ hmove i)
  simp only [piecewise_univ, powerset_univ] at h
  let e : Finset I ≃ (I → Bool) :=
    { toFun := fun U i ↦ decide (i ∈ U)
      invFun := fun v ↦ univ.filter fun i ↦ v i
      left_inv := fun U ↦ by ext i; simp
      right_inv := fun v ↦ by ext i; simp }
  exact h.trans_eq (Fintype.sum_equiv e _ _ (fun U ↦ by simp [e]; exact Or.inl rfl))

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StudentThreshold.lean
section

/-! # The limiting threshold in the Student bound

The squared threshold for a fixed positive wire load tends to twice the natural
logarithm of the ratio of the log-rank to the load, as the flat dimension grows.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

/-- The squared threshold in the Student tail bound tends to its Gaussian counterpart. -/
theorem tendsto_studentThreshold_sq {L m : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * ((L / m) ^ (2 / ((d : ℝ) - 1)) - 1))
      atTop (𝓝 (2 * Real.log (L / m))) := by
  have hden : Tendsto (fun d : ℕ ↦ (d : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hpos : 0 < L / m := div_pos (hm.trans_le hmL) hm
  have hderiv : HasDerivAt (fun x : ℝ ↦ (L / m) ^ (2 * x))
      (2 * Real.log (L / m)) 0 := by
    simpa [mul_comm] using
      (HasDerivAt.const_rpow hpos ((hasDerivAt_id (0 : ℝ)).const_mul 2))
  have hslope := hderiv.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp hden)
  have hfactor : Tendsto (fun d : ℕ ↦ 1 + ((d : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hden).const_add 1
  have h := hfactor.mul hslope
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with d hd
  have hd' : (d : ℝ) - 1 ≠ 0 := by exact_mod_cast (by omega : (d : ℤ) - 1 ≠ 0)
  simp only [Function.comp_apply, zero_add, inv_inv, mul_zero, Real.rpow_zero,
    smul_eq_mul, div_eq_mul_inv]
  field_simp
  ring

/-- Continuity of the square root gives convergence of the Student threshold itself. -/
theorem tendsto_studentThreshold {L m : ℝ} (hm : 0 < m) (hmL : m ≤ L) :
    Tendsto (fun d : ℕ ↦ Real.sqrt ((d : ℝ) * ((L / m) ^ (2 / ((d : ℝ) - 1)) - 1)))
      atTop (𝓝 (Real.sqrt (2 * Real.log (L / m)))) :=
  (tendsto_studentThreshold_sq hm hmL).sqrt

end SpectralBooks
end LinearAlgebra
end OAI

end
