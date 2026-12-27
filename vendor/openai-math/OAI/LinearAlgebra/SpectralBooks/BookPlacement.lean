-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import OAI.LinearAlgebra.SpectralBooks.GroupedSlices
import OAI.LinearAlgebra.SpectralBooks.SquaredDistance
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
import Mathlib.LinearAlgebra.Matrix.ToLin
import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.IncrementLimit

-- OAI/LinearAlgebra/SpectralBooks/PermutationCover.lean
section

/-! # Covering ordered pairs by permutations

The counting argument in the permutation-stretch lemma applies to any finite
transitive action. We count lists missing each prescribed ordered pair and
take a union bound before retaining the distinct entries of a successful list.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [MulAction.IsPretransitive G X]

/-- The number of group elements sending a fixed point to a given target
times the size of the homogeneous space is the order of the group. -/
theorem card_smul_fiber_mul_card (x y : X) [DecidableEq X] :
    Fintype.card {g : G // g • x = y} * Fintype.card X = Fintype.card G := by
  classical
  have h (z : X) :
      Fintype.card {g : G // g • x = z} = Fintype.card {g : G // g • x = y} := by
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G z y
    exact Fintype.card_congr ((Equiv.mulLeft t).subtypeEquiv (fun g => by
      change g • x = z ↔ (t * g) • x = y
      rw [mul_smul, ← ht]
      exact (MulAction.injective t).eq_iff.symm))
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g : G => g • x))
  rw [Fintype.card_sigma] at hsum
  simpa [h, mul_comm] using hsum

/-- If the union bound for lists of length `M` is strictly less than one,
there is a set of at most `M` group elements carrying every point to every
other point. -/
theorem exists_action_cover_of_missedPairs_lt_one [Nonempty X] (M : ℕ)
    (hM : (Fintype.card X : ℝ)^2 * (1 - 1 / (Fintype.card X : ℝ))^M < 1) :
    ∃ P : Finset G, P.card ≤ M ∧ ∀ x y : X, ∃ g ∈ P, g • x = y := by
  classical
  let N : ℝ := Fintype.card X
  let Q : ℝ := Fintype.card G
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := X))
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast (Fintype.card_pos (α := G))
  let misses (p : X × X) : Finset G := univ.filter (fun g => g • p.1 ≠ p.2)
  have hmisses (p : X × X) : ((misses p).card : ℝ) = Q * (1 - 1 / N) := by
    let good := Fintype.card {g : G // g • p.1 = p.2}
    have hgood : (good : ℝ) * N = Q := by
      dsimp [good, N, Q]
      exact_mod_cast card_smul_fiber_mul_card G X p.1 p.2
    have htotal : good + (misses p).card = Fintype.card G := by
      simpa [good, misses, Fintype.card_subtype] using
        (card_filter_add_card_filter_not (s := univ) (fun g : G => g • p.1 = p.2))
    have ht : (good : ℝ) + (misses p).card = Q := by dsimp [Q]; exact_mod_cast htotal
    field_simp [hN.ne']
    nlinarith [congrArg (fun t : ℝ => t * N) ht]
  let bad (p : X × X) : Finset (Fin M → G) := Fintype.piFinset (fun _ => misses p)
  have hbad (p : X × X) : ((bad p).card : ℝ) = (Q * (1 - 1 / N))^M := by
    rw [show (bad p).card = (misses p).card ^ M from Fintype.card_piFinset_const _ _, Nat.cast_pow,
      hmisses]
  have hcount : (((univ.biUnion bad).card : ℕ) : ℝ) ≤ N^2 * (Q * (1 - 1 / N))^M := by
    calc
      _ ≤ ((∑ p, (bad p).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = _ := by simp [Nat.cast_sum, hbad, Fintype.card_prod, N, pow_two]
  have hall : (univ.biUnion bad).card < Fintype.card (Fin M → G) := by
    have hp : 0 < Q^M := pow_pos hQ _
    change N^2 * (1 - 1 / N)^M < 1 at hM
    have hlt : (((univ.biUnion bad).card : ℕ) : ℝ) < Q^M := calc
      _ ≤ _ := hcount
      _ = (N^2 * (1 - 1 / N)^M) * Q^M := by rw [mul_pow]; ring
      _ < Q^M := by simpa using mul_lt_mul_of_pos_right hM hp
    rw [Fintype.card_pi_const]
    dsimp [Q] at hlt
    exact_mod_cast hlt
  obtain ⟨f, hf⟩ : ∃ f, f ∉ univ.biUnion bad := by
    by_contra! h
    exact (card_lt_iff_ne_univ _).mp hall (eq_univ_of_forall h)
  refine ⟨univ.image f, ?_, fun x y => ?_⟩
  · simpa using card_image_le (s := univ) (f := f)
  · have hxy : f ∉ bad (x,y) := fun h => hf (mem_biUnion.mpr ⟨(x,y), mem_univ _, h⟩)
    have hex : ∃ j, f j • x = y := by
      by_contra! h
      exact hxy (Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _, h i⟩))
    obtain ⟨j, hj⟩ := hex
    exact ⟨f j, mem_image_of_mem f (mem_univ _), hj⟩

/-- The cover size in the proof of the permutation-stretch lemma, with the
manuscript's base-two logarithm. -/
theorem exists_small_action_cover [Nonempty X] :
    ∃ P : Finset G,
      P.card ≤ ⌈3 * (Fintype.card X : ℝ) * Real.logb 2 (2 * (Fintype.card X : ℝ))⌉₊ ∧
      ∀ x y : X, ∃ g ∈ P, g • x = y :=
  exists_action_cover_of_missedPairs_lt_one G X _ (missedPairs_lt_one _ Fintype.card_pos)

/-- The small cover consists of actual coordinate permutations of a prescribed
word type. Constant letter counts give the balanced words of the manuscript. -/
theorem exists_word_permutation_cover (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    (counts : α → ℕ) [Nonempty (WordsOfContent ι α counts)] :
    let N := Fintype.card (WordsOfContent ι α counts)
    ∃ P : Finset (Equiv.Perm ι), P.card ≤ ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊ ∧
      ∀ x y : WordsOfContent ι α counts, ∃ π ∈ P, ∀ i, x.1 (π.symm i) = y.1 i := by
  classical
  obtain ⟨P, hc, h⟩ := exists_small_action_cover (Equiv.Perm ι) (WordsOfContent ι α counts)
  refine ⟨P, hc, fun x y => ?_⟩
  obtain ⟨π, hπ, hxy⟩ := h x y
  exact ⟨π, hπ, fun i => congrArg (fun w : WordsOfContent ι α counts => w.1 i) hxy⟩

open Filter
open scoped Topology

/-- The balanced-word permutation covers in the stretch argument. Along the
multiples `m = R * k`, their base-two logarithms divided by `m` tend to
`log₂ R`. The covering equation has the orientation used in the restriction
at the common site. -/
theorem exists_balanced_permutation_covers {R : ℕ} (hR : 0 < R) :
    ∃ P : (k : ℕ) → Finset (Equiv.Perm (Fin (R * k))),
      (∀ k (i j : BalancedWords R k), ∃ π ∈ P k, j.1 ∘ π = i.1) ∧
      Tendsto (fun k : ℕ => Real.logb 2 (P k).card / ((R : ℝ) * k)) atTop (𝓝 (Real.logb 2 R)) := by
  classical
  let W := BalancedWords R
  have hpos (k : ℕ) : 0 < Fintype.card (W k) := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  let (k : ℕ) : Nonempty (W k) := Fintype.card_pos_iff.mp (hpos k)
  choose P hsize hcover using
    (fun k : ℕ => exists_small_action_cover (Equiv.Perm (Fin (R * k))) (W k))
  refine ⟨P, ?_, ?_⟩
  · intro k i j
    obtain ⟨π, hπ, eq⟩ := hcover k i j
    refine ⟨π, hπ, funext fun t => ?_⟩
    have ht := (congrArg (fun w : W k => w.1 (π t)) eq).symm
    change j.1 (π t) = i.1 (π.symm (π t)) at ht
    simpa using ht
  · have hlo (k : ℕ) : Fintype.card (W k) ≤ (P k).card := by
      let x : W k := Classical.choice (Fintype.card_pos_iff.mp (hpos k))
      have hsurj : Function.Surjective (fun p : P k => p.1 • x) := by
        intro y
        obtain ⟨p, hp, h⟩ := hcover k x y
        exact ⟨⟨p, hp⟩, h⟩
      simpa using Fintype.card_le_of_surjective _ hsurj
    have htop : Tendsto (fun k : ℕ => R * k) atTop atTop := by
      exact tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => Nat.le_mul_of_pos_left k hR) tendsto_id
    have herr := (tendsto_permutationCover_error R).comp htop
    let A : ℝ := Real.logb 2 (4 * (1 + Real.logb 2 R))
    have hupper : Tendsto (fun k : ℕ => Real.logb 2 R +
        (A + Real.logb 2 (R * k : ℕ)) / (R * k : ℕ)) atTop (𝓝 (Real.logb 2 R)) := by
      simpa [A, Function.comp_def] using (tendsto_const_nhds (x := Real.logb 2 R)).add herr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_logb_card_balancedWords_div_length hR) hupper
    · filter_upwards with k
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos k)
        (by exact_mod_cast hlo k)
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hlen : 0 < (R : ℝ) * (k : ℝ) := by positivity
      have h := permutationCover_logb_le hR (Nat.mul_pos hR hk) (hpos k)
        ((hpos k).trans_le (hlo k)) (card_balancedWords_le R k) (hsize k)
      apply (div_le_iff₀ hlen).mpr
      push_cast at h ⊢
      dsimp only [A]
      field_simp
      linarith

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchLimit.lean
section

/-! # Passing to the limit in the permutation stretch

The two upper bounds on the selected summand apply to the same word. After
adding the first with weight `λ` to the second, the sum of the prices of the
letters is bounded by length times the highest letter price. This makes the
bound uniform in the choice of word and permits the limit in Lemma `stretch`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped BigOperators Topology

/-- The selected summand estimates of the permutation stretch imply the
ordinary-sum bound for the combined price `λ a + b + c`. Here `bc` is `b+c`,
`N` is the balanced-word count, and `M` counts the covering permutations.
The word length runs through the multiples `R * k` of the alphabet size. -/
theorem permutationStretch_sum_bound {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E aX bcX : ℝ} (hlam : 0 ≤ lam)
    (a bc : Fin L → ℝ) (N M : ℕ → ℕ)
    (hincrement : bcX = aX + E * logb 2 R)
    (hN : Tendsto (fun k : ℕ ↦ logb 2 (N k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)))
    (hM : Tendsto (fun k : ℕ ↦ logb 2 (M k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)))
    (hselect : ∀ k : ℕ, 0 < k → ∃ (w : Fin (R * k) → Fin L) (z : ℝ),
      (R : ℝ) * k * (aX - D * logb 2 R) + (D + E) * logb 2 (N k) ≤
        z + D * ((R : ℝ) * k) * logb 2 L ∧
      z ≤ (∑ j, a (w j)) + E * logb 2 (M k) ∧
      z ≤ (∑ j, bc (w j)) + E * ((R : ℝ) * k) * logb 2 L) :
    ∃ i : Fin L, lam * aX + bcX ≤ lam * a i + bc i + ((lam + 1) * D + E) * logb 2 L := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun l => lam * a l + bc l)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  let P := aX - D * logb 2 R
  let bound (k : ℕ) := (lam + 1) *
      (P + (D + E) * (logb 2 (N k) / ((R : ℝ) * k)) - D * logb 2 L) -
      lam * E * (logb 2 (M k) / ((R : ℝ) * k)) - E * logb 2 L
  have hbound : ∀ᶠ k : ℕ in atTop, bound k ≤ lam * a i + bc i := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨w, z, hlow, ha, hbc⟩ := hselect k hk
    have hlength : 0 < (R : ℝ) * k := by positivity
    have hwords : lam * (∑ j, a (w j)) + (∑ j, bc (w j)) ≤
        ((R : ℝ) * k) * (lam * a i + bc i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j : Fin (R * k), (lam * a i + bc i) :=
          Finset.sum_le_sum fun j _ => hi (w j) (Finset.mem_univ _)
        _ = _ := by simp [mul_add]
    change (R : ℝ) * k * P + _ ≤ _ at hlow
    apply (mul_le_mul_iff_right₀ hlength).mp
    dsimp only [bound]
    have hcancel : (logb 2 (N k) / ((R : ℝ) * k)) * ((R : ℝ) * k) = logb 2 (N k) :=
      div_mul_cancel₀ _ hlength.ne'
    linarith only [hwords, hbc, mul_le_mul_of_nonneg_left ha hlam,
      mul_le_mul_of_nonneg_left hlow (show 0 ≤ lam + 1 by positivity),
      congrArg (fun x => lam * E * x) (div_mul_cancel₀ (logb 2 (M k)) hlength.ne'),
      congrArg (fun x => (lam + 1) * (D + E) * x) hcancel]
  have hlim : Tendsto bound atTop (𝓝 ((lam + 1) * (P + (D + E) * logb 2 R - D * logb 2 L) -
      lam * E * logb 2 R - E * logb 2 L)) := by
    dsimp only [bound]
    exact (((((hN.const_mul (D + E)).const_add P).sub_const (D * logb 2 L)).const_mul
      (lam + 1)).sub (hM.const_mul (lam * E))).sub_const _
  have hfinal := le_of_tendsto hlim hbound
  dsimp only [P] at hfinal
  linarith only [hfinal, hincrement]

/-- Apply the stretch limit to the actual balanced words and their coordinate
permutation covers. For every cover it suffices to establish the three finite
price estimates for one common product word. -/
theorem permutationStretch_sum_bound_of_covers {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E aX bcX : ℝ} (hlam : 0 ≤ lam) (a bc : Fin L → ℝ)
    (hincrement : bcX = aX + E * logb 2 R)
    (hselect : ∀ k : ℕ, 0 < k → ∀ P : Finset (Equiv.Perm (Fin (R * k))),
      (∀ i j : BalancedWords R k, ∃ perm ∈ P, j.1 ∘ perm = i.1) →
      ∃ (w : Fin (R * k) → Fin L) (z : ℝ),
        (R : ℝ) * k * (aX - D * logb 2 R) +
            (D + E) * logb 2 (Fintype.card (BalancedWords R k)) ≤
          z + D * ((R : ℝ) * k) * logb 2 L ∧
        z ≤ (∑ j, a (w j)) + E * logb 2 P.card ∧
        z ≤ (∑ j, bc (w j)) + E * ((R : ℝ) * k) * logb 2 L) :
    ∃ i : Fin L, lam * aX + bcX ≤ lam * a i + bc i + ((lam + 1) * D + E) * logb 2 L := by
  obtain ⟨P, hcover, hlimit⟩ := exists_balanced_permutation_covers hR
  exact permutationStretch_sum_bound hR hL hlam a bc
    (fun k => Fintype.card (BalancedWords R k)) (fun k => (P k).card) hincrement
    (tendsto_logb_card_balancedWords_div_length hR) hlimit
    (fun k hk => hselect k hk (P k) (hcover k))

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Facet.lean
section

/-! # The limiting gradient on the common facet

At a point in the relative interior of the common facet, the distance function
restricts to the Euclidean distance from a point at positive normal height.
This identifies each unit outward-facing limiting subgradient with the normal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E} {f : E → ℝ} {p e g : E} {r : ℝ}

/-- A subgradient of the distance function at a relative interior point of the
facet annihilates each tangent direction. The neighborhood hypothesis says that
the two charts agree on the facet and that the indicated line stays in it locally. -/
theorem facet_tangential_inner_eq_zero (hr : 0 < r) (he : ‖e‖ = 1)
    (hsupp : ∀ z ∈ C, r + ⟪g, z - p⟫_ℝ ≤ f z)
    {v : E} (hv : ⟪v, e⟫_ℝ = 0)
    (hfacet : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖) :
    ⟪g, v⟫_ℝ = 0 := by
  let c := ⟪g, v⟫_ℝ
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t * c :=
    (isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))).mem_nhds
      (by simpa using hr)
  let Q := fun t : ℝ ↦ t ^ 2 * (‖v‖ ^ 2 - c ^ 2) - t * (2 * r * c)
  have hmin : IsLocalMin Q 0 := by
    filter_upwards [hfacet, hpos] with t ht hrt
    have h := hsupp _ ht.1
    rw [ht.2, add_sub_cancel_left, add_sub_add_left_eq_sub, real_inner_smul_right] at h
    have hsq := pow_le_pow_left₀ hrt.le h 2
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hv,
      norm_smul, norm_smul, he] at hsq
    simp only [Real.norm_eq_abs, mul_one, mul_zero, sub_zero, mul_pow, sq_abs] at hsq
    change Q 0 ≤ Q t
    dsimp [Q]
    dsimp [c] at *
    nlinarith
  have hQ : HasDerivAt Q (-(2 * r * c)) 0 := by
    dsimp [Q]
    convert! ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2 - c ^ 2)).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (2 * r * c))) using 1
    simp
  have h := hmin.hasDerivAt_eq_zero hQ
  change c = 0
  rcases mul_eq_zero.mp (by linarith : 2 * r * c = 0) with hzero | hzero
  · nlinarith
  · exact hzero

/-- A unit vector orthogonal to all tangent directions and pointing outwards
is the outward unit normal. -/
theorem eq_normal_of_unit_tangential_zero (hg : ‖g‖ = 1) (he : ‖e‖ = 1)
    (hge : 0 ≤ ⟪g, e⟫_ℝ) (htan : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ⟪g, v⟫_ℝ = 0) :
    g = e := by
  have hproj : ⟪g - ⟪g, e⟫_ℝ • e, e⟫_ℝ = 0 := by
    simp [inner_sub_left, real_inner_smul_left, he]
  have ht := htan _ hproj
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hg] at ht
  have hone : ⟪g, e⟫_ℝ = 1 := by nlinarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real g e
  rw [hg, he, hone] at h
  nlinarith [norm_nonneg (g - e)]

/-- If all gradients along a sequence approaching the relative interior of
the facet are unit and have nonnegative normal component, they converge to the
outward unit normal. -/
theorem facet_gradient_tendsto_normal [FiniteDimensional ℝ E] {y G : ℕ → E}
    (hr : 0 < r) (he : ‖e‖ = 1)
    (hy : Tendsto y atTop (𝓝 p)) (hf : Tendsto (fun j ↦ f (y j)) atTop (𝓝 r))
    (hunit : ∀ j, ‖G j‖ = 1) (hout : ∀ j, 0 ≤ ⟪G j, e⟫_ℝ)
    (hsupp : ∀ j z, z ∈ C → f (y j) + ⟪G j, z - y j⟫_ℝ ≤ f z)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖) :
    Tendsto G atTop (𝓝 e) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨g, hg, ms, hms, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun k ↦ G (ns k)) (fun k ↦ by simpa [Metric.mem_sphere] using hunit (ns k))
  have hge : 0 ≤ ⟪g, e⟫_ℝ := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (hlim.inner tendsto_const_nhds) (fun k ↦ hout (ns (ms k)))
  have hs : ∀ z ∈ C, r + ⟪g, z - p⟫_ℝ ≤ f z := by
    intro z hz
    have hsub := hns.comp hms.tendsto_atTop
    exact le_of_tendsto_of_tendsto' ((hf.comp hsub).add
      (hlim.inner (tendsto_const_nhds.sub (hy.comp hsub)))) tendsto_const_nhds
      (fun k ↦ hsupp (ns (ms k)) z hz)
  have heq := eq_normal_of_unit_tangential_zero (by simpa [Metric.mem_sphere] using hg)
    he hge (fun v hv ↦ facet_tangential_inner_eq_zero hr he hs hv (hfacet v hv))
  exact ⟨ms, heq ▸ hlim⟩

/-- Equation (book-cross-distance), using the gradient information at the
outward differentiability points. Rademacher's theorem supplies the sequence,
and the strong convexity inequality is the CAT(0) squared-distance bound in
the Euclidean chart. -/
theorem facet_sq_distance_lower_bound [FiniteDimensional ℝ E]
    (hlip : LipschitzOnWith 1 f C) (hc : ConvexOn ℝ C f)
    (hcat : StrongConvexOn C 2 (fun z ↦ f z ^ 2))
    (hp : p ∈ interior C) (hr : 0 < r) (hfp : f p = r) (he : ‖e‖ = 1)
    (hout : ∀ y ∈ interior C, 0 < ⟪y - p, e⟫_ℝ → 0 < f y →
      DifferentiableAt ℝ f y → ‖gradient f y‖ = 1 ∧ 0 ≤ ⟪e, gradient f y⟫_ℝ)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖)
    {z : E} (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  obtain ⟨y, hy, hyj⟩ := exists_differentiable_seq_above_facet hlip hp (hfp ▸ hr) he
  have hym j := interior_subset (hyj j).1
  have hd j := (hyj j).2.2.2.hasGradientAt
  have hf : Tendsto (fun j ↦ f (y j)) atTop (𝓝 r) := by
    rw [← hfp]
    exact (hlip.continuousOn _ (interior_subset hp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hy, Eventually.of_forall hym⟩)
  have hgrad j := hout _ (hyj j).1 (hyj j).2.1 (hyj j).2.2.1 (hyj j).2.2.2
  apply sq_distance_support_of_tendsto_gradient hcat hym hd hy hf _ hz
  exact facet_gradient_tendsto_normal hr he hy hf (fun j ↦ (hgrad j).1)
    (fun j ↦ by simpa only [real_inner_comm (gradient f (y j)) e] using (hgrad j).2)
    (fun j _ h ↦ convex_support_of_hasGradientAt hc (hym j) (hd j) h) hfacet

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FacetIntegral.lean
section

/-! # The cross-distance lower bound from the outward width increment

The limiting-gradient argument uses the normal-cone integral comparison
in the tangent model at the exterior differentiability points of the page.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Book MeasureTheory Filter Set
open scoped InnerProductSpace Topology

/-- The normal-cone comparison in the book theorem implies the squared lower
bound on the distance to a point of normal height `r` on the other page. -/
theorem facet_sq_distance_of_outward_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {C K : Set E} {f : E → ℝ} {p e : E} {r : ℝ}
    (hlip : LipschitzOnWith 1 f C) (hc : ConvexOn ℝ C f)
    (hcat : StrongConvexOn C 2 (fun z ↦ f z ^ 2))
    (hp : p ∈ interior C) (hr : 0 < r) (hfp : f p = r) (he : ‖e‖ = 1)
    (hK : IsCompact K) (hbelow : ∀ z ∈ K, ⟪e, z - p⟫_ℝ ≤ 0)
    (hcmp : ∀ y ∈ interior C, 0 < ⟪y - p, e⟫_ℝ → 0 < f y → DifferentiableAt ℝ f y →
      ∫ n in normalCone K y, outwardWeight e n ∂σ ≤
      ∫ n in normalCone K y ∩ {n | ⟪(n : Lift E), liftedDirection (gradient f y) (f y)⟫_ℝ ≤ 0},
        outwardWeight e n ∂σ)
    (hfacet : ∀ v : E, ⟪v, e⟫_ℝ = 0 → ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
      f (p + t • v) = ‖(p + t • v) - (p + r • e)‖)
    {z : E} (hz : z ∈ C) :
    r ^ 2 + 2 * r * ⟪e, z - p⟫_ℝ + ‖z - p‖ ^ 2 ≤ f z ^ 2 := by
  apply facet_sq_distance_lower_bound hlip hc hcat hp hr hfp he _ hfacet hz
  intro y hy hout hpos hd
  have hg : ‖gradient f y‖ ≤ 1 := by
    simpa [gradient] using norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy) hlip
  refine unit_gradient_of_outward_integral σ hK he hpos hg (fun w hw ↦ ?_)
    (hcmp y hy hout hpos hd)
  rw [real_inner_comm e (y - p), inner_sub_right] at hout
  have h := hbelow w hw
  rw [inner_sub_right] at h ⊢
  linarith

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GroupedProduct.lean
section

/-!
# Collapsing two private sets in opposite directions

Each grouped placement is regarded as a private tensor on the original set of
sites, by inserting one-dimensional legs. The original tensor is a restriction
of the literal product of these two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C U : Type} [Fintype B] [Fintype C] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Group all `C` indices at the common site and leave one coordinate there
for each original coordinate on `B`. -/
def groupRight (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    Tensor K (U × (∀ c, Y c)) (∀ b, X b) (C → Unit) := fun p x _ => T p.1 x p.2

/-- Group all `B` indices at the common site and retain the `C` coordinates. -/
def groupLeft (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    Tensor K (U × (∀ b, X b)) (B → Unit) (∀ c, Y c) := fun p _ y => T p.1 p.2 y

/-- Doubling, equation `doubling-slices`, at the level of restriction. The
tensor on the right is the sitewise product of the two collapsed placements. -/
theorem restricts_product_collapsed_placements (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).Restricts ((bookRaw (groupRight T)).mul (bookRaw (groupLeft T))) := by
  let P : Tensor K ((U × (∀ c, Y c)) × (U × (∀ b, X b))) (∀ b, X b) (∀ c, Y c) :=
    fun p x y => T p.1.1 x p.1.2 * T p.2.1 p.2.2 y
  have h := (siteRestriction_iff_isRestriction T P).mp (siteRestriction_grouped_product T)
  apply SiteTensor.restrict_trans h
  let e : ∀ i, bookLeg ((U × (∀ c, Y c)) × (U × (∀ b, X b))) X Y i ≃
      bookLeg (U × (∀ c, Y c)) X (fun _ : C => Unit) i ×
        bookLeg (U × (∀ b, X b)) (fun _ : B => Unit) Y i
    | .inl _ => Equiv.refl _
    | .inr (.inl b) => (Equiv.prodUnique (X b) Unit).symm
    | .inr (.inr c) => (Equiv.uniqueProd (Y c) Unit).symm
  exact SiteTensor.restrict_of_equiv e (fun _ => rfl)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SlicePrice.lean
section

/-! # The sum of prices at the two collapsed placements

The product restriction gives an upper bound by the sum of prices of two
private tensors. In each collapsed placement the corresponding private tensor
is obtained by relabeling the coordinates at the common site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation PermutationStretch
open scoped Classical

variable {K : Type*} [Field K] {B C U : Type} [Fintype B] [Fintype C] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Moving the `C` coordinates to the common site costs nothing for a
placement allowing grouped operations on `C`. -/
theorem SitePriceEval.MonoGroupedC.groupRight_le {p : SitePriceEval K B C}
    (hp : p.MonoGroupedC) (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    p.value (groupRight T) ≤ p.value T :=
  hp T (LinearMap.funLeft K K (Prod.fst : (U × (∀ c, Y c)) × (C → Unit) → U × (∀ c, Y c)))

/-- Moving the `B` coordinates to the common site in the second placement. -/
theorem SitePriceEval.MonoGroupedB.groupLeft_le {p : SitePriceEval K B C}
    (hp : p.MonoGroupedB) (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    p.value (groupLeft T) ≤ p.value T :=
  hp T (LinearMap.funLeft K K (Prod.fst : (U × (∀ b, X b)) × (B → Unit) → U × (∀ b, X b)))

/-- The collapsed-placement inequality `doubling-slices`. Private agreement
is only needed at the two private tensors obtained from `T`. -/
theorem collapsed_slice_price_le (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.MonoGroupedC) (hc : c.MonoGroupedB)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : T ≠ 0)
    (hagB : a.value (groupRight T) = b.value (groupRight T))
    (hagC : a.value (groupLeft T) = c.value (groupLeft T)) :
    a.value T ≤ b.value T + c.value T := by
  let P (p : U × (∀ c, Y c)) (x : ∀ b, X b) := T p.1 x p.2
  let Q (p : U × (∀ b, X b)) (y : ∀ c, Y c) := T p.1 p.2 y
  have hP : P ≠ 0 := fun h => hT (funext fun u => funext fun x => funext fun y =>
    congrFun (congrFun h (u, y)) x)
  have hQ : Q ≠ 0 := fun h => hT (funext fun u => funext fun x => funext fun y =>
    congrFun (congrFun h (u, x)) y)
  calc
    a.value T ≤ a.value (joinedPrivate P Q) := a.mono (siteRestriction_grouped_product T)
    _ = a.value (groupRight T) + a.value (groupLeft T) := value_joinedPrivate a ha P Q hP hQ
    _ = b.value (groupRight T) + c.value (groupLeft T) := by rw [hagB, hagC]
    _ ≤ b.value T + c.value T := add_le_add (hb.groupRight_le T) (hc.groupLeft_le T)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SitePriceEval/GroupedPriceLaws.lean
section

/-! # Price invariance under grouping and monotonicity of grouped operations

A linear map on grouped coordinates is an ordinary matrix at the common site
after grouping. This identifies the grouping-invariance statement of the
transport estimate with the grouped monotonicity used in permutation stretch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

namespace SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C)

/-- The price is invariant under relocating every `C` coordinate to the common site. -/
def GroupingInvariantC : Prop :=
  ∀ {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)), p.value (groupRight T) = p.value T

/-- The corresponding invariance under relocation of the `B` coordinates. -/
def GroupingInvariantB : Prop :=
  ∀ {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)), p.value (groupLeft T) = p.value T

theorem monoGroupedC_iff_groupingInvariant : p.MonoGroupedC ↔ p.GroupingInvariantC := by
  constructor
  · intro hp U X Y _ _ _ T
    apply le_antisymm (hp.groupRight_le T)
    exact hp (groupRight T) (LinearMap.funLeft K K
      (fun t : U × (∀ c, Y c) => (t, fun _ : C => ())))
  · intro hinv U V X Y Y' _ _ _ _ _ T A
    rw [← hinv (fun v x y => A (fun t => T t.1 x t.2) (v, y)), ← hinv T]
    apply p.mono
    apply siteRestriction_central_map _ _ (LinearMap.toMatrix' A)
    intro v x _
    exact congrFun (A.toMatrix'_mulVec (fun t => T t.1 x t.2)) v

theorem monoGroupedB_iff_groupingInvariant : p.MonoGroupedB ↔ p.GroupingInvariantB := by
  constructor
  · intro hp U X Y _ _ _ T
    apply le_antisymm (hp.groupLeft_le T)
    exact hp (groupLeft T) (LinearMap.funLeft K K
      (fun t : U × (∀ b, X b) => (t, fun _ : B => ())))
  · intro hinv U V X X' Y _ _ _ _ _ T A
    rw [← hinv (fun v x y => A (fun t => T t.1 t.2 y) (v, x)), ← hinv T]
    apply p.mono
    apply siteRestriction_central_map _ _ (LinearMap.toMatrix' A)
    intro v _ y
    exact congrFun (A.toMatrix'_mulVec (fun t => T t.1 t.2 y)) v

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchOrdinary.lean
section

/-! # The ordinary-sum estimate for a diagonal times two private tensors

This combines the independent-diagonal restriction with the ordinary-sum expansion
and the two bounds on the same tagged word. Balanced-word covers yield the base-two
loss `((λ + 1)D + E) log₂ L` after division by the tensor-power length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section
open PermutationStretch PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

/-- Agreement on all nonzero tensors private to the common site and `B`. -/
def SitePriceEval.AgreesB (p q : SitePriceEval K B C) : Prop :=
  ∀ {U : Type} {X : B → Type} [Fintype U] [∀ b, Fintype (X b)] (T : U → (∀ b, X b) → K),
    T ≠ 0 → p.value (placeB C T) = q.value (placeB C T)

/-- Agreement on all nonzero tensors private to the common site and `C`. -/
def SitePriceEval.AgreesC (p q : SitePriceEval K B C) : Prop :=
  ∀ {U : Type} {Y : C → Type} [Fintype U] [∀ c, Fintype (Y c)] (T : U → (∀ c, Y c) → K),
    T ≠ 0 → p.value (placeC B T) = q.value (placeC B T)

private theorem private_slice_le (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    {U : Type} {X : B → Type} {Y : C → Type} [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (h : T ≠ 0) : a.value T ≤ b.value T + c.value T := by
  apply collapsed_slice_price_le a b c ha hb hc T h
  · apply (hagB (fun (p : U × (∀ c, Y c)) x => T p.1 x p.2) ?_).symm
    exact fun hz => h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,y)) x)
  · apply (hagC (fun (p : U × (∀ b, X b)) y => T p.1 p.2 y) ?_).symm
    exact fun hz => h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,x)) y)

/-- The permutation-stretch estimate expressed in terms of the product, sum,
collapse, private agreement, and diagonal evaluations of actual site prices. -/
theorem permutationStretch_ordinary_sum {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E : ℝ} (hlam : 0 ≤ lam) (hE : 0 ≤ E)
    (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hwordA : a.WordProductAdditive) (hwordB : b.WordProductAdditive) (hwordC : c.WordProductAdditive)
    (hsumA : a.OrdinarySumBound D) (hsumC : c.OrdinarySumBound E)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hdiagB : ∀ (W : Type) [Fintype W] [Nonempty W],
      a.value (diagB (K := K) B C W) = D * Real.logb 2 (Fintype.card W))
    (hdiagC : ∀ (W : Type) [Fintype W] [Nonempty W],
      a.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W))
    (hdiag : a.value (diagAll (K := K) B C (Fin R)) = D * Real.logb 2 R)
    {U V : Type} {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (T : Fin L → Tensor K (Fin R × U × V) (∀ b, Fin R × X b) (∀ c, Fin R × Y c))
    (hT : ∀ l, T l ≠ 0)
    (hsum : sharedTarget (R := Fin R) P Q = ∑ l, T l)
    (hinc : let S := sharedTarget (R := Fin R) P Q
      b.value S + c.value S = a.value S + E * Real.logb 2 R) :
    let S := sharedTarget (R := Fin R) P Q
    ∃ l, lam * a.value S + (b.value S + c.value S) ≤
      lam * a.value (T l) + (b.value (T l) + c.value (T l)) + ((lam + 1) * D + E) * Real.logb 2 L := by
  let : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  apply permutationStretch_sum_bound_of_covers hR hL hlam (fun l => a.value (T l))
    (fun l => b.value (T l) + c.value (T l)) hinc
  intro k _ tags htags
  let W := BalancedWords R k
  have hw : 0 < Fintype.card W := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  let nw : Nonempty W := Fintype.card_pos_iff.mp hw
  let word : W ↪ (Fin (R * k) → Fin R) := ⟨Subtype.val, Subtype.val_injective⟩
  let perm : tags → Equiv.Perm (Fin (R * k)) := Subtype.val
  have cover (i j : W) : ∃ t : tags, word j ∘ perm t = word i := by
    obtain ⟨t, ht, he⟩ := htags i j
    exact ⟨⟨t, ht⟩, he⟩
  let : Nonempty tags := (cover nw.some nw.some).elim (fun t _ => ⟨t⟩)
  have he w u v x y := congrFun (congrFun (congrFun hsum (w, u, v)) x) y
  obtain ⟨s, z, hlow, hua, hubc⟩ := exists_stretch_word a b c hsumA
    (a.diagonalControlBound_of_product ha hE hdiagC) hb hc hsumC word perm cover P Q T
    (fun w u v x y => by simpa [sharedTarget, Finset.sum_apply] using he w u v x y)
    (fun s => private_slice_le a b c ha hb hc hagB hagC _
      (tagged_permutations_ne_zero perm _ (wordProduct_ne_zero T hT s)))
  have hlowval := value_independent_eq_sharedTarget_sub (R := Fin R) (M := Fin (R * k)) (W := W)
    a ha hwordA P Q hP hQ (by simpa using hdiag) (hdiagB W) (hdiagC W)
  rw [hlowval] at hlow
  refine ⟨s, z, ?_, ?_, ?_⟩
  · simpa only [W, Fintype.card_fin, Nat.cast_mul] using hlow
  · simpa only [hwordA T hT, Fintype.card_coe] using hua
  · simpa only [hwordB T hT, hwordC T hT, Finset.sum_add_distrib, Fintype.card_fin,
      Nat.cast_mul] using hubc

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchEstimate.lean
section

/-! # Permutation stretch at two collapsed placements

All diagonal values here are evaluations on binary diagonals. Their powers, the
zero cost of a fully collapsed private tensor, and the target increment are
consequences of product additivity and the grouped-site local maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section
open PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

/-- Lemma `stretch` for finite site coefficients. Its price operations are
restriction monotonicity, nonzero product additivity, and the ordinary-sum
estimate at the two binary diagonal prices. -/
theorem permutationStretch_of_collapses {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (haSum : a.OrdinarySumBound (a.value (diagAll (K := K) B C (Fin 2))))
    (hcSum : c.OrdinarySumBound (c.value (diagAll (K := K) B C (Fin 2))))
    (hbc : b.MonoGroupedC) (hcb : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hD : a.value (diagAll (K := K) B C (Fin 2)) = a.value (diagB (K := K) B C (Fin 2)))
    {U V : Type} {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (T : Fin L → Tensor K (Fin R × U × V) (∀ b, Fin R × X b) (∀ c, Fin R × Y c))
    (hT : ∀ l, T l ≠ 0) (hsum : sharedTarget (R := Fin R) P Q = ∑ l, T l) :
    let S := sharedTarget (R := Fin R) P Q
    let D := a.value (diagAll (K := K) B C (Fin 2))
    let E := a.value (diagC (K := K) B C (Fin 2))
    ∃ l, lam * a.value S + (b.value S + c.value S) ≤
      lam * a.value (T l) + (b.value (T l) + c.value (T l)) + ((lam + 1) * D + E) * Real.logb 2 L := by
  let : Nonempty (Fin R) := ⟨⟨0,hR⟩⟩
  have diagNZ {I W : Type} [Nonempty W] : diagonalCoeff (K := K) (B := I) (W := W) ≠ 0 := by
    intro hz
    let w := Classical.arbitrary W
    simpa [diagonalCoeff] using congrFun (congrFun hz w) (fun _ => w)
  have bdiag (W : Type) [Fintype W] [Nonempty W] :
      b.value (diagAll (K := K) B C W) = a.value (diagB (K := K) B C W) :=
    (hbc.value_diagAll_eq_diagB W).trans (hagB _ diagNZ)
  have cdiag (W : Type) [Fintype W] [Nonempty W] :
      c.value (diagAll (K := K) B C W) = a.value (diagC (K := K) B C W) :=
    (hcb.value_diagAll_eq_diagC W).trans (hagC _ diagNZ)
  rw [cdiag (Fin 2)] at hcSum
  apply permutationStretch_ordinary_sum hR hL hlam (value_diagC_two_nonneg a ha) a b c ha
    (a.wordProductAdditive_of_binaryProductAdditive ha) (b.wordProductAdditive_of_binaryProductAdditive hb)
    (c.wordProductAdditive_of_binaryProductAdditive hc) haSum hcSum hbc hcb hagB hagC
    (fun W _ _ => hD ▸ value_diagB_eq_logb a ha W) (fun W _ _ => value_diagC_eq_logb a ha W)
    (by simpa only [Fintype.card_fin] using value_diagAll_eq_logb a ha (Fin R)) P Q hP hQ T hT hsum
  simpa only [Fintype.card_fin] using sharedTarget_increment (R := Fin R) a b c ha hb hc P Q hP hQ
    (value_diagAll_eq_logb a ha (Fin R))
    ((bdiag (Fin R)).trans (hD ▸ value_diagB_eq_logb a ha (Fin R)))
    ((cdiag (Fin R)).trans (value_diagC_eq_logb a ha (Fin R))) (hagB P hP)
    (hbc.value_placeC_eq_zero hb Q hQ) (hcb.value_placeB_eq_zero hc P hP) (hagC Q hQ)

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookCollapseLeft.lean
section

/-! # Grouping the left private sites at the common site -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

/-- Move every site of the left branch to the common site. -/
def collapseBookLeft {B C : Type} : BookSite B C → BookSite B C
  | .inl _ => .inl ()
  | .inr (.inl _) => .inl ()
  | .inr (.inr c) => .inr (.inr c)

variable {B C U : Type} {X : B → Type} {Y : C → Type}

private def leftCommonFiber :
    ((k : {k : BookSite B C // collapseBookLeft k = .inl ()}) → bookLeg U X Y k.val) ≃
      U × (∀ b, X b) where
  toFun f := (f ⟨.inl (), rfl⟩, fun b => f ⟨.inr (.inl b), rfl⟩)
  invFun p
    | ⟨.inl _, _⟩ => p.1
    | ⟨.inr (.inl b), _⟩ => p.2 b
    | ⟨.inr (.inr _), h⟩ => nomatch h
  left_inv f := by
    funext ⟨k, hk⟩
    rcases k with _ | b | c
    · rfl
    · rfl
    · cases hk
  right_inv _ := rfl

private def leftCollapseLeg (j : BookSite B C) :
    ((k : {k // collapseBookLeft k = j}) → bookLeg U X Y k.val) ≃
      bookLeg (U × (∀ b, X b)) (fun _ : B => Unit) Y j := by
  rcases j with _ | b | c
  · exact leftCommonFiber
  · apply fiberEmptyEquiv
    rintro (_ | _ | _) <;> simp [collapseBookLeft]
  · apply fiberAtEquiv collapseBookLeft _ (.inr (.inr c))
    rintro (_ | _ | _) <;> simp [collapseBookLeft]

/-- The literal grouped tensor and the array with a pair at the common site
are related in both directions by the local coordinate identifications. -/
theorem bookRaw_group_collapseLeft {K : Type*} [Field K] [Fintype B] [Fintype C] [Fintype U]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    ((bookRaw T).group collapseBookLeft).Equivalent (bookRaw (groupLeft T)) := by
  apply SiteTensor.Raw.reindex_equivalent (fun j => leftCollapseLeg (U := U) (X := X) (Y := Y) j)
  intro x
  rfl

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookCollapseRight.lean
section

/-! # The placement grouping the right-hand family at the common site -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation SiteTensor
open scoped Classical

variable {B C : Type}

/-- Move every index of the right-hand family to the common site. -/
def collapseBookRight : BookSite B C → BookSite B C
  | .inl _ => .inl ()
  | .inr (.inl b) => .inr (.inl b)
  | .inr (.inr _) => .inl ()

/-- The coordinates grouped at the center are the old center coordinate
and one coordinate from every right-hand site. -/
private def centerRightEquiv {U : Type} (X : B → Type) (Y : C → Type) :
    ((i : {i : BookSite B C // collapseBookRight i = .inl ()}) → bookLeg U X Y i.val) ≃
      (U × (∀ c, Y c)) where
  toFun x := (x ⟨.inl (), rfl⟩, fun c => x ⟨.inr (.inr c), rfl⟩)
  invFun p
    | ⟨.inl _, _⟩ => p.1
    | ⟨.inr (.inr c), _⟩ => p.2 c
  left_inv _ := by
    funext ⟨i, hi⟩
    obtain _ | (b | c) := i
    · rfl
    · contradiction
    · rfl
  right_inv _ := rfl

/-- A grouped placement and the explicit private tensor obtained by moving
the right-hand coordinates are mutually restrictive. -/
theorem bookRaw_group_collapseRight {K : Type*} {U : Type} [CommSemiring K] [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    ((bookRaw T).group collapseBookRight).Equivalent (bookRaw (groupRight T)) := by
  let e : ∀ j, ((bookRaw T).group collapseBookRight).Leg j ≃ (bookRaw (groupRight T)).Leg j
    | .inl _ => centerRightEquiv X Y
    | .inr (.inl b) => fiberAtEquiv collapseBookRight (bookLeg U X Y) (.inr (.inl b)) (by
        rintro (u | (b' | c)) h
        · contradiction
        · simpa [collapseBookRight] using h
        · contradiction)
    | .inr (.inr c) => fiberEmptyEquiv collapseBookRight (bookLeg U X Y) (.inr (.inr c)) (by
        rintro (u | (b | c')) h <;> simp [collapseBookRight] at h)
  exact Raw.reindex_equivalent e (fun _ => rfl)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/StretchSpectral.lean
section

/-! # The permutation-stretch estimate for spectral prices over a field

All prices here are scaled logarithms of normalized spectral points on the
same tensor semiring, including its auxiliary sites. The ordinary summands may
start in an arbitrary representative of the target restriction class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

namespace SiteTensor
open BookFactors PermutationStretch SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- Lemma `stretch` for any shared diagonal dimension `R > 0`, in an arbitrary
representative of the nonzero class of the diagonal times the private tensors. -/
theorem ClassOrdinarySum.stretch_in_format {a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ}
    (ha : IsSpectralPrice unit_le_nonzeroClass a) (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbc : (ofSupportedClassPrice b hb).MonoGroupedC) (hcb : (ofSupportedClassPrice c hc).MonoGroupedB)
    (hagB : ∀ P : PrivateData K B, b (P.left O C) = a (P.left O C))
    (hagC : ∀ Q : PrivateData K C, c (Q.right O B) = a (Q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    {R L : ℕ} (hR : 0 < R) (P : PrivateData K B) (Q : PrivateData K C) (Z : Fin L → _)
    {A : NonzeroProduct.{0} (BookSite B C ⊕ O) K}
    (hformat : ofRaw (Raw.withTrivial O (bookRaw (sharedTarget (R := Fin R) P.coeff Q.coeff))) = classOfProduct A)
    (hs : ClassOrdinarySum A L Z) :
    ∃ l, (lam • a + b + c) A ≤ (lam • a + b + c) (Z l) +
      ((lam + 1) * a ((privateDiagonal K B).left O C) + a ((privateDiagonal K C).right O B)) * Real.logb 2 L := by
  let ap := ofSupportedClassPrice a ha
  let bp := ofSupportedClassPrice b hb
  let cp := ofSupportedClassPrice c hc
  let S := sharedTarget (R := Fin R) P.coeff Q.coeff
  let H := lam • a + b + c
  have hB : bp.AgreesB ap := by
    intro U X _ _ T hn
    let p : PrivateData K B := ⟨U, X, inferInstance, inferInstance, T, hn⟩
    exact (ofSupportedClassPrice_agrees b hb _ (p.left O C) rfl).trans
      ((hagB p).trans (ofSupportedClassPrice_agrees a ha _ (p.left O C) rfl).symm)
  have hC : cp.AgreesC ap := by
    intro U Y _ _ T hn
    let q : PrivateData K C := ⟨U, Y, inferInstance, inferInstance, T, hn⟩
    exact (ofSupportedClassPrice_agrees c hc _ (q.right O B) rfl).trans
      ((hagC q).trans (ofSupportedClassPrice_agrees a ha _ (q.right O B) rfl).symm)
  have hdAll : ap.value (diagAll (K := K) B C (Fin 2)) = a (jointDiagonal K B C O) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  have hdB : ap.value (diagB (K := K) B C (Fin 2)) = a ((privateDiagonal K B).left O C) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  have hdC : ap.value (diagC (K := K) B C (Fin 2)) = a ((privateDiagonal K C).right O B) :=
    ofSupportedClassPrice_agrees a ha _ _ rfl
  apply hs.exists_selected_of_book_format S hformat H
    (fun {x y} hxy => add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ha.mono hxy) hlam) (hb.mono hxy)) (hc.mono hxy))
    (fun T => lam * ap.value T + (bp.value T + cp.value T))
  · intro T t ht
    change lam * (ofSupportedClassPrice a ha).value T +
      ((ofSupportedClassPrice b hb).value T + (ofSupportedClassPrice c hc).value T) = lam * a t + b t + c t
    rw [ofSupportedClassPrice_agrees a ha T t ht, ofSupportedClassPrice_agrees b hb T t ht,
      ofSupportedClassPrice_agrees c hc T t ht, add_assoc]
  · exact add_nonneg (mul_nonneg (by positivity) (ha.nonneg _)) (ha.nonneg _)
  · intro N hN T hT he
    have hh := permutationStretch_of_collapses hR hN hlam ap bp cp
      (ofSupportedClassPrice_binaryProductAdditive a ha) (ofSupportedClassPrice_binaryProductAdditive b hb)
      (ofSupportedClassPrice_binaryProductAdditive c hc) (ofSupportedClassPrice_ordinarySumBound_diagAll a ha)
      (ofSupportedClassPrice_ordinarySumBound_diagAll c hc) hbc hcb hB hC (hdAll.trans (hD.trans hdB.symm))
      P.coeff Q.coeff P.coeff_ne Q.coeff_ne T hT he
    obtain ⟨i, hi⟩ := hh
    exact ⟨i, by simpa only [hdAll, hD, hdC] using hi⟩

/-- Lemma `stretch`, on actual tensor classes, for a power of the binary joint
diagonal and two arbitrary nonzero private tensors. Collapse is expressed by
monotonicity under linear maps at the grouped site. -/
theorem ClassOrdinarySum.stretch {a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ}
    (ha : IsSpectralPrice unit_le_nonzeroClass a) (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbc : (ofSupportedClassPrice b hb).MonoGroupedC) (hcb : (ofSupportedClassPrice c hc).MonoGroupedB)
    (hagB : ∀ P : PrivateData K B, b (P.left O C) = a (P.left O C))
    (hagC : ∀ Q : PrivateData K C, c (Q.right O B) = a (Q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    {k L : ℕ} (P : PrivateData K B) (Q : PrivateData K C) (Z : Fin L → _)
    (hs : ClassOrdinarySum (k • jointDiagonal K B C O + P.left O C + Q.right O B) L Z) :
    let A := k • jointDiagonal K B C O + P.left O C + Q.right O B
    ∃ l, (lam • a + b + c) A ≤ (lam • a + b + c) (Z l) +
      ((lam + 1) * a ((privateDiagonal K B).left O C) + a ((privateDiagonal K C).right O B)) * Real.logb 2 L := by
  exact ClassOrdinarySum.stretch_in_format ha hb hc hlam hbc hcb hagB hagC hD
    (R := 2^k) (by positivity) P Q Z (congrArg classOfProduct (bookProduct_sharedTarget (O := O) k P Q)) hs

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/WireCollapse.lean
section

/-!
# Zero wire distances imply the two collapsed placement laws

The ambient site set contains the book and an arbitrary finite set of auxiliary
sites. The binary wires and all logarithmic prices are evaluated at that full
site set. Moving private legs uses the tensor transport inequalities and leaves
a scalar slot at every auxiliary site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Foundation SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- Every wire from the common site to a site of the right-hand family has zero price. -/
def WireCollapseC (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ) : Prop :=
  ∀ c : C, classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
    ![.inl (.inl ()), .inl (.inr (.inr c))])) = 0

/-- Every wire from the common site to a site of the left-hand family has zero price. -/
def WireCollapseB (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ) : Prop :=
  ∀ b : B, classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
    ![.inl (.inl ()), .inl (.inr (.inl b))])) = 0

/-- The zero-distance transport inequality on supported tensors, stated on
the original price of nonzero tensor classes. -/
private theorem supported_group_price {S : Type} [Fintype S] [Nonempty S]
    (g : NonzeroProduct.{0} (S ⊕ O) K →+ ℝ) (hg : IsSpectralPrice unit_le_nonzeroClass g)
    (T : Raw.{0} S K) (σ : S → S)
    (hwire : ∀ i, σ i ≠ i → classPrice g (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group
      ![.inl (σ i), .inl i])) = 0) :
    classPrice g (ofRaw (Raw.withTrivial O (T.group σ))) =
      classPrice g (ofRaw (Raw.withTrivial O T)) := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · simp
  · rw [← ofRaw_eq_iff.mpr (T.group_support_equivalent σ O),
      ← ofRaw_eq_iff.mpr (T.group_inl_equivalent O)]
    simp only [classPrice_scaled_log]
    apply rawLogPrice_eq_of_collapsed φ c hc.le T (fun i => Sum.inl (σ i)) Sum.inl
    intro i
    by_cases hi : σ i = i
    · rw [hi]
      exact rawWireDistance_self φ c hc.le _
    · simpa only [rawWireDistance, rawLogPrice, classPrice_scaled_log] using hwire i hi

private theorem supported_eq_of_equivalent {S : Type} [Fintype S] [Nonempty S]
    (g : NonzeroProduct.{0} (S ⊕ O) K →+ ℝ) {T U : Raw.{0} S K} (h : T.Equivalent U) :
    classPrice g (ofRaw (Raw.withTrivial O T)) = classPrice g (ofRaw (Raw.withTrivial O U)) :=
  congrArg (classPrice g) (congrArg (withTrivialHom O) (ofRaw_eq_iff.mpr h))

variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
  (hg : IsSpectralPrice unit_le_nonzeroClass g)

/-- Zero binary-wire price to each right-hand site allows arbitrary linear operations
after grouping the entire right-hand family at the center. -/
theorem wireCollapseC_monoGroupedC (h : WireCollapseC g) :
    (SitePriceEval.ofSupportedClassPrice g hg).MonoGroupedC := by
  apply (SitePriceEval.monoGroupedC_iff_groupingInvariant _).2
  intro U X Y _ _ _ T
  change classPrice g (ofRaw (Raw.withTrivial O (bookRaw (groupRight T)))) = _
  rw [← supported_eq_of_equivalent g (bookRaw_group_collapseRight T)]
  apply supported_group_price g hg
  rintro (u | (b | c)) hi
  · cases u
    exact (hi rfl).elim
  · exact (hi rfl).elim
  · exact h c

/-- Zero binary-wire price to each left-hand site gives the symmetric grouped law. -/
theorem wireCollapseB_monoGroupedB (h : WireCollapseB g) :
    (SitePriceEval.ofSupportedClassPrice g hg).MonoGroupedB := by
  apply (SitePriceEval.monoGroupedB_iff_groupingInvariant _).2
  intro U X Y _ _ _ T
  change classPrice g (ofRaw (Raw.withTrivial O (bookRaw (groupLeft T)))) = _
  rw [← supported_eq_of_equivalent g (bookRaw_group_collapseLeft T)]
  apply supported_group_price g hg
  rintro (u | (b | c)) hi
  · cases u
    exact (hi rfl).elim
  · exact h b
  · exact (hi rfl).elim

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GroupedDoubling.lean
section

/-! # Doubling after identifying the collapsed sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

open SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- Doubling over any field for placements at which grouped-site linear maps
preserve restriction monotonicity. The price bound applies on all sites,
including the auxiliary sites `O`. -/
theorem doubling_of_grouped_prices
    (a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
    (ha : IsSpectralPrice unit_le_nonzeroClass a)
    (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c)
    (hbc : (ofSupportedClassPrice b hb).MonoGroupedC)
    (hcb : (ofSupportedClassPrice c hc).MonoGroupedB)
    (hagB : ∀ p : PrivateData K B, b (p.left O C) = a (p.left O C))
    (hagC : ∀ q : PrivateData K C, c (q.right O B) = a (q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    (hpos : 0 < a ((privateDiagonal K B).left O C))
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧
      (∀ p : PrivateData K B, g (p.left O C) = (lam • a + b + c) (p.left O C)) ∧
      (∀ q : PrivateData K C, g (q.right O B) = (lam • a + b + c) (q.right O B)) ∧
      g (jointDiagonal K B C O) = (lam • a + b + c) (jointDiagonal K B C O) :=
  doubling_of_class_stretch (strictSpectralComparison _ _) a b c ha hb hc lam hlam hpos (hagB _)
    (fun _ p q Z hs => ClassOrdinarySum.stretch ha hb hc hlam hbc hcb hagB hagC hD p q Z hs)

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DoublingTheorem.lean
section

/-! # Doubling a spectral price over every field -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

/-- The manuscript's doubling theorem. The finite site set consists of a
common site, two nonempty private families, and arbitrary auxiliary sites.
The two collapse conditions are zero prices of the ordinary binary wires.

The selected spectral price satisfies a global upper bound on every nonzero
tensor, with equality on every tensor private to either family and on the
binary diagonal of the union. -/
theorem doubling {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
    [Nonempty B] [Nonempty C]
    (a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
    (ha : IsSpectralPrice unit_le_nonzeroClass a)
    (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c)
    (hbc : WireCollapseC b)
    (hagB : ∀ p : PrivateData K B, b (p.left O C) = a (p.left O C))
    (hcb : WireCollapseB c)
    (hagC : ∀ q : PrivateData K C, c (q.right O B) = a (q.right O B))
    (hD : a (jointDiagonal K B C O) = a ((privateDiagonal K B).left O C))
    (hpos : 0 < a ((privateDiagonal K B).left O C))
    (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧
      (∀ p : PrivateData K B, g (p.left O C) = (lam • a + b + c) (p.left O C)) ∧
      (∀ q : PrivateData K C, g (q.right O B) = (lam • a + b + c) (q.right O B)) ∧
      g (jointDiagonal K B C O) = (lam • a + b + c) (jointDiagonal K B C O) :=
  doubling_of_grouped_prices a b c ha hb hc (wireCollapseC_monoGroupedC b hb hbc)
    (wireCollapseB_monoGroupedB c hc hcb) hagB hagC hD hpos lam hlam

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookPlacement.lean
section

/-! # Doubling three lists of placements in a spectral space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- The raw private tensor with all ambient sites present. -/
abbrev PrivateData.leftRaw (O C : Type) [Fintype O] [Fintype C] (p : PrivateData K B) :=
  Raw.withTrivial O (bookRaw (placeB C p.coeff))

/-- The raw private tensor with all ambient sites present, for the second side. -/
abbrev PrivateData.rightRaw (O B : Type) [Fintype O] [Fintype B] (q : PrivateData K C) :=
  Raw.withTrivial O (bookRaw (placeC B q.coeff))

/-- A binary diagonal on the joint grid with scalar slots at `O`. -/
abbrev jointRaw (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :=
  Raw.withTrivial O (bookRaw (diagAll (K := K) B C (Fin 2)))

variable {X : Type*} [MetricSpace X] (H : SpectralPlacementPrices K X)

private theorem price_eq_if_moved_scalar {I : Type} [Fintype I] (T : Raw.{0} I K)
    {x y : I → X} (h : ∀ i, x i = y i ∨ Fintype.card (T.Leg i) = 1) :
    H.price T x = H.price T y := by
  have hcost (i : I) : dist (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i)) = 0 := by
    rcases h i with he | he <;> simp [he]
  exact dist_le_zero.mp (by simpa only [hcost, Finset.sum_const_zero] using H.transport T x y)

/-- Realize the three price placements in the cube argument. In the second
placement `y` the sites of `C` all coincide with the center, and in `z` the
sites of `B` do. Auxiliary sites are arbitrary. The bound is valid at every
raw tensor, including the zero tensor. -/
theorem doubling_of_placements [Nonempty B] [Nonempty C]
    (x y z : BookSite B C ⊕ O → X)
    (hyu : y (.inl (.inl ())) = x (.inl (.inl ())))
    (hzu : z (.inl (.inl ())) = x (.inl (.inl ())))
    (hyB : ∀ b : B, y (.inl (.inr (.inl b))) = x (.inl (.inr (.inl b))))
    (hzC : ∀ c : C, z (.inl (.inr (.inr c))) = x (.inl (.inr (.inr c))))
    (hyC : ∀ c : C, y (.inl (.inr (.inr c))) = y (.inl (.inl ())))
    (hzB : ∀ b : B, z (.inl (.inr (.inl b))) = z (.inl (.inl ())))
    (hD : H.price (jointRaw K B C O) x = H.price ((privateDiagonal K B).leftRaw O C) x)
    (hpos : 0 < H.price ((privateDiagonal K B).leftRaw O C) x) (lam : ℝ) (hlam : 0 ≤ lam) :
    let upper (T : Raw.{0} (BookSite B C ⊕ O) K) := lam * H.price T x + H.price T y + H.price T z
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ T, classPrice g (ofRaw T) ≤ upper T) ∧
      (∀ p : PrivateData K B, classPrice g (ofRaw (p.leftRaw O C)) = upper (p.leftRaw O C)) ∧
      (∀ q : PrivateData K C, classPrice g (ofRaw (q.rightRaw O B)) = upper (q.rightRaw O B)) ∧
      classPrice g (ofRaw (jointRaw K B C O)) = upper (jointRaw K B C O) := by
  obtain ⟨a, ha, hax⟩ := H.exists_spectralPrice_of_placement x
  obtain ⟨b, hb, hby⟩ := H.exists_spectralPrice_of_placement y
  obtain ⟨c, hc, hcz⟩ := H.exists_spectralPrice_of_placement z
  have leftEval (p : PrivateData K B) : classOfProduct (p.left O C) = ofRaw (p.leftRaw O C) := rfl
  have rightEval (p : PrivateData K C) : classOfProduct (p.right O B) = ofRaw (p.rightRaw O B) := rfl
  have jointEval : classOfProduct (jointDiagonal K B C O) = ofRaw (jointRaw K B C O) := rfl
  have hbc : WireCollapseC b := by
    intro j
    rw [← hby, ← H.group, H.wire]
    change dist (y (.inl (.inl ()))) (y (.inl (.inr (.inr j)))) = 0
    simp [hyC]
  have hcb : WireCollapseB c := by
    intro i
    rw [← hcz, ← H.group, H.wire]
    change dist (z (.inl (.inl ()))) (z (.inl (.inr (.inl i)))) = 0
    simp [hzB]
  have hBag (p : PrivateData K B) : b (p.left O C) = a (p.left O C) := by
    rw [← classPrice_eq b, ← classPrice_eq a, leftEval, ← hby, ← hax]
    apply price_eq_if_moved_scalar
    rintro ((u | (i | j)) | o)
    · cases u; exact Or.inl hyu
    · exact Or.inl (hyB i)
    · exact Or.inr Fintype.card_unit
    · exact Or.inr (Fintype.card_unique : Fintype.card PUnit = 1)
  have hCag (q : PrivateData K C) : c (q.right O B) = a (q.right O B) := by
    rw [← classPrice_eq c, ← classPrice_eq a, rightEval, ← hcz, ← hax]
    apply price_eq_if_moved_scalar
    rintro ((u | (i | j)) | o)
    · cases u; exact Or.inl hzu
    · exact Or.inr Fintype.card_unit
    · exact Or.inl (hzC j)
    · exact Or.inr (Fintype.card_unique : Fintype.card PUnit = 1)
  rw [hax, ← jointEval, classPrice_eq, hax, ← leftEval, classPrice_eq] at hD
  rw [hax, ← leftEval, classPrice_eq] at hpos
  obtain ⟨g, hg, hle, heqB, heqC, heqAll⟩ :=
    doubling a b c ha hb hc hbc hBag hcb hCag hD hpos lam hlam
  let upper (T : Raw.{0} (BookSite B C ⊕ O) K) := lam * H.price T x + H.price T y + H.price T z
  have hprice (T : Raw.{0} (BookSite B C ⊕ O) K) (t : NonzeroProduct _ K)
      (ht : classOfProduct t = ofRaw T) : (lam • a + b + c) t = upper T := by
    simp only [upper, hax, hby, hcz, ← ht, classPrice_eq]
    rfl
  refine ⟨g, hg, ?_, fun p => ?_, fun q => ?_, ?_⟩
  · intro T
    by_cases hzero : T.coeff = 0
    · rw [(ofRaw_eq_zero_iff T).mpr hzero]
      simp [classPrice, H.zero_tensor T hzero]
    · let t : NonzeroProduct _ K := Additive.ofMul ⟨ofRaw T, fun he => hzero ((ofRaw_eq_zero_iff T).mp he)⟩
      exact (classPrice_eq g t).le.trans ((hle t).trans_eq (hprice T t rfl))
  · exact (classPrice_eq g _).trans ((heqB p).trans (hprice _ _ (leftEval p)))
  · exact (classPrice_eq g _).trans ((heqC q).trans (hprice _ _ (rightEval q)))
  · exact (classPrice_eq g _).trans (heqAll.trans (hprice _ _ jointEval))

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI

end
