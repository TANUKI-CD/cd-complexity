-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ParseBatchBitSum
import OAI.Computability.BorderVNP.ParseBatchVerifierCountRanks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords
import OAI.Computability.BorderVNP.PackedGridRepeat
import Mathlib.Data.Sigma.Order
import Mathlib.Order.Interval.Finset.Fin
import OAI.Computability.BorderVNP.PackedCuts
import Mathlib.Order.Hom.Set

-- OAI/Computability/BorderVNP/ParseBatchBitCounts.lean
section

/-! # Identifying the sorted-key counts with the raw bit contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchCounts
open scoped Classical

variable {m g n r k : ℕ}

private theorem count_ofFn_sum {A : Type*} [DecidableEq A] {N : ℕ} (v : Fin N → A) (a : A) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- Flattening all the block and slot addresses gives precisely the multiplicity used
by the end-marker count. The sort key may use any injective numbering of the table labels. -/
theorem uses_eq_useCount (d : Fin n) (bs : Guess m g n r d)
    (records : Fin r × Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hbits : ∀ i j, bs i j = packBits (records (i,j)))
    (key : GrammarLabel (Fin m × Bool) (Fin g) n ↪ Fin k)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d bs t = useCount (key ∘ records) (key t) := by
  simp only [uses, useCount, Finset.card_filter, Fintype.sum_prod_type, count_ofFn_sum,
    hbits, packBits_injective.eq_iff, Function.comp_apply, key.injective.eq_iff]

end ParseBatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochMatching.lean
section

/-!
# Matching direction bins in a shortening epoch

In Lemma 6.1, page 19, the permutations of bin addresses preserve segment length.
At seed `b` we use the smallest width among the bins `A j b`. Integer pooling
divides each count by the number of directions, then groups the resulting pool
into blocks of the given width. The estimates here include both losses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {ι β : Type*} [Fintype ι] [Nonempty ι] [Fintype β]

/-- The smallest count among the directions of one seed bin. -/
noncomputable def leastCount {R : Type*} [LinearOrder R] (f : ι → R) : R :=
  (univ.image f).min' (univ_nonempty.image f)

private theorem leastCount_le {R : Type*} [LinearOrder R] (f : ι → R) (i : ι) :
    leastCount f ≤ f i :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ i))

private theorem leastCount_attained {R : Type*} [LinearOrder R] (f : ι → R) :
    ∃ i, f i = leastCount f := by
  classical
  obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem _ (univ_nonempty.image f))
  exact ⟨i, hi⟩

private theorem leastCount_comp {R S : Type*} [LinearOrder R] [LinearOrder S]
    (f : ι → R) {g : R → S} (hg : Monotone g) :
    leastCount (g ∘ f) = g (leastCount f) := by
  obtain ⟨i, hi⟩ := leastCount_attained f
  obtain ⟨j, hj⟩ := leastCount_attained (g ∘ f)
  apply le_antisymm
  · simpa [Function.comp_apply, hi] using leastCount_le (g ∘ f) i
  · rw [← hj]
    exact hg (leastCount_le f j)

private theorem leastCount_sub_le (x y : ι → ℝ) :
    leastCount x - leastCount y ≤ ∑ i, |x i - y i| := by
  obtain ⟨j, hj⟩ := leastCount_attained y
  calc
    leastCount x - leastCount y ≤ x j - y j := by rw [← hj]; gcongr; exact leastCount_le _ _
    _ ≤ |x j - y j| := le_abs_self _
    _ ≤ ∑ i, |x i - y i| := single_le_sum (fun i _ => abs_nonneg (x i - y i)) (mem_univ j)

/-- The matched length before rounding. Dividing every bin into pools cancels
the number of matched directions at each seed. -/
noncomputable def matchedLength (A : ι → Equiv.Perm β) (length x : β → ℝ) : ℝ :=
  ∑ b, length b * leastCount (fun j => x (A j b))

/-- Dividing the combined counts by the number of packs divides the matched length
by the same factor. -/
theorem matchedLength_div (A : ι → Equiv.Perm β) (length x : β → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    matchedLength A length (fun b => x b / K) = matchedLength A length x / K := by
  unfold matchedLength
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro b _
  rw [mul_div_assoc]
  congr 1
  exact leastCount_comp (fun j => x (A j b)) (g := fun r => r / K)
    (fun _ _ h => div_le_div_of_nonneg_right h hK)

/-- For invariant ideal counts the whole mean length is matched. -/
theorem matchedLength_invariant (A : ι → Equiv.Perm β) (length x : β → ℝ)
    (hx : ∀ j b, x (A j b) = x b) :
    matchedLength A length x = ∑ b, length b * x b := by
  apply sum_congr rfl
  intro b _
  obtain ⟨j, hj⟩ := leastCount_attained (fun j => x (A j b))
  rw [← hj, hx]

/-- The weighted Lipschitz estimate used to pass from ideal to actual motions. -/
theorem matchedLength_lipschitz (A : ι → Equiv.Perm β) (length x y : β → ℝ)
    (hpos : ∀ b, 0 ≤ length b) (hpres : ∀ j b, length (A j b) = length b) :
    |matchedLength A length x - matchedLength A length y| ≤
      Fintype.card ι * ∑ b, length b * |x b - y b| := by
  classical
  have hmin (b : β) :
      |leastCount (fun j => x (A j b)) - leastCount (fun j => y (A j b))| ≤
        ∑ j, |x (A j b) - y (A j b)| := by
    rw [abs_le]
    constructor
    · have h := leastCount_sub_le (fun j => y (A j b)) (fun j => x (A j b))
      simp_rw [abs_sub_comm (y _) (x _)] at h
      linarith
    · exact leastCount_sub_le _ _
  unfold matchedLength
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b, |length b * leastCount (fun j => x (A j b)) -
        length b * leastCount (fun j => y (A j b))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, length b * ∑ j, |x (A j b) - y (A j b)| := by
      apply sum_le_sum
      intro b _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hpos b)]
      exact mul_le_mul_of_nonneg_left (hmin b) (hpos b)
    _ = ∑ j, ∑ b, length (A j b) * |x (A j b) - y (A j b)| := by
      simp_rw [mul_sum, hpres]
      rw [sum_comm]
    _ = _ := by
      simp_rw [Equiv.sum_comp (A _) (fun b => length b * |x b - y b|)]
      simp

/-- A half-length lower bound for an actual mean near the invariant ideal mean. -/
theorem half_length_le_matchedLength (A : ι → Equiv.Perm β) (length actual ideal : β → ℝ)
    (hpos : ∀ b, 0 ≤ length b) (hpres : ∀ j b, length (A j b) = length b)
    (hinv : ∀ j b, ideal (A j b) = ideal b)
    (herr : Fintype.card ι * ∑ b, length b * |actual b - ideal b| ≤
      (∑ b, length b * ideal b) / 2) :
    (∑ b, length b * ideal b) / 2 ≤ matchedLength A length actual := by
  have h := matchedLength_lipschitz A length actual ideal hpos hpres
  rw [matchedLength_invariant A length ideal hinv, abs_le] at h
  linarith [h.1]

/-- Matched bits at a seed after forming the direction pools and rounding the
common pool down to a whole number of width-`m` blocks. -/
noncomputable def pooledBits (m : ℕ) (x : ι → ℕ) : ℕ :=
  Fintype.card ι * (m * (leastCount (fun j => x j / Fintype.card ι) / m))

/-- The exact loss from pooling and block rounding is a single remainder. -/
theorem pooledBits_add_mod (m : ℕ) (x : ι → ℕ) :
    pooledBits m x + leastCount x % (Fintype.card ι * m) = leastCount x := by
  let d := Fintype.card ι
  have hdiv : leastCount (fun j => x j / d) = leastCount x / d :=
    leastCount_comp x (g := fun n => n / d) (fun _ _ h => Nat.div_le_div_right h)
  change d * (m * (leastCount (fun j => x j / d) / m)) + _ = _
  rw [hdiv, Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_comm, Nat.div_add_mod']

/-- The total weighted loss is at most one `D * m` block per seed address. -/
theorem pooledLength_loss_le (A : ι → Equiv.Perm β) (length : β → ℝ)
    (counts : β → ℕ) {m : ℕ} (hm : 0 < m) (hpos : ∀ b, 0 ≤ length b) :
    matchedLength A length (fun b => counts b) -
        ∑ b, length b * pooledBits m (fun j => counts (A j b)) ≤
      ∑ b, length b * (Fintype.card ι * m : ℕ) := by
  unfold matchedLength
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hpos b)
  let x : ι → ℕ := fun j => counts (A j b)
  have hmin : leastCount (fun j => (x j : ℝ)) = ((leastCount x : ℕ) : ℝ) :=
    leastCount_comp x (g := fun n => (n : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  change leastCount (fun j => (x j : ℝ)) - (pooledBits m x : ℝ) ≤ _
  rw [hmin, sub_le_iff_le_add]
  have h := pooledBits_add_mod m x
  have hr := Nat.mod_lt (leastCount x) (Nat.mul_pos (Fintype.card_pos (α := ι)) hm)
  exact_mod_cast (show leastCount x ≤ Fintype.card ι * m + pooledBits m x by omega)

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedIntervalsPools.lean
section

/-!
# Consecutive pools and matched prefixes

There is one prefix and one remainder in each pool. The final tail receives
a separate label. Membership is specified by half-open integer intervals,
including when some intervals have zero width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open scoped Classical

variable {D : ℕ}

/-- Prefix and residue labels in the direction pools, with a final unpooled tail. -/
abbrev Band (D : ℕ) := Option (Fin D × Bool)

private def start (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) :=
  z.1.val * p + if z.2 then 0 else take z.1

private def stop (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) :=
  z.1.val * p + if z.2 then take z.1 else p

private def inside (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) (k : ℕ) : Prop :=
  start p take z ≤ k ∧ k < stop p take z

/-- Label the global ordinal by its pool and whether it lies in that pool's matched prefix. -/
noncomputable def poolLabel (p : ℕ) (take : Fin D → ℕ) (k : ℕ) : Band D :=
  if h : ∃ z, inside p take z k then some h.choose else none

private theorem bounds {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) {z : Fin D × Bool}
    {k : ℕ} (hz : inside p take z k) : z.1.val * p ≤ k ∧ k < (z.1.val + 1) * p := by
  rcases z with ⟨i,b⟩
  cases b <;> simp [inside, start, stop, Nat.add_mul] at hz ⊢ <;> grind

private theorem unique {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) {z y : Fin D × Bool}
    {k : ℕ} (hz : inside p take z k) (hy : inside p take y k) : z = y := by
  have ha := bounds h hz
  have hb := bounds h hy
  have hj : z.1 = y.1 := by
    apply Fin.ext
    rcases lt_trichotomy z.1.val y.1.val with hlt | he | hlt
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right p (Nat.succ_le_of_lt hlt)).trans hb.1)) ha.2)
    · exact he
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right p (Nat.succ_le_of_lt hlt)).trans ha.1)) hb.2)
  rcases z with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  change i = j at hj
  subst j
  cases b <;> cases c <;> simp_all [inside, start, stop] <;> omega

private theorem label_iff {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (z : Fin D × Bool)
    (k : ℕ) : poolLabel p take k = some z ↔ inside p take z k := by
  unfold poolLabel
  split
  next he =>
    simp only [Option.some.injEq]
    constructor
    · intro hz; rw [← hz]; exact he.choose_spec
    · exact fun hz => unique h he.choose_spec hz
  next he =>
    exact iff_of_false (by simp) (fun hz => he ⟨z,hz⟩)

/-- The prefix of direction `i` consists of precisely its first `take i` pooled bits. -/
theorem poolLabel_prefix {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (i : Fin D)
    (k : ℕ) : poolLabel p take k = some (i,true) ↔ i.val * p ≤ k ∧ k < i.val * p + take i := by
  simpa [inside, start, stop] using label_iff h (i,true) k

/-- Every part of a pool after its matched prefix belongs to its residual band. -/
theorem poolLabel_residual {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (i : Fin D)
    (k : ℕ) : poolLabel p take k = some (i,false) ↔ i.val * p + take i ≤ k ∧
      k < (i.val + 1) * p := by
  simpa [inside, start, stop, Nat.add_mul] using label_iff h (i,false) k

/-- The tail begins just after the last direction pool. -/
theorem poolLabel_tail {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (k : ℕ) :
    poolLabel p take k = none ↔ D * p ≤ k := by
  constructor
  · intro hnone
    by_contra! hlt
    have hp : 0 < p := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hlt
    let i : Fin D := ⟨k / p, (Nat.div_lt_iff_lt_mul hp).mpr hlt⟩
    have hlo : i.val * p ≤ k := Nat.div_mul_le_self k p
    have hhi : k < (i.val + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    by_cases hm : k < i.val * p + take i
    · have := (poolLabel_prefix h i k).mpr ⟨hlo,hm⟩
      simp_all
    · have := (poolLabel_residual h i k).mpr ⟨Nat.le_of_not_gt hm,hhi⟩
      simp_all
  · intro hk
    unfold poolLabel
    rw [dite_eq_right]
    rintro ⟨z,hz⟩
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right p z.1.isLt).trans hk)) (bounds h hz).2

/-- A prefix's ordinal starts at zero and covers its common width exactly once. -/
noncomputable def prefixOrder {p n : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p)
    (hn : D * p ≤ n) (i : Fin D) :
    {k : Fin n // poolLabel p take k.val = some (i,true)} ≃ Fin (take i) where
  toFun k := ⟨k.val.val - i.val * p, by
    have := (poolLabel_prefix h i k.val.val).mp k.property
    omega⟩
  invFun u := ⟨⟨i.val * p + u.val, by
    have he := (Nat.mul_le_mul_right p i.isLt).trans hn
    rw [Nat.succ_mul] at he
    exact (Nat.add_lt_add_left (u.isLt.trans_le (h i)) _).trans_le he⟩, (poolLabel_prefix h i _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt _⟩⟩
  left_inv k := by
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((poolLabel_prefix h i _).mp k.property).1
  right_inv u := by apply Fin.ext; exact Nat.add_sub_cancel_left _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochMixingError.lean
section

/-!
# From finite-motion errors on individual segments to matched mean length

The finite motion table approximates the ideal bin law separately for each
original segment. A bin retains that segment's length. Hence the weighted
total variation of the count vector is bounded by the sum of the individual
variation errors times their respective widths and lengths. No independence
among segments within a pack is used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {W B J : Type*} [Fintype W] [Fintype B] [Fintype J] [Nonempty J]

/-- Expected bin counts for a finite set of weighted segments. -/
noncomputable def binCounts (width : W → ℝ) (law : W → B → ℝ) (b : B) : ℝ :=
  ∑ w, width w * law w b

/-- The weighted variation of the whole-pack means is at most the sum of
the single-segment variations. -/
theorem binCounts_variation (width wireLength : W → ℝ) (binLength : B → ℝ)
    (p q : W → B → ℝ) {δ : ℝ} (hw : ∀ w, 0 ≤ width w) (hl : ∀ w, 0 ≤ wireLength w)
    (hb : ∀ b, 0 ≤ binLength b)
    (hsupp : ∀ w b, p w b ≠ q w b → binLength b = wireLength w)
    (hclose : ∀ w, ∑ b, |p w b - q w b| ≤ δ) :
    ∑ b, binLength b * |binCounts width p b - binCounts width q b| ≤
      δ * ∑ w, width w * wireLength w := by
  have hbin (b : B) : |binCounts width p b - binCounts width q b| ≤
      ∑ w, width w * |p w b - q w b| := by
    simp only [binCounts, ← sum_sub_distrib, ← mul_sub]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun w _ => by
      rw [abs_mul, abs_of_nonneg (hw w)]))
  calc
    _ ≤ ∑ b, binLength b * ∑ w, width w * |p w b - q w b| :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbin b) (hb b)
    _ = ∑ w, width w * wireLength w * ∑ b, |p w b - q w b| := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro b _
      by_cases he : p w b = q w b
      · simp [he]
      · rw [hsupp w b he]; ring
    _ ≤ ∑ w, width w * wireLength w * δ := sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hclose w) (mul_nonneg (hw w) (hl w))
    _ = _ := by rw [← sum_mul, mul_comm]

/-- Full weighted mean length is preserved when the law for each segment
is supported on bins of its own length. -/
theorem binCounts_length (width wireLength : W → ℝ) (binLength : B → ℝ)
    (q : W → B → ℝ) (hprob : ∀ w, ∑ b, q w b = 1)
    (hsupp : ∀ w b, q w b ≠ 0 → binLength b = wireLength w) :
    ∑ b, binLength b * binCounts width q b = ∑ w, width w * wireLength w := by
  simp_rw [binCounts, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  calc
    _ = ∑ b, (width w * wireLength w) * q w b := by
      apply sum_congr rfl
      intro b _
      by_cases h : q w b = 0
      · simp [h]
      · rw [hsupp w b h]; ring
    _ = _ := by rw [← mul_sum, hprob, mul_one]

/-- If every finite motion law approximates the invariant ideal law to
variation at most `1/(2D)`, at least half the full mean bit length is matched. -/
theorem half_mean_length_of_wire_mixing (A : J → Equiv.Perm B)
    (width wireLength : W → ℝ) (binLength : B → ℝ) (p q : W → B → ℝ)
    (hw : ∀ w, 0 ≤ width w) (hl : ∀ w, 0 ≤ wireLength w) (hb : ∀ b, 0 ≤ binLength b)
    (hlen : ∀ j b, binLength (A j b) = binLength b) (hprob : ∀ w, ∑ b, q w b = 1)
    (hp : ∀ w b, p w b ≠ 0 → binLength b = wireLength w)
    (hq : ∀ w b, q w b ≠ 0 → binLength b = wireLength w)
    (hinv : ∀ w j b, q w (A j b) = q w b)
    (hclose : ∀ w, ∑ b, |p w b - q w b| ≤ 1 / (2 * Fintype.card J)) :
    (∑ w, width w * wireLength w) / 2 ≤ matchedLength A binLength (binCounts width p) := by
  rw [← binCounts_length width wireLength binLength q hprob hq]
  apply half_length_le_matchedLength A binLength _ (binCounts width q) hb hlen
  · intro j b
    simp [binCounts, hinv]
  · have hsupport (w : W) (b : B) (hne : p w b ≠ q w b) : binLength b = wireLength w := by
      by_cases he : p w b = 0
      · exact hq w b (fun h => hne (he.trans h.symm))
      · exact hp w b he
    have hvar := binCounts_variation width wireLength binLength p q hw hl hb hsupport hclose
    have hmul := mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    rw [binCounts_length width wireLength binLength q hprob hq]
    apply hmul.trans_eq
    have hD : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedIntervals.lean
section

/-!
# Allocating the actual intervals at every seed

Within each bin the charged bits are numbered in lexicographic cable-name
and bit-ordinal order. Direction `i` uses pool `i` of the permuted bin, with
one common, whole-block prefix at every direction. An uncharged cable uses
only its tail.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The charged bits in a bin, tagged by their public old cable name. -/
abbrev BinBits (a : A) := Σ e : {c : N.Edge // bin c = some a}, Fin (N.width e.val)

/-- Integral bin population before any pool cuts. -/
noncomputable def count (a : A) := Fintype.card (BinBits N bin a)

/-- The population counts all and only the widths of the bin's old cables. -/
theorem count_eq_sum (a : A) : count N bin a = ∑ e, if bin e = some a then N.width e else 0 := by
  unfold count BinBits
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun e => bin e = some a) _ (fun e => by simp) N.width]

private noncomputable abbrev cableOrder : LinearOrder N.Edge :=
  LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective

attribute [local instance] cableOrder

/-- Enumerate all the bin's bits, with each cable consecutive and its bits increasing. -/
noncomputable def rank (a : A) : BinBits N bin a ≃ Fin (count N bin a) :=
  (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.toEquiv

/-- The bin numbering is increasing on every old cable. -/
theorem rank_mono (a : A) (e : {c : N.Edge // bin c = some a}) :
    Monotone fun k : Fin (N.width e.val) => (rank N bin a ⟨e,k⟩).val := by
  intro k l h
  apply (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.monotone
  exact Sigma.Lex.right _ _ h

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Number of whole width-`m` blocks available on every direction of a seed. -/
noncomputable def blocks (a : A) : ℕ :=
  Epoch.leastCount (fun i : Fin D => count N bin (perm i a) / D) / m

/-- Actual width selected by the seed in each of its bins. -/
noncomputable def common (a : A) : ℕ := blocks N bin perm m a * m

/-- Total matched width is precisely the pooled-bit count used in (6.3). -/
theorem pooledBits_eq (a : A) :
    Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) = D * common N bin perm m a := by
  simp [Epoch.pooledBits, common, blocks, Nat.mul_comm]

/-- Width per direction, expressed as pooled bits divided by the dimension. -/
theorem common_eq_pooled_div (a : A) :
    common N bin perm m a = Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) / D := by
  rw [pooledBits_eq, Nat.mul_div_cancel_left _ (NeZero.pos D)]

/-- Length of the prefix selected in pool `i` of actual bin `c`. -/
noncomputable def take (c : A) (i : Fin D) : ℕ := common N bin perm m ((perm i).symm c)

/-- Every matched prefix fits inside its own direction pool. -/
theorem take_le (c : A) (i : Fin D) : take N bin perm m c i ≤ count N bin c / D := by
  let a := (perm i).symm c
  let f := fun j : Fin D => count N bin (perm j a) / D
  have hmin : Epoch.leastCount f ≤ f i :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  exact (Nat.div_mul_le_self (Epoch.leastCount f) m).trans (by simpa [f, a] using hmin)

/-- Physical band containing one bit of one old cable. -/
noncomputable def label (e : N.Edge) (k : Fin (N.width e)) : Band D :=
  match h : bin e with
  | none => none
  | some c => poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨⟨e,h⟩, k⟩).val

/-- On a charged cable the bit's pool is read from its sorted bin ordinal. -/
theorem label_at {c : A} (e : {e : N.Edge // bin e = some c}) (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨e,k⟩).val := by
  unfold label
  split
  · rename_i he
    cases he.symm.trans e.property
  · rename_i b he
    obtain rfl := Option.some.inj (he.symm.trans e.property)
    rfl

private theorem label_none (e : N.Edge) (h : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i b he
    cases he.symm.trans h

/-- The split layout has a matched and residual band per direction and one tail per cable. -/
noncomputable abbrev layout := N.bands (label N bin perm m)

/-- The number of pieces per old cable is bounded independently of its bit width. -/
theorem card_layout : Fintype.card (layout N bin perm m).Edge = Fintype.card N.Edge * (2 * D + 1) := by
  change Fintype.card (N.Edge × Band D) = _
  simp [Band, Nat.mul_comm]

/-- Each old cable has exactly one available piece name per band, including empty pieces. -/
theorem pieces_per_cable (e : N.Edge) :
    Fintype.card {c : (layout N bin perm m).Edge // c.1 = e} = 2 * D + 1 := by
  let E : {c : (layout N bin perm m).Edge // c.1 = e} ≃ Band D := {
    toFun c := c.val.2
    invFun b := ⟨(e,b), rfl⟩
    left_inv c := by
      rcases c with ⟨⟨u,b⟩,h⟩
      change u = e at h
      subst u
      rfl
    right_inv _ := rfl }
  simpa [Band, Nat.mul_comm] using Fintype.card_congr E

/-- At either endpoint every band is a single contiguous interval of old bit ordinals. -/
theorem label_convex (e : N.Edge) {k l t : Fin (N.width e)} (hkl : k ≤ l) (hlt : l ≤ t)
    {band : Band D} (hk : label N bin perm m e k = band) (ht : label N bin perm m e t = band) :
    label N bin perm m e l = band := by
  cases h : bin e with
  | none => exact (label_none N bin perm m e h l).trans ((label_none N bin perm m e h k).symm.trans hk)
  | some c =>
    let e' : {e : N.Edge // bin e = some c} := ⟨e,h⟩
    rw [label_at N bin perm m e' k] at hk
    rw [label_at N bin perm m e' t] at ht
    rw [label_at N bin perm m e' l]
    have h₁ := rank_mono N bin c e' hkl
    have h₂ := rank_mono N bin c e' hlt
    cases band with
    | none => rw [poolLabel_tail (take_le N bin perm m c)] at hk ⊢; exact hk.trans h₁
    | some z =>
      rcases z with ⟨i,b⟩
      cases b
      · rw [poolLabel_residual (take_le N bin perm m c)] at hk ht ⊢
        exact ⟨hk.1.trans h₁, h₂.trans_lt ht.2⟩
      · rw [poolLabel_prefix (take_le N bin perm m c)] at hk ht ⊢
        exact ⟨hk.1.trans h₁, h₂.trans_lt ht.2⟩

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedDescriptorRanks.lean
section

/-!
# Computing a bin ordinal from public cable names and widths

The order is exactly the allocator's lexicographic order. A segmented prefix
sum over the cable descriptors therefore supplies the ordinal of every bit
of a cable, without enumerating its bit positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- Public finite name used in the allocator's cable sort. -/
noncomputable def cableName (e : N.Edge) : ℕ := (Fintype.equivFin N.Edge e).val

/-- Prefix sum of all earlier cable widths in the same bin. -/
noncomputable def cableOffset (a : A) (e : N.Edge) : ℕ :=
  ∑ c : {c : N.Edge // bin c = some a},
    if cableName N c.val < cableName N e then N.width c.val else 0

private theorem count_below {n : ℕ} (k : Fin n) : (∑ i : Fin n, if i < k then 1 else 0) = k.val := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun i => i < k) = Finset.Iio k := by ext; simp
  rw [h]
  simp [Fin.card_Iio]

private theorem rank_lt_iff (a : A) (u v : BinBits N bin a) :
    rank N bin a u < rank N bin a v ↔ cableName N u.1.val < cableName N v.1.val ∨
      ∃ h : u.1 = v.1, h ▸ u.2 < v.2 := by
  let : LinearOrder N.Edge := LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective
  let iso := (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm
  exact iso.lt_iff_lt.trans Sigma.Lex.lt_def

/-- The sorted global ordinal equals the segmented prefix sum plus the original local ordinal. -/
theorem rank_eq_offset (a : A) (e : {e : N.Edge // bin e = some a}) (k : Fin (N.width e.val)) :
    (rank N bin a ⟨e,k⟩).val = cableOffset N bin a e.val + k.val := by
  let r := rank N bin a
  let x : BinBits N bin a := ⟨e,k⟩
  rw [← count_below (r x), ← r.sum_comp (fun i => if i < r x then 1 else 0), Fintype.sum_sigma]
  have hf (c : {c : N.Edge // bin c = some a}) :
      (∑ t : Fin (N.width c.val), if r ⟨c,t⟩ < r x then 1 else 0) =
        (if cableName N c.val < cableName N e.val then N.width c.val else 0) +
          (if c = e then k.val else 0) := by
    by_cases he : c = e
    · subst c
      simp only [lt_irrefl, ite_false, ite_true, zero_add]
      have h (t : Fin (N.width e.val)) : r ⟨e,t⟩ < r x ↔ t < k := by
        rw [rank_lt_iff]
        simp [x]
      simp_rw [h]
      exact count_below k
    · have h (t : Fin (N.width c.val)) :
          r ⟨c,t⟩ < r x ↔ cableName N c.val < cableName N e.val := by
        rw [rank_lt_iff]
        simp [x, he]
      simp_rw [h]
      by_cases hl : cableName N c.val < cableName N e.val <;> simp [hl, he]
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp [cableOffset]

/-- Equivalent formula on the complete descriptor list, masking other bins. -/
theorem cableOffset_eq_sum (a : A) (e : N.Edge) :
    cableOffset N bin a e = ∑ c, if bin c = some a ∧ cableName N c < cableName N e
      then N.width c else 0 := by
  unfold cableOffset
  rw [← Finset.sum_subtype (p := fun c => bin c = some a) (Finset.univ.filter (fun c => bin c = some a)) (fun c => by simp)
    (fun c => if cableName N c < cableName N e then N.width c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> grind

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNames.lean
section

/-! # Stable public cable numbers under adaptive replacement

The order used by the formal interval allocator is the one induced by `Fintype.equivFin`.
After each dynamic epoch we may choose any injective public row numbers, padding unoccupied rows
by zero-width loops. The construction below presents the same tensor with the requested *actual*
allocator order. No runtime lookup of a permutation depending on the chosen profile is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening.SeedIntervals Epoch
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

private noncomputable def namePerm (M : ℕ) : Fin M ≃ Fin M :=
  (Fintype.equivFin (Fin M)).trans (finCongr (Fintype.card_fin M))

/-- Translate a public row number to the edge of the padded layout carrying that name. -/
noncomputable def rowSlot {M : ℕ} (r : Fin M) : Fin M := (namePerm M).symm r

/-- Physical edge in the padded layout whose allocator name is the assigned public row. -/
noncomputable def slot (e : N.Edge) : Fin M := rowSlot (rows e)

/-- Reindexing by a bijective row map uses every actual slot exactly once. -/
noncomputable def slotEquiv (number : N.Edge ≃ Fin M) : N.Edge ≃ Fin M :=
  number.trans (namePerm M).symm

/-- The bijective presentation uses the same slot convention as the padded presentation. -/
theorem slotEquiv_apply (number : N.Edge ≃ Fin M) (e : N.Edge) :
    slotEquiv N number e = slot N number.toEmbedding e := rfl

private noncomputable def decode (i : Fin M) : Option N.Edge :=
  if h : ∃ e, slot N rows e = i then some h.choose else none

private theorem decode_slot (e : N.Edge) : decode N rows (slot N rows e) = some e := by
  unfold decode
  rw [dite_eq_left ⟨e,rfl⟩]
  congr 1
  exact rows.injective ((namePerm M).symm.injective (Exists.choose_spec (show ∃ i, slot N rows i = slot N rows e from ⟨e,rfl⟩)))

private theorem slot_decode {i : Fin M} {e : N.Edge} (h : decode N rows i = some e) :
    slot N rows e = i := by
  unfold decode at h
  split at h
  · rename_i he
    have hx := Option.some.inj h
    exact hx ▸ he.choose_spec
  · contradiction

/-- A public array with one row per candidate cable. Unoccupied rows are harmless loops of
width zero, placed at the caller's own reserved site for that row. -/
noncomputable abbrev layout : Network D P bits where
  Site := N.Site
  Edge := Fin M
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src i := ((decode N rows i).map N.src).getD (dummy i)
  dst i := ((decode N rows i).map N.dst).getD (dummy i)
  width i := ((decode N rows i).map N.width).getD 0
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- The interval allocator reads exactly the assigned public name. -/
theorem cableName_slot (e : N.Edge) : cableName (layout N rows dummy) (slot N rows e) = (rows e).val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply _)

/-- The allocator name also agrees with the requested row at unoccupied positions. -/
theorem cableName_rowSlot (r : Fin M) : cableName (layout N rows dummy) (rowSlot r) = r.val :=
  congrArg Fin.val ((namePerm M).apply_symm_apply r)

/-- An occupied public row retains the original cable width. -/
theorem width_slot (e : N.Edge) :
    (layout N rows dummy).width (slot N rows e) = N.width e := by simp [decode_slot]

/-- An occupied public row retains the original source site. -/
theorem src_slot (e : N.Edge) :
    (layout N rows dummy).src (slot N rows e) = N.src e := by simp [layout,decode_slot]

/-- An occupied public row retains the original destination site. -/
theorem dst_slot (e : N.Edge) :
    (layout N rows dummy).dst (slot N rows e) = N.dst e := by simp [layout,decode_slot]

/-- An unused public row has both endpoints at its reserved site and has width zero. -/
theorem unused_row (r : Fin M) (hr : r ∉ Set.range rows) :
    let i := rowSlot r
    (layout N rows dummy).src i = dummy i ∧ (layout N rows dummy).dst i = dummy i ∧
      (layout N rows dummy).width i = 0 := by
  have hn : ¬ ∃ e, slot N rows e = rowSlot r :=
    fun ⟨e,he⟩ => hr ⟨e, (namePerm M).symm.injective he⟩
  simp [layout,decode,hn]

/-- The original local tensors read only occupied row slots, at their own endpoints. -/
noncomputable def tables {R : Type*} (T : N.Tables R) : (layout N rows dummy).Tables R :=
  fun v a x => T v (fun e j => a ⟨slot N rows e.val, e.property.imp
    (fun h => (src_slot N rows dummy e.val).trans h) (fun h => (dst_slot N rows dummy e.val).trans h)⟩
    (Fin.cast (width_slot N rows dummy e.val).symm j)) x

private theorem same_bit {E : Type*} (width : E → ℕ) (a : ∀ e, Fin (width e) → Bool)
    {e e' : E} (he : e = e') (i : Fin (width e)) (j : Fin (width e')) (hi : i.val = j.val) :
    a e i = a e' j := by subst e'; exact congrArg (a e) (Fin.ext hi)

/-- Assigning all words on the public grid is equivalent to assigning the real wires. -/
noncomputable def assignmentEquiv : (layout N rows dummy).Assignment ≃ N.Assignment where
  toFun a e j := a (slot N rows e) (Fin.cast (width_slot N rows dummy e).symm j)
  invFun a i j := if h : ∃ e, slot N rows e = i then
      a h.choose ⟨j.val, by
        exact j.isLt.trans_eq ((congrArg (layout N rows dummy).width h.choose_spec).symm.trans (width_slot N rows dummy h.choose))⟩
    else false
  left_inv a := by
    funext i j
    by_cases h : ∃ e, slot N rows e = i
    · dsimp only
      rw [dite_eq_left h]
      exact same_bit (layout N rows dummy).width a h.choose_spec _ _ rfl
    · have hd : decode N rows i = none := by simp [decode,h]
      have : (layout N rows dummy).width i = 0 := by simp [hd]
      exact False.elim (Nat.not_lt_zero j.val (this ▸ j.isLt))
  right_inv a := by
    funext e j
    have h : ∃ i, slot N rows i = slot N rows e := ⟨e,rfl⟩
    dsimp only
    rw [dite_eq_left h]
    have hc : h.choose = e := rows.injective ((namePerm M).symm.injective h.choose_spec)
    exact same_bit N.width a hc _ _ rfl

set_option maxHeartbeats 1000000 in
/-- Re-presenting a pack in stable row order leaves its full tensor unchanged. -/
theorem value_layout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (layout N rows dummy).value (tables N rows dummy T) x = N.value T x := by
  let _ : DecidableEq (layout N rows dummy).Edge := Classical.decEq _
  unfold Network.value
  refine @Fintype.sum_equiv (layout N rows dummy).Assignment N.Assignment R _ _ _
    (assignmentEquiv N rows dummy) (fun a => ∏ v, (layout N rows dummy).read (tables N rows dummy T) a x v)
    (fun a => ∏ v, N.read T a x v) ?_
  exact fun _ => rfl

/-- The lengths and concentration estimates can ignore unused rows; they have zero width. -/
theorem sum_rows {R : Type*} [AddCommMonoid R] (f : N.Edge → R) :
    (∑ i : Fin M, ((decode N rows i).map f).getD 0) = ∑ e, f e := by
  classical
  have per (i : Fin M) :
      ((decode N rows i).map f).getD 0 = ∑ e : N.Edge, if slot N rows e = i then f e else 0 := by
    cases h : decode N rows i with
    | none =>
      have hn : ∀ e, slot N rows e ≠ i := by intro e he; subst i; rw [decode_slot] at h; contradiction
      simp [hn]
    | some e =>
      have hs := slot_decode N rows h
      subst i
      have hinj : Function.Injective (slot N rows) := (namePerm M).symm.injective.comp rows.injective
      simp [hinj.eq_iff]
  simp_rw [per]
  rw [Finset.sum_comm]
  simp

/-- The charged bit length is identical on the padded public presentation. -/
theorem chargedLength_layout {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    chargedLength (layout N rows dummy) place (fun i => ((decode N rows i).map charged).getD false) =
      chargedLength N place charged := by
  let f := fun e : N.Edge => if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  apply Eq.trans _ (sum_rows N rows f)
  apply Finset.sum_congr rfl
  intro i _
  cases h : decode N rows i <;> simp [h,f]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedIntervalsBundles.lean
section

/-!
# The common matched ordinals and actual seed bundles

A matched physical cable is exactly one prefix of an old cable in the seed's
permuted bin. Concatenate the pieces by their old cable names. At both
terminals the resulting word uses the same ordinal in the same pool prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Direction field in a physical band name, used only on selected prefixes. -/
def direction (b : Band D) : Fin D := b.elim 0 Prod.fst

/-- Select exactly the matched prefixes in the seed's `D` permuted bins. -/
noncomputable def partition : AddressPartition (layout N bin perm m) A where
  part a := Finset.univ.filter fun c =>
    c.2 = some (direction c.2, true) ∧ bin c.1 = some (perm (direction c.2) a)
  unique := by
    intro a b c h₁ h₂
    have h := (Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2
    exact (perm (direction c.2)).injective (Option.some.inj h)

/-- Every selected old cable belongs to the correct permuted bin. -/
theorem bin_selected {a : A} (e : ↥((partition N bin perm m).part a)) :
    bin e.val.1 = some (perm (direction e.val.2) a) := (Finset.mem_filter.mp e.property).2.2

private abbrev AxisEdges (a : A) (d : Fin D) :=
  {e : ↥((partition N bin perm m).part a) // direction e.val.2 = d}

private noncomputable def selectedEquiv (a : A) (d : Fin D) :
    {e : N.Edge // bin e = some (perm d a)} ≃ AxisEdges N bin perm m a d where
  toFun e := ⟨⟨(e.val, some (d,true)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, e.property⟩⟩, rfl⟩
  invFun e := ⟨e.val.val.1, (bin_selected N bin perm m e.val).trans (by rw [e.property])⟩
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change (e.val.val.1, some (d,true)) = e.val.val
    refine Prod.ext (by rfl) ?_
    have h := (Finset.mem_filter.mp e.val.property).2.1
    rw [e.property] at h
    exact h.symm

private noncomputable def oldPrefix (a : A) (d : Fin D) :
    (Σ e : {c : N.Edge // bin c = some (perm d a)},
      N.BandBits (label N bin perm m) e.val (some (d,true))) ≃
    {t : BinBits N bin (perm d a) // label N bin perm m t.1.val t.2 = some (d,true)} where
  toFun t := ⟨⟨t.1,t.2.val⟩,t.2.property⟩
  invFun t := ⟨t.val.1,⟨t.val.2,t.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def orderedPrefix (a : A) (d : Fin D) :
    (Σ e : {e : N.Edge // bin e = some (perm d a)},
      Fin ((layout N bin perm m).width (e.val, some (d,true)))) ≃ Fin (blocks N bin perm m a * m) := by
  let c := perm d a
  let toBits := Equiv.sigmaCongrRight fun (e : {c' : N.Edge // bin c' = some c}) =>
    (N.bandOrder (label N bin perm m) e.val (some (d,true))).toEquiv
  let toRank := (rank N bin c).subtypeEquiv (p := fun t =>
      label N bin perm m t.1.val t.2 = some (d,true))
    (q := fun k => poolLabel (count N bin c / D) (take N bin perm m c) k.val = some (d,true))
    fun t => by rw [label_at N bin perm m t.1 t.2]
  let toPrefix := prefixOrder (take_le N bin perm m c)
    (Nat.mul_div_le (count N bin c) D) d
  exact toBits.trans ((oldPrefix N bin perm m a d).trans (toRank.trans
    (toPrefix.trans (finCongr (by simp [take, c, common])))))

/-- The matched prefix of an actual old cable, regarded as a selected interval in this direction. -/
noncomputable def prefixEdge (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)}) :
    {z : ↥((partition N bin perm m).part a) // direction z.val.2 = d} :=
  selectedEquiv N bin perm m a d e

/-- One seed's bundle, with the common integer prefix ordinal used at both ends. -/
noncomputable def bundle (positive : N.Edge → Bool) (a : A) :
    Bundle (layout N bin perm m) ((partition N bin perm m).part a) (blocks N bin perm m a * m) where
  axis e := direction e.val.2
  positive e := positive e.val.1
  order d :=
    let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
    (Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)).symm.trans
      (orderedPrefix N bin perm m a d)

/-- At a matched prefix the joint terminal reads the old sorted bit ordinal minus the pool start. -/
theorem bundle_order_rank (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)})
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val =
      (rank N bin (perm d a) ⟨e, (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val⟩).val -
        d.val * (count N bin (perm d a) / D) := by
  let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
  let push := Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)
  change (orderedPrefix N bin perm m a d (push.symm (push ⟨e,k⟩))).val = _
  rw [push.symm_apply_apply]
  unfold orderedPrefix
  rfl

/-- Charged length selected by all seeds equals the sum of their matched bit counts times lengths. -/
theorem selectedLength_eq [Fintype A] {H : Type*} [PseudoMetricSpace H]
    (place : N.Site → H) (length : A → ℝ)
    (hℓ : ∀ e c, bin e = some c → dist (place (N.src e)) (place (N.dst e)) = length c)
    (hperm : ∀ d a, length (perm d a) = length a) :
    Epoch.selectedLength (layout N bin perm m) place (partition N bin perm m).selected =
      ∑ a, length a * Epoch.pooledBits m (fun d : Fin D => count N bin (perm d a)) := by
  let t := partition N bin perm m
  let L := layout N bin perm m
  let weight := fun e : ↥t.selected =>
    (L.width e.val : ℝ) * dist (place (L.src e.val)) (place (L.dst e.val))
  change (∑ e : ↥t.selected, weight e) = _
  rw [← t.edgeIndex.sum_comp weight, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  have hdist (e : ↥(t.part a)) :
      dist (place (L.src e.val)) (place (L.dst e.val)) = length a :=
    (hℓ _ _ (bin_selected N bin perm m e)).trans (hperm _ _)
  change (∑ e : ↥(t.part a), (L.width e.val : ℝ) *
    dist (place (L.src e.val)) (place (L.dst e.val))) = _
  simp_rw [hdist]
  rw [← Finset.sum_mul, ← Nat.cast_sum, pooledBits_eq]
  rw [(bundle N bin perm m (fun _ => true) a).totalWidth]
  exact mul_comm _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDenseNames.lean
section

/-! # Dense physical layouts behind sparse descriptor arrays

Static rectangles reserve slots for two hooks and a retained cable. A given history uses
only the slots whose cable constructors occur. Order real cables by their stable row IDs
and relabel them by their rank among those rows. This changes neither the tensor nor either
local record count. It also makes sorting by sparse row ID agree with the geometric allocator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Increasing rank among the occupied sparse cable slots. -/
noncomputable def denseRank : N.Edge ≃ Fin (Fintype.card N.Edge) :=
  letI := LinearOrder.lift' rows rows.injective
  (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.toEquiv

/-- Comparing dense ranks is exactly comparing the stable sparse row IDs. -/
theorem denseRank_lt (e f : N.Edge) :
    denseRank N rows e < denseRank N rows f ↔ rows e < rows f := by
  let _ := LinearOrder.lift' rows rows.injective
  exact (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.lt_iff_lt

/-- Physical presentation containing one edge per occupied descriptor row. -/
noncomputable abbrev denseLayout : Network D P bits :=
  layout N (denseRank N rows).toEmbedding (fun i => N.src ((denseRank N rows).symm i))

/-- Maps a real cable to its unique edge in the reordered physical presentation. -/
noncomputable def denseSlot : N.Edge ≃ (denseLayout N rows).Edge := slotEquiv N (denseRank N rows)

/-- The physical allocator compares cables in public sparse array order. -/
theorem denseName_lt (e f : N.Edge) :
    cableName (denseLayout N rows) (denseSlot N rows e) <
      cableName (denseLayout N rows) (denseSlot N rows f) ↔ rows e < rows f := by
  rw [denseSlot,slotEquiv_apply,slotEquiv_apply,cableName_slot,cableName_slot]
  exact denseRank_lt N rows e f

/-- Reordering the real cable records preserves the tensor on every exterior input. -/
theorem value_denseLayout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (denseLayout N rows).value (tables N (denseRank N rows).toEmbedding
      (fun i => N.src ((denseRank N rows).symm i)) T) x = N.value T x :=
  value_layout N _ _ T x

/-- Both expanded and public local resource counts agree at every set of sites. -/
theorem localRecords_denseLayout [Fintype P] (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (denseLayout N rows) expanded prior payload test =
      localRecords N expanded prior payload test := by
  classical
  let L := denseLayout N rows
  let e := denseSlot N rows
  have edges (old : N.Edge → N.Site) (new : L.Edge → L.Site)
      (eq : ∀ i, new (e i) = old i) :
      testedWidth (fun i => recordCost expanded (L.width i)) (fun i => test (new i)) =
        testedWidth (fun i => recordCost expanded (N.width i)) (fun i => test (old i)) := by
    unfold testedWidth
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (if test (new (e i)) then recordCost expanded (L.width (e i)) else 0) =
      (if test (old i) then recordCost expanded (N.width i) else 0)
    rw [eq i, show L.width (e i) = N.width i from width_slot N _ _ i]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (edges N.src L.src (fun i => src_slot N _ _ i)))
    (edges N.dst L.dst (fun i => dst_slot N _ _ i))) rfl

/-- The ordinal at the first bit of a live cable is the sum of preceding equal-bin
widths in the sparse array. Empty reserved rows contribute zero. -/
theorem denseOffset {A : Type} (bin : N.Edge → Option A) (a : A) (e : N.Edge) :
    cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) =
      ∑ f, if bin f = some a ∧ rows f < rows e then N.width f else 0 := by
  classical
  rw [cableOffset_eq_sum, ← (denseSlot N rows).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  change (if bin ((denseSlot N rows).symm (denseSlot N rows f)) = some a ∧
      cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)
    then (denseLayout N rows).width (denseSlot N rows f) else 0) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : bin f = some a ∧ rows f < rows e
  · have hh := And.intro h.1 ((denseName_lt N rows f e).mpr h.2)
    rw [ite_eq_left h, ite_eq_left hh]
    exact width_slot N _ _ f
  · have hh : ¬(bin f = some a ∧ cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)) :=
      fun t => h ⟨t.1,(denseName_lt N rows f e).mp t.2⟩
    rw [ite_eq_right h,ite_eq_right hh]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedDescriptor.lean
section

/-!
# Interval descriptor arithmetic for shortening

A cable record has a public name, bin, bin offset and width. A pool interval
has two cut positions in the same bin. These six words determine the retained
width and the ordinal read at either terminal using only word arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical BigOperators

/-- Six public integer fields locating a cable interval inside one direction pool. -/
structure CutDescriptor where
  /-- The old cable name. -/
  cableId : ℕ
  /-- The bin number in the public ordering. -/
  binId : ℕ
  /-- Sum of earlier cable widths in this bin. -/
  start : ℕ
  /-- Original cable width. -/
  width : ℕ
  /-- Left cut position in the bin. -/
  lo : ℕ
  /-- Right cut position in the bin. -/
  hi : ℕ

namespace CutDescriptor

/-- First retained position in the original cable. -/
def localStart (d : CutDescriptor) := cutOffset d.start d.width d.lo

/-- Number of retained bits. -/
def span (d : CutDescriptor) := overlapWidth d.start d.width d.lo d.hi

/-- First retained position in the pool interval. -/
def ordinal (d : CutDescriptor) := d.start + d.localStart - d.lo

/-- Read one bit of the original word by adding its relative offset. -/
def oldBit (d : CutDescriptor) (i : ℕ) := d.localStart + i

/-- Read the corresponding bit in the concatenation at either terminal. -/
def terminalBit (d : CutDescriptor) (i : ℕ) := d.ordinal + i

/-- Seven-word public record; the final word caches the terminal offset for direct lookup. -/
def record (d : CutDescriptor) : Fin 7 → ℕ :=
  ![d.cableId, d.binId, d.start, d.width, d.lo, d.hi, d.ordinal]

/-- Endpoint formula for an intersection of two half-open integer intervals. -/
theorem span_eq_intersection (d : CutDescriptor) : d.span =
    min (d.start + d.width) d.hi - max d.start d.lo := by
  unfold span overlapWidth cutOffset
  omega

/-- The two arithmetic lookups name the same global ordinal on every retained bit. -/
theorem sameOrdinal (d : CutDescriptor) {i : ℕ} (h : i < d.span) :
    d.lo + d.terminalBit i = d.start + d.oldBit i := by
  simp only [terminalBit, ordinal, oldBit, localStart, span, overlapWidth, cutOffset] at *
  omega

end CutDescriptor

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)
variable (binName : A → ℕ)

/-- Endpoints of a prefix, a pool residue, or the final tail in the sorted bin. -/
def bandCuts (count pool : ℕ) (take : Fin D → ℕ) : Band D → ℕ × ℕ
  | none => (D * pool, count)
  | some (d,true) => (d.val * pool, d.val * pool + take d)
  | some (d,false) => (d.val * pool + take d, (d.val + 1) * pool)

/-- The public arithmetic record for one labelled cable of the actual split network. -/
noncomputable def descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    CutDescriptor :=
  let n := count N bin c
  let cuts := bandCuts n (n / D) (take N bin perm m c) b
  ⟨cableName N e.val, binName c, cableOffset N bin c e.val, N.width e.val, cuts.1, cuts.2⟩

private theorem global_mem {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = b ↔
      (descriptor N bin perm m binName e b).lo ≤ cableOffset N bin c e.val + k.val ∧
        cableOffset N bin c e.val + k.val < (descriptor N bin perm m binName e b).hi := by
  rw [label_at]
  have hr := rank_eq_offset N bin c e k
  cases b with
  | none =>
    rw [poolLabel_tail (take_le N bin perm m c), hr]
    exact (and_iff_left (hr ▸ (rank N bin c ⟨e,k⟩).isLt)).symm
  | some z =>
    rcases z with ⟨d,b⟩
    cases b
    · rw [poolLabel_residual (take_le N bin perm m c), hr]
      rfl
    · rw [poolLabel_prefix (take_le N bin perm m c), hr]
      rfl

/-- Membership in the allocated physical band is exactly the interval test on word offsets. -/
theorem label_iff_descriptor {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin (N.width e.val)) : label N bin perm m e.val k = b ↔
      let d := descriptor N bin perm m binName e b
      d.localStart ≤ k.val ∧ k.val < cutOffset d.start d.width d.hi := by
  exact (global_mem N bin perm m binName e b k).trans (in_overlap_iff _ _ _ _ k.val k.isLt).symm

private noncomputable def offsetOrder {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    Fin (descriptor N bin perm m binName e b).span ≃o N.BandBits (label N bin perm m) e.val b := by
  let d := descriptor N bin perm m binName e b
  let last := cutOffset d.start d.width d.hi
  have hend : last ≤ N.width e.val := min_le_left _ _
  have hspan : d.span = last - d.localStart := rfl
  refine {
    toFun := fun i => ⟨⟨d.oldBit i.val, ?_⟩, ?_⟩
    invFun := fun k => ⟨k.val.val - d.localStart, ?_⟩
    left_inv := ?_
    right_inv := ?_
    map_rel_iff' := ?_ }
  · change d.localStart + i.val < _
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · apply (label_iff_descriptor N bin perm m binName e b _).mpr
    change d.localStart ≤ d.localStart + i.val ∧ d.localStart + i.val < last
    have hi := i.isLt
    change i.val < d.span at hi
    omega
  · have hk := (label_iff_descriptor N bin perm m binName e b k.val).mp k.property
    change d.localStart ≤ k.val.val ∧ k.val.val < last at hk
    change k.val.val - d.localStart < d.span
    omega
  · intro i; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
  · intro k
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((label_iff_descriptor N bin perm m binName e b k.val).mp k.property).1
  · intro i j
    change d.localStart + i.val ≤ d.localStart + j.val ↔ i.val ≤ j.val
    omega

/-- The stored intersection width is the actual width of the named new cable. -/
theorem descriptor_width {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D) :
    (layout N bin perm m).width (e.val,b) = (descriptor N bin perm m binName e b).span := by
  let E := (N.bandOrder (label N bin perm m) e.val b).toEquiv.trans
    (offsetOrder N bin perm m binName e b).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- The allocator's increasing lookup on the old cable is exactly addition of one word offset. -/
theorem bandOrder_eq_oldBit {c : A} (e : {e : N.Edge // bin e = some c}) (b : Band D)
    (k : Fin ((layout N bin perm m).width (e.val,b))) :
    ((N.bandOrder (label N bin perm m) e.val b k).val).val =
      (descriptor N bin perm m binName e b).oldBit k.val := by
  let alt := (Fin.castOrderIso (descriptor_width N bin perm m binName e b)).trans
    (offsetOrder N bin perm m binName e b)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e.val,b)) ≃o
      N.BandBits (label N bin perm m) e.val b => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e.val b) alt)

/-- At both ends of the actual seed bundle the matching ordinal is the cached base plus the
piece-relative index. Orientation only selects the terminal. -/
theorem bundle_order_eq_terminalBit (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)})
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val =
      (descriptor N bin perm m binName e (some (d,true))).terminalBit k.val := by
  let desc := descriptor N bin perm m binName e (some (d,true))
  have hk : k.val < desc.span := k.isLt.trans_eq (descriptor_width N bin perm m binName e _)
  rw [bundle_order_rank, rank_eq_offset, bandOrder_eq_oldBit N bin perm m binName]
  change desc.start + desc.oldBit k.val - desc.lo = desc.terminalBit k.val
  have h := desc.sameOrdinal hk
  omega

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSeedDescriptorFrozen.lean
section

/-!
# Uncharged cable rows

A cable outside the matching bins travels intact in its tail. All its
other reserved band rows are empty. The stable serializer therefore uses the
original width and local bit ordinal, independent of the size of the word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing Packing
open scoped Classical

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Frozen cable record: the tail spans the old width and all direction pieces have width zero. -/
noncomputable def frozenDescriptor (unusedBin : ℕ) (e : N.Edge) (b : Band D) : CutDescriptor :=
  ⟨cableName N e, unusedBin, 0, N.width e, 0, if b.isNone then N.width e else 0⟩

private theorem frozen_label (e : N.Edge) (he : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i c hc
    cases he.symm.trans hc

private noncomputable def frozenOrder (e : N.Edge) (he : bin e = none) :
    Fin (N.width e) ≃o N.BandBits (label N bin perm m) e none where
  toFun k := ⟨k, frozen_label N bin perm m e he k⟩
  invFun k := k.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem frozen_tail (e : N.Edge) (he : bin e = none) :
    (layout N bin perm m).width (e,none) = N.width e := by
  let E := (N.bandOrder (label N bin perm m) e none).toEquiv.trans (frozenOrder N bin perm m e he).symm.toEquiv
  simpa only [Fintype.card_fin] using Fintype.card_congr E

/-- Frozen width records agree with every actual reserved row, including empty direction rows. -/
theorem frozen_width (unusedBin : ℕ) (e : N.Edge) (he : bin e = none) (b : Band D) :
    (layout N bin perm m).width (e,b) = (frozenDescriptor N unusedBin e b).span := by
  cases b with
  | none => simpa [frozenDescriptor, CutDescriptor.span, overlapWidth, cutOffset] using frozen_tail N bin perm m e he
  | some z =>
    simp only [frozenDescriptor, Option.isNone_some, Bool.false_eq_true, ite_false, CutDescriptor.span,
      overlapWidth, cutOffset, Nat.min_zero, Nat.sub_self]
    by_contra hn
    let k : Fin ((layout N bin perm m).width (e,some z)) := ⟨0,Nat.pos_of_ne_zero hn⟩
    let u := N.bandOrder (label N bin perm m) e (some z) k
    cases (frozen_label N bin perm m e he u.val).symm.trans u.property

/-- The frozen tail reads the identical ordinal of the old cable. -/
theorem frozen_oldBit (e : N.Edge) (he : bin e = none) (k : Fin ((layout N bin perm m).width (e,none))) :
    (N.bandOrder (label N bin perm m) e none k).val.val = k.val := by
  let alt := (Fin.castOrderIso (frozen_tail N bin perm m e he)).trans (frozenOrder N bin perm m e he)
  exact congrArg (fun f : Fin ((layout N bin perm m).width (e,none)) ≃o
    N.BandBits (label N bin perm m) e none => (f k).val.val)
    (Subsingleton.elim (N.bandOrder (label N bin perm m) e none) alt)

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochProfileRecords.lean
section

/-! # Descriptor and expanded costs of a seed's histogram network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K]

/-- Per-block bound for internal widths and individual table uses, including
the selector word and its histogram checks. -/
noncomputable def profilePayloadBound (e : PaidIdentity K D m) : ℕ :=
  2 * profileWidthBound e + ∑ i, Fintype.card (e.net i).Site

private theorem sum_recordCost {E : Type*} [Fintype E] (exp : Bool) (v : E → ℕ) :
    ∑ i, recordCost exp (v i) = Fintype.card E + if exp then ∑ i, v i else 0 := by
  cases exp <;> simp [recordCost, sum_add_distrib]

/-- Total number of internal descriptors and expanded costs of one actual seed
profile. External hooks will be charged to the old cable ends separately. -/
theorem seed_internal_records_le (e : PaidIdentity K D m) (exp : Bool) (j : ℕ)
    (q : Fin e.count → ℕ) (hq : ∑ i, q i = j) :
    (∑ v, recordCost exp (bankUses e j q v)) +
      2 * (∑ c, recordCost exp ((e.profile j q).width c)) ≤
    profileDescriptorBound e + (if exp then profilePayloadBound e * j else 0) := by
  rw [sum_recordCost, sum_recordCost]
  have he : (∑ c, (e.profile j q).width c) ≤ j * profileWidthBound e := by
    have ht (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by rcases u with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
    have hw := Profile.totalWidth e.net antipodalPosition ht j q hq
    change (∑ c, (Profile.network e.net antipodalPosition ht j q).width c) ≤ _
    rw [hw]
    have hqle (i : Fin e.count) : q i ≤ j :=
      (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hq
    have hbank : (∑ i, q i * ∑ c, (e.net i).width c) ≤ j * ∑ i, ∑ c, (e.net i).width c := by
      rw [mul_sum]; exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hqle i)
    unfold profileWidthBound
    nlinarith only [hbank,Nat.zero_le (j*(2*D*m))]
  have hcardS : Fintype.card (e.profile j q).Site = Fintype.card (e.profile 0 (fun _ => 0)).Site := rfl
  have hcardE : Fintype.card (e.profile j q).Edge = Fintype.card (e.profile 0 (fun _ => 0)).Edge := rfl
  rw [hcardS,hcardE]
  cases exp with
  | false => simp [profileDescriptorBound]
  | true =>
    simp only [ite_true, profileDescriptorBound, profilePayloadBound]
    linarith only [he, sum_bankUses_le e j q hq]

/-- The retained old end of an inserted hook. -/
noncomputable def oldHookSite {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (k : N.CutPorts S) : N.Site := (N.cut S).attach (.inr k)

/-- Cost of all retained or exposed old ends at the given site test. -/
noncomputable def endRecords {P : Type*} {bits : P → ℕ} (N : Network D P bits) (exp : Bool)
    (test : N.Site → Prop) : ℕ :=
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.src c)) +
  testedWidth (fun c => recordCost exp (N.width c)) (fun c => test (N.dst c))

/-- The old ends exposed as hooks form a subset of the old end records. -/
theorem hook_records_le {P : Type*} {bits : P → ℕ} (N : Network D P bits) (S : Finset N.Edge)
    (exp : Bool) (test : N.Site → Prop) :
    (∑ k : N.CutPorts S, if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0) ≤
      endRecords N exp test := by
  classical
  have side (f : N.Edge → ℕ) : (∑ e : ↥S, f e.val) ≤ ∑ e, f e := by
    rw [Finset.sum_coe_sort]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sum_type (fun k : ↥S ⊕ ↥S =>
    if test (oldHookSite N S k) then recordCost exp (N.cutWidths S k) else 0)]
  exact Nat.add_le_add (side (fun c => if test (N.src c) then recordCost exp (N.width c) else 0))
    (side (fun c => if test (N.dst c) then recordCost exp (N.width c) else 0))

end Shortening

end BorderVNP
end Computability
end OAI

end
