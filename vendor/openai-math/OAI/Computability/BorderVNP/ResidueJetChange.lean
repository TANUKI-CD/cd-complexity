-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalRemainingRequest
import OAI.Computability.BorderVNP.BranchCurveDimension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.PUnit
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import OAI.Computability.BorderVNP.ParseBatchRecordsValid
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Basic

-- OAI/Computability/BorderVNP/TeamBurstProbeStep.lean
section

/-! # One physical probe in a team's consecutive burst read

A guessed word is both the previous and resulting value of a read-only probe. The
machine emits its two physical records, accumulates its bits for the private verifier
and advances the shared address and tick before starting the next guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP RAMTape BurstRAM RAMSerialization TeamProbeEmit

variable {w H : ℕ}

/-- The emitter's registers, the reversed private string, and the caller's loop ports. -/
inductive Port where
  | probe (p : TeamProbeEmit.Port)
  | privateReverse | privateInput | marks | width | saved
  deriving DecidableEq, Fintype

/-- A logical operand in the shared probe emitter. -/
abbrev word (i : Operand) : Port := .probe (.operand i)

private def operands (a tick old : Word w) : Operand → Word w
  | .address => a
  | .tick => tick
  | .before | .after => old

/-- The two widened sorting slots for a read-only burst probe. -/
def pair (a tick old : Word w) : List (WordRecord (w+1)) :=
  let z := operands a tick old
  TeamTapeSorting.wordPair (widenRecord (TeamProbeEmit.probe z)) (probeFits z)

/-- At a burst-word boundary the next guess starts on a blank previous-word stack. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (WordRecord (w+1))) (rev : List Bool) (s : Stacks Port) : Prop where
  /-- Address of the next consecutive word. -/
  address : s (word .address) = BurstRAM.wordBits a
  /-- Logical time of this probe. -/
  time : s (word .tick) = BurstRAM.wordBits tick
  /-- Destination for the next word guess. -/
  before : s (word .before) = []
  /-- The read-only probe's result word will be staged here. -/
  after : s (word .after) = []
  /-- Words read so far, accumulated in reverse bit order. -/
  bytes : s .privateReverse = rev
  /-- Empty temporary stack for copying and incrementing words. -/
  scratch : s (.probe .temp) = []
  /-- Reusable widened registers contain at most one widened word. -/
  lifted : ∀ k, (s (.probe (.lifted k))).length ≤ w+1
  /-- The physical sorter already contains precisely the specified prefix. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reusable serialization registers fit the sorting width. -/
  fields : ∀ j, (s (.probe (.buffer (.field j)))).length ≤ w+1

private abbrev tmp : Port := .probe .temp

private def finish : FiniteRoutine Port :=
  ((EvaluatorRadixDivision.reverseOnto (word .before) .privateReverse).followedBy
    (SliceArithmetic.CallClear.clear (word .after))).followedBy
    ((increment (word .address) tmp).followedBy (increment (word .tick) tmp))

/-- The deterministic portion of one burst iteration, immediately after the word guess. -/
def program : FiniteRoutine Port :=
  ((TeamWords.assign (word .before) (word .after) tmp).followedBy
    (TeamProbeEmit.program.onPorts Port.probe)).followedBy finish

/-- The post-guess machine emits exactly the read and write halves, collects the old
word in reverse, clears both guess operands, advances both counters modulo the word
range, and preserves the four caller stacks. -/
theorem runs {hw : 2 ≤ w+1} {a tick : Word w} {rs : List (WordRecord (w+1))}
    {rev : List Bool} {s : Stacks Port} (ready : Ready hw H a tick rs rev s)
    (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 200*w+230 ∧ program.Runs n (Function.update s (word .before) (BurstRAM.wordBits old)) out ∧
      Ready hw H (next a) (next tick) (rs++pair a tick old) ((BurstRAM.wordBits old).reverse++rev) out ∧
      out .marks = s .marks ∧ out .width = s .width ∧ out .saved = s .saved ∧
      out .privateInput = s .privateInput := by
  let g := Function.update s (word .before) (BurstRAM.wordBits old)
  let u := Function.update g (word .after) (BurstRAM.wordBits old)
  have hg : g (word .before) = BurstRAM.wordBits old := Function.update_self ..
  have copy := TeamWords.assign_runs (word .before) (word .after) tmp (by decide) (by decide)
    (by decide) g ready.scratch
  rw [hg, length_wordBits, show g (word .after) = [] from ready.after] at copy
  have staged : Staged hw H (operands a tick old) rs (u ∘ Port.probe) := by
    refine ⟨?_,ready.scratch,ready.lifted,ready.buffer,ready.fields⟩
    intro i
    cases i with
    | address => exact ready.address
    | tick => exact ready.time
    | before => exact hg
    | after => exact Function.update_self (word .after) (BurstRAM.wordBits old) g
  obtain ⟨n,emitted,hn,emitRun,endStage⟩ := TeamProbeEmit.runs staged free
  let v := installStacks Port.probe u emitted
  have inj : Function.Injective Port.probe := fun _ _ he => Port.probe.inj he
  have inside : v ∘ Port.probe = emitted := funext (installStacks_at inj u emitted)
  have outside {p : Port} (hp : ∀ i, Port.probe i ≠ p) : v p = u p :=
    installStacks_outside u emitted hp
  have emit := TeamProbeEmit.program.runs_onPorts inj u emitRun
  rw [installStacks_eq inj u (u ∘ Port.probe) (fun _ => rfl)] at emit
  rw [← inside] at endStage
  have oldV : v (word .before) = BurstRAM.wordBits old := endStage.operands .before
  have afterV : v (word .after) = BurstRAM.wordBits old := endStage.operands .after
  have revV : v .privateReverse = rev := (outside (by simp)).trans ready.bytes
  let r := Function.update (Function.update v (word .before) []) .privateReverse ((BurstRAM.wordBits old).reverse++rev)
  have collect := EvaluatorRadixDivision.reverseOnto_runs (src := word .before) (dst := .privateReverse)
    (by decide) v r rfl (by simp [r, oldV, revV]) (fun k hk hd => by simp [r, hk, hd])
  rw [oldV, length_wordBits] at collect
  let cleared := Function.update r (word .after) []
  have clear := SliceArithmetic.CallClear.clear_runs (word .after) r
  rw [show r (word .after) = BurstRAM.wordBits old from afterV, length_wordBits] at clear
  let bumped := Function.update cleared (word .address) (BurstRAM.wordBits (next a))
  let out := Function.update bumped (word .tick) (BurstRAM.wordBits (next tick))
  have ha := increment_runs (word .address) tmp (by decide) cleared a
    (endStage.operands .address) endStage.scratch
  have ht := increment_runs (word .tick) tmp (by decide) bumped tick
    (endStage.operands .tick) endStage.scratch
  refine ⟨_, out, ?_, (copy.followedBy emit).followedBy ((collect.followedBy clear).followedBy
    (ha.followedBy ht)), ?_, outside (by simp), outside (by simp), outside (by simp), outside (by simp)⟩
  · simp only [List.length_nil]; omega
  · exact ⟨by simp [out, bumped, word], by simp [out], by simp [out, bumped, cleared, r, word],
      by simp [out, bumped, cleared, word], by simp [out, bumped, cleared, r, word],
      endStage.scratch, endStage.work, endStage.buffer, endStage.fields⟩

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeck.lean
section

/-!
# Conditioning a deck translation on its residue

For the congruence quotient in §5.3 of *An explicit VNP family requires
superpolynomial border circuit size over every field*, the finite group
calculation works for any surjection of finite groups. The correlation on
a chosen residue is obtained from the two residue histograms. In §6 the
residues are refined one level at a time by minimizing this rational score.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J : Type*} [Fintype G] [Fintype H] [DecidableEq H]

/-- The addresses with specified residue. -/
def fiber (π : G → H) (c : H) : Finset G :=
  univ.filter (fun x => π x = c)

/-- Sum of the entries whose addresses reduce to the given residue. -/
def histogram {R : Type*} [AddCommMonoid R] (π : G → H) (A : G → R) (c : H) : R :=
  ∑ x ∈ fiber π c, A x

/-- Uniform rational expectation conditional on one residue. -/
def residueMean (π : G → H) (f : G → ℚ) (c : H) : ℚ :=
  histogram π f c / (fiber π c).card

omit [Fintype H] in
private theorem nonempty_fiber (p : G → H) (hp : Function.Surjective p) (t : H) :
    (fiber p t).Nonempty := by
  obtain ⟨x, hx⟩ := hp t
  exact ⟨x, by simp [fiber, hx]⟩

section Group

variable [Group G] [Group H]

omit [Fintype H] in
private theorem sum_translate (π : G →* H) (A : G → ℚ) (c : H) (x : G) :
    (∑ h ∈ fiber π c, A (h * x)) = histogram π A (c * π x) := by
  apply sum_bij' (fun h _ => h * x) (fun y _ => y * x⁻¹)
  · intro h hh
    simp [fiber, map_mul, (mem_filter.mp hh).2]
  · intro y hy
    simp [fiber, map_mul, (mem_filter.mp hy).2]
  · intros; simp
  · intros; simp
  · intros; rfl

omit [Fintype H] in
/-- Each nonempty deck residue contains as many elements as the kernel. -/
theorem fiber_card_eq_kernel (π : G →* H) (hπ : Function.Surjective π) (c : H) :
    (fiber π c).card = (fiber π 1).card := by
  obtain ⟨x, rfl⟩ := hπ c
  have hc := sum_translate π (fun _ => 1) 1 x
  simpa [histogram, eq_comm] using hc

/-- Lemma 5.3. The expectation of the translated dot product on a fixed deck
residue is the dot product of two histograms divided by the kernel order. -/
theorem residueMean_correlation (π : G →* H) (hπ : Function.Surjective π)
    (A B : G → ℚ) (c : H) :
    residueMean π (fun h => ∑ x, A (h * x) * B x) c =
      (∑ v : H, histogram π A (c * v) * histogram π B v) / (fiber π 1).card := by
  unfold residueMean histogram
  rw [fiber_card_eq_kernel π hπ c]
  congr 1
  rw [sum_comm]
  simp_rw [← sum_mul, sum_translate π A c]
  rw [← sum_fiberwise univ π (fun x => histogram π A (c * π x) * B x)]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
  rfl

end Group

variable [DecidableEq J]

private theorem sum_children {R : Type*} [AddCommMonoid R] (π : G → H) (ρ : H → J)
    (f : G → R) (c : J) :
    (∑ v ∈ fiber ρ c, histogram π f v) = histogram (ρ ∘ π) f c := by
  unfold histogram fiber
  exact sum_fiberwise_eq_sum_filter univ _ π f |>.trans (by simp)

/-- Refining the residue of a uniform translation. Among the children of a
given residue one minimizes the exact rational conditional expectation and
attains a score at most the parent's. This applies to every level of the
congruence tower, including the last level of individual translations. -/
theorem exists_minimizing_child (π : G → H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (f : G → ℚ) (c : J) :
    ∃ v ∈ fiber ρ c,
      (∀ w ∈ fiber ρ c, residueMean π f v ≤ residueMean π f w) ∧
        residueMean π f v ≤ residueMean (ρ ∘ π) f c := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image (fiber ρ c) (residueMean π f) (nonempty_fiber ρ hρ c)
  refine ⟨v, hv, hmin, ?_⟩
  have hcard (w : H) : 0 < ((fiber π w).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber π hπ w)
  have htotal : 0 < ((fiber (ρ ∘ π) c).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber _ (hρ.comp hπ) c)
  have hsum (w : H) (hw : w ∈ fiber ρ c) :
      histogram π (fun _ => residueMean π f v) w ≤ histogram π f w := by
    simpa [histogram, nsmul_eq_mul, mul_comm] using
      (le_div_iff₀ (hcard w)).mp (hmin w hw)
  have hall := sum_le_sum hsum
  rw [sum_children, sum_children] at hall
  apply (le_div_iff₀ htotal).2
  simpa [histogram, nsmul_eq_mul, mul_comm] using hall

end CoverDeck

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverDeckSelection.lean
section

/-!
# Choosing deck digits by the exact squared-deviation score

For one finite candidate motion on p. 21, the centered norm is independent
of the subsequent deck translation. Only correlations between the previously
selected arrays and the translated candidate contribute to the varying term.
This module computes the exact conditional expected increment from residue
histograms and proves that a deterministic minimum on each list of children
preserves the parent's bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J B : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [DecidableEq H] [Fintype B]

/-- The increment of the squared deviation when the next pack is moved by
translation `h`. Its mean at a relative bin `b` is uniform in the tile. -/
def increment (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) : ℚ :=
  ∑ b, ∑ x,
    ((candidate b (h * x) - mean b)^2 +
      2 * prior b x * (candidate b (h * x) - mean b))

/-- The part of the increment invariant under the deck translation. -/
def offset (prior candidate : B → G → ℚ) (mean : B → ℚ) : ℚ :=
  ∑ b, ∑ x, ((candidate b x - mean b)^2 - 2 * prior b x * mean b)

omit [Fintype H] in
private theorem increment_expand (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) :
    increment prior candidate mean h = offset prior candidate mean +
      2 * ∑ b, ∑ x, candidate b (h * x) * prior b x := by
  simp only [increment, offset, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hinv :
      (∑ x, (candidate b (h * x) - mean b)^2) = ∑ x, (candidate b x - mean b)^2 :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun x => (candidate b x - mean b)^2)
  calc
    _ = (∑ x, (candidate b (h * x) - mean b)^2) -
        (∑ x, 2 * prior b x * mean b) +
        ∑ x, 2 * (candidate b (h * x) * prior b x) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hinv, ← sum_sub_distrib, ← sum_add_distrib]

/-- The rational score evaluated for a residue, using two histograms for each
relative bin and a common kernel denominator. -/
def conditionalScore (π : G →* H) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : H) : ℚ :=
  offset prior candidate mean + 2 *
    ∑ b, (∑ v, histogram π (candidate b) (c * v) * histogram π (prior b) v) /
      (fiber π 1).card

/-- The computed score is the actual conditional expected increase of the
squared deviation used to choose motions in §6. -/
theorem conditionalScore_eq (π : G →* H) (hπ : Function.Surjective π)
    (prior candidate : B → G → ℚ) (mean : B → ℚ) (c : H) :
    conditionalScore π prior candidate mean c =
      residueMean π (increment prior candidate mean) c := by
  unfold conditionalScore
  simp_rw [← residueMean_correlation π hπ]
  simp_rw [residueMean, histogram, increment_expand]
  rw [sum_add_distrib, sum_const, ← mul_sum, sum_comm]
  have hk : (fiber π c).card ≠ 0 := by
    obtain ⟨x, hx⟩ := hπ c
    exact card_ne_zero.mpr ⟨x, by simp [fiber, hx]⟩
  have hn : ((fiber π c).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn, mul_div_assoc]
  simp only [div_eq_mul_inv, sum_mul]

/-- Choose the first minimum from an ordered list of children. -/
def chooseResidue (score : H → ℚ) (children : List H) : Option H :=
  children.argmin score

/-- The deterministic choice computed from the histograms is a child and its
expected squared-deviation increment is no greater than at the previous level. -/
theorem chooseResidue_le_parent [DecidableEq J] (π : G →* H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : J) (children : List H) (hchildren : ∀ v, v ∈ children ↔ ρ v = c) :
    ∃ v, chooseResidue (conditionalScore π prior candidate mean) children = some v ∧
      ρ v = c ∧ residueMean π (increment prior candidate mean) v ≤
        residueMean (ρ ∘ π) (increment prior candidate mean) c := by
  obtain ⟨w, hw, _, hwle⟩ :=
    exists_minimizing_child (⇑π) hπ ρ hρ (increment prior candidate mean) c
  have hw' : w ∈ children := (hchildren w).2 (mem_filter.mp hw).2
  cases hh : children.argmin (conditionalScore π prior candidate mean) with
  | none =>
    exact False.elim (List.not_mem_nil (List.argmin_eq_none.mp hh ▸ hw'))
  | some v =>
    refine ⟨v, hh, (hchildren v).mp (List.argmin_mem hh), ?_⟩
    have hle := List.le_of_mem_argmin hw' hh
    rw [conditionalScore_eq π hπ, conditionalScore_eq π hπ] at hle
    exact hle.trans hwle

end CoverDeck

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDeckScoreMath.lean
section

/-! # Comparing the natural dot products with the exact conditional variance score

The old centered array is its nonnegative physical count minus a binwise rational mean.
The omitted mean contributes the same amount for every possible translation. Thus
sorting by unsigned integer dot products orders the actual rational conditional scores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open CoverDeck Finset

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- The natural numerator formed from raw physical count arrays. -/
def numerator (π : G →* H) (A C : B → G → ℕ) (c : H) : ℕ :=
  ∑ b, ∑ v, histogram π (C b) (c*v) * histogram π (A b) v

omit [Fintype B] [Fintype H] in
private theorem shifted_hist (π : G →* H) (hπ : Function.Surjective π) (f : G → ℕ)
    (s : ℚ) (v : H) : histogram π (fun g => (f g : ℚ) - s) v =
      ((histogram π f v : ℕ) : ℚ) - (fiber π 1).card * s := by
  simp only [histogram, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum]
  rw [fiber_card_eq_kernel π hπ v]

omit [Fintype B] [Fintype H] in
private theorem cast_hist (π : G →* H) (f : G → ℕ) (v : H) :
    histogram π (fun g => (f g : ℚ)) v = ((histogram π f v : ℕ) : ℚ) := by
  simp [histogram]

private theorem dot_shift (π : G →* H) (hπ : Function.Surjective π) (A C : G → ℕ) (s : ℚ) (c : H) :
    (∑ v, histogram π (fun g => (C g : ℚ)) (c*v) * histogram π (fun g => (A g : ℚ) - s) v) =
      ((∑ v, histogram π C (c*v)*histogram π A v : ℕ) : ℚ) -
        (∑ v, ((histogram π C v : ℕ) : ℚ)) * ((fiber π 1).card * s) := by
  simp only [cast_hist, shifted_hist π hπ, mul_sub, sum_sub_distrib, ← sum_mul, Nat.cast_sum, Nat.cast_mul]
  have he : (∑ i, ((histogram π C (c*i) : ℕ) : ℚ)) = ∑ i, ((histogram π C i : ℕ) : ℚ) :=
    Equiv.sum_comp (Equiv.mulLeft c) (fun v => ((histogram π C v : ℕ) : ℚ))
  rw [he]

/-- For a fixed candidate the exact rational score equals a translation-independent
offset plus a positive multiple of the nonnegative integer numerator. -/
theorem score_affine (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) :
    ∃ K : ℚ, ∀ c, conditionalScore π (fun b g => (A b g : ℚ) - base b)
      (fun b g => (C b g : ℚ)) mean c = K + 2 * (numerator π A C c : ℚ) / (fiber π 1).card := by
  let den : ℚ := (fiber π 1).card
  refine ⟨offset (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean -
    2 * (∑ b, (∑ v, ((histogram π (C b) v : ℕ) : ℚ)) * (den * base b)) / den, ?_⟩
  intro c
  simp only [conditionalScore, dot_shift π hπ, div_eq_mul_inv, ← sum_mul, sum_sub_distrib,
    numerator, Nat.cast_sum, Nat.cast_mul, den]
  ring

/-- The order computed from the unsigned dot products is exactly the order used by
the paper's conditional-expectation rule on centered arrays, ties included. -/
theorem score_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean c ≤
      conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean d ↔
      numerator π A C c ≤ numerator π A C d := by
  obtain ⟨K,h⟩ := score_affine π hπ A C base mean
  have hn : 0 < (fiber π 1).card := Finset.card_pos.mpr ⟨1, by simp [fiber]⟩
  rw [h c, h d, add_le_add_iff_left, div_le_div_iff_of_pos_right (show (0:ℚ) < (fiber π 1).card by exact_mod_cast hn),
    mul_le_mul_iff_right₀ (show (0:ℚ) < 2 by norm_num), Nat.cast_le]

/-- The same comparison orders the actual conditional expected squared deviations. -/
theorem expected_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    residueMean π (increment (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean) c ≤
      residueMean π (increment (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean) d ↔
      numerator π A C c ≤ numerator π A C d := by
  rw [← conditionalScore_eq π hπ, ← conditionalScore_eq π hπ]
  exact score_le_iff π hπ A C base mean c d

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDeckCandidateMath.lean
section

/-! # Exact finite-candidate comparison before deck refinement

For different candidates the centered norm in §6 varies. A full first-level
score retains the sum of squares, the translated correlation and the rational
mean correction. Positive and negative integer numerators are kept separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open CoverDeck Finset

variable {B G : Type*} [Fintype B] [Fintype G] [Group G]

/-- The positive terms in the cleared-denominator score for one finite candidate. -/
def positive (D : ℕ) (A C : B → G → ℕ) : ℕ :=
  ∑ t, (D * Fintype.card G * (∑ g, C t g * C t g) +
    2*D*(∑ g, A t g)*(∑ g, C t g))

/-- Cleared-denominator contribution of the previously centered mean plus the current mean. -/
def negative (T : B → ℕ) (C : B → G → ℕ) : ℕ :=
  ∑ t, 2*Fintype.card G * T t * ∑ g, C t g

/-- The exact score of a candidate before its deck digits are exposed. -/
def uniformScore (A C : B → G → ℕ) (base mean : B → ℚ) : ℚ :=
  (∑ h, increment (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean h) / Fintype.card G

private theorem unshifted (A C : B → G → ℕ) (base mean : B → ℚ) :
    uniformScore A C base mean =
      ∑ t, ((∑ g, (((C t g : ℚ) - mean t)^2 - 2*((A t g : ℚ) - base t)*mean t)) +
        2*((∑ g, (C t g : ℚ)) * ((∑ g, (A t g : ℚ)) - Fintype.card G * base t) / Fintype.card G)) := by
  let π : G →* PUnit.{1} := 1
  have hπ : Function.Surjective π := fun v => ⟨1, Subsingleton.elim ..⟩
  have h := conditionalScore_eq π hπ (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean PUnit.unit
  have hf (u : PUnit.{1}) : fiber π u = Finset.univ := by ext; simp [fiber]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa only [uniformScore, conditionalScore, offset, residueMean, histogram, hf, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fintype.card_unique, Nat.cast_one, one_mul] using h.symm

omit [Fintype B] [Group G] in
private theorem squareSum (A C : G → ℕ) (base mean : ℚ) :
    (∑ g, (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean)) =
      (∑ g, (C g : ℚ)*(C g : ℚ)) - 2*(∑ g, (C g : ℚ))*mean +
        (Fintype.card G : ℚ)*mean^2 - 2*((∑ g, (A g : ℚ)) - Fintype.card G * base)*mean := by
  have term (g) : (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean) =
      ((C g : ℚ)*(C g : ℚ) - (C g : ℚ)*(2*mean) + mean^2) - ((A g : ℚ)-base)*(2*mean) := by ring
  simp only [term, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The exact rational score after multiplication by the common positive denominator
differs from the signed integer numerator by a candidate-independent constant. -/
theorem scaled_eq (D : ℕ) (T : B → ℕ) (A : B → G → ℕ) (base mean : B → ℚ)
    (hT : ∀ t, (D : ℚ)*(base t + mean t) = (T t : ℚ)) :
    ∃ K : ℚ, ∀ C : B → G → ℕ,
      (D : ℚ)*Fintype.card G * uniformScore A C base mean =
        K + ((positive D A C : ℕ) : ℚ) - ((negative T C : ℕ) : ℚ) := by
  let n : ℚ := Fintype.card G
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := G)).ne'
  refine ⟨∑ t, (D : ℚ)*n*(n*mean t^2 - 2*((∑ g, (A t g : ℚ))-n*base t)*mean t), ?_⟩
  intro C
  rw [unshifted, positive, negative]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [squareSum, ← hT t]
  change (D : ℚ)*n * (((∑ g, (C t g : ℚ)*(C t g : ℚ)) - 2*(∑ g, (C t g : ℚ))*mean t +
    n*mean t^2 - 2*((∑ g, (A t g : ℚ)) - n*base t)*mean t) +
    2*((∑ g, (C t g : ℚ))*((∑ g, (A t g : ℚ)) - n*base t)/n)) = _
  dsimp only [n] at hn ⊢
  field_simp
  ring

/-- Cross-addition of the two unsigned channels compares the complete rational scores. -/
theorem score_le_iff (D : ℕ) (hD : 0 < D) (T : B → ℕ) (A C C' : B → G → ℕ)
    (base mean : B → ℚ) (hT : ∀ t, (D : ℚ)*(base t+mean t) = T t) :
    uniformScore A C base mean ≤ uniformScore A C' base mean ↔
      positive D A C + negative T C' ≤ positive D A C' + negative T C := by
  obtain ⟨K,hK⟩ := scaled_eq D T A base mean hT
  have hn : (0:ℚ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos (α := G))
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  rw [← mul_le_mul_iff_right₀ (mul_pos hd hn), hK C, hK C']
  constructor
  · intro h
    exact_mod_cast (show ((positive D A C : ℕ) : ℚ) + negative T C' ≤
      ((positive D A C' : ℕ) : ℚ) + negative T C by linarith)
  · intro h
    have h' : ((positive D A C : ℕ) : ℚ) + negative T C' ≤ ((positive D A C' : ℕ) : ℚ) + negative T C := by
      exact_mod_cast h
    linarith

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamContractionHistory.lean
section

/-! # Weight-preserving reindexing of the capped RAM paths by team histories

The register replays may use claimed old words, while the physical checks recover the true
memory trace. Below the charged scheduling bound, each chronological accepting path extends
uniquely to all blocks, sorting exchanges, and predecessor fields. The placement of records
can be selected from the path, as it is for physically interleaved processor rows. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP TeamRAM
open BurstRAM (Word)
open scoped BigOperators Classical

/-- Geometry and clock bounds of one team. The block capacity leaves enough idle ticks at
each handoff for the largest admissible burst. -/
structure Bounds (r I : ℕ) where
  /-- Tick block per processor. -/
  block : ℕ
  /-- Maximum burst length. -/
  burst : ℕ
  /-- Logical charged clock for the native path. -/
  ticks : ℕ
  /-- Maximum binary choices in any individual private instruction. -/
  privateClock : ℕ
  /-- There is at least one real processor. -/
  positive : 0 < r
  /-- All allowed ticks can be placed despite the worst-case idle suffixes. -/
  capacity : ticks ≤ r*(block-burst)
  /-- The literal, exterior and pin fields fit in the time-zero sorting array. -/
  headerSize : I ≤ r*(3*block)

variable {r I w : ℕ} {S : Type*}

/-- Height of one local power-of-two sorting block. -/
abbrev Bounds.height (b : Bounds r I) := Nat.clog 2 (4*b.block)

/-- The path can determine the physical interleaving, for example by the computed start
position and occupied length of each real processor's local record row. -/
abbrev Placement (b : Bounds r I) (w : ℕ) :=
  List (Event w) → Equiv.Perm (Fin (2^(b.height+Nat.clog 2 r)))

private theorem fits (M : MachineInput w S) (b : Bounds r M.inputSize) (es : List (Event w))
    (h : Within b.ticks b.burst b.privateClock es) :
    (TeamTranscript.accesses Event.action M.inputSize M.header es).length ≤ 2^(b.height+Nat.clog 2 r) := by
  have ht := (h.cost.trans b.capacity).trans (Nat.mul_le_mul_left r (Nat.sub_le ..))
  have hp := (TeamTranscript.probes_spec Event.action 1 es).1
  rw [TeamTranscript.accesses,List.length_append,TeamRecords.initialization,List.length_map,List.length_range]
  calc
    _ ≤ r*(3*b.block) + r*b.block := Nat.add_le_add b.headerSize (hp.trans ht)
    _ = 4*b.block*r := by ring
    _ ≤ 2^b.height * 2^Nat.clog 2 r := Nat.mul_le_mul
      (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
    _ = _ := (Nat.pow_add ..).symm

/-- Successful team histories are defined by the local instruction, block, sorting and
memory predicates. Native execution is reconstructed by the proof. -/
abbrev CheckedHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :=
  {t : TeamTranscript.History (Event w) (Word w) r b.height //
    let es := t.chunks.flatten
    t.Valid b.positive b.block Event.action M.inputSize M.header (place es) es ∧
    Local M.program M.start es ∧ Claims 1 es (t.records.drop M.inputSize) ∧
    Within b.ticks b.burst b.privateClock es }

private theorem unique_history (M : MachineInput w S) (b : Bounds r M.inputSize)
    (place : Placement b w) (p : NativePath M b.ticks b.burst b.privateClock) :
    ∃! t : TeamTranscript.History (Event w) (Word w) r b.height,
      t.Valid b.positive b.block Event.action M.inputSize M.header (place p.val) p.val :=
  TeamTranscript.existsUnique_history b.positive b.height b.block b.burst Event.action M.inputSize M.header
    (place p.val) p.val p.property.2.length (p.property.2.cost.trans b.capacity) (fits M b _ p.property.2)

private noncomputable def extend (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (p : NativePath M b.ticks b.burst b.privateClock) : CheckedHistory M b place := by
  let h := unique_history M b place p
  let t := h.exists.choose
  have hv := h.exists.choose_spec
  have hpath := hv.2.1
  refine ⟨t,?_⟩
  change t.Valid _ _ _ _ _ (place t.chunks.flatten) t.chunks.flatten ∧ _
  rw [hpath]
  obtain ⟨hl,hc,_⟩ := execute_spec p.property.1
  exact ⟨hv,hl,(claims_of_history_iff hv (fits M b p.val p.property.2)).mpr hc,p.property.2⟩

private def recover (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (t : CheckedHistory M b place) : NativePath M b.ticks b.burst b.privateClock :=
  ⟨t.val.chunks.flatten, by
    obtain ⟨hv,hl,hc,hw⟩ := t.property
    exact ⟨execute_iff.mpr ⟨hl,(claims_of_history_iff hv (fits M b _ hw)).mp hc,rfl⟩,hw⟩⟩

/-- The two maps reconstruct exactly the original choice-labeled accepting trace and its
unique validating history. Identical control destinations reached by different choices are
still separate paths. -/
noncomputable def pathEquivHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    NativePath M b.ticks b.burst b.privateClock ≃ CheckedHistory M b place where
  toFun := extend M b place
  invFun := recover M b place
  left_inv p := Subtype.ext (unique_history M b place p).exists.choose_spec.2.1
  right_inv t := by
    apply Subtype.ext
    let p := recover M b place t
    exact (unique_history M b place p).unique (unique_history M b place p).exists.choose_spec t.property.1

instance finiteCheckedHistory (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    Finite (CheckedHistory M b place) := Finite.of_equiv _ (pathEquivHistory M b place)

/-- Weighted sum over all successful local typed histories. -/
noncomputable def historyValue (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) : ℤ :=
  letI := Fintype.ofFinite (CheckedHistory M b place)
  ∑ t : CheckedHistory M b place, t.val.weight (Sign.value ∘ Event.sign)

/-- Summing local signs over the entire typed histories gives exactly the paper's
signed computation value up to its charged cutoff, with no path multiplicity factor. -/
theorem historyValue_eq_native (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w) :
    historyValue M b place = nativeValue M b.ticks b.burst b.privateClock := by
  unfold historyValue nativeValue
  apply Finset.sum_equiv (pathEquivHistory M b place).symm (by simp)
  intro t _
  exact t.property.1.weight_eq (Sign.value ∘ Event.sign)

/-- The paper's actual exponents meet the numerical assumptions on the path bijection
and weighted finite sum, uniformly in positive team size. -/
theorem eventually_bounds {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3/2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ r I, 0 < r → I ≤ r*(3*TeamScales.block ξ n) →
      ∃ b : Bounds r I, b.block = TeamScales.block ξ n ∧ b.burst = TeamScales.width n (1/2) ∧
        b.ticks = TeamScales.ticks ξ r n ∧ b.privateClock = n^25 := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n hn
  intro r I hr hi
  exact ⟨⟨_,_,_,_,hr,(hn r hr).le,hi⟩,rfl,rfl,rfl,rfl⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchIncidencePowers.lean
section

/-!
# Division of powers by a weighted slice polynomial

For a root `a` of `G t^(r+1) + ∑ fᵢ tⁱ`, reduce the powers of `G a` to
linear combinations of `1,a,…,a^r`. This construction needs neither division
nor an inverse of `G` and consequently commutes with every specialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {r : ℕ} {A : Type*} [CommRing A]

/-- Coefficient vector of the scaled remainder of the `j`th power of a root. -/
noncomputable def rootPowerRow (f : Fin (r+1) → A) (G : A) : ℕ → Fin (r+1) → A
  | 0 => Fin.cons 1 (fun _ => 0)
  | j+1 => fun i =>
    Fin.cons (α := fun _ => A) 0 (fun k => G * rootPowerRow f G j k.castSucc) i -
      rootPowerRow f G j (Fin.last r) * f i

/-- Evaluation of one reduced power at a root. -/
theorem sum_rootPowerRow (f : Fin (r+1) → A) (G a : A)
    (ha : G * a^(r+1) + ∑ i, f i * a^i.val = 0) (j : ℕ) :
    ∑ i, rootPowerRow f G j i * a^i.val = (G*a)^j := by
  induction j with
  | zero => simp [rootPowerRow, Fin.sum_univ_succ]
  | succ j ih =>
    let v := rootPowerRow f G j
    have hs : (∑ i : Fin (r+1), (Fin.cons (α := fun _ => A) 0 (fun k => G * v k.castSucc) i) * a^i.val) =
        (G*a) * ∑ k : Fin r, v k.castSucc * a^k.val := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ, pow_succ]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [rootPowerRow, sub_mul, Finset.sum_sub_distrib]
    change _ - ∑ i, v (Fin.last r) * f i * a^i.val = _
    rw [hs]
    have hl : ∑ i, v (Fin.last r) * f i * a^i.val = v (Fin.last r) * ∑ i, f i * a^i.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
    rw [hl, eq_neg_of_add_eq_zero_left ((add_comm ..).trans ha), mul_neg, sub_neg_eq_add]
    rw [pow_succ' (G*a), ← ih, Fin.sum_univ_castSucc]
    change _ = G*a * ((∑ k : Fin r, v k.castSucc * a^k.val) + v (Fin.last r)*a^r)
    ring

/-- Remainder coefficients commute with specialization of the input coefficients. -/
theorem map_rootPowerRow {S : Type*} [CommRing S] (g : A →+* S)
    (f : Fin (r+1) → A) (G : A) (j : ℕ) (i : Fin (r+1)) :
    g (rootPowerRow f G j i) = rootPowerRow (g ∘ f) (g G) j i := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [rootPowerRow, ih]

/-- A `j`th remainder coefficient has total degree at most `j*d` when
each input coefficient has degree at most `d`. -/
theorem degree_rootPowerRow {σ K : Type*} [Field K] (f : Fin (r+1) → MvPolynomial σ K)
    (G : MvPolynomial σ K) (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d) (hG : G.totalDegree ≤ d)
    (j : ℕ) (i : Fin (r+1)) : (rootPowerRow f G j i).totalDegree ≤ j*d := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    rw [rootPowerRow, Nat.succ_mul]
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · refine Fin.cases (by simp) (fun k => ?_) i
      simpa only [Fin.cons_succ, Nat.add_comm (j*d) d] using
        (totalDegree_mul G _).trans (Nat.add_le_add hG (ih k.castSucc))
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (ih _) (hf _))

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchIncidenceProducts.lean
section

/-!
# Remainder coefficients for a tuple of roots

Multiply the reductions of the individual root powers, padding every one
to the same denominator exponent. This leaves one coefficient for each
tuple of remainder indices and works at all points of the graph stratum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {h r k : ℕ} {A : Type*} [CommRing A]

/-- A slot of the power reduction of a monomial on `h` roots and one
additional coordinate `w`. Coordinate zero is the exponent of `w`. -/
noncomputable def monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (l : Fin h → Fin (r+1)) : A :=
  w^(u 0).val * ∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)

/-- These coefficient slots commute with every specialization. -/
theorem map_monomialSlot {S : Type*} [CommRing S] (g : A →+* S) (w G : A)
    (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    g (monomialSlot w G f u l) = monomialSlot (g w) (g G) (g ∘ f) u l := by
  simp [monomialSlot, map_rootPowerRow]

/-- The sum of all evaluated slots is the original monomial multiplied by
one common power `G^(h*k)`, independent of the monomial exponents. -/
theorem sum_monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (a : Fin h → A) (ha : ∀ i, G * (a i)^(r+1) + ∑ l, f l * (a i)^l.val = 0) :
    (∑ l : Fin h → Fin (r+1), monomialSlot w G f u l * ∏ i, (a i)^(l i).val) =
      G^(h*k) * ∏ j, (Fin.cons (α := fun _ => A) w a j)^(u j).val := by
  have hsingle (i : Fin h) :
      (∑ l, (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l) * (a i)^l.val) =
        G^k * (a i)^(u i.succ).val := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_rootPowerRow f G (a i) (ha i), mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)]
  let t (i : Fin h) (l : Fin (r+1)) := G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l * (a i)^l.val
  have hs (l : Fin h → Fin (r+1)) : monomialSlot w G f u l * ∏ i, (a i)^(l i).val =
      w^(u 0).val * ∏ i, t i (l i) := by
    rw [monomialSlot, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hs, ← Finset.mul_sum, ← Fintype.prod_sum]
  change w^(u 0).val * (∏ i, ∑ l, t i l) = _
  have ht (i : Fin h) : ∑ l, t i l = G^k * (a i)^(u i.succ).val := hsingle i
  simp only [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← pow_mul, Nat.mul_comm k h]
  ac_rfl

/-- If the defining graph functions are affine-linear, every coefficient slot
has total degree at most `(h+1)*k` in graph coordinates. -/
theorem degree_monomialSlot {I K : Type*} [Field K] (w G : MvPolynomial I K)
    (f : Fin (r+1) → MvPolynomial I K) (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    (monomialSlot w G f u l).totalDegree ≤ (h+1)*k := by
  have hp (p : MvPolynomial I K) (b : ℕ) (hp : p.totalDegree ≤ 1) : (p^b).totalDegree ≤ b := by
    exact (totalDegree_pow p b).trans (by simpa using Nat.mul_le_mul_left b hp)
  have hterm (i : Fin h) :
      (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ k := by
    have he := (totalDegree_mul ..).trans (Nat.add_le_add (hp G (k-(u i.succ).val) hG)
      (degree_rootPowerRow f G 1 hf hG (u i.succ).val (l i)))
    simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)] using he
  have hprod : (∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ ∑ _ : Fin h, k := (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => hterm i)
  have he := (totalDegree_mul ..).trans (Nat.add_le_add ((hp _ _ hw).trans (Nat.le_of_lt_succ (u 0).isLt)) hprod)
  simpa [monomialSlot, Nat.succ_mul, Nat.add_comm] using he

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchDegreeGraph.lean
section

/-! # The graph algebra for separating a point from a parametrized image

For outputs `Y` and a point `c`, use the output coordinates together with the
parameter-scaled differences `t * (Yᵢ - cᵢ)`. A separating polynomial of any degree
puts `t` in the algebra generated by these functions. This is the qualitative
input to the effective normalization step of §9.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Algebra

variable {I K : Type*} [Field K] {h : ℕ}

/-- Coordinates on the formal graph in one extra scalar parameter. -/
noncomputable def differenceCoordinates (c : I → K) : I ⊕ I → MvPolynomial (Option I) K :=
  Sum.elim (fun i => X (some i)) (fun i => X none * (X (some i) - C (c i)))

/-- Evaluate the formal output variables at the parametrization, preserving the extra
variable as coordinate zero. -/
noncomputable def liftParametrization (Y : I → MvPolynomial (Fin h) K) :
    MvPolynomial (Option I) K →ₐ[K] MvPolynomial (Fin (h+1)) K :=
  aeval (fun o => o.elim (X 0) (fun i => rename Fin.succ (Y i)))

/-- Realized graph coordinates in the `h + 1` parameters. -/
noncomputable def realizedDifferences (Y : I → MvPolynomial (Fin h) K) (c : I → K) :
    I ⊕ I → MvPolynomial (Fin (h+1)) K := liftParametrization Y ∘ differenceCoordinates c

private theorem lifted_substitute (Y : I → MvPolynomial (Fin h) K) (q : MvPolynomial I K) :
    aeval (fun i => rename Fin.succ (Y i)) q = rename Fin.succ (aeval Y q) := by
  rw [← comp_aeval]; rfl

/-- An equation nonzero at the target expresses the new parameter in the graph algebra. -/
theorem parameter_mem_graph (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (q : MvPolynomial I K) (hq : aeval Y q = 0) (hc : eval c q ≠ 0) :
    X (0 : Fin (h+1)) ∈ adjoin K (Set.range (realizedDifferences Y c)) := by
  let S := adjoin K (Set.range (realizedDifferences Y c))
  let y (i) := rename Fin.succ (Y i)
  have hy (i) : y i ∈ S := by
    have h := subset_adjoin (R := K) (Set.mem_range_self (f := realizedDifferences Y c) (.inl i))
    simpa [realizedDifferences, liftParametrization, differenceCoordinates, y, S] using h
  have hd (i) : X 0 * (y i - C (c i)) ∈ S := by
    have h := subset_adjoin (R := K) (Set.mem_range_self (f := realizedDifferences Y c) (.inr i))
    simpa [realizedDifferences, liftParametrization, differenceCoordinates, y, S] using h
  have ht (p : MvPolynomial I K) : X 0 * (aeval y p - C (eval c p)) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C x => simp
    | add p q hp hq =>
      simp only [map_add, add_sub_add_comm, mul_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X, eval_X]
      convert! S.add_mem (S.mul_mem hp (hy i)) (S.mul_mem (S.algebraMap_mem (eval c p)) (hd i))
        using 1
      change _ = _ + C (eval c p) * _
      ring
  have h0 : aeval y q = 0 := by rw [lifted_substitute, hq, map_zero]
  have he := S.mul_mem (S.algebraMap_mem (-(eval c q)⁻¹)) (ht q)
  rw [h0, zero_sub, mul_neg] at he
  change C (-(eval c q)⁻¹) * -(X 0 * C (eval c q)) ∈ S at he
  simpa [mul_left_comm, ← map_mul, hc] using he

/-- The formal graph functions have degree at most two in the parameter and outputs. -/
theorem differenceCoordinates_degree (c : I → K) (i : I ⊕ I) :
    (differenceCoordinates c i).totalDegree ≤ 2 := by
  cases i with
  | inl i => simp [differenceCoordinates]
  | inr i =>
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]
    have hd := totalDegree_sub_C_le (X (some i) : MvPolynomial (Option I) K) (c i)
    rw [totalDegree_X] at hd
    omega

/-- The realized coordinates have degree at most `d + 1` in the parameters. -/
theorem realizedDifferences_degree {d : ℕ} (Y : I → MvPolynomial (Fin h) K)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (c : I → K) (i : I ⊕ I) :
    (realizedDifferences Y c i).totalDegree ≤ d+1 := by
  cases i with
  | inl i =>
    simpa only [realizedDifferences, Function.comp_apply, differenceCoordinates, Sum.elim_inl,
      liftParametrization, aeval_X, Option.elim_some] using
      ((totalDegree_rename_le Fin.succ (Y i)).trans ((hY i).trans (Nat.le_succ d)))
  | inr i =>
    simp only [realizedDifferences, Function.comp_apply, differenceCoordinates, Sum.elim_inr,
      liftParametrization, map_mul, map_sub, aeval_X, aeval_C, algebraMap_eq, Option.elim_some,
      Option.elim_none]
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    apply Nat.add_le_add_right
    apply (totalDegree_sub ..).trans
    simpa using (totalDegree_rename_le Fin.succ (Y i)).trans (hY i)

/-- Substituting polynomials of degree at most `b` multiplies total degree by at most `b`. -/
theorem substitute_degree {V W : Type*} {b : ℕ} (f : V → MvPolynomial W K)
    (hf : ∀ i, (f i).totalDegree ≤ b) (q : MvPolynomial V K) :
    (aeval f q).totalDegree ≤ b*q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * b := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ b*q.totalDegree := by
      rw [← Finset.sum_mul, Nat.mul_comm b]
      exact Nat.mul_le_mul_right _ (le_totalDegree ha)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchDegreeExtraction.lean
section

/-! # Extracting a bounded separating equation from a monic relation

Expand the relation in the extra graph parameter and take the coefficient indexed by its
monic degree. At the target every scaled difference vanishes, so this coefficient is one.
At the parameter image the whole relation vanishes, so the coefficient is identically zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K : Type*} [Field K] [Fintype I] {h m : ℕ}

private theorem split_rename (p : MvPolynomial (Fin h) K) :
    finSuccEquiv K h (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

omit [Fintype I] in
private theorem split_realization (Y : I → MvPolynomial (Fin h) K) (p : MvPolynomial (Option I) K) :
    (optionEquivLeft K I p).map (aeval Y).toRingHom =
      finSuccEquiv K h (liftParametrization Y p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [liftParametrization, finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp]
    congr 1
    cases i <;> simp [liftParametrization, finSuccEquiv_X_zero, split_rename]

private noncomputable def targetMap (c : I → K) : MvPolynomial (Option I) K →+* Polynomial K :=
  (Polynomial.mapRingHom (eval c)).comp (optionEquivLeft K I).toRingHom

omit [Fintype I] in
private theorem target_coordinates (c : I → K) (i : I ⊕ I) :
    targetMap c (differenceCoordinates c i) = Polynomial.C (Sum.elim c (fun _ => 0) i) := by
  cases i <;> simp [targetMap, differenceCoordinates, Polynomial.coe_mapRingHom]

private theorem target_sum (c : I → K) (a : I ⊕ I → K) :
    targetMap c (∑ i, a i • differenceCoordinates c i) =
      Polynomial.C (∑ i, a i * Sum.elim c (fun _ => 0) i) := by
  simp only [smul_eq_C_mul, map_sum, map_mul, target_coordinates]
  apply Finset.sum_congr rfl
  intro i _
  simp [targetMap, Polynomial.coe_mapRingHom]

omit [Fintype I] in
private theorem target_relation (c : I → K) (Q : Fin m → MvPolynomial (Option I) K)
    (b : Fin m → K) (hb : ∀ i, targetMap c (Q i) = Polynomial.C (b i))
    (p : MvPolynomial (Fin (m+1)) K) :
    targetMap c (aeval (Fin.cons (X none) Q) p) = (finSuccEquiv K m p).map (eval b) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [targetMap, finSuccEquiv_apply, Polynomial.coe_mapRingHom]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [targetMap, finSuccEquiv_X_zero, Polynomial.coe_mapRingHom]
    · simpa [finSuccEquiv_X_succ] using hb k

/-- A monic relation in linear combinations of the realized graph coordinates gives a
separating equation of at most twice its total degree, taking value exactly one at the target. -/
theorem extract_separator (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (Q : Fin m → MvPolynomial (Fin (h+1)) K) (U : MvPolynomial (Fin (m+1)) K)
    (hQ : ∀ i, Q i ∈ Submodule.span K (Set.range (realizedDifferences Y c)))
    (hmon : (finSuccEquiv K m U).Monic) (hz : aeval (Fin.cons (X 0) Q) U = 0) :
    ∃ f : MvPolynomial I K, f.totalDegree ≤ 2*U.totalDegree ∧ aeval Y f = 0 ∧ eval c f = 1 := by
  classical
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hQ i)
  let Q' (j : Fin m) := ∑ i, a j i • differenceCoordinates c i
  let S : Fin (m+1) → MvPolynomial (Option I) K := Fin.cons (X none) Q'
  let P := aeval S U
  let k := (finSuccEquiv K m U).natDegree
  have hQ' (j) : liftParametrization Y (Q' j) = Q j := by
    simpa only [Q', map_sum, map_smul, realizedDifferences, Function.comp_apply] using ha j
  have hS : (fun i => liftParametrization Y (S i)) = Fin.cons (X 0) Q := by
    funext i
    refine Fin.cases ?_ (fun j => hQ' j) i
    simp [S, liftParametrization]
  have hP : liftParametrization Y P = 0 := by
    change liftParametrization Y (aeval S U) = 0
    rw [← AlgHom.comp_apply, comp_aeval, hS, hz]
  let b (j : Fin m) := ∑ i, a j i * Sum.elim c (fun _ => 0) i
  have hb (j) : targetMap c (Q' j) = Polynomial.C (b j) := target_sum c (a j)
  have hPdeg : P.totalDegree ≤ 2*U.totalDegree := by
    apply substitute_degree
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [S]
    · exact totalDegree_finsetSum_le fun u _ =>
        (totalDegree_smul_le ..).trans (differenceCoordinates_degree c u)
  refine ⟨(optionEquivLeft K I P).coeff k, (totalDegree_coeff_optionEquivLeft_le K I P k).trans hPdeg,
    ?_, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) (split_realization Y P)
    rw [hP, map_zero, Polynomial.coeff_zero, Polynomial.coeff_map] at h
    exact h
  · have h := congrArg (fun p => Polynomial.coeff p k) (target_relation c Q' b hb U)
    change ((optionEquivLeft K I P).map (eval c)).coeff k =
      ((finSuccEquiv K m U).map (eval b)).coeff k at h
    simpa [Polynomial.coeff_map, k, hmon.coeff_natDegree] using h

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchRecordsQuery.lean
section

/-! # Comparing padded query records and counting each ordered parse once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n m : ℕ}

/-- The list of records emits one key per slot, with a single dummy key for every
internal node. -/
def keys (rs : List (GrammarLabel V H n)) : Multiset (Option V) :=
  (rs.map terminal : List (Option V))

/-- The preorder encoding produces exactly one dummy for each internal node and the
multiset of the actual terminal variables with all repetitions. -/
theorem keys_encode (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    keys (encode d h p) =
      Multiset.replicate d.val none + (p.leaves : Multiset V).map some := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k+1,hk⟩
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        rw [encode]
        simp only [keys, List.map_cons, List.map_append, terminal, OrderedParse.leaves]
        change none ::ₘ (keys L + keys R) =
          Multiset.replicate (k+1) none + ((l.leaves : Multiset V) + r.leaves).map some
        have hl := ih _ (leftDegree_lt d b) i l
        have hr := ih _ (rightDegree_lt d b) j r
        change keys L = Multiset.replicate b.val none + _ at hl
        change keys R = Multiset.replicate (k-b.val) none + _ at hr
        have split : b.val + (k-b.val) = k := by have := b.isLt; omega
        have hrep : Multiset.replicate k (none : Option V) =
            Multiset.replicate b.val none + Multiset.replicate (k-b.val) none :=
          (congrArg (fun z => Multiset.replicate z none) split.symm).trans
            (Multiset.replicate_add ..)
        rw [hl, hr, Multiset.replicate_succ, Multiset.cons_add, Multiset.map_add, hrep]
        congr 1
        ac_rfl

/-- Padded comparison against the requested variables. Both sides contain one key for
each of the `2m−1` slots when the query has the prescribed degree. -/
def Matches (d : Fin n) (q : Fin m → V) (rs : List (GrammarLabel V H n)) : Prop :=
  keys rs = Multiset.replicate d.val none + (List.ofFn q : Multiset V).map some

/-- The comparison can be implemented by sorting both key blocks and testing equality. -/
theorem matches_iff_sorted [LinearOrder (Option V)] (d : Fin n) (q : Fin m → V)
    (rs : List (GrammarLabel V H n)) :
    Matches d q rs ↔ (keys rs).sort (· ≤ ·) =
      (Multiset.replicate d.val none + (List.ofFn q : Multiset V).map some).sort (· ≤ ·) := by
  constructor
  · exact congrArg (fun s : Multiset (Option V) => s.sort (· ≤ ·))
  · intro he
    have := congrArg (fun xs : List (Option V) => (xs : Multiset (Option V))) he
    simpa only [Matches, Multiset.sort_eq] using this

/-- For an encoded tree the padded-key comparison is exactly the leaf assignment
condition of the coefficient query. -/
theorem matches_encode_iff (d : Fin n) (h : H) (p : OrderedParse V H d.val) (q : Fin m → V) :
    Matches d q (encode d h p) ↔ Nonempty (LeafBijection p.leaves q) := by
  rw [Matches, keys_encode, add_right_inj, LeafBijection.nonempty_iff]
  exact (Multiset.map_injective (Option.some_injective _)).eq_iff

/-- Ordered parse choices for a paired variable query are in bijection with the accepted
preorder blocks. Equality of variables includes the queried position, making the assignment
of the leaves to positions unique. -/
noncomputable def queryEquiv (d : Fin n) (h : H) (x : Fin m → Bool) :
    ParseChoice H d x ≃ {rs : List (GrammarLabel (Fin m × Bool) H n) //
      Valid d h rs ∧ Matches d (fun i => (i, x i)) rs} := by
  classical
  let f := fun a : ParseChoice H d x =>
    (⟨encode d h a.1, encode_valid d h a.1,
      (matches_encode_iff ..).mpr ⟨a.2⟩⟩ :
      {rs : List (GrammarLabel (Fin m × Bool) H n) //
        Valid d h rs ∧ Matches d (fun i => (i, x i)) rs})
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p, bp⟩ ⟨q, bq⟩ he
    have hpq := encode_injective d h (congrArg Subtype.val he)
    change p = q at hpq
    subst q
    have := LeafBijection.subsingleton_of_injective p.leaves (q := fun i => (i, x i))
      fun _ _ he => congrArg Prod.fst he
    rw [Subsingleton.elim bp bq]
  · rintro ⟨rs, hvalid, hmatch⟩
    obtain ⟨p, rfl, _⟩ := existsUnique_encode_of_valid hvalid
    obtain ⟨b⟩ := (matches_encode_iff ..).mp hmatch
    exact ⟨⟨p, b⟩, rfl⟩

/-- The bijection sends each counted parse to its actual preorder records. -/
theorem queryEquiv_apply (d : Fin n) (h : H) (x : Fin m → Bool) (p : ParseChoice H d x) :
    (queryEquiv d h x p).val = encode d h p.1 := rfl

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchBitsQuery.lean
section

/-! # Bijection of bit assignments with the parses counted by a coefficient query -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {m g n : ℕ}

/-- Decode each fixed-size record in a guessed list. A malformed record rejects the entire
list. -/
def readBlock (m g n : ℕ) (bs : List (BitSlot (recordWidth m g n) → Bool)) :
    Option (List (GrammarLabel (Fin m × Bool) (Fin g) n)) :=
  bs.mapM (fun b => unpack m g n (fieldsOfBits b))

/-- Successful word decoding permits precisely the canonical bit encodings, slot by slot. -/
theorem readBlock_eq_some_iff {bs : List (BitSlot (recordWidth m g n) → Bool)}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    readBlock m g n bs = some rs ↔ bs = rs.map packBits := by
  induction bs generalizing rs with
  | nil => cases rs <;> simp [readBlock]
  | cons b bs ih =>
    rw [readBlock, List.mapM_cons]
    change ((unpack m g n (fieldsOfBits b)).bind (fun t =>
      (readBlock m g n bs).bind (fun ts => some (t :: ts)))) = some rs ↔ _
    simp only [Option.bind_eq_some_iff, unpack_bits_iff, ih, Option.some.injEq]
    constructor
    · rintro ⟨t, rfl, ts, rfl, rfl⟩
      rfl
    · cases rs with
      | nil => simp
      | cons t ts =>
        rintro he
        obtain ⟨hb, hbs⟩ := List.cons.inj he
        exact ⟨t, hb, ts, hbs, rfl⟩

/-- The complete test on a fixed-length block of bit guesses. The same dummy-padded
multiset comparison is used for all tree shapes. -/
def CheckedBits (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) : Prop :=
  ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs ∧
    Matches d (fun i => (i,x i)) rs

/-- The raw bits in the physical slot of an ordered tree. -/
def treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool :=
  fun i => packBits ((encode d h p)[i.val]'((encode_length d h p).symm ▸ i.isLt))

/-- As a list the guessed block has exactly the bits of the preorder records. -/
theorem ofFn_treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    List.ofFn (treeBits d h p) = (encode d h p).map packBits := by
  apply List.ext_getElem
  · simp [encode_length]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, treeBits]

/-- Guessing all `(2d−1)(2+6w)` node bits and enforcing the local and padded-leaf checks
counts each parse choice exactly once, including in positive characteristic. Here the
degree is one more than the layer `d.val`. -/
noncomputable def queryBitsEquiv (d : Fin n) (h : Fin g) (x : Fin m → Bool) :
    ParseChoice (Fin g) d x ≃
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} := by
  classical
  let f (a : ParseChoice (Fin g) d x) :
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} :=
    ⟨treeBits d h a.1, encode d h a.1, readBlock_eq_some_iff.mpr (ofFn_treeBits d h a.1),
      (queryEquiv d h x a).property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    apply (queryEquiv d h x).injective
    apply Subtype.ext
    have he : treeBits d h a.1 = treeBits d h b.1 := congrArg Subtype.val e
    have hl : List.ofFn (treeBits d h a.1) = List.ofFn (treeBits d h b.1) := congrArg _ he
    rw [ofFn_treeBits, ofFn_treeBits] at hl
    exact Option.some.inj ((readBlock_eq_some_iff.mpr rfl).symm.trans (readBlock_eq_some_iff.mpr hl))
  · rintro ⟨bs, rs, hread, hvalid, hmatch⟩
    obtain ⟨a, ha⟩ := (queryEquiv d h x).surjective ⟨rs, hvalid, hmatch⟩
    have he : encode d h a.1 = rs := congrArg Subtype.val ha
    refine ⟨a, Subtype.ext ?_⟩
    apply List.ofFn_injective
    change List.ofFn (treeBits d h a.1) = List.ofFn bs
    rw [ofFn_treeBits, he, readBlock_eq_some_iff.mp hread]

/-- The forward map in the bit-level bijection is the preorder bit array. -/
theorem queryBitsEquiv_apply (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (p : ParseChoice (Fin g) d x) : (queryBitsEquiv d h x p).val = treeBits d h p.1 := rfl

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchCheckPacked.lean
section

/-! # Executable packed parse-block validation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {m g n : ℕ}

/-- Decode each fixed-width record and reject the entire block on a range or padding failure. -/
def unpackRows (m g n : ℕ) : List Fields → Option (List (GrammarLabel (Fin m × Bool) (Fin g) n))
  | [] => some []
  | a :: as => match unpack m g n a, unpackRows m g n as with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- A decoded block recovers exactly the raw records, including every unused field. -/
theorem unpackRows_eq_some_iff {raw : List Fields}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    unpackRows m g n raw = some rs ↔ raw = rs.map pack := by
  induction raw generalizing rs with
  | nil => cases rs <;> simp [unpackRows]
  | cons a as ih =>
    cases h : unpack m g n a with
    | none =>
      cases rs with
      | nil => simp [unpackRows, h]
      | cons t ts =>
        have ne : a ≠ pack t := fun he => by rw [he, unpack_pack] at h; contradiction
        simp [unpackRows, h, ne]
    | some t =>
      have ha := (unpack_eq_some_iff.mp h).symm
      cases ht : unpackRows m g n as with
      | none =>
        cases rs with
        | nil => simp [unpackRows, h, ht]
        | cons v vs =>
          have ne : as ≠ vs.map pack := fun he => by rw [ih.mpr he] at ht; contradiction
          simp [unpackRows, h, ht, ne]
      | some ts =>
        have he := (ih.mp ht).symm
        cases rs with
        | nil => simp [unpackRows, h, ht]
        | cons v vs =>
          simp only [unpackRows, h, ht, List.map_cons,
            Option.some.injEq, List.cons.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨ha.symm, he.symm⟩
          · rintro ⟨hav, has⟩
            exact ⟨Option.some.inj (h.symm.trans (unpack_eq_some_iff.mpr hav)),
              Option.some.inj (ht.symm.trans (ih.mpr has))⟩

/-- Validate a guessed block, with all field, interval, address and root checks. -/
def checkPacked (m : ℕ) (d : Fin n) (h : Fin g) (raw : List Fields) : Bool :=
  (unpackRows m g n raw).any (check d h)

/-- Acceptance is exactly the existence of a valid parse block with these raw records. -/
theorem checkPacked_iff (m : ℕ) (d : Fin n) (h : Fin g) (raw : List Fields) :
    checkPacked m d h raw = true ↔
      ∃ rs : List (GrammarLabel (Fin m × Bool) (Fin g) n), raw = rs.map pack ∧ Valid d h rs := by
  rw [checkPacked, Option.any_eq_true]
  simp only [unpackRows_eq_some_iff, check_iff_valid]

end ParseRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ResidueJetChange.lean
section

/-!
# Reparametrizing the top coefficient of a differential jet

At characteristic `p` a jet substitution with zero constant coefficient
transforms the coefficient of degree `p−1` of a differential by the
`p`-th power of the linear coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Polynomial

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem top_monomial_change (T : K[X]) (hT : T.coeff 0 = 0) (j : ℕ) :
    (T ^ j * T.derivative).coeff (p - 1) =
      if j = p - 1 then (T.coeff 1) ^ p else 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hd : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rcases lt_trichotomy j (p - 1) with hj | rfl | hj
  · rw [ite_eq_right hj.ne]
    have hn : ((j+1 : ℕ) : K) ≠ 0 := by
      intro hj0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega : j+1 < p)
        ((CharP.cast_eq_zero_iff K p _).mp hj0)
    have h := coeff_derivative (T ^ (j+1)) (p-1)
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hd, CharP.cast_eq_zero K p, mul_zero, derivative_pow, Nat.add_sub_cancel,
      mul_assoc, coeff_C_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_left rfl, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    have hB : (X * B).coeff 1 = B.coeff 0 := by simp
    rw [hB, coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, coeff_derivative, hB]
    simp [← pow_succ, hd]
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_right hj.ne', mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right hj.not_ge]

/-- Substituting a local parameter in a differential preserves its top jet coefficient
up to the Frobenius of the Jacobian, even for a nonlinear substitution. -/
theorem top_jet_change (P T : K[X]) (hT : T.coeff 0 = 0) :
    ((P.comp T) * T.derivative).coeff (p - 1) = P.coeff (p-1) * (T.coeff 1)^p := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [add_mul, hP, hQ]
  | monomial j a =>
    rw [monomial_comp, mul_assoc, coeff_C_mul, top_monomial_change p T hT, coeff_monomial]
    by_cases h : j = p - 1 <;> simp [h]

end Residue

end BorderVNP
end Computability
end OAI

end
