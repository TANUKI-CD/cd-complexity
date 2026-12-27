-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.RAMTapeCeilLogCost
import OAI.Computability.VPVNP.RAMSortPulse
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Data.List.OfFn
import OAI.Computability.VPVNP.LinearNormalizationTower

-- OAI/Computability/VPVNP/RAMSortCorrect.lean
section

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

private def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl

private theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl

private theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl

private theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega

private theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- The network sorts every Boolean block into a single run of zeros and a
single run of ones in the requested order. -/
theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]

private theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)

/-- Batcher's ascending network sorts the entire block. -/
theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))

/-- Odd-numbered intermediate blocks are sorted in descending order. -/
theorem sort_antitone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Antitone (sort b false x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b false x j ≤ a)
  have hmap := sort_map cut (cut_mono _) b false x
  obtain ⟨k, _, hbits⟩ := sort_bits b false (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hi.mpr (lt_of_le_of_lt hij hj)

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortPerm.lean
section

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- In wire order, joining two contiguous blocks concatenates their record lists. -/
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]

private theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]

variable [LinearOrder α]

/-- A single parallel comparison layer preserves all input records. -/
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega

/-- A merge phase preserves the multiset of records of the input block. -/
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))

/-- The full network preserves every record and its multiplicity. -/
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortLayers.lean
section

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

private theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

@[simp] theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]

@[simp] theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

private theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [ite_eq_left (by have := Nat.two_pow_pos k; omega)]

private theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    ite_eq_right (by omega)]

/-- A phase of addressed layers acts on every aligned block exactly as
`merge`, when that block has the indicated common direction. -/
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

/-- Every phase produces a recursively sorted block, ascending for even
block numbers and descending for odd ones. -/
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]

/-- Run the network on a specified array width, with the requested direction
for its final merge. Earlier phases use their ordinary alternating directions. -/
def runSort : ℕ → Bool → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | a + 1, up, x => runStrides (a + 1) (fun _ ↦ up) (runPhases a x)

/-- Restricting the globally addressed execution to the first finite block
recovers Batcher's network in either requested direction. -/
theorem block_runSort (a : ℕ) (up : Bool) (x : ℕ → α) :
    block a 0 (runSort a up x) = sort a up (block a 0 x) := by
  cases a with
  | zero => rfl
  | succ a =>
    rw [runSort, block_runStrides _ _ _ _ _ (fun _ _ ↦ rfl), sort]
    congr 1
    apply eq_of_halves <;> simp [block_runPhases]

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMRecordIndex.lean
section

/-!
# Row-major indices for grouped transcript records

The initial record array of Lemma 10.1 has one fixed-width block per group.
Flattening those blocks reads the global array in increasing address order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Reading consecutive aligned blocks enumerates exactly the entries of the large block. -/
theorem flatten_ofFn_blocks (h d : ℕ) (x : ℕ → α) :
    (List.ofFn fun v : Fin (2 ^ d) ↦ List.ofFn (block h v.val x)).flatten =
      List.ofFn (block (h + d) 0 x) := by
  have hs : 2 ^ (h + d) = 2 ^ d * 2 ^ h := by rw [Nat.add_comm, Nat.pow_add]
  rw [List.ofFn_congr hs, List.ofFn_mul]
  simp only [block, Nat.zero_mul, Nat.zero_add]
  rfl

/-- Look up a slot in the flattened array by its group index and within-group offset. -/
theorem getElem?_flatten_rect {rows : List (List α)} {W : ℕ}
    (hw : ∀ r ∈ rows, r.length = W) {v j : ℕ} (hv : v < rows.length) (hj : j < W) :
    rows.flatten[v * W + j]? = rows[v][j]? := by
  induction rows generalizing v with
  | nil => simp at hv
  | cons r rows ih =>
    have hr : r.length = W := hw r (by simp)
    cases v with
    | zero =>
      simpa only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := r) (l₂ := rows.flatten) (i := j) (hr ▸ hj))
    | succ v =>
      have hv' : v < rows.length := by simpa using hv
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by omega), hr]
      rw [show v * W + W + j - W = v * W + j by omega]
      exact ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) hv'

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortReplay.lean
section

/-!
# Local replay of the distributed sorting layers

A site keeps its current records and reads the matching site's send field
only at a cross-site stride. The local check at every such layer compares
its outgoing field with its own pre-comparison block. For a fixed input all
send fields are uniquely determined by these checks, and the final records
at each site agree with the globally addressed bitonic network.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- One comparator layer in an array with `2^b` positions. -/
@[ext] structure Stage (b : ℕ) where
  /-- Bitonic merge phase exponent, whose bit in the global wire index selects the comparison
  direction. -/
  phase : ℕ
  /-- Bit position toggled in the wire index to find its comparator partner in this layer. -/
  stride : ℕ
  stride_lt : stride < phase
  phase_le : phase ≤ b
  deriving DecidableEq

/-- The last `k` layers of phase `a`, in the order of execution. -/
def strides (b a : ℕ) (ha : a ≤ b) : (k : ℕ) → k ≤ a → List (Stage b)
  | 0, _ => []
  | k + 1, hk => ⟨a, k, hk, ha⟩ :: strides b a ha k (Nat.le_of_succ_le hk)

/-- All layers in phases one through `a` of a fixed-width array. -/
def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Stage b)
  | 0, _ => []
  | a + 1, ha => phases b a (Nat.le_of_succ_le ha) ++ strides b (a+1) ha (a+1) le_rfl

variable {α : Type*}

private def evaluate [LinearOrder α] {b : ℕ} (layers : List (Stage b)) (x : ℕ → α) : ℕ → α :=
  layers.foldl (fun state s ↦ comparatorLayer s.stride (phaseDirection s.phase) state) x

private theorem evaluate_strides [LinearOrder α] (b a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    (x : ℕ → α) :
    evaluate (strides b a ha k hk) x = runStrides k (phaseDirection a) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change evaluate (strides b a ha k _) (comparatorLayer k (phaseDirection a) x) = _
    rw [ih, runStrides]

private theorem evaluate_phases [LinearOrder α] (b a : ℕ) (ha : a ≤ b) (x : ℕ → α) :
    evaluate (phases b a ha) x = runPhases a x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [phases, evaluate, List.foldl_append]
    change evaluate (strides b (a+1) ha _ _) (evaluate (phases b a _) x) = _
    rw [ih, evaluate_strides, runPhases]

variable {h d : ℕ}

/-- Exactly one block is sent by each site on a cross-site layer. A local
layer has a unique empty field since its domain `h ≤ s.stride` is empty. -/
abbrev Sends (h d : ℕ) (s : Stage (h+d)) (α : Type*) :=
  h ≤ s.stride → Fin (2 ^ d) → Wires h α

/-- Chronologically arranged outgoing fields. Each receive is addressed to
the corresponding field of its partner site. -/
def Fields (h d : ℕ) (α : Type*) : List (Stage (h+d)) → Type _
  | [] => PUnit
  | s :: ss => Sends h d s α × Fields h d α ss

/-- Arithmetic address of the unique sender supplying this entire block. -/
def sourceSite (s : Stage (h+d)) (hc : h ≤ s.stride) (v : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨partner (s.stride - h) v, partner_lt v.isLt (by have := s.stride_lt; have := s.phase_le; omega)⟩

variable [LinearOrder α]

/-- Update one site's block. Internal strides read both records locally.
Cross-site strides read the partner's outgoing block at the same offset. -/
def localLayer (s : Stage (h+d)) (send : Sends h d s α) (v : Fin (2 ^ d))
    (current : Wires h α) (i : Fin (2 ^ h)) : α :=
  let g := v.val * 2 ^ h + i.val
  let other := if hc : h ≤ s.stride then send hc (sourceSite s hc v) i
    else current ⟨partner s.stride i, partner_lt i.isLt (Nat.lt_of_not_ge hc)⟩
  if g < partner s.stride g then lower (phaseDirection s.phase g) (current i) other
  else upper (phaseDirection s.phase g) other (current i)

/-- Sending the actual pre-comparison records produces the same local block
as the XOR comparator layer. -/
theorem localLayer_block (s : Stage (h+d)) (x : ℕ → α) (v : Fin (2 ^ d)) :
    localLayer s (fun _ u ↦ block h u.val x) v (block h v.val x) =
      block h v.val (comparatorLayer s.stride (phaseDirection s.phase) x) := by
  funext i
  by_cases hc : h ≤ s.stride
  · simp only [localLayer, hc, dite_true, block, comparatorLayer, sourceSite,
      partner_cross v.val i.isLt hc]
  · simp only [localLayer, hc, dite_false, block, comparatorLayer,
      partner_local v.val i.isLt (Nat.lt_of_not_ge hc)]

/-- All outgoing fields agree with this site's computed records. -/
def checks (v : Fin (2 ^ d)) :
    (ss : List (Stage (h+d))) → Fields h d α ss → Wires h α → Prop
  | [], _, _ => True
  | s :: ss, fields, current =>
    (∀ hc, fields.1 hc v = current) ∧ checks v ss fields.2 (localLayer s fields.1 v current)

/-- The site's final records, computed only from its local input and the
cross-site receive fields. -/
def replay (v : Fin (2 ^ d)) :
    (ss : List (Stage (h+d))) → Fields h d α ss → Wires h α → Wires h α
  | [], _, current => current
  | s :: ss, fields, current => replay v ss fields.2 (localLayer s fields.1 v current)

/-- The actual pre-comparison blocks sent throughout a sequence of layers. -/
def actual : (ss : List (Stage (h+d))) → (ℕ → α) → Fields h d α ss
  | [], _ => PUnit.unit
  | s :: ss, x => (fun _ v ↦ block h v.val x,
      actual ss (comparatorLayer s.stride (phaseDirection s.phase) x))

theorem checks_actual (ss : List (Stage (h+d))) (x : ℕ → α) (v : Fin (2 ^ d)) :
    checks v ss (actual ss x) (block h v.val x) := by
  induction ss generalizing x with
  | nil => trivial
  | cons s ss ih =>
    simp only [checks, actual, localLayer_block]
    exact ⟨fun _ ↦ trivial, ih _⟩

/-- The local send checks determine the entire exchange transcript uniquely. -/
theorem fields_eq_actual (ss : List (Stage (h+d))) (fields : Fields h d α ss) (x : ℕ → α)
    (hc : ∀ v, checks v ss fields (block h v.val x)) : fields = actual ss x := by
  induction ss generalizing x with
  | nil => cases fields; rfl
  | cons s ss ih =>
    rcases fields with ⟨f, fs⟩
    have hhead : f = fun _ v ↦ block h v.val x := funext fun h ↦ funext fun v ↦ (hc v).1 h
    subst f
    simp only [checks, localLayer_block] at hc
    exact Prod.ext rfl (ih fs _ (fun v ↦ (hc v).2))

private theorem replay_actual (ss : List (Stage (h+d))) (x : ℕ → α) (v : Fin (2 ^ d)) :
    replay v ss (actual ss x) (block h v.val x) = block h v.val (evaluate ss x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [replay, actual, localLayer_block]
    exact ih _

/-- A locally accepted exchange reconstructs the correct globally sorted
records at every site. -/
theorem replay_phases (fields : Fields h d α (phases (h+d) (h+d) le_rfl)) (x : ℕ → α)
    (hc : ∀ v, checks v _ fields (block h v.val x)) (v : Fin (2 ^ d)) :
    replay v _ fields (block h v.val x) = block h v.val (runPhases (h+d) x) := by
  rw [fields_eq_actual _ _ x hc, replay_actual, evaluate_phases]

/-- For fixed records there is exactly one assignment of cross-site send fields. -/
theorem existsUnique_fields (ss : List (Stage (h+d))) (x : ℕ → α) :
    ∃! fields : Fields h d α ss, ∀ v, checks v ss fields (block h v.val x) :=
  ⟨actual ss x, checks_actual ss x, fun fields hc ↦ fields_eq_actual ss fields x hc⟩

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortFieldIndex.lean
section

/-!
# Sorting stages and the physical exchange fields

In Lemma 10.1 of *VP and VNP differ over every field*, the stride exponent
determines whether a comparison needs an exchange. Every such stage has its
own field at each site, and its addressed record partner is precisely the
site partner designated by that field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The physical fields index exactly the stages with stride at least the
site block width. Physical steps increase as the stride decreases. -/
def crossStageEquiv (h d : ℕ) : RAMLayout.Layer d ≃ {s : Stage (h + d) // h ≤ s.stride} where
  toFun s :=
    ⟨⟨h + s.phase + 1, h + s.siteBit, by
        unfold RAMLayout.Layer.siteBit
        omega, by have := s.phase_lt; omega⟩, Nat.le_add_right ..⟩
  invFun s :=
    ⟨s.val.phase - h - 1, s.val.phase - s.val.stride - 1,
      by have := s.val.phase_le; have := s.val.stride_lt; have := s.property; omega,
      by have := s.val.stride_lt; have := s.property; omega⟩
  left_inv s := by
    apply RAMLayout.Layer.ext
    · dsimp
      omega
    · dsimp [RAMLayout.Layer.siteBit]
      have := s.step_le
      omega
  right_inv s := by
    rcases s with ⟨⟨a, j, hja, hab⟩, hj⟩
    change h ≤ j at hj
    apply Subtype.ext
    apply Stage.ext <;> dsimp [RAMLayout.Layer.siteBit] <;> omega

/-- The record address in a nonlocal comparator, decoded from its field,
has the same offset at the designated peer site. -/
theorem crossStage_partner {h d : ℕ} (s : {s : Stage (h + d) // h ≤ s.stride})
    (v : Fin (2 ^ d)) (i : Fin (2 ^ h)) :
    partner s.val.stride (v.val * 2 ^ h + i.val) =
      (((crossStageEquiv h d).symm s).partner v).val * 2 ^ h + i.val := by
  obtain ⟨l, rfl⟩ := (crossStageEquiv h d).surjective s
  simp only [Equiv.symm_apply_apply]
  exact l.record_partner v i

/-- The sender read during local replay is the peer specified by the physical field. -/
theorem sourceSite_eq_physical {h d : ℕ} (s : Stage (h + d)) (hc : h ≤ s.stride)
    (v : Fin (2 ^ d)) :
    sourceSite s hc v = ((crossStageEquiv h d).symm ⟨s, hc⟩).partner v := by
  have hs := (crossStageEquiv h d).apply_symm_apply ⟨s, hc⟩
  have hj := congrArg (fun t ↦ t.val.stride) hs
  let l := (crossStageEquiv h d).symm ⟨s, hc⟩
  change h + l.siteBit = s.stride at hj
  apply Fin.ext
  change partner (s.stride - h) v.val = partner l.siteBit v.val
  rw [← hj, Nat.add_sub_cancel_left]

@[simp] theorem mem_strides {b a k : ℕ} (ha : a ≤ b) (hk : k ≤ a) (s : Stage b) :
    s ∈ strides b a ha k hk ↔ s.phase = a ∧ s.stride < k := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hphase, hstride⟩)
      · exact ⟨rfl, Nat.lt_succ_self k⟩
      · exact ⟨hphase, Nat.lt_succ_of_lt hstride⟩
    · rintro ⟨hphase, hstride⟩
      by_cases h : s.stride = k
      · exact Or.inl (Stage.ext hphase h)
      · exact Or.inr ⟨hphase, by omega⟩

@[simp] theorem mem_phases {b a : ℕ} (ha : a ≤ b) (s : Stage b) :
    s ∈ phases b a ha ↔ s.phase ≤ a := by
  induction a with
  | zero => simp [phases]; have := s.stride_lt; omega
  | succ a ih =>
    rw [phases, List.mem_append, ih, mem_strides]
    have := s.stride_lt
    omega

theorem strides_nodup {b a k : ℕ} (ha : a ≤ b) (hk : k ≤ a) :
    (strides b a ha k hk).Nodup := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.nodup_cons]
    exact ⟨by simp, ih _⟩

/-- Phases one through `a` visit each of their stages exactly once. -/
theorem phases_nodup {b a : ℕ} (ha : a ≤ b) : (phases b a ha).Nodup := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases, List.nodup_append]
    refine ⟨ih _, strides_nodup _ _, ?_⟩
    intro s hs t ht he
    subst t
    have hprev := (mem_phases _ s).mp hs
    have hnext := ((mem_strides _ _ s).mp ht).1
    omega

/-- The full physical schedule includes every allowed `(phase, stride)`. -/
theorem mem_fullPhases {b : ℕ} (s : Stage b) : s ∈ phases b b le_rfl :=
  (mem_phases _ _).mpr s.phase_le

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortFieldEquiv.lean
section

/-!
# Identifying distributed sort transcripts with physical send fields

The chronological list of layer checks uses a dependent product of field
assignments. This product indexes exactly the sorting send fields allocated
by the physical layout, once at each cross-site layer and site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {h d : ℕ} {α : Type*}

private def bundle : (ss : List (Stage (h+d))) →
    (∀ s ∈ ss, Sends h d s α) → Fields h d α ss
  | [], _ => PUnit.unit
  | s :: ss, f => (f s (List.mem_cons_self ..),
      bundle ss (fun t ht ↦ f t (List.mem_cons_of_mem _ ht)))

private def lookup : (ss : List (Stage (h+d))) → Fields h d α ss →
    (∀ s ∈ ss, Sends h d s α)
  | [], _, _, hmem => False.elim (List.not_mem_nil hmem)
  | s :: ss, fields, t, ht =>
    if he : s = t then he ▸ fields.1
    else lookup ss fields.2 t ((List.mem_cons.mp ht).resolve_left (Ne.symm he))

private theorem lookup_bundle (ss : List (Stage (h+d)))
    (f : ∀ s ∈ ss, Sends h d s α) : lookup ss (bundle ss f) = f := by
  induction ss with
  | nil => funext s hs; exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
    funext t ht
    by_cases he : s = t
    · subst t; simp [lookup, bundle]
    · simp only [lookup, bundle, dite_eq_right he]
      rw [ih]

private theorem bundle_lookup (ss : List (Stage (h+d))) (hn : ss.Nodup)
    (fields : Fields h d α ss) : bundle ss (lookup ss fields) = fields := by
  induction ss with
  | nil => cases fields; rfl
  | cons s ss ih =>
    have hs := List.nodup_cons.mp hn
    rcases fields with ⟨f, fs⟩
    apply Prod.ext
    · simp [bundle, lookup]
    · change bundle ss (fun t ht ↦ lookup (s :: ss) (f, fs) t _) = fs
      have he : (fun t ht ↦ lookup (s :: ss) (f, fs) t (List.mem_cons_of_mem s ht)) =
          lookup ss fs := by
        funext t ht
        have hne : s ≠ t := fun e ↦ hs.1 (e ▸ ht)
        simp [lookup, hne]
      rw [he, ih hs.2]

/-- A duplicate-free schedule stores its indexed fields once each. -/
def fieldsOfStages (ss : List (Stage (h+d))) (hn : ss.Nodup) :
    (∀ s ∈ ss, Sends h d s α) ≃ Fields h d α ss where
  toFun := bundle ss
  invFun := lookup ss
  left_inv := lookup_bundle ss
  right_inv := bundle_lookup ss hn

/-- Reindex the sorting fields by their physical layer and source site. -/
private def physicalIndex (h d : ℕ) (α : Type*) :
    (RAMLayout.Layer d → Fin (2 ^ d) → Wires h α) ≃ (∀ s : Stage (h+d), Sends h d s α) where
  toFun fields s hc := fields ((crossStageEquiv h d).symm ⟨s, hc⟩)
  invFun fields l := fields ((crossStageEquiv h d) l).val ((crossStageEquiv h d) l).property
  left_inv fields := by funext l; simp
  right_inv fields := by
    funext s hc
    exact congrArg (fun z : {s : Stage (h+d) // h ≤ s.stride} ↦ fields z.val z.property)
      ((crossStageEquiv h d).apply_symm_apply ⟨s, hc⟩)

private def restrictIndex (ss : List (Stage (h+d))) (hall : ∀ s, s ∈ ss) :
    (∀ s : Stage (h+d), Sends h d s α) ≃ (∀ s ∈ ss, Sends h d s α) where
  toFun f s _ := f s
  invFun f s := f s (hall s)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection with the send blocks allocated in the paper's equation (10.1). -/
def physicalFieldsEquiv (h d : ℕ) (α : Type*) :
    (RAMLayout.Layer d → Fin (2 ^ d) → Wires h α) ≃
      Fields h d α (phases (h+d) (h+d) le_rfl) :=
  (physicalIndex h d α).trans ((restrictIndex _ mem_fullPhases).trans
    (fieldsOfStages _ (phases_nodup le_rfl)))

/-- Every physical sorting send slot is constrained by the local validator.
For any initial record array exactly one physical send assignment passes. -/
theorem existsUnique_physicalFields [LinearOrder α] (h d : ℕ) (x : ℕ → α) :
    ∃! send : RAMLayout.Layer d → Fin (2 ^ d) → Wires h α, ∀ v,
      checks v _ (physicalFieldsEquiv h d α send) (block h v.val x) := by
  let e := physicalFieldsEquiv h d α
  let ss := phases (h+d) (h+d) le_rfl
  refine ⟨e.symm (actual ss x), ?_, ?_⟩
  · change ∀ v, checks v ss (e (e.symm (actual ss x))) (block h v.val x)
    rw [e.apply_symm_apply]
    exact checks_actual ss x
  · intro send hc
    apply e.injective
    rw [e.apply_symm_apply]
    exact fields_eq_actual ss _ x hc

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortCostLayout.lean
section

/-!
# Loop bounds and word addresses for replaying a sorting stage

The validator enumerates the public phase and stride counters. It computes
each partner by a shift and xor, and computes the start of an incident
record field using a triangular layer number and a linear bit offset.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

@[simp] theorem length_strides {b a : ℕ} (ha : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    (strides b a ha k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [strides, ih]

/-- Exactly this many comparator layers are visited, regardless of the data. -/
@[simp] theorem length_phases {b : ℕ} (a : ℕ) (ha : a ≤ b) :
    (phases b a ha).length = (a + 1).choose 2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.length_append, ih, length_strides,
      Nat.choose_succ_succ (a + 1) 1, Nat.choose_one_right, Nat.add_comm]

/-- A straight-line calculation of addresses and routing flags. Input
registers and public constants are available before this calculation. -/
inductive IndexExpr
  | arg (x : ℕ)
  | add (a b : IndexExpr)
  | sub (a b : IndexExpr)
  | mul (a b : IndexExpr)
  | div (a b : IndexExpr)
  | mod (a b : IndexExpr)
  | xor (a b : IndexExpr)
  | shl (a b : IndexExpr)
  | shr (a b : IndexExpr)

/-- Evaluate a sorting address or routing expression using natural-number arithmetic, shifts,
and exclusive-or. -/
def IndexExpr.eval : IndexExpr → ℕ
  | .arg x => x
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .div a b => a.eval / b.eval
  | .mod a b => a.eval % b.eval
  | .xor a b => a.eval ^^^ b.eval
  | .shl a b => a.eval <<< b.eval
  | .shr a b => a.eval >>> b.eval

/-- Count one operation for every binary node of the routing expression, treating its given
arguments as available registers. -/
def IndexExpr.work : IndexExpr → ℕ
  | .arg _ => 0
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .xor a b | .shl a b | .shr a b =>
      a.work + b.work + 1

/-- Arithmetic expressions for the current index, its comparator partner,
and the direction bit of the phase. -/
def wireIndex (h site off : ℕ) : IndexExpr := .add (.shl (.arg site) (.arg h)) (.arg off)
/-- Comparator partner index obtained by toggling bit j of the global wire index formed from
the site and offset. -/
def wirePartner (h site off j : ℕ) : IndexExpr := .xor (wireIndex h site off) (.shl (.arg 1) (.arg j))
/-- Extract bit a of the global wire index to determine ascending or descending order in phase
a. -/
def directionBit (h site off a : ℕ) : IndexExpr :=
  .mod (.shr (wireIndex h site off) (.arg a)) (.arg 2)

@[simp] theorem wireIndex_eval (h site off : ℕ) :
    (wireIndex h site off).eval = site * 2 ^ h + off := by
  simp [wireIndex, IndexExpr.eval, Nat.shiftLeft_eq]

@[simp] theorem wirePartner_eval (h site off j : ℕ) :
    (wirePartner h site off j).eval = partner j (site * 2 ^ h + off) := by
  simp [wirePartner, IndexExpr.eval, Nat.shiftLeft_eq, partner]

@[simp] theorem directionBit_eval (h site off a : ℕ) :
    decide ((directionBit h site off a).eval = 0) = phaseDirection a (site * 2 ^ h + off) := by
  simp [directionBit, IndexExpr.eval, Nat.shiftRight_eq_div_pow, phaseDirection]

/-- Linear bit address of the first bit of a single five-word record. The
two direction fields at each cross layer immediately follow the two
eight-word successor fields. -/
def fieldStart (h w a j dir off : ℕ) : IndexExpr :=
  let p := IndexExpr.sub (.sub (.arg a) (.arg h)) (.arg 1)
  let step := IndexExpr.sub (.sub (.arg a) (.arg j)) (.arg 1)
  let ord := IndexExpr.add (.div (.mul p (.add p (.arg 1))) (.arg 2)) step
  let width := IndexExpr.mul (.mul (.shl (.arg 1) (.arg h)) (.arg 5)) (.arg w)
  .add (.add (.mul (.arg 16) (.arg w)) (.mul (.add (.mul ord (.arg 2)) (.arg dir)) width))
    (.mul (.mul (.arg off) (.arg 5)) (.arg w))

theorem fieldStart_eval (h w a j dir off : ℕ) :
    (fieldStart h w a j dir off).eval =
      16 * w + ((((a-h-1) * ((a-h-1)+1) / 2 + (a-j-1)) * 2 + dir) *
        (2 ^ h * 5 * w)) + off * 5 * w := by
  simp [fieldStart, IndexExpr.eval, Nat.shiftLeft_eq]

/-- The straight-line address is the address in the allocation of equation
(10.1), including the offset of an individual bit inside its record. -/
theorem fieldStart_physical {h d H w : ℕ} (hw : 2 ^ h = 4 * H)
    (s : Stage (h+d)) (hc : h ≤ s.stride) (dir : Fin 2) (off : Fin (2 ^ h))
    (bit : Fin (5 * w)) :
    (fieldStart h w s.phase s.stride dir.val off.val).eval + bit.val =
      (RAMLayout.offset d H w (.inr (((crossStageEquiv h d).symm ⟨s, hc⟩), dir,
        ⟨off.val * 5 * w + bit.val, by
          have hoff : (off.val + 1) ≤ 4 * H := hw ▸ off.isLt
          have hb := Nat.mul_le_mul_right (5 * w) hoff
          have hbit := bit.isLt
          simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at hb
          unfold RAMLayout.blockBits
          omega⟩))).val := by
  rw [fieldStart_eval, RAMLayout.offset_sort]
  simp only [crossStageEquiv, Equiv.coe_fn_symm_mk, RAMLayout.Layer.ordinal, RAMLayout.layerCount,
    Nat.choose_two_right, Nat.add_sub_cancel, RAMLayout.blockBits, hw]
  rw [Nat.mul_comm (s.phase - h - 1 + 1) (s.phase - h - 1)]
  ring

/-- Two address comparisons after computing all three expressions, even
when the current index is recomputed for each use. -/
theorem wireAddress_work (h site off j a : ℕ) :
    (wireIndex h site off).work + (wirePartner h site off j).work +
      (directionBit h site off a).work + 2 = 12 := rfl

@[simp] theorem fieldStart_work (h w a j dir off : ℕ) :
    (fieldStart h w a j dir off).work = 21 := rfl

end RAMSort

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortedRecords.lean
section

/-!
# Checking the reads after the addressed Batcher sort

The canonical call buckets supply `2^d` contiguous blocks, each of width
`4 * 2^e`. The globally addressed sorting layers permute these very records.
Consequently the predecessor check on the final array recovers the original
read semantics from the headers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

variable {w : ℕ}

/-- The padded records on the input wires. Outside the physical array the
wire function is extended by the empty slot. -/
def recordWires (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    ℕ → OrderedSlot (Word w) :=
  fun i => ⟨((canonicalRecordBlocks header (2^d) (2^e) rs).flatten[i]?).getD none⟩

private theorem record_block_width (e : ℕ) : 2 ^ (2 + e) = 4 * 2 ^ e := by
  rw [Nat.pow_add]

private theorem record_array_width (d e : ℕ) : 2 ^ ((2 + e) + d) = 2^d * (4 * 2^e) := by
  rw [Nat.pow_add, record_block_width, Nat.mul_comm]

/-- The finite input to the network is exactly the array produced by the
call buckets. Every comparison moves the full record. -/
theorem raw_recordWires (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    List.ofFn (block ((2 + e) + d) 0 (recordWires header d e rs)) =
      (canonicalRecordBlocks header (2^d) (2^e) rs).flatten.map OrderedSlot.mk := by
  have hlen := length_flatten_canonicalRecordBlocks header (Nat.two_pow_pos e) hcap hc
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, hlen, record_array_width]
  intro i _ hi
  simp only [List.length_map] at hi
  simp only [List.getElem_ofFn, block, recordWires, Nat.zero_mul, Nat.zero_add,
    List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map]

/-- Reading the aligned input block at site `v` uses precisely the records
from that site's canonical call bucket. -/
theorem block_recordWires (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) (v : Fin (2^d)) :
    List.ofFn (block (2 + e) v.val (recordWires header d e rs)) =
      ((canonicalRecordBlocks header (2^d) (2^e) rs)[v.val]'(by
        simp [length_canonicalRecordBlocks])).map OrderedSlot.mk := by
  let rows := canonicalRecordBlocks header (2^d) (2^e) rs
  have hw : ∀ row ∈ rows, row.length = 2 ^ (2 + e) := by
    rw [record_block_width]
    exact canonicalRecordBlocks_width header (Nat.two_pow_pos e) hcap hc
  have hv : v.val < rows.length := by simp [rows, length_canonicalRecordBlocks]
  have hrow := hw rows[v.val] (List.getElem_mem hv)
  apply List.ext_getElem
  · exact List.length_ofFn.trans ((List.length_map ..).trans hrow).symm
  intro j hj hj'
  have hjW : j < 2 ^ (2 + e) := by simpa only [List.length_ofFn] using hj
  have hjrow : j < rows[v.val].length := hrow.symm ▸ hjW
  simp only [List.getElem_ofFn, List.getElem_map, block, recordWires]
  change ⟨(rows.flatten[v.val * 2 ^ (2 + e) + j]?).getD none⟩ = OrderedSlot.mk rows[v.val][j]
  rw [getElem?_flatten_rect hw hv hjW, List.getElem?_eq_getElem hjrow]
  rfl

/-- The five-word slots after the last addressed layer of the network. -/
def sortedRecords (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    List (Option (Record (Word w))) :=
  let b := (2 + e) + d
  (List.ofFn (block b 0 (runPhases b (recordWires header d e rs)))).map OrderedSlot.record

/-- Concatenate the final blocks scanned by the physical site validators,
retaining every padding slot. -/
theorem flatten_sorted_record_blocks (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    let h := 2 + e
    let output := runPhases (h + d) (recordWires header d e rs)
    (List.ofFn fun v : Fin (2^d) =>
      (List.ofFn (block h v.val output)).map OrderedSlot.record).flatten =
      sortedRecords header d e rs := by
  let h := 2 + e
  let output := runPhases (h + d) (recordWires header d e rs)
  simpa only [sortedRecords, List.map_flatten, List.map_ofFn, Function.comp_def] using
    congrArg (List.map OrderedSlot.record) (flatten_ofFn_blocks h d output)

/-- The physical ascending output contains exactly the original padded records. -/
theorem sortedRecords_perm (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    (canonicalRecordBlocks header (2^d) (2^e) rs).flatten.Perm (sortedRecords header d e rs) := by
  let b := (2 + e) + d
  let x := recordWires header d e rs
  have hp := ((sort_perm b true (block b 0 x)).symm).map OrderedSlot.record
  rw [show List.ofFn (block b 0 x) = _ from raw_recordWires header hcap hc] at hp
  have hid : OrderedSlot.record ∘ (@OrderedSlot.mk (Word w)) = id := rfl
  simpa only [sortedRecords, block_runPhases, Nat.zero_mod, decide_true, b, x, List.map_map,
    hid, List.map_id_fun, id_eq] using hp

/-- The physical output is in the paper's padded-key order. -/
theorem sortedRecords_sorted (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    (sortedRecords header d e rs).Pairwise fun x y => paddedKey x ≤ paddedKey y := by
  simp only [sortedRecords, block_runPhases, Nat.zero_mod, decide_true, List.pairwise_map,
    List.pairwise_ofFn]
  intro i j hij
  exact paddedKey_mono (sort_monotone _ _ hij.le)

/-- The local predecessor rule applied to the actual sorting-network output
accepts exactly the correct read guesses of the original RAM events. -/
theorem sortedRecords_read_check (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    PaddedCheck none (sortedRecords header d e rs) ↔
      Correct (initialMemory (2^d) header) (rs.map Report.events).flatten :=
  (paddedCheck_iff_filter (sortedRecords_sorted ..) none).trans
    (padded_read_check (canonicalRecordBlocks_perm header hcap)
      (sortedRecords_perm header hcap hc) (sortedRecords_sorted ..))

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMMemoryMessages.lean
section

/-!
# The memory checks in a single site's transcript

Starting with its own padded records, a site verifies its outgoing messages,
replays the sorting layers using the prescribed partners, and checks reads
against preceding slots. Together these independent checks enforce the true
memory semantics and uniquely determine all sorting and last-record fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

/-- Blocks of ordered record slots sent by each site at each cross-site sorting layer. -/
abbrev SortSends (h d w : ℕ) :=
  RAMLayout.Layer d → Fin (2 ^ d) → Wires h (OrderedSlot (Word w))

/-- All outgoing sorting blocks and the last sorted records passed along successor links for
the memory check. -/
@[ext] structure MemoryMessages (h d w : ℕ) where
  /-- Claimed outgoing record block for every site at every cross-site sorting layer. -/
  sortSends : SortSends h d w
  /-- Claimed last record sent to each succeeding site for checking the boundary of its sorted
  block. -/
  lastRecords : RAMBoundary.Sends (2 ^ d) (Word w)

variable {h d w : ℕ}

private abbrev schedule (h d : ℕ) := phases (h + d) (h + d) le_rfl

/-- The final local block is computed from the local records and the incident
sort sends, with the receive for each cross-layer taken from its XOR partner. -/
def outputAt (m : MemoryMessages h d w) (v : Fin (2^d)) (input : Wires h (OrderedSlot (Word w))) :
    Wires h (Option (Record (Word w))) :=
  fun i => (replay v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ m.sortSends) input i).record

/-- The site passes its sorting-layer message checks and verifies its output reads using the
predecessor record at its block boundary. -/
def MemoryAt (m : MemoryMessages h d w) (v : Fin (2^d)) (input : Wires h (OrderedSlot (Word w))) :
    Prop :=
  checks v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ m.sortSends) input ∧
    RAMBoundary.checkAt (Nat.two_pow_pos h) m.lastRecords v (outputAt m v input)

/-- The site's block after running the full sorting network, with each ordered slot projected
to its optional memory record. -/
def sortedBlock (h d : ℕ) (x : ℕ → OrderedSlot (Word w)) (v : Fin (2^d)) :
    Wires h (Option (Record (Word w))) :=
  fun i => (block h v.val (runPhases (h + d) x) i).record

/-- The genuine sorting messages and predecessor records, computed in their
order of use. -/
def actualMemoryMessages (h d : ℕ) (x : ℕ → OrderedSlot (Word w)) : MemoryMessages h d w where
  sortSends := (physicalFieldsEquiv.{0,0} h d _).symm (actual (schedule h d) x)
  lastRecords := RAMBoundary.actual (Nat.two_pow_pos h) (sortedBlock h d x)

/-- Local checks force both families of messages. The only remaining test is
the immediate-predecessor rule in the sorted array. -/
theorem memoryAt_iff (m : MemoryMessages h d w) (x : ℕ → OrderedSlot (Word w)) :
    (∀ v, MemoryAt m v (block h v.val x)) ↔
      m = actualMemoryMessages h d x ∧
      PaddedCheck none (RAMBoundary.flat (sortedBlock h d x)) := by
  constructor
  · intro hm
    have hc := fun v => (hm v).1
    have hout (v) : outputAt m v (block h v.val x) = sortedBlock h d x v := by
      funext i
      exact congrArg (fun f : Wires h (OrderedSlot (Word w)) => (f i).record)
        (replay_phases _ x hc v)
    have hb := (RAMBoundary.checks_iff (Nat.two_pow_pos h) (sortedBlock h d x) m.lastRecords).mp
      (fun v => by change RAMBoundary.checkAt _ _ _ _; rw [← hout v]; exact (hm v).2)
    refine ⟨MemoryMessages.ext ?_ hb.2, hb.1⟩
    apply (physicalFieldsEquiv.{0,0} h d _).injective
    change _ = (physicalFieldsEquiv.{0,0} h d _) ((physicalFieldsEquiv.{0,0} h d _).symm _)
    rw [Equiv.apply_symm_apply]
    exact fields_eq_actual _ _ x hc
  · rintro ⟨rfl, hb⟩
    let msg := actualMemoryMessages h d x
    have hc (v) : checks v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ msg.sortSends)
        (block h v.val x) := by
      change checks v _ ((physicalFieldsEquiv.{0,0} h d _) ((physicalFieldsEquiv.{0,0} h d _).symm _)) _
      rw [Equiv.apply_symm_apply]
      exact checks_actual ..
    intro v
    refine ⟨hc v, ?_⟩
    have hout : outputAt msg v (block h v.val x) = sortedBlock h d x v := by
      funext i
      exact congrArg (fun f : Wires h (OrderedSlot (Word w)) => (f i).record)
        (replay_phases _ x hc v)
    change RAMBoundary.checkAt _ _ _ (outputAt msg v _)
    rw [hout]
    exact (RAMBoundary.checks_iff _ _ _).mpr ⟨hb, rfl⟩ v

/-- The memory transcript for the actual RAM record blocks. -/
theorem report_memoryAt_iff (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) (m : MemoryMessages (2+e) d w) :
    (∀ v, MemoryAt m v (block (2+e) v.val (recordWires header d e rs))) ↔
      m = actualMemoryMessages (2+e) d (recordWires header d e rs) ∧
      Correct (initialMemory (2^d) header) (rs.map Report.events).flatten := by
  rw [memoryAt_iff, ← sortedRecords_read_check header hcap hc]
  have hflat : RAMBoundary.flat (sortedBlock (2+e) d (recordWires header d e rs)) =
      sortedRecords header d e rs := by
    let x := runPhases ((2+e)+d) (recordWires header d e rs)
    have he := flatten_ofFn_blocks (2+e) d (fun i => (x i).record)
    unfold sortedRecords
    rw [List.map_ofFn]
    exact he
  rw [hflat]

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMMessageBounds.lean
section

/-!
# Word bounds throughout the distributed RAM sort

Every comparator copies one of its two input records. Thus a pointwise
predicate of the input is preserved both by the pre-comparison blocks sent
between sites and by the last records sent on successor links. Applying this
to the canonical record wires proves representability of all these messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*} [LinearOrder α] {h d : ℕ} {P : α → Prop}

private theorem comparatorLayer_preserves (j : ℕ) (direction : ℕ → Bool)
    {x : ℕ → α} (hx : ∀ i, P (x i)) (i : ℕ) : P (comparatorLayer j direction x i) := by
  simp only [comparatorLayer, lower, upper, min_def, max_def]
  split <;> split <;> split <;> exact hx _

private theorem runStrides_preserves (k : ℕ) (direction : ℕ → Bool)
    {x : ℕ → α} (hx : ∀ i, P (x i)) : ∀ i, P (runStrides k direction x i) := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (comparatorLayer_preserves _ _ hx)

theorem runPhases_preserves (a : ℕ) {x : ℕ → α} (hx : ∀ i, P (x i)) :
    ∀ i, P (runPhases a x i) := by
  induction a with
  | zero => exact hx
  | succ a ih => exact runStrides_preserves _ _ ih

private theorem actual_stage_preserves (ss : List (Stage (h + d))) (hn : ss.Nodup)
    {x : ℕ → α} (hx : ∀ i, P (x i)) (f : ∀ s ∈ ss, Sends h d s α)
    (hf : fieldsOfStages ss hn f = actual ss x) :
    ∀ s hs hc v i, P (f s hs hc v i) := by
  induction ss generalizing x with
  | nil => intro s hs; exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
    have hhead : f s (List.mem_cons_self ..) = fun _ v ↦ block h v.val x :=
      congrArg Prod.fst hf
    let tail := fun (t : Stage (h + d)) (ht : t ∈ ss) ↦ f t (List.mem_cons_of_mem s ht)
    have htail : fieldsOfStages ss (List.nodup_cons.mp hn).2 tail =
        actual ss (comparatorLayer s.stride (phaseDirection s.phase) x) := congrArg Prod.snd hf
    intro t ht hc v i
    rcases List.mem_cons.mp ht with rfl | hm
    · rw [hhead]
      exact hx _
    · exact ih _ (comparatorLayer_preserves _ _ hx) tail htail t hm hc v i

/-- Every physical sort send is a pre-comparison block whose records retain
any pointwise property shared by all input records. -/
theorem actual_sortSends_preserves (h d : ℕ) {x : ℕ → α} (hx : ∀ i, P (x i))
    (l : RAMLayout.Layer d) (v : Fin (2 ^ d)) (i : Fin (2 ^ h)) :
    P ((physicalFieldsEquiv h d α).symm (actual (phases (h+d) (h+d) le_rfl) x) l v i) := by
  let ss := phases (h+d) (h+d) le_rfl
  let sent := (physicalFieldsEquiv h d α).symm (actual ss x)
  let f := fun (s : Stage (h+d)) (_ : s ∈ ss) (hc : h ≤ s.stride) ↦
    sent ((crossStageEquiv h d).symm ⟨s, hc⟩)
  have hf : fieldsOfStages ss (phases_nodup le_rfl) f = actual ss x :=
    (physicalFieldsEquiv h d α).apply_symm_apply _
  let t := crossStageEquiv h d l
  have ht := actual_stage_preserves ss _ hx f hf t.val (mem_fullPhases _) t.property v i
  change P (sent ((crossStageEquiv h d).symm t) v i) at ht
  simpa only [t, Equiv.symm_apply_apply] using ht

end RAMSort

namespace BurstRAM

open RAMMemory RAMSort

variable {w h d e : ℕ}

/-- Every present record in a sorting message or last-record message has address and timestamp
fields representable at the word width. -/
def MemoryMessages.FitsWord (m : MemoryMessages h d w) : Prop :=
  (∀ l v i t, t ∈ (m.sortSends l v i).record → RecordFitsWord t) ∧
    (∀ j t, t ∈ m.lastRecords j → RecordFitsWord t)

theorem recordWires_fitsWord (header : ℕ → Word w) {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e) (hword : 2^d * 2^e < 2^w) :
    ∀ i t, t ∈ (recordWires header d e rs i).record → RecordFitsWord t := by
  let slots := (canonicalRecordBlocks header (2^d) (2^e) rs).flatten
  intro i t ht
  change (slots[i]?).getD none = some t at ht
  by_cases hi : i < slots.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some] at ht
    exact canonicalRecordBlocks_fitsWord header (Nat.two_pow_pos e) hcap hword
      (ht ▸ List.getElem_mem hi)
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at ht

/-- For an execution within the cost cap, every occupied record sent by a
sort stage or a predecessor fits in the three address and timestamp words. -/
theorem actualMemoryMessages_fitsWord (header : ℕ → Word w) {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e) (hword : 2^d * 2^e < 2^w) :
    (actualMemoryMessages (2+e) d (recordWires header d e rs)).FitsWord := by
  let x := recordWires header d e rs
  let P := fun a : OrderedSlot (Word w) ↦ ∀ t ∈ a.record, RecordFitsWord t
  have hx : ∀ i, P (x i) := recordWires_fitsWord header hcap hword
  constructor
  · intro l v i
    exact actual_sortSends_preserves _ _ hx l v i
  · intro j
    exact runPhases_preserves _ hx _

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RAMSortBlockSlices.lean
section

/-!
# Consecutive record intervals in a sorting exchange

Each site sends a block of `4H` five-word records. A validator can parse and
check its incident sorting field one record at a time, by reading the bit
interval beginning at offset `i * 5 * w`. This gives the same records and
canonicality check as the serialized block format.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

/-- The physical interval occupied by the five words of the `i`th record. -/
def recordSlice (H w : ℕ) (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H))
    (j : Fin (5 * w)) : Bool :=
  bits ⟨i.val * 5 * w + j.val, by
    calc
      i.val * 5 * w + j.val < (i.val + 1) * (5 * w) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        exact Nat.add_lt_add_left j.isLt _
      _ ≤ (4 * H) * (5 * w) := Nat.mul_le_mul_right _ i.isLt
      _ = RAMLayout.blockBits H w := (Nat.mul_assoc ..).symm⟩

theorem recordSlice_at (H w : ℕ) (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H))
    (j : Fin 5) (t : Fin w) :
    recordSlice H w bits i (finProdFinEquiv (j, t)) =
      bits (finProdFinEquiv (finProdFinEquiv (i, j), t)) := by
  apply congrArg bits
  apply Fin.ext
  change i.val * 5 * w + (t.val + w * j.val) = t.val + w * (j.val + 5 * i.val)
  ring

/-- Parsing the physical slice reads the corresponding entry of the full
block parser on every input, including malformed encodings. -/
theorem blockParse_slice (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H)) :
    (recordFormat hw).parse ((arrayBits 5 w).symm (recordSlice H w bits i)) =
      (blockFormat H hw).parse ((arrayBits (4 * H * 5) w).symm bits) i := by
  unfold RAMLayout.blockBits at bits
  simp only [blockFormat, Format.replicate]
  apply congrArg (recordFormat hw).parse
  funext j
  apply (wordBits w).injective
  funext t
  rw [← arrayBits_at, Equiv.apply_symm_apply, recordSlice_at H w bits i j t, ← arrayBits_at,
    Equiv.apply_symm_apply]

/-- Slicing an encoded block gives the encoding of its corresponding slot. -/
theorem blockEncode_slice (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (records : Fin (4 * H) → Option (WordRecord w)) (i : Fin (4 * H)) :
    recordSlice H w ((blockFormat H hw).encode records) i = (recordFormat hw).encode (records i) := by
  funext u
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u
  refine (recordSlice_at H w ((blockFormat H hw).encode records) i j t).trans ?_
  simp only [Format.encode, arrayBits_at, blockFormat, Format.replicate, Equiv.symm_apply_apply]

/-- A block passes its re-encoding test precisely when every physical slice
is the canonical encoding of a record or an empty slot. -/
theorem blockCanonical_iff (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (bits : Fin (RAMLayout.blockBits H w) → Bool) :
    bits = (blockFormat H hw).encode ((blockFormat H hw).parse ((arrayBits _ w).symm bits)) ↔
      ∀ i, ∃ r, recordSlice H w bits i = (recordFormat hw).encode r := by
  let records := (blockFormat H hw).parse ((arrayBits (4 * H * 5) w).symm bits)
  constructor
  · intro he i
    refine ⟨records i, ?_⟩
    exact (congrArg (fun b ↦ recordSlice H w b i) he).trans (blockEncode_slice H hw records i)
  · intro hs
    have sameSlice (i : Fin (4 * H)) :
        recordSlice H w bits i = recordSlice H w ((blockFormat H hw).encode records) i := by
      rw [blockEncode_slice, show records i = _ from (blockParse_slice H hw bits i).symm]
      obtain ⟨r, hr⟩ := hs i
      rw [hr]
      simp [Format.encode, Format.parse_words]
    funext u
    obtain ⟨⟨p, t⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    exact (recordSlice_at H w bits i j t).symm.trans <|
      (congrFun (sameSlice i) (finProdFinEquiv (j, t))).trans (recordSlice_at H w _ i j t)

end RAMSerialization

end VPVNP
end Computability
end OAI

end
