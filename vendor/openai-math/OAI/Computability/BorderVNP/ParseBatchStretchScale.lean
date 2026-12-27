-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import Mathlib.Data.Fin.Rev
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.ParseBatchVerifierTrees
import OAI.Computability.BorderVNP.ParseBooleanPhysical
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.ShortenEpochLocality
import OAI.Computability.BorderVNP.RoutingMessages

-- OAI/Computability/BorderVNP/ParseBatchVerifierKeys.lean
section

/-!
# Wiring the sparse counter to literal grammar records

The complete bit string is a parameter key. Only canonical grammar-label keys
are weighted, even though the counter accepts every binary word as a possible
key. Sorting lanes consist of the actual records, the end markers and enough
dummy rows to reach a power of two. Count bits are emitted at the fixed
parameter addresses in least-significant-bit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Number of bits in a raw fixed-width parse record. -/
abbrev labelWidth (m g n : ℕ) := 2 + 6 * recordWidth m g n

/-- The fixed ordering of the fields used as sort-key bits. -/
noncomputable def labelPins (m g n : ℕ) : Fin (labelWidth m g n) ≃ BitSlot (recordWidth m g n) :=
  (Fintype.equivFinOfCardEq (card_bitSlot _)).symm

/-- The unsigned numerical key of an entire binary record. -/
noncomputable def recordKey {m g n : ℕ} (v : BitSlot (recordWidth m g n) → Bool) :
    Fin (2 ^ labelWidth m g n) :=
  numberWords _ (v ∘ labelPins m g n)

/-- Distinct binary records have distinct complete keys. -/
theorem recordKey_injective (m g n : ℕ) : Function.Injective (@recordKey m g n) := by
  intro v w e
  have h := (numberWords _).injective e
  funext i
  simpa [Function.comp_apply] using congrFun h ((labelPins m g n).symm i)

/-- Flat occurrences retain the tree index and the position within its preorder block. -/
abbrev Use {n : ℕ} (r : ℕ) (d : Fin n) := Fin r × Fin (2*d.val+1)

/-- Width of a marker-position or count word in the padded histogram sort. -/
abbrev histogramWidth {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Nat.clog 2 (r * (2*d.val+1) + 2 ^ labelWidth m g n)

/-- The padded sorting array contains every use row and exactly one marker per
possible binary key; every remaining row is an explicitly prescribed dummy. -/
noncomputable def histogramLayout {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Fin (2 ^ histogramWidth m g r d) ≃
      Rows (Use r d) (2 ^ labelWidth m g n)
        (Fin (2 ^ histogramWidth m g r d - (r*(2*d.val+1) + 2^labelWidth m g n))) := by
  apply (Fintype.equivFinOfCardEq _).symm
  have h := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*d.val+1) + 2 ^ labelWidth m g n)
  simp only [Rows, Use, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, histogramWidth]
  omega

/-- All occurrence bits in their sorting positions. -/
noncomputable def occurrenceBits {m g n r : ℕ} {d : Fin n} (bs : Guess m g n r d) :
    Use r d × Fin (labelWidth m g n) → Bool :=
  fun p => bs p.1.1 p.1.2 (labelPins m g n p.2)

private theorem count_ofFn {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → α) (a : α) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- The marker keyed by a grammar label reads exactly its total number of uses,
including all repetitions in the same tree or in different batch queries. -/
theorem label_uses {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    useCount (useLabel (occurrenceBits bs)) (recordKey (packBits t)) = uses d bs t := by
  classical
  simp only [useCount, Finset.card_filter, Use, Fintype.sum_prod_type, uses, count_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (if recordKey (bs i j) = recordKey (packBits t) then 1 else 0) = _
  simp only [(recordKey_injective m g n).eq_iff]

/-- Position `j` in little-endian order reads position `rev j` of a big-endian word. -/
theorem value_testBit {b : ℕ} (v : Fin b → Bool) (j : Fin b) :
    (value v).testBit j.val = v j.rev := by
  induction b with
  | zero => exact j.elim0
  | succ b ih =>
    have hv := value_lt (fun i : Fin b => v i.succ)
    simp only [value, Nat.mul_comm (v 0).toNat, Nat.testBit_two_pow_mul_add _ hv]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases hx : v 0 <;> simp [hx]
    · simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.rev_castSucc]
      exact ih _ i

/-- Every bit of an occurrence multiplicity fits into the histogram word. -/
theorem countWidth_le {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Nat.clog 2 (r*(2*d.val+1)+1) ≤ histogramWidth m g r d :=
  Nat.clog_mono_right 2 (Nat.add_le_add_left Nat.one_le_two_pow _)

/-- The guessed count wire carrying the factor `X_t ^ (2^j)`. -/
noncomputable def weightPin {m g n r : ℕ} (d : Fin n)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d) :=
  (recordKey (packBits t), true, (j.castLE (countWidth_le m g r d)).rev)

/-- A canonical histogram guess fixes the bit of every unary parameter weight. -/
theorem canonical_weightPin {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) (weightPin d t j) =
      (uses d bs t).testBit j.val := by
  let g' := canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)
  let k := recordKey (packBits t)
  have h : pinValue g' k true = uses d bs t := by
    rw [canonicalGuess_value, ite_eq_left rfl, label_uses]
  exact (value_testBit (fun i => g' (k,true,i)) (j.castLE (countWidth_le m g r d))).symm.trans
    (congrArg (fun q : ℕ => q.testBit j.val) h)

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierWeightedSum.lean
section

/-!
# Contraction of the physical parse and histogram guesses

Sum over every bit of the flat witness input. For a valid tuple of parses exactly one
rank-and-count assignment passes the checks. Its count wires determine the unary powers
in the product, so no auxiliary multiplicity is introduced into the integer coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open MvPolynomial VPVNP VPVNP.ParseGrammar ParseRecords ParseBatch ParseBatchCounts
open scoped Classical

variable {m g n r : ℕ}

/-- A flat physical parse-guess bit indexed by query, preorder row, and field position. -/
abbrev RawPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Fin r × Fin (2 * d.val + 1) × BitSlot (recordWidth m g n)

/-- The complete auxiliary input with a rank word and a count word for each potential key. -/
abbrev AuxPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d)

/-- Regard a flat raw-bit array as a tuple of query blocks. -/
def decodeRaw (d : Fin n) (raw : RawPin m g r d → Bool) : Guess m g n r d :=
  fun i j s => raw (i, j, s)

private def rawEquiv (d : Fin n) : (RawPin m g r d → Bool) ≃ Guess m g n r d where
  toFun := decodeRaw d
  invFun := fun bs ij => bs ij.1 ij.2.1 ij.2.2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Unary parameter factors selected by the actual guessed count wires. -/
noncomputable def guessedWeight (d : Fin n) (aux : AuxPin m g r d → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r * (2 * d.val + 1) + 1)),
    if aux (weightPin d t j) then X t ^ (2 ^ j.val) else 1

/-- The unique accepted auxiliary words apply the factors for the actual multiplicities. -/
theorem guessedWeight_canonical (d : Fin n) (bs : Guess m g n r d) :
    guessedWeight d (canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)) = bitWeight d bs := by
  simp only [guessedWeight, bitWeight, canonical_weightPin]

/-- Splitting a physical witness on disjoint pin types into independent Boolean guesses
introduces no change to the sum. -/
private theorem sum_split_pins {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [DecidableEq (A ⊕ B)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    ∑ z, f z = ∑ x : A → Bool, ∑ y : B → Bool, f (Sum.elim x y) := by
  calc
    _ = ∑ p : (A → Bool) × (B → Bool), f (Sum.elim p.1 p.2) :=
      ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The checked Boolean acceptance condition and the prescribed unary factors contract to
the product of the original coefficient queries, with every physical guessed bit summed. -/
theorem weighted_sum_of_accept (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (test : ((Fin r × Fin m) ⊕ (RawPin m g r d ⊕ AuxPin m g r d) → Bool) → Bool)
    (ht : ∀ (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool),
      test (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw))) :
    (∑ z : RawPin m g r d ⊕ AuxPin m g r d → Bool,
      if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0) =
      ∏ i, labelQuery d h (x i) := by
  rw [product_eq_bit_sum]
  refine (sum_split_pins (A := RawPin m g r d) (B := AuxPin m g r d) (fun z =>
    if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0)).trans ?_
  calc
    _ = ∑ raw : RawPin m g r d → Bool,
        if Accepted d h x (decodeRaw d raw) then bitWeight d (decodeRaw d raw) else 0 := by
      apply Finset.sum_congr rfl
      intro raw _
      simp only [ht, Sum.elim_comp_inr]
      by_cases accepted : Accepted d h x (decodeRaw d raw)
      · simp [accepted, guessedWeight_canonical]
      · simp [accepted]
    _ = _ := (rawEquiv d).sum_comp fun bs =>
      if Accepted d h x bs then bitWeight d bs else 0

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierBudget.lean
section

/-!
# Near-linear resources of the batched histogram in Lemma 2.3

Once the number of copies dominates a fixed polynomial in the original circuit
size, all labels fit in that many distinct binary keys. The uses, key markers and
sorting padding occupy only linearly many rows. The raw guess bits, rank/count
bits, and weighted parameter occurrences have one logarithmic factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier
open VPVNP ParseRecords ParseBatchCounts

/-- Numerical bounds on the actual label and histogram word layouts. -/
structure HistogramBudget (m g r : ℕ) (d : Fin m) : Prop where
  /-- The complete binary-label alphabet fits in the number of copies. -/
  keys : 2 ^ labelWidth m g m ≤ r
  /-- Every raw field fits the common size used for the logarithms. -/
  fieldRange : max m (max g m) + 1 ≤ 2 * m * r
  /-- Each use belongs to one of `r` trees with at most `2m` nodes. -/
  uses : r * (2 * d.val + 1) ≤ 2 * m * r
  /-- All use rows, key markers, and padding fit this many sorting lanes. -/
  lanes : 2 ^ histogramWidth m g r d ≤ 6 * m * r
  /-- The complete raw record has logarithmic width. -/
  labelBits : labelWidth m g m ≤ 6 * Nat.clog 2 (2 * m * r) + 2
  /-- The rank/count and sorting address words have logarithmic width. -/
  histogramBits : histogramWidth m g r d ≤ Nat.clog 2 (2 * m * r) + 2

/-- The absolute replication exponent 24 suffices for every smaller grammar and
all parse degrees below the matrix order. -/
theorem histogramBudget_of_replication {m g s r : ℕ} (d : Fin m)
    (hg : g ≤ 2 * m + s + 1) (hr : (m + s + 2) ^ 24 ≤ r) : HistogramBudget m g r d := by
  let z := m + s + 2
  let x := max m (max g m) + 1
  let a := labelWidth m g m
  let u := r * (2 * d.val + 1)
  have hm : 1 ≤ m := (Nat.zero_le d.val).trans_lt d.isLt
  have hx : 0 < x := Nat.succ_pos _
  have hz : 2 ≤ z := by dsimp [z]; omega
  have hxz : x ≤ 2 * z := by dsimp [x, z]; omega
  have hroot : 2 ^ Nat.clog 2 x ≤ 4 * z := (TeamSorting.padding_lt_twice hx).le.trans (by omega)
  have hkeys : 2 ^ a ≤ r := calc
    2 ^ a = 4 * (2 ^ Nat.clog 2 x) ^ 6 := by
      change 2 ^ (2 + 6 * Nat.clog 2 x) = _
      rw [pow_add, Nat.mul_comm 6 _, pow_mul]
      rfl
    _ ≤ 4 * (4 * z) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroot _)
    _ = 4 ^ 7 * z ^ 6 := by ring
    _ ≤ z ^ 18 * z ^ 6 := by
      apply Nat.mul_le_mul_right
      exact (by decide : 4 ^ 7 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left hz 18)
    _ = z ^ 24 := (pow_add z 18 6).symm
    _ ≤ r := hr
  have hzr : z ≤ r := (Nat.le_self_pow (by decide : 24 ≠ 0) z).trans hr
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left r hm
  have hrange : x ≤ 2 * m * r := hxz.trans (by nlinarith only [hzr, hmr])
  have huses : u ≤ 2 * m * r := by
    have hd := d.isLt
    change r * (2 * d.val + 1) ≤ _
    exact (Nat.mul_le_mul_left r (show 2 * d.val + 1 ≤ 2 * m by omega)).trans_eq (mul_comm ..)
  have hpos : 0 < u + 2 ^ a := Nat.add_pos_right _ (Nat.two_pow_pos a)
  have hpad := (TeamSorting.padding_lt_twice hpos).le
  have hbits : Nat.clog 2 (u + 2 ^ a) ≤ Nat.clog 2 (2 * m * r) + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add 2 (Nat.clog 2 (2 * m * r)) 2]
    have hcap := Nat.le_pow_clog (by decide : 1 < 2) (2 * m * r)
    change u + 2 ^ a ≤ 2 ^ Nat.clog 2 (2 * m * r) * 4
    nlinarith only [huses, hkeys, hmr, hcap]
  refine ⟨hkeys, hrange, huses, ?_, ?_, hbits⟩
  · change 2 ^ Nat.clog 2 (u + 2 ^ a) ≤ _
    exact hpad.trans (by nlinarith only [huses, hkeys, hmr])
  · change 2 + 6 * Nat.clog 2 x ≤ _
    have h := Nat.clog_mono_right 2 hrange
    omega

/-- The actual canonical grammar labels inject into the histogram keys, so the
number of unary-weight wires is bounded by the number of keys times the count width. -/
theorem grammarWeightCount_le {m g r : ℕ} (d : Fin m) :
    Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 2 ^ labelWidth m g m * histogramWidth m g r d := by
  have h := Fintype.card_le_of_injective (recordKey ∘ packBits :
    GrammarLabel (Fin m × Bool) (Fin g) m → Fin (2 ^ labelWidth m g m))
    ((recordKey_injective m g m).comp packBits_injective)
  rw [Fintype.card_fin] at h
  exact Nat.mul_le_mul h (countWidth_le m g r d)

/-- The histogram circuit, on the padded use/marker array with its actual widths,
costs at most a constant times `m*r` times the cube of the binary logarithm. -/
theorem HistogramBudget.gates {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    (histogramFrame (histogramLayout m g r d)).size ≤
      1152000 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) ^ 3 := by
  apply (histogramFrame_size_per_row _).trans
  have hw : histogramWidth m g r d + 2 ≤ 4 * (Nat.clog 2 (2 * m * r) + 1) := by
    have := h.histogramBits
    omega
  calc
    _ ≤ 3000 * (6 * m * r) * (4 * (Nat.clog 2 (2 * m * r) + 1)) ^ 3 := by gcongr; exact h.lanes
    _ = _ := by ring

/-- Total raw input, parse guess, auxiliary rank/count and unary-weight wire budget.
The first summand is the free query and the others are counted separately. -/
theorem HistogramBudget.wires {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    m * r + r * (2 * d.val + 1) * labelWidth m g m +
      2 * 2 ^ labelWidth m g m * histogramWidth m g r d +
      Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 20 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) := by
  let l := Nat.clog 2 (2 * m * r)
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left _ ((Nat.zero_le d.val).trans_lt d.isLt)
  have hk := h.keys.trans hmr
  have hraw := Nat.mul_le_mul h.uses h.labelBits
  have haux := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) h.histogramBits
  have hweights := (grammarWeightCount_le (g := g) (r := r) d).trans (Nat.mul_le_mul hk h.histogramBits)
  change _ ≤ 20 * (m * r) * (l + 1)
  change _ ≤ 2 * m * r * (6 * l + 2) at hraw
  change _ ≤ 2 * (m * r) * (l + 2) at haux
  change _ ≤ m * r * (l + 2) at hweights
  nlinarith only [hraw, haux, hweights, Nat.zero_le (m * r * l), Nat.zero_le (m * r)]

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierJoined.lean
section

/-! # Joining the shared batch parse verifier and the sparse histogram verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork ParseBatchCounts ParseBatchTrees ParseBatch
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n r : ℕ}

/-- Actual free inputs, in the order external query, guessed records, guessed marker data. -/
abbrev Pins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ ((Fin r × RowPins m g n d) ⊕
    ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d))

private def treeInput (d : Fin n) : BatchPins m g n r d → Pins m g n r d :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private noncomputable def histogramInput (d : Fin n) :
    HistogramPin (Use r d) (labelWidth m g n) (histogramWidth m g r d) → Pins m g n r d
  | .inl ((i,j),k) => .inr (.inl (i,j,labelPins m g n k))
  | .inr v => .inr (.inr v)

/-- Compile one AND of both accepting wires. All occurrence bits are shared
between the two verifiers, including all repeated input uses inside each verifier. -/
noncomputable def joined (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    Frame (Pins m g n r d) Unit :=
  (Crossing.parallelFrame
    (trees.subst (Frame.initial (treeInput d)))
    ((histogramFrame (histogramLayout m g r d)).subst (Frame.initial (histogramInput d)))).step
    (fun _ => .and (.input (.inl ())) (.input (.inr ())))

/-- The assembled circuit accepts exactly one histogram transcript for each
valid raw parse tuple. Malformed record tuples are always rejected. -/
theorem joined_eval (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) (raw : Fin r × RowPins m g n d → Bool)
    (aux : ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d) → Bool) :
    let bs : Guess m g n r d := fun i j k => raw (i,j,k)
    (joined d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) () = true ↔
      Accepted d h x bs ∧ aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) := by
  let bs : Guess m g n r d := fun i j k => raw (i,j,k)
  let z : Pins m g n r d → Bool := Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)
  have ht : (Frame.initial (treeInput (m := m) (g := g) (r := r) d)).eval z = batchInput d x bs := by
    funext v
    cases v <;> simp [treeInput, batchInput, z, bs]
  have hh : (Frame.initial (histogramInput (m := m) (g := g) (r := r) d)).eval z =
      Sum.elim (occurrenceBits bs) aux := by
    funext v
    cases v <;> simp [histogramInput, occurrenceBits, z, bs]
  change (joined d trees).eval z () = true ↔ _
  simp only [joined, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, ht, hh, he,
    histogramFrame_eval_iff_eq_canonicalGuess, bs]

/-- The joined circuit charges the two subcircuits once and adds only their
single accepting conjunction. -/
theorem joined_size (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    (joined d trees).size ≤ trees.size +
      3000 * 2 ^ histogramWidth m g r d * (histogramWidth m g r d + 2)^3 + 3 := by
  unfold joined
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
    Fintype.card_unit, one_mul]
  gcongr
  exact histogramFrame_size_per_row _

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierNetwork.lean
section

/-!
# The batched query network and its near-linear cost

The physical pin of each parameter/count-bit pair carries a single unary
weight. All other gates, all consistency checks and all fanout tensors have
Boolean entries. Both the exact contraction and the gate budget refer to the
same shared circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatchTrees ParseBatch ParseBatchCounts MvPolynomial


variable {m g n r : ℕ}

/-- One and only one unary site for each parameter and each significant exponent bit. -/
abbrev WeightSites (m g r : ℕ) {n : ℕ} (d : Fin n) :=
  GrammarLabel (Fin m × Bool) (Fin g) n × Fin (Nat.clog 2 (r*(2*d.val+1)+1))

/-- Feed the physical guess carrying each exponent bit into its unary site. -/
noncomputable def weightedPin {d : Fin n} (j : WeightSites m g r d) :
    RawPin m g r d ⊕ AuxPin m g r d := .inr (weightPin d j.1 j.2)

/-- The two entries at a weighted vertex are exactly `1` and `X_t^(2^j)`. -/
noncomputable def unaryWeight {d : Fin n} (j : WeightSites m g r d) (b : Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  if b then X j.1 ^ (2^j.2.val) else 1

/-- All external bits and private guesses enter one shared binary-gate table. -/
noncomputable def verifier (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  (joined d trees).circuit ()

/-- The physical, degree-three network for a verified parse circuit. -/
noncomputable abbrev queryLayout (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  BooleanLayout.layout (verifier d trees) (weightedPin (d := d))

/-- Contracting all of the internal wires gives the original product over all `r`
paired-monomial queries as a formal polynomial in the grammar parameters. -/
theorem queryLayout_value (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) :
    let L := queryLayout d trees
    L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i) := by
  apply (BooleanLayout.value_eq (verifier d trees) (weightedPin (d := d)) unaryWeight (fun ij => x ij.1 ij.2)).trans
  have accept (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool) :
      (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw)) := by
    rw [verifier, Frame.circuit_eval]
    exact joined_eval d h trees he x raw aux
  classical
  trans ∑ w : RawPin m g r d ⊕ AuxPin m g r d → Bool,
    if (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) then guessedWeight d (w ∘ Sum.inr) else 0
  · apply Finset.sum_congr (Finset.ext fun w => by simp)
    intro w _
    by_cases hw : (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) = true
    · simp only [hw, ite_true, Fintype.prod_prod_type, WeightSites, guessedWeight, unaryWeight, weightedPin, Function.comp_apply]
      apply Finset.prod_congr (Finset.ext fun t => by simp)
      intro t _
      apply Finset.prod_congr (Finset.ext fun j => by simp)
      intro j _
      rfl
    · simp [hw]
  · exact weighted_sum_of_accept d h x (verifier d trees).eval accept

/-- The budget for the compiled query network includes all gate, histogram, fanout,
input and unary sites. Constants are absolute. -/
theorem queryLayout_volume (d : Fin m) (trees : Frame (BatchPins m g m r d) Unit)
    (hb : HistogramBudget m g r d) (hr : 0 < r)
    (ht : trees.size ≤ 1000607 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) :
    let L := queryLayout d trees
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
      180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3 := by
  let l := Nat.clog 2 (2*m*r)+3
  let T := m*r*l^3
  have hT : 1 ≤ T := Nat.mul_pos (Nat.mul_pos ((Nat.zero_le d.val).trans_lt d.isLt) hr) (Nat.pow_pos (by dsimp [l]; omega : 0 < l))
  have bound := BooleanLayout.volume_bound (verifier d trees) (weightedPin (d := d))
  apply bound.trans
  have hgate : (joined d trees).size ≤ trees.size + (histogramFrame (histogramLayout m g r d)).size + 3 := by
    unfold joined
    apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
    simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_unit, one_mul, le_refl]
  have hh := hb.gates
  have lift : (Nat.clog 2 (2*m*r)+1)^3 ≤ l^3 := Nat.pow_le_pow_left (by dsimp [l]; omega) 3
  have hhist : (histogramFrame (histogramLayout m g r d)).size ≤ 1152000*T := by
    exact hh.trans ((Nat.mul_le_mul_left _ lift).trans_eq (by dsimp [T]; ring))
  have htree : trees.size ≤ 1000607*T := ht.trans_eq (by dsimp [T,l]; ring)
  have hc := Frame.circuitSize_le (joined d trees) ()
  have hw := hb.wires
  have hw' : Fintype.card (Fin r × Fin m) + Fintype.card (RawPin m g r d ⊕ AuxPin m g r d) +
      Fintype.card (WeightSites m g r d) ≤ 20*T := by
    have hl : Nat.clog 2 (2*m*r)+1 ≤ l^3 := (show Nat.clog 2 (2*m*r)+1 ≤ l by dsimp [l]; omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) l)
    calc
      _ = m*r + r*(2*d.val+1)*labelWidth m g m + 2*2^labelWidth m g m*histogramWidth m g r d +
          Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m)*Nat.clog 2 (r*(2*d.val+1)+1)  := by
          simp only [RawPin, AuxPin, ArithmeticPin, WeightSites, Fintype.card_prod, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_bool, labelWidth, ParseRecords.BitSlot]
          ring
      _ ≤ _ := hw.trans ((Nat.mul_le_mul_left _ hl).trans_eq (by dsimp [T]; ring))
  change 20 * (_ + (joined d trees).circuitSize () + 1) ≤ _
  rw [Nat.mul_assoc 180000000 (m*r)]
  change Fintype.card (Fin r × Fin m) + Fintype.card (Fin r × RowPins m g m d ⊕
    ArithmeticPin (2^labelWidth m g m) (histogramWidth m g r d)) + Fintype.card (WeightSites m g r d) ≤ 20*T at hw'
  change _ ≤ 180000000*T
  omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchQueries.lean
section

/-! # Lemma 2.3 of the border-circuit paper -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatch ParseBatchTrees
open scoped Classical

/-- Lemma 2.3. One shared degree-three bit network over the integer parameter
polynomial ring computes a batch of coefficient queries. Its only weighted
sites are the fixed `WeightSites`, one per grammar parameter and count bit.
The bound counts vertices, edges, and even the external ports. -/
theorem batched_queries {m g s r : ℕ} (d : Fin m) (h : Fin g) (hm : m = d.val+1)
    (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r) :
    ∃ trees : Frame (BatchPins m g m r d) Unit,
      (∀ x : Fin r → Fin m → Bool, let L := queryLayout d trees
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i)) ∧
      (let L := queryLayout d trees
       Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
         180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ∧
      (∀ v : (queryLayout d trees).Site,
        (Finset.univ.filter (fun e : (queryLayout d trees).Endpoint =>
          (queryLayout d trees).incident e = v)).card ≤ 3) := by
  have hb := histogramBudget_of_replication d hg hr
  have hpos : 0 < r := (Nat.pow_pos (by omega : 0 < m+s+2)).trans_le hr
  obtain ⟨trees, ht, he⟩ := exists_acceptFrame d h hm hpos hb.fieldRange
  refine ⟨trees, queryLayout_value d h trees he, queryLayout_volume d trees hb hpos ht, ?_⟩
  exact BooleanLayout.degree_bound (verifier d trees) (weightedPin (d := d))

/-- In the universal table for size `s`, the tensor entry at a bit address is
precisely the coefficient of the monomial selecting one variable from each pair. -/
theorem universal_table_query (k s : ℕ) (x : Fin (k+1) → Bool) :
    ParseTable.table (Fin (k+1) × Bool) k s
      ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩ =
        labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) x := rfl

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchUniversal.lean
section

/-!
# The canonical simultaneous batch realization of the universal coefficient map

Here the gate-slot count, root slot, positive degree, paired coefficient address
and scalar parameters are those of Lemma 2.2. The unique unary sites and their
bits are the concrete sites and edges in `BooleanLayout.weightSite` and
`BooleanLayout.weightEdge`. All other physical tables have only zero-one entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseBatchTrees ParseBatch
open scoped Classical

/-- Full degree-`m` paired-monomial coefficient address in the ambient space. -/
noncomputable def pairedAddress {m : ℕ} (x : Fin m → Bool) : DegreeMonomial (Fin m × Bool) m :=
  ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩

/-- Lemma 2.3 for the actual universal map of Lemma 2.2. One network serves
every external batch of addresses. Even a complete truth-table row, including
its incident bits, has a logarithmic-size identifier. -/
theorem universal_query_network (k s r : ℕ) (hr : ((k+1)+s+2)^24 ≤ r) :
    let m := k+1
    let g := Fintype.card (Fin m × Bool) + s + 1
    let d := Fin.last k
    ∃ trees : VPVNP.VerifierNetwork.Frame (BatchPins m g m r d) Unit,
      let L := queryLayout d trees
      (∀ x : Fin r → Fin m → Bool,
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) =
        ∏ i, ParseTable.table (Fin m × Bool) k s (pairedAddress (x i))) ∧
      L.network.Trivalent ∧
      L.network.bitVolume ≤ 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      Nonempty (Entry L ↪ (Fin (38 + 4*Nat.clog 2 (2*m*r)) → Bool)) := by
  dsimp only
  have hg : Fintype.card (Fin (k+1) × Bool) + s + 1 ≤ 2*(k+1)+s+1 := by simp [Nat.mul_comm]
  obtain ⟨trees, hv, hvol, hdeg⟩ := batched_queries (m := k+1) (s := s)
    (g := Fintype.card (Fin (k+1) × Bool) + s + 1) (Fin.last k) 0 rfl hg hr
  refine ⟨trees, ?_, BooleanLayout.trivalent (verifier (Fin.last k) trees) weightedPin, ?_, ?_⟩
  · intro x
    refine (hv x).trans ?_
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro i _
    exact (universal_table_query k s (x i)).symm
  · exact hvol
  · apply entry_encoding (queryLayout (Fin.last k) trees) (k+1) r
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hvol))
    intro v
    convert hdeg v using 2
    ext e
    simp

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchInitialTags.lean
section

/-! # Initial power and Boolean events on the physical batched query network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.VerifierNetwork MvPolynomial ParseBatch ParseBatchTrees
open Diagonal.CellEntries
open scoped Classical

variable {m g n r : ℕ} {Gadget E : Type*} [CommRing E]
variable (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)

private abbrev Param (m g n : ℕ) := GrammarLabel (Fin m × Bool) (Fin g) n

/-- The checker sees a single power event at each designated unary vertex, and
a Boolean check at every other vertex. The site and the supplying wire are
the actual incidences of the shared Boolean verifier network. -/
noncomputable def initialLeaf : (queryLayout d trees).network.Tables (Leaf (Param m g n) Gadget) :=
  fun v a x => if hw : ∃ j : WeightSites m g r d,
        BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    have atSite : (queryLayout d trees).network.dst edge = v :=
      (BooleanLayout.weightEdge_dst ..).trans hw.choose_spec
    .power j.1 j.2.val (a ⟨edge, Or.inr atSite⟩ 0)
  else
    .check (decide ((queryLayout d trees).tables
      (BooleanLayout.factor (verifier d trees) unaryWeight) v a x = 1))

/-- At a weight site, the supplied bit selects its parameter and its exponent.
There is no scalar-gadget event in this original, uncompressed batch. -/
theorem initialLeaf_at_weight (j : WeightSites m g r d) (a x) :
    initialLeaf (Gadget := Gadget) d trees
      (BooleanLayout.weightSite (verifier d trees) weightedPin j) a x =
    .power j.1 j.2.val (a ⟨BooleanLayout.weightEdge (verifier d trees) weightedPin j,
      Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0) := by
  have hw : ∃ t : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin t =
      BooleanLayout.weightSite (verifier d trees) weightedPin j := ⟨j,rfl⟩
  have hj : hw.choose = j := (BooleanLayout.weightSite (verifier d trees) weightedPin).injective hw.choose_spec
  simp only [initialLeaf, dite_eq_left hw, hj]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (BooleanLayout.weightEdge (verifier d trees) weightedPin) hj)

/-- The initial table of multiplicative counter entries. -/
noncomputable def initialTags : (queryLayout d trees).network.Tables (Diagonal.CellEntries.Entry (Param m g n) Gadget) :=
  fun v a x => (initialLeaf d trees v a x).entry

/-- Each tagged local entry interprets as the corresponding integral polynomial
table entry, specialized to any coefficient ring. This also holds at failed checks. -/
theorem interpret_initialTags (val : Gadget → E) (v : (queryLayout d trees).Site) (a x) :
    interpret val (initialTags d trees v a x) =
      map (Int.castRingHom E) ((queryLayout d trees).tables
        (BooleanLayout.factor (verifier d trees) unaryWeight) v a x) := by
  by_cases hw : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v
  · obtain ⟨j,rfl⟩ := hw
    rw [initialTags, initialLeaf_at_weight, Leaf.entry, interpret_unary, BooleanLayout.weight_table]
    cases a ⟨BooleanLayout.weightEdge (verifier d trees) weightedPin j,
      Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 <;> simp [unaryWeight]
  · have hbool := BooleanLayout.other_tables_zero_one (verifier d trees) weightedPin
      unaryWeight v (fun j he => hw ⟨j,he.symm⟩) a x
    rcases hbool with h | h <;> simp [initialTags, initialLeaf, hw, h, Leaf.entry]

/-- Interpretation commutes with the whole physical contraction. Every passing
internal assignment contributes its original integral monomial after scalar extension. -/
theorem initialTags_contraction (val : Gadget → E) (x : Fin r → Fin m → Bool) :
    (queryLayout d trees).network.value (fun v a p => interpret val (initialTags d trees v a p))
      (fun ij _ => x ij.1 ij.2) =
    map (Int.castRingHom E) ((queryLayout d trees).network.value
      ((queryLayout d trees).tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2)) := by
  simp_rw [interpret_initialTags]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchStretchScale.lean
section

/-!
# Instantiating the parse network at the stretch scales of Section 9

The replication exponent of the verified compiler is 24. Its cubic logarithm
costs at most a factor `n^Δ` when the batch exponent is chosen below `Δ/3`.
The estimates use the integer floors in the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open Filter Diagonal

/-- Every sufficiently large stretched-exponential batch meets the polynomial
replication requirement in Lemma 2.3, even at the full candidate gate size. -/
theorem eventually_replication {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) :
    ∀ᶠ n : ℕ in atTop, (n + stretch σ n + 2)^24 ≤ stretch ρ n := by
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (3^24) 24, eventually_ge_atTop 1] with n h hn
  have hnM : n + stretch σ n ≤ adviceScale σ ρ n := by unfold adviceScale; omega
  have hM : 1 ≤ adviceScale σ ρ n := by omega
  calc
    _ ≤ (3 * adviceScale σ ρ n)^24 := Nat.pow_le_pow_left (by omega) 24
    _ ≤ _ := by rw [mul_pow]; exact h.le

/-- The exact degree-three query network fits the initial `r*n^(1+Δ)` volume
budget at the chosen stretched-exponential batch size. -/
theorem eventually_parse_volume {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 3*ρ < Δ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch ρ n
      (180000000 * (n*r) * (Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤
        (r : ℝ)*(n : ℝ)^(1+Δ) := by
  have hlog := ((isLittleO_log_rpow_atTop hρ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  filter_upwards [hlog, TeamScales.eventually_rpow_gap hΔ (180000000*343), eventually_ge_atTop 1]
    with n hlog hgap hn
  let r := stretch ρ n
  let x := (n : ℝ)^ρ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hx : 1 ≤ x := Real.one_le_rpow hn' hρ.le
  have hnr : 1 ≤ r := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ x from by simpa only [Nat.cast_one] using Real.one_le_rpow (by norm_num : 1 ≤ (2 : ℝ)) (zero_le_one.trans hx))
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hnr
  have hrp := zero_lt_one.trans_le hr'
  have hl : Real.logb 2 n ≤ x := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [x, Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnp.le ρ), mul_comm] using hlog
  have hrl : Real.logb 2 r ≤ x := (Real.logb_le_iff_le_rpow (by norm_num) hrp).mpr (Nat.floor_le (by positivity))
  have hN : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hN)
  have hcast : (2*(n : ℝ)*r) = ((2*n*r : ℕ) : ℝ) := by push_cast; rfl
  have hceil := Real.natCeil_logb_natCast 2 (2*n*r)
  simp only [Nat.cast_ofNat] at hceil
  rw [hcast, hceil, ← hcast, Real.logb_mul (by positivity) hrp.ne',
    Real.logb_mul (by norm_num) hnp.ne', Real.logb_self_eq_one (by norm_num)] at hlr
  have hb : (Nat.clog 2 (2*n*r) : ℝ)+3 ≤ 7*x := by linarith
  have hcube := pow_le_pow_left₀ (by positivity) hb 3
  have hx3 : x^3 = (n : ℝ)^(3*ρ) := by
    rw [← Real.rpow_mul_natCast hnp.le]; congr 1; ring
  have hbudget : 180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3 ≤ (n : ℝ)^Δ := calc
    _ ≤ 180000000 * (7*x)^3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ = (180000000*343) * (n : ℝ)^(3*ρ) := by rw [← hx3]; ring
    _ ≤ _ := hgap
  change ((180000000*(n*r)*(Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ _
  push_cast
  rw [Real.rpow_add hnp, Real.rpow_one]
  calc
    _ = ((r : ℝ)*n) * (180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3) := by ring
    _ ≤ ((r : ℝ)*n) * (n : ℝ)^Δ := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by ring

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end
