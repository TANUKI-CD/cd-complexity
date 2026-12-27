-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.VPVNP.VerifierMachineSelector
import OAI.Computability.BorderVNP.ShortenEpochLocality
import Mathlib.Algebra.BigOperators.Fin
import OAI.Computability.BorderVNP.PackedGridRepeat

-- OAI/Computability/BorderVNP/ParseBatchVerifierMarkerSort.lean
section

/-!
# Sparse histogram verification by sorted end markers

Use rows are tagged zero; each label has one end-marker row tagged one, with
a proposed position in the low bits. Padding is tagged by a separate high bit.
A single Batcher sort and local comparisons with hardwired output positions
certify all the proposed ranks simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {U P : Type*} {a b : ℕ}

/-- Binary use labels followed by one guessed rank word per possible label. -/
abbrev MarkerPins (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ (Fin (2^a) × Fin b)

/-- The numerical label obtained by reading the bits of one occurrence. -/
noncomputable def readLabel (z : MarkerPins U a b → Bool) (u : U) : Fin (2^a) :=
  numberWords a (fun j => z (.inl (u,j)))

private def zeroCode (w : ℕ) : Fin (2^w) := ⟨0, Nat.two_pow_pos _⟩

private noncomputable def prepare (row : Rows U (2^a) P) :
    Fin ((b+1+a)+1) → Expr (MarkerPins U a b) :=
  match row with
  | .inl u => word (.const false) (fun j => .input (.inl (u,j))) (.const false)
      (fun _ => .const false)
  | .inr (.inl i) => word (.const false) (fun j => .const ((numberWords a).symm i j)) (.const true)
      (fun j => .input (.inr (i,j)))
  | .inr (.inr _) => word (.const true) (fun j => .const ((numberWords a).symm (zeroCode a) j))
      (.const false) (fun _ => .const false)

private noncomputable def rowWord (z : MarkerPins U a b → Bool) :
    Rows U (2^a) P → Fin ((b+1+a)+1) → Bool
  | .inl u => word false (fun j => z (.inl (u,j))) false (fun _ => false)
  | .inr (.inl i) => word false ((numberWords a).symm i) true (fun j => z (.inr (i,j)))
  | .inr (.inr _) => word true ((numberWords a).symm (zeroCode a)) false (fun _ => false)

private theorem prepare_eval (row : Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (fun j => (prepare row j).eval z) = rowWord z row := by
  rcases row with u | i | p <;> exact word_map (StatementCircuit.Expr.eval z) ..

private theorem word_size {σ : Type*} {a b : ℕ} (p m : Expr σ) (l : Fin a → Expr σ)
    (v : Fin b → Expr σ) (hp : p.size = 1) (hm : m.size = 1) (hl : ∀ i, (l i).size = 1)
    (hv : ∀ i, (v i).size = 1) (j : Fin ((b+1+a)+1)) : (word p l m v j).size = 1 := by
  have he := word_map StatementCircuit.Expr.size p l m v
  have hc : word (1 : ℕ) (fun _ : Fin a => 1) 1 (fun _ : Fin b => 1) = fun _ => 1 := by
    have hz := word_map (fun _ : Unit => (1 : ℕ)) () (fun _ : Fin a => ()) () (fun _ : Fin b => ())
    exact hz.symm
  change (StatementCircuit.Expr.size ∘ word p l m v) j = _
  rw [he, hp, hm, show StatementCircuit.Expr.size ∘ l = fun _ => 1 from funext hl,
    show StatementCircuit.Expr.size ∘ v = fun _ => 1 from funext hv, hc]

private theorem prepare_size (row : Rows U (2^a) P) (j : Fin ((b+1+a)+1)) :
    (prepare row j).size = 1 := by
  rcases row with u | i | p <;> exact word_size _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl) j

private theorem row_key (z : MarkerPins U a b → Bool) (row : Rows U (2^a) P) :
    value (rowWord z row) / 2^b = key (readLabel z) row := by
  rcases row with u | i | p
  · simp [rowWord, word_key, key, readLabel, numberWords]
  · simp [rowWord, word_key, key]
  · simp [rowWord, word_key, key, zeroCode]

private noncomputable def positionCheck (i : Fin (2^b)) : Expr (Pins b ((b+1+a)+1)) :=
  .or (.not (.input (i, tagPin a b))) <| every (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i, positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit)

private theorem positionCheck_eval (i : Fin (2^b)) (z : Pins b ((b+1+a)+1) → Bool) :
    (positionCheck i).eval z = true ↔
      z (i,tagPin a b) = true → value (fun j => z (i,positionPin a b j)) = i.val := by
  have bitCheck (j : Fin b) :
      (if (numberWords b).symm i j then (.input (i,positionPin a b j) : Expr _)
        else .not (.input (i,positionPin a b j))).eval z = true ↔
        z (i,positionPin a b j) = (numberWords b).symm i j := by
    cases (numberWords b).symm i j <;> simp [StatementCircuit.Expr.eval]
  have whole : (∀ j, z (i,positionPin a b j) = (numberWords b).symm i j) ↔
      value (fun j => z (i,positionPin a b j)) = i.val := by
    rw [← value_encode i, (value_injective b).eq_iff, funext_iff]
  cases h : z (i,tagPin a b) <;> simp [positionCheck, StatementCircuit.Expr.eval, every_eval, h, bitCheck, whole]

private theorem positionCheck_size (i : Fin (2^b)) : (positionCheck (a := a) i).size ≤ 3*b+4 := by
  apply Nat.le_trans ?_ (Nat.le_refl _)
  have hs := every_size (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i,positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit) 2 (fun j => by split <;> simp [StatementCircuit.Expr.size])
  dsimp [positionCheck, StatementCircuit.Expr.size] at *
  omega

variable [Fintype U] [Fintype P]

/-- The physical histogram sorting circuit checks all ranks with one sorting network. -/
noncomputable def markerFrame (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    Frame (MarkerPins U a b) Unit :=
  let raw := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  ((phases b le_rfl raw).step positionCheck).step (fun _ => every fun i => .input i)

omit [Fintype P] in
private theorem rowFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool)
    (i : Fin (2^b)) (j : Fin ((b+1+a)+1)) :
    ((Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)).eval z (i,j) =
      rowWord z (layout i) j := by
  have hi : (Frame.initial (id : MarkerPins U a b → MarkerPins U a b)).eval z = z :=
    funext fun v => Frame.initial_eval id z v
  simpa only [Frame.step_eval, hi] using congrFun (prepare_eval (layout i) z) j

/-- The guessed words passing the sorted-row checks are exactly the true marker ranks.
The permutation argument includes every copy of a repeated use row. -/
theorem markerFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (markerFrame layout).eval z () = true ↔
      ∀ i : Fin (2^a), value (fun j => z (.inr (i,j))) = markerRank (readLabel z) i := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  let s := phases b le_rfl f
  obtain ⟨π, hπ⟩ := phases_order f z
  let e := π.trans layout
  have wire (i j) : s.eval z (i,j) = rowWord z (e i) j :=
    (hπ i j).trans (rowFrame_eval layout z (π i) j)
  have hs : Monotone (fun i => key (readLabel z) (e i)) := by
    intro i j hij
    change key (readLabel z) (e i) ≤ key (readLabel z) (e j)
    rw [← row_key z (e i), ← row_key z (e j)]
    apply Nat.div_le_div_right
    have ei : rowWord z (e i) = fun v => s.eval z (i,v) := (funext (wire i)).symm
    have ej : rowWord z (e j) = fun v => s.eval z (j,v) := (funext (wire j)).symm
    rw [ei, ej]
    exact phases_monotone f z hij
  change ((s.step positionCheck).step (fun _ : Unit => every fun i => .input i)).eval z () = true ↔ _
  simp only [Frame.step_eval, every_eval, StatementCircuit.Expr.eval, positionCheck_eval]
  constructor
  · intro h i
    let u := e.symm (.inr (.inl i))
    have hu : e u = .inr (.inl i) := e.apply_symm_apply _
    have step := h u
    simp only [wire, hu, rowWord, word_tag, true_implies, word_position] at step
    exact step.trans (marker_rank_eq (readLabel z) e hs i)
  · intro h i
    rcases hi : e i with u | l | p
    · simp [wire, hi, rowWord]
    · simp only [wire, hi, rowWord, word_tag, true_implies, word_position]
      exact (h l).trans ((marker_rank_eq (readLabel z) e hs l).symm.trans
        (congrArg Fin.val (e.symm_apply_eq.mpr hi.symm)))
    · simp [wire, hi, rowWord]

omit [Fintype P] in
/-- The sole sort and all surrounding scans charge a polynomial in word width
per row. No loop over all parameters is performed for any occurrence. -/
theorem markerFrame_size (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    (markerFrame layout).size ≤ 2^b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) + 1 := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  have h₁ := Frame.step_size_le (Frame.initial id) (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2) 1
    (fun ij => (prepare_size _ _).le)
  change f.size ≤ _ at h₁
  simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, mul_one] at h₁
  have h₂ := phases_size b le_rfl f
  have h₃ := Frame.step_size_le (phases b le_rfl f) positionCheck (3*b+4) (fun i => positionCheck_size i)
  have h₄ := Frame.step_size_le ((phases b le_rfl f).step positionCheck) (fun _ : Unit => every fun i => .input i)
    (2 * 2^b + 1) (fun _ => every_size _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₃ h₄
  change _ ≤ _ at h₄
  exact h₄.trans (by nlinarith only [h₁,h₂,h₃])

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierHistogram.lean
section

/-!
# Physical verification of the occurrence histogram

A use row exposes only its label bits. Each possible label has a rank word and a count word.
Sorting the end markers verifies all ranks. One binary arithmetic scan verifies all the
counts. Thus for fixed use labels there is exactly one accepting assignment to the extra bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U P : Type*} {a b : ℕ}

/-- Input labels of all occurrences, followed by both guessed words for every label. -/
abbrev HistogramPin (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ ArithmeticPin (2 ^ a) b

/-- Decode a bit string for each occurrence as its numerical label. -/
noncomputable def useLabel (x : U × Fin a → Bool) (u : U) : Fin (2 ^ a) :=
  numberWords a (fun j => x (u, j))

private def rankPin : MarkerPins U a b → HistogramPin U a b
  | .inl x => .inl x
  | .inr (i, j) => .inr (i, false, j)

variable [Fintype U] [Fintype P]

/-- Conjoin the sorting and nonwrapping arithmetic circuits on the same guessed rank words. -/
noncomputable def histogramFrame (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Frame (HistogramPin U a b) Unit :=
  (Crossing.parallelFrame ((markerFrame layout).subst (Frame.initial rankPin))
    ((countArithmeticFrame (2 ^ a) b).subst (Frame.initial Sum.inr))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

/-- The physical histogram test accepts exactly the true ranks and counts of the input labels. -/
theorem histogramFrame_eval (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (z : HistogramPin U a b → Bool) :
    (histogramFrame layout).eval z () = true ↔
      (∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
      (∀ i, pinValue (z ∘ Sum.inr) i true = useCount (useLabel (z ∘ Sum.inl)) i) := by
  have h₁ : (Frame.initial (rankPin : MarkerPins U a b → HistogramPin U a b)).eval z = z ∘ rankPin :=
    funext fun i => Frame.initial_eval rankPin z i
  have h₂ : (Frame.initial (Sum.inr : ArithmeticPin (2 ^ a) b → HistogramPin U a b)).eval z =
      z ∘ Sum.inr := funext fun i => Frame.initial_eval Sum.inr z i
  rw [histogramFrame, Frame.step_eval]
  simp only [StatementCircuit.Expr.eval, Bool.and_eq_true, Crossing.parallelFrame_eval_inl,
    Crossing.parallelFrame_eval_inr, Frame.subst_eval, h₁, h₂, markerFrame_eval, countArithmeticFrame_eval]
  change ((∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
    RankEquations (fun i => pinValue (z ∘ Sum.inr) i false) (fun i => pinValue (z ∘ Sum.inr) i true)) ↔ _
  apply and_congr_right
  intro h
  rw [funext h, rankEquations_markerRank_iff, funext_iff]

omit [Fintype P] in
/-- Explicit gate budget for one sort, one arithmetic pass, and the final conjunction. -/
theorem histogramFrame_size (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤
      2 ^ b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) +
        1300 * (2 ^ a + 1) * (b + 1) ^ 2 + 4 := by
  unfold histogramFrame
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Frame.subst_size, Frame.initial_size, zero_add, Crossing.parallelFrame_size,
    Fintype.card_unit, one_mul]
  have h₁ := markerFrame_size layout
  have h₂ := countArithmeticFrame_size (2 ^ a) b
  omega

private theorem capacity (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Fintype.card U + 2 ^ a ≤ 2 ^ b := by
  have h := Fintype.card_congr layout
  simp only [Rows, Fintype.card_fin, Fintype.card_sum] at h
  omega

/-- In a valid padded layout there are at least as many slots as distinct labels.
Consequently the gate count is linear in the padded length times the cube of its bit width. -/
theorem histogramFrame_size_per_row (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤ 3000 * 2 ^ b * (b + 2) ^ 3 := by
  have hcap := capacity layout
  have hpow : 2 ^ a ≤ 2 ^ b := by omega
  have hab := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hrows := Nat.two_pow_pos b
  have htwice : 2 ^ a + 1 ≤ 2 * 2 ^ b := by omega
  apply (histogramFrame_size layout).trans
  calc
    _ ≤ 2 ^ b * ((b+1+b+1) + b^2*(24*(b+1+b+1)+1) + (3*b+4)+2) +
        1300 * (2 * 2 ^ b) * (b+1)^2 + 4 := by gcongr
    _ ≤ _ := by ring_nf; omega

private theorem fits (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (label : U → Fin (2 ^ a))
    (i : Fin (2 ^ a)) (isCount : Bool) :
    (if isCount then useCount label i else markerRank label i) < 2 ^ b := by
  have h := capacity layout
  have rank : (Finset.univ.filter fun u => label u ≤ i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have count : (Finset.univ.filter fun u => label u = i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have := i.isLt
  cases isCount <;> simp only [Bool.false_eq_true, ite_false, ite_true, useCount, markerRank] <;> omega

/-- Unique numerical guess for fixed use-label pins, written in the same MSB-first
encoding read by the verifier. -/
noncomputable def canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) : ArithmeticPin (2 ^ a) b → Bool :=
  fun (i, isCount, j) => (numberWords b).symm
    ⟨if isCount then useCount (useLabel x) i else markerRank (useLabel x) i,
      fits layout (useLabel x) i isCount⟩ j

/-- Decoding either word of the canonical guess recovers the prescribed natural number. -/
theorem canonicalGuess_value (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (x : U × Fin a → Bool)
    (i : Fin (2 ^ a)) (isCount : Bool) :
    pinValue (canonicalGuess layout x) i isCount =
      if isCount then useCount (useLabel x) i else markerRank (useLabel x) i := by
  unfold pinValue canonicalGuess
  exact value_encode _

/-- Once the occurrence label bits are fixed, the whole circuit accepts precisely one
assignment to the guessed rank and count bits. -/
theorem histogramFrame_eval_iff_eq_canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) (g : ArithmeticPin (2 ^ a) b → Bool) :
    (histogramFrame layout).eval (Sum.elim x g) () = true ↔ g = canonicalGuess layout x := by
  rw [histogramFrame_eval]
  change ((∀ i, pinValue g i false = markerRank (useLabel x) i) ∧
    (∀ i, pinValue g i true = useCount (useLabel x) i)) ↔ _
  constructor
  · rintro ⟨hr, hc⟩
    funext ⟨i, s, j⟩
    have hv : pinValue g i s = pinValue (canonicalGuess layout x) i s := by
      rw [canonicalGuess_value]
      cases s
      · exact hr i
      · exact hc i
    exact congrFun (value_injective b hv) j
  · rintro rfl
    exact ⟨fun i => canonicalGuess_value layout x i false, fun i => canonicalGuess_value layout x i true⟩

/-- The certificate multiplicity for each batch of fixed labels is exactly one. -/
theorem histogramFrame_uniqueGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) :
    ∃! g : ArithmeticPin (2 ^ a) b → Bool, (histogramFrame layout).eval (Sum.elim x g) () = true :=
  ⟨canonicalGuess layout x, (histogramFrame_eval_iff_eq_canonicalGuess layout x _).mpr rfl,
    fun g hg => (histogramFrame_eval_iff_eq_canonicalGuess layout x g).mp hg⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedWordCircuit.lean
section

/-! # Shared Boolean circuits for public width calculations

Widths and interval offsets in §§6–7 are binary words. This compiler supplies the local
arithmetic of the sparse descriptor pass. Each occurrence of an operation contributes a
quadratic number of Boolean gates in the word length and reads its inputs by gate references.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Word

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Width operations used to delimit the selected prefix and retain both unused pieces. -/
inductive Op where
  | add | sub | minimum | maximum
  deriving DecidableEq

/-- Numerical semantics; subtraction saturates at zero. -/
def Op.apply : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .minimum => min
  | .maximum => max

private def formula (w : ℕ) (op : Op) (j : Fin w) : Expr (Fin w ⊕ Fin w) :=
  let a := fun i => StatementCircuit.Expr.input (.inl i)
  let b := fun i => StatementCircuit.Expr.input (.inr i)
  match op with
  | .add => addWord a b j
  | .sub => mux (leExpr Sum.inr Sum.inl) (subWord a b j) (.const false)
  | .minimum => mux (leExpr Sum.inl Sum.inr) (a j) (b j)
  | .maximum => mux (leExpr Sum.inl Sum.inr) (b j) (a j)

private theorem zero_value (w : ℕ) : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value, Bool.toNat_false, zero_mul, zero_add] using ih

private theorem eval_formula (w : ℕ) (op : Op) (x : Fin w ⊕ Fin w → Bool)
    (fits : op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) < 2^w) :
    value (fun j => (formula w op j).eval x) =
      op.apply (value (x ∘ Sum.inl)) (value (x ∘ Sum.inr)) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  cases op with
  | add => exact addWord_value x a b fits
  | sub =>
    by_cases h : value (x ∘ Sum.inr) ≤ value (x ∘ Sum.inl)
    · simp only [Op.apply, formula, mux_eval, leExpr_eval, h, decide_true, ite_true]
      exact subWord_value x a b h
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, zero_value, Op.apply, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  | minimum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, min_eq_left h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, min_eq_right (le_of_not_ge h)]; rfl
  | maximum =>
    by_cases h : value (x ∘ Sum.inl) ≤ value (x ∘ Sum.inr)
    · simp only [formula, mux_eval, leExpr_eval, h, decide_true, ite_true, StatementCircuit.Expr.eval,
        Op.apply, max_eq_right h]; rfl
    · simp only [formula, mux_eval, leExpr_eval, h, decide_false, Bool.false_eq_true, ite_false,
        StatementCircuit.Expr.eval, Op.apply, max_eq_left (le_of_not_ge h)]; rfl

private theorem formula_size (w : ℕ) (op : Op) (j : Fin w) :
    (formula w op j).size ≤ 100 * (w + 1) := by
  let a : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inl i)
  let b : Fin w → Expr (Fin w ⊕ Fin w) := fun i => .input (.inr i)
  have ha (i : Fin w) : (a i).size ≤ 1 := le_rfl
  have hb (i : Fin w) : (b i).size ≤ 1 := le_rfl
  have hsum := sumWord_size_le false a b 1 ha hb j
  have hsub := subWord_size_le a b 1 ha hb j
  cases op <;> simp only [formula, addWord, mux, StatementCircuit.Expr.size, leExpr_size] <;>
    dsimp [a,b] at hsum hsub <;> omega

/-- A straight-line formula on binary descriptor fields. -/
inductive WidthExpr (I : Type*) where
  | field (i : I)
  | const (n : ℕ)
  | binary (op : Op) (a b : WidthExpr I)

namespace WidthExpr

variable {I : Type*}

/-- Unbounded natural-number value of a descriptor expression. -/
def eval (x : I → ℕ) : WidthExpr I → ℕ
  | .field i => x i
  | .const n => n
  | .binary op a b => op.apply (a.eval x) (b.eval x)

/-- Every intermediate result fits the installed binary word width. -/
def Fits (w : ℕ) (x : I → ℕ) : WidthExpr I → Prop
  | .field i => x i < 2^w
  | .const n => n < 2^w
  | .binary op a b => a.Fits w x ∧ b.Fits w x ∧ op.apply (a.eval x) (b.eval x) < 2^w

/-- Number of nodes of the descriptor expression. -/
def nodes : WidthExpr I → ℕ
  | .field _ | .const _ => 1
  | .binary _ a b => a.nodes + b.nodes + 1

variable [Fintype I]

/-- Actual AND/OR/NOT gate fragment exposing the word at its output pins. -/
noncomputable def frame (w : ℕ) : WidthExpr I → Frame (I × Fin w) (Fin w)
  | .field i => Frame.initial (fun j => (i,j))
  | .const n => (Frame.initial (id : I × Fin w → _)).step (fun j =>
      .const ((ParseBatchCounts.numberWords w).symm ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
  | .binary op a b => (Crossing.parallelFrame (frame w a) (frame w b)).step (formula w op)

/-- The evaluator implements natural-number arithmetic on every well-sized record. -/
theorem frame_value (w : ℕ) (e : WidthExpr I) (x : I × Fin w → Bool)
    (h : e.Fits w (fun i => value (fun j => x (i,j)))) :
    value (fun j => (e.frame w).eval x j) = e.eval (fun i => value (fun j => x (i,j))) := by
  induction e with
  | field i => simp [frame, eval]
  | const n =>
    change n < 2^w at h
    simp only [frame, Frame.step_eval, StatementCircuit.Expr.eval, eval]
    exact (ParseBatchCounts.value_encode (w := w) ⟨n % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt h)
  | binary op a b ia ib =>
    obtain ⟨ha,hb,hop⟩ := h
    let z := (Crossing.parallelFrame (frame w a) (frame w b)).eval x
    have hleft : value (z ∘ Sum.inl) = a.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ia ha
    have hright : value (z ∘ Sum.inr) = b.eval (fun i => value (fun j => x (i,j))) := by
      simpa [z,Function.comp_def] using ib hb
    have hbound : op.apply (value (z ∘ Sum.inl)) (value (z ∘ Sum.inr)) < 2^w := by
      rwa [hleft,hright]
    simpa only [frame, Frame.step_eval, eval, ← hleft, ← hright] using eval_formula w op z hbound

/-- The size depends on the number of static arithmetic operations and word bits, regardless
of the widths that the public records represent. -/
theorem frame_size (w : ℕ) (e : WidthExpr I) :
    (e.frame w).size ≤ e.nodes * (100 * (w+1)^2) := by
  induction e with
  | field i => simp [frame]
  | const n =>
    have h := Frame.step_size_le (Frame.initial (id : I × Fin w → _))
      (fun j => StatementCircuit.Expr.const ((ParseBatchCounts.numberWords w).symm ⟨n%2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j))
      1 (fun _ => le_rfl)
    simp only [Frame.initial_size, Fintype.card_fin, zero_add, mul_one] at h
    exact h.trans (by simp [nodes]; nlinarith)
  | binary op a b ia ib =>
    have h := Frame.step_size_le (Crossing.parallelFrame (frame w a) (frame w b)) (formula w op)
      (100*(w+1)) (formula_size w op)
    simp only [Crossing.parallelFrame_size, Fintype.card_fin] at h
    change ((Crossing.parallelFrame (a.frame w) (b.frame w)).step (formula w op)).size ≤ _
    apply h.trans
    simp only [nodes, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add ia ib) (by nlinarith)

end WidthExpr
end Packing.Word

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedProfileCounts.lean
section

/-! # Checking a public profile by its counts

The selector words themselves are private. The public protocol can check a profile using
only the fixed list of counts. Summing the counts certifies attainability of the exact
histogram used by the tensor identity, also for an empty match.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing.Profile Word VPVNP.VerifierNetwork ParseBatchSort

private def letters {A j : ℕ} (p : Fin A → ℕ) (hj : ∑ a, p a = j) :
    ((a : Fin A) × Fin (p a)) ≃ Fin j := finSigmaFinEquiv.trans (finCongr hj)

/-- A count tuple occurs among the joint profiles exactly when its entries sum to the matched
block count. One witness word orders all occurrences by their letter. -/
theorem profile_iff_total {A j : ℕ} (p : Fin A → ℕ) : p ∈ profiles A j ↔ ∑ a, p a = j := by
  constructor
  · rintro hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    simpa using (cableWidth u rfl (fun _ => 1)).symm
  · intro hj
    let e := letters p hj
    let word : Fin j → Fin A := fun i => (e.symm i).1
    refine Finset.mem_image.mpr ⟨word, Finset.mem_univ _, ?_⟩
    funext a
    change (Finset.univ.filter fun i => word i = a).card = p a
    rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_sigma]
    simp [word]

/-- The width of the running total includes enough carry bits even for malformed profiles. -/
theorem profile_sum_fits {A w : ℕ} (p : Fin A → ℕ) (hp : ∀ a, p a < 2^w) :
    ∑ a, p a < 2^(w + Nat.clog 2 (A+1)) := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hp a).le)
  have hg := Nat.le_pow_clog (by decide : 1 < 2) (A+1)
  rw [pow_add]
  calc
    _ ≤ A * 2^w := by simpa using bound
    _ < (A+1) * 2^w := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (2^w) hg

private def totalExpr {A : ℕ} : List (Fin A) → WidthExpr (Option (Fin A))
  | [] => .const 0
  | a :: as => .binary .add (.field (some a)) (totalExpr as)

private theorem total_value {A : ℕ} (p : Option (Fin A) → ℕ) (xs : List (Fin A)) :
    (totalExpr xs).eval p = (xs.map (p ∘ some)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalExpr, WidthExpr.eval, Op.apply, ih]

private theorem total_fits {A W : ℕ} (p : Option (Fin A) → ℕ) (xs : List (Fin A))
    (h : (xs.map (p ∘ some)).sum < 2^W) : (totalExpr xs).Fits W p := by
  induction xs with
  | nil => simp [totalExpr,WidthExpr.Fits]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at h
    exact ⟨by change p (some a) < 2^W; omega, ih (by omega), by simpa [total_value, WidthExpr.eval, Op.apply] using h⟩

private theorem total_nodes {A : ℕ} (xs : List (Fin A)) :
    (totalExpr xs).nodes = 2*xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [totalExpr,WidthExpr.nodes,ih]; omega

private def extend {α : Type*} {w : ℕ} (blank : α) (x : Fin w → α) :
    (h : ℕ) → Fin (w+h) → α
  | 0 => x
  | h+1 => Fin.cons blank (extend blank x h)

private theorem extend_value {w : ℕ} (x : Fin w → Bool) (h : ℕ) :
    value (extend false x h) = value x := by
  induction h with
  | zero => rfl
  | succ h ih => simpa [extend, value] using ih

private theorem extend_map {α β : Type*} {w : ℕ} (f : α → β) (b : α) (x : Fin w → α) (h : ℕ) :
    f ∘ extend b x h = extend (f b) (f ∘ x) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext i
    refine Fin.cases rfl (fun j => congrFun ih j) i

private def widen {A w : ℕ} (h : ℕ) (i : Option (Fin A) × Fin (w+h)) : Expr (Option (Fin A) × Fin w) :=
  extend (.const false) (fun j => .input (i.1,j)) h i.2

private theorem widen_size {A w : ℕ} (h : ℕ) (i : Option (Fin A) × Fin (w+h)) : (widen h i).size = 1 := by
  have he := extend_map BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size
    (.const false : Expr (Option (Fin A) × Fin w)) (fun j => .input (i.1,j)) h
  change _ = 1
  rw [show (widen h i).size = extend 1 (fun _ : Fin w => 1) h i.2 from congrFun he i.2]
  have all (k : ℕ) : ∀ j, extend 1 (fun _ : Fin w => (1 : ℕ)) k j = 1 := by
    intro j
    induction k with
    | zero => rfl
    | succ k ih => exact Fin.cases rfl ih j
  exact all _ _

/-- A public guard on the counts and matched size. Every count field and the matched size use
`w` bits; internal addition uses extra carry bits. The predicate is computed for every
setting of the public bits. -/
theorem exists_profileGuard (A w : ℕ) :
    let W := w + Nat.clog 2 (A+1)
    ∃ f : Frame (Option (Fin A) × Fin w) Unit,
      f.size ≤ (A+1)*W + (2*A+1)*(100*(W+1)^2) + (30*W+3) ∧
      ∀ x, f.eval x () = true ↔
        (fun a : Fin A => value (fun j => x (some a,j))) ∈ profiles A (value (fun j => x (none,j))) := by
  classical
  let h := Nat.clog 2 (A+1)
  let W := w + h
  let big := (Frame.initial (id : Option (Fin A) × Fin w → _)).step (widen h)
  let tot := (totalExpr (List.finRange A)).frame W
  let target : Frame (Option (Fin A) × Fin W) (Fin W) := Frame.initial fun j => (none,j)
  let pair := (Crossing.parallelFrame tot target).subst big
  let test : Expr (Fin W ⊕ Fin W) := .and (leExpr Sum.inl Sum.inr) (leExpr Sum.inr Sum.inl)
  refine ⟨pair.step (fun _ => test), ?_, ?_⟩
  · have hbig : big.size ≤ (A+1)*W := by
      simpa [big,W] using Frame.step_size_le (Frame.initial (id : Option (Fin A) × Fin w → _))
        (widen h) 1 (fun i => (widen_size h i).le)
    have htot : tot.size ≤ (2*A+1)*(100*(W+1)^2) := by
      simpa [tot,total_nodes] using (totalExpr (List.finRange A)).frame_size W
    have ht := Frame.step_size_le pair (fun _ : Unit => test) (30*W+3) (fun _ => by
      dsimp [test,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size]
      rw [leExpr_size,leExpr_size]; omega)
    simp only [Fintype.card_unique, one_mul, pair, Frame.subst_size, Crossing.parallelFrame_size,
      target, Frame.initial_size, add_zero] at ht
    exact ht.trans (Nat.add_le_add_right (Nat.add_le_add hbig htot) _)
  · intro x
    let p := fun i : Option (Fin A) => value (fun j => x (i,j))
    have hwide (i : Option (Fin A)) : value (fun j => big.eval x (i,j)) = p i := by
      trans value (extend false (fun j => x (i,j)) h)
      · apply congrArg value; funext j
        simp only [big,Frame.step_eval,widen]
        exact congrFun (extend_map (fun e : Expr _ => e.eval ((Frame.initial id).eval x))
          (.const false) (fun k : Fin w => .input (i,k)) h) j |>.trans (by
            apply congrArg (fun z => extend false z h j)
            funext k
            simp [BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval])
      · exact extend_value _ _
    have fit := profile_sum_fits (fun a => p (some a)) (fun _ => value_lt _)
    have sumlist : ((List.finRange A).map (p ∘ some)).sum = ∑ i, p (some i) := by
      rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]; rfl
    have hd : (totalExpr (List.finRange A)).Fits W p := total_fits _ _ (sumlist ▸ fit)
    have hleft : value (pair.eval x ∘ Sum.inl) = ∑ a, p (some a) := by
      change value (fun j => pair.eval x (.inl j)) = _
      simp only [pair, Frame.subst_eval, Crossing.parallelFrame_eval_inl,tot]
      have hv : (fun i => value (fun j => big.eval x (i,j))) = p := funext hwide
      have hfit : (totalExpr (List.finRange A)).Fits W (fun i => value (fun j => big.eval x (i,j))) :=
        hv.symm ▸ hd
      rw [(totalExpr (List.finRange A)).frame_value W _ hfit, hv, total_value, sumlist]
    have hright : value (pair.eval x ∘ Sum.inr) = p none := by
      change value (fun j => pair.eval x (.inr j)) = _
      simpa only [pair, Frame.subst_eval, Crossing.parallelFrame_eval_inr, target, Frame.initial_eval]
        using hwide none
    rw [profile_iff_total]
    simp only [Frame.step_eval,test,BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      leExpr_eval,hleft,hright,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨h₁,h₂⟩ => le_antisymm h₁ h₂, fun e => ⟨e.le,e.ge⟩⟩

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankProfiles.lean
section

/-! # Executing public profile choices at all seeds

An accepted fixed-width tuple indexes one and only one term of the physical tensor sum.
Conversely every term has one such tuple, also at a seed with no matched blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m) {A : Type}

/-- Publicly guessed histogram bits, with one fixed-width word per term per seed. -/
abbrev HistogramBits (w : ℕ) := A → Fin e.count → Fin w → Bool

/-- Exactly the public bits accepted by the profile count check at every seed. -/
def Accepted (j : A → ℕ) {w : ℕ} (bits : HistogramBits e (A := A) w) : Prop :=
  ∀ a, (fun t => value (bits a t)) ∈ Crossing.Profile.profiles e.count (j a)

/-- With enough bits for the matched size, accepted transcripts are in bijection with
the actual term indices of the simultaneous profile tensor identity. -/
noncomputable def branches {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w) :
    {bits : HistogramBits e w // Accepted e j bits} ≃ ProfileCounts e j where
  toFun x a := ⟨fun t => value (x.val a t),x.property a⟩
  invFun q := by
    have h (a : A) (t : Fin e.count) : (q a).val t < 2^w :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le ((q a).val i)) (Finset.mem_univ t)).trans_lt
        ((profileCounts_total e j q a).trans_lt (room a))
    let b (a : A) (t : Fin e.count) := (ParseBatchCounts.numberWords w).symm ⟨(q a).val t,h a t⟩
    refine ⟨b, fun a => ?_⟩
    have hb : (fun t => value (b a t)) = (q a).val := funext fun _ => ParseBatchCounts.value_encode _
    rw [hb]
    exact (q a).property
  left_inv x := by
    apply Subtype.ext
    funext a t
    apply value_injective w
    exact ParseBatchCounts.value_encode _
  right_inv q := by
    funext a
    apply Subtype.ext
    funext t
    exact ParseBatchCounts.value_encode _

/-- The physical branch indexed by accepted words has exactly those count values. -/
theorem branches_count {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w)
    (b : {bits : HistogramBits e w // Accepted e j bits}) (a : A) (t : Fin e.count) :
    (((branches e j room) b a).val t) = value (b.val a t) := rfl

/-- Number of gates sufficient for one count checker, including its carry bits. -/
def guardBudget (terms w : ℕ) : ℕ :=
  let W := w + Nat.clog 2 (terms+1)
  (terms+1)*W + (2*terms+1)*(100*(W+1)^2) + (30*W+3)

/-- The actual Boolean check returns one validity bit per seed. A source frame can
supply the matched sizes from the sorting/pool pass and the guessed count words jointly.
Every bit setting, including a malformed word tuple, has the displayed acceptance semantics. -/
theorem exists_checks [Fintype A] {σ : Type*} [Fintype σ] (w : ℕ)
    (source : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ A, f.size ≤ source.size + 1 + Fintype.card A * guardBudget e.count w ∧
      ∀ x, (∀ a, f.eval x a = true) ↔ Accepted e
        (fun a => value (fun j => source.eval x (a,none,j)))
        (fun a t j => source.eval x (a,some t,j)) := by
  classical
  obtain ⟨g,hg,hvalue⟩ := exists_profileGuard e.count w
  let one (a : A) := g.subst (Frame.initial (fun i : Option (Fin e.count) × Fin w => (a,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames one
  let pick (a : A) : Σ _ : A, Unit := ⟨a,()⟩
  refine ⟨(joint.select pick).subst source, ?_, fun x => ?_⟩
  · have hlocal (a : A) : (one a).size ≤ guardBudget e.count w := by simpa [one,guardBudget] using hg
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · apply forall_congr'
    intro a
    let z := fun i : Option (Fin e.count) × Fin w => source.eval x (a,i)
    have ha : ((joint.select pick).subst source).eval x a = g.eval z () := by
      simp [pick,he,one,z]
      congr 1
      funext i
      simp
    rw [ha]
    exact hvalue z

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end
