-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ParseBatchStretchScale
import OAI.Computability.BorderVNP.CoverDeckChildFrames
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.RationalHitting.Feasibility
import OAI.Computability.BorderVNP.CoverMotionProgram
import OAI.Computability.BorderVNP.PackedBankProfiles
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.PackedCutCircuit

-- OAI/Computability/BorderVNP/StackFrameCodec.lean
section

/-!
# Fixed-width numerical words and binary stack slots

The sort and arithmetic frames read most significant bits first. The stack
encoding of a natural number instead lists its bits least significant first
and ends at the last one bit. Its encoding of zero is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def present {w : ℕ} (j : Fin w) : Expr (Fin w) :=
  Expr.disjoin (List.ofFn fun k : Fin w =>
    if j ≤ k then .input k.rev else .const false)

private theorem present_eval {w : ℕ} (j : Fin w) (x : Fin w → Bool) :
    (present j).eval x = decide (j.val < (value x).bits.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [present, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    decide_eq_true_eq, Nat.size_eq_bits_len, Nat.lt_size]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hj : j ≤ k
    · have hx : (value x).testBit k.val = true := by
        simpa [hj, Expr.eval, ParseBatchVerifier.value_testBit] using hk
      have hle : 2^k.val ≤ value x := by
        by_contra! h
        simp [Nat.testBit_eq_false_of_lt h] at hx
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans hle
    · simp [hj, Expr.eval] at hk
  · intro hj
    have hn : value x ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hj)
    let k : Fin w := ⟨(value x).log2, (Nat.log2_lt hn).mpr (value_lt _)⟩
    have hk : j ≤ k := (Nat.le_log2 hn).mpr hj
    refine ⟨k,?_⟩
    simpa [hk, Expr.eval, ← ParseBatchVerifier.value_testBit, k] using Nat.testBit_log2 hn

private theorem present_size {w : ℕ} (j : Fin w) : (present j).size ≤ 2*w+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    split <;> rfl

private def natSlot {w : ℕ} : Slots w → Expr (Fin w)
  | (j, none) => .not (present j)
  | (j, some false) => .and (present j) (.not (.input j.rev))
  | (j, some true) => .and (present j) (.input j.rev)

private theorem natSlot_eval {w : ℕ} (x : Fin w → Bool) (i : Slots w) :
    (natSlot i).eval x = padded w (value x).bits i := by
  obtain ⟨j,b⟩ := i
  by_cases hj : j.val < (value x).bits.length
  · have hb : (value x).bits[j.val] = x j.rev :=
      (List.getI_eq_getElem _ hj).symm.trans <|
        (Nat.testBit_eq_inth _ _).symm.trans (ParseBatchVerifier.value_testBit x j)
    cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded, hb]
  · cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded]

/-- Serialize a fixed-width numerical word into its padded canonical binary
stack representation, including the absent slots above its highest one bit. -/
noncomputable def natEncodeFrame (w : ℕ) : Frame (Fin w) (Slots w) :=
  (Frame.initial id).step natSlot

/-- Every stack slot carries the exact symbol or absence flag of `Nat.bits`. -/
theorem natEncodeFrame_correct {w : ℕ} (x : Fin w → Bool) :
    (natEncodeFrame w).eval x = padded w (value x).bits := by
  funext i
  rw [natEncodeFrame, Frame.step_eval]
  have hi : (Frame.initial id).eval x = x := funext fun _ => by simp
  rw [hi]
  exact natSlot_eval x i

/-- The serializer uses quadratically many Boolean gates in the word width. -/
theorem natEncodeFrame_size (w : ℕ) :
    (natEncodeFrame w).size ≤ 12*w*(w+1) := by
  have hs (i : Slots w) : (natSlot i).size ≤ 2*w+4 := by
    obtain ⟨j,b⟩ := i
    have hp := present_size j
    cases b with
    | none => simp only [natSlot, Expr.size]; omega
    | some b => cases b <;> simp only [natSlot, Expr.size] <;> omega
  apply (Frame.step_size_le (Frame.initial id) _ _ hs).trans
  simp [Slots]
  nlinarith

/-- Reverse the slot order and read its true-bit wire. This supplies the
leading zeroes of the fixed-width numerical word for free. -/
noncomputable def natDecodeFrame (w : ℕ) : Frame (Slots w) (Fin w) :=
  Frame.initial fun j => (j.rev,some true)

/-- Deserialization recovers the canonical fixed-width representative. -/
theorem natDecodeFrame_correct {w : ℕ} (a : Fin (2^w)) :
    (natDecodeFrame w).eval (padded w a.val.bits) = (numberWords w).symm a := by
  funext j
  have h := ParseBatchVerifier.value_testBit ((numberWords w).symm a) j.rev
  rw [Fin.rev_rev, value_encode, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at h
  rw [← h, natDecodeFrame, Frame.initial_eval]
  change decide (a.val.bits[j.rev.val]? = some true) = (a.val.bits[j.rev.val]?).getD false
  cases a.val.bits[j.rev.val]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- The deserializer selects existing wires and introduces zero gates. -/
theorem natDecodeFrame_size (w : ℕ) : (natDecodeFrame w).size = 0 := rfl

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/StackFrameArithmetic.lean
section

/-!
# Compiling binary arithmetic on fixed-width numerical words

Both operand words are serialized and joined by the stack language's escaped
pair encoding. The result of the fixed stack program is read in big-endian
order. This construction preserves the full product, including carries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting RationalHitting.StackLanguage
open VPVNP.VerifierNetwork (Frame)
open ParseBatchSort ParseBatchCounts

/-- Wire both operands from numerical inputs into one escaped binary pair. -/
noncomputable def numericPairFrame (w W : ℕ) : Frame (Fin w ⊕ Fin w) (Slots W) :=
  (pairCodeFrame w w W).subst (Crossing.parallelFrame
    ((natEncodeFrame w).subst (Frame.initial Sum.inl))
    ((natEncodeFrame w).subst (Frame.initial Sum.inr)))

/-- Numeric pairing produces exactly the pair accepted by the arithmetic programs. -/
theorem numericPairFrame_correct {w : ℕ} (W : ℕ) (x y : Fin w → Bool) :
    (numericPairFrame w W).eval (Sum.elim x y) =
      padded W (pairCode Nat.bits Nat.bits (value x,value y)) := by
  let a := (value x).bits
  let b := (value y).bits
  have hx : (Frame.initial Sum.inl).eval (Sum.elim x y) = x := funext fun _ => by simp
  have hy : (Frame.initial Sum.inr).eval (Sum.elim x y) = y := funext fun _ => by simp
  have hp : (Crossing.parallelFrame ((natEncodeFrame w).subst (Frame.initial Sum.inl))
      ((natEncodeFrame w).subst (Frame.initial Sum.inr))).eval (Sum.elim x y) =
      Sum.elim (padded w a) (padded w b) := by
    funext i
    cases i <;> simp only [Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr,
      Frame.subst_eval, hx, hy, natEncodeFrame_correct, Sum.elim_inl, Sum.elim_inr, a, b]
  funext i
  rw [numericPairFrame, Frame.subst_eval, hp]
  exact congrFun (pairCodeFrame_correct (Wout := W) a b
    ((Nat.size_eq_bits_len _).symm ▸ Nat.size_le.mpr (value_lt x))
    ((Nat.size_eq_bits_len _).symm ▸ Nat.size_le.mpr (value_lt y))) i

/-- Serialization and pairing together cost at most quadratically many gates. -/
theorem numericPairFrame_size (w W : ℕ) :
    (numericPairFrame w W).size ≤ 24*w*(w+1) + 30*W*(w+1) := by
  simp only [numericPairFrame, Frame.subst_size, Crossing.parallelFrame_size,
    Frame.initial_size, zero_add]
  have h := natEncodeFrame_size w
  have hp := pairCodeFrame_size w w W
  nlinarith only [h,hp]

/-- A fixed two-input binary stack procedure becomes a polynomial-size
numerical Boolean frame when its answer fits the output word. -/
theorem binaryProcedureFrames {op : ℕ × ℕ → ℕ}
    (p : Procedure (pairCode Nat.bits Nat.bits) Nat.bits op)
    (fits : ∀ (w : ℕ) (x y : Fin w → Bool), op (value x,value y) < 2^(2*w)) :
    ∃ C e : ℕ, ∀ w : ℕ, ∃ f : Frame (Fin w ⊕ Fin w) (Fin (2*w)),
      f.size ≤ C*(w+1)^e ∧ ∀ x y : Fin w → Bool,
        value (f.eval (Sum.elim x y)) = op (value x,value y) := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let wb : TimeBound := 3*TimeBound.variable
  let budget : TimeBound := 114*TimeBound.variable^2 +
    .const c * (wb + p.bound.comp wb + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,?_⟩
  intro w
  let W := 3*(w+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let out : Slots (2*w) → Slots W := fun i => (i.1.castLE (by dsimp [W]; omega), i.2)
  refine ⟨(natDecodeFrame (2*w)).subst ((f.select out).subst (numericPairFrame w W)), ?_, ?_⟩
  · simp only [Frame.subst_size, Frame.select_size, natDecodeFrame_size, Nat.add_zero]
    have hp := numericPairFrame_size w W
    have hsum : (numericPairFrame w W).size ≤ 114*(w+1)^2 := by dsimp [W] at hp; nlinarith
    apply (Nat.add_le_add hsum (hc W (p.bound.eval W))).trans
    simpa only [budget,wb,W,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,TimeBound.eval_const,TimeBound.eval_comp]
      using hg (w+1) (by omega)
  · intro x y
    let pair := (value x,value y)
    have hx : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    have hy : (value y).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt y)
    have hpair : (pairCode Nat.bits Nat.bits pair).length+1 ≤ W := by
      simp only [pair,pairCode_length,W]; omega
    obtain ⟨t,ht,he⟩ := p.correct pair
    have sim := programFrame_correct p.program p.input p.output he (W := W)
      (by omega) (ht.trans (p.bound.monotone hpair))
    have hout : ((f.select out).subst (numericPairFrame w W)).eval (Sum.elim x y) =
        padded (2*w) (op pair).bits := by
      funext i
      rw [Frame.subst_eval, Frame.select_eval, numericPairFrame_correct]
      exact congrFun sim (out i)
    let result : Fin (2^(2*w)) := ⟨op pair,fits w x y⟩
    have hd := natDecodeFrame_correct result
    have hn : ((natDecodeFrame (2*w)).subst ((f.select out).subst (numericPairFrame w W))).eval
        (Sum.elim x y) = (numberWords (2*w)).symm result := by
      funext j
      rw [Frame.subst_eval,hout]
      exact congrFun hd j
    rw [hn, value_encode]

/-- An exact full-width product of two numerical words computed by a shared
Boolean frame of polynomial size, uniformly in the input word width. -/
theorem multiplicationFrames :
    ∃ C e : ℕ, ∀ w : ℕ, ∃ f : Frame (Fin w ⊕ Fin w) (Fin (2*w)),
      f.size ≤ C*(w+1)^e ∧ ∀ x y : Fin w → Bool,
        value (f.eval (Sum.elim x y)) = value x * value y := by
  apply binaryProcedureFrames Procedure.binaryMul
  intro w x y
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (value_lt x) (value_lt y)

end StackFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDivision.lean
section

/-! # Public integer divisions for shortening pools

The divisors in a direction pool and a matched block are fixed constants. Compile the actual
stack division procedure into a shared Boolean circuit on the same most-significant-bit-first
words as the public sort, including zero input and words of length zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open StackFrame ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open RationalHitting RationalHitting.StackLanguage

/-- A polynomial-size Boolean DAG computing Euclidean division by a fixed positive constant. -/
theorem fixed_division_frames (d : ℕ) (hd : 0 < d) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin w) (Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x, value (f.eval x) = value x / d := by
  let m : {a : ℕ // 0 < a} := ⟨d,hd⟩
  have hpair : Poly (fun x : ℕ => (x,m)) := StackLanguage.Poly.id.pair (StackLanguage.Poly.const m)
  have h : Poly (fun x : ℕ => x / d) := Cover.Frame.quotient_poly.comp hpair
  obtain ⟨p⟩ := h
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let budget : TimeBound := 12*TimeBound.variable^2 +
    .const c * (TimeBound.variable + p.bound + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,fun w => ?_⟩
  let run := programFrame p.program p.input p.output w (p.bound.eval (w+1))
  let result := (natDecodeFrame w).subst (run.subst (natEncodeFrame w))
  refine ⟨result,?_,fun x => ?_⟩
  · have hcodec : (natEncodeFrame w).size ≤ 12*(w+1)^2 := (natEncodeFrame_size w).trans (by nlinarith)
    have hcost := hc w (p.bound.eval (w+1))
    simp only [result,Frame.subst_size,natDecodeFrame_size,add_zero]
    apply (Nat.add_le_add hcodec hcost).trans
    calc
      _ ≤ 12*(w+1)^2 + c*((w+1) + p.bound.eval (w+1) + 3)^2 := by gcongr; omega
      _ ≤ _ := by simpa [budget] using hg (w+1) (by omega)
  · have hl : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    obtain ⟨t,ht,he⟩ := p.correct (value x)
    have hlen : (code (value x)).length + 1 ≤ w+1 := Nat.add_le_add_right hl 1
    have hrun := programFrame_correct p.program p.input p.output he (W := w) hl
      (ht.trans (p.bound.monotone hlen))
    have hr : (run.subst (natEncodeFrame w)).eval x = padded w (value x / d).bits := by
      funext j
      rw [Frame.subst_eval, natEncodeFrame_correct]
      exact congrFun hrun j
    let q : Fin (2^w) := ⟨value x / d, (Nat.div_le_self _ _).trans_lt (value_lt x)⟩
    have heq : result.eval x = (numberWords w).symm q := by
      funext j
      rw [show result.eval x j = (natDecodeFrame w).eval ((run.subst (natEncodeFrame w)).eval x) j
        by simp only [result, Frame.subst_eval], hr]
      exact congrFun (natDecodeFrame_correct q) j
    rw [heq,value_encode]

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedPoolCircuit.lean
section

/-! # Computing simultaneous seed pool sizes

The incoming widths of the permuted direction bins determine the number of whole crossing
blocks available at a seed. This circuit computes the minimum, integer quotient and common
width on the same binary representation as the sparse histogram and clipping passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Word Shortening.SeedIntervals
open scoped Classical

private def minimumExpr {D : ℕ} [NeZero D] : List (Fin D) → WidthExpr (Fin D)
  | [] => .field 0
  | i :: rest => .binary .minimum (.field i) (minimumExpr rest)

private theorem minimum_lower {D : ℕ} [NeZero D] (x : Fin D → ℕ) (a : ℕ)
    (h : ∀ i, a ≤ x i) (is : List (Fin D)) : a ≤ (minimumExpr is).eval x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact le_min (h i) ih

private theorem minimum_upper {D : ℕ} [NeZero D] (x : Fin D → ℕ) {i : Fin D}
    {is : List (Fin D)} (h : i ∈ is) : (minimumExpr is).eval x ≤ x i := by
  induction is with
  | nil => simp at h
  | cons j is ih =>
    rcases List.mem_cons.mp h with rfl | hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hi)

private theorem least_le {D : ℕ} [NeZero D] (x : Fin D → ℕ) (i : Fin D) :
    Epoch.leastCount x ≤ x i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))

private theorem least_attained {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    ∃ i, x i = Epoch.leastCount x := by
  classical
  obtain ⟨i, _, h⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (Finset.univ_nonempty.image x))
  exact ⟨i,h⟩

private theorem minimum_eq {D : ℕ} [NeZero D] (x : Fin D → ℕ) :
    (minimumExpr (List.finRange D)).eval x = Epoch.leastCount x := by
  obtain ⟨i,hi⟩ := least_attained x
  exact le_antisymm (hi ▸ minimum_upper x (List.mem_finRange i))
    (minimum_lower x _ (least_le x) _)

private theorem least_div {D : ℕ} [NeZero D] (x : Fin D → ℕ) (k : ℕ) :
    Epoch.leastCount (fun i => x i / k) = Epoch.leastCount x / k := by
  obtain ⟨i,hi⟩ := least_attained x
  obtain ⟨j,hj⟩ := least_attained (fun i => x i / k)
  exact le_antisymm (by simpa only [hi] using least_le (fun i => x i / k) i)
    (by rw [← hj]; exact Nat.div_le_div_right (least_le x j))

private theorem minimum_fits {D : ℕ} [NeZero D] (w : ℕ) (x : Fin D → ℕ)
    (h : ∀ i, x i < 2^w) (is : List (Fin D)) : (minimumExpr is).Fits w x := by
  induction is with
  | nil => exact h 0
  | cons i is ih => exact ⟨h i, ih, (min_le_left _ _).trans_lt (h i)⟩

/-- Public expression for multiplication by a fixed small layout constant. -/
def scaleExpr {I : Type*} (i : I) : ℕ → WidthExpr I
  | 0 => .const 0
  | k+1 => .binary .add (scaleExpr i k) (.field i)

/-- Scaling reads one field and returns its full natural multiple. -/
theorem scale_eval {I : Type*} (x : I → ℕ) (i : I) (k : ℕ) :
    (scaleExpr i k).eval x = k*x i := by
  induction k with
  | zero => simp [scaleExpr,WidthExpr.eval]
  | succ k ih => simp [scaleExpr,WidthExpr.eval,Op.apply,ih,Nat.succ_mul]

/-- Every intermediate multiple fits whenever the field and final product fit. -/
theorem scale_fits {I : Type*} (w : ℕ) (x : I → ℕ) (i : I) (k : ℕ)
    (h : x i < 2^w) (hk : k*x i < 2^w) : (scaleExpr i k).Fits w x := by
  induction k with
  | zero => exact Nat.two_pow_pos _
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    exact ⟨ih (by omega), h, by simpa only [Op.apply, WidthExpr.eval, scale_eval] using hk⟩

/-- The first word is the actual profile multiplicity and the second is the width selected
in each direction. The polynomial depends only on the fixed crossing dimension and block
width. -/
theorem seed_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin D × Fin w) (Fin w ⊕ Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x : Fin D × Fin w → Bool,
        let cnt := fun i => value (fun j => x (i,j))
        let b := Epoch.leastCount (fun i => cnt i / D) / m
        value (f.eval x ∘ Sum.inl) = b ∧ value (f.eval x ∘ Sum.inr) = b*m := by
  obtain ⟨c,e,hd⟩ := fixed_division_frames (D*m) (Nat.mul_pos (NeZero.pos _) hm)
  let q := minimumExpr (List.finRange D)
  let s := scaleExpr () m
  let constant := (q.nodes + s.nodes) * 100 + c
  refine ⟨constant, max 2 e, fun w => ?_⟩
  obtain ⟨div, hc, hv⟩ := hd w
  let mult := (s.frame w).subst (Frame.initial (fun i : Unit × Fin w => i.2))
  let both := Crossing.parallelFrame (Frame.initial (id : Fin w → Fin w)) mult
  let result := both.subst (div.subst (q.frame w))
  refine ⟨result, ?_, fun x => ?_⟩
  · simp only [result, Frame.subst_size, both, Crossing.parallelFrame_size, mult,
      Frame.initial_size, zero_add]

    have h₂ : (w+1)^2 ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have he : (w+1)^e ≤ (w+1)^(max 2 e) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hq := (q.frame_size w).trans (Nat.mul_le_mul_left q.nodes (Nat.mul_le_mul_left 100 h₂))
    have hs := (s.frame_size w).trans (Nat.mul_le_mul_left s.nodes (Nat.mul_le_mul_left 100 h₂))
    have hdiv := hc.trans (Nat.mul_le_mul_left c he)
    dsimp [constant]
    nlinarith only [hq,hs,hdiv]
  · let cnt := fun i => value (fun j => x (i,j))
    let y := (div.subst (q.frame w)).eval x
    let b := Epoch.leastCount (fun i => cnt i / D) / m
    have hq : value ((q.frame w).eval x) = Epoch.leastCount cnt :=
      (q.frame_value w x (minimum_fits w cnt (fun i => value_lt _) _)).trans (minimum_eq cnt)
    have hy : value y = b := by
      have hfun : y = div.eval ((q.frame w).eval x) := funext fun j => Frame.subst_eval _ _ _ _
      rw [hfun,hv,hq]
      simp only [b,least_div,Nat.div_div_eq_div_mul]
    have hb : b*m < 2^w := (Nat.div_mul_le_self _ _).trans_lt
      ((least_le (fun i => cnt i / D) 0).trans_lt ((Nat.div_le_self _ _).trans_lt (value_lt _)))
    let z := fun i : Unit × Fin w => y i.2
    have hsz : s.Fits w (fun u => value (fun j => z (u,j))) :=
      scale_fits w _ () m (value_lt _) (by change m * value y < 2^w; rw [hy,Nat.mul_comm]; exact hb)
    have hleft : result.eval x ∘ Sum.inl = y := by
      funext j
      simp [result, both, y, Frame.subst_eval, Crossing.parallelFrame_eval_inl]
    have hright : result.eval x ∘ Sum.inr = (s.frame w).eval z := by
      funext j
      simp only [Function.comp_apply,result,Frame.subst_eval,both,Crossing.parallelFrame_eval_inr,
        mult]
      congr 1
      funext i
      simp [z,y]
    refine ⟨hleft ▸ hy, ?_⟩
    rw [hright, s.frame_value w z hsz, scale_eval]
    change m * value y = b*m
    rw [hy,Nat.mul_comm]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedPoolWords.lean
section

/-! # The public bin directory for one simultaneous replacement

The prior scan supplies one binary population at every bin. Permuted counts are shared
between the computations of all direction pools, and each seed's block number and width
are retained once. Reading the width of the inverse seed permutation gives the prefix to
take at the corresponding direction of an old bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open VPVNP.VerifierNetwork ParseBatchSort Shortening.SeedIntervals
open scoped Classical

/-- Repeat a single Boolean fragment at a fixed array of input wire maps, sharing all
earlier gates and retaining each row of outputs. -/
theorem copies {I O σ A : Type*} [Fintype I] [Fintype O] [Fintype σ] [Fintype A]
    (f : Frame I O) (pins : A → I → σ) :
    ∃ joint : Frame σ (A × O), joint.size ≤ 1 + Fintype.card A * f.size ∧
      ∀ x a j, joint.eval x (a,j) = f.eval (x ∘ pins a) j := by
  let row (a : A) := f.subst (Frame.initial (pins a))
  obtain ⟨g,hg,he⟩ := Crossing.exists_parallelFrames row
  refine ⟨g.select (fun p => ⟨p.1,p.2⟩),?_,?_⟩
  · simpa [row] using hg
  · intro x a j
    rw [Frame.select_eval,he,Frame.subst_eval]
    congr 1
    funext i
    simp [Function.comp_apply]

/-- Count, direction-pool width, number of blocks, common seed width, and the selected
prefix for each direction in an old bin. -/
abbrev LocalWord (D : ℕ) := Fin 4 ⊕ Fin D

/-- Numerical values of the public words of the actual geometric allocator. -/
noncomputable def localWord {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ}
    (N : Crossing.Network D P bits) {A : Type} (bin : N.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (m : ℕ) (a : A) : LocalWord D → ℕ :=
  Sum.elim ![count N bin a, count N bin a / D, blocks N bin perm m a, common N bin perm m a]
    (take N bin perm m a)

/-- All bin records are computed by one DAG of linear size in the number of bins and
polynomial size in the binary word width. Every output denotes the actual geometric quantity. -/
theorem directory_frames (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C e : ℕ, ∀ w {A : Type} [Fintype A] (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame (A × Fin w) (A × LocalWord D × Fin w),
        f.size ≤ 2 + Fintype.card A * (C*(w+1)^e) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
          (bin : N.Edge → Option A) (x : A × Fin w → Bool),
          (∀ a, value (fun j => x (a,j)) = count N bin a) →
          ∀ a f', value (fun j => f.eval x (a,f',j)) = localWord N bin perm m a f' := by
  obtain ⟨C,e, hs⟩ := seed_frames D m hm
  obtain ⟨C',e', hq⟩ := fixed_division_frames D (NeZero.pos _)
  refine ⟨C'+C,max e e',fun w A _ perm => ?_⟩
  obtain ⟨s,sc,se⟩ := hs w
  obtain ⟨d,dc,de⟩ := hq w
  obtain ⟨seeds,hsize,hseed⟩ := copies s (fun (a : A) (i : Fin D × Fin w) => (perm i.1 a,i.2))
  obtain ⟨pools,psize,hpool⟩ := copies d (fun (a : A) (j : Fin w) => (a,j))
  let raw := Crossing.parallelFrame (Frame.initial (id : A × Fin w → _))
    (Crossing.parallelFrame pools seeds)
  let pins : A × LocalWord D × Fin w → (A × Fin w) ⊕ ((A × Fin w) ⊕ (A × (Fin w ⊕ Fin w))) :=
    fun ⟨a,word,j⟩ => word.elim
      (fun k => ![Sum.inl (a,j), Sum.inr (.inl (a,j)),
        Sum.inr (.inr (a,.inl j)), Sum.inr (.inr (a,.inr j))] k)
      (fun i => Sum.inr (.inr ((perm i).symm a,.inr j)))
  refine ⟨raw.select pins,?_,?_⟩
  · have p : (w+1)^e ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have p' : (w+1)^e' ≤ (w+1)^(max e e') := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h1 := sc.trans (Nat.mul_le_mul_left C p)
    have h2 := dc.trans (Nat.mul_le_mul_left C' p')
    simp only [Frame.select_size,raw,Crossing.parallelFrame_size,Frame.initial_size,zero_add]
    calc
      _ ≤ (1 + Fintype.card A * (C' * (w+1)^(max e e'))) +
        (1 + Fintype.card A * (C * (w+1)^(max e e'))) :=
        Nat.add_le_add (psize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _))
          (hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _))
      _ = _ := by ring
  · intro P bits N bin x hx a k
    have hbs (a : A) :
        value (fun j => seeds.eval x (a,.inl j)) = blocks N bin perm m a ∧
        value (fun j => seeds.eval x (a,.inr j)) = common N bin perm m a := by
      simp only [hseed, Function.comp_def]
      simpa only [Function.comp_def,hx,blocks,common] using
        se (fun p => x (perm p.1 a,p.2))
    have hp (a : A) : value (fun j => pools.eval x (a,j)) = count N bin a / D := by
      simp only [hpool, Function.comp_def]
      simpa only [Function.comp_apply, hx] using de (fun j => x (a,j))
    cases k with
    | inr i =>
      simpa [pins,raw,localWord,take] using (hbs ((perm i).symm a)).2
    | inl i =>
      fin_cases i
      · simpa [pins,raw,localWord] using hx a
      · simpa [pins,raw,localWord] using hp a
      · simpa [pins,raw,localWord] using (hbs a).1
      · simpa [pins,raw,localWord] using (hbs a).2

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBandCircuit.lean
section

/-! # Emitting the boundaries of every direction band

For each bin the common width of its inverse seed determines the right end of a prefix.
The two adjacent residual cuts and the final tail are computed without iterating over any
cable bits. All output rows share the DAG supplying the bin directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PoolCircuit

open Word Shortening.SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

private def endpointExpr (D : ℕ) (b : Band D) (right : Bool) : WidthExpr (LocalWord D) :=
  let pool := Sum.inl 1
  match b, right with
  | none, false => scaleExpr pool D
  | none, true => .field (.inl 0)
  | some (i,true), false => scaleExpr pool i.val
  | some (i,false), true => scaleExpr pool (i.val+1)
  | some (i,_), _ => .binary .add (scaleExpr pool i.val) (.field (.inr i))

/-- Choose the left or right endpoint of the allocator's actual cut interval. -/
def bandEnd {D : ℕ} (c pool : ℕ) (take : Fin D → ℕ) (b : Band D) (right : Bool) : ℕ :=
  if right then (bandCuts c pool take b).2 else (bandCuts c pool take b).1

private theorem endpoint_eval {D : ℕ} (x : LocalWord D → ℕ) (b : Band D) (r : Bool) :
    (endpointExpr D b r).eval x = bandEnd (x (.inl 0)) (x (.inl 1)) (fun i => x (.inr i)) b r := by
  rcases b with _ | ⟨i,t⟩
  · cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,scale_eval]
  · cases t <;> cases r <;> simp [endpointExpr,bandEnd,bandCuts,WidthExpr.eval,Op.apply,scale_eval]

private theorem endpoint_fits {D w : ℕ} (x : LocalWord D → ℕ)
    (h : ∀ j, x j < 2^w) (hd : D * x (.inl 1) ≤ x (.inl 0))
    (ht : ∀ i, x (.inr i) ≤ x (.inl 1)) (b : Band D) (r : Bool) :
    (endpointExpr D b r).Fits w x := by
  let pool := x (.inl 1)
  have hscale (k : ℕ) (hk : k ≤ D) : (scaleExpr (.inl 1) k).Fits w x :=
    scale_fits w _ _ _ (h _) ((Nat.mul_le_mul_right pool hk).trans_lt (hd.trans_lt (h _)))
  rcases b with _ | ⟨i,t⟩
  · cases r
    · exact hscale D le_rfl
    · exact h _
  · have hadd : (.binary .add (scaleExpr (.inl 1) i.val) (.field (.inr i)) :
        WidthExpr (LocalWord D)).Fits w x := by
      refine ⟨hscale i.val i.isLt.le,h _,?_⟩
      simp only [Op.apply,WidthExpr.eval,scale_eval]
      calc
        i.val * pool + x (.inr i) ≤ i.val * pool + pool := Nat.add_le_add_left (ht i) _
        _ = (i.val+1) * pool := (Nat.succ_mul _ _).symm
        _ ≤ D * pool := Nat.mul_le_mul_right _ i.isLt
        _ < _ := hd.trans_lt (h _)
    cases t <;> cases r
    · exact hadd
    · exact hscale _ i.isLt
    · exact hscale _ i.isLt.le
    · exact hadd

/-- Total number of arithmetic operations across the fixed one-bin cuts. -/
def endpointNodes (D : ℕ) : ℕ :=
  ∑ i : Band D × Bool, (endpointExpr D i.1 i.2).nodes

/-- Emit both endpoints for every band of every bin. The gate cost scales linearly with
the number of bins; the geometric dimension occurs only in the fixed multiplier. -/
theorem endpoints_frame {A σ : Type*} [Fintype A] [Fintype σ] (D w : ℕ)
    (directory : Frame σ (A × LocalWord D × Fin w)) :
    ∃ f : Frame σ (A × Band D × Bool × Fin w),
      f.size ≤ directory.size + 1 + Fintype.card A * (endpointNodes D * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (a : A),
        let fields := fun i => value (fun j => directory.eval x (a,i,j))
        D * fields (.inl 1) ≤ fields (.inl 0) →
        (∀ d, fields (.inr d) ≤ fields (.inl 1)) →
        ∀ b r, value (fun j => f.eval x (a,b,r,j)) =
          bandEnd (fields (.inl 0)) (fields (.inl 1)) (fun i => fields (.inr i)) b r := by
  let row (i : A × (Band D × Bool)) :=
    ((endpointExpr D i.2.1 i.2.2).frame w).subst (Frame.initial (fun p => (i.1,p)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames row
  let names (z : A × Band D × Bool × Fin w) : Σ _ : A × (Band D × Bool), Fin w :=
    ⟨(z.1,z.2.1,z.2.2.1),z.2.2.2⟩
  refine ⟨(joint.select names).subst directory, ?_, ?_⟩
  · have hsum : (∑ i, (row i).size) ≤ Fintype.card A * (endpointNodes D * (100*(w+1)^2)) := by
      simp only [row, Frame.subst_size, Frame.initial_size,zero_add]
      calc
        _ ≤ ∑ i : A × (Band D × Bool), (endpointExpr D i.2.1 i.2.2).nodes * (100*(w+1)^2) :=
          Finset.sum_le_sum (fun i _ => (endpointExpr D i.2.1 i.2.2).frame_size w)
        _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,endpointNodes,mul_assoc,Nat.cast_id]
    rw [Frame.subst_size,Frame.select_size]
    omega
  · intro x a fields hd ht b r
    let z := fun i : LocalWord D × Fin w => directory.eval x (a,i)
    have hz : (fun j => (joint.select names).eval (directory.eval x) (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      funext j
      simp only [Frame.select_eval, names,he,row,Frame.subst_eval]
      congr 1
      funext i
      simp [z]
    have hv : (fun j => ((joint.select names).subst directory).eval x (a,b,r,j)) =
        ((endpointExpr D b r).frame w).eval z := by
      simpa only [Frame.subst_eval] using hz
    rw [hv, (endpointExpr D b r).frame_value w z (endpoint_fits fields (fun i => value_lt _) hd ht b r),
      endpoint_eval]

end Packing.PoolCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticTerminalCircuit.lean
section

/-!
# Writing terminal-site names from the inverse seed permutation

For each candidate hook the axis is known from the static layout. A shared
Boolean circuit supplies the seed number. Two fixed-scale additions compute
the positive and negative terminal rows; the orientation selector can choose
either one without duplicating the circuit producing the seed numbers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticTerminalCircuit

open Packing Packing.Word ParseBatchSort VPVNP.VerifierNetwork StaticRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)

/-- The physical template row of one of the two signed terminals on the given axis. -/
noncomputable def terminalCode (d : Fin D) (side : Bool) : Fin (Fintype.card (TemplateSite e)) :=
  Fintype.equivFin (TemplateSite e) (.inr (.inl (d,side)))

/-- The reserved rectangle's address at a dynamic seed number. -/
noncomputable def address (oldSites : ℕ) (d : Fin D) (side : Bool) (seed : ℕ) : ℕ :=
  oldSites + ((terminalCode e d side).val + Fintype.card (TemplateSite e) * seed)

/-- This arithmetic address is the actual terminal site in the sewn network's
static row embedding. -/
theorem address_eq_siteRow {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} {oldSites seeds : ℕ} (old : p.layout.Site ↪ Fin oldSites)
    (seed : A ↪ Fin seeds) (a : A) (d : Fin D) (side : Bool) :
    address e oldSites d side (seed a).val =
      (siteRows e p old seed (.inr ⟨a,.inr (.inl (d,side))⟩)).val := rfl

/-- All addresses fit a single word whenever the static site rectangle fits. -/
theorem address_fits (oldSites seeds w : ℕ) (d : Fin D) (side : Bool) {seed : ℕ}
    (hs : seed < seeds) (hcapacity : siteCapacity e oldSites seeds ≤ 2^w) :
    address e oldSites d side seed < 2^w := by
  apply lt_of_lt_of_le _ hcapacity
  unfold address siteCapacity
  apply Nat.add_lt_add_left
  calc
    (terminalCode e d side).val + Fintype.card (TemplateSite e) * seed
        < Fintype.card (TemplateSite e) + Fintype.card (TemplateSite e) * seed :=
      Nat.add_lt_add_right (terminalCode e d side).isLt _
    _ = Fintype.card (TemplateSite e) * (seed+1) := by ring
    _ ≤ seeds * Fintype.card (TemplateSite e) := by
      rw [Nat.mul_comm seeds]
      exact Nat.mul_le_mul_left _ hs

private noncomputable def expression (oldSites : ℕ) (d : Fin D) (side : Bool) : WidthExpr Unit :=
  .binary .add (.const (oldSites + (terminalCode e d side).val))
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e)))

/-- Number of word-expression nodes per signed terminal; it depends only on the fixed template. -/
def nodeBudget : ℕ := (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2

private theorem expression_value (oldSites : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ) :
    (expression e oldSites d side).eval x = address e oldSites d side (x ()) := by
  simp only [expression, WidthExpr.eval, Op.apply, PoolCircuit.scale_eval, address, Nat.add_assoc]

private theorem expression_fits (oldSites w : ℕ) (d : Fin D) (side : Bool) (x : Unit → ℕ)
    (hx : x () < 2^w) (haddr : address e oldSites d side (x ()) < 2^w) :
    (expression e oldSites d side).Fits w x := by
  unfold address at haddr
  refine ⟨by change oldSites + _ < _; omega, PoolCircuit.scale_fits _ _ _ _ hx (by omega), ?_⟩
  simpa only [Op.apply, WidthExpr.eval, PoolCircuit.scale_eval, Nat.add_assoc] using haddr

private theorem expression_nodes (oldSites : ℕ) (d : Fin D) (side : Bool) :
    (expression e oldSites d side).nodes = nodeBudget e := by
  change 1 + (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 1 =
    (PoolCircuit.scaleExpr () (Fintype.card (TemplateSite e))).nodes + 2
  omega

/-- Compute both signed endpoint addresses for every candidate in parallel.
All candidates share the source frame, so its gates are charged once. -/
theorem exists_terminalFrame {U σ : Type*} [Fintype U] [Fintype σ] (oldSites : ℕ)
    (axis : U → Fin D) (w : ℕ) (source : Frame σ (U × Fin w)) :
    ∃ f : Frame σ (U × Bool × Fin w),
      f.size ≤ source.size + 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) ∧
      ∀ (x : σ → Bool) (u : U) (side : Bool),
        let seed := value (fun j => source.eval x (u,j))
        address e oldSites (axis u) side seed < 2^w →
        value (fun j => f.eval x (u,side,j)) = address e oldSites (axis u) side seed := by
  let single (v : U × Bool) :=
    ((expression e oldSites (axis v.1) v.2).frame w).subst
      (Frame.initial (fun z : Unit × Fin w => (v.1,z.2)))
  obtain ⟨joint,hsize,heval⟩ := Crossing.exists_parallelFrames single
  let out (z : U × Bool × Fin w) : Σ _ : U × Bool, Fin w := ⟨(z.1,z.2.1),z.2.2⟩
  refine ⟨(joint.select out).subst source, ?_, ?_⟩
  · have hs (v : U × Bool) : (single v).size ≤ nodeBudget e * (100*(w+1)^2) := by
      simp only [single, Frame.subst_size, Frame.initial_size, zero_add]
      simpa only [expression_nodes] using (expression e oldSites (axis v.1) v.2).frame_size w
    have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hs v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul] at h
    change (∑ v : U × Bool, (single v).size) ≤ (Fintype.card U * 2) *
      (nodeBudget e * (100*(w+1)^2)) at h
    have hsum : joint.size ≤ 1 + Fintype.card U * (2 * nodeBudget e * (100*(w+1)^2)) := by
      apply hsize.trans
      exact Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using h) 1
    simp only [Frame.subst_size, Frame.select_size]
    omega
  · intro x u side seed h
    let z (i : Unit × Fin w) := source.eval x (u,i.2)
    let fields (i : Unit) := value (fun j => z (i,j))
    have hv : (fun j => ((joint.select out).subst source).eval x (u,side,j)) =
        ((expression e oldSites (axis u) side).frame w).eval z := by
      funext j
      simp [Frame.subst_eval, out, heval, single, z]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((expression e oldSites (axis u) side).frame_value w z
      (expression_fits e oldSites w (axis u) side fields (value_lt _) h)).trans
      (expression_value e oldSites (axis u) side fields)

end Shortening.StaticTerminalCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticRowCircuit.lean
section

/-!
# Boolean serializer for the old-band rectangles

Every reserved output row has a statically known kind and band. Its enable
bit uses only the old-row occupancy, old charge bit, and the band's matchedBand
flag. Empty matched intervals still own both hooks. Absent rows emit the
designated padding-site loop with width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Occupancy, old charge and endpoint orientation input pins. -/
inductive Flag | occupied | charged | positive deriving DecidableEq
instance : Fintype Flag := ⟨{.occupied,.charged,.positive}, by intro f; cases f <;> simp⟩

/-- Input words for one reserved row. Terminal words are the two seed-site addresses. -/
inductive Word | oldSrc | oldDst | span | terminalPos | terminalNeg | pad deriving DecidableEq
instance : Fintype Word := ⟨{.oldSrc,.oldDst,.span,.terminalPos,.terminalNeg,.pad}, by intro f; cases f <;> simp⟩

/-- Word columns of each candidate edge row. Its occupancy bit is emitted separately. -/
inductive Column | src | dst | width deriving DecidableEq
instance : Fintype Column := ⟨{.src,.dst,.width}, by intro f; cases f <;> simp⟩

/-- One fixed input block per candidate row. -/
abbrev Input (w : ℕ) := Flag ⊕ (Word × Fin w)

/-- Occupancy and three word-valued columns of one output row. -/
abbrev Output (w : ℕ) := Unit ⊕ (Column × Fin w)

/-- A tail and a residual band always remain in the old exterior. -/
def isPrefix {D : ℕ} : Band D → Bool
  | some (_,true) => true
  | _ => false

/-- Kind 0 is the old source hook, kind 1 the destination hook, kind 2 the retained cable. -/
def enabled (kind : Fin 3) (matchedBand : Bool) (flag : Flag → Bool) : Bool :=
  flag .occupied && (if kind.val = 2 then !(flag .charged && matchedBand) else flag .charged && matchedBand)

/-- Word columns of the physically occupied candidate, before the padding mux. -/
def activeWord (kind : Fin 3) (positive : Bool) (v : Word → ℕ) : Column → ℕ
  | .width => v .span
  | .src => if kind.val = 1 then v .oldDst else v .oldSrc
  | .dst => if kind.val = 2 then v .oldDst else
      if (if kind.val = 0 then positive else !positive) then v .terminalPos else v .terminalNeg

/-- Arithmetic specification of a serialized row, including all unused candidate holes. -/
def columnValue (kind : Fin 3) (matchedBand : Bool) (flag : Flag → Bool) (v : Word → ℕ) (column : Column) : ℕ :=
  if enabled kind matchedBand flag then activeWord kind (flag .positive) v column
  else if column = .width then 0 else v .pad

private def enableBit {w : ℕ} (kind : Fin 3) (matchedBand : Bool) : Expr (Input w) :=
  let matched := (.input (.inl .charged) : Expr (Input w)).and (.const matchedBand)
  (.input (.inl .occupied) : Expr (Input w)).and (if kind.val = 2 then matched.not else matched)

private def activeBit {w : ℕ} (kind : Fin 3) (column : Column) (i : Fin w) : Expr (Input w) :=
  let f (v : Word) : Expr (Input w) := .input (.inr (v,i))
  match column with
  | .width => f .span
  | .src => if kind.val = 1 then f .oldDst else f .oldSrc
  | .dst => if kind.val = 2 then f .oldDst else
      let flag : Expr (Input w) := .input (.inl .positive)
      mux (if kind.val = 0 then flag else flag.not) (f .terminalPos) (f .terminalNeg)

private def rowBit {w : ℕ} (kind : Fin 3) (matchedBand : Bool) : Output w → Expr (Input w)
  | .inl _ => enableBit kind matchedBand
  | .inr (c,i) => mux (enableBit kind matchedBand) (activeBit kind c i)
      (if c = .width then .const false else .input (.inr (.pad,i)))

private theorem enable_eval {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Input w → Bool) :
    (enableBit kind matchedBand).eval z = enabled kind matchedBand (z ∘ Sum.inl) := by
  by_cases h : kind.val = 2 <;> simp [enableBit,enabled,h,StatementCircuit.Expr.eval]

private theorem active_eval {w : ℕ} (kind : Fin 3) (c : Column) (z : Input w → Bool) :
    value (fun i => (activeBit kind c i).eval z) =
      activeWord kind (z (.inl .positive)) (fun v => value (fun i => z (.inr (v,i)))) c := by
  cases c
  · by_cases hk : kind.val = 1 <;> simp [activeBit,activeWord,hk,StatementCircuit.Expr.eval]
  · by_cases h₂ : kind.val = 2 <;> by_cases h₀ : kind.val = 0 <;> cases hpos : z (.inl .positive) <;>
      simp [activeBit,activeWord,h₂,h₀,hpos,mux_eval,StatementCircuit.Expr.eval]
  · rfl

private theorem row_value {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Input w → Bool) (c : Column) :
    value (fun i => (rowBit kind matchedBand (.inr (c,i))).eval z) =
      columnValue kind matchedBand (z ∘ Sum.inl) (fun f => value (fun i => z (.inr (f,i)))) c := by
  have hzero (n : ℕ) : value (fun _ : Fin n => false) = 0 := by
    induction n with | zero => rfl | succ n ih => simp [value, ih]
  cases hp : enabled kind matchedBand (z ∘ Sum.inl)
  · cases c <;> simp [rowBit,columnValue,mux_eval,enable_eval,hp,StatementCircuit.Expr.eval,hzero]
  · simpa only [rowBit,columnValue,mux_eval,enable_eval,hp,ite_true,Function.comp_apply] using active_eval kind c z

private theorem row_size {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Output w) :
    (rowBit kind matchedBand z).size ≤ 64 := by
  rcases z with _ | ⟨c,i⟩
  · by_cases h : kind.val = 2 <;> simp [rowBit,enableBit,h,StatementCircuit.Expr.size]
  · by_cases h₂ : kind.val = 2 <;> by_cases h₁ : kind.val = 1 <;> by_cases h₀ : kind.val = 0 <;>
      cases c <;> simp [rowBit,enableBit,activeBit,h₂,h₁,h₀,mux,StatementCircuit.Expr.size]

variable {R σ : Type*} [Fintype R] [Fintype σ] {w : ℕ}

/-- Emit all padded rows on shared input pins. No gate list is replicated across bits of a cable. -/
noncomputable def frame (kind : R → Fin 3) (matchedBand : R → Bool)
    (source : Frame σ (R × Input w)) : Frame σ (R × Output w) :=
  source.step fun (z : R × Output w) => (rowBit (kind z.1) (matchedBand z.1) z.2).rename (Prod.mk z.1)

/-- Linear row-count bound with only a linear word-bit multiplier for the final mux stage. -/
theorem frame_size (kind : R → Fin 3) (matchedBand : R → Bool) (source : Frame σ (R × Input w)) :
    (frame kind matchedBand source).size ≤ source.size + Fintype.card R * (64*(1+3*w)) := by
  unfold frame
  have he := Frame.step_size_le source
    (fun (z : R × Output w) => (rowBit (kind z.1) (matchedBand z.1) z.2).rename (Prod.mk z.1)) 64
    (fun z => by simpa using row_size (kind z.1) (matchedBand z.1) z.2)
  have hc : Fintype.card Column = 3 := by decide
  simpa [Output,hc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using he

/-- The shared-gate circuit returns exactly the specified occupancy and all three field words. -/
theorem frame_eval (kind : R → Fin 3) (matchedBand : R → Bool) (source : Frame σ (R × Input w))
    (x : σ → Bool) (r : R) :
    let z := fun i => source.eval x (r,i)
    (frame kind matchedBand source).eval x (r,.inl ()) = enabled (kind r) (matchedBand r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun i => (frame kind matchedBand source).eval x (r,.inr (c,i))) =
        columnValue (kind r) (matchedBand r) (z ∘ Sum.inl) (fun f => value (fun i => z (.inr (f,i)))) c := by
  simp only [frame,Frame.step_eval,StatementCircuit.Expr.eval_rename]
  exact ⟨enable_eval _ _ _, fun c => row_value _ _ _ c⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticRowEmit.lean
section

/-!
# Full old-cable row circuit after bin-directory lookup

The directory provides the seed number, old endpoint names, split width and
padding-site name. Both terminal-site addresses are computed by fixed-template
arithmetic before the row enable and orientation mux. The source gates are
charged only once across the entire table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort

/-- Directory words needed after the sorted split widths and inverse seed IDs are available. -/
inductive DirectoryWord | oldSrc | oldDst | span | seed | pad deriving DecidableEq
instance : Fintype DirectoryWord := ⟨{.oldSrc,.oldDst,.span,.seed,.pad}, by intro f; cases f <;> simp⟩

/-- Input block before computing the terminal-site identifiers. -/
abbrev DirectoryInput (w : ℕ) := Flag ⊕ (DirectoryWord × Fin w)

/-- All candidate rows in the three old-band rectangles, independent of the histogram. -/
abbrev Row (oldEdges D : ℕ) := Fin oldEdges × Band D × Fin 3

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The six row words after computing the two signed terminal names from the inverse seed ID. -/
noncomputable def expandWords (oldSites : ℕ) (axis : Fin D) (raw : DirectoryWord → ℕ) : Word → ℕ
  | .oldSrc => raw .oldSrc | .oldDst => raw .oldDst | .span => raw .span | .pad => raw .pad
  | .terminalPos => address e oldSites axis true (raw .seed)
  | .terminalNeg => address e oldSites axis false (raw .seed)

private def expandPin {R : Type*} {w : ℕ} :
    R × Input w → (R × DirectoryInput w) ⊕ (R × Bool × Fin w)
  | (r,.inl f) => .inl (r,.inl f)
  | (r,.inr (.oldSrc,j)) => .inl (r,.inr (.oldSrc,j))
  | (r,.inr (.oldDst,j)) => .inl (r,.inr (.oldDst,j))
  | (r,.inr (.span,j)) => .inl (r,.inr (.span,j))
  | (r,.inr (.pad,j)) => .inl (r,.inr (.pad,j))
  | (r,.inr (.terminalPos,j)) => .inr (r,true,j)
  | (r,.inr (.terminalNeg,j)) => .inr (r,false,j)

/-- Boolean circuit for every reserved hook and retained cable row. The cost is linear in the
number of old descriptors at fixed dimension and paid identity, and quadratic in word bits. -/
theorem exists_oldBandFrame {σ : Type*} [Fintype σ] (oldSites oldEdges w : ℕ)
    (source : Frame σ (Row oldEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row oldEdges D × Output w),
      f.size ≤ source.size + 1 + oldEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ (x : σ → Bool) (r : Row oldEdges D),
        let flags := fun t => source.eval x (r,.inl t)
        let raw := fun t => value (fun j => source.eval x (r,.inr (t,j)))
        (enabled r.2.2 (isPrefix r.2.1) flags = true → r.2.2.val < 2 →
          ∀ side, address e oldSites (direction r.2.1) side (raw .seed) < 2^w) →
        f.eval x (r,.inl ()) = enabled r.2.2 (isPrefix r.2.1) flags ∧
        ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
          columnValue r.2.2 (isPrefix r.2.1) flags (expandWords e oldSites (direction r.2.1) raw) c := by
  let R := Row oldEdges D
  let seeds : Frame (R × DirectoryInput w) (R × Fin w) := Frame.initial fun z => (z.1,.inr (.seed,z.2))
  obtain ⟨term,hterm,termValue⟩ := exists_terminalFrame e oldSites (fun r : R => direction r.2.1) w seeds
  let complete := term.withInput.select expandPin
  let kind := fun r : R => r.2.2
  let matched := fun r : R => isPrefix r.2.1
  let localRows := frame kind matched complete
  refine ⟨localRows.subst source,?_,?_⟩
  · have hc : Fintype.card R = oldEdges*(2*D+1)*3 := by
      simp [R,Row,Band,Nat.mul_assoc,Nat.mul_comm]
    have hcpl : complete.size = term.size := by simp [complete]
    have hs := frame_size kind matched complete
    have hseed : seeds.size = 0 := Frame.initial_size _
    rw [hseed,zero_add] at hterm
    rw [hcpl] at hs
    rw [Frame.subst_size]
    change source.size + (frame kind matched complete).size ≤ _
    rw [hc] at hs hterm
    calc
      _ ≤ source.size + ((1 + oldEdges*(2*D+1)*3*(2*nodeBudget e*(100*(w+1)^2))) +
        oldEdges*(2*D+1)*3*(64*(1+3*w))) := Nat.add_le_add_left (hs.trans (Nat.add_le_add_right hterm _)) _
      _ = _ := by ring
  · intro x r flags raw hfit
    let y := source.eval x
    let z := fun i => complete.eval y (r,i)
    have hf : (z ∘ Sum.inl) = flags := by
      funext t
      simp [z,complete,expandPin,Frame.select_eval,Frame.withInput_eval_inl,flags,y]
    let actual := fun t : Word => value (fun j => z (.inr (t,j)))
    let ideal := expandWords e oldSites (direction r.2.1) raw
    have hcopy (t : Word) (hpos : t ≠ .terminalPos) (hneg : t ≠ .terminalNeg) : actual t = ideal t := by
      cases t <;> first | contradiction | (simp only [actual,ideal,z,complete,expandPin,expandWords,
        Frame.select_eval,Frame.withInput_eval_inl]; rfl)
    have he := frame_eval kind matched complete y r
    change localRows.eval y (r,.inl ()) = enabled (kind r) (matched r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun j => localRows.eval y (r,.inr (c,j))) =
        columnValue (kind r) (matched r) (z ∘ Sum.inl) actual c at he
    rw [hf] at he
    simp only [Frame.subst_eval]
    refine ⟨he.1,fun c => (he.2 c).trans ?_⟩
    change columnValue r.2.2 (isPrefix r.2.1) flags actual c = columnValue r.2.2 (isPrefix r.2.1) flags ideal c
    cases hp : enabled r.2.2 (isPrefix r.2.1) flags
    · cases c <;> simp [columnValue,hp,hcopy .pad (by decide) (by decide)]
    · by_cases hk : r.2.2.val = 2
      · cases c <;> simp [columnValue,hp,activeWord,hk,hcopy .span (by decide) (by decide),
          hcopy .oldSrc (by decide) (by decide),hcopy .oldDst (by decide) (by decide)]
      · have haddr (side : Bool) : value (fun j => term.eval y (r,side,j)) =
            address e oldSites (direction r.2.1) side (raw .seed) := by
          have hs : value (fun j => seeds.eval y (r,j)) = raw .seed := by simp [seeds,raw,y]
          exact (termValue y r side (by rw [hs]; exact hfit hp (by omega) side)).trans
            (congrArg (address e oldSites (direction r.2.1) side) hs)
        have hall : actual = ideal := by
          funext t
          cases t <;> first | exact hcopy _ (by decide) (by decide) |
            (simp only [actual,ideal,z,complete,expandPin,expandWords,Frame.select_eval,Frame.withInput_eval_inr];
             exact haddr _)
        rw [hall]

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticRowCircuitCorrect.lean
section

/-! # Coupling the Boolean row serializer to the sewn network

The numeric source data need only specify old cables present in the
directory. Terminal addresses are used only for charged matched prefixes.
The padding address is the actual reserved site for this candidate slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep Packing.Names
open scoped Classical

/-- Read the source or destination public site number or the width of an actual network cable. -/
def fieldAt {D N : ℕ} {P : Type*} {bits : P → ℕ} (L : Network D P bits)
    (sites : L.Site ↪ Fin N) (z : L.Edge) : Column → ℕ
  | .src => (sites (L.src z)).val
  | .dst => (sites (L.dst z)).val
  | .width => L.width z

variable {D m nSites nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
variable (k : Fin 3) (r : Fin nEdges) (b : Band D) (flag : Flag → Bool) (v : Word → ℕ)

/-- Lookup data for one public candidate row, independent of the histogram branch. -/
structure Represents : Prop where
  /-- Occupancy of the old cable directory. -/
  occupied : flag .occupied = true ↔ r ∈ Set.range old
  /-- A cable is charged when its bin is present. -/
  charged : ∀ c, old c = r → flag .charged = (bin c).isSome
  /-- Orientation determines the terminal sign of each hook. -/
  orientation : ∀ c, old c = r → flag .positive = positive c
  /-- Public source site of the old cable. -/
  src : ∀ c, old c = r → v .oldSrc = (oldSite (p.layout.src c)).val
  /-- Public destination site of the old cable. -/
  dst : ∀ c, old c = r → v .oldDst = (oldSite (p.layout.dst c)).val
  /-- The span is the width of this band of the old cable. -/
  span : ∀ c, old c = r → v .span = (SeedIntervals.layout p.layout bin perm m).width (c,b)
  /-- The reserved padding-site address of this candidate. -/
  pad : v .pad = (siteRows e p oldSite seed (dummy (rowSlot (bandCandidate e nSeeds k r b)))).val
  /-- The two terminal addresses use the inverse direction permutation to recover the seed. -/
  terminal : ∀ c, old c = r → ∀ d, b = some (d,true) → ∀ a, bin c = some a → ∀ sign : Bool,
    v (if sign then .terminalPos else .terminalNeg) =
      (siteRows e p oldSite seed (.inr ⟨(perm d).symm a,.inr (.inl (d,sign))⟩)).val

/-- The numeric column at the candidate slot of the padded output on the given branch. -/
noncomputable abbrev paddedField (first : Fin D × Bool) (q : Counts e p bin perm) : Column → ℕ :=
  let L := (output e p bin perm positive first q).layout
  fieldAt (Packing.Names.layout L (outputRows e p bin perm positive first q old seed) dummy)
    (siteRows e p oldSite seed) (rowSlot (bandCandidate e nSeeds k r b))

variable {e p bin perm positive oldSite old seed dummy k r b flag v}

private theorem prefix_iff (b : Band D) : isPrefix b = true ↔ ∃ d, b = some (d,true) := by
  rcases b with _ | ⟨d,s⟩
  · simp [isPrefix]
  · cases s <;> simp [isPrefix]

/-- The Boolean enable bit detects membership in the range of the actual sewn output's names. -/
theorem Represents.enabled_iff
    (h : Represents e p bin perm positive oldSite old seed dummy k r b flag v) :
    enabled k (isPrefix b) flag = true ↔ bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) := by
  rw [bandCandidate_mem_iff]
  by_cases hr : r ∈ Set.range old
  · obtain ⟨c,rfl⟩ := hr
    have hch := h.charged c rfl
    have ho := h.occupied.mpr ⟨c,rfl⟩
    have hs : (c,b) ∈ (partition p.layout bin perm m).selected ↔ (bin c).isSome = true ∧ isPrefix b = true := by
      rw [selected_iff, prefix_iff]
    simp only [old.injective.eq_iff, exists_eq_left, hs, enabled, ho, Bool.true_and, hch]
    fin_cases k <;> cases (bin c).isSome <;> cases isPrefix b <;> decide
  · have hf : flag .occupied = false := by simpa only [Bool.not_eq_true] using h.occupied.not.mpr hr
    simp only [enabled,hf,Bool.false_and,Bool.false_eq_true,false_iff]
    exact fun ⟨c,hc,_⟩ => hr ⟨c,hc⟩

private theorem paddedField_occupied (first : Fin D × Bool) (q : Counts e p bin perm)
    (z : EdgeShape e p bin perm) (hz : edgeRows e p bin perm old seed z = bandCandidate e nSeeds k r b)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A) (col : Column) :
    paddedField e p bin perm positive oldSite old seed dummy k r b first q col =
      fieldAt (output e p bin perm positive first q).layout (siteRows e p oldSite seed) z col := by
  let L := (output e p bin perm positive first q).layout
  let rows := outputRows e p bin perm positive first q old seed
  have hi : rowSlot (bandCandidate e nSeeds k r b) = slot L rows z := congrArg rowSlot hz.symm
  dsimp only [paddedField]
  rw [hi]
  cases col with
  | src => exact congrArg (fun v => (siteRows e p oldSite seed v).val) (src_slot L rows dummy z)
  | dst => exact congrArg (fun v => (siteRows e p oldSite seed v).val) (dst_slot L rows dummy z)
  | width => exact width_slot L rows dummy z

private theorem active_retained (h : Represents e p bin perm positive oldSite old seed dummy 2 r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (c : p.layout.Edge) (hr : old c = r)
    (hn : (c,b) ∉ (partition p.layout bin perm m).selected) (col : Column) :
    activeWord 2 (flag .positive) v col = paddedField e p bin perm positive oldSite old seed dummy 2 r b first q col := by
  let z : {z : (SeedIntervals.layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} := ⟨(c,b),hn⟩
  have hz := retained_candidate e p bin perm old seed z
  rw [paddedField_occupied first q (.inr (.inl z)) (hz.trans (congrArg (fun j => bandCandidate e nSeeds 2 j b) hr))]
  cases col with
  | src => exact h.src c hr
  | dst => exact h.dst c hr
  | width => exact h.span c hr

private theorem active_hook (a : A) (d : Fin D) (c : {c : p.layout.Edge // bin c = some (perm d a)})
    (source : Bool) (hr : old c.val = r)
    (h : Represents e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r (some (d,true)) flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (col : Column) :
    activeWord (if source then 0 else 1) (flag .positive) v col =
      paddedField e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r
        (some (d,true)) first q col := by
  let z := seedHook e p bin perm a d c source
  let t := partition p.layout bin perm m
  let u := t.includeEdge a (prefixEdge p.layout bin perm m a d c).val
  have hn : edgeRows e p bin perm old seed z =
      bandCandidate e nSeeds (if source then 0 else 1) r (some (d,true)) := by
    subst r
    cases source
    · exact (hook_candidate e p bin perm old seed u).2
    · exact (hook_candidate e p bin perm old seed u).1
  rw [paddedField_occupied first q z hn]
  obtain ⟨hs,hd,hw⟩ := hook_fields e p bin perm positive first q (fun a => (seed a).val) a d c source
  cases col with
  | width =>
    exact (h.span c.val hr).trans ((descriptor_width p.layout bin perm m (fun a => (seed a).val) c _).trans hw.symm)
  | src =>
    change _ = (siteRows e p oldSite seed ((output e p bin perm positive first q).layout.src z)).val
    rw [hs]
    cases source
    · exact h.dst c.val hr
    · exact h.src c.val hr
  | dst =>
    change _ = (siteRows e p oldSite seed ((output e p bin perm positive first q).layout.dst z)).val
    rw [hd]
    have hp := h.orientation c.val hr
    have hterm := h.terminal c.val hr d rfl (perm d a) c.property
    simp only [Equiv.symm_apply_apply] at hterm
    cases source <;> cases hc : positive c.val <;> rw [hc] at hp
    all_goals rw [hp]
    all_goals first | exact hterm true | exact hterm false

private theorem active_selected (source : Bool) (c : p.layout.Edge) (hr : old c = r)
    (hs : (c,b) ∈ (partition p.layout bin perm m).selected)
    (h : Represents e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) (col : Column) :
    activeWord (if source then 0 else 1) (flag .positive) v col =
      paddedField e p bin perm positive oldSite old seed dummy (if source then 0 else 1) r b first q col := by
  obtain ⟨hch,d,rfl⟩ := (selected_iff p bin perm c b).mp hs
  cases ha : bin c with
  | none => simp [ha] at hch
  | some a =>
    let u : {u : p.layout.Edge // bin u = some (perm d ((perm d).symm a))} :=
      ⟨c, by simpa only [Equiv.apply_symm_apply] using ha⟩
    exact active_hook ((perm d).symm a) d u source hr h first q col

/-- The serializer reproduces the occupancy bit and all three numeric fields of every old-band
candidate on every histogram branch, including padding loops and zero-width selected hooks. -/
theorem Represents.correct (h : Represents e p bin perm positive oldSite old seed dummy k r b flag v)
    (first : Fin D × Bool) (q : Counts e p bin perm) :
    (enabled k (isPrefix b) flag = true ↔
      bandCandidate e nSeeds k r b ∈ Set.range (outputRows e p bin perm positive first q old seed)) ∧
    ∀ col, columnValue k (isPrefix b) flag v col =
      paddedField e p bin perm positive oldSite old seed dummy k r b first q col := by
  refine ⟨h.enabled_iff, fun col => ?_⟩
  by_cases active : enabled k (isPrefix b) flag = true
  · rw [columnValue,ite_eq_left active]
    obtain ⟨c,hr,hkind⟩ := (bandCandidate_mem_iff e p bin perm old seed k r b).mp (h.enabled_iff.mp active)
    fin_cases k
    · exact active_selected true c hr (hkind.mpr (by decide)) h first q col
    · exact active_selected false c hr (hkind.mpr (by decide)) h first q col
    · exact active_retained h first q c hr (fun hs => (by decide : ¬(2 : Fin 3).val < 2) (hkind.mp hs)) col
  · rw [columnValue,ite_eq_right active]
    have hn := (bandCandidate_mem_iff e p bin perm old seed k r b).not.mp (h.enabled_iff.not.mp active)
    obtain ⟨hs,hd,hw⟩ := bandCandidate_hole e p bin perm old seed positive first q dummy k r b hn
    cases col with
    | src => exact h.pad.trans (congrArg (fun v => (siteRows e p oldSite seed v).val) hs.symm)
    | dst => exact h.pad.trans (congrArg (fun v => (siteRows e p oldSite seed v).val) hd.symm)
    | width => exact hw.symm

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStaticOldRows.lean
section

/-!
# End-to-end shared Boolean circuit for the three old-cable rectangles

Given the computed interval spans, inverse seed IDs and old public row
columns, this one circuit emits every old-cable row of every sewn histogram
branch, including all virtual padding loops. Unused seed words may have any
value: the terminal-address capacity test is needed only at an occupied hook.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals CombiningStep StaticTerminalCircuit VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {D m nEdges nSites nSeeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (oldSite : p.layout.Site ↪ Fin nSites) (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

/-- Physical span supplied by the cut stage on charged and frozen old cables. -/
noncomputable def emittedSpan (c : p.layout.Edge) (b : Band D) : ℕ :=
  match h : bin c with
  | none => (frozenDescriptor p.layout 0 c b).span
  | some a => (descriptor p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).span

omit [Field K] [Fintype A] in
/-- Both descriptor cases supply the exact width of the corresponding old band. -/
theorem emittedSpan_eq (c : p.layout.Edge) (b : Band D) :
    emittedSpan (m := m) p bin perm seed c b = (SeedIntervals.layout p.layout bin perm m).width (c,b) := by
  unfold emittedSpan
  split
  · rename_i h
    exact (frozen_width p.layout bin perm m 0 c h b).symm
  · rename_i a h
    exact (descriptor_width p.layout bin perm m (fun a => (seed a).val) (⟨c,h⟩ : {c // bin c = some a}) b).symm

/-- Source-stage correspondence for one candidate row. The seed operand is constrained only
for matched-prefix rows with an actual bin. The span is the preceding cut circuit's result. -/
structure DirectoryRepresents (r : Row nEdges D) (flag : Flag → Bool) (v : DirectoryWord → ℕ) : Prop where
  /-- Old record occupancy in the public rectangle. -/
  occupied : flag .occupied = true ↔ r.1 ∈ Set.range old
  /-- Each occupied old row carries its actual charge and orientation bits. -/
  flags : ∀ c, old c = r.1 → flag .charged = (bin c).isSome ∧ flag .positive = positive c
  /-- Old endpoint site names and retained bit count supplied to the mux. -/
  fields : ∀ c, old c = r.1 → v .oldSrc = (oldSite (p.layout.src c)).val ∧
    v .oldDst = (oldSite (p.layout.dst c)).val ∧ v .span = emittedSpan (m := m) p bin perm seed c r.2.1
  /-- Destination site for unused virtual rows. -/
  padding : v .pad =
    (siteRows e p oldSite seed (dummy (Packing.Names.rowSlot (bandCandidate e nSeeds r.2.2 r.1 r.2.1)))).val
  /-- Inverting the public bin permutation recovers the seed number for either hook. -/
  seedNumber : ∀ c, old c = r.1 → ∀ d, r.2.1 = some (d,true) → ∀ a, bin c = some a →
    v .seed = (seed ((perm d).symm a)).val

variable {e p bin perm positive oldSite old seed dummy} {r : Row nEdges D} {flag : Flag → Bool}
variable {v : DirectoryWord → ℕ}

omit [Fintype A] in
/-- The arithmetic computation of both terminal identifiers supplies the exact mux input
columns required for the physically sewn row. -/
theorem DirectoryRepresents.expanded
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) :
    Represents e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 flag
      (expandWords e nSites (direction r.2.1) v) where
  occupied := h.occupied
  charged c hc := (h.flags c hc).1
  orientation c hc := (h.flags c hc).2
  src c hc := (h.fields c hc).1
  dst c hc := (h.fields c hc).2.1
  span c hc := (h.fields c hc).2.2.trans (emittedSpan_eq _ _ _ _ _ _)
  pad := h.padding
  terminal := by
    intro c hc d hb a ha side
    have hid := h.seedNumber c hc d hb a ha
    cases side <;> simp only [expandWords,hb,direction,Option.elim_some,hid] <;> rfl

/-- Every used inverse-seed address fits in the allocated global site-ID field, regardless
of the contents of the unused seed operands of absent or retained candidates. -/
theorem DirectoryRepresents.usedAddressFits
    (h : DirectoryRepresents e p bin perm positive oldSite old seed dummy r flag v) {w : ℕ}
    (hc : siteCapacity e nSites nSeeds ≤ 2^w)
    (hused : enabled r.2.2 (isPrefix r.2.1) flag = true) (hkind : r.2.2.val < 2) (side : Bool) :
    address e nSites (direction r.2.1) side (v .seed) < 2^w := by
  obtain ⟨c,hr,hs⟩ := (bandCandidate_mem_iff e p bin perm old seed _ _ _).mp (h.expanded.enabled_iff.mp hused)
  obtain ⟨ht,d,hb⟩ := (selected_iff p bin perm _ _).mp (hs.mpr hkind)
  cases ha : bin c with
  | none => simp [ha] at ht
  | some a =>
    rw [h.seedNumber c hr d hb a ha]
    exact address_fits e nSites nSeeds w _ _ (seed ((perm d).symm a)).isLt hc

/-- A single shared Boolean circuit returns exact occupancy, source, destination and width
for every reserved hook/retained slot on every histogram branch. -/
theorem exists_physical_oldRows {σ : Type*} [Fintype σ] (e : PaidIdentity K D m) (nSites nEdges w : ℕ)
    (source : Frame σ (Row nEdges D × DirectoryInput w)) :
    ∃ f : Frame σ (Row nEdges D × Output w),
      f.size ≤ source.size + 1 + nEdges * (2*D+1) * 3 *
        (2 * nodeBudget e * (100*(w+1)^2) + 64*(1+3*w)) ∧
      ∀ {P : Type*} {bits : P → ℕ} {A : Type} [Fintype A] {nSeeds : ℕ}
        (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
        (positive : p.layout.Edge → Bool) (oldSite : p.layout.Site ↪ Fin nSites)
        (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
        (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
        (x : σ → Bool) (r : Row nEdges D),
        siteCapacity e nSites nSeeds ≤ 2^w →
        DirectoryRepresents e p bin perm positive oldSite old seed dummy r
          (fun t => source.eval x (r,.inl t))
          (fun t => value (fun j => source.eval x (r,.inr (t,j)))) →
        ∀ (first : Fin D × Bool) (q : Counts e p bin perm),
          (f.eval x (r,.inl ()) = true ↔ bandCandidate e nSeeds r.2.2 r.1 r.2.1 ∈
            Set.range (outputRows e p bin perm positive first q old seed)) ∧
          ∀ c, value (fun j => f.eval x (r,.inr (c,j))) =
            paddedField e p bin perm positive oldSite old seed dummy r.2.2 r.1 r.2.1 first q c := by
  obtain ⟨f,hsize,hf⟩ := exists_oldBandFrame e nSites nEdges w source
  refine ⟨f,hsize,?_⟩
  intro P bits A _ nSeeds p bin perm positive oldSite old seed dummy x r hc hr first q
  have he := hf x r (hr.usedAddressFits hc)
  have hs := hr.expanded.correct first q
  exact ⟨he.1 ▸ hs.1,fun c => (he.2 c).trans (hs.2 c)⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end
