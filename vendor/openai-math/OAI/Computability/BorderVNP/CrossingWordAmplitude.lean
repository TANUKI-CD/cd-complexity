-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeLabelISAPassImage
import OAI.Computability.VPVNP.VerifierMachineSelector
import OAI.Computability.VPVNP.HCForward
import OAI.Computability.VPVNP.JointScalarCore

-- OAI/Computability/BorderVNP/CrossingSignedLookup.lean
section

/-!
# Boolean circuits for integer multiplicities on fermion paths

A local choice of a derivative and a mode specifies a binomial coefficient with a sign.
Its magnitude can be large even when the set of coefficient addresses is polynomial.
We compare a guessed binary integer against the selected magnitude, using a formula of
linear size in its bit width for each address. Summing the two signed outputs over the
guesses recovers the integer exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.Lookup

open VPVNP.VerifierNetwork (Frame)
open VPVNP.Compression (bitWordFinEquiv)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- Most-significant-bit-first numbering of a Boolean guess. -/
def number (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  ((Equiv.refl (Fin b)).arrowCongr finTwoEquiv.symm).trans (bitWordFinEquiv b)

private theorem number_succ (b : ℕ) (x : Fin (b+1) → Bool) :
    (number (b+1) x).val = (number b (Fin.tail x)).val + 2^b * (x 0).toNat := by
  have h (y : Bool) : (finTwoEquiv.symm y).val = y.toNat := by cases y <;> rfl
  exact (VPVNP.Compression.bitWordFinEquiv_val b (fun i => finTwoEquiv.symm (x i))).trans
    (congrArg (fun d => (number b (Fin.tail x)).val + 2^b*d) (h (x 0)))

/-- Compare the given guess wires with a fixed natural-number threshold. -/
def less {σ : Type*} : (b : ℕ) → (Fin b → σ) → ℕ → Expr σ
  | 0, _, n => .const (decide (0 < n))
  | b+1, g, n =>
    if n ≤ 2^b then .and (.not (.input (g 0))) (less b (Fin.tail g) n)
    else .or (.not (.input (g 0))) (less b (Fin.tail g) (n - 2^b))

/-- Semantic correctness of the binary comparison, including the top cutoff `2^b`. -/
theorem less_eval {σ : Type*} (b : ℕ) (g : Fin b → σ) (n : ℕ) (x : σ → Bool) :
    (less b g n).eval x = decide ((number b (x ∘ g)).val < n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    rw [less, number_succ]
    have ht : (number b (x ∘ Fin.tail g)).val < 2^b := (number b _).isLt
    change _ = decide ((number b (x ∘ Fin.tail g)).val + 2^b * (x (g 0)).toNat < n)
    split_ifs with hn <;> cases hx : x (g 0) <;>
      simp only [Expr.eval, hx, ih, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.true_or, Bool.false_or, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
        Nat.add_zero] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

/-- The comparator uses at most three expression nodes per guessed bit. -/
theorem less_size {σ : Type*} (b : ℕ) (g : Fin b → σ) (n : ℕ) : (less b g n).size ≤ 3*b + 1 := by
  induction b generalizing n with
  | zero => simp [less, Expr.size]
  | succ b ih =>
    rw [less]
    have hn := ih (Fin.tail g) n
    have hs := ih (Fin.tail g) (n-2^b)
    split_ifs <;> simp only [Expr.size] <;> omega

variable {I σ : Type*} [Fintype I]

private def hasSign (v : ℤ) (neg : Bool) : Prop := if neg then v < 0 else 0 < v

private instance (v : ℤ) (neg : Bool) : Decidable (hasSign v neg) := by unfold hasSign; infer_instance

/-- Positive or negative accepting output of an integer table with one selected address. -/
noncomputable def entry (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ) (neg : Bool) : Expr σ :=
  Expr.disjoin (Finset.univ.toList.map fun i =>
    if hasSign (z i) neg then .and (sel i) (less b g (z i).natAbs) else .const false)

/-- The chosen integer contributes its requested sign exactly below its magnitude. -/
theorem entry_eval [DecidableEq I] (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ)
    (x : σ → Bool) (i : I) (hx : ∀ j, (sel j).eval x = decide (i = j)) (neg : Bool) :
    (entry z sel b g neg).eval x = decide ((if neg then z i < 0 else 0 < z i) ∧
      (number b (x ∘ g)).val < (z i).natAbs) := by
  change _ = decide (hasSign (z i) neg ∧ (number b (x ∘ g)).val < (z i).natAbs)
  apply Bool.eq_iff_iff.mpr
  simp only [entry, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩
    split_ifs at hj with h
    · rw [Expr.eval, hx, less_eval, Bool.and_eq_true] at hj
      obtain ⟨hj, hm⟩ := hj
      obtain rfl := of_decide_eq_true hj
      exact ⟨h, of_decide_eq_true hm⟩
    · contradiction
  · rintro ⟨hz, hn⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [ite_eq_left hz, Expr.eval, hx, less_eval]
    simp [hn]

/-- The table circuit has polynomial size in its address count, selector size and bit width. -/
theorem entry_size (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ) (neg : Bool) (a : ℕ)
    (hs : ∀ i, (sel i).size ≤ a) :
    (entry z sel b g neg).size ≤ Fintype.card I * (a + 3*b + 3) + 1 := by
  unfold entry
  apply (Expr.size_disjoin_le _ (a+3*b+2) ?_).trans
  · simp [Nat.add_assoc]
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    split_ifs <;> simp only [Expr.size] <;> have := hs i <;> have := less_size b g (z i).natAbs <;> omega

/-- The standalone lookup gate block with Boolean outputs for each sign. -/
noncomputable def frame (z : I → ℤ) (b : ℕ) : Frame (I ⊕ Fin b) Bool :=
  (Frame.initial id).step (entry z (fun i => .input (.inl i)) b Sum.inr)

/-- Number of gates of the signed lookup block. -/
theorem frame_size (z : I → ℤ) (b : ℕ) : (frame z b).size ≤ 2 * (Fintype.card I * (1+3*b+3) + 1) := by
  simpa only [frame, Frame.initial_size, Nat.zero_add, Fintype.card_bool] using
    Frame.step_size_le (Frame.initial id) (entry z (fun i => Expr.input (Sum.inl i)) b Sum.inr) _
      (fun neg => entry_size z _ b _ neg 1 (fun _ => le_rfl))

private theorem sign_difference (v : ℤ) (r : ℕ) :
    ((decide (0 < v ∧ r < v.natAbs)).toNat : ℤ) - (decide (v < 0 ∧ r < v.natAbs)).toNat =
      signedGuess v r := by
  by_cases hr : r < v.natAbs
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp [hr, hv, hv.not_gt, signedGuess, Int.sign_eq_neg_one_of_neg]
    · simp [signedGuess]
    · simp [hr, hv, hv.not_gt, signedGuess, Int.sign_eq_one_of_pos]
  · simp [hr, signedGuess]

/-- Recover the exact integer entry by summing signed acceptances over all bit assignments. -/
theorem frame_sum [DecidableEq I] (z : I → ℤ) (b : ℕ) (i : I) (hb : (z i).natAbs ≤ 2^b) :
    ∑ x : Fin b → Bool,
      ((((frame z b).eval (Sum.elim (fun j => decide (i = j)) x) false).toNat : ℤ) -
        ((frame z b).eval (Sum.elim (fun j => decide (i = j)) x) true).toNat) = z i := by
  have he (x : Fin b → Bool) (neg : Bool) := entry_eval z (fun j => Expr.input (Sum.inl j)) b
    Sum.inr (Sum.elim (fun j => decide (i = j)) x) i (fun _ => rfl) neg
  change _ = z i
  calc
    _ = ∑ x : Fin b → Bool, signedGuess (z i) (number b x).val := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [frame, Frame.step_eval]
      have hi : (Frame.initial (id : I ⊕ Fin b → I ⊕ Fin b)).eval (Sum.elim (fun j => decide (i = j)) x) =
          Sum.elim (fun j => decide (i = j)) x := funext (fun j => Frame.initial_eval _ _ j)
      rw [hi, he x false, he x true]
      exact sign_difference (z i) (number b x).val
    _ = ∑ k : Fin (2^b), signedGuess (z i) k.val := (number b).sum_comp (fun k => signedGuess (z i) k.val)
    _ = z i := by rw [Fin.sum_univ_eq_sum_range, sum_signedGuess hb]

end Crossing.Signed.Lookup

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingMaskCounter.lean
section

/-!
# Counting the occupied fermion modes in Boolean circuits

Each layer reads one occupancy bit. A one-hot counter either stays in place or shifts by a
fixed nonnegative weight. This computes the doubled energy used in the shift test and the
occupation parities used in the signs, with one circuit for all possible occupation masks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.MaskCounter

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- The occupancy bits for a Fock space matrix index. -/
def mask {L : ℕ} (A : Index L) (i : Fin L) : Bool := decide (i.val ∈ A.val)

/-- The natural-number total of the weights at the set occupancy bits. -/
def total {L : ℕ} (w : Fin L → ℕ) (x : Fin L → Bool) : ℕ := ∑ i, if x i then w i else 0

private abbrev Ports (L B : ℕ) := Fin L ⊕ Fin (B+1)

private def partialTotal {L : ℕ} (w : Fin L → ℕ) (x : Fin L → Bool) (t : ℕ) :=
  ∑ i ∈ Finset.range t, if h : i < L then if x ⟨i,h⟩ then w ⟨i,h⟩ else 0 else 0

private def initial {L B : ℕ} : Ports L B → Expr (Fin L)
  | .inl i => .input i
  | .inr j => .const (decide (0 = j.val))

private def layer {L B : ℕ} (w : Fin L → ℕ) (t : ℕ) : Ports L B → Expr (Ports L B)
  | .inl i => .input (.inl i)
  | .inr j =>
    if h : t < L then
      let a := w ⟨t,h⟩
      let prev := if a ≤ j.val then .input (.inr ⟨j.val-a, by omega⟩) else .const false
      Expr.mux (.input (.inl ⟨t,h⟩)) prev (.input (.inr j))
    else .input (.inr j)

private noncomputable def scan {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (t : ℕ) : Frame (Fin L) (Ports L B) :=
  ((Frame.initial id).step initial).steps (layer w) t

private theorem scan_eval {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (t : ℕ) (x : Fin L → Bool) :
    (∀ i, (scan B w t).eval x (.inl i) = x i) ∧
    ∀ j, (scan B w t).eval x (.inr j) = decide (partialTotal w x t = j.val) := by
  induction t with
  | zero =>
    constructor
    · intro i; simp [scan, initial, Expr.eval]
    · intro j; simp [scan, partialTotal, initial, Expr.eval]; rfl
  | succ t ih =>
    have hs : scan B w (t+1) = (scan B w t).step (layer w t) := rfl
    constructor
    · intro i
      simpa [hs, layer, Expr.eval] using ih.1 i
    · intro j
      rw [hs, Frame.step_eval]
      have hp : partialTotal w x (t+1) = partialTotal w x t +
        (if h : t < L then if x ⟨t,h⟩ then w ⟨t,h⟩ else 0 else 0) := Finset.sum_range_succ _ _
      rw [hp]
      by_cases ht : t < L
      · cases hx : x ⟨t,ht⟩ <;> simp [layer, ht, hx, Expr.eval, ih.1, ih.2]
        split_ifs with h <;> simp only [Expr.eval, ih.2] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
      · simp [layer, ht, Expr.eval, ih.2]

/-- One-hot weighted sum up to a specified output bound. -/
noncomputable def counters {L : ℕ} (B : ℕ) (w : Fin L → ℕ) : Frame (Fin L) (Fin (B+1)) :=
  (scan B w L).select Sum.inr

/-- Every output tests the claimed value of the weighted sum. -/
theorem counters_eval {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (x : Fin L → Bool) (j : Fin (B+1)) :
    (counters B w).eval x j = decide (total w x = j.val) := by
  rw [counters, Frame.select_eval, (scan_eval B w L x).2]
  exact congrArg (fun v => decide (v = j.val)) (Finset.sum_fin_eq_sum_range (fun i => if x i then w i else 0)).symm

/-- Polynomial gate bound for a scan. -/
theorem counters_size {L : ℕ} (B : ℕ) (w : Fin L → ℕ) :
    (counters B w).size ≤ (L+B+1) + L*((L+B+1)*8) := by
  let first : Frame (Fin L) (Ports L B) := (Frame.initial id).step initial
  have hi : first.size ≤ L+B+1 := by
    have h := Frame.step_size_le (Frame.initial id) (initial (L := L) (B := B)) 1
      (by rintro (i|i) <;> rfl)
    simpa [first, Ports, Nat.add_assoc] using h
  have hs := Frame.steps_size_le first (layer w) L 8 (by
    intro t ht p
    cases p with
    | inl i => change 1 ≤ 8; decide
    | inr j =>
      by_cases hj : w ⟨t,ht⟩ ≤ j.val <;> simp [layer, ht, hj, Expr.mux, Expr.size])
  simp only [Ports, Fintype.card_sum, Fintype.card_fin, ← Nat.add_assoc] at hs
  exact hs.trans (Nat.add_le_add_right hi _)

/-- The weighted counter computes a sum over the actual occupied modes. -/
theorem total_index {L : ℕ} (w : ℕ → ℕ) (A : Index L) :
    total (fun i : Fin L => w i) (mask A) = ∑ i ∈ A.val, w i := by
  rw [total, Finset.sum_fin_eq_sum_range]
  have he : A.val = (Finset.range L).filter (· ∈ A.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) h), h⟩, And.right⟩
  conv_rhs => rw [he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi, mask]

/-- The one-hot doubled-energy circuit for a mask of `L` modes. -/
noncomputable def energy (L : ℕ) : Frame (Fin L) (Fin (L*(2*L+1)+1)) :=
  counters _ fun i => 2*i.val+1

/-- The natural-valued energy used by the integral field modes. -/
theorem energy_eval {L : ℕ} (A : Index L) (j : Fin (L*(2*L+1)+1)) :
    (energy L).eval (mask A) j = decide (doubledEnergy A.val = j.val) := by
  rw [energy, counters_eval, total_index (fun i => 2*i+1)]
  rfl

/-- Parity of the selected occupied modes, used for insertion and deletion signs. -/
noncomputable def parity {L : ℕ} (pick : Fin L → Bool) : Frame (Fin L) Unit :=
  (counters L (fun i => (pick i).toNat)).step (fun _ =>
    Expr.disjoin (Finset.univ.toList.map fun j : Fin (L+1) => if j.val % 2 = 1 then .input j else .const false))

/-- The selected population fits in the `L + 1` counter cells. -/
private theorem population_bound {L : ℕ} (pick x : Fin L → Bool) :
    total (fun i => (pick i).toNat) x ≤ L := by
  have h : ∀ i : Fin L, (if x i then (pick i).toNat else 0) ≤ 1 := fun i => by cases x i <;> cases pick i <;> decide
  calc
    _ ≤ ∑ _ : Fin L, 1 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- The parity circuit outputs the oddness of the selected population. -/
theorem parity_eval {L : ℕ} (pick x : Fin L → Bool) :
    (parity pick).eval x () = decide (total (fun i => (pick i).toNat) x % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parity, Frame.step_eval, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j,rfl⟩, hj⟩
    split_ifs at hj with h
    · rw [Expr.eval, counters_eval, decide_eq_true_eq] at hj
      rw [hj, h]
    · contradiction
  · intro h
    let j : Fin (L+1) := ⟨_, Nat.lt_succ_of_le (population_bound pick x)⟩
    refine ⟨_, ⟨j,rfl⟩, ?_⟩
    rw [ite_eq_left (show j.val % 2 = 1 from h), Expr.eval, counters_eval]
    simp [j]

/-- Oddness of an arbitrary predicate restricted to the actual source state. -/
theorem parity_eval_index {L : ℕ} (pick : ℕ → Bool) (A : Index L) :
    (parity (fun i : Fin L => pick i)).eval (mask A) () =
      decide ((A.val.filter (fun i => pick i)).card % 2 = 1) := by
  rw [parity_eval, total_index (fun i => (pick i).toNat), Finset.card_filter]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  cases pick i <;> rfl

/-- Polynomial gate bound for all parity tests. -/
theorem parity_size {L : ℕ} (pick : Fin L → Bool) :
    (parity pick).size ≤ (L+L+1) + L*((L+L+1)*8) + (L+1)*2+1 := by
  have hs := Frame.step_size_le (counters L (fun i => (pick i).toNat)) (ρ := Unit)
    (fun _ => Expr.disjoin (Finset.univ.toList.map fun j : Fin (L+1) => if j.val % 2 = 1 then .input j else .const false))
    ((L+1)*2+1) (by
      intro _
      apply (Expr.size_disjoin_le _ 1 ?_).trans
      · simp
      · intro e he
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        split_ifs <;> rfl)
  simp only [Fintype.card_unit, one_mul] at hs
  exact hs.trans (by have := counters_size L (fun i => (pick i).toNat); omega)

end Crossing.Signed.MaskCounter

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingCoefficientFrame.lean
section

/-!
# Boolean circuits for the scalar part of the crossing modes

The mode, the two endpoint energies and the source grade have polynomially many possible
values. One lookup enforces the energy shift and supplies the integer mark coefficient
or the bare orientation sign. The exterior-state paths are supplied by the word circuits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.CoefficientFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open VPVNP.VerifierNetwork (Frame)
open VPVNP.JointScalar (parallel parallel_eval parallel_size)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- Integer contributed by positive and negative Boolean outputs. -/
def value (o : Bool → Bool) : ℤ := (o false).toNat - ((o true).toNat : ℤ)

/-- Multiply signed Boolean outputs by combining the like and unlike sign pairs. -/
noncomputable def times {X : Type*} [Fintype X] (f g : Frame X Bool) : Frame X Bool :=
  (parallel f g).step fun neg => .or (.and (.input (.inl false)) (.input (.inr neg)))
    (.and (.input (.inl true)) (.input (.inr (!neg))))

/-- Product law even if both output flags are true. -/
theorem times_value {X : Type*} [Fintype X] (f g : Frame X Bool) (x : X → Bool) :
    value ((times f g).eval x) = value (f.eval x) * value (g.eval x) := by
  simp only [times, value, Frame.step_eval, Expr.eval, parallel_eval, Sum.elim_inl, Sum.elim_inr,
    Bool.not_false, Bool.not_true]
  cases f.eval x false <;> cases f.eval x true <;> cases g.eval x false <;> cases g.eval x true <;> decide

/-- Number of additional gates needed to multiply two signed output pairs. -/
theorem times_size {X : Type*} [Fintype X] (f g : Frame X Bool) :
    (times f g).size ≤ f.size + g.size + 14 := by
  apply (Frame.step_size_le (parallel f g) _ 7 (fun _ => le_rfl)).trans
  simp

/-- A quadratic upper bound for every doubled energy in an `L`-mode Fock space. -/
abbrev cap (L : ℕ) := L * (2*L+1)

/-- Inputs to the scalar circuit, in the order mode, source, output and input masks. -/
abbrev Query (L W : ℕ) := Fin W ⊕ Fin L ⊕ Fin L ⊕ Fin L

/-- The three unary grade/energy indices of a scalar lookup. -/
abbrev Grades (L : ℕ) := Fin (cap L+1) × Fin (cap L+1) × Fin (cap L+1)

/-- Bits required for the scalar multiplicity. -/
abbrev bits (L W : ℕ) := W + cap L + 1

private def sourceWeight (marked : Bool) (i : ℕ) : ℕ := if marked then 2*i+1 else 1

private def grade {L : ℕ} (marked : Bool) (A : Index L) : ℕ :=
  ∑ i ∈ A.val, sourceWeight marked i

private theorem grade_le {L : ℕ} (marked : Bool) (A : Index L) : grade marked A ≤ cap L := by
  calc
    grade marked A ≤ ∑ _ ∈ A.val, (2*L+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have := Finset.mem_range.mp (Finset.mem_powerset.mp A.property hi)
      cases marked
      · simp [sourceWeight]
      · simp [sourceWeight]; omega
    _ ≤ _ := by
      have h := Finset.card_le_card (Finset.mem_powerset.mp A.property)
      simpa [cap] using Nat.mul_le_mul_right (2*L+1) h

private def scalar {L W : ℕ} (marked : Bool) (k : Fin W × Grades L) : ℤ :=
  if (k.2.2.1.val : ℤ) - k.2.2.2.val = (if marked then shift W k.1 else -(shift W k.1)) then
    if marked then markCoefficient W k.2.1.val k.1 else (-1) ^ (k.2.1.val * (k.2.1.val-1) / 2)
  else 0

private theorem scalar_bound {L W : ℕ} (marked : Bool) (k : Fin W × Grades L) :
    (scalar marked k).natAbs ≤ 2 ^ bits L W := by
  cases marked with
  | false =>
    simp only [scalar, Bool.false_eq_true, ite_false]
    split_ifs
    · simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ bits L W)
    · simp
  | true =>
    simp only [scalar, ite_true]
    split_ifs
    · simp only [markCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) (by have := k.2.1.isLt; unfold bits; omega))
    · simp

private abbrev Graded (L W : ℕ) := Fin W ⊕ Fin (cap L+1) ⊕ Fin (cap L+1) ⊕ Fin (cap L+1)

private abbrev Bus (L W : ℕ) := Graded L W ⊕ Fin (bits L W)

private noncomputable def energies (L W : ℕ) (marked : Bool) : Frame (Query L W) (Graded L W) := by
  exact parallel (Frame.initial Sum.inl) (parallel
    ((MaskCounter.counters (cap L) (fun i : Fin L => sourceWeight marked i)).subst
      (Frame.initial (fun i => Sum.inr (Sum.inl i)))) (parallel
    ((MaskCounter.energy L).subst (Frame.initial (fun i => Sum.inr (Sum.inr (Sum.inl i)))))
    ((MaskCounter.energy L).subst (Frame.initial (fun i => Sum.inr (Sum.inr (Sum.inr i)))))))

private def chooseAddress {L W : ℕ} (i : (Fin W × Grades L) ⊕ Fin (bits L W)) : Expr (Bus L W) :=
  match i with
  | .inl (r,a,i,j) => .and (.and (.input (.inl (.inl r))) (.input (.inl (.inr (.inl a)))))
      (.and (.input (.inl (.inr (.inr (.inl i))))) (.input (.inl (.inr (.inr (.inr j))))))
  | .inr j => .input (.inr j)

private noncomputable def addresses (L W : ℕ) (marked : Bool) :
    Frame (Query L W ⊕ Fin (bits L W)) ((Fin W × Grades L) ⊕ Fin (bits L W)) :=
  (parallel ((energies L W marked).subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)).step chooseAddress

/-- The actual signed Boolean program for the scalar multiplying an operator entry. -/
noncomputable def frame (L W : ℕ) (marked : Bool) : Frame (Query L W ⊕ Fin (bits L W)) Bool :=
  (Lookup.frame (scalar (L := L) (W := W) marked) (bits L W)).subst (addresses L W marked)

/-- Assignment describing the selected mode and three Fock-space basis states. -/
def query {L W : ℕ} (r : Fin W) (A I J : Index L) : Query L W → Bool :=
  Sum.elim (fun s => decide (r = s)) (Sum.elim (MaskCounter.mask A)
    (Sum.elim (MaskCounter.mask I) (MaskCounter.mask J)))

private def key {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) : Fin W × Grades L :=
  (r, ⟨grade marked A, Nat.lt_succ_of_le (grade_le marked A)⟩,
    ⟨doubledEnergy I.val, Nat.lt_succ_of_le (grade_le true I)⟩,
    ⟨doubledEnergy J.val, Nat.lt_succ_of_le (grade_le true J)⟩)

private theorem grade_eval {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    (energies L W marked).eval (query r A I J) =
      Sum.elim (fun s => decide (r = s)) (Sum.elim (fun a => decide (grade marked A = a.val))
        (Sum.elim (fun i => decide (doubledEnergy I.val = i.val)) (fun j => decide (doubledEnergy J.val = j.val)))) := by
  funext u
  rcases u with s | a | i | j
  · simp [energies, query]
  · simp only [energies, parallel_eval, Sum.elim_inr, Sum.elim_inl, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inl k))).eval (query r A I J) =
        MaskCounter.mask A := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.counters_eval, MaskCounter.total_index]
    rfl
  · simp only [energies, parallel_eval, Sum.elim_inr, Sum.elim_inl, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inr (Sum.inl k)))).eval (query r A I J) =
        MaskCounter.mask I := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.energy_eval]
  · simp only [energies, parallel_eval, Sum.elim_inr, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inr (Sum.inr k)))).eval (query r A I J) =
        MaskCounter.mask J := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.energy_eval]

private theorem addresses_eval {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L)
    (x : Fin (bits L W) → Bool) :
    (addresses L W marked).eval (Sum.elim (query r A I J) x) =
      Sum.elim (fun t => decide (key marked r A I J = t)) x := by
  have he : (Frame.initial (Sum.inl : Query L W → Query L W ⊕ Fin (bits L W))).eval
      (Sum.elim (query r A I J) x) = query r A I J := funext (fun j => Frame.initial_eval _ _ j)
  funext u
  rcases u with ⟨s,a,i,j⟩ | k
  · simp [addresses, chooseAddress, Expr.eval, he, grade_eval, key, Prod.ext_iff, Fin.ext_iff, Bool.and_assoc]
  · simp [addresses, chooseAddress, Expr.eval]

/-- The scalar in the two energy-filtered operator modes. -/
def multiplier {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) : ℤ :=
  if (doubledEnergy I.val : ℤ) - doubledEnergy J.val = (if marked then shift W r else -shift W r) then
    if marked then markCoefficient W (doubledEnergy A.val) r else dualSign A.val
  else 0

/-- Summing the signed scalar witnesses enforces exactly the energy shift, binomial mark,
or bare-state orientation sign used in the coefficient tables. -/
theorem frame_sum {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    ∑ x : Fin (bits L W) → Bool, value ((frame L W marked).eval (Sum.elim (query r A I J) x)) =
      multiplier marked r A I J := by
  simp only [frame, value, Frame.subst_eval, addresses_eval]
  rw [Lookup.frame_sum _ _ _ (scalar_bound marked _)]
  cases marked <;> simp [scalar, key, multiplier, grade, sourceWeight, doubledEnergy, dualSign]

/-- Polynomial scalar circuit bound in the three energies, the mode address count and the
binary multiplicity width. -/
theorem frame_size (L W : ℕ) (marked : Bool) :
    (frame L W marked).size ≤
      3*((L+cap L+1) + L*((L+cap L+1)*8)) +
      (W*(cap L+1)^3+bits L W)*7 + 2*(W*(cap L+1)^3*(1+3*bits L W+3)+1) := by
  let c := (L+cap L+1) + L*((L+cap L+1)*8)
  have hs : (energies L W marked).size ≤ 3*c := by
    simp only [energies, parallel_size, Frame.initial_size, Frame.subst_size, Nat.zero_add]
    have h1 := MaskCounter.counters_size (cap L) (fun i : Fin L => sourceWeight marked i)
    have h2 := MaskCounter.counters_size (cap L) (fun i : Fin L => 2*i.val+1)
    change _ + (_ + _) ≤ 3*c
    change (MaskCounter.energy L).size ≤ c at h2
    change (MaskCounter.counters _ _).size ≤ c at h1
    omega
  have hc : Fintype.card (Fin W × Grades L) = W*(cap L+1)^3 := by
    simp only [Grades, Fintype.card_prod, Fintype.card_fin]
    ring
  have ha := Frame.step_size_le
    (parallel ((energies L W marked).subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr))
    chooseAddress 7 (fun i => by cases i with
      | inl p => exact le_rfl
      | inr j => change 1 ≤ 7; decide)
  simp only [parallel_size, Frame.subst_size, Frame.initial_size, Nat.zero_add, Nat.add_zero,
    Fintype.card_sum, Fintype.card_fin, hc] at ha
  have hl := Lookup.frame_size (scalar (L := L) (W := W) marked) (bits L W)
  rw [hc] at hl
  change (addresses L W marked).size ≤ _ at ha
  rw [frame, Frame.subst_size]
  omega

end Crossing.Signed.CoefficientFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingKernelAssembly.lean
section

/-!
# Combining the scalar and exterior word witnesses

A bare mode has one word witness and one scalar witness. A marked mode also guesses the
intermediate derivative subset and a second word witness for its dual coordinate. All the
witness banks are independent, so summing over them gives the product of the integer
entries and, for the marked mode, the required sum over derivative subsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.KernelFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr)
open CoefficientFrame (Query value query multiplier times times_value times_size)
open scoped BigOperators

/-- Occupancy masks of the word, the output state and the input state. -/
abbrev WordQuery (L : ℕ) := Fin L ⊕ Fin L ⊕ Fin L

/-- One deletion flag, mode code and multiplicity code per derivative order. -/
abbrev Packets (L : ℕ) := Fin L × (Unit ⊕ Fin (2*L+1) ⊕ Fin (2*L+1))

/-- Gates checking one normally ordered word. -/
abbrev WordCircuit (L : ℕ) := Frame (WordQuery L ⊕ Packets L) Bool

/-- The basis-state masks supplied to a word circuit. -/
def wordQuery {L : ℕ} (A I J : Index L) : WordQuery L → Bool :=
  Sum.elim (MaskCounter.mask A) (Sum.elim (MaskCounter.mask I) (MaskCounter.mask J))

/-- The integer path sum computed by a word circuit in either of the two fields. -/
def wordEntry {L : ℕ} (dual : Bool) (A I J : Index L) : ℤ :=
  let word := if dual then dualWord A else derivativeWord A
  ∑ p : ModePath L word.length, modeWeight word p I.val J.val

/-- Specification of the reusable single-word checking block. -/
def ChecksWord {L : ℕ} (dual : Bool) (f : WordCircuit L) : Prop := ∀ A I J : Index L,
  ∑ y : Packets L → Bool, value (f.eval (Sum.elim (wordQuery A I J) y)) = wordEntry dual A I J

/-- Guessing one bit per mode enumerates the finite derivative subsets exactly once. -/
def maskEquiv (L : ℕ) : Index L ≃ (Fin L → Bool) where
  toFun := MaskCounter.mask
  invFun x := ⟨(Finset.univ.filter fun i : Fin L => x i).map Fin.valEmbedding,
    Finset.mem_powerset.mpr (by intro k hk; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk; exact Finset.mem_range.mpr i.isLt)⟩
  left_inv A := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      MaskCounter.mask, decide_eq_true_eq]
    constructor
    · rintro ⟨j,h,rfl⟩; exact h
    · intro hi; exact ⟨⟨i, Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) hi)⟩, hi, rfl⟩
  right_inv x := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [MaskCounter.mask, Fin.val_inj]

private theorem sum_split {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : (A ⊕ B → Bool) → ℤ) :
    ∑ z, f z = ∑ a : A → Bool, ∑ b : B → Bool, f (Sum.elim a b) := by
  rw [← ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f), Fintype.sum_prod_type]
  rfl

/-- Separate witness banks for the bare and marked modes. -/
abbrev Hidden : Bool → ℕ → ℕ → Type
  | true, L, W => Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)
  | false, L, W => Packets L ⊕ Fin (CoefficientFrame.bits L W)

instance (marked : Bool) (L W : ℕ) : Fintype (Hidden marked L W) :=
  match marked with
  | false => inferInstanceAs (Fintype (Packets L ⊕ Fin (CoefficientFrame.bits L W)))
  | true => inferInstanceAs (Fintype (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)))

instance (marked : Bool) (L W : ℕ) : DecidableEq (Hidden marked L W) :=
  match marked with
  | false => inferInstanceAs (DecidableEq (Packets L ⊕ Fin (CoefficientFrame.bits L W)))
  | true => inferInstanceAs (DecidableEq (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)))

private abbrev BareInput (L W : ℕ) := Query L W ⊕ Hidden false L W
private abbrev MarkInput (L W : ℕ) := Query L W ⊕ Hidden true L W

private def bareWordWire {L W : ℕ} : WordQuery L ⊕ Packets L → BareInput L W :=
  Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl)

private def bareScalarWire {L W : ℕ} : Query L W ⊕ Fin (CoefficientFrame.bits L W) → BareInput L W :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

private noncomputable def bareFrame {L : ℕ} (W : ℕ) (deriv : WordCircuit L) : Frame (BareInput L W) Bool :=
  times (deriv.subst (Frame.initial bareWordWire))
    ((CoefficientFrame.frame L W false).subst (Frame.initial bareScalarWire))

private def dualInputs {L W : ℕ} : WordQuery L ⊕ Packets L → Expr (MarkInput L W)
  | .inl (.inl i) => .input (.inl (.inr (.inl i)))
  | .inl (.inr (.inl i)) => .input (.inr (.inl i))
  | .inl (.inr (.inr _)) => .const false
  | .inr p => .input (.inr (.inr (.inl p)))

private def derivInputs {L W : ℕ} : WordQuery L ⊕ Packets L → MarkInput L W
  | .inl (.inl i) => .inr (.inl i)
  | .inl (.inr ij) => .inl (.inr (.inr ij))
  | .inr p => .inr (.inr (.inr (.inl p)))

private def markInputs {L W : ℕ} : Query L W ⊕ Fin (CoefficientFrame.bits L W) → MarkInput L W
  | .inl (.inl r) => .inl (.inl r)
  | .inl (.inr (.inl i)) => .inr (.inl i)
  | .inl (.inr (.inr ij)) => .inl (.inr (.inr ij))
  | .inr x => .inr (.inr (.inr (.inr x)))

private noncomputable def markedFrame {L : ℕ} (W : ℕ) (dual deriv : WordCircuit L) : Frame (MarkInput L W) Bool :=
  times (dual.subst ((Frame.initial id).step dualInputs))
    (times (deriv.subst (Frame.initial derivInputs)) ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs)))

private def vac (L : ℕ) : Index L := ⟨∅, by simp⟩

private theorem value_subst {X Y : Type*} [Fintype X] [Fintype Y] (f : Frame Y Bool)
    (g : Frame X Y) (x : X → Bool) : value ((f.subst g).eval x) = value (f.eval (g.eval x)) := by
  simp only [value, Frame.subst_eval]

private theorem word_deriv {L : ℕ} (A I J : Index L) :
    wordEntry false A I J = matrix ℤ L (Pi.single A 1) I J := by
  rw [matrix_single_paths, one_mul]
  rfl

private theorem word_dual_vac {L : ℕ} (A B : Index L) : wordEntry true A B (vac L) = dualState ℤ L A.val B :=
  (dualState_paths A B).symm

private theorem bare_sum {L W : ℕ} (f : WordCircuit L) (hf : ChecksWord false f)
    (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden false L W → Bool, value ((bareFrame W f).eval (Sum.elim (query r A I J) y)) =
      oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  rw [sum_split]
  simp only [bareFrame, times_value, value_subst]
  have h1 (p : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      (Frame.initial bareWordWire).eval (Sum.elim (query r A I J) (Sum.elim p s)) = Sum.elim (wordQuery A I J) p := by
    funext k; cases k <;> exact Frame.initial_eval _ _ _
  have h2 (p : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      (Frame.initial bareScalarWire).eval (Sum.elim (query r A I J) (Sum.elim p s)) = Sum.elim (query r A I J) s := by
    funext k; cases k <;> exact Frame.initial_eval _ _ _
  simp only [h1, h2, ← Finset.mul_sum, CoefficientFrame.frame_sum, ← Finset.sum_mul]
  rw [hf A I J, word_deriv]
  simp only [oppositeMode, diagonal, multiplier, Bool.false_eq_true, ite_false, matrix_smul,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem marked_sum {L W : ℕ} (dual deriv : WordCircuit L) (hdual : ChecksWord true dual)
    (hderiv : ChecksWord false deriv) (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden true L W → Bool, value ((markedFrame W dual deriv).eval (Sum.elim (query r A I J) y)) =
      markedMode ℤ L W r (dualState ℤ L A.val) I J := by
  rw [sum_split, ← (maskEquiv L).sum_comp]
  simp_rw [sum_split (B := Packets L ⊕ Fin (CoefficientFrame.bits L W)),
    sum_split (B := Fin (CoefficientFrame.bits L W))]
  let inputs (B : Index L) (p d : Packets L → Bool) (s : Fin (CoefficientFrame.bits L W) → Bool) :
      MarkInput L W → Bool := Sum.elim (query r A I J) (Sum.elim (MaskCounter.mask B) (Sum.elim p (Sum.elim d s)))
  have h1 B p d s : ((Frame.initial id).step (dualInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (wordQuery A B (vac L)) p := by
    funext k; rcases k with (i | j | k) | q <;> simp [dualInputs, Expr.eval, inputs, query, wordQuery, vac, MaskCounter.mask]
  have h2 B p d s : (Frame.initial (derivInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (wordQuery B I J) d := by
    funext k; rcases k with (i | j | k) | q <;> exact Frame.initial_eval _ _ _
  have h3 B p d s : (Frame.initial (markInputs (L := L) (W := W))).eval (inputs B p d s) =
      Sum.elim (query r B I J) s := by
    funext k; rcases k with (i | j | k | t) | q <;> exact Frame.initial_eval _ _ _
  change ∑ B : Index L, ∑ p, ∑ d, ∑ s, value ((markedFrame W dual deriv).eval (inputs B p d s)) = _
  simp only [markedFrame, times_value, value_subst, h1, h2, h3, ← Finset.mul_sum,
    CoefficientFrame.frame_sum, ← Finset.sum_mul]
  simp only [multiplier, ite_true, markedMode, diagonal]
  split_ifs with h
  · rw [matrix_eq_sum_single]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mark_apply, Int.cast_id]
    apply Finset.sum_congr rfl
    intro B _
    rw [hdual A B (vac L), hderiv B I J, word_dual_vac, word_deriv]
    ring
  · simp

/-- Assemble the two word blocks with a binary signed scalar lookup. -/
noncomputable def assemble {L : ℕ} (marked : Bool) (W : ℕ) (dual deriv : WordCircuit L) :
    Frame (Query L W ⊕ Hidden marked L W) Bool :=
  match marked with
  | true => markedFrame W dual deriv
  | false => bareFrame W deriv

/-- A correctly implemented word checker yields the exact integer mode entry in both orientations. -/
theorem assemble_sum {L W : ℕ} (marked : Bool) (dual deriv : WordCircuit L)
    (hdual : ChecksWord true dual) (hderiv : ChecksWord false deriv) (r : Fin W) (A I J : Index L) :
    ∑ y : Hidden marked L W → Bool, value ((assemble marked W dual deriv).eval (Sum.elim (query r A I J) y)) =
      if marked then markedMode ℤ L W r (dualState ℤ L A.val) I J
      else oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  cases marked
  · exact bare_sum deriv hderiv r A I J
  · exact marked_sum dual deriv hdual hderiv r A I J

/-- Number of guessed bits when the banks are flattened to a single Boolean witness word. -/
def width (marked : Bool) (L W : ℕ) := Fintype.card (Hidden marked L W)

private theorem width_numeric (n : ℕ) : n + n*(1+(2*n+1)+(2*n+1)) + n*(1+(2*n+1)+(2*n+1)) +
    (n + n*(2*n+1)+1) ≤ (n+2)^6 := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- A uniform polynomial bound on all guessed bits. -/
theorem width_le (marked : Bool) (L W : ℕ) : width marked L W ≤ (L+W+2)^100 := by
  let n := L+W
  have hL : L ≤ n := Nat.le_add_right _ _
  have hW : W ≤ n := Nat.le_add_left _ _
  have hb : width marked L W ≤ n + n*(1+(2*n+1)+(2*n+1)) + n*(1+(2*n+1)+(2*n+1)) +
      (n + n*(2*n+1)+1) := by
    cases marked
    · change Fintype.card (Packets L ⊕ Fin (CoefficientFrame.bits L W)) ≤ _
      simp only [Packets, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
        CoefficientFrame.bits, CoefficientFrame.cap]
      apply Nat.add_le_add
      · calc
          _ ≤ n*(1+(2*n+1)+(2*n+1)) := by simp only [Nat.add_assoc]; gcongr
          _ ≤ _ := Nat.le_add_left _ _
      · gcongr
    · change Fintype.card (Fin L ⊕ Packets L ⊕ Packets L ⊕ Fin (CoefficientFrame.bits L W)) ≤ _
      simp only [Packets, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin,
        CoefficientFrame.bits, CoefficientFrame.cap, Nat.add_assoc]
      gcongr
  exact (hb.trans (width_numeric n)).trans (Nat.pow_le_pow_right (by omega) (by decide))

private def scalarCost (L W : ℕ) : ℕ :=
  let D := CoefficientFrame.cap L
  let b := CoefficientFrame.bits L W
  3*((L+D+1) + L*((L+D+1)*8)) + (W*(D+1)^3+b)*7 + 2*(W*(D+1)^3*(1+3*b+3)+1)

private theorem scalarCost_numeric (n : ℕ) : scalarCost n n ≤ (n+2)^30 := by
  unfold scalarCost CoefficientFrame.cap CoefficientFrame.bits
  dsimp only
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem assembly_overhead (n : ℕ) : 3*n + n*(1+(2*n+1)+(2*n+1)) ≤ (n+2)^6 := by
  zify
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- Polynomial size of the assembled checker from the two polynomial-size word circuits. -/
theorem assemble_size {L W : ℕ} (marked : Bool) (dual deriv : WordCircuit L)
    (hd : dual.size ≤ (L+2)^20) (hv : deriv.size ≤ (L+2)^20) :
    (assemble marked W dual deriv).size ≤ (L+W+2)^100 := by
  let n := L+W
  have hL : L ≤ n := Nat.le_add_right _ _
  have hW : W ≤ n := Nat.le_add_left _ _
  have hbase : 2 ≤ n+2 := by omega
  have mono (k t : ℕ) (h : k ≤ t) : (n+2)^k ≤ (n+2)^t := Nat.pow_le_pow_right (by omega) h
  have hc (m : Bool) : (CoefficientFrame.frame L W m).size ≤ (n+2)^30 := by
    apply (CoefficientFrame.frame_size _ _ _).trans
    change scalarCost L W ≤ _
    apply le_trans _ (scalarCost_numeric n)
    have hd : CoefficientFrame.cap L ≤ CoefficientFrame.cap n := by
      unfold CoefficientFrame.cap
      gcongr
    have hb : CoefficientFrame.bits L W ≤ CoefficientFrame.bits n n :=
      Nat.add_le_add_right (Nat.add_le_add hW hd) 1
    unfold scalarCost
    dsimp only
    repeat' first | assumption | exact le_rfl | apply Nat.add_le_add | apply Nat.mul_le_mul
  have hdu : dual.size ≤ (n+2)^30 := hd.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) _).trans (mono _ _ (by decide)))
  have hde : deriv.size ≤ (n+2)^30 := hv.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hL 2) _).trans (mono _ _ (by decide)))
  have h14 : 14 ≤ (n+2)^30 := (show 14 ≤ 2^4 by decide).trans ((Nat.pow_le_pow_left hbase 4).trans (mono _ _ (by decide)))
  apply le_trans _ (mono 33 100 (by decide))
  calc
    _ ≤ 8*(n+2)^30 := by
      cases marked
      · have ht := times_size (deriv.subst (Frame.initial (bareWordWire (L := L) (W := W))))
          ((CoefficientFrame.frame L W false).subst (Frame.initial bareScalarWire))
        simp only [Frame.subst_size, Frame.initial_size, Nat.zero_add] at ht
        change (bareFrame W deriv).size ≤ _
        change (bareFrame W deriv).size ≤ _ at ht
        have := hc false
        omega
      · have hr := Frame.step_size_le (Frame.initial (id : MarkInput L W → _)) (dualInputs (L := L) (W := W)) 1
          (by rintro ((i|j|k)|p) <;> rfl)
        simp only [Frame.initial_size, WordQuery, Packets, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_unit, Fintype.card_fin, Nat.zero_add, Nat.mul_one] at hr
        have hrow : ((Frame.initial (id : MarkInput L W → _)).step dualInputs).size ≤ (n+2)^30 := by
          apply hr.trans
          apply le_trans _ ((assembly_overhead n).trans (mono _ _ (by decide)))
          rw [show 3*n = n+(n+n) by omega, Nat.add_assoc 1]
          gcongr
        have hs := times_size (deriv.subst (Frame.initial (derivInputs (L := L) (W := W))))
          ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs))
        have ht := times_size (dual.subst ((Frame.initial id).step dualInputs))
          (times (deriv.subst (Frame.initial derivInputs)) ((CoefficientFrame.frame L W true).subst (Frame.initial markInputs)))
        simp only [Frame.subst_size, Frame.initial_size, Nat.zero_add] at hs ht
        change (markedFrame W dual deriv).size ≤ _ at ht ⊢
        have := hc true
        omega
    _ ≤ (n+2)^3*(n+2)^30 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase 3)
    _ = _ := by rw [← pow_add]

end Crossing.Signed.KernelFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingWordPorts.lean
section

/-! # Boolean input ports and erasure transitions for the signed field-word verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

/-- The source, output and input occupation-mask ports. -/
abbrev Masks (L : ℕ) := Fin L ⊕ Fin L ⊕ Fin L
/-- The deletion bit and two binary guesses for one derivative row. -/
abbrev Fields (L : ℕ) := Unit ⊕ Fin (Padded.width L) ⊕ Fin (Padded.width L)
/-- The complete fixed-width signed witness. -/
abbrev Witnesses (L : ℕ) := Fin L × Fields L
/-- All free wires of the field-word verifier. -/
abbrev Inputs (L : ℕ) := Masks L ⊕ Witnesses L

/-- All source, requested-output and initial-input occupation bits, followed by the packets. -/
def pack {L : ℕ} (A I J : Finset ℕ) (x : Witnesses L → Bool) : Inputs L → Bool :=
  Sum.elim (Sum.elim (fun i => decide (i.val ∈ A))
    (Sum.elim (fun i => decide (i.val ∈ I)) (fun i => decide (i.val ∈ J)))) x

/-- Address of the creation/deletion selector. -/
def delPort {L : ℕ} (m : Fin L) : Inputs L := .inr (m,.inl ())
/-- Address of a bit of the guessed mode. -/
def modePort {L : ℕ} (m : Fin L) (i : Fin (Padded.width L)) : Inputs L := .inr (m,.inr (.inl i))
/-- Address of a bit of the guessed multiplicity. -/
def weightPort {L : ℕ} (m : Fin L) (i : Fin (Padded.width L)) : Inputs L := .inr (m,.inr (.inr i))

/-- Decode the Boolean fields of a packet into finite binary numbers. -/
def packet {L : ℕ} (x : Witnesses L → Bool) (m : Fin L) : Padded.Packet L :=
  (x (m, .inl ()), Lookup.number _ (fun i => x (m,.inr (.inl i))),
    Lookup.number _ (fun i => x (m,.inr (.inr i))))

/-- Each bit assignment encodes one packet tuple and each packet tuple has one encoding. -/
def packetEquiv (L : ℕ) : (Witnesses L → Bool) ≃ (Fin L → Padded.Packet L) where
  toFun := packet
  invFun p a := a.2.elim (fun _ => (p a.1).1)
    (Sum.elim ((Lookup.number _).symm (p a.1).2.1) ((Lookup.number _).symm (p a.1).2.2))
  left_inv x := by
    funext ⟨m,f⟩
    rcases f with u | k | k
    · cases u; rfl
    · simp [packet]
    · simp [packet]
  right_inv p := by funext m; simp [packet]

/-- Boolean equality test for the mode code and a fixed natural value. -/
def isMode {L : ℕ} (m : Fin L) (k : ℕ) : Expr (Inputs L) :=
  .and (Lookup.less _ (modePort m) (k+1)) (.not (Lookup.less _ (modePort m) k))

theorem isMode_eval {L : ℕ} (m : Fin L) (k : ℕ) (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (isMode m k).eval (pack A I J x) = decide ((packet x m).2.1.val = k) := by
  rw [isMode, Expr.eval, Expr.eval, Lookup.less_eval, Lookup.less_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  dsimp [packet, modePort, pack, Function.comp_def]
  omega

theorem isMode_size {L : ℕ} (m : Fin L) (k : ℕ) :
    (isMode m k).size ≤ 6 * Padded.width L + 4 := by
  simp only [isMode, Expr.size]
  have := Lookup.less_size _ (modePort m) (k+1)
  have := Lookup.less_size _ (modePort m) k
  omega

/-- Propagate all ports while erasing the chosen mode from the active endpoint. -/
def afterExpr {L : ℕ} (m : Fin L) : Inputs L → Expr (Inputs L)
  | .inl (.inr (.inl k)) =>
    .and (.input (.inl (.inr (.inl k)))) (.not (.and (.input (.inl (.inl m)))
      (.and (.not (.input (delPort m))) (isMode m k))))
  | .inl (.inr (.inr k)) =>
    .and (.input (.inl (.inr (.inr k)))) (.not (.and (.input (.inl (.inl m)))
      (.and (.input (delPort m)) (isMode m k))))
  | p => .input p

/-- Gate frame updating the live masks for the next derivative. -/
noncomputable def after {L : ℕ} (m : Fin L) : Frame (Inputs L) (Inputs L) :=
  (Frame.initial id).step (afterExpr m)

theorem after_eval {L : ℕ} (m : Fin L) (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (after m).eval (pack A I J x) =
      let ij := Padded.next (decide (m.val ∈ A)) (packet x m) I J
      pack A ij.1 ij.2 x := by
  funext p
  have h : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A I J x) = pack A I J x := by ext; simp
  rw [after, Frame.step_eval, h]
  rcases p with (k | k | k) | w
  · rfl
  · simp only [afterExpr, Expr.eval, isMode_eval]
    by_cases hm : m.val ∈ A <;> cases hd : x (m,.inl ()) <;>
      simp [Padded.next, hm, hd, pack, packet, delPort, Finset.mem_erase, eq_comm, and_comm]
  · simp only [afterExpr, Expr.eval, isMode_eval]
    by_cases hm : m.val ∈ A <;> cases hd : x (m,.inl ()) <;>
      simp [Padded.next, hm, hd, pack, packet, delPort, Finset.mem_erase, eq_comm, and_comm]
  · rfl

theorem after_size {L : ℕ} (m : Fin L) :
    (after m).size ≤ Fintype.card (Inputs L) * (6 * Padded.width L + 14) := by
  apply (Frame.step_size_le (Frame.initial id) (afterExpr m) (6 * Padded.width L + 14) ?_).trans (by simp)
  intro p
  rcases p with (k | k | k) | w
  · change 1 ≤ _; omega
  · simp only [afterExpr, Expr.size]; have := isMode_size m k; omega
  · simp only [afterExpr, Expr.size]; have := isMode_size m k; omega
  · change 1 ≤ _; omega

/-- Sign-selecting circuit outputs. The zero value sets both outputs to false. -/
def flag (z : ℤ) (neg : Bool) : Bool := if neg then decide (z < 0) else decide (0 < z)

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingWordPhase.lean
section

/-! # Exterior and normal-order signs of a padded field packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open VPVNP.JointScalar (parallel parallel_size parallel_eval)

private def belowExpr {L : ℕ} (m k : Fin L) : Expr (Inputs L) :=
  .and (.not (Lookup.less _ (modePort m) (k.val+1)))
    (Expr.mux (.input (delPort m)) (.input (.inl (.inr (.inr k)))) (.input (.inl (.inr (.inl k)))))

private noncomputable def below {L : ℕ} (m : Fin L) : Frame (Inputs L) (Fin L) :=
  (Frame.initial id).step (belowExpr m)

private def lowerState {L : ℕ} (g : Padded.Packet L) (I J : Index L) : Index L :=
  ⟨(if g.1 then J.val else I.val).filter (· < g.2.1.val), Finset.mem_powerset.mpr
    ((Finset.filter_subset ..).trans (by cases h : g.1 <;> simp [Finset.mem_powerset.mp]))⟩

private theorem below_eval {L : ℕ} (m : Fin L) (A I J : Index L) (x : Witnesses L → Bool) :
    (below m).eval (pack A.val I.val J.val x) = MaskCounter.mask (lowerState (packet x m) I J) := by
  have hx : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A.val I.val J.val x) =
      pack A.val I.val J.val x := by ext; simp
  funext k
  rw [below, Frame.step_eval, hx, belowExpr, Expr.eval, Expr.eval, Lookup.less_eval, Expr.eval_mux]
  apply Bool.eq_iff_iff.mpr
  cases hd : x (m,.inl ()) <;> simp [MaskCounter.mask, lowerState, Expr.eval, delPort, modePort, packet, pack,
    Function.comp_def, hd, and_comm]

private theorem below_size {L : ℕ} (m : Fin L) :
    (below m).size ≤ L * (3 * Padded.width L + 12) := by
  apply (Frame.step_size_le (Frame.initial id) (belowExpr m) (3*Padded.width L+12) ?_).trans
  · simp
  intro k
  have := Lookup.less_size _ (modePort m) (k.val+1)
  simp only [belowExpr, Expr.mux, Expr.size]
  omega

/-- The number of occupied derivative orders still to be processed. -/
def remaining (T A : Finset ℕ) : ℕ := (A.filter (· ∈ T)).card

private abbrev PhasePorts (L : ℕ) := Inputs L ⊕ (Unit ⊕ Unit)

private def phaseExpr {L : ℕ} (m : Fin L) (neg : Bool) : Expr (PhasePorts L) :=
  let lower : Expr (PhasePorts L) := .input (.inr (.inl ()))
  let normal : Expr (PhasePorts L) := .and (.input (.inl (delPort m))) (.input (.inr (.inr ())))
  let minus := Expr.and (.input (.inl (.inl (.inl m)))) (Expr.mux normal (.not lower) lower)
  if neg then minus else .not minus

/-- The pair of flags recording the product of the exterior and normal-ordering signs. -/
noncomputable def phase {L : ℕ} (m : Fin L) (T : Finset ℕ) : Frame (Inputs L) Bool :=
  let lower := (MaskCounter.parity (fun _ : Fin L => true)).subst (below m)
  let tail := (MaskCounter.parity (fun i : Fin L => decide (i.val ∈ T))).subst
    (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L)))
  (parallel lower tail).withInput.step (phaseExpr m)

/-- Mathematical sign computed by the parity counters. -/
def phaseValue {L : ℕ} (m : Fin L) (T A I J : Finset ℕ) (g : Padded.Packet L) : ℤ :=
  if m.val ∈ A then
    (if g.1 then (-1 : ℤ) ^ remaining T A else 1) *
      insertionSign g.2.1.val ((if g.1 then J else I).erase g.2.1.val)
  else 1

private theorem erase_lower (S : Finset ℕ) (k : ℕ) :
    (S.erase k).filter (· < k) = S.filter (· < k) := by ext; simp; omega

private theorem sign_flag (n : ℕ) (b : Bool) :
    flag ((-1 : ℤ)^n) b = if b then decide (n%2=1) else !(decide (n%2=1)) := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases b <;> simp [h, flag]

theorem phase_eval {L : ℕ} (m : Fin L) (T : Finset ℕ) (A I J : Index L) (x : Witnesses L → Bool)
    (b : Bool) :
    (phase m T).eval (pack A.val I.val J.val x) b =
      flag (phaseValue m T A.val I.val J.val (packet x m)) b := by
  let g := packet x m
  let S := if g.1 then J.val else I.val
  let n := (S.filter (· < g.2.1.val)).card
  have h₁ : ((MaskCounter.parity (fun _ : Fin L => true)).subst (below m)).eval
      (pack A.val I.val J.val x) () = decide (n % 2 = 1) := by
    rw [Frame.subst_eval, below_eval]
    simpa [lowerState, n, S, g] using MaskCounter.parity_eval_index (fun _ => true) (lowerState g I J)
  have h₂ : ((MaskCounter.parity (fun i : Fin L => decide (i.val ∈ T))).subst
      (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L)))).eval (pack A.val I.val J.val x) () =
      decide (remaining T A.val % 2 = 1) := by
    rw [Frame.subst_eval]
    have hi : (Frame.initial (fun i : Fin L => (Sum.inl (Sum.inl i) : Inputs L))).eval
        (pack A.val I.val J.val x) = MaskCounter.mask A := by ext; simp [pack, MaskCounter.mask]
    rw [hi, MaskCounter.parity_eval_index (fun i => decide (i ∈ T))]
    have he : A.val.filter (fun i => decide (i ∈ T)) = A.val.filter (· ∈ T) := by ext; simp
    rw [he]
    rfl
  have hr : (phase m T).eval (pack A.val I.val J.val x) b =
      let minus := decide (m.val ∈ A.val) &&
        (if g.1 && decide (remaining T A.val % 2 = 1) then !(decide (n % 2 = 1)) else decide (n % 2 = 1))
      if b then minus else !minus := by
    cases b <;>
      simp only [phase, Frame.step_eval, phaseExpr, Bool.false_eq_true, ite_false, ite_true, Expr.eval,
        Expr.eval_mux, Frame.withInput_eval_inl, Frame.withInput_eval_inr, parallel_eval, Sum.elim_inl,
        Sum.elim_inr, h₁, h₂] <;> rfl
  rw [hr]
  have he : insertionSign g.2.1.val (S.erase g.2.1.val) = (-1)^n := by rw [insertionSign, erase_lower]
  by_cases hm : m.val ∈ A.val
  · simp only [phaseValue, hm, ite_true, decide_true, Bool.true_and]
    change _ = flag ((if g.1 then (-1:ℤ) ^ remaining T A.val else 1) * insertionSign g.2.1.val (S.erase g.2.1.val)) b
    rw [he]
    cases hd : g.1
    · simp [sign_flag]
    · simp only [ite_true, Bool.true_and, ← pow_add, sign_flag]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        rcases Nat.mod_two_eq_zero_or_one (remaining T A.val) with ht | ht <;> cases b <;>
        simp [Nat.add_mod, hn, ht]
  · cases b <;> simp [phaseValue, hm, flag]

theorem phase_size {L : ℕ} (m : Fin L) (T : Finset ℕ) : (phase m T).size ≤ 120*(L+1)^2 := by
  unfold phase
  apply (Frame.step_size_le _ _ 20 (fun b => ?_)).trans
  · simp only [Frame.withInput_size, parallel_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_bool]
    have h₁ := MaskCounter.parity_size (fun _ : Fin L => true)
    have h₂ := MaskCounter.parity_size (fun i : Fin L => decide (i.val ∈ T))
    have h₃ := below_size m
    unfold Padded.width at h₃
    nlinarith
  · cases b <;> simp [phaseExpr, Expr.mux, Expr.size]

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingWordAmplitude.lean
section

/-! # Signed binomial-weight lookup for one padded field factor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def selectMode {L : ℕ} (m : Fin L) (a : Bool × Fin L) : Expr (Inputs L) :=
  let del := Expr.input (delPort m)
  .and (isMode m a.2) (.and (if a.1 then del else .not del)
    (.input (.inl (.inr (if a.1 then .inr a.2 else .inl a.2)))))

private theorem selectMode_eval {L : ℕ} (m : Fin L) (a : Bool × Fin L)
    (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (selectMode m a).eval (pack A I J x) = decide ((packet x m).2.1.val = a.2.val ∧
      (packet x m).1 = a.1 ∧ a.2.val ∈ (if a.1 then J else I)) := by
  rcases a with ⟨d,k⟩
  cases d <;> simp only [selectMode, Expr.eval, Bool.false_eq_true, ite_true, ite_false, isMode_eval] <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] <;> simp [pack, delPort, packet]

private theorem entry_zero {σ K : Type*} [Fintype K] (z : K → ℤ) (sel : K → Expr σ)
    (b : ℕ) (g : Fin b → σ) (neg : Bool) (x : σ → Bool) (h : ∀ i, (sel i).eval x = false) :
    (Lookup.entry z sel b g neg).eval x = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [Lookup.entry, Expr.eval_disjoin_true] at ht
  obtain ⟨_, he, hh⟩ := ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  split_ifs at hh <;> simp [Expr.eval, h] at hh

private noncomputable def amplitudeExpr {L : ℕ} (dual : Bool) (m : Fin L) (neg : Bool) : Expr (Inputs L) :=
  let z (a : Bool × Fin L) := Padded.coefficient dual a.1 m a.2
  let pad := .and (.not (.input (delPort m))) (.and (Lookup.less _ (modePort m) 1)
      (Lookup.less _ (weightPort m) 1))
  Expr.mux (.input (.inl (.inl m))) (Lookup.entry z (selectMode m) _ (weightPort m) neg)
    (if neg then .const false else pad)

/-- The scalar of the field factor before the exterior and normal-order signs. -/
def amplitudeValue {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (g : Padded.Packet L) : ℤ :=
  if m.val ∈ A then
    if g.2.1.val < L ∧ g.2.1.val ∈ (if g.1 then J else I) then
      signedGuess (Padded.coefficient dual g.1 m g.2.1.val) g.2.2.val else 0
  else if g = Padded.padding L then 1 else 0

private theorem signGuess_flag (z : ℤ) (n : ℕ) (neg : Bool) :
    flag (signedGuess z n) neg = decide ((if neg then z < 0 else 0 < z) ∧ n < z.natAbs) := by
  by_cases hn : n < z.natAbs <;> rcases lt_trichotomy z 0 with hz | rfl | hz <;> cases neg <;>
    simp [flag, signedGuess, *, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, not_lt_of_gt]

private theorem amplitudeExpr_eval {L : ℕ} (dual : Bool) (m : Fin L) (neg : Bool)
    (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (amplitudeExpr dual m neg).eval (pack A I J x) = flag (amplitudeValue dual m A I J (packet x m)) neg := by
  let g := packet x m
  rw [amplitudeExpr, Expr.eval_mux]
  change (if decide (m.val ∈ A) then _ else _) = _
  by_cases hm : m.val ∈ A
  · simp only [hm, decide_true, ite_true, amplitudeValue]
    by_cases h : g.2.1.val < L ∧ g.2.1.val ∈ (if g.1 then J else I)
    · let i : Bool × Fin L := (g.1, ⟨g.2.1.val, h.1⟩)
      have hi (a : Bool × Fin L) : (selectMode m a).eval (pack A I J x) = decide (i = a) := by
        rw [selectMode_eval]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        change (g.2.1.val = a.2.val ∧ g.1 = a.1 ∧ _) ↔ _
        constructor
        · rintro ⟨hk,hd,_⟩
          exact Prod.ext hd (Fin.ext hk)
        · rintro rfl
          exact ⟨rfl,rfl,h.2⟩
      rw [ite_eq_left h, signGuess_flag, Lookup.entry_eval _ _ _ _ _ i hi]
      rfl
    · have hn (a : Bool × Fin L) : (selectMode m a).eval (pack A I J x) = false := by
        rw [selectMode_eval, decide_eq_false_iff_not]
        rintro ⟨hk,hd,hs⟩
        exact h ⟨by rw [show g.2.1.val = a.2.val from hk]; exact a.2.isLt,
          by simpa only [g, hk, hd] using hs⟩
      rw [ite_eq_right h, entry_zero _ _ _ _ _ _ hn]
      cases neg <;> rfl
  · simp only [hm, decide_false, Bool.false_eq_true, ite_false, amplitudeValue]
    have hpad : g = Padded.padding L ↔ g.1 = false ∧ g.2.1.val < 1 ∧ g.2.2.val < 1 := by
      rcases g with ⟨v,k,u⟩
      change (v,k,u) = (false,0,0) ↔ _
      constructor
      · rintro h; cases h; simp
      · rintro ⟨hd,hk,hu⟩
        change k.val < 1 at hk
        change u.val < 1 at hu
        exact Prod.ext hd (Prod.ext (Fin.ext (by change k.val = 0; omega))
          (Fin.ext (by change u.val = 0; omega)))
    cases neg <;> simp only [ite_true, Bool.false_eq_true, ite_false, Expr.eval, Lookup.less_eval]
    · change ((!g.1) && (decide (g.2.1.val < 1) && decide (g.2.2.val < 1))) =
        flag (if g = Padded.padding L then 1 else 0) false
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [← hpad]
      split_ifs <;> simp_all [flag]
    · by_cases he : g = Padded.padding L <;> simp [flag, he, g] at *

/-- The pair of acceptance outputs for the signed binomial and the validity of the selected mode. -/
noncomputable def amplitude {L : ℕ} (dual : Bool) (m : Fin L) : Frame (Inputs L) Bool :=
  (Frame.initial id).step (amplitudeExpr dual m)

theorem amplitude_eval {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (x : Witnesses L → Bool)
    (neg : Bool) :
    (amplitude dual m).eval (pack A I J x) neg = flag (amplitudeValue dual m A I J (packet x m)) neg := by
  simp only [amplitude, Frame.step_eval]
  rw [show (Frame.initial (id : Inputs L → Inputs L)).eval (pack A I J x) = pack A I J x by ext; simp]
  exact amplitudeExpr_eval dual m neg A I J x

theorem amplitude_size {L : ℕ} (dual : Bool) (m : Fin L) :
    (amplitude dual m).size ≤ 100 * (L+1)^2 := by
  apply (Frame.step_size_le (Frame.initial id) (amplitudeExpr dual m) (50*(L+1)^2) ?_).trans
  · simp; omega
  intro neg
  have hs (a : Bool × Fin L) : (selectMode m a).size ≤ 6 * Padded.width L + 10 := by
    rcases a with ⟨d,k⟩
    have hk := isMode_size m k
    cases d <;> simp only [selectMode, Expr.size, ite_true, Bool.false_eq_true, ite_false] <;> omega
  have he := Lookup.entry_size (fun a : Bool × Fin L => Padded.coefficient dual a.1 m a.2)
    (selectMode m) _ (weightPort m) neg _ hs
  have h₁ := Lookup.less_size _ (modePort m) 1
  have h₂ := Lookup.less_size _ (weightPort m) 1
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at he
  cases neg <;> simp only [amplitudeExpr, Expr.mux, Expr.size, Bool.false_eq_true, ite_true, ite_false] <;>
    unfold Padded.width at * <;> nlinarith

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI

end
