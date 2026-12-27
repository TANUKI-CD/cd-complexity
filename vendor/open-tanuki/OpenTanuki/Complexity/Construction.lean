import OpenTanuki.Complexity.StraightLine
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

/-! Concatenation of straight-line programs and construction of new wires. Linear combinations
of available values have zero multiplicative cost, and a product of two such combinations costs
one multiplication. All previously available values remain available after these extensions. -/

namespace OpenTanuki.StraightLine

open MvPolynomial

namespace Program

variable {F : Type*} {n m l : ℕ}

/-- Run `Q` with the final wires of `P` as its initial wires. -/
def append (P : Program F n m) : {l : ℕ} → Program F m l → Program F n l
  | _, .input => P
  | _, .step Q i => .step (P.append Q) i

/-- The final width of a program is at least its number of inputs. -/
theorem inputs_le (P : Program F n m) : n ≤ m := by
  induction P with
  | input => exact le_rfl
  | step _ _ ih => exact ih.trans (Nat.le_succ _)

theorem append_assoc {t : ℕ} (P : Program F n m) (Q : Program F m l) (S : Program F l t) :
    (P.append Q).append S = P.append (Q.append S) := by
  induction S with
  | input => rfl
  | step _ _ ih => simp only [append, ih]

theorem cost_append (w : Costs) [CommRing F] (P : Program F n m) (Q : Program F m l) :
    (P.append Q).cost w = P.cost w + Q.cost w := by
  induction Q with
  | input => simp only [append, cost, Nat.add_zero]
  | step _ _ ih => simp only [append, cost, ih, Nat.add_assoc]

variable [CommRing F]

section Run

variable {A : Type*} [CommRing A] [Algebra F A]

theorem run_append (P : Program F n m) (Q : Program F m l) (x : Fin n → A) :
    (P.append Q).run x = Q.run (P.run x) := by
  induction Q with
  | input => rfl
  | step _ _ ih => simp only [append, run, ih]

theorem run_castLE (P : Program F n m) (x : Fin n → A) (i : Fin n) :
    P.run x (Fin.castLE P.inputs_le i) = x i := by
  induction P with
  | input => rfl
  | step P ins ih =>
    have hi : Fin.castLE (P.step ins).inputs_le i = Fin.castSucc (Fin.castLE P.inputs_le i) := rfl
    rw [hi]
    simpa only [run, Fin.snoc_castSucc] using ih

theorem run_append_old (P : Program F n m) (Q : Program F m l) (x : Fin n → A) (i : Fin m) :
    (P.append Q).run x (Fin.castLE Q.inputs_le i) = P.run x i := by
  rw [run_append, run_castLE]

theorem span_run_le_append (P : Program F n m) (Q : Program F m l) (x : Fin n → A) :
    Submodule.span F (Set.range (P.run x)) ≤ Submodule.span F (Set.range ((P.append Q).run x)) :=
  Submodule.span_mono (fun _ ⟨i, hi⟩ => ⟨Fin.castLE Q.inputs_le i, (run_append_old P Q x i).trans hi⟩)

theorem span_run_le_step (P : Program F n m) (ins : Instr F m) (x : Fin n → A) :
    Submodule.span F (Set.range (P.run x)) ≤ Submodule.span F (Set.range ((P.step ins).run x)) :=
  Submodule.span_mono (fun _ ⟨i, hi⟩ => ⟨Fin.castSucc i, by simpa only [run, Fin.snoc_castSucc] using hi⟩)

/-- A finite linear combination of input wires can be computed with zero multiplicative cost. -/
theorem exists_linearCombination (a : Fin m → F) (s : Finset (Fin m)) (x : Fin m → A) :
    ∃ (l : ℕ) (Q : Program F m l) (o : Fin l), Q.cost Costs.multiplicative = 0 ∧
      Q.run x o = ∑ i ∈ s, a i • x i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨m + 1, .step .input (.const 0), Fin.last m, rfl, ?_⟩
    simp [run, Instr.eval]
  | insert i s hi ih =>
    obtain ⟨l, Q, o, hc, ho⟩ := ih
    let Q' := Q.step (.smul (a i) (Fin.castLE Q.inputs_le i))
    let Q'' := Q'.step (.add (Fin.last l) (Fin.castSucc o))
    refine ⟨l + 1 + 1, Q'', Fin.last (l + 1), ?_, ?_⟩
    · change Q.cost Costs.multiplicative + 0 + 0 = 0
      simpa only [Nat.add_zero] using hc
    · simp [Q'', Q', run, Instr.eval, run_castLE, Finset.sum_insert hi, ho]

end Run

/-- The linear span of all formal wire values of a program. -/
noncomputable def valueSpan (P : Program F n m) : Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F (Set.range (P.run (X : Fin n → MvPolynomial (Fin n) F)))

/-- Append a wire for any element in the linear span of the available values. -/
theorem exists_append_linear (P : Program F n m) {f : MvPolynomial (Fin n) F}
    (hf : f ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F m l) (o : Fin l), Q.cost Costs.multiplicative = 0 ∧
      (P.append Q).run X o = f := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hf
  obtain ⟨l, Q, o, hc, ho⟩ := exists_linearCombination a Finset.univ
    (P.run (X : Fin n → MvPolynomial (Fin n) F))
  exact ⟨l, Q, o, hc, by rw [run_append, ho, ha]⟩

/-- A product of two elements of the available span extends that span at multiplicative cost one. -/
theorem exists_product (P : Program F n m) {f g : MvPolynomial (Fin n) F}
    (hf : f ∈ P.valueSpan) (hg : g ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F n l), Q.cost Costs.multiplicative = P.cost Costs.multiplicative + 1 ∧
      P.valueSpan ≤ Q.valueSpan ∧ f * g ∈ Q.valueSpan := by
  obtain ⟨l, Qf, i, hcf, hif⟩ := P.exists_append_linear hf
  let P' := P.append Qf
  obtain ⟨t, Qg, j, hcg, hjg⟩ := P'.exists_append_linear (P.span_run_le_append Qf X hg)
  let P'' := P'.append Qg
  let ins : Instr F t := .mul (Fin.castLE Qg.inputs_le i) j
  refine ⟨t + 1, P''.step ins, ?_, ?_, ?_⟩
  · change P''.cost Costs.multiplicative + 1 = _
    simp only [P'', P', cost_append, hcg, hcf, Nat.add_zero]
  · exact (P.span_run_le_append Qf X).trans ((P'.span_run_le_append Qg X).trans (P''.span_run_le_step ins X))
  · apply Submodule.subset_span
    refine ⟨Fin.last t, ?_⟩
    simp only [run, Fin.snoc_last, ins, Instr.eval, P'', run_append_old, P', hif, hjg]

/-- Append a finite family of products of elements in the available span. -/
theorem exists_products {ι : Type*} [DecidableEq ι] (s : Finset ι) (P : Program F n m)
    (f g : ι → MvPolynomial (Fin n) F)
    (hf : ∀ i ∈ s, f i ∈ P.valueSpan) (hg : ∀ i ∈ s, g i ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F n l), Q.cost Costs.multiplicative ≤ P.cost Costs.multiplicative + s.card ∧
      P.valueSpan ≤ Q.valueSpan ∧ ∀ i ∈ s, f i * g i ∈ Q.valueSpan := by
  induction s using Finset.induction_on with
  | empty => exact ⟨m, P, by simp, le_rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨l, Q, hc, hle, hprod⟩ := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj)) (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    obtain ⟨t, S, hc', hle', hi'⟩ := Q.exists_product (hle (hf i (Finset.mem_insert_self i s)))
      (hle (hg i (Finset.mem_insert_self i s)))
    refine ⟨t, S, ?_, hle.trans hle', ?_⟩
    · rw [hc', Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
      exact Nat.add_le_add_right hc 1
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi'
      · exact hle' (hprod j hj)

/-- Any finite family in the span of the available values can be made into output wires at zero
additional multiplicative cost. -/
theorem exists_append_outputs {d : ℕ} (P : Program F n m) (f : Fin d → MvPolynomial (Fin n) F)
    (hf : ∀ i, f i ∈ P.valueSpan) :
    ∃ (l : ℕ) (Q : Program F m l) (outs : Fin d → Fin l), Q.cost Costs.multiplicative = 0 ∧
      (P.append Q).Computes outs f := by
  induction d generalizing m with
  | zero => exact ⟨m, .input, Fin.elim0, rfl, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨l, Q, o, hc, ho⟩ := P.exists_append_linear (hf (Fin.last d))
    obtain ⟨t, S, outs, hc', houts⟩ := ih (P.append Q) (f ∘ Fin.castSucc)
      (fun i => P.span_run_le_append Q X (hf (Fin.castSucc i)))
    refine ⟨t, Q.append S, Fin.snoc outs (Fin.castLE S.inputs_le o), ?_, ?_⟩
    · simp only [cost_append, hc, hc', Nat.add_zero]
    · intro i
      rw [← append_assoc]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last, run_append_old] using ho
      · simpa only [Fin.snoc_castSucc, Function.comp_apply] using houts j

end Program

end OpenTanuki.StraightLine
