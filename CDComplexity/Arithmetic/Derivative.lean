import CDComplexity.Arithmetic.Steps
import OpenTanuki.Tensor.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Reverse differentiation over commutative rings

Following the pullback proof in OpenTanuki.Complexity.BaurStrassen,
we use dual numbers to certify the chain rule on arbitrary rings. Every
accumulation is charged, including additions and scalar multiplications.
The complete gradient costs at most five times the forward cost.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set OpenTanuki StraightLine TrivSqZeroExt

abbrev Tangent (A : Type*) := TrivSqZeroExt A A

namespace Reverse
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {S : Set A} {m n c : ℕ}

def vary (v d : Vec n A) : Vec n (Tangent A) :=
  fun i => inl (v i) + inr (d i)

@[simp] theorem vary_fst (v d : Vec n A) (i : Fin n) : (vary v d i).fst = v i := by
  simp [vary]

@[simp] theorem vary_snd (v d : Vec n A) (i : Fin n) : (vary v d i).snd = d i := by
  simp [vary]

theorem vary_run (P : Program R n m) (v d : Vec n A) (i : Fin m) :
    (P.run (vary v d) i).fst = P.run v i := by
  simpa [Function.comp_def] using Program.run_algHom (fstHom R A A) (vary v d) P i

theorem bump (v d : Vec m A) (i : Fin m) (a : A) :
    dot (v + Pi.single i a) d = dot v d + a * d i := by
  rw [dot_add_left]
  simp [dot, Pi.single_apply, ite_mul]

private theorem accumulate (v : Vec m A) (hv : ∀ i, v i ∈ S) (i : Fin m) {a : A}
    (ha : Steps R S 1 {a}) : Steps R S 2 (range (v + Pi.single i a)) := by
  refine ha.chain ((Steps.add (R := R) (S := S ∪ {a}) (a := v i) (b := a) (Or.inl (hv i)) (Or.inr (mem_singleton a))).out ?_)
  rintro _ ⟨j,rfl⟩
  by_cases hj : j = i
  · subst j
    exact Or.inr (by simp)
  · exact Or.inl (Or.inl (by simpa [hj] using hv j))

private theorem twice (v : Vec m A) (hv : ∀ i, v i ∈ S) (i j : Fin m) {a b : A}
    (ha : Steps R S 1 {a}) (hb : Steps R S 1 {b}) :
    Steps R S 4 (range (v + Pi.single i a + Pi.single j b)) :=
  (accumulate v hv i ha).chain (accumulate (S := S ∪ range (v + Pi.single i a)) (v + Pi.single i a) (fun l => Or.inr (mem_range_self l)) j
    (hb.weaken subset_union_left))

private theorem gate (op : Instr R m) (v : Vec m A) (hv : ∀ i, v i ∈ S)
    (z : Vec m A) (hz : ∀ i, z i ∈ S) (a : A) (ha : a ∈ S) :
    ∃ w : Vec m A, Steps R S (4 * op.cost Costs.total) (range w) ∧
      ∀ x : Vec m (Tangent A), (∀ i, (x i).fst = v i) →
        dot z (snd ∘ x) + a * (op.eval x).snd = dot w (snd ∘ x) := by
  have h : Steps R S 1 {a} := (Steps.use ha).mono (by decide)
  cases op with
  | const r =>
    refine ⟨z,.read (range_subset_iff.mpr hz),fun x _ => ?_⟩
    change _ + a * 0 = _
    simp
  | add i j =>
    refine ⟨_,twice z hz i j h h,fun x _ => ?_⟩
    rw [bump,bump]
    simp only [Function.comp_apply, Instr.eval, snd_add]
    ring
  | sub i j =>
    refine ⟨_,twice z hz i j h (.neg ha),fun x _ => ?_⟩
    rw [bump,bump]
    simp only [Function.comp_apply, Instr.eval, snd_sub]
    ring
  | smul r i =>
    refine ⟨_,(accumulate z hz i (Steps.smul (R := R) r ha)).mono (by change 2 ≤ 4; decide),fun x _ => ?_⟩
    rw [bump]
    simp only [Function.comp_apply, Instr.eval, snd_smul]
    simp only [Algebra.smul_def]
    ring
  | mul i j =>
    refine ⟨_,twice z hz i j (.mul ha (hv j)) (.mul ha (hv i)),fun x hx => ?_⟩
    rw [bump,bump]
    simp only [Function.comp_apply, Instr.eval, snd_mul, hx, op_smul_eq_smul, smul_eq_mul]
    ring

theorem pullback (P : Program R n m) (v : Vec n A) (hv : ∀ i, P.run v i ∈ S)
    (z : Vec m A) (hz : ∀ i, z i ∈ S) :
    ∃ w : Vec n A, Steps R S (4 * P.cost Costs.total) (range w) ∧
      ∀ d, dot z (snd ∘ P.run (vary v d)) = dot w d := by
  induction P generalizing S with
  | input => exact ⟨z,.read (range_subset_iff.mpr hz),fun d => by simp [Program.run,Function.comp_def]⟩
  | @step m P op ih =>
    have hv' (i : Fin m) : P.run v i ∈ S := by
      simpa only [Program.run, Fin.snoc_castSucc] using hv i.castSucc
    obtain ⟨t,ht,he⟩ := gate op _ hv' (fun i => z i.castSucc) (fun i => hz _) _ (hz (Fin.last m))
    obtain ⟨w,hw,hw'⟩ := ih (S := S ∪ range t) (fun i => Or.inl (hv' i))
      t (fun i => Or.inr (mem_range_self i))
    refine ⟨w, (ht.chain hw).mono (by rw [Program.cost, Nat.mul_add, Nat.add_comm]), ?_⟩
    intro d
    rw [← hw', ← he (P.run (vary v d)) (vary_run P v d)]
    simp only [dot, Program.run, Function.comp_apply, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]

/-- Simultaneous derivatives of a single output in all input directions. -/
theorem gradient (P : Program R n m) (v : Vec n A) (o : Fin m) :
    ∃ w : Vec n A, Steps R (range v) (5 * P.cost Costs.total) (range w) ∧
      ∀ d, (P.run (vary v d) o).snd = dot w d := by
  let z : Vec m A := Pi.single o 1
  have h := ((Steps.run v P).join Steps.zero).join Steps.one
  obtain ⟨w,hw,hd⟩ := pullback P v
    (S := range v ∪ (range (P.run v) ∪ {0} ∪ {1}))
    (fun i => Or.inr (Or.inl (Or.inl (mem_range_self i)))) z (by
      intro i
      simp only [z,Pi.single_apply]
      split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr rfl)))
  refine ⟨w,(h.chain hw).mono (by omega),fun d => ?_⟩
  rw [← hd]
  simp [dot, z, Pi.single_apply, ite_mul]

end Reverse
end CDComplexity
