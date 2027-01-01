import CDComplexity.Address.Isolation

/-!
# Gate count for changes of letters

A dense map along one axis costs at most twice the alphabet size
per entry. We run the integer circuit on formal variables and substitute
arbitrary input wires over the requested coefficient ring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Set Walsh MvPolynomial Classical

variable {U X T : Type} [Fintype U] [Fintype X] [Fintype T] [DecidableEq U] [DecidableEq X]
  {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {S : Set A}

theorem part_run (M : U → Matrix X X ℤ) (s : Finset U) :
    Run (Walsh.part s M) (s.card * (Fintype.card X*2) * Fintype.card (U → X)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Walsh.part,Finset.notMem_empty,ite_false,grid_one,Finset.card_empty,zero_mul]
    exact Run.one
  | @insert i s hi ih =>
    rw [part_insert s _ hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_mul,add_comm]
    refine Run.mul ?_ ih
    rw [part_single]
    let e := Equiv.piSplitAt i (fun _ : U => X)
    exact (((Run.pull e).mul ((Run.dense (M i)).right ({j // j ≠ i} → X))).mul
      (Run.push e e.injective)).mono (by rw [Fintype.card_congr e,Fintype.card_prod];ring_nf;exact le_rfl)

theorem grid_run (M : U → Matrix X X ℤ) :
    Run (grid M) (Fintype.card U * (Fintype.card X*2) * Fintype.card (U → X)) := by
  simpa only [Walsh.part,Finset.mem_univ,ite_true,Finset.card_univ] using part_run M Finset.univ

omit [DecidableEq X] in
theorem integer_steps {c : ℕ} {M : Matrix X X ℤ} (h : Run M c) (v : X → A) :
    Steps R (range v) c (range (fun i => ∑ j, (M i j:A) * v j)) := by
  let y : X → MvPolynomial X ℤ := MvPolynomial.X
  let f := eval₂Hom (Int.castRingHom A) v
  have ht := (h _ y).changeRing (R' := R) f (fun a => ⟨a,by simp [f]⟩)
  have e : f ∘ y = v := by funext i;simp [f,y]
  rw [←range_comp,←range_comp,e] at ht
  apply ht.outputs
  rintro _ ⟨i,rfl⟩
  have hl (j) : f (y j) = v j := congrFun e j
  exact ⟨i,by simp [Function.comp,act,Algebra.smul_def,hl]⟩

def pass (M : Matrix X X ℤ) (e : T → X) (v : T → A) (i : X) :=
  ∑ j, (M i (e j):A) * v j

omit [DecidableEq X] in
theorem pass_steps {c : ℕ} {M : Matrix X X ℤ} (h : Run M c) (e : T → X)
    (he : Function.Injective e) (v : T → A) (hv : ∀ t, v t ∈ S) :
    Steps R S c (range (pass M e v)) := by
  let y := Function.extend e v (fun _ => 0)
  have heq : pass M e v = fun i => ∑ j, (M i j:A) * y j := by
    funext i
    refine Fintype.sum_of_injective e he _ _ (fun j hj => ?_) (fun j => ?_)
    · simp [y,Function.extend_apply' _ _ _ hj]
    · simp [y,he.extend_apply]
  rw [heq,← Nat.zero_add c]
  refine (Steps.zero (R := R) (S := S)).chain ((integer_steps h y).weaken ?_)
  rintro _ ⟨j,rfl⟩
  by_cases hj : ∃ t, e t = j
  · obtain ⟨t,rfl⟩ := hj
    exact Or.inl (by rw [show y (e t) = v t from he.extend_apply _ _ _];exact hv _)
  · exact Or.inr (Function.extend_apply' _ _ _ hj)

theorem face_injective {C D K : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
    (p : C ↪ (D → K)) : Function.Injective (face p) := by
  intro j i h
  by_contra hn
  have h₁ := isolate p (p j.1) j.1 j i
  have h₂ := isolate p (p j.1) j.1 j j
  rw [←h] at h₁
  rw [h₂] at h₁
  simp [hn] at h₁

end CDComplexity.Address
