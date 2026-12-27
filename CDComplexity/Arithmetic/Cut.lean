import CDComplexity.Arithmetic.Readout
import CDComplexity.Arithmetic.Transforms
import CDComplexity.Cut

/-! # The circuit recurrence in Section 5 -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
universe u
variable {R : Type u} [CommRing R] {L m n c d : ℕ}

def CubeSteps (R : Type u) [CommRing R] (L m c : ℕ) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (S : Set A)
    (w : Weights A L) (f h : Data A L (Index m)),
    (∀ i, w i ∈ S) → (∀ i, f i ∈ S) → (∀ i, h i ∈ S) → Steps R S c {cube w f h}

def OmegaSteps (R : Type u) [CommRing R] (n c : ℕ) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (S : Set A)
    (z : Node n → A) (x y : Coordinates A n),
    (∀ i, z i ∈ S) → (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → Steps R S c {omegaForm z x y}

theorem OmegaSteps.arith (h : OmegaSteps R n c) : omegaArith R n ≤ 5*c := by
  apply omega_of_form
  intro x y z
  exact h _ _ z x y (fun i => Or.inr (mem_range_self i))
    (fun i => Or.inl (Or.inl (mem_range_self i))) (fun i => Or.inl (Or.inr (mem_range_self i)))

theorem omega_direct (R : Type u) [CommRing R] (n : ℕ) :
    OmegaSteps R n (2^n*(n*4+1)) := by
  intro A _ _ S z x y hz hx hy
  rw [omega_paths, ← show Fintype.card (Index n) = 2^n by simp [Index]]
  apply Steps.sumOf
  intro p
  rw (occs := .pos [1]) [← Fintype.card_fin n]
  apply Steps.sumOf (c := 3)
  intro i
  have h := (Steps.use (hz (pathNode p i))).scale (bitSign R (p i))
  simp only [bitSign, apply_ite (algebraMap R A), map_neg, map_one] at h
  exact (h.times (.use (hx p))).times (.use (hy _))

theorem cube_direct (R : Type u) [CommRing R] (L m : ℕ) :
    CubeSteps R L m (2^L*(L*(2^m*2+2)+1)) := by
  intro A _ _ S w f h hw hf hh
  rw [cube, ← show Fintype.card (Index L) = 2^L by simp [Index]]
  apply Steps.sumOf
  intro x
  rw (occs := .pos [1]) [← Fintype.card_fin L]
  apply Steps.sumOf (c := 2^m*2+1)
  intro i
  have hg := (Steps.use (R := R) (hw (x,i))).times
    (Steps.sumOf (fun s : Index m => f (x,s) * h (toggle x i,s))
      (fun s => Steps.mul (hf (x,s)) (hh _)))
  simpa [Index] using hg

/-- Form one negative copy per node of the upper tree. -/
theorem Steps.weights {A : Type*} [CommRing A] [Algebra R A] {S : Set A}
    (z : Node (m+L) → A) (hz : ∀ i, z i ∈ S) :
    Steps R S (2^L*1) (range (cubeWeight L m z)) := by
  refine (Steps.onNodes (fun p => -z (raiseNode m p)) (fun p => Steps.neg (hz _))).out ?_
  rintro _ ⟨⟨x,i⟩,rfl⟩
  obtain ⟨q,hq⟩ := (gray L).surjective x
  change encode false q = x at hq
  subst x
  rw [cubeWeight_apply,bitSign]
  split
  · rw [neg_one_mul]
    exact Or.inr (mem_range_self _)
  · rw [one_mul]
    exact Or.inl (hz _)

/-- One cut with the cost of sign changes, all recursively computed
subtrees, and the final additions included. -/
theorem arith_cut (hc : CubeSteps R L m c) (ho : OmegaSteps R m d) :
    OmegaSteps R (m+L) (c + 2^L*d + 2*2^L + 1) := by
  intro A _ _ S z x y hz hx hy
  have ht := (Steps.weights (R := R) z hz).chain
    (hc A _ (cubeWeight L m z) (cubeData L m x) (cubeData L m y)
      (fun p => Or.inr (mem_range_self p)) (fun p => Or.inl (hx _)) (fun p => Or.inl (hy _)))
  have hb := Steps.sumOf (fun q : Index L =>
    omegaForm (subWeights q m z) (subData q m x) (subData q m y))
    (fun q => ho A S _ _ _ (fun p => hz _) (fun p => hx _) (fun p => hy _))
  rw [show Fintype.card (Index L) = 2^L by simp [Index]] at hb
  rw [cut]
  exact (ht.plus hb).mono (by rw [Nat.mul_succ (2^L) d]; omega)

end CDComplexity
