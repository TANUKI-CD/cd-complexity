import CDComplexity.Walsh.Wiring

/-!
# Products of independent transforms

A product grid is computed by applying one factor at a time along
all parallel lines. The number of calls per entry is additive over
the axes.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset
open scoped Kronecker

section Grid
variable {R X I : Type} [CommRing R] [Fintype I] [DecidableEq I]

def grid (M : I → Matrix X X R) : Matrix (I → X) (I → X) R :=
  of fun x y => ∏ i, M i (x i) (y i)

omit [DecidableEq I] in
theorem grid_apply (M : I → Matrix X X R) (x y : I → X) :
    grid M x y = ∏ i, M i (x i) (y i) := rfl

omit [DecidableEq I] in
theorem grid_one [DecidableEq X] :
    grid (fun _ : I => (1 : Matrix X X R)) = 1 := by
  ext x y
  simp [grid,Matrix.one_apply,Finset.prod_boole,funext_iff]

theorem grid_mul [Fintype X] (M L : I → Matrix X X R) :
    grid M * grid L = grid (fun i => M i * L i) := by
  ext x y
  simp only [grid_apply,Matrix.mul_apply,←Finset.prod_mul_distrib,Fintype.prod_sum]

omit [DecidableEq I] in
theorem grid_pull [DecidableEq X] (σ : I → X → X) :
    grid (fun i => pull R (σ i)) = pull R (fun x i => σ i (x i)) := by
  ext x y
  simp [grid,pull,Finset.prod_boole,funext_iff]

omit [DecidableEq I] in
theorem grid_scale (M : I → Matrix X X R) (u : I → R) :
    grid (fun i => u i • M i) = (∏ i, u i) • grid M := by
  ext x y; simp [grid,prod_mul_distrib]

variable [DecidableEq X]

def part (s : Finset I) (M : I → Matrix X X R) :=
  grid fun i => if i ∈ s then M i else 1

theorem part_entry (s : Finset I) (M : I → Matrix X X R) (x y : I → X) :
    part s M x y = if ∀ i, i ∉ s → x i = y i then ∏ i ∈ s, M i (x i) (y i) else 0 := by
  have h (i : I) : (if i ∈ s then M i else 1) (x i) (y i) =
      if i ∈ s then M i (x i) (y i) else if x i = y i then 1 else 0 := by
    split <;> simp [Matrix.one_apply]
  simp only [part,grid_apply,h]
  rw [prod_ite,prod_boole]
  simp only [mem_filter,mem_univ,true_and,
    filter_mem_eq_inter,univ_inter,mul_ite,mul_one,mul_zero]

theorem part_insert [Fintype X] (s : Finset I) (M : I → Matrix X X R) {i : I} (hi : i ∉ s) :
    part (insert i s) M = part {i} M * part s M := by
  rw [part,part,part,grid_mul]
  congr 1
  funext j
  by_cases hj : j=i <;> simp [hj,hi]

theorem part_single [Fintype X] (M : I → Matrix X X R) (i : I) :
    let e := Equiv.piSplitAt i (fun _ => X)
    part {i} M = pull R e * (M i ⊗ₖ (1 : Matrix ({j // j ≠ i} → X) ({j // j ≠ i} → X) R)) *
      (pull R e)ᵀ := by
  intro e
  ext x y
  rw [part_entry,mul_pull,pull_mul]
  simp [e,Matrix.one_apply,funext_iff,mul_ite]

end Grid

variable {R : Type} [CommRing R] {X Y : ℕ → Type}
  [∀ f, Fintype (X f)] [∀ f, DecidableEq (X f)]
  [∀ f, Fintype (Y f)] [∀ f, DecidableEq (Y f)] {c : ℕ}
  {M : ∀ f, Matrix (X f) (X f) R}

namespace Fast

omit [∀ f, DecidableEq (X f)] in
theorem rightVol (h : Fast (volume X) M c) (Y : ℕ → Type)
    [∀ f, Fintype (Y f)] [∀ f, DecidableEq (Y f)] :
    Fast (volume (fun f => X f × Y f))
      (fun f => M f ⊗ₖ (1 : Matrix (Y f) (Y f) R)) c := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun f => ((hk f).right (Y f)).mono (le_of_eq (by simp only [volume,Fintype.card_prod];ring))⟩

omit [∀ f, DecidableEq (X f)] in
theorem leftVol (h : Fast (volume X) M c) (Y : ℕ → Type)
    [∀ f, Fintype (Y f)] [∀ f, DecidableEq (Y f)] :
    Fast (volume (fun f => Y f × X f))
      (fun f => (1 : Matrix (Y f) (Y f) R) ⊗ₖ M f) c := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun f => ((hk f).left (Y f)).mono (le_of_eq (by simp only [volume,Fintype.card_prod];ring))⟩

omit [∀ f, DecidableEq (Y f)] in
theorem reindex (h : Fast (volume X) M c) (e : ∀ f, Y f ≃ X f) :
    Fast (volume Y) (fun f => pull R (e f) * M f * (pull R (e f))ᵀ) c := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun f => (((Run.pull _).mul (hk f)).mul (Run.push _ (e f).injective)).mono ?_⟩
  simp [volume,Fintype.card_congr (e f)]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem part (s : Finset I) (B : ∀ f, I → Matrix (X f) (X f) R)
    (h : ∀ i, Fast (volume X) (fun f => B f i) c) :
    Fast (volume (fun f => I → X f)) (fun f => Walsh.part s (B f)) (s.card*c) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Walsh.part,notMem_empty,ite_false,grid_one,card_empty,zero_mul]
    exact one _
  | @insert i s hi ih =>
    have ha := ((h i).rightVol (fun f => {j // j ≠ i} → X f)).reindex
      (Y := fun f => I → X f) (fun f => Equiv.piSplitAt i (fun _ => X f))
    rw [card_insert_of_notMem hi,Nat.succ_mul,add_comm]
    exact (ha.mul ih).congr fun f => by rw [part_insert s _ hi,part_single]

theorem grid (B : ∀ f, I → Matrix (X f) (X f) R)
    (h : ∀ i, Fast (volume X) (fun f => B f i) c) :
    Fast (volume (fun f => I → X f)) (fun f => Walsh.grid (B f)) (Fintype.card I*c) := by
  simpa only [Walsh.part,mem_univ,ite_true,card_univ] using part univ B h

end Fast
end CDComplexity.Walsh
