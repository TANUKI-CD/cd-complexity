import CDComplexity.Local.Table
import CDComplexity.Local.Atom

/-!
# The local application bound, Lemma 6.1

The repeated data can have any finite index set of the required
cardinality. In particular the same copy coordinates can be used for
different groupings of the monomial indices.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open Set Classical
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {H I J C B D T : Type} [Fintype H] [Fintype I] [Fintype J]
  [Fintype C] [Fintype B] [Fintype D] [Fintype T]
  {S : Set A} {p r W n : ℕ} {M : Family H I J}

def applyFamily (M : Family H I J) (c : H → A) (x : I → A) (j : J) : A :=
  ∑ h, c h * ∑ i, flag A (M h i j) * x i

def parallel (M : Family H I J) (c : H → A) (x : T → I → A) (t : T) : J → A :=
  applyFamily M c (x t)

omit [Fintype J] in
theorem sum_evaluate (F : B → Term R A C H I J)
    (he : ∀ (h : H) (s t : C) (i : I) (j : J),
      (∑ b, (F b).value h (s,i) (t,j)) = flag A (s=t ∧ M h i j))
    (c : H → A) (x : C × I → A) (t : C) (j : J) :
    (∑ b, (F b).evaluate c x (t,j)) = applyFamily M c (fun i => x (t,i)) j := by
  simp only [Term.evaluate_eq,applyFamily]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single t]
  · simp [he]
  · intro s hs; simp [he,hs]

def budget (p r H D : ℕ) := 4^p * (2^(p*r) * (H*2) + (2*rate p r + 2)*D)

theorem from_terms (F : B → Term R A C H I J) (hC : Fintype.card C = 2^(p*r))
    (hB : Fintype.card B ≤ 4^p) (hj : Fintype.card J ≤ W)
    (hf : ∀ b, (F b).Ok (rate p r) W)
    (he : ∀ (h : H) (s t : C) (i : I) (j : J),
      (∑ b, (F b).value h (s,i) (t,j)) = flag A (s=t ∧ M h i j))
    (c : H → A) (hc : ∀ h, Steps R S 0 {c h})
    (x : D → C × I → A) (hx : ∀ d i, x d i ∈ S) :
    Steps R S (budget p r (Fintype.card H) (Fintype.card D*Fintype.card C*W))
      (range (fun y : D × C × J => applyFamily M c (fun i => x y.1 (y.2.1,i)) y.2.2)) := by
  let f (b : B) := ⋃ d, range ((F b).evaluate c (x d))
  have h := Steps.gather f (fun b => (hf b).evaluate_steps c hc x hx)
  have g : Steps R (⋃ b, f b) (Fintype.card (D × C × J)*Fintype.card B)
      (range (fun y : D × C × J => applyFamily M c (fun i => x y.1 (y.2.1,i)) y.2.2)) := by
    refine Steps.tabulate _ fun y => ?_
    rw [← sum_evaluate F he]
    exact .sum _ (fun b => mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨y.1,mem_range_self y.2⟩⟩)
  refine (h.thenDo g).mono ?_
  rw [Fintype.card_prod,Fintype.card_prod,budget,← hC]
  have h' := Nat.mul_le_mul (Nat.mul_le_mul_left (Fintype.card D)
    (Nat.mul_le_mul_left (Fintype.card C) hj)) hB
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hB) h')
  exact le_of_eq (by ring)

theorem Fast.run (hm : Fast.{u} r p W M) (h2 : IsUnit (2:R))
    (ht : 2^(p*r) ∣ Fintype.card T) (c : H → A) (hc : ∀ h, Steps R S 0 {c h})
    (x : T → I → A) (hx : ∀ t i, x t i ∈ S) :
    Steps R S (budget p r (Fintype.card H) (Fintype.card T*W))
      (values (parallel M c x)) := by
  obtain ⟨C,B,iC,iB,F,hC,hB,hf,he⟩ := hm.split R A h2
  obtain ⟨d,hd⟩ := ht
  have hu : Fintype.card T = Fintype.card (Fin d)*Fintype.card C := by
    rw [Fintype.card_fin,hC,hd,mul_comm]
  let e := Fintype.equivOfCardEq (hu.trans (Fintype.card_prod _ _).symm)
  let y (b : Fin d) (i : C × I) := x (e.symm (b,i.1)) i.2
  rw [hu]
  refine (from_terms F hC hB hm.output hf he c hc y (fun _ _ => hx _ _)).outputs ?_
  rintro _ ⟨⟨t,j⟩,rfl⟩
  exact ⟨((e t).1,(e t).2,j),by simp [parallel,y,Function.uncurry]⟩

theorem budget_mono {p' H H' D D' : ℕ} (hp : p ≤ p') (hh : H ≤ H') (hd : D ≤ D') :
    budget p r H D ≤ budget p' r H' D' := by
  unfold budget rate
  gcongr

end CDComplexity.Local
