import CDComplexity.Walsh.Dual

/-!
# Separating the directions on a free rectangle

Use a basis of the space spanned by the destination directions
and extend it to the full space. Orthogonality puts the transformed
sources in the complementary coordinates of the dual basis.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Module Finset

variable {D V : Type} [Fintype D] [DecidableEq D]

theorem coordinate_subspace (p : Submodule Bit (Vec D)) :
    ∃ (S : Finset D) (C : Change D),
      (∀ x ∈ p, ∀ i ∉ S, C x i = 0) ∧ (∀ i ∈ S, C.symm (Pi.single i 1) ∈ p) := by
  classical
  obtain ⟨q,hq⟩ := p.exists_isCompl
  let J := Fin (finrank Bit p)
  let K := Fin (finrank Bit q)
  have hc : Fintype.card (J ⊕ K) = Fintype.card D := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      Submodule.finrank_add_eq_of_isCompl hq,finrank_pi]
  let e := Fintype.equivOfCardEq hc
  let b := p.prodEquivOfIsCompl q hq
  let d := (finBasis Bit p).equivFun.prodCongr (finBasis Bit q).equivFun
  let t := LinearEquiv.sumArrowLequivProdArrow J K Bit Bit
  let r := LinearEquiv.funCongrLeft Bit Bit e.symm
  let C : Change D := b.symm.trans (d.trans (t.symm.trans r))
  let S := univ.image (fun j : J => e (Sum.inl j))
  refine ⟨S,C,?_,?_⟩
  · intro x hx i hi
    have hb : b.symm x = (⟨x,hx⟩,0) := by
      apply b.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (add_zero x).symm
    obtain ⟨z,rfl⟩ := e.surjective i
    cases z with
    | inl j => exact (hi (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).elim
    | inr k =>
      change (t.symm (d (b.symm x))) (e.symm (e (Sum.inr k))) = _
      rw [Equiv.symm_apply_apply,hb]
      change (finBasis Bit q).equivFun 0 k = 0
      rw [map_zero];rfl
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    let y := t (r.symm (Pi.single (e (Sum.inl j)) 1))
    have hy : y.2 = 0 := by
      funext k
      change (Pi.single (e (Sum.inl j)) 1 : Vec D) (e (Sum.inr k)) = 0
      simp [e.injective.eq_iff]
    change b (d.symm y) ∈ p
    change ((finBasis Bit p).equivFun.symm y.1).val +
      ((finBasis Bit q).equivFun.symm y.2).val ∈ p
    rw [hy,map_zero,Submodule.coe_zero,add_zero]
    exact Subtype.property _

theorem separate (a : V → Vec D) (L T : Finset V)
    (h : ∀ v ∈ L, ∀ w ∈ T, a v ⬝ᵥ a w = 0) :
    ∃ (S : Finset D) (C : Change D),
      (∀ v ∈ L, ∀ i ∈ S, dual C (a v) i = 0) ∧
      (∀ w ∈ T, ∀ i ∉ S, C (a w) i = 0) := by
  let p := Submodule.span Bit (a '' (T : Set V))
  obtain ⟨S,C,hc,hp⟩ := coordinate_subspace p
  refine ⟨S,C,?_,fun w hw => hc _ (Submodule.subset_span ⟨w,hw,rfl⟩)⟩
  intro v hv i hi
  have hz : p ≤ normal (a v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact h v hv w hw
  have he : a v ⬝ᵥ C.symm (Pi.single i 1) = 0 := hz (hp i hi)
  rwa [←dual_dot,dotProduct_single,mul_one] at he

end CDComplexity.Walsh
