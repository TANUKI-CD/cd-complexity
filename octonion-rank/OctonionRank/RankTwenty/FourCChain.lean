module

public import OctonionRank.RankTwenty.ChainFour

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

structure ChainC (c : Factors F) (Q : Space F) {s : LabelSet} (d : s → F)
    (p q u v : Vec 8 F) : Prop where
  first : p ∈ Q
  second : q ∈ Q
  third : u ∈ Q
  last : v ∈ Q
  step₀ : ∀ i : s, c i q = d i * c i p
  step₁ : ∀ i : s, c i u = d i * c i q
  step₂ : ∀ i : s, c i v = d i * c i u
  span : ∀ Y : Space F, p ∈ Y → q ∈ Y → u ∈ Y → v ∈ Y → Q ≤ Y

theorem diagonal_inj (h : ∀ i, δ i ≠ 0) : Function.Injective (diagonalMap δ) := by
  intro f g he
  funext i
  exact mul_left_cancel₀ (h i) (congrFun he i)

theorem map_reflect (h : (evaluate c s).ker = ⊥)
    (hm : P.map (evaluate c s) ≤ Y.map (evaluate c s)) : P ≤ Y := by
  intro v hv
  obtain ⟨w,hw,he⟩ := hm (Submodule.mem_map_of_mem hv)
  rwa [← ker_eq_bot.mp h he]

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem no_stable {L : Submodule F (s → F)} (hs : s.card = 14)
    (hl : L ≤ (nextKernel x).map (evaluate c s)) (hn : L ≠ ⊥)
    (he : Function.Injective δ) (ht : L ≤ L.comap (diagonalMap δ)) : 6 ≤ finrank F L := by
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨v,hv,rfl⟩ := hl hf
  have hv' : v ≠ 0 := fun h => hf' (by rw [h,map_zero])
  have h₁ := h.four.C_seven hv hv'
  have h₂ := Finset.card_union_add_card_inter (supp c v) s
  have h₃ := Finset.card_le_card (Finset.union_subset (h.four.C_supp hv) h.sub)
  have := h.four.card
  refine le_trans (show 6 ≤ (supp c v ∩ s).card from by omega)
    (diagonal_bound (D₀ := δ) (fun _ h => ht h) Finset.inter_subset_right ?_)
  intro k hk
  exact ⟨_,hf,mem_supp.mp (Finset.mem_inter.mp hk).1,fun _ _ h h' => (h (he h')).elim⟩

theorem C_chain (hs : s.card = 14) (e : FullPencil a c W (nextKernel x) δ ε) :
    ∃ p q u v, ChainC c (nextKernel x) (fun i => ε i / δ i) p q u v := by
  let D := fun i => ε i / δ i
  let T := diagonalMap D
  let U := (scaleRows (restricted a W s) δ).range
  let R := (nextKernel x).map (evaluate c s)
  have hd : finrank F U = 3 := by
    unfold U
    rw [← lanes_rank]
    exact h.C_full hs e.first (fun h => e.live (Classical.choice
      (Finset.card_pos.mp (by omega : 0 < s.card) |>.to_subtype)) (congrFun h _))
  have hl : U ≤ R := matching_iff.mp e.first
  have hm : U.map T ≤ R := by
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    have he : T (scaleRows (restricted a W s) δ w) = scaleRows (restricted a W s) ε w := by
      funext i
      rw [show T = diagonalMap D from rfl,diagonal_apply,scaleRows_apply,scaleRows_apply,
        ← mul_assoc,show D i = ε i / δ i from rfl,div_mul_cancel₀ _ (e.live _)]
    rw [he]
    exact mem_matching.mp e.second _
  have hr : finrank F R = 4 := h.Cdim
  obtain ⟨f,hf,hn,h₁,h₂⟩ := chain_start hd hr hl hm
    (diagonal_inj fun i => div_ne_zero (e.live' i) (e.live i))
  have hno (L : Submodule F (s → F)) (he : L ≤ U) (h₀ : f ∈ L) (ht : L ≤ L.comap T) :
      False := by
    have := (h.no_stable hs (he.trans hl)
      (fun he => hn ((Submodule.mem_bot F).mp (he.le h₀))) e.separate ht).trans
        (Submodule.finrank_mono he)
    omega
  obtain ⟨p,hp,hp'⟩ := hl hf
  obtain ⟨q,hq,hq'⟩ := hl h₁
  obtain ⟨u,hu,hu'⟩ := hl h₂
  obtain ⟨v,hv,hv'⟩ := hm (Submodule.mem_map_of_mem h₂)
  refine ⟨p,q,u,v,hp,hq,hu,hv,?_,?_,?_,?_⟩
  · intro i
    exact congrFun (hq'.trans (congrArg T hp'.symm)) i
  · intro i
    exact congrFun (hu'.trans (congrArg T hq'.symm)) i
  · intro i
    exact congrFun (hv'.trans (congrArg T hu'.symm)) i
  intro Y a₁ a₂ a₃ a₄
  apply map_reflect h.Cker
  exact chain_end hr hl hm hf hn h₁ h₂ hno _
    ⟨p,a₁,hp'⟩ ⟨q,a₂,hq'⟩ ⟨u,a₃,hu'⟩ ⟨v,a₄,hv'⟩

end FourCut

end
end OctonionRank.RankTwenty
