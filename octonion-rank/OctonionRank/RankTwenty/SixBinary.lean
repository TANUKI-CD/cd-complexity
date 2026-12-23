module

public import OctonionRank.RankTwenty.SixRegularCover

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {t p q : Vec 8 F}

/-- Products from a plane in the first cut, in a chosen basis. -/
def binaryProducts (a c : Factors F) (Z : Space F) (G : LabelSet) (t w : Vec 8 F) :
    (Z × Z) →ₗ[F] (G → F) where
  toFun m k := a k t * c k m.1 + a k w * c k m.2
  map_add' m n := by
    funext k
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add,Pi.add_apply]
    ring
  map_smul' p m := by
    funext k
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,map_smul,
      Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem binaryProducts_apply (m : Z × Z) (k : G) :
    binaryProducts a c Z G t w m k = a k t * c k m.1 + a k w * c k m.2 := rfl

theorem Law.trimA (h : Law a b c) (hw : supp a w ⊆ G) (u v : Vec 8 F) :
    ∑ i : G, b i u * (a i w * c i v) = cyc w u v := by
  rw [h.trim w u v G (fun _ hn =>
    Or.inl (notMem_supp.mp (fun hm => hn (hw hm)))),weighted_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [evaluate_apply,evaluate_apply]
  unfold weights
  ring

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


omit [Infinite F] in
theorem binary_bound (ht : t ∈ W) (hw : w ∈ W) (hs : supp a t ⊆ G) (hs' : supp a w ⊆ G) :
    projDim b (tangent x) G + finrank F (binaryProducts a c Z G t w).range ≤ G.card := by
  rw [← Fintype.card_coe]
  apply weighted_bound (w := fun _ : G => (1 : F)) (fun _ => one_ne_zero)
  rintro _ ⟨u,hu,rfl⟩ _ ⟨m,rfl⟩
  simp only [weighted_apply,one_mul,evaluate_apply,binaryProducts_apply,mul_add,Finset.sum_add_distrib]
  rw [h.six.law.trimA hs,h.six.law.trimA hs',
    pair_vanish h.flag.first (h.flag.left ht) (h.right m.1.property) hu,
    pair_vanish h.flag.first (h.flag.left hw) (h.right m.2.property) hu,zero_add]

theorem binary_dim_bound (hi : i ∈ used a W)
    (ht : t ∈ W) (hw : w ∈ W) (he : a i t = 0) (hf : a i w = 0) :
    (group a W i).card ≤ 2 + finrank F (binaryProducts a c Z (s \ group a W i) t w).ker := by
  let G := s \ group a W i
  have hg : G.card + (group a W i).card = 13 := by
    have := Finset.card_sdiff_add_card_eq_card ((group_sub a W i).trans h.active.le)
    have := h.thirteen
    unfold G
    omega
  have hl : 5 ≤ projDim b (tangent x) G := by
    have hm := projDim_add b (tangent x) G
    rw [tangent_dim h.flag.first.1] at hm
    have := Submodule.finrank_mono
      (show tangent x ⊓ (evaluate b G).ker ≤ (evaluate b G).ker from inf_le_right)
    have := localRank_add8 b G
    have h₁ : 6 ≤ localRank b G := (h.B_after_group hi).1
    omega
  have hs {p : Vec 8 F} (hp : p ∈ W) (he : a i p = 0) : supp a p ⊆ G :=
    fun _ h' => Finset.mem_sdiff.mpr ⟨h.active.le (supp_subset hp h'),fun hk =>
      mem_supp.mp h' (group_kill hp he hk)⟩
  have := h.binary_bound ht hw (hs ht he) (hs hw hf)
  have hb := (binaryProducts a c Z G t w).finrank_range_add_finrank_ker
  rw [finrank_prod,h.pair.dimZ] at hb
  change (group a W i).card ≤ 2 + finrank F (binaryProducts a c Z G t w).ker
  omega

theorem binary_dim (hi : i ∈ used a W) (hd : (group a W i).card = 4)
    (ht : t ∈ W) (hw : w ∈ W) (he : a i t = 0) (hf : a i w = 0) :
    2 ≤ finrank F (binaryProducts a c Z (s \ group a W i) t w).ker := by
  have := h.binary_dim_bound hi ht hw he hf
  omega

theorem binary_find (hi : i ∈ used a W) (hd : (group a W i).card = 4)
    (ht : t ∈ W) (hw : w ∈ W) (hn : w ≠ 0) (he : a i t = 0) (hf : a i w = 0) :
    ∃ p ∈ Z, p ≠ 0 ∧ ∃ q ∈ Z, ∀ k ∈ s, a k t * c k p + a k w * c k q = 0 := by
  let G := s \ group a W i
  let K := (binaryProducts a c Z G t w).ker
  have hd' : 2 ≤ finrank F K := h.binary_dim hi hd ht hw he hf
  have hex : ∃ m ∈ K, (m.1 : Vec 8 F) ≠ 0 := by
    by_contra! hh
    let e : Z × Z →ₗ[F] Vec 8 F := Z.subtype.comp (LinearMap.snd F Z Z)
    have hz : K ⊓ e.ker = ⊥ := by
      apply bot_unique
      intro m hm
      exact (Submodule.mem_bot F).mpr (Prod.ext (Subtype.ext (hh _ hm.1))
        (Subtype.ext (mem_ker.mp hm.2)))
    have hl : K.map e ≤ shortened c Z s (s \ supp a w) := by
      rintro _ ⟨m,hm,rfl⟩
      apply mem_short.mpr
      refine ⟨m.2.property,?_⟩
      intro k hk hn'
      have hk' : k ∈ supp a w := by
        by_contra hn
        exact hn' (Finset.mem_sdiff.mpr ⟨hk,hn⟩)
      have hg : k ∈ G := Finset.mem_sdiff.mpr ⟨hk,fun hh =>
        mem_supp.mp hk' (group_kill hw hf hh)⟩
      have he' := congrFun (mem_ker.mp hm) ⟨k,hg⟩
      rw [binaryProducts_apply,hh m hm,map_zero,mul_zero,zero_add,Pi.zero_apply] at he'
      exact (mul_eq_zero.mp he').resolve_left (mem_supp.mp hk')
    have hm := dim_map_inf e K
    rw [hz,finrank_bot,add_zero] at hm
    have ha : projDim a W (s \ supp a w) ≤ 2 := by
      have := projDim_add a W (s \ supp a w)
      have hk : w ∈ W ⊓ (evaluate a (s \ supp a w)).ker :=
        ⟨hw,mem_evaluate_ker.mpr fun _ hi => notMem_supp.mp (Finset.mem_sdiff.mp hi).2⟩
      have := dim_pos_mem hk hn
      have := h.flag.dim
      omega
    have := (Submodule.finrank_mono hl).trans (h.pair.line ha)
    omega
  obtain ⟨m,hm,hp⟩ := hex
  refine ⟨_,m.1.property,hp,_,m.2.property,fun k hk => ?_⟩
  by_cases hki : k ∈ group a W i
  · rw [group_kill ht he hki,group_kill hw hf hki,zero_mul,zero_mul,zero_add]
  exact congrFun (mem_ker.mp hm) ⟨k,Finset.mem_sdiff.mpr ⟨hk,hki⟩⟩


end SixCut

end
end OctonionRank.RankTwenty
