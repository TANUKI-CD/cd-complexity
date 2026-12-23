module

public import OctonionRank.RankTwenty.PencilGroups

@[expose] public section

/-! Diagonal pairings on a finite set of labels, and the two notions
of image obtained by deleting all labels outside a block. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F ι : Type*} [Field F] [Fintype ι]

def weighted (w : ι → F) : LinearMap.BilinForm F (ι → F) :=
  LinearMap.mk₂ F (fun x y => ∑ i, w i * x i * y i)
    (by intros; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; ring)

theorem weighted_apply (w x y : ι → F) : weighted w x y = ∑ i, w i * x i * y i := rfl

theorem weighted_symm (w : ι → F) (x y : ι → F) : weighted w x y = weighted w y x := by
  apply Finset.sum_congr rfl
  intro i _
  exact mul_right_comm _ _ _

theorem weighted_nd {w : ι → F} (hw : ∀ i, w i ≠ 0) : (weighted w).Nondegenerate := by
  classical
  have h (x : ι → F) (hx : ∀ y, weighted w x y = 0) : x = 0 := by
    funext i
    have he := hx (Pi.single i 1)
    simp [weighted_apply,Pi.single_apply] at he
    exact (he.resolve_left (hw i))
  exact ⟨h,fun y hy => h y fun x => (weighted_symm _ _ _).trans (hy x)⟩

theorem weighted_bound {w : ι → F} (hw : ∀ i, w i ≠ 0)
    {U V : Submodule F (ι → F)} (h : ∀ x ∈ U, ∀ y ∈ V, weighted w x y = 0) :
    finrank F U + finrank F V ≤ Fintype.card ι := by
  have hle : V ≤ (weighted w).orthogonal U := by
    intro y hy
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => h x hx y hy
  have hb := Submodule.finrank_mono hle
  rw [LinearMap.BilinForm.finrank_orthogonal (weighted_nd hw),finrank_fintype_fun_eq_card] at hb
  have hd := U.finrank_le
  rw [finrank_fintype_fun_eq_card] at hd
  omega

variable {a b c : Factors F} {W P : Space F} {s G H : LabelSet} {x y z : Vec 8 F}

def weights (a : Factors F) (x : Vec 8 F) (s : LabelSet) : s → F := fun i => a i x

theorem weighted_eval (a b c : Factors F) (x y z : Vec 8 F) (G : LabelSet) :
    weighted (weights a x G) (evaluate b G y) (evaluate c G z) =
      ∑ i ∈ G, a i x * b i y * c i z :=
  Finset.sum_coe_sort G (fun i => a i x * b i y * c i z)

theorem Law.trim (h : Law a b c) (x y z : Vec 8 F) (G : LabelSet)
    (hz : ∀ i, i ∉ G → a i x = 0 ∨ b i y = 0 ∨ c i z = 0) :
    cyc x y z = weighted (weights a x G) (evaluate b G y) (evaluate c G z) := by
  rw [h x y z,weighted_eval]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rcases hz _ hi with ha|hb|hc
  · rw [ha,zero_mul,zero_mul]
  · rw [hb,mul_zero,zero_mul]
  · rw [hc,mul_zero]

theorem Law.on_support (h : Law a b c) (x y z : Vec 8 F) :
    cyc x y z = weighted (weights a x (supp a x))
      (evaluate b (supp a x) y) (evaluate c (supp a x) z) :=
  h.trim x y z _ (fun _ hi => Or.inl (notMem_supp.mp hi))

def blockImage (b : Factors F) (s G : LabelSet) :=
  (evaluate b (s \ G)).ker.map (evaluate b G)

def projDim (b : Factors F) (W : Space F) (s : LabelSet) :=
  finrank F (W.map (evaluate b s))

theorem projDim_mono (b : Factors F) (h : W ≤ P) (s : LabelSet) :
    projDim b W s ≤ projDim b P s := dim_map_mono _ h

theorem projDim_rank (b : Factors F) (W : Space F) (s : LabelSet) :
    projDim b W s ≤ localRank b s := restrict_rank_le _ _ _

theorem projDim_add (b : Factors F) (W : Space F) (s : LabelSet) :
    projDim b W s + finrank F ↥(W ⊓ (evaluate b s).ker) = finrank F W := dim_map_inf _ _

theorem projDim_sub (b : Factors F) (W : Space F) (h : G ⊆ s) :
    projDim b W G ≤ projDim b W s := by
  have hh := Submodule.finrank_mono (inf_le_inf (le_refl W) (ker_mono b h))
  have := projDim_add b W G
  have := projDim_add b W s
  omega

theorem projDim_zero : projDim b W s = 0 ↔ ∀ v ∈ W, ∀ i ∈ s, b i v = 0 := by
  rw [projDim,Submodule.finrank_eq_zero]
  constructor
  · intro h v hv
    apply evaluate_zero.mp
    exact h.le (Submodule.mem_map_of_mem hv)
  · intro h
    apply bot_unique
    rintro _ ⟨v,hv,rfl⟩
    exact evaluate_zero.mpr (h v hv)

theorem projDim_pos : 0 < projDim b W s ↔ ∃ i ∈ s, i ∈ used b W := by
  rw [Nat.pos_iff_ne_zero,ne_eq,projDim_zero]
  push Not
  constructor
  · rintro ⟨v,hv,i,hi,he⟩
    exact ⟨i,hi,mem_used.mpr ⟨v,hv,he⟩⟩
  · rintro ⟨i,hi,hu⟩
    obtain ⟨v,hv,he⟩ := mem_used.mp hu
    exact ⟨v,hv,i,hi,he⟩

theorem block_dim (b : Factors F) (hg : G ⊆ s) :
    finrank F (blockImage b s G) + localRank b (s \ G) = localRank b s := by
  have he := dim_map_inf (evaluate b G) (evaluate b (s \ G)).ker
  rw [← ker_union,Finset.sdiff_union_of_subset hg] at he
  have := localRank_add8 b s
  have := localRank_add8 b (s \ G)
  unfold blockImage
  omega

theorem Law.ortho_group (h : Law a b c) (hw : Pencil W) (hx : x ∈ W)
    (hy : y ∈ fanN W) (hz : z ∈ fanP W)
    (hs : y ∈ (evaluate b (used a W \ G)).ker ∨ z ∈ (evaluate c (used a W \ G)).ker) :
    weighted (weights a x G) (evaluate b G y) (evaluate c G z) = 0 := by
  rw [← h.trim x y z G _]
  · exact hw.vanish hx hy hz
  · intro i hi
    by_cases he : i ∈ used a W
    · right
      have hh := Finset.mem_sdiff.mpr ⟨he,hi⟩
      exact hs.imp (fun h => mem_evaluate_ker.mp h i hh) (fun h => mem_evaluate_ker.mp h i hh)
    exact Or.inl (notMem_used.mp he _ hx)

theorem Law.group_bound (h : Law a b c) [Infinite F] (hw : Pencil W) (hg : G ∈ groups a W) :
    finrank F (blockImage b (used a W) G) + projDim c (fanP W) G ≤ G.card ∧
    projDim b (fanN W) G + finrank F (blockImage c (used a W) G) ≤ G.card := by
  obtain ⟨x,hx,_,he⟩ := h.generic hw.ne
  have hl : ∀ i, weights a x G i ≠ 0 := fun i =>
    mem_supp.mp (he.ge (groups_sub hg i.property))
  obtain ⟨hb,hc⟩ := h.group_fans hw hg
  unfold projDim
  rw [← Fintype.card_coe G]
  constructor
  · apply weighted_bound hl
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    exact h.ortho_group hw hx (hb hy) hz (Or.inl hy)
  · apply weighted_bound hl
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    exact h.ortho_group hw hx hy (hc hz) (Or.inr hz)

end
end OctonionRank.RankTwenty
