module

public import OctonionRank.RankTwenty.DiagonalSample

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {D₀ : s → F} {L : Submodule F (s → F)}


def orthRows (b : Factors F) (P : Space F) {s : LabelSet} (d : s → F) :=
  (weighted d).orthogonal (P.map (evaluate b s))

theorem mem_orthRows {f : s → F} :
    f ∈ orthRows b P D₀ ↔ ∀ u ∈ P, weighted D₀ f (evaluate b s u) = 0 := by
  rw [orthRows,LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h u hu
    rw [weighted_symm]
    exact h _ (Submodule.mem_map_of_mem hu)
  · rintro h _ ⟨u,hu,rfl⟩
    rw [weighted_symm]
    exact h u hu

theorem orthRows_dim (hn : ∀ i, D₀ i ≠ 0) (P : Space F) (b : Factors F) :
    finrank F (orthRows b P D₀) + projDim b P s = s.card := by
  have hh := (P.map (evaluate b s)).finrank_le
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
  rw [orthRows,LinearMap.BilinForm.finrank_orthogonal (weighted_nd hn),
    finrank_fintype_fun_eq_card,Fintype.card_coe,projDim]
  omega

theorem Law.weigh (h : Law a b c) (p u : Vec 8 F) (hs : supp c z ⊆ s) :
    weighted (weights c z s) (evaluate a s p) (evaluate b s u) = cyc p u z := by
  rw [← cyc_rot z, h.rot.rot.trim z p u s]
  exact fun _ hi => Or.inl (notMem_supp.mp fun h => hi (hs h))

theorem Law.weigh_diag (h : Law a b c) (p u : Vec 8 F) (hs : supp c z ⊆ s)
    {D₁ : s → F} (he : ∀ i, D₀ i * D₁ i = c i z) :
    weighted D₀ (diagonalMap D₁ (evaluate a s p)) (evaluate b s u) = cyc p u z := by
  rw [← h.weigh p u hs,weighted_apply,weighted_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonal_apply,← mul_assoc,he]
  rfl

def slopes (c : Factors F) (z v : Vec 8 F) (s : LabelSet) : s → F :=
  fun i => c i v / c i z

theorem slope_eq (hs : supp c z = s) (v : Vec 8 F) (i : s) :
    weights c z s i * slopes c z v s i = c i v :=
  mul_div_cancel₀ _ (mem_supp.mp (hs.ge i.property))

theorem slope_group (hw : Pencil W) (hc : used c W = s) (hz : z ∈ W)
    (hs : supp c z = s) (hv : v ∈ W) (hn : v ∉ Submodule.span F {z})
    (i j : s) (he : slopes c z v s j = slopes c z v s i) :
    (j : Labels) ∈ group c W i := by
  let t := slopes c z v s i
  let p := v - t • z
  have hp : p ∈ W := W.sub_mem hv (W.smul_mem _ hz)
  have hne : p ≠ 0 := fun h => hn (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp h).symm⟩)
  have hk (k : s) (h : slopes c z v s k = t) : c k p = 0 := by
    unfold p
    rw [map_sub,map_smul,smul_eq_mul,mul_comm,← h,sub_eq_zero]
    exact (slope_eq hs v k).symm
  exact mem_group.mpr ⟨hc.ge j.property,
    (ker_cut_root hw (hc.ge j.property) hp hne (hk j he)).trans
      (ker_cut_root hw (hc.ge i.property) hp hne (hk i rfl)).symm⟩


end
end OctonionRank.RankTwenty
