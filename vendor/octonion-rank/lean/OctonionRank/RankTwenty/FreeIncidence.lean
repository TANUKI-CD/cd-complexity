module

public import OctonionRank.RankTwenty.PairedGeometry

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


namespace FreePlane
variable [IsAlgClosed F] (h : FreePlane a b c x z y I i)
include h


local notation "J" => I.erase i
local notation "W₀" => cutRow a (prevKernel x) i

theorem zero_at (hj : j ∈ flat a I y) (he : j ≠ i) : c j z = 0 := by
  obtain ⟨δ,m⟩ := h.plane
  obtain ⟨ε,hd,hn⟩ := exists_nonzero_of_dim (Nat.zero_lt_one.trans_le h.match_counts.2.ge)
  obtain ⟨u,hu,hf⟩ := fit_exists hd h.baseY
  have hn' := fit_nonzero h.baseY h.pointY.1 hf (h.flag.dim.le.trans (h.C_full h.size hd hn).ge)
  have hz : u ∈ Submodule.span F {z} := by
    by_contra hh
    have heq := (h.plane_alt m h.thirteen hu hf hh).2
    rw [h.no_omitted h.size] at heq
    exact h.pointY.1 ((Submodule.mem_bot F).mp (heq.ge (Submodule.mem_span_singleton_self _)))
  obtain ⟨hj',he'⟩ := mem_flat.mp hj
  have hk : u ∈ (c j).ker := mem_ker.mpr (by
    rw [fits_iff.mp hf j (Finset.mem_erase.mpr ⟨he,hj'⟩),he',mul_zero])
  exact span_nonzero_mem (Submodule.mem_span_singleton.mp hz).choose_spec.symm hn' hk

theorem paired_meet (e : Paired a c x I G) : (G ∩ flat a I y).card ≤ 1 := by
  by_contra! hn
  have hl := h.four.paired_close e h.baseY.1 hn
  apply h.free.2 _ e
  apply h.four.paired_mark e h.mark h.free.1
  apply mem_evaluate_ker.mpr
  intro j hj
  exact h.zero_at (hl hj) (fun he => h.free.2 _ e (he ▸ hj))

variable (g : FreePlane a b c x v w I j) (hne : i ≠ j)
include g hne


theorem common_c : ((flat a I y ∩ flat a I w) \ {i,j}).card ≤ 4 := by
  let H := (flat a I y ∩ flat a I w) \ {i,j}
  have hl : H ⊆ flat c I z ∩ flat c I v := by
    intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk'
    exact Finset.mem_inter.mpr ⟨mem_flat.mpr ⟨flat_sub h₁,h.zero_at h₁ hk'.1⟩,
      mem_flat.mpr ⟨flat_sub h₂,g.zero_at h₂ hk'.2⟩⟩
  exact h.four.C_line (hl.trans (Finset.inter_subset_left.trans flat_sub))
    (two_flat_rank h.mark.mem h.mark.ne g.mark.mem
      (h.four.mark_apart h.free.1 g.free.1 hne h.mark g.mark) (next_dim h.flag.first) hl)

theorem apart : w ∉ Submodule.span F {y} := by
  intro hm
  have hl : flat a I y ⊆ flat a I w := by
    intro k hk
    have hh := mem_flat.mp hk
    exact mem_flat.mpr ⟨hh.1,((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show y ∈ (a k).ker from hh.2) hm)⟩
  have hh := h.common_c g hne
  rw [Finset.inter_eq_left.mpr hl] at hh
  have := Finset.le_card_sdiff {i,j} (flat a I y)
  have h₂ : ({i,j} : LabelSet).card = 2 := by simp [hne]
  have := h.lower
  omega

theorem meet : (flat a I y ∩ flat a I w).card ≤ 4 :=
  h.four.A_line (Finset.inter_subset_left.trans flat_sub)
    (two_flat_rank h.baseY.1 h.pointY.1 g.baseY.1 (h.apart g hne)
      (prev_dim h.flag.first) (Finset.Subset.refl _))


end FreePlane

end
end OctonionRank.RankTwenty
