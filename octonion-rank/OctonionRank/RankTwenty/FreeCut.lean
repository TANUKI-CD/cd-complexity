module

public import OctonionRank.RankTwenty.PairedTangent

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


/-- Section at a label outside all paired lines. -/
structure FreeCut (a b c : Factors F) (x z : Vec 8 F) (I : LabelSet) (i : Labels) : Prop
    extends FourCut a b c x z I (I.erase i) (cutRow a (prevKernel x) i) where
  free : FreeAt a c x I i

theorem Four.free_cut [IsAlgClosed F] (h : Four a b c x I) (hi : FreeAt a c x I i) :
    ∃ z, FreeCut a b c x z I i := by
  obtain ⟨z,hz⟩ := h.single_cut hi.1
  exact ⟨z,hz,hi⟩


namespace FreeCut
variable [IsAlgClosed F] (h : FreeCut a b c x z I i)
include h


local notation "J" => I.erase i
local notation "W₀" => cutRow a (prevKernel x) i

omit [IsAlgClosed F] in
theorem size : (J).card = 14 := by rw [Finset.card_erase_of_mem h.free.1,h.four.card]

theorem long (hu : u ∈ prevKernel z) (hn : u ∉ Submodule.span F {x}) :
    6 ≤ (supp b u ∩ I).card := by
  by_contra! he
  obtain ⟨e,hi⟩ := h.four.paired_tangent h.mark hu hn rfl (h.B_four_labels hu hn) (by omega)
  exact h.free.2 _ e (hi h.free.1)

theorem no_supported (g : SupportedB a b W₀ z J j) : False := by
  obtain ⟨u,hu,hn⟩ := away_line g.pencil.dim.ge h.flag.first.1
  have hh : supp b u ∩ I ⊆ insert i (group a W₀ j) := by
    intro k hk
    by_cases he : k = i
    · exact Finset.mem_insert.mpr (.inl he)
    obtain ⟨hb,hI⟩ := Finset.mem_inter.mp hk
    exact Finset.mem_insert.mpr (.inr (short_local hu (Finset.mem_inter.mpr
      ⟨hb,Finset.mem_erase.mpr ⟨he,hI⟩⟩)))
  have ht := h.four.A_line (Finset.insert_subset h.free.1
    (((group_sub a W₀ j).trans h.active.le).trans h.sub)) (by
      rw [projDim_insert (h.four.A_full.ge h.free.1),group_one_rank g.active])
  have := (h.long hu.1 hn).trans ((Finset.card_le_card hh).trans ht)
  omega

theorem match_counts :
    matchDim a b W₀ (prevKernel z) J = 1 ∧ matchDim a c W₀ (nextKernel x) J = 1 := by
  have hh : matchDim a b W₀ (prevKernel z) J ≤ 1 := by
    by_contra! hn
    obtain ⟨_,hg,_⟩ := h.B_tight.split hn
    exact h.no_supported (h.B_lift hg)
  have := h.total
  have := h.C_one h.size
  have := h.size
  omega

theorem B_rank {δ : J → F} (hd : δ ∈ multiplierSpace a b W₀ (prevKernel z) J)
    (hne : δ ≠ 0) : projDim a W₀ (lanes J δ) = 2 := by
  obtain ⟨ε,he,hn⟩ := exists_nonzero_of_dim (show 0 < matchDim a c W₀ (nextKernel x) J
    from h.match_counts.2.ge)
  have hh : projDim a W₀ (lanes J δ) ≠ 3 := fun hr => h.B_not_full h.size hd hr he hn
  have := projDim_le_dim a W₀ (lanes J δ)
  have := h.flag.dim
  by_contra hr
  obtain ⟨j,hj⟩ := lanes_nonempty hne
  have ha := h.active.ge (lanes_sub _ _ hj)
  have hg := rank_one_in_group ((lanes_sub _ _).trans h.active.ge) hj (by omega)
  apply h.no_supported (h.B_support ha ?_)
  exact (projDim_pos_of_active ((lanes_sub _ _).trans h.active.ge) ⟨j,hj⟩).trans_le
    ((match_short_rank hd).trans (projDim_mono _ (short_mono _ _ _ hg) _))


end FreeCut

end
end OctonionRank.RankTwenty
