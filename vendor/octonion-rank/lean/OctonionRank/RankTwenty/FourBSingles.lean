module

public import OctonionRank.RankTwenty.FourPivots

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace FourCut
variable (h : FourCut a b c x z I s W)
include h


theorem B_four_labels (hu : u ∈ prevKernel z) (hn : u ∉ Submodule.span F {x})
    [IsAlgClosed F] : 4 ≤ (supp b u ∩ I).card := by
  have hp := span_pair_pencil (prev_singular h.flag.last.1) (mem_prev.mpr h.flag.product)
    h.whole.base.1 hu hn
  have hw := h.whole.law.rot.weight_two hp.dim.ge
  have hs : used b (Submodule.span F {x} ⊔ Submodule.span F {u}) ⊆ supp b u ∪ Iᶜ := by
    intro i hi
    by_cases hh : i ∈ I
    · apply Finset.mem_union_left
      apply mem_supp.mpr
      intro he
      have hl : Submodule.span F {x} ⊔ Submodule.span F {u} ≤ (b i).ker :=
        sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (mem_ker.mpr (mem_evaluate_ker.mp h.whole.silent i hh)))
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_ker.mpr he))
      exact notMem_used.mpr (fun _ hv => hl hv) hi
    exact Finset.mem_union_right _ (Finset.mem_compl.mpr hh)
  have he : supp b u ∪ Iᶜ = (supp b u ∩ I) ∪ Iᶜ := by ext; simp; tauto
  have hh := hw.trans (Finset.card_le_card hs)
  rw [he] at hh
  have := hh.trans (Finset.card_union_le _ _)
  have := card19 I
  have := h.four.card
  omega

theorem B_witness (e : SupportedB a b W z s i) :
    ∃ u ∈ liftB a b W z s i, ∃ j ∈ s, b j u ≠ 0 := by
  obtain ⟨u,hu,hn⟩ := away_line e.pencil.dim.ge h.flag.first.1
  refine ⟨_,hu,?_⟩
  by_contra! he
  exact hn (h.flag.kerB h.whole.law h.active.le (mem_evaluate_ker.mpr he))

theorem supported_count {n : ℕ} {l : Fin n → Labels}
    (hs : ∀ k, SupportedB a b W z s (l k))
    (hd : ∀ k m, k ≠ m → group a W (l k) ≠ group a W (l m)) : n ≤ 3 := by
  choose u hu j hj he using fun k => h.B_witness (hs k)
  let U := (prevKernel z).map (evaluate b s)
  let f : Fin n → Dual F U := fun k => (LinearMap.proj (⟨j k,hj k⟩ : s)).domRestrict U
  have hl : (Finset.univ : Finset (Fin n)).card ≤ finrank F U := by
    apply singleton_bound (a := f)
    intro k _
    refine ⟨⟨evaluate b s (u k),Submodule.mem_map_of_mem (hu k).1⟩,he k,fun m _ hm => ?_⟩
    have hf := short_local (hu m) (Finset.mem_inter.mpr ⟨mem_supp.mpr (he m),hj m⟩)
    exact (mem_short.mp (hu k)).2 _ (hj m) (Finset.disjoint_left.mp
      ((group_dichotomy a W (l m) (l k)).resolve_left (hd m k hm)) hf)
  rw [Finset.card_univ,Fintype.card_fin] at hl
  exact hl.trans h.Bdim.le

variable [IsAlgClosed F]

theorem C_three : matchDim a c W (nextKernel x) s ≤ 3 := by
  by_contra! hn
  obtain ⟨p⟩ : Nonempty (PivotsOn a c W (nextKernel x) s 4) := by
    rw [← h.active] at hn ⊢
    exact pick_on hn
  have hr (k : Fin 4) : projDim a W (lanes s (p.d k)) ≤ 1 := by
    have hh := p.first_dim k
    change projDim a W _ + 4 ≤ projDim c (nextKernel x) s + 1 at hh
    rw [h.Cdim] at hh
    omega
  choose v hv he using fun k => pivot_single p h.active (hr k)
  have hh := h.supported_count (l := fun k => (p.p k : Labels))
    (fun k => (h.shared (h.active.ge (hv k).active) (hv k).mem (hv k).ne).2.2.2)
    (fun k m hm => h.unique_group (h.active.ge (hv k).active) (hv k) (hv m) (he m k hm))
  omega

end FourCut

end
end OctonionRank.RankTwenty
