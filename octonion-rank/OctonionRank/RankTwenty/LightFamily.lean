module

public import OctonionRank.RankTwenty.MovingRank

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {τ : Type*} [Fintype τ] {f : τ → Vec 8 F} {D₀ : ℕ}
open Classical


def hits (a : Factors F) (f : τ → Vec 8 F) (i : Labels) : Finset τ :=
  Finset.univ.filter fun k => a i (f k) ≠ 0

theorem mem_hits {k : τ} : k ∈ hits a f i ↔ a i (f k) ≠ 0 := by simp [hits]

structure LightFamily (a b : Factors F) (x : Vec 8 F) (I : LabelSet)
    (f : τ → Vec 8 F) (D₀ : ℕ) : Prop where
  mem : ∀ k, f k ∈ prevKernel x
  ne : ∀ k, f k ≠ 0
  sep : ∀ k l, k ≠ l → f l ∉ Submodule.span F {f k}
  few : ∀ k, (supp a (f k)).card ≤ 5
  silent : ∀ k, nextKernel (f k) ≤ (evaluate b (supp a (f k))).ker
  pin : ∀ k, finrank F (cutKer a x (supp a (f k) ∩ tangentLabels b x I)) ≤ 1
  degree : ∀ i ∈ tangentLabels b x I, (hits a f i).card = D₀

theorem three_light (h : Law a b c) [Infinite F]
    (hp : Pencil P) (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P)
    (hu' : u ≠ 0) (hv' : v ≠ 0) (huv : v ∉ Submodule.span F {u})
    (huw : w ∉ Submodule.span F {u}) (hvw : w ∉ Submodule.span F {v})
    (su : (supp a u).card ≤ 5) (sv : (supp a v).card ≤ 5)
    (sw : (supp a w).card ≤ 5) : False := by
  let J := used a P
  have hd {r s : Vec 8 F} (hr : r ∈ P) (hs : s ∈ P)
      (hr' : r ≠ 0) (hn : s ∉ Submodule.span F {r}) :
      Disjoint (J \ supp a r) (J \ supp a s) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨v,hv,hnv⟩ := mem_used.mp (Finset.mem_sdiff.mp hi).1
    exact hnv (hp.replace_line hr hr' hs hn
      (show r ∈ (a i).ker from notMem_supp.mp (Finset.mem_sdiff.mp hi).2)
      (show s ∈ (a i).ker from notMem_supp.mp (Finset.mem_sdiff.mp hj).2) hv)
  have hh := disjoint_card (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset)
    Finset.sdiff_subset (Finset.disjoint_union_left.mpr
      ⟨hd hu hw hu' huw,hd hv hw hv' hvw⟩)
  rw [Finset.card_union_of_disjoint (hd hu hv hu' huv)] at hh
  have := Finset.card_sdiff_add_card_eq_card (supp_subset (a := a) hu)
  have := Finset.card_sdiff_add_card_eq_card (supp_subset (a := a) hv)
  have := Finset.card_sdiff_add_card_eq_card (supp_subset (a := a) hw)
  have := h.weight_two hp.dim.ge
  unfold J at hh
  omega

namespace LightFamily
variable (l : LightFamily a b x I f D₀)
include l


theorem normal_row {k : τ} (hi : k ∈ hits a f i) (hx : Point x) :
    normal (b i) ∈ nextKernel (f k) := by
  have h₁ : Point (f k) := ⟨l.ne k,prev_singular hx.1 _ (l.mem k)⟩
  rw [← (next_singular (l.ne k)).perp_eq (next_dim h₁)]
  exact normal_mem.mpr fun _ hu => mem_evaluate_ker.mp (l.silent k hu) _
    (mem_supp.mpr (mem_hits.mp hi))

theorem no_three [Infinite F] (h : SilentFour a b c x I) (hi : i ∈ tangentLabels b x I) :
    D₀ ≤ 2 := by
  by_contra! hn
  rw [← l.degree i hi] at hn
  obtain ⟨k,hk,j,hj,m,hm,hkj,hkm,hjm⟩ := Finset.two_lt_card.mp hn
  let P := prevKernel x ⊓ prevKernel (normal (b i))
  have hp (k : τ) (hk : k ∈ hits a f i) : f k ∈ P :=
    ⟨l.mem k,mem_prev.mpr (mem_next.mp (l.normal_row hk h.base))⟩
  have hs := (prev_singular h.base.1).restrict (show P ≤ prevKernel x from inf_le_left)
  have hd : finrank F P ≤ 2 := by
    by_contra! hd
    have he := commonN_three hs hd (mem_N_iff.mpr inf_le_left) h.base.1
    have ht : normal (b i) ∈ Submodule.span F {x} := he.le (mem_N_iff.mpr inf_le_right)
    rw [← perp_perp (Submodule.span F {x})] at ht
    exact notMem_used.mpr (fun _ hv => normal_mem.mp ht hv) (Finset.mem_inter.mp hi).1
  have hh := two_span_le (hp _ hk) (l.ne k) (hp _ hj) (l.sep _ _ hkj) (le_refl _)
  exact three_light h.law ⟨hs,le_antisymm hd hh⟩ (hp _ hk) (hp _ hj) (hp _ hm)
    (l.ne _) (l.ne _) (l.sep _ _ hkj) (l.sep _ _ hkm) (l.sep _ _ hjm)
    (l.few _) (l.few _) (l.few _)

end LightFamily

end
end OctonionRank.RankTwenty
