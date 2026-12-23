module

public import OctonionRank.RankTwenty.LightFamily

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {τ : Type*} [Fintype τ] {f : τ → Vec 8 F} {D₀ : ℕ}
open Classical

namespace LightFamily
variable (l : LightFamily a b x I f D₀)
include l


theorem misses_one {k m n : τ} (hmn : m ≠ n)
    (hm : ∀ i ∈ supp a (f k) ∩ tangentLabels b x I, a i (f m) = 0)
    (hn : ∀ i ∈ supp a (f k) ∩ tangentLabels b x I, a i (f n) = 0) : False :=
  (by decide : ¬ (2:ℕ) ≤ 1) (two_span_le (P := cutKer a x (supp a (f k) ∩ tangentLabels b x I)) ⟨l.mem m,mem_evaluate_ker.mpr hm⟩
    (l.ne m) ⟨l.mem n,mem_evaluate_ker.mpr hn⟩ (l.sep _ _ hmn) (l.pin k))

theorem split_hit {k m : τ} (hd : D₀ = 1) (hkm : k ≠ m) :
    ∀ i ∈ supp a (f k) ∩ tangentLabels b x I, a i (f m) = 0 := by
  intro i hi
  obtain ⟨hk,hh⟩ := Finset.mem_inter.mp hi
  by_contra hn
  have ht := Finset.one_lt_card.mpr (show ∃ r ∈ hits a f i, ∃ s ∈ hits a f i, r ≠ s from
    ⟨k,mem_hits.mpr (mem_supp.mp hk),m,mem_hits.mpr hn,hkm⟩)
  rw [l.degree i hh,hd] at ht
  omega

variable (h : SilentFour a b c x I)
include h

theorem missing_vertex (hd : 0 < D₀) (hu : u ∈ tangent x) (hn : u ∉ Submodule.span F {x}) :
    ∃ k, u ∉ nextKernel (f k) := by
  by_contra! he
  apply hn
  rw [← h.kerB]
  apply ker_tangentLabels hu
  intro i hi
  obtain ⟨k,hk⟩ := Finset.card_pos.mp ((l.degree i hi).ge.trans_lt' hd)
  exact mem_evaluate_ker.mp (l.silent k (he k)) i (mem_supp.mpr (mem_hits.mp hk))

theorem no_one (hd : D₀ = 1) (hi : i ∈ tangentLabels b x I) : False := by
  have h₀ : 0 < D₀ := by omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (hits a f i).card from
    h₀.trans_eq (l.degree i hi).symm)
  have hp : Point (f k) := ⟨l.ne k,prev_singular h.base.1 _ (l.mem k)⟩
  obtain ⟨u,hu,hn⟩ := away_line (P := nextKernel (f k)) (by rw [next_dim hp]; decide) h.base.1
  obtain ⟨m,hm⟩ := l.missing_vertex h h₀ (next_le_tangent (l.mem k) (l.ne k) hu) hn
  have hkm : k ≠ m := fun he => hm (he ▸ hu)
  have ht := span_pair_pencil (prev_singular h.base.1) (l.mem k) (l.ne k)
    (l.mem m) (l.sep _ _ hkm)
  obtain ⟨v,hv,hv'⟩ := away_line ht.next.dim.ge h.base.1
  have hk' : v ∈ nextKernel (f k) := mem_N.mp hv _
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hm' : v ∈ nextKernel (f m) := mem_N.mp hv _
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨n,hn⟩ := l.missing_vertex h h₀ (next_le_tangent (l.mem k) (l.ne k) hk') hv'
  exact l.misses_one (show m ≠ n from fun he => hn (he ▸ hm'))
    (l.split_hit hd hkm) (l.split_hit hd (fun he => hn (he ▸ hk')))

/-- With two occurrences at every tangent label, the roots span P.
Here we only need that no active coordinate can kill all of them. -/
theorem visible (hd : D₀ = 2) (hi : i ∈ I) : 1 ≤ (hits a f i).card := by
  by_contra! hh
  obtain ⟨w,hw,hn⟩ := mem_used.mp (h.active.ge hi)
  let R := prevKernel x ⊓ (a i).ker
  have hr : finrank F R = 3 := by
    have := cut_dim (prevKernel x) hw hn
    rw [prev_dim h.base] at this
    unfold R
    omega
  have hf (k) : f k ∈ R := by
    refine ⟨l.mem k,mem_ker.mpr ?_⟩
    by_contra hn
    exact (Nat.not_le.mpr hh) (Finset.card_pos.mpr ⟨k,mem_hits.mpr hn⟩)
  obtain ⟨z,g⟩ := nullFlag_of_prev h.base (show R ≤ prevKernel x from inf_le_left) hr
  have hl : prevKernel z ≤ (evaluate b I).ker := by
    intro u hu
    apply ker_tangentLabels (prev_le_tangent (mem_next.mpr g.product) g.last.1 hu)
    intro j hj
    obtain ⟨k,hk,m,hm,hkm⟩ := Finset.one_lt_card.mp
      (show 1 < (hits a f j).card by rw [l.degree j hj,hd]; decide)
    have hp := span_pair_pencil g.sing (hf k) (l.ne k) (hf m) (l.sep _ _ hkm)
    have h₁ : normal (b j) ∈ commonN (Submodule.span F {f k} ⊔ Submodule.span F {f m}) := by
      rw [mem_N_iff,sup_le_iff,Submodule.span_singleton_le_iff_mem,
        Submodule.span_singleton_le_iff_mem]
      exact ⟨mem_prev.mpr (mem_next.mp (l.normal_row hk h.base)),
        mem_prev.mpr (mem_next.mp (l.normal_row hm h.base))⟩
    have he : normal (b j) ∈ prevKernel z := hp.incident h₁ (mem_P_iff.mpr
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hf k))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hf m)) |>.trans g.right))
    exact (normal_mem (f := b j)).mp (((prev_singular g.last.1).perp_eq (prev_dim g.last)).ge he) hu
  have hm := Submodule.finrank_mono hl
  rw [h.kerB,finrank_span_singleton h.base.1,prev_dim g.last] at hm
  omega

end LightFamily

end
end OctonionRank.RankTwenty
