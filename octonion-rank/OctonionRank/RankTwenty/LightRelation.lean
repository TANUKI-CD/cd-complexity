module

public import OctonionRank.RankTwenty.LightSpan

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

variable {τ : Type*} [Fintype τ] {f : τ → Vec 8 F} {D₀ : ℕ}
open Classical


theorem other_nonzero {U : Type*} [AddCommGroup U] {g : τ → U} (hg : ∑ k, g k = 0)
    {m : τ} (hm : g m ≠ 0) : ∃ n, n ≠ m ∧ g n ≠ 0 := by
  by_contra! hh
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _) (fun k _ => hh k)] at hg
  exact hm hg

namespace LightFamily
variable (l : LightFamily a b x I f D₀)
include l


variable {u₀ : τ → F}

theorem relation_miss (hd : D₀ = 2) (hu : ∑ k, u₀ k • f k = 0)
    {k m : τ} (hk : u₀ k = 0) (hm : u₀ m ≠ 0) :
    ∀ i ∈ supp a (f k) ∩ tangentLabels b x I, a i (f m) = 0 := by
  intro i hi
  obtain ⟨hi,he⟩ := Finset.mem_inter.mp hi
  by_contra hn
  have hh := congrArg (a i) hu
  rw [map_sum,map_zero] at hh
  obtain ⟨n,hnm,hn'⟩ := other_nonzero hh
    (show a i (u₀ m • f m) ≠ 0 by rw [map_smul,smul_eq_mul]; exact mul_ne_zero hm hn)
  rw [map_smul,smul_eq_mul,mul_ne_zero_iff] at hn'
  have ht := (Finset.two_lt_card_iff (s := hits a f i)).mpr
    ⟨n,m,k,mem_hits.mpr hn'.2,mem_hits.mpr hn,mem_hits.mpr (mem_supp.mp hi),hnm,
      fun e => hn'.1 (e ▸ hk),fun e => hm (e ▸ hk)⟩
  rw [l.degree i he,hd] at ht
  omega

theorem relation_full (hd : D₀ = 2) (hu : ∑ k, u₀ k • f k = 0)
    (hn : u₀ ≠ 0) (k : τ) : u₀ k ≠ 0 := by
  intro hk
  obtain ⟨m,hm⟩ : ∃ m, u₀ m ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨n,hnm,hn'⟩ := other_nonzero hu (smul_ne_zero hm (l.ne m))
  have hh : u₀ n ≠ 0 := fun he => hn' (by rw [he,zero_smul])
  exact l.misses_one hnm (l.relation_miss hd hu hk hh) (l.relation_miss hd hu hk hm)

theorem relation_two (hd : D₀ = 2) (hu : ∑ k, u₀ k • f k = 0)
    (hn : u₀ ≠ 0) (hi : 1 ≤ (hits a f i).card) : 2 ≤ (hits a f i).card := by
  obtain ⟨m,hm⟩ := Finset.card_pos.mp hi
  have hh := congrArg (a i) hu
  rw [map_sum,map_zero] at hh
  obtain ⟨n,hnm,hn'⟩ := other_nonzero hh
    (show a i (u₀ m • f m) ≠ 0 by
      rw [map_smul,smul_eq_mul]
      exact mul_ne_zero (l.relation_full hd hu hn m) (mem_hits.mp hm))
  rw [map_smul,smul_eq_mul,mul_ne_zero_iff] at hn'
  exact Finset.one_lt_card.mpr ⟨n,mem_hits.mpr hn'.2,m,hm,hnm⟩

theorem few_roots (hd : D₀ = 2) (hx : Point x) (hh : 4 < Fintype.card τ) :
    Fintype.card τ ≤ 5 ∧ ∃ u₀ : τ → F, ∑ k, u₀ k • f k = 0 ∧ u₀ ≠ 0 := by
  let L := Fintype.linearCombination F f
  have hr : L.range ≤ prevKernel x := by
    rintro _ ⟨u,rfl⟩
    rw [show L = _ from rfl,Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (l.mem k)
  have h₁ := Submodule.finrank_mono hr
  rw [prev_dim hx] at h₁
  have h₂ := L.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at h₂
  obtain ⟨u,hu,hn⟩ := exists_nonzero_of_dim (W := L.ker) (by omega)
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card τ)
  have hs {v : τ → F} (hv : v ∈ L.ker) : ∑ i, v i • f i = 0 := by
    simpa only [L,Fintype.linearCombination_apply] using mem_ker.mp hv
  refine ⟨?_,u,hs hu,hn⟩
  let p : Dual F (τ → F) := LinearMap.proj k
  have h₃ := cut_dim L.ker hu (show p u ≠ 0 from l.relation_full hd (hs hu) hn k)
  have he : L.ker ⊓ p.ker = ⊥ := by
    apply bot_unique
    intro v hv
    apply (Submodule.mem_bot F).mpr
    by_contra h
    exact l.relation_full hd (hs hv.1) h k (mem_ker.mp hv.2)
  rw [he,finrank_bot] at h₃
  omega

end LightFamily

end
end OctonionRank.RankTwenty
