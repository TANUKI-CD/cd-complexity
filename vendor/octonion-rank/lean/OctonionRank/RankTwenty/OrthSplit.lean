module

public import OctonionRank.RankTwenty.OrthCut

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ι : Type*} {B : Cone F Γ X σ}
    {U R P : X → Submodule F E} {Q S Y : X → Submodule F V}
    {K : X → E →ₗ[F] V →ₗ[F] F}
    {f : X → Module.Dual F E} {m : X → Module.Dual F V}
    {d k : Γ} {r n : ℕ}

def FactorsThrough (K : X → E →ₗ[F] V →ₗ[F] F) (U : X → Submodule F E) (Y : X → Submodule F V)
    (f : X → Module.Dual F E) (m : X → Module.Dual F V) :=
  ∀ t, ∀ a ∈ U t, ∀ b ∈ Y t, K t a b = f t a * m t b

theorem CutLine.split (h : CutLine B U P d f) :
    ∃ m, FactorsThrough K U (orth K P Q) f m := by
  choose e he hf using h.rep
  refine ⟨fun t => K t (e t),fun t a ha b hb => ?_⟩
  rw [← h.ker] at hb
  exact split_pair (he t) (hf t) ha hb

theorem FactorsThrough.ker (h : FactorsThrough K U (orth K P Q) f m)
    (hf : CutLine B U P d f) : nulls (orth K P Q) m = orth K U Q := by
  funext t
  ext b
  rw [nulls,Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · rintro ⟨hb,he⟩
    apply mem_perpendicular.mpr
    refine ⟨(mem_perpendicular.mp hb).1,fun a ha => ?_⟩
    rw [h t a ha b hb,he,mul_zero]
  intro hb
  have hb' : b ∈ orth K P Q t := perp_anti_left _ _ (hf.le t) hb
  obtain ⟨e,he,he'⟩ := hf.rep t
  exact ⟨hb',by rw [← one_mul (m t b),← he',← h t e he b hb']; exact (mem_perpendicular.mp hb).2 _ he⟩

theorem FactorsThrough.regular (h : FactorsThrough K U Y f m)
    (hf : CutLine B U P d f) (hu : ∀ t, GeneratedAt B U t)
    (hk : PairRegular B K U Y k) : RegularMap B Y (-d-k) m := by
  intro x g b hb
  obtain ⟨a,ha,he⟩ := hf.local_rep hu x
  rw [show g+(-d-k) = -d+g-k by abel]
  apply RegV.scalar.mpr
  apply (hk ha hb).congr
  filter_upwards [ha.2,hb.2,he] with t ht ht' hy
  rw [h t _ ht _ ht',hy,one_mul]
  rfl

theorem CutLine.dual [FiniteDimensional F E] [FiniteDimensional F V]
    (h : CutLine B U P d f) (hu : ∀ t, GeneratedAt B U t)
    (hk : PairRegular B K U Q k)
    (hp : ∀ t, perpendicular (K t).flip (Q t) (U t) ≤ P t) :
    ∃ m, FactorsThrough K U (orth K P Q) f m ∧
      CutLine B (orth K P Q) (orth K U Q) (-d-k) m := by
  obtain ⟨m,hm⟩ := h.split (K := K) (Q := Q)
  have he := hm.ker h
  refine ⟨m,hm,hm.regular h hu (hk.subspaces (fun _ => le_rfl) (fun _ => inf_le_left)),?_,he⟩
  intro t
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,finrank_self]
  have ha := perpendicular_dim (K t) (U t) (Q t)
  have hb := perpendicular_dim (K t) (P t) (Q t)
  rw [perpendicular_cut (h.le t) (hp t)] at hb
  have hc := sub_rank (m t) (orth K P Q t)
  change finrank F (images (orth K P Q) m t) + finrank F (nulls (orth K P Q) m t) = _ at hc
  rw [he] at hc
  unfold orth at hc ⊢
  rw [h.dim] at ha
  omega

end
end OctonionRank.RankTwenty.Hilbert
