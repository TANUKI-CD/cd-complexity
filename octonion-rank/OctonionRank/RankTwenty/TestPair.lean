module

public import OctonionRank.RankTwenty.VectorTests

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ρ τ : Type*} {B : Cone F Γ X σ}
    {U W P : X → Submodule F E} {d : Γ} {l k : List Γ} {n : ℕ}
    {p : X → Module.Dual F E}

variable {H κ : Type*} [AddCommGroup H] [Module F H]
  {Y : X → Submodule F V} {Z : X → Submodule F H}
  {R : X → E →ₗ[F] V →ₗ[F] H →ₗ[F] F}
  {r : ρ → ℤ} {s : τ → ℤ} {D : ρ → Γ} {G : τ → Γ}
  {a : X → ρ → V} {b : X → τ → H} {j : κ → ρ × τ}

theorem bilinear_agrees {a a' : ρ → V} {b b' : τ → H} {i : ρ} {j : τ}
    {p : V →ₗ[F] H →ₗ[F] F} (ha : Triangular F r a a') (hb : Triangular F s b b')
    (hz : ∀ k l, r k + s l < r i + s j → p (a k) (b l) = 0) :
    p (a' i) (b' j) = p (a i) (b j) := by
  have hi : a' i ∈ part F a {l | r l ≤ r i} :=
    ha.mem (fun _ _ h h' => (h'.trans_le h).le) (le_refl (r i))
  have h₁ : p (a' i) (b' j - b j) ∈ (⊥ : Submodule F F) :=
    bilinear_part hi (hb j) (fun k hk l hl => hz k l (add_lt_add_of_le_of_lt hk hl))
  have h₂ : p (a' i - a i) (b j) ∈ (⊥ : Submodule F F) :=
    bilinear_part (ha i) (part_mem F b (Set.mem_singleton j))
      (by rintro k hk l rfl; exact hz k l (add_lt_add_left hk _))
  rw [Submodule.mem_bot,map_sub,sub_eq_zero] at h₁
  rw [Submodule.mem_bot,map_sub,LinearMap.sub_apply,sub_eq_zero] at h₂
  exact h₁.trans h₂

def RegularTest (B : Cone F Γ X σ) (U : X → Submodule F E) (Y : X → Submodule F V)
    (Z : X → Submodule F H) (d : Γ) (R : X → E →ₗ[F] V →ₗ[F] H →ₗ[F] F) :=
  ∀ ⦃x g h k u v w⦄, u ∈ fibers B U x g → v ∈ fibers B Y x h → w ∈ fibers B Z x k →
    Reg B x (g+(h+k+d)) (fun t => R t (u t) (v t) (w t))

def sampled (R : X → E →ₗ[F] V →ₗ[F] H →ₗ[F] F) (a : X → ρ → V) (b : X → τ → H)
    (j : κ → ρ × τ) (i : κ) (t : X) : Module.Dual F E :=
  (LinearMap.applyₗ (b t (j i).2)).comp ((LinearMap.applyₗ (a t (j i).1)).comp (R t))

theorem sampled_apply (i : κ) (t : X) (u : E) :
    sampled R a b j i t u = R t u (a t (j i).1) (b t (j i).2) := rfl

def Sufficient (U : X → Submodule F E) (R : X → E →ₗ[F] V →ₗ[F] H →ₗ[F] F)
    (a : X → ρ → V) (b : X → τ → H) (r : ρ → ℤ) (s : τ → ℤ) (j : κ → ρ × τ) :=
  ∀ ⦃t u⦄, u ∈ U t → ∀ i l, (∀ k, r (j k).1+s (j k).2 = r i+s l →
    sampled R a b j k t u = 0) → R t u (a t i) (b t l) = 0

theorem Filtered.local_mem {x : X} {c : X → ρ → V} (hc : RegularColumns B x D c)
    (he : ∀ᶠ t in B.near x, Triangular F r (a t) (c t)) (i : ρ) :
    (fun t => c t i) ∈ fibers B (totalSpace F a) x (D i) := by
  refine ⟨hc _,?_⟩
  filter_upwards [he] with t ht
  rw [totalSpace,← part_univ]
  exact ht.mem (down_univ _) trivial

theorem RegularTest.in_order (h : RegularTest B U (totalSpace F a) (totalSpace F b) d R)
    (ha : Filtered B r D a) (hb : Filtered B s G b)
    (hk : Sufficient U R a b r s j) :
    InOrder B U (fun i => r (j i).1+s (j i).2) (fun i => D (j i).1+G (j i).2+d)
      (sampled R a b j) := by
  intro i x g u hu
  obtain ⟨a',ha',he⟩ := ha.adapt x
  obtain ⟨b',hb',hf⟩ := hb.adapt x
  have ht : u ∈ fibers B U x g := ⟨hu.1,hu.2.mono fun _ h => h.1⟩
  apply RegV.scalar.mpr
  apply (h ht (Filtered.local_mem ha' he (j i).1) (Filtered.local_mem hb' hf (j i).2)).congr
  filter_upwards [hu.2,he,hf] with t hy hy' hy''
  apply bilinear_agrees hy' hy''
  intro k l hl
  exact hk hy.1 k l (fun m hm => hy.2 m (hm.trans_lt hl))

end
end OctonionRank.RankTwenty.Hilbert
