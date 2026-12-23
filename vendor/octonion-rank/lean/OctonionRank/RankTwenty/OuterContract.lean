module

public import OctonionRank.RankTwenty.OuterFlag

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ X : Type*} {a b : ρ → E} {r : ρ → ℤ} {d : ρ → Γ}
  {S : Submodule F E} {u v : E} {B : Cone F Γ X σ}

open Filter Hilbert.System
variable [FiniteDimensional F E]

def contract (p : E →ₗ[F] E →ₗ[F] V) : TensorSquare F E →ₗ[F] V :=
  let e := finBasis F E
  ∑ i, (p (e i)).comp (LinearMap.applyₗ (e.coord i))

theorem contract_outer (p : E →ₗ[F] E →ₗ[F] V) (u v : E) :
    contract p (outer F u v) = p u v := by
  let e := finBasis F E
  have hh := congrArg (p.flip v) (e.sum_repr u)
  rw [map_sum] at hh
  simp only [map_smul,flip_apply] at hh
  rw [contract,LinearMap.sum_apply]
  change (∑ i, p (e i) (e.repr u i • v)) = _
  simp only [map_smul,hh]

omit [FiniteDimensional F E] in
theorem RegularMap.of_basis {U : X → Submodule F E} {g : Γ} {p : X → E →ₗ[F] V} [Fintype ρ]
    (h : ∀ x, ∃ e : X → ρ → E, RegularColumns B x (fun _ => 0) e ∧ LinearIndependent F (e x) ∧
      (∀ᶠ y in B.near x, Submodule.span F (Set.range (e y)) = U y) ∧
      RegularColumns B x (fun _ => g) (fun y i => p y (e y i))) :
    RegularMap B U g p := by
  classical
  intro x k u hu
  obtain ⟨e,he,hi,hh,hp⟩ := h x
  obtain ⟨c,hc,ht⟩ := he.decompose hi hu.1 ((hh.and hu.2).mono fun y hy => hy.1.symm ▸ hy.2)
  apply (hp.lincomb (g := k+g) (b := c) (by simpa using hc)).congr
  filter_upwards [ht] with y hy
  change _ = p y (u y)
  rw [← hy,map_sum]
  simp only [map_smul]

theorem regular_contract {U : X → Submodule F E} {g : Γ} {p : X → TensorSquare F E →ₗ[F] V}
    {r : ℕ} (h : Family B U r)
    (hp : ∀ ⦃x u v⦄, u ∈ fibers B U x 0 → v ∈ fibers B U x 0 →
      RegV B x g (fun y => p y (outer F (u y) (v y)))) :
    RegularMap B (outerSpace ∘ U) g p := by
  apply RegularMap.of_basis (ρ := Fin r × Fin r)
  intro x
  obtain ⟨e,he,hi,hh⟩ := h.local_basis x
  have hm (i : Fin r) : (fun y => e y i) ∈ fibers B U x 0 := by
    refine ⟨he i,?_⟩
    filter_upwards [hh] with y hy
    rw [← hy]
    exact Submodule.subset_span (Set.mem_range_self _)
  refine ⟨fun y => outerFrame F (e y),?_,outer_independent hi,hh.mono fun _ hy => outer_span hy,
    fun k => hp (hm k.1) (hm k.2)⟩
  intro k
  have ht := (he k.1).bilinear (he k.2) (outer F)
  rw [zero_add] at ht
  exact ht

end
end OctonionRank.RankTwenty.Hilbert
