module

public import OctonionRank.RankTwenty.TripleIndependence

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ι ρ τ : Type*} {B : Cone F Γ X σ} {r s : ℕ} {x : X}
  {U W : X → Submodule F E} {P : X → Submodule F V} {g d e : Γ}
  {H : Type*} [AddCommGroup H] [Module F H]
  {p : X → E →ₗ[F] V} {q : X → V →ₗ[F] H}

theorem RegularMap.restrict (hp : RegularMap B U d p) (hw : ∀ y, W y ≤ U y) :
    RegularMap B W d p :=
  fun _ _ _ hu => hp ⟨hu.1,hu.2.mono fun y h => hw y h⟩

theorem RegularMap.comp (hq : RegularMap B P e q) (hp : RegularMap B U d p)
    (ht : ∀ y, images U p y ≤ P y) :
    RegularMap B U (d+e) (fun y => (q y).comp (p y)) := by
  intro x g u hu
  rw [← add_assoc]
  exact hq (u := act p u) ⟨hp hu,hu.2.mono fun y hy => ht y ⟨_,hy,rfl⟩⟩

theorem extend_inverse {L : E →ₗ[F] V} {S : Submodule F E}
    (hi : Set.InjOn L (S : Set E)) : ∃ M : V →ₗ[F] E, ∀ u ∈ S, M (L u) = u := by
  let f := L.comp S.subtype
  have hk : f.ker = ⊥ := LinearMap.ker_eq_bot.mpr fun u v he =>
    Subtype.ext (hi u.2 v.2 he)
  obtain ⟨M,hM⟩ := f.exists_leftInverse_of_injective hk
  refine ⟨S.subtype.comp M,fun u hu => ?_⟩
  change S.subtype ((M.comp f) ⟨u,hu⟩) = _
  rw [hM,id_apply]
  rfl

variable {a : X → V →ₗ[F] E}
def Retracts (U : X → Submodule F E) (p : X → E →ₗ[F] V) (a : X → V →ₗ[F] E) :=
  ∀ y, ∀ u ∈ U y, a y (p y u) = u

theorem Retracts.image (h : Retracts U p a) (y : X) : images (images U p) a y = U y := by
  apply le_antisymm
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [h y _ hu]
  intro u hu
  exact ⟨_,⟨_,hu,rfl⟩,h y _ hu⟩

theorem Retracts.injective (h : Retracts U p a) (y : X) : Set.InjOn (p y) (U y : Set E) :=
  fun u hu v hv he => by rw [← h y u hu,he,h y v hv]

theorem Retracts.back (h : Retracts U p a) : Retracts (images U p) a p := by
  rintro y _ ⟨u,hu,rfl⟩
  rw [h y _ hu]

theorem Retracts.dim (h : Retracts U p a) (y : X) :
    finrank F (images U p y) = finrank F (U y) := by
  have he := (LinearEquiv.ofInjective ((p y).comp (U y).subtype)
    (fun u v he => Subtype.ext (h.injective y u.2 v.2 he))).finrank_eq.symm
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  exact he

theorem RegularMap.inverse [FiniteDimensional F V] (hp : RegularMap B U d p)
    (hu : Family B U r) (hi : Retracts U p a) : RegularMap B (images U p) (-d) a := by
  intro x g u h
  obtain ⟨v,hv,he,_⟩ := hp.lift hu.gen (fun y => (hi.dim y).trans (hu.dim y)) h
  rw [← sub_eq_add_neg]
  apply hv.1.congr
  filter_upwards [hv.2,he] with y hy he'
  change p y (v y) = u y at he'
  change v y = a y (u y)
  rw [← he',hi y _ hy]

end
end OctonionRank.RankTwenty.Hilbert
