module

public import OctonionRank.RankTwenty.PowerDetect

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {φ : Y → X} {v : Y → E} {o : Y}
  {U : X → Submodule F E} {r : ℕ}

variable {g : Degrees ι} {u : X → E} {x : X} {S : Set X}

variable {h : Degrees ι} {q p : X → F} {y : X}

variable {n : ℤ} {D : Degrees (More ι)} {H : X × E → F} {f : Cone.Above U → F}

namespace Cone

theorem parametrization [FiniteDimensional F E] (hu : Family B U r) (x : X) :
    ∃ (h : Degrees ι) (L : X → (Fin r → F) →ₗ[F] E),
      (∀ w, FormV B h (fun t => L t w)) ∧ ∀ᶠ t in B.near x, (L t).range = U t := by
  obtain ⟨e,he,hi,ht⟩ := hu.local_basis x
  obtain ⟨h,p,hp,hx,hf⟩ := RegV.clear_columns he
  let d := fun y i => p y • e y i
  refine ⟨h,fun y => Fintype.linearCombination F (d y),FormV.lincomb (e := d) hf,?_⟩
  filter_upwards [ht,near_nonzero hp hx] with y hy hy'
  rw [← hy]
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _))))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨Pi.single i (p y)⁻¹,?_⟩
  simp [Fintype.linearCombination_apply,Pi.single_apply,ite_smul,d,hy']

theorem projection [FiniteDimensional F E] (hu : Family B U r) (x : X) :
    ∃ L : E →ₗ[F] (Fin r → F), ∀ᶠ t in B.near x, (U t).map L = ⊤ := by
  obtain ⟨e,he,hi,ht⟩ := hu.local_basis x
  obtain ⟨l,hl⟩ := exists_dualTo hi
  have he' : RegularColumns B x (fun _ => 0) (fun t => l ∘ e t) := fun i => (he i).linear l
  have hd : DualTo (LinearMap.id (R := F) (M := Fin r → F)) (l ∘ e x) := hl
  refine ⟨l,?_⟩
  filter_upwards [he'.independent hd.independent,ht] with y hy hz
  rw [← hz,Submodule.map_span,← Set.range_comp]
  apply Submodule.eq_of_le_of_finrank_eq le_top
  rw [finrank_span_eq_card hy,finrank_top,finrank_fintype_fun_eq_card]

theorem vanish_along [FiniteDimensional F E] (hi : B.Irred)
    (hu : Family B U r) (hf : f ∈ (B.over a U).forms D)
    (he : ∀ᶠ y in B.near x, ∀ t : Above U, base t = y → f t = 0) : f = 0 := by
  funext t
  by_contra hn
  obtain ⟨_,hh,⟨s,hs,hs'⟩⟩ := hi.meet he (spread_nonzero hu hf hn)
  exact hs' (hh s hs)

end Cone

end
end OctonionRank.RankTwenty.Hilbert
