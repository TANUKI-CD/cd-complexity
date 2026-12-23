module

public import OctonionRank.RankTwenty.FullPencil

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


section
variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {U R : Submodule F V} {T : V →ₗ[F] V}


theorem chain_start (hd : finrank F U = 3) (hr : finrank F R = 4)
    (hl : U ≤ R) (hm : U.map T ≤ R) (ht : Function.Injective T) :
    ∃ f ∈ U, f ≠ 0 ∧ T f ∈ U ∧ T (T f) ∈ U := by
  let A := U.map T ⊓ U
  have hA : 2 ≤ finrank F A := by
    have hh := dim_inf_in hm hl
    rw [dim_map T ht,hd,hr] at hh
    unfold A
    omega
  have hb := dim_inf_in ((Submodule.map_mono (show A ≤ U from inf_le_right)).trans hm) hl
  rw [dim_map T ht,hd,hr] at hb
  obtain ⟨v,hv,hn⟩ := exists_nonzero_of_dim (W := A.map T ⊓ U) (by omega)
  obtain ⟨w,hw,rfl⟩ := hv.1
  obtain ⟨u,hu,rfl⟩ := hw.1
  exact ⟨u,hu,fun hh => hn (by rw [hh,map_zero,map_zero]),hw.2,hv.2⟩

theorem chain_end {f : V} (hr : finrank F R = 4)
    (hl : U ≤ R) (hm : U.map T ≤ R)
    (hf : f ∈ U) (hn : f ≠ 0) (h₁ : T f ∈ U) (h₂ : T (T f) ∈ U)
    (hno : ∀ L : Submodule F V, L ≤ U → f ∈ L → L ≤ L.comap T → False)
    (Z : Submodule F V) (hz : f ∈ Z) (hz₁ : T f ∈ Z) (hz₂ : T (T f) ∈ Z)
    (hz₃ : T (T (T f)) ∈ Z) : R ≤ Z := by
  let A := Submodule.span F {f}
  let B := A ⊔ Submodule.span F {T f}
  let C := B ⊔ Submodule.span F {T (T f)}
  have hA : A ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr hf
  have hB : B ≤ U := sup_le hA ((Submodule.span_singleton_le_iff_mem _ _).mpr h₁)
  have hC : C ≤ U := sup_le hB ((Submodule.span_singleton_le_iff_mem _ _).mpr h₂)
  have hAf : f ∈ A := Submodule.mem_span_singleton_self _
  have hBf : f ∈ B := Submodule.mem_sup_left hAf
  have hCf : f ∈ C := Submodule.mem_sup_left hBf
  have d₁ : T f ∉ A := fun h => hno A hA hAf ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
  have d₂ : T (T f) ∉ B := fun h => hno B hB hBf
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h))
  have d₃ : T (T (T f)) ∉ C := fun h => hno C hC hCf
    (sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h))
  have he : C ⊔ Submodule.span F {T (T (T f))} = R := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le (hC.trans hl)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hm (Submodule.mem_map_of_mem h₂))))
    rw [hr,span_grow d₃,span_grow d₂,span_grow d₁,finrank_span_singleton hn]
  rw [← he]
  exact sup_le (sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hz₁))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hz₂))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hz₃)

end


end
end OctonionRank.RankTwenty
