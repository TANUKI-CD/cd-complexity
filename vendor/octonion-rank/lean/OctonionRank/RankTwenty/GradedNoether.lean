module

public import OctonionRank.RankTwenty.GradedSpan

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {A : Action F Γ E σ} {M N L : Pieces F Γ E} {g h : Γ} {x y : E} {i : σ}


theorem fg_sub {R W : Type*} [Ring R] [AddCommGroup W] [Module R W] [IsNoetherianRing R]
    {P Q : Submodule R W} (h : P.FG) (hq : Q ≤ P) : Q.FG := by
  have := isNoetherian_of_fg_of_noetherian P h
  have hm := (IsNoetherian.noetherian (Q.comap P.subtype)).map P.subtype
  rwa [Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr hq] at hm

theorem extract_sub {X Y : Type*} {f : X → Y} {S : Set X} {U : Set Y}
    (hu : U.Finite) (hs : U ⊆ f '' S) :
    ∃ T, Set.Finite T ∧ T ⊆ S ∧ U ⊆ f '' T := by
  classical
  have hex : ∀ u : U, ∃ a, a ∈ S ∧ f a = u.1 := fun u => hs u.2
  choose g hg he using hex
  have : Finite U := hu
  refine ⟨Set.range g,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact hg u
  intro u huv
  exact ⟨_,Set.mem_range_self (⟨u,huv⟩ : U),he _⟩

theorem FinGen.sub [Finite σ] (hm : FinGen A M) (hn : Stable A N) (hl : N ≤ M) :
    FinGen A N := by
  classical
  have he : envelope A (points N) ≤ envelope A (points M) :=
    Submodule.span_mono (Set.image_mono (fun p hp => hl p.1 hp))
  have hf := fg_sub (R := ↥A.ring) (W := Γ → E) (P := envelope A (points M))
    (Q := envelope A (points N)) (envelope_fg hm) he
  obtain ⟨U,hs,hu⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (pack '' points N)).mp hf
  obtain ⟨S,hf,hN,hU⟩ := extract_sub U.finite_toSet hs
  refine ⟨hn,S,hf,hN,?_⟩
  intro g x hx
  have ht : pack (g,x) ∈ envelope A (points N) :=
    Submodule.subset_span (Set.mem_image_of_mem _ (show (g,x) ∈ points N from hx))
  unfold envelope at ht
  rw [hu] at ht
  exact unpack_mem (Submodule.span_mono hU ht)

theorem FinGen.inf [Finite σ] (hm : FinGen A M) (hn : Stable A N) :
    FinGen A (M ⊓ N) := hm.sub (hm.stable.inf hn) inf_le_left

/-- A stable set of homogeneous equations is detected on finitely many
homogeneous sections. -/
theorem FinGen.finite_test [Finite σ] (hm : FinGen A M) (P : Γ → E → Prop)
    (hs : ∀ g x, P g x → x ∈ M g) :
    ∃ S : Set (Γ × E), S.Finite ∧ (∀ p ∈ S, P p.1 p.2) ∧
      ∀ N : Pieces F Γ E, Stable A N → Includes N S → ∀ g x, P g x → x ∈ N g := by
  let D : Set (Γ × E) := {p | P p.1 p.2}
  have hm' := hm.sub (generated_stable A D)
    (generated_le hm.stable (fun _ h => hs _ _ h))
  have hf := envelope_fg hm'
  have he : envelope A D ≤ envelope A (points (Generated A D)) :=
    Submodule.span_mono (Set.image_mono (generated_includes _ _))
  obtain ⟨U,hU,he'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (pack '' D)).mp (fg_sub (R := ↥A.ring) (W := Γ → E) (P := envelope A (points (Generated A D))) (Q := envelope A D) hf he)
  obtain ⟨S,hf,hD,he''⟩ := extract_sub U.finite_toSet hU
  refine ⟨S,hf,hD,?_⟩
  intro N hN hi g x hp
  have hx : pack (g,x) ∈ envelope A D :=
    Submodule.subset_span (Set.mem_image_of_mem _ (show (g,x) ∈ D from hp))
  unfold envelope at hx
  rw [he'] at hx
  exact generated_le hN hi g (unpack_mem (Submodule.span_mono he'' hx))

end
end OctonionRank.RankTwenty.Hilbert
