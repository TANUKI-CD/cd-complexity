module

public import OctonionRank.RankTwenty.BoundedSeries

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {ι : Type*} [DecidableEq ι] {A : Action F (Degrees ι) E σ}
  {M N L : Pieces F (Degrees ι) E}


/-- Every variable raises exactly one degree by one. -/
def Standard (A : Action F (Degrees ι) E σ) : Prop := ∀ j, ∃ i, A.weight j = axis i

theorem Standard.positive [Finite ι] (h : Standard A) : Positive A := by
  let _ := Fintype.ofFinite ι
  let l : Degrees ι →+ ℤ := {
    toFun := fun a => ∑ i, a i
    map_zero' := by simp
    map_add' := fun x y => by simp [Finset.sum_add_distrib] }
  refine ⟨l,fun j => ?_⟩
  obtain ⟨i,hi⟩ := h j
  rw [hi]
  change 0 < ∑ k, axis i k
  simp [axis,Pi.single_apply]

theorem Standard.nonneg (h : Standard A) (i : ι) (j : σ) : 0 ≤ A.weight j i := by
  obtain ⟨k,he⟩ := h j
  rw [he]
  simp [axis,Pi.single_apply]
  split <;> norm_num

theorem FinGen.below (hm : FinGen A M) (hs : Standard A) (i : ι) :
    ∃ b, ∀ a : Degrees ι, a i < b → M a = ⊥ :=
  hm.lower (l := {toFun := fun a => a i, map_zero' := rfl, map_add' := fun _ _ => rfl}) (hs.nonneg i)

theorem Fraction.series_right (h : Fraction A M N) (hs : Standard A) :
    RightSeries (series (index M N)) := by
  intro i
  obtain ⟨b,hb⟩ := h.top.below hs i
  refine ⟨b,fun a ha => ?_⟩
  have he := hb a ha
  have he' := eq_bot_iff.mpr ((h.sub a).trans he.le)
  rw [series_value]
  unfold index size
  rw [he,he',sub_self,Int.cast_zero]

theorem Fraction.polynomial [Finite σ] [Finite ι] (h : Fraction A M N) (hs : Standard A) :
    ∃ T, Extension (series (index M N)) T := by
  classical
  let _ := Fintype.ofFinite σ
  have h' := hs
  choose f hf using h'
  let w := (Finset.univ : Finset σ).toList
  apply extension_of_series (h.series_right hs) (w.map f)
  rw [List.map_map,show axis ∘ f = A.weight from funext fun j => (hf j).symm]
  exact h.hilbert hs.positive w (by simp [w])

theorem FinGen.polynomial [Finite σ] [Finite ι] (h : FinGen A M) (hs : Standard A) :
    ∃ T, Extension (series (size M)) T := by
  have he : index M ⊥ = size M := by
    funext a
    simp [index,size]
  rw [← he]
  exact (show Fraction A M ⊥ from ⟨h,bot_le,(bottom_fg _).stable⟩).polynomial hs

end
end OctonionRank.RankTwenty.Hilbert
