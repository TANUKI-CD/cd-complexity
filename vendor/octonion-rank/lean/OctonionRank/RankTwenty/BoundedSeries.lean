module

public import OctonionRank.RankTwenty.PolynomialIndex

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
variable {T S : Index (Degrees ι)} {p q : Twists (Degrees ι)} {n k : ℕ}


/-- Lower bounds in every coordinate and an upper cutoff in coordinate i. -/
def RightSeries (T : Index (Degrees ι)) : Prop :=
  ∀ i, ∃ b : ℤ, ∀ a, a i < b → value T a = 0

def Ends (T : Index (Degrees ι)) (i : ι) : Prop :=
  ∃ b : ℤ, ∀ a, b ≤ a i → value T a = 0

theorem RightSeries.twists (h : RightSeries T) (p : Twists (Degrees ι)) :
    RightSeries (twist p T) := by
  refine twists_induction (P := fun p => RightSeries (twist p T)) p ?_ ?_ ?_
  · intro g i
    obtain ⟨b,hb⟩ := h i
    refine ⟨b+g i,fun a ha => ?_⟩
    rw [value_shift]
    exact hb _ (by simp; omega)
  · intro p q hp hq i
    obtain ⟨b,hb⟩ := hp i
    obtain ⟨c,hc⟩ := hq i
    refine ⟨min b c,fun a ha => ?_⟩
    have hh := hb a (by omega)
    have hh' := hc a (by omega)
    simp only [value,twist_apply,add_mul,map_add] at hh hh' ⊢
    rw [hh,hh',add_zero]
  intro r p hp i
  obtain ⟨b,hb⟩ := hp i
  refine ⟨b,fun a ha => ?_⟩
  have hh := hb a ha
  simp only [value,twist_apply,smul_mul_assoc,map_smul] at hh ⊢
  rw [hh,smul_zero]

theorem Ends.tail {i : ι} (h : Ends T i) : TailZero T := by
  obtain ⟨b,hb⟩ := h
  exact tail_iff.mpr ⟨fun _ => b,fun a ha => hb _ (ha i)⟩

variable [DecidableEq ι] {i j : ι}

theorem Ends.remove (h : Ends (twist (gap (axis j)) T) i)
    (hl : RightSeries T) (he : j ≠ i) : Ends T i := by
  obtain ⟨c,hc⟩ := hl j
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun a ha => ?_⟩
  have hy (n : ℕ) : a j < c+n → value T a = 0 := by
    induction n generalizing a with
    | zero =>
      intro hn
      exact hc _ (by omega)
    | succ n ih =>
      intro hn
      have h' := hb a ha
      rw [value_gap,sub_eq_zero] at h'
      rw [h']
      apply ih
      · simpa [axis,he,Ne.symm he]
      · simp [axis]
        omega
  exact hy (a j - c + 1).toNat (by omega)

theorem extract_axis (i : ι) (w : List ι) (hl : RightSeries T)
    (h : Ends (twist (prodGap (w.map axis)) T) i) :
    ∃ n : ℕ, Ends (twist (gap (axis i)^n) T) i := by
  induction w generalizing T with
  | nil => exact ⟨0,by rw [pow_zero]; exact h⟩
  | cons j w ih =>
    rw [List.map_cons,prodGap_cons] at h
    by_cases he : j = i
    · subst j
      rw [mul_comm,twist_mul] at h
      obtain ⟨n,hn⟩ := ih (hl.twists _) h
      exact ⟨n+1,by rw [pow_succ,twist_mul]; exact hn⟩
    rw [twist_mul] at h
    exact ih hl (h.remove (hl.twists _) he)

theorem extension_of_series [Finite ι] {f : Degrees ι → ℤ}
    (hl : RightSeries (series f)) (w : List ι)
    (hf : (Function.support (diffs (w.map axis) f)).Finite) :
    ∃ S, Extension (series f) S := by
  apply extend_of_axes
  intro i
  have hh : Ends (twist (prodGap (w.map axis)) (series f)) i := by
    rw [← series_diffs]
    obtain ⟨b,hb⟩ := (hf.image (fun a => a i)).bddAbove
    refine ⟨b+1,fun a ha => ?_⟩
    have he : diffs (w.map axis) f a = 0 := by
      by_contra hn
      exact (show ¬ a i ≤ b by omega) (hb (Set.mem_image_of_mem _ hn))
    rw [series_value,he,Int.cast_zero]
  obtain ⟨n,hn⟩ := extract_axis i w hl hh
  exact ⟨n,mem_tailIdeal.mpr hn.tail⟩

end
end OctonionRank.RankTwenty.Hilbert
