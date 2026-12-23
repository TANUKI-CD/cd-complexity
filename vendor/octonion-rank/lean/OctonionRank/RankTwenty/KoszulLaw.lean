module

public import OctonionRank.RankTwenty.Multipliers

@[expose] public section

/-! The two-sided match inequality on an arbitrary singular three-space,
with all ranks taken in the original cyclic coordinates. -/

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F ι : Type*} [Field F] [Fintype ι] {a b c : ι → Form F}
  {W P Q : Space F} {x y z : Vec 8 F} {s : Finset ι}

theorem Law.commonB (h : Law a b c) (hy : y ∈ (evaluate b (used a W)).ker) :
    W ≤ prevKernel y := by
  intro u hu
  exact h.kerB (ker_mono b (supp_subset hu) hy)

theorem Law.commonC (h : Law a b c) (hz : z ∈ (evaluate c (used a W)).ker) :
    W ≤ nextKernel z := by
  intro u hu
  exact h.kerC (ker_mono c (supp_subset hu) hz)

theorem Law.three_kerB (h : Law a b c) (e : Frame W) :
    (evaluate b (used a W)).ker ≤ Submodule.span F {e.X} :=
  fun _ hv => e.common_B (h.commonB hv)

theorem Law.three_kerC (h : Law a b c) (e : Frame W) :
    (evaluate c (used a W)).ker ≤ Submodule.span F {e.Z} :=
  fun _ hv => e.common_C (h.commonC hv)

omit [Fintype ι] in
theorem rank_seven_of_line (hx : x ≠ 0) (h : (evaluate b s).ker ≤ Submodule.span F {x}) :
    7 ≤ localRank b s ∧ (localRank b s = 7 ↔ x ∈ (evaluate b s).ker) := by
  have hh := Submodule.finrank_mono h
  rw [finrank_span_singleton hx] at hh
  have hu := localRank_add8 b s
  refine ⟨by omega, ?_, ?_⟩
  · intro he
    have hl := Submodule.eq_of_le_of_finrank_le h (by rw [finrank_span_singleton hx]; omega)
    exact hl.ge (Submodule.mem_span_singleton_self _)
  · intro he
    have hl : Submodule.span F {x} ≤ (evaluate b s).ker := (Submodule.span_singleton_le_iff_mem _ _).mpr he
    have := Submodule.finrank_mono hl
    rw [finrank_span_singleton hx] at this
    omega

theorem Law.three_ranks (h : Law a b c) (e : Frame W) :
    7 ≤ localRank b (used a W) ∧ 7 ≤ localRank c (used a W) :=
  ⟨(rank_seven_of_line e.X_ne (h.three_kerB e)).1,
   (rank_seven_of_line e.Z_ne (h.three_kerC e)).1⟩

theorem Law.X_silent (h : Law a b c) (e : Frame W) :
    localRank b (used a W) = 7 ↔ e.X ∈ (evaluate b (used a W)).ker :=
  (rank_seven_of_line e.X_ne (h.three_kerB e)).2

theorem Law.Z_silent (h : Law a b c) (e : Frame W) :
    localRank c (used a W) = 7 ↔ e.Z ∈ (evaluate c (used a W)).ker :=
  (rank_seven_of_line e.Z_ne (h.three_kerC e)).2

omit [Fintype ι] in
theorem dim_local_four (hp : finrank F P = 4) (h : (evaluate b s).ker ≤ P) :
    finrank F (P.map (evaluate b s)) + 4 = localRank b s := by
  have := dim_map_of_le _ h
  have := localRank_add8 b s
  omega

theorem Law.local_fourB (h : Law a b c) (e : Frame W) :
    finrank F ((prevKernel e.Z).map (evaluate b (used a W))) + 4 = localRank b (used a W) :=
  dim_local_four (prev_dim e.Z_point)
    ((h.three_kerB e).trans ((Submodule.span_singleton_le_iff_mem _ _).mpr e.incident))

theorem Law.local_fourC (h : Law a b c) (e : Frame W) :
    finrank F ((nextKernel e.X).map (evaluate c (used a W))) + 4 = localRank c (used a W) :=
  dim_local_four (next_dim e.X_point)
    ((h.three_kerC e).trans ((Submodule.span_singleton_le_iff_mem _ _).mpr e.incident))

theorem Law.in_frame (h : Law a b c) (e : Frame W) :
    Presents (fun i : used a W => coeff e.A (a i)) (fun i => coeff e.B.toLinearMap (b i))
      (fun i => coeff e.C'.toLinearMap (c i)) := (h.active W).toFrame e

theorem Law.koszul [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (e : Frame W) :
    3 * (localRank b (used a W) + localRank c (used a W)) ≤
      matchDim a b W (prevKernel e.Z) (used a W) + matchDim a c W (nextKernel e.X) (used a W) +
        2 * (used a W).card + 15 := by
  have hpres := h.in_frame e
  have hl := hpres.koszul_lower
  rw [Fintype.card_coe] at hl
  have hb := raw_le e e.B e.four_B (b := b) (a := a) rfl
    (fun _ hx u => hpres.four_atInput h2 hx u)
  have hc := raw_le e e.C' e.four_C (b := c) (a := a) rfl
    (fun _ hx u => hpres.swap.four_atInput h2 (by rwa [matches_neg]) u)
  have := localRank_add8 b (used a W)
  have := localRank_add8 c (used a W)
  omega

theorem Law.match_upper [Infinite F] (h : Law a b c) (e : Frame W) :
    matchDim a b W (prevKernel e.Z) (used a W) + 4 ≤ localRank b (used a W) ∧
    matchDim a c W (nextKernel e.X) (used a W) + 4 ≤ localRank c (used a W) :=
  ⟨(Nat.add_le_add_right (matchDim_le a b W _) 4).trans_eq (h.local_fourB e),
   (Nat.add_le_add_right (matchDim_le a c W _) 4).trans_eq (h.local_fourC e)⟩

theorem Law.rank_sum_three [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (e : Frame W) :
    localRank b (used a W) + localRank c (used a W) ≤ (used a W).card + 3 := by
  have h₁ := h.koszul h2 e
  obtain ⟨h₂,h₃⟩ := h.match_upper e
  omega

theorem Law.eleven_ranks [Infinite F] (h : Law a b c) (h2 : (2 : F) ≠ 0) (e : Frame W)
    (hn : (used a W).card = 11) :
    localRank b (used a W) = 7 ∧ localRank c (used a W) = 7 := by
  have := h.rank_sum_three h2 e
  obtain ⟨_,_⟩ := h.three_ranks e
  omega

theorem Law.silent_commonB (h : Law a b c) (e : Frame W) (hy : W ≤ prevKernel y)
    (hr : localRank b (used a W) = 7) : y ∈ (evaluate b (used a W)).ker :=
  ((Submodule.span_singleton_le_iff_mem _ _).mpr ((h.X_silent e).mp hr)) (e.common_B hy)

theorem Law.silent_commonC (h : Law a b c) (e : Frame W) (hz : W ≤ nextKernel z)
    (hr : localRank c (used a W) = 7) : z ∈ (evaluate c (used a W)).ker :=
  ((Submodule.span_singleton_le_iff_mem _ _).mpr ((h.Z_silent e).mp hr)) (e.common_C hz)

end
end OctonionRank.RankTwenty
