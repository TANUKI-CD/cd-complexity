module

public import OctonionRank.RankTwenty.Minimum

@[expose] public section

/-! Rank and shortening estimates for labeled families of linear forms. -/
namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F V Y ι : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] {a : ι → Dual F V} {s t : Finset ι} {U W : Submodule F V}

theorem ker_mono (a : ι → Dual F V) (h : s ⊆ t) : (evaluate a t).ker ≤ (evaluate a s).ker :=
  fun _ hx => mem_evaluate_ker.mpr fun i hi => mem_evaluate_ker.mp hx i (h hi)

theorem ker_union [DecidableEq ι] (a : ι → Dual F V) (s t : Finset ι) :
    (evaluate a (s ∪ t)).ker = (evaluate a s).ker ⊓ (evaluate a t).ker := by
  ext x
  simp only [mem_evaluate_ker, Submodule.mem_inf, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem ne_bot_of_dim {n : ℕ} (hn : 0 < n) (hd : finrank F W = n) : W ≠ ⊥ := by
  intro h
  rw [h,finrank_bot] at hd
  omega

theorem exists_nonzero_of_dim (h : 0 < finrank F W) : ∃ x ∈ W, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot_of_dim h rfl)

theorem dim_map (f : V →ₗ[F] Y) (hf : Function.Injective f) (U : Submodule F V) :
    finrank F (U.map f) = finrank F U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

theorem dim_map_of_le [FiniteDimensional F V] (f : V →ₗ[F] Y) (h : f.ker ≤ U) :
    finrank F (U.map f) + finrank F f.ker = finrank F U := by
  have h₁ := dim_map_inf f U
  rw [inf_eq_right.mpr h] at h₁
  exact h₁

theorem dim_map_mono (f : V →ₗ[F] Y) (h : U ≤ W) [FiniteDimensional F W] :
    finrank F (U.map f) ≤ finrank F (W.map f) :=
  Submodule.finrank_mono (Submodule.map_mono h)

theorem dim_map_le_range (f : V →ₗ[F] Y) (U : Submodule F V) [FiniteDimensional F V] :
    finrank F (U.map f) ≤ finrank F f.range := by
  apply Submodule.finrank_mono
  rintro _ ⟨v,_,rfl⟩
  exact mem_range_self _ _

theorem dim_inf_le [FiniteDimensional F V] (U W : Submodule F V) :
    finrank F U + finrank F W ≤ finrank F V + finrank F ↥(U ⊓ W) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

theorem dim_inf_in [FiniteDimensional F V] {P : Submodule F V} (hU : U ≤ P) (hW : W ≤ P) :
    finrank F U + finrank F W ≤ finrank F P + finrank F ↥(U ⊓ W) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le hU hW)) _

theorem dim_le_of_ker [FiniteDimensional F V] (a : ι → Dual F V) (s : Finset ι)
    (hle : U ≤ (evaluate a s).ker) : finrank F U + localRank a s ≤ finrank F V := by
  have := Submodule.finrank_mono hle
  have := localRank_add a s
  omega

theorem localRank_mono [FiniteDimensional F V] (a : ι → Dual F V) (h : s ⊆ t) :
    localRank a s ≤ localRank a t := by
  have := Submodule.finrank_mono (ker_mono a h)
  have := localRank_add a s
  have := localRank_add a t
  omega

theorem localRank_union [FiniteDimensional F V] [DecidableEq ι]
    (a : ι → Dual F V) (s t : Finset ι) :
    localRank a (s ∪ t) ≤ localRank a s + localRank a t := by
  have h := localRank_add a (s ∪ t)
  rw [ker_union] at h
  have := dim_inf_le (evaluate a s).ker (evaluate a t).ker
  have := localRank_add a s
  have := localRank_add a t
  omega

theorem localRank_step [FiniteDimensional F V] (a : ι → Dual F V) (h : s ⊆ t) :
    localRank a t + s.card ≤ localRank a s + t.card := by
  classical
  have hu := localRank_union a s (t \ s)
  rw [Finset.union_sdiff_of_subset h] at hu
  have := localRank_le a (t \ s)
  have := Finset.card_sdiff_add_card_eq_card h
  omega

theorem exists_common_zero [FiniteDimensional F V] (a : ι → Dual F V)
    (s : Finset ι) (h : localRank a s < finrank F V) :
    ∃ v, v ≠ 0 ∧ ∀ i ∈ s, a i v = 0 := by
  have := localRank_add a s
  obtain ⟨v,hv,hv'⟩ := exists_nonzero_of_dim (W := (evaluate a s).ker) (by omega)
  exact ⟨v,hv',mem_evaluate_ker.mp hv⟩

theorem restrict_rank_add [FiniteDimensional F V] (a : ι → Dual F V) (s : Finset ι)
    (W : Submodule F V) :
    finrank F (W.map (evaluate a s)) + finrank F ↥(W ⊓ (evaluate a s).ker) = finrank F W :=
  dim_map_inf _ _

theorem restrict_rank_le [FiniteDimensional F V] (a : ι → Dual F V) (s : Finset ι)
    (W : Submodule F V) : finrank F (W.map (evaluate a s)) ≤ localRank a s :=
  dim_map_le_range _ _

variable [Fintype ι]

theorem supp_ker_subset [DecidableEq ι] {v : V} (hv : v ∈ (evaluate a s).ker) :
    supp a v ⊆ sᶜ := Finset.subset_compl_iff_disjoint_right.mpr (supp_disjoint.mpr hv)

theorem used_ker_subset [DecidableEq ι] (h : U ≤ (evaluate a s).ker) :
    used a U ⊆ sᶜ := Finset.subset_compl_iff_disjoint_right.mpr (used_disjoint.mpr h)

theorem used_inf_ker [DecidableEq ι] (a : ι → Dual F V) (s : Finset ι) (W : Submodule F V) :
    used a (W ⊓ (evaluate a s).ker) ⊆ used a W \ s := by
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨used_mono inf_le_left hi,
    (Finset.mem_compl.mp ((used_ker_subset inf_le_right) hi))⟩

theorem used_inf_card [DecidableEq ι] (a : ι → Dual F V) {s : Finset ι} {W : Submodule F V}
    (hs : s ⊆ used a W) :
    (used a (W ⊓ (evaluate a s).ker)).card + s.card ≤ (used a W).card :=
  (Nat.add_le_add_right (Finset.card_le_card (used_inf_ker _ _ _)) _).trans_eq
    (Finset.card_sdiff_add_card_eq_card hs)

theorem used_restrict_mono [DecidableEq ι] (a : ι → Dual F V) (h : U ≤ W) (s : Finset ι) :
    used a U ∩ s ⊆ used a W ∩ s := Finset.inter_subset_inter (used_mono h) (Finset.Subset.refl _)

theorem used_plus_outside [DecidableEq ι] (a : ι → Dual F V) (W : Submodule F V) (s : Finset ι) :
    (used a W).card + s.card ≤ (used a W ∩ s).card + Fintype.card ι := by
  have := Finset.card_union_add_card_inter (used a W) s
  have := Finset.card_le_univ (used a W ∪ s)
  omega

end
end OctonionRank.RankTwenty
