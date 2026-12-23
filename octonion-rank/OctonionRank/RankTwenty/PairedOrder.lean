module

public import OctonionRank.RankTwenty.PairedBasis

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ τ : Type*} [DecidableEq ρ]
  {a a' : ρ → E} {b b' : ρ → V} {c : τ → V}
  {p : E →ₗ[F] V →ₗ[F] F} {U : Submodule F E} {P Q : Submodule F V}

variable {r : ρ → ℤ} {s : τ ⊕ ρ → ℤ}

theorem PairedBasis.single (h : PairedBasis p P a b) (i j : ρ) :
    p (a i) (b j) = if i = j then 1 else 0 := h.dual.single _ _

theorem paired_lower [Finite ρ] (h : Triangular F r a a') (hb : PairedBasis p P a' b')
    (k j : ρ) (he : r k ≤ r j) :
    p (a k) (b' j) = if k = j then 1 else 0 := by
  have hl : part F a' (before r k) ≤ (p.flip (b' j)).ker := by
    apply part_le.mpr
    intro i hi
    change p (a' i) (b' j) = 0
    have he' : i ≠ j := fun ht => not_lt.mpr he (ht ▸ (show r i < r k from hi))
    rw [hb.single,ite_eq_right he']
  have he' : p (a k - a' k) (b' j) = 0 := hl (h.symm k)
  rwa [map_sub,LinearMap.sub_apply,hb.single,sub_eq_zero] at he'

theorem PerfectMod.paired_difference [Fintype ρ] (h : PerfectMod p U P Q)
    (hu : Submodule.span F (Set.range a) = U) (hc : Submodule.span F (Set.range c) = Q)
    (hb : PairedBasis p P a b) (hb' : PairedBasis p P a' b')
    (ht : Triangular F r a a')
    (left : ∀ i j, s (.inl i) < s (.inr j))
    (right : ∀ i j, r j < r i → s (.inr i) < s (.inr j)) (j : ρ) :
    b' j - b j ∈ part F (Sum.elim c b) (before s (.inr j)) := by
  let l := pairMap p a
  let v := b' j - b j
  let Z := part F (Sum.elim c b) (before s (.inr j))
  have ht' : Q ≤ Z := by
    rw [← hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact part_mem F (Sum.elim c b) (i := Sum.inl i) (s := before s (.inr j)) (left i j)
  let w := ∑ i, l v i • b i
  have hw : w ∈ P := Submodule.sum_mem _ fun i _ => P.smul_mem _ (hb.mem i)
  have hz : v - w ∈ Q := by
    rw [← h.null hu]
    refine ⟨P.sub_mem (P.sub_mem (hb'.mem _) (hb.mem _)) hw,?_⟩
    change l (v-w) = 0
    rw [map_sub,show l w = l v from hb.dual.sum _,sub_self]
  have he : w ∈ Z := by
    apply Submodule.sum_mem
    intro i _
    by_cases h' : r j < r i
    · exact Z.smul_mem _ (part_mem F (Sum.elim c b) (i := Sum.inr i)
        (s := before s (.inr j)) (right i j h'))
    have hx : l v i = 0 := by
      change p (a i) (b' j-b j) = 0
      rw [map_sub,paired_lower ht hb' i j (le_of_not_gt h'),hb.single,sub_self]
    rw [hx,zero_smul]
    exact Z.zero_mem
  have ha := Z.add_mem (ht' hz) he
  rw [sub_add_cancel] at ha
  exact ha

omit [DecidableEq ρ] in
theorem block_order [Finite ρ] [Finite τ] (t : τ → ℤ) (r : ρ → ℤ) :
    ∃ s : τ ⊕ ρ → ℤ, (∀ i j, s (.inl i) < s (.inr j)) ∧
      (∀ i j, t i < t j → s (.inl i) < s (.inl j)) ∧
      (∀ i j, r j < r i → s (.inr i) < s (.inr j)) := by
  obtain ⟨a,ha⟩ := (Set.finite_range t).bddAbove
  obtain ⟨b,hb⟩ := (Set.finite_range r).bddAbove
  refine ⟨Sum.elim t (fun i => a+1+(b-r i)),?_,fun _ _ h => h,?_⟩
  · intro i j
    have : t i ≤ a := ha (Set.mem_range_self _)
    have : r j ≤ b := hb (Set.mem_range_self _)
    simp only [Sum.elim_inl,Sum.elim_inr]
    omega
  intro i j h
  simp only [Sum.elim_inr]
  omega

end
end OctonionRank.RankTwenty.Hilbert
