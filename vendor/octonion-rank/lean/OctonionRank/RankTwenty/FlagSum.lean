module

public import OctonionRank.RankTwenty.OuterContract

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ X : Type*} {a b : ρ → E} {r : ρ → ℤ} {d : ρ → Γ}
  {S : Submodule F E} {u v : E} {B : Cone F Γ X σ}

open Filter
variable {τ : Type*} {e : τ → Γ} {U W : X → Submodule F E}

theorem span_sum (a : ρ → E) (b : τ → E) :
    Submodule.span F (Set.range (Sum.elim a b)) =
      Submodule.span F (Set.range a) ⊔ Submodule.span F (Set.range b) := by
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨(i|j),rfl⟩
    · exact Or.inl (Set.mem_range_self i)
    exact Or.inr (Set.mem_range_self j)
  rintro (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact ⟨Sum.inl i,rfl⟩
  exact ⟨Sum.inr j,rfl⟩

theorem HasLines.sup [Finite ρ] [Finite τ]
    (h : HasLines B U d) (g : HasLines B W e) (hd : ∀ y, Disjoint (U y) (W y)) :
    HasLines B (fun y => U y ⊔ W y) (Sum.elim d e) := by
  obtain ⟨r,a,ha,rfl⟩ := h
  obtain ⟨s,b,hb,rfl⟩ := g
  refine ⟨Sum.elim r s,fun y => Sum.elim (a y) (b y),
    ⟨fun y => (ha.independent y).sum_type (hb.independent y) (hd y),?_⟩,funext fun y => span_sum ..⟩
  intro x
  obtain ⟨a',ha',he⟩ := ha.adapt x
  obtain ⟨b',hb',hf⟩ := hb.adapt x
  refine ⟨fun y => Sum.elim (a' y) (b' y),?_,?_⟩
  · rintro (i|j)
    · exact ha' i
    exact hb' j
  filter_upwards [he,hf] with y hy hy'
  rintro (i|j)
  · exact left_part (s := Sum.elim r s) (b y) i (fun _ _ h => h) (hy i)
  have hh : part F (b y) (before s j) ≤
      part F (Sum.elim (a y) (b y)) (before (Sum.elim r s) (.inr j)) :=
    part_le.mpr fun k hk => part_mem F _ (i := Sum.inr k) hk
  exact hh (hy' j)

end
end OctonionRank.RankTwenty.Hilbert
