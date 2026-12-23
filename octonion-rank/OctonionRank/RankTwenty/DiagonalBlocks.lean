module

public import OctonionRank.RankTwenty.DiagonalGrowth

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {D₀ : s → F} {L : Submodule F (s → F)}


/-- Zero the unwanted coordinates by successive linear factors. -/
theorem diagonal_isolate (ht : ∀ u ∈ L, diagonalMap D₀ u ∈ L)
    {k : s} (hD : ∀ j ∈ D, ∃ hs : j ∈ s, D₀ k ≠ D₀ ⟨j,hs⟩)
    {f : s → F} (hf : f ∈ L) (hn : f k ≠ 0) :
    ∃ g ∈ L, g k ≠ 0 ∧ ∀ j : s, (j : Labels) ∈ D ∨ f j = 0 → g j = 0 := by
  induction D using Finset.induction_on with
  | empty => exact ⟨f,hf,hn,fun j h => h.resolve_left (Finset.notMem_empty _)⟩
  | @insert i D hi ih =>
    obtain ⟨g,hg,hn',hz⟩ := ih fun j hj => hD j (Finset.mem_insert_of_mem hj)
    obtain ⟨his,hne⟩ := hD i (Finset.mem_insert_self _ _)
    refine ⟨diagonalMap D₀ g - D₀ ⟨i,his⟩ • g,L.sub_mem (ht g hg) (L.smul_mem _ hg),?_,?_⟩
    · rw [Pi.sub_apply,diagonal_apply,Pi.smul_apply,smul_eq_mul,← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hne) hn'
    intro j hj
    rw [Pi.sub_apply,diagonal_apply,Pi.smul_apply,smul_eq_mul]
    by_cases he : (j : Labels) = i
    · have hje : j = ⟨i,his⟩ := Subtype.ext he
      rw [hje,sub_self]
    have h₁ := hz j (hj.imp_left fun hh => (Finset.mem_insert.mp hh).resolve_left he)
    rw [h₁,mul_zero,mul_zero,sub_self]

def coordinateAt (s : LabelSet) (L : Submodule F (s → F)) (i : Labels) : Dual F L :=
  if hi : i ∈ s then (LinearMap.proj (⟨i,hi⟩ : s)).domRestrict L else 0

theorem coordinateAt_mem (hi : i ∈ s) (f : L) :
    coordinateAt s L i f = (f : s → F) ⟨i,hi⟩ := by rw [coordinateAt,dite_eq_left hi]; rfl

theorem diagonal_bound (ht : ∀ u ∈ L, diagonalMap D₀ u ∈ L)
    (hs : H ⊆ s)
    (he : ∀ k : s, (k : Labels) ∈ H → ∃ f ∈ L, f k ≠ 0 ∧
      ∀ j : s, (j : Labels) ∈ H → j ≠ k → D₀ j = D₀ k → f j = 0) :
    H.card ≤ finrank F L := by
  classical
  apply singleton_bound (a := coordinateAt s L)
  intro i hi
  let k : s := ⟨i,hs hi⟩
  obtain ⟨f,hf,h₁,h₂⟩ := he k hi
  let D := H.filter (fun l => ∃ hl : l ∈ s, D₀ k ≠ D₀ ⟨l,hl⟩)
  have hD (j : Labels) (hj : j ∈ D) := (Finset.mem_filter.mp hj).2
  obtain ⟨g,hg,hg₁,hg₂⟩ := diagonal_isolate ht hD hf h₁
  refine ⟨⟨g,hg⟩,?_,?_⟩
  · rw [coordinateAt_mem (hs hi)]
    exact hg₁
  intro j hj hji
  rw [coordinateAt_mem (hs hj)]
  apply hg₂
  by_cases h : D₀ ⟨j,hs hj⟩ = D₀ k
  · exact Or.inr (h₂ _ hj (fun he => hji (congrArg Subtype.val he)) h)
  exact Or.inl (Finset.mem_filter.mpr ⟨hj,hs hj,Ne.symm h⟩)


end
end OctonionRank.RankTwenty
