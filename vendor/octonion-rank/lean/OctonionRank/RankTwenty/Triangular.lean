module

public import OctonionRank.RankTwenty.VectorRank

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ τ : Type*} {r : ρ → ℤ} {a b : ρ → E} {s : Set ρ} {i j : ρ} {e : E}

def part (F : Type*) [Field F] [Module F E] (a : ρ → E) (s : Set ρ) :=
  Submodule.span F (a '' s)

def before (r : ρ → ℤ) (i : ρ) := {j | r j < r i}
def Down (r : ρ → ℤ) (s : Set ρ) := ∀ ⦃i j⦄, i ∈ s → r j < r i → j ∈ s

def Triangular (F : Type*) [Field F] [Module F E] (r : ρ → ℤ) (a b : ρ → E) :=
  ∀ i, b i - a i ∈ part F a (before r i)

theorem part_le {P : Submodule F E} : part F a s ≤ P ↔ ∀ i ∈ s, a i ∈ P := by
  rw [part,Submodule.span_le]
  exact ⟨fun h i hi => h (Set.mem_image_of_mem _ hi),fun h _ ⟨i,hi,he⟩ => he ▸ h i hi⟩

theorem part_mem (F : Type*) [Field F] [Module F E] (a : ρ → E) (h : i ∈ s) :
    a i ∈ part F a s := part_le.mp le_rfl _ h

theorem part_mono {s' : Set ρ} (hs : s ⊆ s') : part F a s ≤ part F a s' :=
  Submodule.span_mono (Set.image_mono hs)

@[simp] theorem part_univ (F : Type*) [Field F] [Module F E] (a : ρ → E) :
    part F a Set.univ = Submodule.span F (Set.range a) := by simp [part]

theorem down_univ (r : ρ → ℤ) : Down r Set.univ := fun _ _ _ _ => trivial
theorem down_before (r : ρ → ℤ) (i : ρ) : Down r (before r i) :=
  fun _ _ h h' => lt_trans h' h

theorem Down.contains (h : Down r s) (hi : i ∈ s) : before r i ⊆ s :=
  fun _ => h hi

theorem Down.erase [DecidableEq ρ] {t : Finset ρ} (h : Down r t)
    (hm : ∀ j ∈ t, r j ≤ r i) : Down r (↑(t.erase i)) := by
  intro j k hj hk
  have hj' := Finset.mem_of_mem_erase hj
  exact Finset.mem_erase.mpr ⟨fun he => (lt_irrefl (r i))
    (by simpa [he] using hk.trans_le (hm j hj')),h hj' hk⟩

namespace Triangular
variable (h : Triangular F r a b)
include h

theorem mem (hs : Down r s) (hi : i ∈ s) : b i ∈ part F a s := by
  simpa using Submodule.add_mem _ (part_mono (hs.contains hi) (h i)) (part_mem F a hi)

theorem span [Finite ρ] (hs : Down r s) : part F b s = part F a s := by
  refine le_antisymm (part_le.mpr fun i hi => h.mem hs hi) (part_le.mpr ?_)
  have : IsTrans ρ (fun i j => r i < r j) := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl (fun i j => r i < r j) := ⟨fun i => lt_irrefl _⟩
  intro i
  induction i using (Finite.wellFounded_of_trans_of_irrefl (fun i j => r i < r j)).induction with
  | h i ih =>
    intro hi
    have hh : part F a (before r i) ≤ part F b s :=
      part_le.mpr fun j hj => ih j hj (hs hi hj)
    simpa using Submodule.sub_mem _ (part_mem F b hi) (hh (h i))

theorem full [Finite ρ] : Submodule.span F (Set.range b) = Submodule.span F (Set.range a) := by
  simpa using h.span (down_univ _)

theorem independent [Fintype ρ] (ha : LinearIndependent F a) : LinearIndependent F b := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card ρ = finrank F (Submodule.span F (Set.range b))
  rw [h.full,finrank_span_eq_card ha]

theorem symm [Finite ρ] : Triangular F r b a := by
  intro i
  rw [h.span (down_before _ _),← neg_sub]
  exact Submodule.neg_mem _ (h i)

end Triangular

end
end OctonionRank.RankTwenty.Hilbert
