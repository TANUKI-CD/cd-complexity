module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Set.Image
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace OctonionRank

open Module

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The span retains the meaning of label deletion even when different labels
carry equal or proportional vectors. -/
def labelSpan (v : ι → V) (S : Finset ι) : Submodule F V :=
  Submodule.span F (v '' (S : Set ι))

theorem labelSpan_mono (v : ι → V) {S T : Finset ι} (h : S ⊆ T) :
    (labelSpan (F := F) v S) ≤ labelSpan v T :=
  Submodule.span_mono (Set.image_mono h)

theorem labelSpan_insert [DecidableEq ι] (v : ι → V) (S : Finset ι) (i : ι) :
    labelSpan (F := F) v (insert i S) =
      labelSpan v S ⊔ Submodule.span F {v i} := by
  rw [labelSpan, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  rfl

variable [Module.Finite F V]

theorem finrank_labelSpan_add_essential [DecidableEq ι]
    (v : ι → V) (A P : Finset ι) (hDis : Disjoint A P)
    (hEssential : ∀ i ∈ P, v i ∉ labelSpan (F := F) v ((A ∪ P).erase i)) :
    finrank F (labelSpan (F := F) v (A ∪ P)) =
      finrank F (labelSpan (F := F) v A) + P.card := by
  induction P using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.card_empty, Nat.add_zero]
  | @insert i P hi ih =>
      have hiA : i ∉ A := fun h => Finset.disjoint_left.mp hDis h (Finset.mem_insert_self i P)
      have hiUnion : i ∉ A ∪ P := by simp [hiA, hi]
      have hUni : A ∪ insert i P = insert i (A ∪ P) := Finset.union_insert i A P
      have he : (A ∪ insert i P).erase i = A ∪ P := by
        rw [hUni, Finset.erase_insert hiUnion]
      have hvi : v i ∉ labelSpan (F := F) v (A ∪ P) := by
        simpa only [he] using hEssential i (Finset.mem_insert_self i P)
      have hSub : P ⊆ insert i P := Finset.subset_insert _ _
      have hRest : ∀ j ∈ P, v j ∉ labelSpan (F := F) v ((A ∪ P).erase j) := by
        intro j hj hv
        exact hEssential j (hSub hj) <| labelSpan_mono v
          (Finset.erase_subset_erase j (Finset.union_subset_union_right hSub)) hv
      rw [hUni, labelSpan_insert, Submodule.finrank_sup_span_singleton hvi,
        ih (hDis.mono_right hSub) hRest, Finset.card_insert_of_notMem hi, Nat.add_assoc]

/-- If erasing any marked label leaves rank at most b, the whole span has
rank at most b whenever making all marked labels essential would force
rank above b+1. -/
theorem finrank_labelSpan_le_of_erasures [DecidableEq ι]
    (v : ι → V) (A P : Finset ι) (b : ℕ) (hDis : Disjoint A P) (hP : P.Nonempty)
    (hErased : ∀ i ∈ P, finrank F (labelSpan (F := F) v ((A ∪ P).erase i)) ≤ b)
    (hMany : b + 1 < finrank F (labelSpan (F := F) v A) + P.card) :
    finrank F (labelSpan (F := F) v (A ∪ P)) ≤ b := by
  by_cases hFull : finrank F (labelSpan (F := F) v (A ∪ P)) ≤ b
  · exact hFull
  exfalso
  have hRestore (i : ι) (hi : i ∈ P) : insert i ((A ∪ P).erase i) = A ∪ P :=
    Finset.insert_erase (Finset.mem_union_right A hi)
  have hEssential (i : ι) (hi : i ∈ P) :
      v i ∉ labelSpan (F := F) v ((A ∪ P).erase i) := by
    intro hv
    have hSame : labelSpan (F := F) v (A ∪ P) = labelSpan v ((A ∪ P).erase i) := by
      calc
        _ = labelSpan (F := F) v (insert i ((A ∪ P).erase i)) :=
          congrArg (labelSpan v) (hRestore i hi).symm
        _ = _ := by rw [labelSpan_insert, sup_eq_left.mpr
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))]
    exact hFull (hSame ▸ hErased i hi)
  obtain ⟨i, hi⟩ := hP
  have hAdd := finrank_labelSpan_add_essential (F := F) v A P hDis hEssential
  have hOne := Submodule.finrank_sup_span_singleton (hEssential i hi)
  rw [← labelSpan_insert, hRestore i hi] at hOne
  have hBound := hErased i hi
  omega

end OctonionRank
