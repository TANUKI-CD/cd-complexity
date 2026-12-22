module

public import specs.Arithmetic.StagedArrays
public import proofs.Arithmetic.ReadArrays

/-! Proofs of source dependency-order execution and counting in
`specs/Arithmetic/StagedArrays.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z

theorem level_array_frozen {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ] :
    Statements.LevelArrayFrozen (ι := ι) (σ := σ) (χ := χ) := by
  intro level rows h k i a ha j _ he
  subst a
  have hl := h i.val j.val ha
  rw [i.property, j.property] at hl
  exact Nat.lt_irrefl _ hl

theorem staged_array_prefix_correct {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ]
    [DecidableEq ι] [DecidableEq σ] :
    Statements.StagedArrayPrefixCorrect (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants level rows h input model hm state hin n
  classical
  induction n with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr
    let prior := Schedule.execute constants (stagedArray level rows n) state
    rw [stagedArray, execute_append]
    change Schedule.execute constants (levelArray level rows n) prior (.inr r) = model r
    by_cases he : level r = n
    · have hnew := read_array_model_execution constants
        (Finset.univ : Finset {s : σ // level s = n}).toList Subtype.val
        (fun s => rows s.val) Subtype.val_injective (level_array_frozen level rows h n)
        (Sum.elim input model) prior (fun s => hm s.val) (by
          intro s a ha
          rcases a with a | t
          · exact (execute_input constants (stagedArray level rows n) state a).trans (hin a)
          · exact ih t (by have hl := h s.val t ha; rw [s.property] at hl; exact hl))
        ⟨r, he⟩ (by simp)
      exact hnew
    · have hlow : level r < n := by omega
      have hout := read_array_outside constants
        (Finset.univ : Finset {s : σ // level s = n}).toList Subtype.val (fun s => rows s.val)
        prior (.inr r) (by
          intro s _ hs
          have hr' : r = s.val := Sum.inr_injective hs
          exact he (hr' ▸ s.property))
      exact hout.trans (ih r hlow)

theorem staged_array_correct {R : Type u} [CommRing R]
    {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ]
    [DecidableEq ι] [DecidableEq σ] :
    Statements.StagedArrayCorrect (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants level rows h input model hm n hn state hin r
  exact staged_array_prefix_correct constants level rows h input model hm state hin n r (hn r)

theorem staged_array_counter {ι : Type v} {σ : Type w} {χ : Type z} [Fintype σ] :
    Statements.StagedArrayCounter (ι := ι) (σ := σ) (χ := χ) := by
  intro level rows charge n
  classical
  induction n with
  | zero => simp [stagedArray]
  | succ n ih =>
    rw [stagedArray, List.map_append, List.sum_append, ih]
    have hlevel : ((levelArray level rows n).map charge).sum =
        ∑ r : σ, if level r = n then charge ((rows r).emitAt r) else 0 := by
      simp only [levelArray, readArray, List.map_map, Function.comp_def, Finset.sum_map_toList]
      simpa only [Finset.sum_filter] using
        (Finset.sum_subtype (Finset.univ.filter (fun r => level r = n)) (fun _ => by simp)
          (fun r => charge ((rows r).emitAt r))).symm
    rw [hlevel, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hlt : level r < n
    · have he : level r ≠ n := by omega
      have hs : level r < n + 1 := by omega
      simp [hlt, he, hs]
    · by_cases he : level r = n
      · simp [he]
      · have hs : ¬level r < n + 1 := by omega
        simp [hlt, he, hs]

end MachineProofs.Arithmetic.Proofs
