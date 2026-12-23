module

public import OctonionRank.RankTwenty.KernelTrace

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

def Satisfies (T : Index Γ) (A : Set (Twists Γ)) := ∀ r ∈ A, twist r T = 0

namespace Satisfies
variable {A B : Set (Twists Γ)}

theorem and (h : Satisfies T A) (k : Satisfies T B) : Satisfies T (A ∪ B) :=
  fun _ hr => hr.elim (h _) (k _)

theorem mono (h : Satisfies T A) (k : B ⊆ A) : Satisfies T B :=
  fun _ hr => h _ (k hr)

theorem add (h : Satisfies T A) (k : Satisfies S A) : Satisfies (T+S) A := by
  intro r hr
  rw [twist_add,h _ hr,k _ hr,add_zero]

theorem sub (h : Satisfies T A) (k : Satisfies S A) : Satisfies (T-S) A := by
  intro r hr
  rw [twist_sub,h _ hr,k _ hr,sub_zero]

theorem zero (A : Set (Twists Γ)) : Satisfies 0 A := fun _ _ => rfl

theorem test (h : Satisfies T A) (a : Twists Γ) : Satisfies (twist a T) A := by
  intro r hr
  rw [← twist_mul,mul_comm,twist_mul,h _ hr]
  rfl

theorem additive (A : Set (Twists Γ)) : AdditiveTest (fun T => Satisfies T A) :=
  ⟨zero _,fun h k => h.add k,fun h _ => h.test _⟩

theorem subst {D : Set (Twists Δ)} {f : Δ →+ Γ}
    (h : Satisfies T (send f '' D)) : Satisfies (subst f T) D := by
  intro r hr
  apply LinearMap.ext
  intro p
  rw [twist_apply,subst_apply,map_mul,← twist_apply,h _ (Set.mem_image_of_mem _ hr)]
  rfl

theorem sum {s : Finset ι} {t : ι → Index Γ} (h : ∀ i ∈ s, Satisfies (t i) A) :
    Satisfies (∑ i ∈ s, t i) A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem single : Satisfies T {a} ↔ project T a = 0 := by simp [Satisfies,project_zero]
theorem insert : Satisfies T (Insert.insert a A) ↔ project T a = 0 ∧ Satisfies T A := by
  simp [Satisfies,project_zero]

end Satisfies

end
end OctonionRank.RankTwenty.Hilbert
