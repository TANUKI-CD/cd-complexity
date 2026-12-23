module

public import OctonionRank.RankTwenty.SpinTrace

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

namespace Triality
variable {y : Γ}

abbrev Three := Fin 3
abbrev Left := Three ⊕ Unit
abbrev Right := Unit ⊕ Three

def one (x : Γ) := fun _ : Unit => x
def triple (u v w : Γ) : Three → Γ := ![u,v,w]
def first (x z u v w : Γ) := pairedDegrees (one x) (triple u v w) z
def second (x z u v w : Γ) := pairedDegrees (triple u v w) (one x) z
def twice (D : ι → Γ) := pairedDegrees D D 0

theorem negative (T : Index Γ) (g : Γ) :
    bundle T (-g) = (bundle T g)⁻¹ := by
  rw [← inv_mul_cancel_left (bundle T g) (bundle T (-g)),← bundle_add,add_neg_cancel,
    show bundle T 0 = 1 from Units.ext (by rw [← project_t,t_zero,map_one]; rfl),mul_one]

theorem sum_twice (T : Index Γ) [Fintype ι] (D : ι → Γ) :
    ∑ i, project T (t (twice D i)) = ∑ i, tracePair (bundle T (D i)) := by
  rw [Fintype.sum_sum_type]
  simp only [tracePair,twice,pairedDegrees,Sum.elim_inl,Sum.elim_inr,zero_sub,
    project_t,negative,Finset.sum_add_distrib]

theorem square_twice (T : Index Γ) [Fintype ι] (D : ι → Γ) :
    ∑ i, (project T (t (twice D i)))^2 = ∑ i, traceSquare (bundle T (D i)) := by
  rw [Fintype.sum_sum_type]
  simp only [traceSquare,twice,pairedDegrees,Sum.elim_inl,Sum.elim_inr,zero_sub,
    project_t,negative,Finset.sum_add_distrib]

theorem first_sum (T : Index Γ) (x z u v w : Γ) :
    ∑ i, project T (t (first x z u v w i)) =
      fourSum (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) := by
  rw [Fintype.sum_sum_type]
  simp [first,one,pairedDegrees,triple,fourSum,project_t,bundle_sub,Fin.sum_univ_succ]
  ring

theorem second_sum (T : Index Γ) (x z u v w : Γ) :
    ∑ i, project T (t (second x z u v w i)) =
      otherSum (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) := by
  rw [Fintype.sum_sum_type]
  simp [second,one,pairedDegrees,triple,otherSum,project_t,bundle_sub,Fin.sum_univ_succ]
  ring

theorem first_trace (T : Index Γ) (x z u v w : Γ) :
    ∑ i, project T (t (twice (first x z u v w) i)) =
      tracePair (bundle T u) + tracePair (bundle T v) + tracePair (bundle T w) +
      tracePair (bundle T z / bundle T x) := by
  rw [sum_twice,Fintype.sum_sum_type]
  simp [first,one,pairedDegrees,triple,bundle_sub,Fin.sum_univ_succ]
  ring

theorem first_square (T : Index Γ) (x z u v w : Γ) :
    ∑ i, (project T (t (twice (first x z u v w) i)))^2 =
      traceSquare (bundle T u) + traceSquare (bundle T v) + traceSquare (bundle T w) +
      traceSquare (bundle T z / bundle T x) := by
  rw [square_twice,Fintype.sum_sum_type]
  simp [first,one,pairedDegrees,triple,bundle_sub,Fin.sum_univ_succ]
  ring

theorem second_trace (T : Index Γ) (x z u v w : Γ) :
    ∑ i, project T (t (twice (second x z u v w) i)) =
      tracePair (bundle T x) + tracePair (bundle T z / bundle T u) +
      tracePair (bundle T z / bundle T v) + tracePair (bundle T z / bundle T w) := by
  rw [sum_twice,Fintype.sum_sum_type]
  simp [second,one,pairedDegrees,triple,bundle_sub,Fin.sum_univ_succ]
  ring

end Triality

end
end OctonionRank.RankTwenty.Hilbert
