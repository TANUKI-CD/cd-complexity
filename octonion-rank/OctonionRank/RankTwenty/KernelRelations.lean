module

public import OctonionRank.RankTwenty.IndexRelations

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

namespace Triality
variable {y : Γ}

def linearSum [Fintype ι] (D : ι → Γ) := ∑ i, t (D i)
def squaredSum [Fintype ι] (D : ι → Γ) := ∑ i, t (D i)^2

def relations (x z u v w : Γ) : Set (Twists Γ) :=
  {linearSum (twice (first x z u v w))-8, squaredSum (twice (first x z u v w))-8,
    linearSum (twice (second x z u v w))-8,linearSum (twice (second z x u v w))-8}

def pairRelations (x z u v w d y : Γ) : Set (Twists Γ) :=
  insert (linearSum (first y z (u+d) (v+d) (w+d)) - linearSum (second x z u v w))
    (insert (linearSum (twice (first y z (u+d) (v+d) (w+d))) - 8)
      (insert (t y - t x * t d ^ 3) (relations x z u v w)))

theorem linear_project (T : Index Γ) [Fintype ι] (D : ι → Γ) :
    project T (linearSum D) = linSum T D := by rw [linearSum,map_sum,linSum]

theorem square_project (T : Index Γ) [Fintype ι] (D : ι → Γ) :
    project T (squaredSum D) = sqSum T D := by simp only [squaredSum,map_sum,map_pow,sqSum]

theorem satisfies_iff (hd : u+v+w=x+z) : Satisfies T (relations x z u v w) ↔ SpinEq T x z u v w := by
  simp only [relations,Satisfies.insert,Satisfies.single,map_sub,linear_project,square_project,
    map_ofNat,sub_eq_zero]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨hd,a,b,c,d⟩,fun t => ⟨t.a,t.a₂,t.b,t.c⟩⟩

theorem pair_iff (hd : u+v+w=x+z) :
    Satisfies T (pairRelations x z u v w d y) ↔ PairEq T x z u v w d y := by
  rw [pairRelations,Satisfies.insert,Satisfies.insert,Satisfies.insert,satisfies_iff hd]
  simp only [map_sub,linear_project,map_ofNat,sub_eq_zero,map_mul,map_pow,project_t]
  refine ⟨fun ⟨a,b,c,h⟩ => ⟨h,a,b,Units.ext ?_⟩,fun h => ⟨h.image,h.ambient,?_,h.toSpinEq⟩⟩
  · simpa using c
  simpa using congrArg Units.val h.change

theorem send_relations (f : Γ →+ Δ) (x z u v w : Γ) :
    send f '' relations x z u v w = relations (f x) (f z) (f u) (f v) (f w) := by
  simp only [relations,linearSum,squaredSum,Set.image_insert_eq,Set.image_singleton,map_sum,map_sub,
    map_ofNat,map_pow,send_t]
  simp [twice,first,second,pairedDegrees,triple,one,Fintype.sum_sum_type,Fin.sum_univ_succ]

theorem send_pair (f : Γ →+ Δ) (x z u v w d y : Γ) :
    send f '' pairRelations x z u v w d y =
      pairRelations (f x) (f z) (f u) (f v) (f w) (f d) (f y) := by
  simp only [pairRelations,Set.image_insert_eq,send_relations,linearSum,map_sub,map_sum,map_ofNat,
    map_pow,map_mul,send_t]
  simp [twice,first,second,pairedDegrees,triple,one,Fintype.sum_sum_type,Fin.sum_univ_succ]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
