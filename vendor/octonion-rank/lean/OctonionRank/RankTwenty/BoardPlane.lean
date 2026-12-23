module

public import OctonionRank.RankTwenty.RowGenerators

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}


theorem both_projection (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    Projection B ((B.entire a).entire a) (ground ∘ bothKeep)
      (fun i => Sum.inl (Sum.inl i)) (groundDeg ι) := ⟨fun _ => rfl,fun _ => rfl⟩

variable [Finite α]

theorem both_first (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (o : Site X (Punctured E)) :
    RegV ((B.entire a).entire a) o (place 0 1 0) (firstVec ∘ bothKeep) := by
  rw [(full_part B a).induced]
  exact (first_regular B a (bothKeep o)).along

theorem both_second (B : Cone F (Degrees ι) X σ) (a : Basis α F E) (o : Site X (Punctured E)) :
    RegV ((B.entire a).entire a) o (place 0 0 1) (secondVec ∘ bothKeep) := by
  rw [(full_part B a).induced]
  exact (second_regular B a (bothKeep o)).along

end Board

end
end OctonionRank.RankTwenty.Hilbert
