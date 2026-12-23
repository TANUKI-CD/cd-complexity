module

public import OctonionRank.RankTwenty.RowRealized

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
namespace Triality
open Cone Board
namespace Tower


def homologyIndex (a b c : Factors F) : Edge D :=
  eulerEdges (x+z) (rowChain (flags F) frame a b c (x+z))
    (domain (radicals W frame) (allMaps (Vec 8 F) frame))

theorem homology_residue [IsAlgClosed F] (h₂ : (2:F) ≠ 0) (a b c : Factors F) :
    (homologyIndex a b c).residue =
      twist (rows (u,0) (v,0) (w,0) (0,1)) (freeValue F) := by
  have he := (oriented F).row_residue (flag_closed h₂) a b c
  exact he

theorem homology_number [IsAlgClosed F] (h₂ : (2:F) ≠ 0) (a b c : Factors F) :
    twist (relative (u,0) (v,0) (w,0))
      (homologyIndex a b c).residue (marker (x,0) (z,0) (u,0) (v,0) (w,0)) = -1761 := by
  rw [homology_residue h₂,← twist_mul,mul_comm]
  exact free_number h₂

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
