module

public import OctonionRank.RankTwenty.RouteFixed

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

open CyclicTest
variable {a b c : Factors F}
variable {t s r : Node F}

open TwoStep
variable {h₂ : (2:F) ≠ 0} {hl : Law a b c}
  {P R : TwoStep (BaseBoard F) E} {d : GD}
  {L : src F → ParityMap F E} {M : dst a b c → ParityMap F E}

theorem compare_chain
    (hf : TwoStep.Moves (outward h₂ hl) ahead (19 • de) L
      (R.induce (placeDst a b c)) (P.induce (placeSrc F)))
    (hg : TwoStep.Moves (inward h₂ hl) behind (19 • (dc-db)) M
      (P.induce (placeSrc F)) (R.induce (placeDst a b c)))
    (he : ahead d = d) (he' : behind d = d)
    (hc : ∀ z v, (L z).even ((M (outward h₂ hl z)).even v) = v)
    (hc' : ∀ t v, (M t).even ((L (inward h₂ hl t)).even v) = v) :
    FixedComparison h₂ hl (R.cycles (rear a b c)) (R.boundaries (rear a b c) d)
      (P.cycles (front F)) (P.boundaries (front F) d) := by
  have H := induced_homology (C := R) (T := P) (dst_region hl) (src_region F)
    (fun y => (outward_regular h₂ hl y).tendsto) hf he
  have J := induced_homology (C := P) (T := R) (src_region F) (dst_region hl)
    (fun y => (inward_regular h₂ hl y).tendsto) hg he'
  exact compare_fixed (L := fun z => (L z).even) (M := fun t => (M t).even)
    (confined_cycles _ _) (confined_boundaries _ _ _) (confined_cycles _ _) (confined_boundaries _ _ _)
    H J hc hc'

theorem local_comparison (h₂ : (2:F) ≠ 0) (hl : Law a b c) : LocalComparison h₂ hl := by
  have hf := go_moves h₂ hl
  have hg := back_moves h₂ hl
  constructor
  · exact compare_chain hf hg ahead_period behind_period
      (fun z => (go_back h₂ hl z).1) (fun t => (back_go h₂ hl t).1)
  exact compare_chain (R := (diagram19 a b c).flip) (P := (diagram19 c a b).flip)
    (L := fun z => (goMap h₂ hl z).flip) (M := fun t => (backMap h₂ hl t).flip)
    hf.flip hg.flip (map_zero _) (map_zero _)
    (fun z => (go_back h₂ hl z).2) (fun t => (back_go h₂ hl t).2)

theorem cyclic_comparison [IsAlgClosed F] (h₂ : (2:F) ≠ 0) (hl : Law a b c) (hm : Floor a b c 10) :
    ComparisonGoal a b c :=
  (local_comparison h₂ hl).global hm

theorem dense_exclusion [IsAlgClosed F] (h₂ : (2:F) ≠ 0)
    (hl : Law a b c) (hm : Floor a b c 10) : False :=
  exclude_of_comparison h₂ (fun _ _ _ => cyclic_comparison h₂) hl hm

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
