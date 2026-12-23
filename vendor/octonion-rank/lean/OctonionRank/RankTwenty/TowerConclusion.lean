module

public import OctonionRank.RankTwenty.TowerCuts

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


variable {a b c : Factors F} [IsAlgClosed F] {l m : ℤ}

theorem tested_positive (h₂ : (2:F) ≠ 0) (hl : Law a b c) (hm : Floor a b c 10)
    (hr : Related (backward a b c) (forward c a b))
    (hw : Edge.Window (forward a b c) l m) :
    Tested (Edge.positive (forward a b c) l m +
      CyclicTest.turn rotateIndex translation (Edge.positive (forward c a b) l m))
      (x,0) (z,0) (u,0) (v,0) (w,0) (-1761) := by
  have he := (valid h₂ hl hm).error hw
  have hh : ((forward a b c).1 - (forward a b c).2).residue =
      twist (rows (u,0) (v,0) (w,0) (0,1)) (freeValue F) := homology_residue h₂ a b c
  have hn : Edge.negative (forward a b c) l m =
      -CyclicTest.turn rotateIndex translation (Edge.positive (forward c a b) l m) := by
    rw [comparison h₂ hl]
    exact hr.negative _ _
  rw [hh,hn,sub_neg_eq_add] at he
  exact tested_remainder (tested_free (free_verified h₂)) he

theorem contradiction_of_related (h₂ : (2:F) ≠ 0) (hl : Law a b c) (hm : Floor a b c 10)
    (ha : Related (backward a b c) (forward c a b))
    (hb : Related (backward b c a) (forward a b c))
    (hc : Related (backward c a b) (forward b c a)) : False := by
  have h := valid h₂ hl hm
  have h' := valid h₂ hl.rot hm.rot
  have h'' := valid h₂ hl.rot.rot hm.rot.rot
  obtain ⟨n,h₁,h₂',h₃⟩ := (h.eventual.and (h'.eventual.and h''.eventual)).exists
  have hd : (u,(0:ℤ))+(v,0)+(w,0)=(x,0)+(z,0) := congrArg (Edge.incl D) det
  have ht := ((h.pair (-n) n).add (h'.pair (-n) n)).add (h''.pair (-n) n)
  have he := ((pair_iff hd).mp (ht.test (relative (u,0) (v,0) (w,0)))).pairIndex
  exact cycle (h.polynomial _ _) (h'.polynomial _ _) (h''.polynomial _ _)
    (h.integral _ _) (h'.integral _ _) (h''.integral _ _) moves moveVector he
    (tested_positive h₂ hl hm ha h₁)
    (tested_positive h₂ hl.rot hm.rot hb h₂')
    (tested_positive h₂ hl.rot.rot hm.rot.rot hc h₃)

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
