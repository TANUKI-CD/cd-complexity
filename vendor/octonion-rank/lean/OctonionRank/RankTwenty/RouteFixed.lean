module

public import OctonionRank.RankTwenty.RouteChain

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
    {P Q R S : System (BaseBoard F) E}
    {L : src F → Module.End F E} {M : dst a b c → Module.End F E}

def AcrossPos (h₂ : (2:F) ≠ 0) (hl : Law a b c) (L : src F → Module.End F E)
    (R P : System (BaseBoard F) E) :=
  Pulls (outward h₂ hl) ahead (19 • de) L (R.induce (placeDst a b c)) (P.induce (placeSrc F))

def AcrossNeg (h₂ : (2:F) ≠ 0) (hl : Law a b c) (M : dst a b c → Module.End F E)
    (P R : System (BaseBoard F) E) :=
  Pulls (inward h₂ hl) behind (19 • (dc-db)) M (P.induce (placeSrc F)) (R.induce (placeDst a b c))

set_option maxHeartbeats 70000 in
theorem compare_fixed (hr : R.Confined (rear a b c)) (hs : S.Confined (rear a b c))
    (hp : P.Confined (front F)) (hq : Q.Confined (front F))
    (hf : AcrossPos h₂ hl L R P ∧ AcrossPos h₂ hl L S Q)
    (hg : AcrossNeg h₂ hl M P R ∧ AcrossNeg h₂ hl M Q S)
    (hc : ∀ z v, L z (M (outward h₂ hl z) v) = v)
    (hc' : ∀ t v, M t (L (inward h₂ hl t) v) = v) :
    FixedComparison h₂ hl R S P Q := by
  intro d
  have ho := through_over (sourceMap F) (targetMap a b c) (correspondence h₂ hl)
  have ht := through_over (targetMap a b c) (sourceMap F) (correspondence h₂ hl).symm
  have hi := identification (E := Maps F) (V := E) (K := rotation)
    (A := ahead) (A' := behind) (L := L) (N := M)
    (d := 19 • de) (b := 19 • (dc-db))
    (minus_rep hr d) (minus_rep hs d) (plus_rep hp d) (plus_rep hq d) ho ht
    (inward_outward h₂ hl) (outward_inward h₂ hl)
    (ahead_grade d) (behind_grade d) hf.1 hf.2 hg.1 hg.2 hc hc'
  exact ⟨hi⟩

theorem confined_boundaries (C : TwoStep (BaseBoard F) E)
    (S : Set (Site (Flag F) (Maps F))) (d : GD) : (C.boundaries S d).Confined S := by
  intro x g u hu
  obtain ⟨v,hv,he⟩ := mem_boundaries.mp hu
  filter_upwards [he,(System.mem_trim.mp hv).2] with y hy hm hn
  rw [← hy,System.act_apply,hm hn,map_zero]

end Tower

end Triality

end
end OctonionRank.RankTwenty.Hilbert
