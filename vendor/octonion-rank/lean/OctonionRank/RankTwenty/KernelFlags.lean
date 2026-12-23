module

public import OctonionRank.RankTwenty.KernelFamily

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

namespace Geometry
variable (e : Geometry B W p q x z u v w)
include e

theorem flagA : HasLines B (nextKernel ∘ q) (first x z u v w) :=
  e.pLine.pair e.lines (regular_pair e.qPoint e.rq e.p_le)
    (fun o => perfect_first (e.flag o)) (next_family e.qPoint e.rq).gen

theorem flagA' : HasLines B (prevKernel ∘ p) (first z x u v w) :=
  e.qLine.pair e.lines (regular_flip e.pPoint e.rp e.q_le)
    (fun o => perfect_first_flip (e.flag o)) (prev_family e.pPoint e.rp).gen

theorem flagB : HasLines B (prevKernel ∘ q) (second x z u v w) :=
  e.lines.pair e.pLine (regular_flip e.qPoint e.rq (fun o => (e.flag o).right))
    (fun o => perfect_second (e.flag o)) (prev_family e.qPoint e.rq).gen

theorem flagC : HasLines B (nextKernel ∘ p) (second z x u v w) :=
  e.lines.pair e.qLine (regular_pair e.pPoint e.rp (fun o => (e.flag o).left))
    (fun o => perfect_third (e.flag o)) (next_family e.pPoint e.rp).gen

theorem allA : HasLines B (fun _ => (⊤ : Space F)) (twice (first x z u v w)) :=
  extend_polar e.flagA (fun o => next_singular (e.qPoint o).1) (fun o => next_dim (e.qPoint o))

theorem allA' : HasLines B (fun _ => (⊤ : Space F)) (twice (first z x u v w)) :=
  extend_polar e.flagA' (fun o => prev_singular (e.pPoint o).1) (fun o => prev_dim (e.pPoint o))

theorem allB : HasLines B (fun _ => (⊤ : Space F)) (twice (second x z u v w)) :=
  extend_polar e.flagB (fun o => prev_singular (e.qPoint o).1) (fun o => prev_dim (e.qPoint o))

theorem allC : HasLines B (fun _ => (⊤ : Space F)) (twice (second z x u v w)) :=
  extend_polar e.flagC (fun o => next_singular (e.pPoint o).1) (fun o => next_dim (e.pPoint o))

end Geometry

section
variable [DecidableEq ι] [Finite σ] [Finite ι] [IsAlgClosed F]

theorem eight {ρ : Type*} [Fintype ρ] {a : ρ → Degrees ι} (hb : B.Complete)
    (ha : HasLines B (fun _ => (⊤ : Space F)) a) :
    linSum B.polyIndex a = 8 := by
  have h := ha.constant hb ⊤ (fun _ => rfl) (r := 8) (by
    rw [finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin])
  norm_num at h
  exact h

namespace Geometry
variable (e : Geometry B W p q x z u v w)
include e

theorem spin (hb : B.Complete) (hd : u+v+w = x+z) : SpinEq B.polyIndex x z u v w := by
  refine ⟨hd,eight hb e.allA,?_,eight hb e.allB,eight hb e.allC⟩
  have he : Fintype.card (Left ⊕ Left) = 8 := by simp [Left,Three]
  have ha := e.allA.square hb (by rw [finrank_fintype_fun_eq_card,Fintype.card_fin,he])
  rw [he] at ha
  norm_num only [Nat.cast_ofNat] at ha
  exact ha

theorem pair (hb : B.Complete) (hd : u+v+w = x+z)
    (g : Geometry B U q r z y (u+d) (v+d) (w+d))
    (hy : bundle B.polyIndex y = bundle B.polyIndex x * (bundle B.polyIndex d)^3) :
    PairEq B.polyIndex x z u v w d y := by
  exact ⟨e.spin hb hd,g.flagA'.same hb e.flagB,eight hb g.allA',hy⟩

end Geometry
end

end Triality

end
end OctonionRank.RankTwenty.Hilbert
