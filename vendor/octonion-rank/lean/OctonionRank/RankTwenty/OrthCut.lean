module

public import OctonionRank.RankTwenty.OrthRank

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
variable {X ι : Type*} {B : Cone F Γ X σ}
    {U R P : X → Submodule F E} {Q S Y : X → Submodule F V}
    {K : X → E →ₗ[F] V →ₗ[F] F}
    {f : X → Module.Dual F E} {m : X → Module.Dual F V}
    {d k : Γ} {r n : ℕ}

def orth (K : X → E →ₗ[F] V →ₗ[F] F) (U : X → Submodule F E) (Q : X → Submodule F V) :=
  fun t => perpendicular (K t) (U t) (Q t)

theorem PairRegular.subspaces (h : PairRegular B K U Q k) (hP : ∀ t, P t ≤ U t)
    (hY : ∀ t, Y t ≤ Q t) : PairRegular B K P Y k :=
  fun _ _ _ _ _ hu hv => h ⟨hu.1,hu.2.mono fun t ht => hP t ht⟩ ⟨hv.1,hv.2.mono fun t ht => hY t ht⟩

structure CutLine (B : Cone F Γ X σ) (U P : X → Submodule F E)
    (d : Γ) (f : X → Module.Dual F E) : Prop where
  reg : RegularMap B U d f
  onto : ∀ t, images U f t = ⊤
  ker : nulls U f = P

namespace CutLine
variable (h : CutLine B U P d f)
include h

theorem le (t : X) : P t ≤ U t := by rw [← h.ker]; exact inf_le_left

theorem rep (t : X) : ∃ u ∈ U t, f t u = 1 := by
  have he : (1:F) ∈ images U f t := by rw [h.onto]; trivial
  exact he

theorem dim [FiniteDimensional F E] (t : X) :
    finrank F (U t) = finrank F (P t) + 1 := by
  have hr := sub_rank (f t) (U t)
  change finrank F (images U f t) + finrank F (nulls U f t) = _ at hr
  rw [h.onto,finrank_top,finrank_self,h.ker,add_comm] at hr
  exact hr.symm

theorem local_rep (hu : ∀ t, GeneratedAt B U t) (o : X) :
    ∃ u ∈ fibers B U o (-d), ∀ᶠ t in B.near o, f t (u t) = 1 := by
  have hm : (fun _ => (1:F)) ∈ fibers B (images U f) o 0 :=
    ⟨RegV.const _,Eventually.of_forall fun y => by rw [h.onto]; trivial⟩
  obtain ⟨u,hh,he,_⟩ := h.reg.lift hu (r := 1) (fun t => by rw [h.onto,finrank_top,finrank_self]) hm
  rw [zero_sub] at hh
  exact ⟨_,hh,he⟩

end CutLine

theorem CutLine.family [FiniteDimensional F E] {B : Cone F (Degrees ι) X σ}
    {d : Degrees ι} (h : CutLine B U P d f) (hu : Family B U r) :
    Family B P (r-1) := by
  rw [← h.ker]
  apply hu.kernel h.reg
  intro t
  rw [h.ker,← hu.dim t,h.dim,Nat.add_sub_cancel]

end
end OctonionRank.RankTwenty.Hilbert
