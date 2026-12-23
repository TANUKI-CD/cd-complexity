module

public import OctonionRank.RankTwenty.BoardSwap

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

def bothKeep (p : Site X (Punctured E)) : Site X E := (keep p.1,p.2)

theorem full_part (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    OpenPart ((B.wide a).wide a) ((B.entire a).entire a) bothKeep := by
  refine ⟨?_,?_,?_⟩
  · unfold entire wide extend along
    congr 1
    funext i
    rcases i with ((i|i)|i) <;> rfl
  · intro y z he
    have hp : keep y.1 = keep z.1 := congrArg (Prod.fst (β := E)) he
    exact Prod.ext ((affine_part B a).inj hp) (Subtype.ext (congrArg Prod.snd he))
  intro y
  have h := ((B.wide a).extend_base a Prod.fst Prod.snd).tendsto (bothKeep y)
  have h₁ := h.eventually (wide_near B a (keep y.1) y.1.2.2)
  have h₂ := wide_near (B.wide a) a (bothKeep y) y.2.2
  exact (h₁.and h₂).mono fun p hp => ⟨((p.1.1,⟨p.1.2,hp.1⟩),⟨p.2,hp.2⟩),rfl⟩

theorem full_covers [DecidableEq ι] (B : Cone F (Degrees ι) X σ) (a : Basis α F E) :
    OpenPart.Covers ((B.wide a).wide a) bothKeep := by
  intro p hp
  obtain ⟨h₂,h⟩ := wide_visible hp
  exact ⟨((p.1.1,⟨p.1.2,(wide_visible h).1⟩),⟨p.2,h₂⟩),rfl⟩

def full (P : System ((B.wide a).wide a) V) := P.active (full_part B a)

theorem full_coherent (hp : P.Coherent) : (full P).Coherent :=
  hp.active _

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

omit [Finite ι] [Finite σ] [IsAlgClosed F] in
theorem full_complete (hb : B.Complete) (a : Basis α F E) :
    ((B.entire a).entire a).Complete := entire_complete (entire_complete hb a) a

theorem full_extension (hp : P.models M) (hm : FinGen (((B.wide a).wide a).action V) M)
    (hb : B.Complete) : Extension (series (size M)) (full P).chi :=
  (full_part B a).extension hp hm (full_complete hb a) (full_covers B a)

theorem full_symm (hp : P.Coherent) (hb : B.Complete) :
    (full (mirror P)).chi = subst (reflectDegree ι).toAddMonoidHom (full P).chi := by
  obtain ⟨M,hm,he⟩ := hp
  have h₁ := full_extension he hm hb
  have h₂ := full_extension (he.renamed (reflect_board B a)) (hm.renameModel (reflect_board B a)) hb
  apply h₂.poly.unique (h₁.poly.subst _)
  obtain ⟨d,hd⟩ := eventually_atTop.mp h₁.agree
  have ha : ∀ᶠ g in atTop, d ≤ reflectDegree ι g := by
    filter_upwards [eventually_ge_atTop (reflectDegree ι d)] with g hg i
    have hi := hg (reflectIndex ι Unit i)
    change d (reflectIndex ι Unit (reflectIndex ι Unit i)) ≤ _ at hi
    rw [reflect_involution ι Unit i] at hi
    exact hi
  unfold TailZero
  filter_upwards [h₂.agree,ha] with g hg he
  rw [value_sub,hg,value_subst,AddEquiv.coe_toAddMonoidHom,hd _ he,series_value,series_value,
    size_renameModel]
  exact sub_self _

end Board

end
end OctonionRank.RankTwenty.Hilbert
