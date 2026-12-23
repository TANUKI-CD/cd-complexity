module

public import OctonionRank.RankTwenty.SectionPresented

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

open Hilbert.System
variable {C : TwoStep ((B.wide a).wide a) V} {S : Set (Site X E)}
   {d : Degrees ι} {r s : Grid ι}


theorem present_full (h : Presented P Q S) :
    Presented (full P) (full Q) (bothKeep ⁻¹' S) := h.active _

theorem present_mirror (h : Presented P Q S) :
    Presented (mirror P) (mirror Q) (reflectPoint X E ⁻¹' S) := by
  refine ⟨mirror_coherent h.top,mirror_coherent h.bot,?_,?_⟩
  · intro y g u hu
    exact mem_mirror.mpr (h.le _ _ (mem_mirror.mp hu))
  intro y hy
  funext g
  apply Submodule.ext
  intro u
  rw [mem_mirror,mem_mirror,h.supp _ hy]

def start (y : X × Punctured E) : Site X E := (keep y,0)
def finish (y : X × Punctured E) : Site X E := (reflectPoint X E) (start y)

theorem present_first [Finite α] (h : Presented P Q S) (c : ℤ) :
    Presented (P.fixed c).live (Q.fixed c).live (start ⁻¹' S) :=
  (h.fixed c).active _

theorem present_second [Finite α] (h : Presented P Q S) (b : ℤ) :
    Presented ((mirror P).fixed b).live ((mirror Q).fixed b).live (finish ⁻¹' S) :=
  present_first (present_mirror h) b

theorem delta_first (d : Degrees ι) (P Q : System ((B.wide a).wide a) V) (c : ℤ) :
    (edges d P - edges d Q).1 c = subst (plus d) ((P.fixed c).live.delta (Q.fixed c).live) := rfl

theorem delta_second (d : Degrees ι) (P Q : System ((B.wide a).wide a) V) (b : ℤ) :
    (edges d P - edges d Q).2 b = twist (t (b • d,0)) (subst (enlarge ι).toAddMonoidHom
      (((mirror P).fixed b).live.delta ((mirror Q).fixed b).live)) := rfl


variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]


theorem plane_order (hp : Presented P Q S) (hb : B.Complete)
    (hs : ∀ D, D ⊆ bothKeep ⁻¹' S → ((B.entire a).entire a).Closed D →
      Order (((B.entire a).entire a).sectionAtSet D).polyIndex 5) (d : Degrees ι) :
    Order (planeIndex d P - planeIndex d Q) 5 := by
  have e := present_full hp
  exact (order_of_support (full_complete hb a) 5 hs e.top e.bot e.le e.supp).subst (joint d)

theorem first_relations (hp : Presented P Q S) (hb : B.Complete)
    (d : Degrees ι) {L : Set (Twists (Degrees ι × ℤ))}
    (hs : ∀ D, D ⊆ start ⁻¹' S → (B.entire a).Closed D →
      Satisfies ((B.entire a).sectionAtSet D).polyIndex (send (plus d) '' L)) (c : ℤ) :
    Satisfies ((edges d P - edges d Q).1 c) L := by
  have e := present_first hp c
  rw [delta_first]
  exact Satisfies.subst (System.reduce (entire_complete hb a) (Satisfies.additive _)
    hs e.top e.bot e.le e.supp)

end Board

end
end OctonionRank.RankTwenty.Hilbert
