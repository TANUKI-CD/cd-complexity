module

public import OctonionRank.RankTwenty.SystemInduce

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y : Type*} {e : Y → X} {y : Y} {P Q : System B E} {S : Set X}

theorem Presented.induce (hp : Presented P Q S) (e : Y → X) :
    Presented (P.induce e) (Q.induce e) (e ⁻¹' S) := by
  refine ⟨hp.top.induce e,hp.bot.induce e,?_,?_⟩
  · rintro y g _ ⟨u,hu,he⟩
    exact ⟨_,hp.le _ _ hu,he⟩
  intro y hy
  funext g
  apply Submodule.ext
  intro w
  rw [System.mem_induce,System.mem_induce,hp.supp (e y) hy]

namespace System
def Confined (P : System B E) (S : Set X) :=
  ∀ ⦃x g u⦄, u ∈ P x g → Off B x S u

theorem Confined.sub (hp : P.Confined S) (hl : Q ≤ P) : Q.Confined S :=
  fun _ _ _ hu => hp (hl _ _ hu)

theorem Confined.shift (hp : P.Confined S) (d : Γ) : (P.shift d).Confined S :=
  fun _ _ _ hu => hp hu

theorem Confined.size_eq (hp : P.Confined S) (hm : P.models M) (g : Γ) :
    size (push (composeMap F E (Subtype.val : S → X)) M) g = size M g := by
  let φ := composeMap F E (Subtype.val : S → X)
  have hi : Function.Injective (φ.comp (M g).subtype) := by
    intro u v he
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · exact congrFun he ⟨x,hx⟩
    exact (Cone.at_point (hp (hm.mem u.2 x)) hx).trans
      (Cone.at_point (hp (hm.mem v.2 x)) hx).symm
  have he := (LinearEquiv.ofInjective _ hi).finrank_eq.symm
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  exact congrArg (Int.ofNat) he

end System

section
variable {D : Cone F (Degrees ι) X σ} {R U : System D E} {H : Set X}
    [Finite ι] [DecidableEq ι] [Finite σ] [IsAlgClosed F]

theorem System.Confined.chi (hc : R.Confined S) (hr : R.Coherent)
    (hd : D.Complete) (hs : (D.sectionAtSet S).Complete) :
    (R.induce (Subtype.val : S → X)).chi = R.chi := by
  obtain ⟨M,hm,he⟩ := hr
  have ht := (he.induce hm.stable (Subtype.val : S → X)).extension hs
    (hm.push (System.induced _ _))
  rw [funext (hc.size_eq he)] at ht
  exact ht.unique (he.extension hd hm)

theorem Presented.induce_delta (hp : Presented R U H) (hc : R.Confined S)
    (hd : D.Complete) (hs : (D.sectionAtSet S).Complete) :
    (R.induce (Subtype.val : S → X)).delta (U.induce (Subtype.val : S → X)) = R.delta U := by
  rw [System.delta,System.delta,hc.chi hp.top hd hs,(hc.sub hp.le).chi hp.bot hd hs]
end

end
end OctonionRank.RankTwenty.Hilbert
