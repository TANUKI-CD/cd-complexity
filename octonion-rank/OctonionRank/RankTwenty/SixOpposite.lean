module

public import OctonionRank.RankTwenty.SixBShape

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


def conjugateSpace (W : Space F) : Space F := W.comap conjEquiv.toLinearMap

theorem mem_conjugateSpace : u ∈ conjugateSpace W ↔ conjEquiv u ∈ W := Iff.rfl

theorem conjugate_mem : conjEquiv u ∈ conjugateSpace W ↔ u ∈ W := by
  rw [mem_conjugateSpace,conj_twice]

theorem conjugate_cut (a : Factors F) (I : LabelSet) :
    cutBy (pull a conjEquiv) I = conjugateSpace (cutBy a I) := by
  ext u
  rw [cutBy_mem,mem_conjugateSpace,cutBy_mem,supp_pull]

theorem conjugate_used (a : Factors F) (W : Space F) :
    used (pull a conjEquiv) (conjugateSpace W) = used a W := by
  ext i
  rw [mem_used,mem_used]
  constructor
  · rintro ⟨u,hu,hn⟩
    exact ⟨_,mem_conjugateSpace.mp hu,hn⟩
  rintro ⟨u,hu,hn⟩
  exact ⟨_,conjugate_mem.mpr hu,by rwa [pull_apply,conj_twice]⟩

theorem conjugate_group (a : Factors F) (W : Space F) (i : Labels) :
    group (pull a conjEquiv) (conjugateSpace W) i = group a W i := by
  ext j
  rw [mem_group,mem_group,conjugate_used]
  apply and_congr_right
  intro _
  constructor
  · intro h
    ext u
    have hh := (SetLike.ext_iff.mp h) (conjEquiv u)
    simp only [Submodule.mem_inf,conjugate_mem,mem_ker,pull_apply,conj_twice] at hh
    exact hh
  intro h
  ext u
  exact SetLike.ext_iff.mp h (conjEquiv u)

theorem conjugate_proj (a : Factors F) (W : Space F) (G : LabelSet) :
    projDim (pull a conjEquiv) (conjugateSpace W) G = projDim a W G := by
  unfold projDim
  suffices he : (conjugateSpace W).map (evaluate (pull a conjEquiv) G) =
      W.map (evaluate a G) by rw [he]
  ext d
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,mem_conjugateSpace.mp hu,rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨_,conjugate_mem.mpr hu,by
    funext i
    change pull a conjEquiv i (conjEquiv u) = a i u
    rw [pull_apply,conj_twice]⟩

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem opposite :
    ∃ y, NullFlag Z y x ∧
    SixCut (pull c conjEquiv) (pull b conjEquiv) (pull a conjEquiv)
      (conjEquiv x) (conjEquiv y) I s (conjugateSpace Z) (conjugateSpace W) ∧
      (conjEquiv y ∈ conjugateSpace W ↔ z ∈ Z) := by
  obtain ⟨y,f⟩ := nullFlag_of_next h.flag.first h.right h.pair.dimZ
  have hw : cutBy (pull c conjEquiv) I = conjugateSpace Z := by rw [conjugate_cut,h.Zdef]
  have hv : cutBy (pull a conjEquiv) I = conjugateSpace W := by rw [conjugate_cut,h.Wdef]
  refine ⟨y,f,⟨h.six.reverse,hw,hv,by rw [conjugate_used,h.Z_full],
    ⟨f.last.conj,f.first.conj,?_,?_,by rw [← hw]; exact h.six.reverse.dimW⟩⟩,?_⟩
  · intro u hu
    have he := conj_mem_prev.mpr (f.right (mem_conjugateSpace.mp hu))
    rwa [conj_twice] at he
  · intro u hu
    have he := conj_mem_next.mpr (f.left (mem_conjugateSpace.mp hu))
    rwa [conj_twice] at he
  rw [conjugate_mem,h.flag.space,f.space]
  exact ⟨fun hu => ⟨hu.2,h.flag.product⟩,fun hu => ⟨f.product,hu.1⟩⟩

theorem opposite_large (hz : z ∉ Z) :
    ∃ i ∈ used c Z, 3 ≤ (group c Z i).card ∧ 2 ≤ projDim a W (group c Z i) := by
  obtain ⟨_,_,h',he⟩ := h.opposite
  obtain ⟨i,g⟩ := h'.B_some
  have h₁ := g.active
  have h₂ := h'.B_group_three (fun hm => hz (he.mp hm)) g
  have h₃ := h'.B_group_rank (fun hm => hz (he.mp hm)) g
  rw [conjugate_used] at h₁
  rw [conjugate_group] at h₂ h₃
  rw [conjugate_proj] at h₃
  exact ⟨i,h₁,h₂,h₃⟩


end SixCut

end
end OctonionRank.RankTwenty
