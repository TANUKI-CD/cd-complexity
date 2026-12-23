module

public import OctonionRank.RankTwenty.NullFlag

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- The spaces shortened by the support of an input of weight six. -/
def cutBy (a : Factors F) (I : LabelSet) := (evaluate a Iᶜ).ker

theorem cutBy_used (a : Factors F) (I : LabelSet) : used a (cutBy a I) ⊆ I := ker_on_compl _ _

theorem cutBy_mem : u ∈ cutBy a I ↔ supp a u ⊆ I :=
  ⟨fun h => (supp_subset h).trans (cutBy_used _ _),ker_of_subset⟩

theorem cutBy_dim (a : Factors F) (I : LabelSet) :
    localRank a Iᶜ + finrank F (cutBy a I) = 8 := localRank_add8 a Iᶜ

theorem conj_used_cut (a : Factors F) (I : LabelSet) :
    used (pull a conjEquiv) (cutBy (pull a conjEquiv) I) = used a (cutBy a I) := by
  ext i
  rw [mem_used,mem_used]
  constructor
  · rintro ⟨u,hu,hn⟩
    rw [cutBy_mem,supp_pull] at hu
    exact ⟨_,cutBy_mem.mpr hu,hn⟩
  · rintro ⟨u,hu,hn⟩
    refine ⟨conjEquiv u,?_,by rwa [pull_apply,conj_twice]⟩
    rwa [cutBy_mem,supp_pull,conj_twice,← cutBy_mem]

structure Six (a b c : Factors F) (x : Vec 8 F) (I : LabelSet) : Prop where
  law : Law a b c
  two : (2 : F) ≠ 0
  floor : Floor a b c 6
  point : Point x
  supp_eq : supp b x = Iᶜ
  card : I.card = 13

namespace Six
variable (h : Six a b c x I)
include h

theorem reverse : Six (pull c conjEquiv) (pull b conjEquiv) (pull a conjEquiv) (conjEquiv x) I :=
  ⟨h.law.rot.rot.rev,h.two,h.floor.rot.rot.rev,h.point.conj,
    by rw [supp_pull,conj_twice,h.supp_eq],h.card⟩

theorem left : cutBy a I ≤ prevKernel x := by
  rw [cutBy,← h.supp_eq]
  exact fun _ hu => h.law.rot.kerC hu

theorem right : cutBy c I ≤ nextKernel x := by
  rw [cutBy,← h.supp_eq]
  exact fun _ hu => h.law.rot.kerB hu

theorem six : Iᶜ.card = 6 := by have := h.card; have := card19 I; omega

theorem silent : x ∈ (evaluate b I).ker := by
  have hm := ker_of_subset h.supp_eq.le
  rwa [compl_compl] at hm

variable [Infinite F]

theorem ranks : localRank a Iᶜ = 5 ∧ localRank c Iᶜ = 5 := by
  have hh := h.law.rot.six_ranks h.two h.point (by rw [h.supp_eq,h.six])
  rw [h.supp_eq] at hh
  exact hh.symm

theorem dimW : finrank F (cutBy a I) = 3 := by
  have hh := cutBy_dim a I
  rw [h.ranks.1] at hh
  omega

theorem dimZ : finrank F (cutBy c I) = 3 := by
  have hh := cutBy_dim c I
  rw [h.ranks.2] at hh
  omega

theorem paired : ShortPair a c (cutBy a I) (cutBy c I) I (used a (cutBy a I)) :=
  ⟨(prev_singular h.point.1).restrict h.left,(next_singular h.point.1).restrict h.right,
    h.dimW,h.dimZ,rfl,cutBy_used _ _,cutBy_used _ _,h.card,h.floor.first,h.floor.third,
    h.law.cap2,h.law.rot.rot.cap2⟩

theorem flag : ∃ z, NullFlag (cutBy a I) x z := nullFlag_of_prev h.point h.left h.dimW

end Six

/-- Data needed on one side of the cut. -/
structure SixCut (a b c : Factors F) (x z : Vec 8 F) (I s : LabelSet) (W Z : Space F) : Prop where
  six : Six a b c x I
  Wdef : cutBy a I = W
  Zdef : cutBy c I = Z
  active : used a W = s
  flag : NullFlag W x z

namespace SixCut
variable (h : SixCut a b c x z I s W Z)
include h

theorem sub : s ⊆ I := by rw [← h.active,← h.Wdef]; exact cutBy_used _ _

theorem right : Z ≤ nextKernel x := h.Zdef.ge.trans h.six.right

theorem rankB : localRank b s = 7 := (h.flag.rankB h.six.law h.active.le).2.mpr
  (ker_mono _ h.sub h.six.silent)

theorem Bdim : projDim b (prevKernel z) s = 3 := by
  have hh := h.flag.localB h.six.law h.active.le
  rw [h.rankB] at hh
  omega

theorem Crank : 7 ≤ localRank c s := (h.flag.rankC h.six.law h.active.le).1

theorem Cdim : projDim c (nextKernel x) s + 4 = localRank c s :=
  h.flag.localC h.six.law h.active.le

variable [Infinite F]

theorem pair : ShortPair a c W Z I s := by
  have hh := h.six.paired
  rwa [h.Wdef,h.Zdef,h.active] at hh

theorem one (hc : localRank c s = 7) :
    matchDim a c W (nextKernel x) s ≤ 1 :=
  h.pair.one_of h.right (by have := h.Cdim; omega)

theorem Bmax : matchDim a b W (prevKernel z) s ≤ 3 :=
  (matchDim_proj _ _ h.active).trans h.Bdim.le

theorem Cmax : matchDim a c W (nextKernel x) s + 4 ≤ localRank c s :=
  (Nat.add_le_add_right (matchDim_proj _ _ h.active) _).trans h.Cdim.le

theorem lower : 6 + 3 * localRank c s ≤
    matchDim a b W (prevKernel z) s + matchDim a c W (nextKernel x) s + 2 * s.card := by
  have hh := h.flag.koszul h.six.law h.six.two h.active
  rw [h.rankB] at hh
  omega

theorem twelve : 12 ≤ s.card := by
  have := h.lower
  have := h.Bmax
  have := h.Cmax
  have := h.Crank
  by_cases hc : localRank c s = 7
  · have := h.one hc
    omega
  omega

theorem twelve_options (hn : s.card = 12) :
    2 ≤ matchDim a b W (prevKernel z) s ∧
    (localRank c s = 7 ∨ 3 ≤ matchDim a c W (nextKernel x) s) := by
  have := h.lower
  have := h.Bmax
  have := h.Cmax
  have := h.Crank
  by_cases hc : localRank c s = 7
  · have := h.one hc
    omega
  omega

end SixCut

theorem Six.cut [Infinite F] (h : Six a b c x I) :
    ∃ z, SixCut a b c x z I (used a (cutBy a I)) (cutBy a I) (cutBy c I) := by
  obtain ⟨z,hz⟩ := h.flag
  exact ⟨z,h,rfl,rfl,rfl,hz⟩

theorem Six.twelve [Infinite F] (h : Six a b c x I) : 12 ≤ (used a (cutBy a I)).card := by
  obtain ⟨_,hh⟩ := h.cut
  exact hh.twelve

theorem Six.twelve_both [Infinite F] (h : Six a b c x I) :
    12 ≤ (used a (cutBy a I)).card ∧ 12 ≤ (used c (cutBy c I)).card := by
  have hh := h.reverse.twelve
  rw [conj_used_cut] at hh
  exact ⟨h.twelve,hh⟩

end
end OctonionRank.RankTwenty
