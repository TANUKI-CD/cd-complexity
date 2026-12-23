module

public import OctonionRank.RankTwenty.FourBFull

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


/-- The direction in the second kernel representing a row on the first kernel. -/
structure Mark (a : Factors F) (x : Vec 8 F) (i : Labels) (z : Vec 8 F) : Prop where
  mem : z ∈ nextKernel x
  ne : z ≠ 0
  test : ∀ w ∈ prevKernel x, zorn z w = 0 ↔ a i w = 0

theorem FourCut.mark (h : FourCut a b c x z I s (cutRow a (prevKernel x) i)) :
    Mark a x i z := by
  refine ⟨mem_next.mpr h.flag.product,h.flag.last.1,?_⟩
  intro w hw
  exact ⟨fun he => (show w ∈ cutRow a (prevKernel x) i from h.flag.space.ge ⟨hw,he⟩).2,
    fun he => h.flag.right ⟨hw,he⟩⟩

theorem Four.mark [IsAlgClosed F] (h : Four a b c x I) (hi : i ∈ I) :
    ∃ z, Mark a x i z := by
  obtain ⟨z,g⟩ := h.single_cut hi
  exact ⟨z,g.mark⟩

/-- Four labels spanning lines in the two configurations.  The two
pencils of vectors annihilating the labels are incident. -/
structure Paired (a c : Factors F) (x : Vec 8 F) (I G : LabelSet) : Prop where
  sub : G ⊆ I
  card : G.card = 4
  rankA : projDim a (prevKernel x) G ≤ 2
  rankC : projDim c (nextKernel x) G ≤ 2
  dual : nextKernel x ⊓ (evaluate c G).ker =
    commonP (prevKernel x ⊓ (evaluate a G).ker)

def FreeAt (a c : Factors F) (x : Vec 8 F) (I : LabelSet) (i : Labels) : Prop :=
  i ∈ I ∧ ∀ G, Paired a c x I G → i ∉ G

theorem Paired.on_mark (e : Paired a c x I G) (m : Mark a x i z) (hi : i ∈ G) :
    z ∈ (evaluate c G).ker := by
  have hz : z ∈ commonP (prevKernel x ⊓ (evaluate a G).ker) :=
    mem_P.mpr fun _ hw => (m.test _ hw.1).mpr (mem_evaluate_ker.mp hw.2 _ hi)
  exact (e.dual.ge hz).2

namespace Four
variable (h : Four a b c x I)
include h

variable [IsAlgClosed F]


theorem paired_mark (e : Paired a c x I G) (m : Mark a x i z) (hi : i ∈ I)
    (hz : z ∈ (evaluate c G).ker) : i ∈ G := by
  have hm := e.dual.le (show z ∈ nextKernel x ⊓ (evaluate c G).ker from ⟨m.mem,hz⟩)
  have ht : projDim a (prevKernel x) (insert i G) ≤ 2 := by
    refine le_trans (projDim_of_cut_eq ?_) e.rankA
    intro w hw
    refine mem_evaluate_ker.mpr fun j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (m.test _ hw.1).mp (mem_P.mp hm _ hw)
    exact mem_evaluate_ker.mp hw.2 _ hj
  by_contra he
  have hh := h.A_line (Finset.insert_subset hi e.sub) ht
  rw [Finset.card_insert_of_notMem he,e.card] at hh
  omega

theorem mark_apart (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (m : Mark a x i z) (n : Mark a x j v) : v ∉ Submodule.span F {z} := by
  intro hh
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hh
  have hg := group_of_kernel (h.A_full.ge hi) (h.A_full.ge hj) (fun w hw he =>
    (n.test w hw).mp (by rw [zorn_smul_left,(m.test w hw).mpr he,smul_zero]))
  rw [h.A_simple hi,Finset.mem_singleton] at hg
  exact hne hg.symm

end Four

end
end OctonionRank.RankTwenty
