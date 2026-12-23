module

public import OctonionRank.RankTwenty.FourCenter

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}

namespace FourCut
variable [IsAlgClosed F] (h : FourCut a b c x z I s W)
include h


theorem noncentral (h₁ : SingleC a c W x s i v)
    (h₂ : SupportedB a b W z s j) (he : group a W i ≠ group a W j) :
    v ∉ Submodule.span F {z} := by
  intro hv
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hv
  exact he (h.center_alone (h.active.ge h₁.active) (span_nonzero_mem ht.symm h₁.ne h₁.mem) h₂)

theorem thirteen : 13 ≤ s.card := by
  by_contra! hh
  have := h.twelve
  have := h.total
  have := h.Bmax
  have := h.C_three
  obtain ⟨l,r₀,e⟩ := h.B_basis (by omega)
  obtain ⟨i,j,v,u,hv,hu,he⟩ := h.two_singles (by omega)
  have hi := h.active.ge hv.active
  have hj := h.active.ge hu.active
  have hvz := h.noncentral hv (h.shared hj hu.mem hu.ne).2.2.2 he
  have huz := h.noncentral hu (h.shared hi hv.mem hv.ne).2.2.2 (Ne.symm he)
  have hk : (I \ s).card ≤ 3 := by have := h.holes; omega
  have eq₁ := h.single_plane e hk hi hv.mem (h.four.C_supp hv.mem.1) hvz
  have eq₂ := h.single_plane e hk hj hu.mem (h.four.C_supp hu.mem.1) huz
  exact he ((same_group_iff hi hj).mpr (eq₁.symm.trans eq₂))

end FourCut

end
end OctonionRank.RankTwenty
