module

public import OctonionRank.RankTwenty.SixCenterRows

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}

variable {L : Fin 3 → Labels} {r : Fin 3 → Vec 8 F} {m n o : Fin 3}


variable {g : Vec 8 F} {d : Fin 3 → Z}

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h


theorem center_coeff (e : BThree a b W z s L r) (hg : zornPolar x g = 1)
    (hd : d ∈ (pairingDiag Z r g).ker) (he : rowProducts a c Z s r d = 0) (k : Fin 3) :
    ∃ t : F, t • z = (d k : Vec 8 F) := by
  apply Submodule.mem_span_singleton.mp
  rw [← h.flag.lineC,mem_P_iff]
  apply e.basis.contains
  intro j
  apply (h.flag.q_zero hg (h.right (d k).property) (e.basis.mem j)).mp
  by_cases hh : j = k
  · subst j
    exact mem_pairingDiag.mp hd k
  exact h.row_kernel e hg he hh

theorem center_injective (f : NullFlag Z y x) (e : BThree a b W z s L r)
    (hg : zornPolar x g = 1) :
    (pairingDiag Z r g).ker ⊓ (rowProducts a c Z s r).ker = ⊥ := by
  apply bot_unique
  intro d hd
  have he := mem_ker.mp hd.2
  choose t ht using h.center_coeff e hg hd.1 he
  have hw : ∑ k, t k • r k ∈ W := W.sum_mem fun _ _ => W.smul_mem _ (e.basis.mem _)
  have hz : ∑ k, t k • r k = 0 := by
    apply h.center_only f hw
    intro i hi
    have hh := congrFun he ⟨i,hi⟩
    rw [rowProducts_apply,Pi.zero_apply] at hh
    rw [map_sum,Finset.sum_mul,← hh]
    apply Finset.sum_congr rfl
    intro k _
    change a i (t k • r k) * c i z = a i (r k) * c i (d k)
    rw [← ht k,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  apply (Submodule.mem_bot F).mpr
  funext k
  have ht' := congrArg (a (L k)) hz
  simp [map_sum,map_smul,e.basis.unit] at ht'
  apply Subtype.ext
  rw [← ht k,ht',zero_smul]
  rfl

theorem impossible : False := by
  obtain ⟨y,f,_⟩ := h.opposite
  obtain ⟨L,r,m,n,o,e⟩ := h.single_basis f
  obtain ⟨g,hg⟩ := exists_polar_eq_one h.flag.first.1
  have hh := dim_map_inf (rowProducts a c Z s r) (pairingDiag Z r g).ker
  rw [h.center_injective f e.three hg,finrank_bot,add_zero] at hh
  have hl := Submodule.finrank_mono (h.products_le e.three.basis hg)
  rw [hh,h.rel_dim] at hl
  exact (by decide : ¬ (7:ℕ) ≤ 6) ((h.center_dim f e hg).trans hl)

end SixCut

/-- The minimum null support of a nineteen-term law cannot be six. -/
theorem no_six [Infinite F] (h2 : (2 : F) ≠ 0) : ¬ AtMinimum F 6 := by
  rintro ⟨a,b,c,h,hm,x,hx,hs⟩
  have h₆ : Six c a b x (supp a x)ᶜ :=
    ⟨h.rot.rot,h2,hm.rot.rot,hx,(compl_compl _).symm,by have := card19 (supp a x); omega⟩
  obtain ⟨_,hc⟩ := h₆.cut
  exact hc.impossible

end
end OctonionRank.RankTwenty
