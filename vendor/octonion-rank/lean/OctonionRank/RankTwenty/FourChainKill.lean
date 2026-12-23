module

public import OctonionRank.RankTwenty.FourCChain

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {δ ε : s → F}

theorem tangent_swap (hw : w ∈ tangent x) (hy : partner y x = u)
    (hz : partner z x = v) : cyc y w v = -cyc z w u := by
  rw [← hy,← hz]
  exact eq_neg_of_add_eq_zero_left (tangent_alternating hw _ _)

theorem ChainC.kill (e : ChainC c (nextKernel x) δ p q u v)
    (hx : Point x) (hy : y ∈ tangent x) (hz : z ∈ tangent x)
    (h₀ : ∀ w, cyc w y p = cyc w z q)
    (h₁ : ∀ w, cyc w y q = cyc w z u)
    (h₂ : ∀ w, cyc w y u = cyc w z v) : z ∈ Submodule.span F {x} := by
  obtain ⟨p',hp⟩ := partner_surj_right hx e.first
  obtain ⟨q',hq⟩ := partner_surj_right hx e.second
  obtain ⟨u',hu⟩ := partner_surj_right hx e.third
  obtain ⟨v',hv⟩ := partner_surj_right hx e.last
  have e₀ : cyc p' z q = 0 := by rw [← h₀,← hp,tangent_square hy]
  have e₁ : cyc q' z u = 0 := by rw [← h₁,← hq,tangent_square hy]
  have e₂ : cyc u' z v = 0 := by rw [← h₂,← hu,tangent_square hy]
  have e₃ : cyc p' z u = 0 := by
    rw [← h₁,tangent_swap hy hp hq,h₀,← hq,tangent_square hz,neg_zero]
  have e₄ : cyc q' z v = 0 := by
    rw [← h₂,tangent_swap hy hq hu,h₁,← hu,tangent_square hz,neg_zero]
  have e₅ : cyc p' z v = 0 := by
    rw [← h₂,tangent_swap hy hp hu,h₀,tangent_swap hz hu hq,e₁,neg_zero,neg_zero]
  have ht (w t : Vec 8 F) (he : partner w x = t) (ha : cyc w z p = 0)
      (hb : cyc w z q = 0) (hc : cyc w z u = 0) (hd : cyc w z v = 0) :
      t ∈ nextKernel z := by
    have hl := e.span (cycForm w z).ker ha hb hc hd
    apply mem_next.mpr
    apply (cyc_zero_iff _ _).mp
    intro r
    rw [← cyc_rot r,tangent_swap hz rfl he]
    have hn : cyc w z (partner r x) = 0 := hl (partner_right hx.2 r)
    rw [hn,neg_zero]
  rw [← commonP_next hx,mem_P_iff]
  apply e.span
  · exact ht p' p hp (by rw [← hp,tangent_square hz]) e₀ e₃ e₅
  · exact ht q' q hq (by rw [tangent_swap hz hq hp,e₀,neg_zero])
      (by rw [← hq,tangent_square hz]) e₁ e₄
  · exact ht u' u hu (by rw [tangent_swap hz hu hp,e₃,neg_zero])
      (by rw [tangent_swap hz hu hq,e₁,neg_zero]) (by rw [← hu,tangent_square hz]) e₂
  exact ht v' v hv (by rw [tangent_swap hz hv hp,e₅,neg_zero])
    (by rw [tangent_swap hz hv hq,e₄,neg_zero])
    (by rw [tangent_swap hz hv hu,e₂,neg_zero]) (by rw [← hv,tangent_square hz])


end
end OctonionRank.RankTwenty
