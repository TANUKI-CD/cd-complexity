module

public import OctonionRank.RankTwenty.TripleIsotropic

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


namespace Triality
variable {S W U V : Space F} {A B C L M : Map8 F}
  {x y z r u v w p q : Vec 8 F} {i : Labels} {a b c : Factors F} {t : F}

variable {D H J : Bil8 F}

theorem Binary.diagonal (d : Binary S r D) (e : Binary S r J) (f : Binary S r H)
    (h₂ : (2:F) ≠ 0) (hu : u ∈ S) (hv : v ∈ S) (h₁ : D u u = 0)
    (h₀ : D v v = 0) (hn : D u v ≠ 0)
    (hc : ∀ ⦃i j⦄, i ∈ S → j ∈ S → i ∉ Submodule.span F {r} → D i j = 0 →
      ∃ m : F, ∀ w ∈ S, J j w = m * H i w) :
    H u v = 0 ∧ J u v = 0 := by
  have hn' : D v u ≠ 0 := by rwa [d.symm hv hu]
  obtain ⟨a,ha⟩ := hc hu hu (d.not_line hu hv hn) h₁
  obtain ⟨b,hb⟩ := hc hv hv (d.not_line hv hu hn') h₀
  have hs := S.add_mem hu hv
  have ht := S.sub_mem hu hv
  have hs' : D (u+v) v ≠ 0 := by rwa [map_add,LinearMap.add_apply,h₀,add_zero]
  have he : D (u+v) (u-v) = 0 := by
    simp only [map_add,map_sub,LinearMap.add_apply,d.symm hv hu,h₀,h₁]
    ring
  obtain ⟨c,hc⟩ := hc hs ht (d.not_line hs hv hs') he
  let p := (a-c) • u - (b+c) • v
  have hp : p ∈ S := S.sub_mem (S.smul_mem _ hu) (S.smul_mem _ hv)
  have hp' : p ∈ Submodule.span F {r} := by
    apply (f.radical hp).mp
    intro w hw
    have hh := hc w hw
    rw [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,ha _ hw,hb _ hw] at hh
    simp only [p,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination hh
  have ha' := (d.radical hp).mpr hp' v hv
  have hb' := (d.radical hp).mpr hp' u hu
  simp only [p,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,h₁,h₀,mul_zero,zero_sub,sub_zero,neg_eq_zero] at ha' hb'
  have ha'' := sub_eq_zero.mp ((mul_eq_zero.mp ha').resolve_right hn)
  have hb'' := (mul_eq_zero.mp hb').resolve_right hn'
  have hn'' : a ≠ 0 := by
    intro h
    exact d.not_line hu hv hn ((e.radical hu).mp fun w hw => by rw [ha _ hw,h,zero_mul])
  have hm := e.symm hu hv
  rw [ha _ hv,hb _ hu,f.symm hv hu] at hm
  have hz : H u v = 0 := by
    apply (mul_eq_zero.mp (show (a-b) * H u v = 0 by rw [sub_mul,hm,sub_self])).resolve_left
    rw [show a-b = 2*a by linear_combination -ha'' - hb'']
    exact mul_ne_zero h₂ hn''
  exact ⟨hz,by rw [ha _ hv,hz,mul_zero]⟩

theorem Tripod.isolate [IsAlgClosed F] (h : Tripod S A B C r) (h₂ : (2:F) ≠ 0) :
    ∃ u ∈ S, ∃ v ∈ S, coefficient A B (C r) u v ≠ 0 ∧ coefficient B C (A r) u v = 0 ∧
      coefficient C A (B r) u v = 0 := by
  obtain ⟨u,hu,v,hv,h₁,h₀,hn⟩ := h.binary.split h₂ h.dim h.vertex h.ne
  exact ⟨u,hu,v,hv,hn,h.binary.diagonal h.rot.rot.binary h.rot.binary h₂ hu hv h₁ h₀ hn
    (fun _ _ => h.compare)⟩

end Triality

end
end OctonionRank.RankTwenty.Hilbert
