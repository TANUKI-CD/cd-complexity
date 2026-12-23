module

public import OctonionRank.RankTwenty.BladeRegular

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A D : X → Three → Vec 8 F} {a b c : X → Vec 8 F}

/-- Two normalized columns suffice. The third one is obtained by
dividing by a regular coefficient read from the product map. -/
theorem adapt_last (hn : ∀ t, NullFlag (W t) (p t) (q t))
    (hi : ∀ t, BasisOn (W t) (A t)) (ht : ∀ t, turn (p t) (A t) = q t)
    (hp : ∀ t, RegV B t x p) (hq : ∀ t, RegV B t z q)
    (h₀ : RegV B o u (fun t => A t 0)) (h₁ : RegV B o v b)
    (hb : ∀ᶠ t in B.near o, b t - A t 1 ∈ Submodule.span F {A t 0}) :
    ∃ c, RegV B o (x+z-u-v) c ∧ ∀ᶠ t in B.near o, c t - A t 2 ∈ plane F (A t) := by
  obtain ⟨c,hc,hco⟩ := (family_section hn hp hq).gen o _ ((hi o).mem 2)
  let D : X → Three → Vec 8 F := fun t => ![A t 0,b t,c t]
  have hD : RegularColumns B o (triple u v 0) D := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    exact hc.1
  have hbo := Cone.at_point hb
  have hd : Triangular F steps (A o) (D o) := triangle.mpr
    ⟨rfl,hbo,by change c o - _ ∈ _; rw [hco,sub_self]; exact Submodule.zero_mem _⟩
  obtain ⟨_,_,hf⟩ := hD.dual (hd.independent (hi o).independent)
  have hm : ∀ᶠ t in B.near o, BasisOn (W t) (D t) := by
    filter_upwards [hf,hb,hc.2] with t hf' hb' hc'
    refine ⟨fun i => ?_,hf'.independent⟩
    fin_cases i
    · exact (hi t).mem 0
    · have hle := (Submodule.span_singleton_le_iff_mem _ _).mpr ((hi t).mem 0)
      change b t ∈ _
      simpa using (W t).add_mem (hle hb') ((hi t).mem 1)
    exact hc'
  let m := fun t => turn (p t) (D t)
  have hr : RegV B o (u+v+0-x) m := reg_turn (hp o) (hn o).first.1 hD
    (hm.mono fun t he => blade_formula (hn t) he)
  let l := zornPolarForm.flip (normal (q o))
  have hn' : l (m o) ≠ 0 := by
    unfold m
    rw [turn_triangle (hn o).sing ((hi o).mem _) ((hi o).mem _) hd,ht]
    exact (normal_one (hn o).last.1).trans_ne one_ne_zero
  have hs := ((hq o l).div (hr l) hn')
  have hh := RegV.smul hs hc.1
  rw [show z-(u+v+0-x)+0=x+z-u-v by abel] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [hm,hb,hc.2,(hr l).nonzero hn'] with t hd' hb' hc' hne
  change (l (q t) / l (m t)) • c t - A t 2 ∈ _
  apply (last_iff (hn t) (hi t) ((W t).smul_mem _ hc')).mp
  rw [map_smul,← last_change ((hn t).sing _ ((hi t).mem 0)) hb',ht]
  change (l (q t) / l (m t)) • m t = _
  obtain ⟨s,hns,he⟩ := turn_as (hn t) hd'
  change m t = _ at he
  have hnt : l (m t) ≠ 0 := hne
  rw [he,map_smul,smul_eq_mul] at hnt ⊢
  rw [smul_smul,div_mul_eq_mul_div,mul_comm (l (q t)) s,div_self hnt,one_smul]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
