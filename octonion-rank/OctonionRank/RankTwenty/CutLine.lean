module

public import OctonionRank.RankTwenty.PolySubspace

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


structure CutLine (a b : Factors F) (x p q : Vec 8 F) (I : LabelSet) : Prop where
  top : GeneralCut a b x q
  cut : ∀ t : F, MovingCut a b x (p + t • q) I

namespace CutLine
variable (g : CutLine a b x p q I)
include g

theorem base : Point x := g.top.base

theorem at_zero : MovingCut a b x p I := by simpa only [zero_smul,add_zero] using g.cut 0

theorem not_span : p ∉ Submodule.span F {q} := by
  intro he
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp he
  exact (g.cut (-t)).tip.1 (by simp)

theorem transverse {v u : Vec 8 F} (h : NullFlag (sectionAt x v) x v)
    (hn : u ∉ Submodule.span F {v}) (hu : u ∈ nextKernel x)
    (r : Vec 8 F) (hr : zornPolar x r = 1) :
    ∃ w ∈ sectionAt x v, cyc w r u ≠ 0 := by
  by_contra! hh
  apply hn
  rw [← h.lineC,mem_P_iff]
  exact fun _ hw => mem_next.mpr ((pair_zero g.base (h.left hw) hu hr).mp (hh _ hw))

theorem flag (t : F) : NullFlag (sectionAt x (p + t • q)) x (p + t • q) :=
  ⟨g.base,(g.cut t).tip,inf_le_left,inf_le_right,by
    rw [sectionAt,inf_comm,pair_inter_next (g.cut t).tip
      (mem_prev.mpr (mem_next.mp (g.cut t).inc)) g.base.1]⟩

theorem flag_inf : NullFlag (sectionAt x q) x q :=
  ⟨g.base,g.top.tip,inf_le_left,inf_le_right,g.top.dim⟩

theorem flag_zero : NullFlag (sectionAt x p) x p := by
  simpa only [zero_smul,add_zero] using g.flag 0

theorem move (hw : w ∈ sectionAt x (p + t • q)) :
    ∃ u ∈ sectionAt x q, ∀ r : F, w + (r-t) • u ∈ sectionAt x (p + r • q) := by
  obtain ⟨m,hm⟩ := exists_polar_eq_one g.base.1
  obtain ⟨v,hv,hn⟩ := g.transverse g.flag_inf g.not_span g.at_zero.inc m hm
  let u := (-cyc w m q / cyc v m p) • v
  have hu : u ∈ sectionAt x q := Submodule.smul_mem _ _ hv
  have h₀ : cyc u m p = -cyc w m q := by
    rw [show u = _ from rfl,cyc_smul_left,div_mul_cancel₀ _ hn]
  have h₁ := (pair_zero g.base hu.1 g.top.incident hm).mpr (mem_next.mp hu.2)
  have h₂ := (pair_zero g.base hw.1 (g.cut t).inc hm).mpr (mem_next.mp hw.2)
  rw [← cycForm_apply,map_add,map_smul,smul_eq_mul,cycForm_apply,cycForm_apply] at h₂
  refine ⟨u,hu,fun r => ?_⟩
  have hv' := (prevKernel x).add_mem hw.1 ((prevKernel x).smul_mem (r-t) hu.1)
  refine ⟨hv',mem_next.mpr ((pair_zero g.base hv' (g.cut r).inc hm).mp ?_)⟩
  rw [← cycForm_apply,map_add,map_smul,smul_eq_mul,cycForm_apply,cycForm_apply,
    cyc_add_left,cyc_add_left,cyc_smul_left (r-t) u m p,cyc_smul_left (r-t) u m q,h₀,h₁]
  linear_combination h₂

theorem from_inf (hw : w ∈ sectionAt x q) :
    ∃ u, ∀ r : F, u + r • w ∈ sectionAt x (p + r • q) := by
  have hn : q ∉ Submodule.span F {p} := fun he =>
    g.not_span (span_nonzero_mem (Submodule.mem_span_singleton.mp he).choose_spec.symm
      g.top.tip.1 (Submodule.mem_span_singleton_self _))
  obtain ⟨m,hm⟩ := exists_polar_eq_one g.base.1
  obtain ⟨v,hv,hv'⟩ := g.transverse g.flag_zero hn g.top.incident m hm
  let u := (-cyc w m p / cyc v m q) • v
  have hu : u ∈ sectionAt x p := Submodule.smul_mem _ _ hv
  have h₀ : cyc u m q = -cyc w m p := by
    rw [show u = _ from rfl,cyc_smul_left,div_mul_cancel₀ _ hv']
  have h₁ := (pair_zero g.base hu.1 g.at_zero.inc hm).mpr (mem_next.mp hu.2)
  have h₂ := (pair_zero g.base hw.1 g.top.incident hm).mpr (mem_next.mp hw.2)
  refine ⟨u,fun r => ?_⟩
  have hv' := (prevKernel x).add_mem hu.1 ((prevKernel x).smul_mem r hw.1)
  refine ⟨hv',mem_next.mpr ((pair_zero g.base hv' (g.cut r).inc hm).mp ?_)⟩
  rw [← cycForm_apply,map_add,map_smul,smul_eq_mul,cycForm_apply,cycForm_apply,
    cyc_add_left,cyc_add_left,cyc_smul_left r w m p,cyc_smul_left r w m q,h₀,h₁,h₂]
  ring

end CutLine

end
end OctonionRank.RankTwenty
