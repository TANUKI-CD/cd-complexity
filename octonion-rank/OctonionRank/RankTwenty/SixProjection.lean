module

public import OctonionRank.RankTwenty.SixCThree

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {i j : Labels} {w : Vec 8 F}


variable {g : Vec 8 F} {l : Fin 3 → Labels} {r t : Fin 3 → Vec 8 F}

theorem form_proportional {p q : Form F}
    (h : ∀ w ∈ W, q w = 0 → p w = 0) : ∃ m : F, ∀ w ∈ W, p w = m * q w := by
  by_cases h₀ : ∀ w ∈ W, q w = 0
  · exact ⟨0,fun _ hw => by rw [zero_mul]; exact h _ hw (h₀ _ hw)⟩
  push Not at h₀
  obtain ⟨u,hu,hn⟩ := h₀
  refine ⟨p u / q u,fun w hw => ?_⟩
  have he := h _ (W.sub_mem hw (W.smul_mem (q w / q u) hu))
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  rw [he]
  ring

namespace NullFlag
variable (f : NullFlag W x z)
include f

theorem p_zero (hg : zornPolar z g = 1) (hu : u ∈ prevKernel z) (hw : w ∈ W) :
    cyc w u g = 0 ↔ zorn w u = 0 := by
  rw [cyc_rot]
  exact pair_zero f.last hu (f.right hw) hg

theorem q_zero (hy : zornPolar x y = 1) (hv : v ∈ nextKernel x) (hw : w ∈ W) :
    cyc w y v = 0 ↔ zorn v w = 0 := pair_zero f.first (f.left hw) hv hy

theorem p_center (hg : zornPolar z g = 1) (hu : u ∈ prevKernel z)
    (he : ∀ w ∈ W, cyc w u g = 0) : u ∈ Submodule.span F {x} := by
  rw [← f.lineB]
  exact mem_N.mpr fun w hw => (f.p_zero hg hu hw).mp (he w hw)

theorem q_center (hy : zornPolar x y = 1) (hv : v ∈ nextKernel x)
    (he : ∀ w ∈ W, cyc w y v = 0) : v ∈ Submodule.span F {z} := by
  rw [← f.lineC]
  exact mem_P.mpr fun w hw => (f.q_zero hy hv hw).mp (he w hw)

theorem project_zero (hg : zornPolar z g = 1) (hy : zornPolar x y = 1)
    (hu : u ∈ prevKernel z) (hv : v ∈ nextKernel x)
    (hn : v ∉ Submodule.span F {z}) (he : zorn u v = 0) :
    ∃ m : F, ∀ w ∈ W, cyc w u g = m * cyc w y v := by
  have hp := span_pair_pencil (next_singular f.first.1) (mem_next.mpr f.product)
    f.last.1 hv hn
  have hh (w : Vec 8 F) (hw : w ∈ W) (hz : cyc w y v = 0) : cyc w u g = 0 := by
    have hm := (f.q_zero hy hv hw).mp hz
    apply (f.p_zero hg hu hw).mpr
    exact hp.incident (mem_N_iff.mpr (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr (mem_next.mp (f.right hw))))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_prev.mpr hm))))
      (mem_P_iff.mpr (sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr (mem_prev.mp hu)))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr he))))
  obtain ⟨m,hm⟩ := form_proportional (W := W) (p := cycForm u g) (q := cycForm y v)
    (fun w hw hz => by
      rw [cycForm_apply,← cyc_rot w]
      rw [cycForm_apply,← cyc_rot w] at hz
      exact hh w hw hz)
  exact ⟨m,fun w hw => by rw [cyc_rot w,cyc_rot w]; exact hm w hw⟩

end NullFlag

namespace SixCut
variable [Infinite F] (h : SixCut a b c x z I s W Z)
include h

omit [Infinite F] in
theorem C_orth (e : CThree a c W Z x s l r t) {i j : Fin 3} (hij : i ≠ j) :
    zorn (t i) (r j) = 0 :=
  (e.single i).plane h.six.law h.active ⟨e.basis.mem j,e.basis.off hij⟩

omit [Infinite F] in
theorem C_central (e : CThree a c W Z x s l r t) {i : Fin 3}
    (hz : zorn (t i) (r i) = 0) : t i ∈ Submodule.span F {z} :=
  (e.single i).central h.six.law h.active h.flag (e.basis.mem i) (e.basis.on i) hz

omit [Infinite F] in
theorem C_not_central (e : CThree a c W Z x s l r t) {i j : Fin 3} (hij : i ≠ j) :
    t i - t j ∉ Submodule.span F {z} := by
  intro hm
  have ht (k : Fin 3) : t i - t j ∈ prevKernel (r k) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (show z ∈ prevKernel (r k) from h.flag.right (e.basis.mem k)) hm
  have hi : t i ∈ Submodule.span F {z} := h.C_central e (i := i) (by
    have hh := (prevKernel (r i)).add_mem (ht i) (mem_prev.mpr (h.C_orth e hij.symm))
    rw [sub_add_cancel] at hh
    exact hh)
  have hj : t j ∈ Submodule.span F {z} := by
    have hh := (Submodule.span F {z}).sub_mem hi hm
    rwa [sub_sub_cancel] at hh
  exact (e.single i).separate (e.off i j hij)
    (line_le_of_one hj (e.single j).ne (finrank_span_singleton h.flag.last.1)
      (Submodule.mem_span_singleton_self _) hi)

end SixCut

end
end OctonionRank.RankTwenty
