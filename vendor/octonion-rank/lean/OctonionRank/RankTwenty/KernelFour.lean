module

public import OctonionRank.RankTwenty.Opposite

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- A hyperplane in the middle argument. We usually keep its radical
instead of passing to the six-dimensional quotient. -/
def tangent (x : Vec 8 F) : Space F := perp (Submodule.span F {x})

theorem mem_tangent : v ∈ tangent x ↔ zornPolar x v = 0 := by
  rw [tangent,mem_perp]
  constructor
  · exact fun h => h _ (Submodule.mem_span_singleton_self _)
  · intro hz u hu
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [zornPolar_smul_left,hz,mul_zero]

theorem tangent_dim (hx : x ≠ 0) : finrank F (tangent x) = 7 := by
  rw [tangent,perp_dim,finrank_span_singleton hx]

theorem Singular.tangent (hp : Singular P) (hx : x ∈ P) : P ≤ RankTwenty.tangent x :=
  fun _ hv => mem_tangent.mpr (hp.ortho hx hv)

theorem pair_vanish (hx : Point x) (hu : u ∈ prevKernel x) (hv : v ∈ nextKernel x)
    (hy : y ∈ tangent x) : cyc u y v = 0 := by
  obtain ⟨g,hg⟩ := exists_polar_eq_one hx.1
  rw [pair_scalar hx hu hv hg,mem_tangent.mp hy,zero_mul]

theorem common_zero (hp : Singular P) (hd : 2 ≤ finrank F P)
    (hy : y ∈ commonN P) (hz : z ∈ commonP P) : zorn y z = 0 := by
  obtain ⟨W,hw,hdw⟩ := choose_space P hd
  exact (show Pencil W from ⟨hp.restrict hw,hdw⟩).incident (commonN_anti hw hy) (commonP_anti hw hz)

theorem commonN_three (hp : Singular P) (hd : 3 ≤ finrank F P)
    (hx : x ∈ commonN P) (hn : x ≠ 0) : commonN P = Submodule.span F {x} := by
  obtain ⟨W,hw,hdw⟩ := choose_space P hd
  obtain ⟨e⟩ := frame_exists W (hp.restrict hw) hdw
  have hu := Submodule.finrank_mono (commonN_anti hw)
  rw [e.commonN_eq,finrank_span_singleton e.X_ne] at hu
  exact line_eq_of_one hx hn (le_antisymm hu (dim_pos_mem hx hn))

theorem commonP_three (hp : Singular P) (hd : 3 ≤ finrank F P)
    (hx : x ∈ commonP P) (hn : x ≠ 0) : commonP P = Submodule.span F {x} := by
  obtain ⟨W,hw,hdw⟩ := choose_space P hd
  obtain ⟨e⟩ := frame_exists W (hp.restrict hw) hdw
  have hu := Submodule.finrank_mono (commonP_anti hw)
  rw [e.commonP_eq,finrank_span_singleton e.Z_ne] at hu
  exact line_eq_of_one hx hn (le_antisymm hu (dim_pos_mem hx hn))

theorem commonN_prev (hx : Point x) : commonN (prevKernel x) = Submodule.span F {x} :=
  commonN_three (prev_singular hx.1) (by rw [prev_dim hx]; decide) (mem_N_iff.mpr le_rfl) hx.1

theorem commonP_next (hx : Point x) : commonP (nextKernel x) = Submodule.span F {x} :=
  commonP_three (next_singular hx.1) (by rw [next_dim hx]; decide) (mem_P_iff.mpr le_rfl) hx.1

theorem commonP_prev (hx : Point x) : commonP (prevKernel x) = ⊥ := by
  apply bot_unique
  intro z hz
  change z = 0
  by_contra hn
  have hp : z ∈ nextKernel x :=
    common_zero (prev_singular hx.1) (by rw [prev_dim hx]; decide) (mem_N_iff.mpr le_rfl) hz
  obtain ⟨g,hg⟩ := exists_polar_eq_one hx.1
  obtain ⟨u,hu,h⟩ := pair_nonzero_right hx hp hn hg
  exact h ((pair_zero hx hu hp hg).mpr (mem_P.mp hz u hu))

theorem commonN_next (hx : Point x) : commonN (nextKernel x) = ⊥ := by
  apply bot_unique
  intro u hu
  change u = 0
  by_contra hn
  have hp : u ∈ prevKernel x :=
    common_zero (next_singular hx.1) (by rw [next_dim hx]; decide) hu (mem_P_iff.mpr le_rfl)
  obtain ⟨g,hg⟩ := exists_polar_eq_one hx.1
  obtain ⟨z,hz,h⟩ := pair_nonzero_left hx hp hn hg
  exact h ((pair_zero hx hp hz hg).mpr (mem_N.mp hu z hz))

theorem Law.prevC (h : Law a b c) (hx : Point x) :
    (evaluate c (used a (prevKernel x))).ker = ⊥ := by
  apply bot_unique
  exact (h.commonP_ker _).trans (commonP_prev hx).le

theorem Law.prevB (h : Law a b c) (hx : Point x)
    (hs : x ∈ (evaluate b (used a (prevKernel x))).ker) :
    (evaluate b (used a (prevKernel x))).ker = Submodule.span F {x} :=
  le_antisymm ((h.commonN_ker _).trans (commonN_prev hx).le)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hs)

theorem Law.prev_ranks (h : Law a b c) (hx : Point x)
    (hs : x ∈ (evaluate b (used a (prevKernel x))).ker) :
    localRank b (used a (prevKernel x)) = 7 ∧ localRank c (used a (prevKernel x)) = 8 := by
  have hh := localRank_add8 b (used a (prevKernel x))
  have hu := localRank_add8 c (used a (prevKernel x))
  rw [h.prevB hx hs,finrank_span_singleton hx.1] at hh
  rw [h.prevC hx,finrank_bot] at hu
  omega

theorem kernel_span_eq (h : Submodule.span F {x} = Submodule.span F {y}) :
    nextKernel x = nextKernel y ∧ prevKernel x = prevKernel y := by
  have hx : x ∈ Submodule.span F {y} := h.le (Submodule.mem_span_singleton_self _)
  have hy : y ∈ Submodule.span F {x} := h.ge (Submodule.mem_span_singleton_self _)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hy
  constructor
  · ext v
    exact ⟨fun hv => show zorn y v = 0 by rw [← hs,zorn_smul_left,mem_next.mp hv,smul_zero],
      fun hv => show zorn x v = 0 by rw [← hr,zorn_smul_left,mem_next.mp hv,smul_zero]⟩
  · ext v
    exact ⟨fun hv => show zorn v y = 0 by rw [← hs,zorn_smul_right,mem_prev.mp hv,smul_zero],
      fun hv => show zorn v x = 0 by rw [← hr,zorn_smul_right,mem_prev.mp hv,smul_zero]⟩

end
end OctonionRank.RankTwenty
