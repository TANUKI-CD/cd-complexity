module

public import OctonionRank.RankTwenty.IndexBundle

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

def relative (u v w : Γ) := relTest (line u) (line v) (line w)
def marker (x z u v w : Γ) := symTest (line x) (line z) (line u) (line v) (line w)
def rows (u v w d : Γ) := (rowTerm (line u) (line v) (line w) (line d))^19
def pointTest (x z u v : Γ) := topBase (gap x) (gap z) (gap u) (gap v)
def remove (x z u v w d : Γ) := varRest (line x) (line z) (line u) (line v) (line w) (line d)

structure FreeIndex (T : Index Γ) (x z u v w d : Γ) : Prop extends SpinIndex T x z u v w where
  poly : Poly T
  gen : difIdeal Γ ≤ Ideal.span {gap x,gap z,gap u,gap v,gap d}
  vanish : twist (varProduct (line x) (line z) (line u) (line v) (line w) (line d)) T = 0
  value : T (pointTest x z u v * remove x z u v w d) = 2

theorem relative_mem (u v w : Γ) : relative u v w ∈ difIdeal Γ^3 := by
  rw [relative,relTest,← line_sub,← line_sub,loss_line,loss_line]
  exact power_next (pow_gap_mem (u-v) 2) (gap_mem _)

theorem SpinIndex.mark (s : SpinIndex T x z u v w) :
    project T (marker x z u v w) ∈ dif T ^ 3 := by
  obtain ⟨_,p⟩ := s.lines.orthogonal.exists_roots
  rw [marker,project_symTest]
  exact (s.lines.symTest_lead p).mem

theorem SpinIndex.mark_relative (s : SpinIndex T x z u v w) (h : Order T 6) :
    twist (marker x z u v w * relative u v w) T = 0 := by
  rw [← project_zero,map_mul]
  have hh := power_mul s.mark (proj_mem T (relative_mem u v w))
  rw [show 3+3=(6:ℕ) from rfl,project_order.mpr h,Submodule.mem_bot] at hh
  exact hh

namespace FreeIndex
variable (s : FreeIndex T x z u v w d)
include s
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem var_zero :
    varProduct (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) (bundle T d) = 0 := by
  rw [← project_varProduct,project_zero]
  exact s.vanish

theorem nil : dif T ^ 45 = ⊥ :=
  s.lines.nil (lead_lin (bundle_mem T d)) s.poly.nil (dif_generated T s.gen) s.var_zero

theorem order : Order (twist (rows u v w d * relative u v w) T) 4 := by
  apply proj_drop (k := 41) s.nil
  rw [rows,relative,map_mul,map_pow,project_rowTerm,project_relTest]
  exact s.lines.order (lead_lin (bundle_mem T d))

theorem calculation :
    2 * (T (rows u v w d * marker x z u v w * relative u v w)) = -1761*2 := by
  have h := s.lines.calculation (lead_lin (bundle_mem T d)) s.nil s.var_zero
  rw [← s.lines.top_rest s.poly.nil] at h
  have hh : project T ((2:ℚ) • (rows u v w d * marker x z u v w * relative u v w)) =
      project T ((-1761:ℚ) • (pointTest x z u v * remove x z u v w d)) := by
    simp only [rows,marker,relative,pointTest,remove,Algebra.smul_def,map_neg,map_ofNat,map_mul,
      map_pow,project_rowTerm,project_symTest,project_relTest,project_topBase,project_varRest]
    exact h
  simpa only [map_smul,smul_eq_mul,s.value] using project_value hh

theorem number :
    twist (rows u v w d * relative u v w) T (marker x z u v w) = -1761 := by
  rw [twist_apply,mul_assoc,mul_comm (relative _ _ _),← mul_assoc]
  linarith [s.calculation]

end FreeIndex

end
end OctonionRank.RankTwenty.Hilbert
