module

public import OctonionRank.RankTwenty.IndexOutput

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

theorem project_line (T : Index Γ) (g : (Twists Γ)ˣ) :
    project T (↑g) = ↑(Units.map (project T).toMonoidHom g) := rfl

theorem project_loss (T : Index Γ) (g : (Twists Γ)ˣ) :
    project T (loss g) = loss (Units.map (project T).toMonoidHom g) := by
  rw [loss,map_sub,map_one,project_line,loss]

theorem project_relTest (T : Index Γ) (u v w : Γ) :
    project T (relTest (line u) (line v) (line w)) =
      relTest (bundle T u) (bundle T v) (bundle T w) := by
  simp only [relTest,map_mul,map_pow,project_loss,map_div,bundle]

theorem project_symTest (T : Index Γ) (x z u v w : Γ) :
    project T (symTest (line x) (line z) (line u) (line v) (line w)) =
      symTest (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) := by
  simp only [symTest,map_add,map_sub,map_one,map_ofNat,map_mul,map_pow,project_loss,project_line,
    map_div,bundle]

theorem project_rowTerm (T : Index Γ) (u v w d : Γ) :
    project T (rowTerm (line u) (line v) (line w) (line d)) =
      rowTerm (bundle T u) (bundle T v) (bundle T w) (bundle T d) := by
  simp only [rowTerm,map_add,map_sub,map_one,project_line,map_mul,bundle]

theorem project_topBase (T : Index Γ) (x z u v : Γ) :
    project T (topBase (gap x) (gap z) (gap u) (gap v)) =
      topBase (loss (bundle T x)) (loss (bundle T z)) (loss (bundle T u)) (loss (bundle T v)) := by
  simp only [topBase,map_mul,map_pow,project_gap]

theorem project_varRest (T : Index Γ) (x z u v w d : Γ) :
    project T (varRest (line x) (line z) (line u) (line v) (line w) (line d)) =
      varRest (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) (bundle T d) := by
  simp only [varRest,triple,map_mul,map_pow,project_loss,map_div,bundle]

theorem project_varProduct (T : Index Γ) (x z u v w d : Γ) :
    project T (varProduct (line x) (line z) (line u) (line v) (line w) (line d)) =
      varProduct (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w) (bundle T d) := by
  simp only [varProduct_eq,map_mul,project_varRest,project_loss,map_div,bundle]

theorem dif_generated (T : Index Γ) (h : difIdeal Γ ≤ Ideal.span {gap x,gap z,gap u,gap v,gap d}) :
    dif T ≤ Ideal.span {loss (bundle T x),loss (bundle T z),loss (bundle T u),
      loss (bundle T v),loss (bundle T d)} := by
  apply (Ideal.map_mono (f := project T) h).trans
  simp only [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,project_gap,le_refl]

structure SpinIndex (T : Index Γ) (x z u v w : Γ) : Prop where
  det : u+v+w = x+z
  spin : Spin (bundle T z) (bundle T u) (bundle T v) (bundle T w) (bundle T z / bundle T x)

theorem SpinIndex.lines (s : SpinIndex T x z u v w) :
    Lines (dif T) (bundle T x) (bundle T z) (bundle T u) (bundle T v) (bundle T w)
      (lin (bundle_mem T x)) (lin (bundle_mem T z)) (lin (bundle_mem T u)) (lin (bundle_mem T v))
      (lin (last_mem (bundle_det T s.det) (bundle_mem T x) (bundle_mem T z) (bundle_mem T u)
        (bundle_mem T v))) :=
  lines_of_mem (bundle_det T s.det) s.spin _ _ _ _

end
end OctonionRank.RankTwenty.Hilbert
