module

public import OctonionRank.RankTwenty.BoardLine

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}
variable {U W R Y : X → Submodule F E} {f m : X → Module.Dual F E}
  {S D : Set (Site X E)} {k : Grid ι} {l : Site X E → F}

open Hilbert.System

def evaluateLine (d : Degrees ι) : Degrees ι × ℤ →+ Degrees ι where
  toFun p := p.1-p.2 • d
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel

variable [DecidableEq ι] [Finite ι] [Finite σ] [Finite α] [IsAlgClosed F]

theorem single_edge (hb : B.Complete) (a : Basis α F E) (U : X → Submodule F E)
    (d : Degrees ι) : alignedIndex d (free B a U (fun _ => ⊥)) =
      (edges d (free B a U (fun _ => ⊥))).1 0 := by
  let A := edges d (free B a U (fun _ => ⊥))
  have hr := records (free_coherent B a U (fun _ => ⊥)) hb d
  have h₁ (c : ℤ) (hc : c ≠ 0) : A.1 c = 0 := by
    apply Edge.unique_part (hr.left c).1 (show Poly 0 from ⟨0,Order.zero _⟩)
    filter_upwards [(hr.left c).2] with b hh g
    rw [hh,table,absent_right hc,chi_zero hb]
    rfl
  have h₂ (b : ℤ) : A.2 b = 0 := by
    apply Edge.unique_part (hr.right b).1 (show Poly 0 from ⟨0,Order.zero _⟩)
    filter_upwards [(hr.right b).2,eventually_ge_atTop (1:ℤ)] with c hh hc g
    rw [hh,table,absent_right (by omega),chi_zero hb]
    rfl
  apply index_ext
  rintro ⟨g,n⟩
  change value A.residue (g,n) = value (A.1 0) (g,n)
  rw [Edge.value_residue,finsum_eq_single _ 0 (fun c hc => ?_)]
  · rw [Edge.term,h₂,add_zero]
    exact sub_zero _
  rw [Edge.term,h₁ c hc,h₂]
  exact sub_self (0:ℚ)

theorem no_variables (hb : B.Complete) (a : Basis α F E) (d : Degrees ι) :
    alignedIndex d (free B a (fun _ => ⊥) (fun _ => ⊥)) = 0 := by
  rw [single_edge hb]
  have hh := (records (free_coherent B a (fun _ => ⊥) (fun _ => ⊥)) hb d).left 0
  apply Edge.unique_part hh.1 (show Poly 0 from ⟨0,Order.zero _⟩)
  filter_upwards [hh.2,eventually_ge_atTop (1:ℤ)] with b he hb' g
  rw [he,table,absent_origin (by omega),chi_zero hb]
  rfl

theorem one_variable [FiniteDimensional F E] (hb : B.Complete)
    (hf : CutLine B U (fun _ => ⊥) g f) (hu : Bundled B U) (a : Basis α F E) (d : Degrees ι) :
    alignedIndex d (free B a U (fun _ => ⊥)) = subst (evaluateLine (g+d)) B.polyIndex := by
  rw [single_edge hb]
  have hh := (records (free_coherent B a U (fun _ => ⊥)) hb d).left 0
  apply Edge.unique_part hh.1 ((B.forms_fg.euler hb).poly.subst _)
  filter_upwards [hh.2,eventually_ge_atTop (0:ℤ)] with b he hb' r
  rw [he,table,line_value hb hf hu a b hb',value_shift,value_subst]
  change _ = value B.polyIndex (r-b • (g+d))
  rw [smul_add]
  congr 1
  abel

end Board

end
end OctonionRank.RankTwenty.Hilbert
