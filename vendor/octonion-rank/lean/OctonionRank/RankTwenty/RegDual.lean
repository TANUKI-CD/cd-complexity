module

public import OctonionRank.RankTwenty.RegCramer

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter
variable {Y H ρ : Type*} [AddCommGroup H] [Module F H] {φ : Y → X} {w : X → V}

open Matrix
variable [Fintype ρ] [DecidableEq ρ] {d : ρ → Γ}
  {a : ρ → E} {e : X → ρ → E} {l : E →ₗ[F] (ρ → F)}

def DualTo (l : E →ₗ[F] (ρ → F)) (a : ρ → E) :=
  ∀ j, l (a j) = Pi.single j 1

theorem exists_dualTo (ha : LinearIndependent F a) : ∃ l : E →ₗ[F] (ρ → F), DualTo l a := by
  let f := Fintype.linearCombination F a
  have hk : f.ker = ⊥ := by
    ext c
    rw [Submodule.mem_bot,LinearMap.mem_ker]
    exact ⟨fun h => funext (Fintype.linearIndependent_iff.mp ha c h),by rintro rfl; exact map_zero _⟩
  obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective hk
  refine ⟨l,fun j => ?_⟩
  have he : f (Pi.single j 1) = a j := by
    simp [f,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  rw [← he,← LinearMap.comp_apply,hl,id_apply]

theorem DualTo.sum (h : DualTo l a) (c : ρ → F) :
    l (∑ j, c j • a j) = c := by
  ext i
  simp [map_sum,h _,Finset.sum_apply,Pi.single_apply]

theorem DualTo.independent (h : DualTo l a) : LinearIndependent F a := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have ht := h.sum c
  rw [hc,map_zero] at ht
  exact congrFun ht.symm i

theorem DualTo.reconstruct (h : DualTo l a) {v : E}
    (hv : v ∈ Submodule.span F (Set.range a)) : ∑ j, l v j • a j = v := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
  rw [h.sum]

def minorMatrix (l : E →ₗ[F] (ρ → F)) (a : ρ → E) :=
  Matrix.of fun i j => l (a j) i

omit [Fintype ρ] in
theorem DualTo.minor (h : DualTo l a) : minorMatrix l a = 1 := by
  ext i j
  rw [minorMatrix,Matrix.of_apply,h,Pi.single_apply,Matrix.one_apply]

theorem solve_linear (M : Matrix ρ ρ F) : ∃ f : (ρ → F) →ₗ[F] (ρ → F), ∀ b, f b = solve M b := by
  exact ⟨M.det⁻¹ • M.cramer,fun _ => rfl⟩

theorem solve_single (l : E →ₗ[F] (ρ → F)) (a : ρ → E) (h : (minorMatrix l a).det ≠ 0)
    (j : ρ) : solve (minorMatrix l a) (l (a j)) = Pi.single j 1 := by
  have he : minorMatrix l a *ᵥ Pi.single j 1 = l (a j) := by
    ext i
    simp [mulVec,dotProduct,minorMatrix,Pi.single_apply]
  rw [← he,mul_solve _ _ h]

end
end OctonionRank.RankTwenty.Hilbert
