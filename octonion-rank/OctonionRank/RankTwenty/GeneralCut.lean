module

public import OctonionRank.RankTwenty.KernelFour

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}


/-- A point of P lying in none of a finite list of subspaces
except those containing the entire P. -/
theorem avoid_subspaces [Infinite F] {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module F V]
    (P : Submodule F V) (U : ι → Submodule F V) :
    ∃ v ∈ P, ∀ i, v ∈ U i → P ≤ U i := by
  classical
  have he (i : ι) : ∃ f : Dual F V, U i ≤ f.ker ∧ (¬P ≤ U i → ∃ p ∈ P, f p ≠ 0) := by
    by_cases h : P ≤ U i
    · exact ⟨0,by simp,fun hn => False.elim (hn h)⟩
    obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp (show ¬(P : Set V) ⊆ U i from h)
    obtain ⟨f,h₁,h₂⟩ := Submodule.exists_le_ker_of_notMem (K := F) (p := U i) hp'
    exact ⟨f,h₂,fun _ => ⟨p,hp,h₁⟩⟩
  choose f hf hg using he
  obtain ⟨v,hv,hs⟩ := generic_input f P
  refine ⟨v,hv,fun i hi => ?_⟩
  by_contra hn
  exact mem_supp.mp (hs.ge (mem_used.mpr (hg i hn))) (hf i hi)

def normal (f : Form F) : Vec 8 F := polarDualCoordinates (fun j => f (Pi.single j 1))

theorem normal_apply (f : Form F) (v : Vec 8 F) : zornPolar (normal f) v = f v := by
  rw [normal,← dot_polarDualCoordinates,← linear_apply_eq_dot]

theorem normal_mem {f : Form F} : normal f ∈ perp W ↔ W ≤ f.ker := by
  rw [mem_perp]
  simp only [zornPolar_symm _ (normal f),normal_apply]
  rfl

/-- Avoiding the common kernels of all the relevant linear cuts is a
finite genericity condition. -/
structure GeneralCut (a b : Factors F) (x z : Vec 8 F) : Prop where
  base : Point x
  tip : Point z
  incident : z ∈ nextKernel x
  avoid : ∀ J : LabelSet, prevKernel x ⊓ (evaluate a J).ker ≤ nextKernel z →
      prevKernel x ⊓ (evaluate a J).ker = ⊥
  rows : used b (tangent x) ⊆ used b (prevKernel z)

theorem choose_general [Infinite F] (hx : Point x) (a b : Factors F) :
    ∃ z, GeneralCut a b x z := by
  let U : LabelSet ⊕ Labels → Space F :=
    Sum.elim (fun J => commonP (prevKernel x ⊓ (evaluate a J).ker))
      (fun i => nextKernel (normal (b i)))
  obtain ⟨z,hz,he⟩ := avoid_subspaces (nextKernel x) U
  have hav (J : LabelSet) (h : prevKernel x ⊓ (evaluate a J).ker ≤ nextKernel z) :
      prevKernel x ⊓ (evaluate a J).ker = ⊥ := by
    have hu : nextKernel x ≤ commonP (prevKernel x ⊓ (evaluate a J).ker) :=
      he (.inl J) (mem_P_iff.mpr h)
    apply bot_unique
    exact (le_NP _).trans ((commonN_anti hu).trans (commonN_next hx).le)
  have hp : Point z := by
    refine ⟨?_,next_singular hx.1 _ hz⟩
    intro hn
    have hh := hav ∅ (by
      intro v _
      rw [mem_next,hn]
      exact map_zero (zornRight v))
    have hh' : prevKernel x ≤ prevKernel x ⊓ (evaluate a ∅).ker :=
      le_inf le_rfl (fun _ _ => mem_evaluate_ker.mpr (by simp))
    have := Submodule.finrank_mono (hh'.trans hh.le)
    rw [prev_dim hx,finrank_bot] at this
    omega
  refine ⟨z,hx,hp,hz,hav,?_⟩
  intro i hi
  by_contra hn
  have hm : normal (b i) ∈ perp (prevKernel z) :=
    normal_mem.mpr (fun v hv => notMem_used.mp hn v hv)
  rw [(prev_singular hp.1).perp_eq (prev_dim hp)] at hm
  have hu : nextKernel x ≤ nextKernel (normal (b i)) := he (.inr i) hm
  have ht := mem_P_iff.mpr hu
  rw [commonP_next hx,← perp_perp (Submodule.span F {x})] at ht
  have hk : tangent x ≤ (b i).ker := normal_mem.mp ht
  exact notMem_used.mpr (fun _ hv => hk hv) hi

def sectionAt (x z : Vec 8 F) := prevKernel x ⊓ nextKernel z

namespace GeneralCut
variable (g : GeneralCut a b x z)
include g

theorem dim : finrank F (sectionAt x z) = 3 := by
  rw [sectionAt,inf_comm]
  exact pair_inter_next g.tip g.incident g.base.1

theorem sing : Singular (sectionAt x z) := (prev_singular g.base.1).restrict inf_le_left

theorem rank (J : LabelSet) :
    projDim a (sectionAt x z) J = min (projDim a (prevKernel x) J) 3 := by
  have hw := projDim_add a (sectionAt x z) J
  have hp := projDim_add a (prevKernel x) J
  rw [g.dim] at hw
  rw [prev_dim g.base] at hp
  have hl : sectionAt x z ≤ prevKernel x := inf_le_left
  have hm := projDim_mono a hl J
  have he := dim_inf_in hl (show prevKernel x ⊓ (evaluate a J).ker ≤ prevKernel x from inf_le_left)
  rw [g.dim,prev_dim g.base,← inf_assoc,inf_eq_left.mpr hl] at he
  by_cases hs : prevKernel x ⊓ (evaluate a J).ker ≤ nextKernel z
  · have ht := Submodule.finrank_mono (inf_le_inf hl (le_refl (evaluate a J).ker))
    rw [g.avoid _ hs,finrank_bot] at hp ht
    omega
  have ht : sectionAt x z ⊓ (evaluate a J).ker < prevKernel x ⊓ (evaluate a J).ker :=
    lt_of_le_of_ne (inf_le_inf hl le_rfl) fun he' => hs (he'.ge.trans (inf_le_left.trans inf_le_right))
  have := Submodule.finrank_lt_finrank_of_lt ht
  omega

theorem full : used a (sectionAt x z) = used a (prevKernel x) := by
  apply Finset.Subset.antisymm (used_mono (show sectionAt x z ≤ prevKernel x from inf_le_left))
  intro i hi
  have hp : 0 < projDim a (prevKernel x) {i} := projDim_pos.mpr ⟨i,by simp,hi⟩
  have hh : 0 < projDim a (sectionAt x z) {i} := by rw [g.rank]; omega
  simpa using projDim_pos.mp hh

end GeneralCut

end
end OctonionRank.RankTwenty
