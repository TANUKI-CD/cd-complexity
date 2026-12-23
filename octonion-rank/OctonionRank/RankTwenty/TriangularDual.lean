module

public import OctonionRank.RankTwenty.Triangular

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ τ : Type*} {r : ρ → ℤ} {a b : ρ → E} {s : Set ρ} {i j : ρ} {e : E}

variable [DecidableEq ρ] {l m : E →ₗ[F] (ρ → F)}

omit [DecidableEq ρ] in
theorem part_induction {P : E → Prop} (he : e ∈ part F a s)
    (seed : ∀ j ∈ s, P (a j)) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v)) (smul : ∀ r : F, ∀ u, P u → P (r • u)) : P e :=
  Submodule.span_induction (R := F) (s := a '' s) (p := fun u _ => P u) (fun _ ⟨j,hj,eq⟩ => eq ▸ seed j hj)
    zero (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) he

namespace DualTo
variable (h : DualTo l a)
include h

theorem single (i j : ρ) : l (a j) i = if i = j then 1 else 0 := by
  rw [h,Pi.single_apply]

theorem outside (he : e ∈ part F a s) (hi : i ∉ s) : l e i = 0 := by
  apply part_induction (P := fun e => l e i = 0) he
  · intro j hj
    rw [h.single,ite_eq_right (show i ≠ j from fun e => hi (e ▸ hj))]
  · simp
  · intro u v hu hv
    rw [map_add,Pi.add_apply,hu,hv,add_zero]
  intro r u hu
  rw [map_smul,Pi.smul_apply,hu,smul_zero]

theorem mem_part [Fintype ρ] (he : e ∈ Submodule.span F (Set.range a))
    (hi : ∀ i ∉ s, l e i = 0) : e ∈ part F a s := by
  rw [← h.reconstruct he]
  apply Submodule.sum_mem
  intro i _
  by_cases h' : i ∈ s
  · exact Submodule.smul_mem _ _ (part_mem _ _ h')
  rw [hi i h',zero_smul]
  exact Submodule.zero_mem _

theorem erase [Fintype ρ] {t : Finset ρ} (he : e ∈ part F a (↑t)) :
    e ∈ part F a (↑(t.erase i)) ↔ l e i = 0 := by
  refine ⟨fun h' => h.outside h' (by simp),fun hz => ?_⟩
  apply h.mem_part (by rw [← part_univ]; exact part_mono (Set.subset_univ _) he)
  intro j hj
  by_cases hji : j = i
  · rwa [hji]
  exact h.outside he (fun h' => hj (Finset.mem_erase.mpr ⟨hji,h'⟩))

theorem comparison (k : DualTo m b) (ht : Triangular F r a b)
    (hm : ∀ j ∈ s, r j ≤ r i) (he : e ∈ part F b s) : l e i = m e i := by
  apply part_induction (P := fun e => l e i = m e i) he
  · intro j hj
    have hh : l (b j - a j) i = 0 :=
      h.outside (ht j) (not_lt.mpr (hm j hj))
    rw [map_sub,Pi.sub_apply,h.single,sub_eq_zero] at hh
    rw [hh,k.single]
  · simp
  · intro u v hu hv
    rw [map_add,map_add,Pi.add_apply,Pi.add_apply,hu,hv]
  intro r u hu
  rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,hu]

end DualTo

end
end OctonionRank.RankTwenty.Hilbert
