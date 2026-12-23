module

public import OctonionRank.RankTwenty.TripleNil

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


variable {ρ X : Type*} {a b : ρ → E} {r : ρ → ℤ} {d : ρ → Γ}
  {S : Submodule F E} {u v : E} {B : Cone F Γ X σ}

def outerFrame (F : Type*) [Field F] [Module F E] (a : ρ → E) (k : ρ × ρ) :=
  outer F (a k.1) (a k.2)

def outerSpace (S : Submodule F E) : Submodule F (TensorSquare F E) :=
  Submodule.span F {w | ∃ u ∈ S, ∃ v ∈ S, outer F u v = w}

theorem outer_mem (hu : u ∈ S) (hv : v ∈ S) : outer F u v ∈ outerSpace S :=
  Submodule.subset_span ⟨_,hu,_,hv,rfl⟩

theorem outer_le {P : Submodule F (TensorSquare F E)}
    (hp : ∀ u ∈ S, ∀ v ∈ S, outer F u v ∈ P) : outerSpace S ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,hu,_,hv,rfl⟩
  exact hp _ hu _ hv

theorem outer_span (ha : Submodule.span F (Set.range a) = S) :
    Submodule.span F (Set.range (outerFrame F a)) = outerSpace S := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (outer_le ?_)
  · rintro _ ⟨k,rfl⟩
    rw [← ha]
    exact outer_mem (Submodule.subset_span (Set.mem_range_self _))
      (Submodule.subset_span (Set.mem_range_self _))
  intro u hu v hv
  rw [← ha,← part_univ] at hu hv
  apply bilinear_part hu hv
  exact fun i _ j _ => Submodule.subset_span ⟨(i,j),rfl⟩

theorem outer_coeff (u v : E) (l m : Module.Dual F E) :
    coeff₂ l m (outer F u v) = l u * m v := map_smul m (l u) v

theorem DualTo.outer_eq [DecidableEq ρ] {l : E →ₗ[F] (ρ → F)}
    (h : DualTo l a) (i j : ρ × ρ) :
    coeff₂ ((LinearMap.proj i.1).comp l) ((LinearMap.proj i.2).comp l) (outerFrame F a j) =
      if i = j then 1 else 0 := by
  rw [outerFrame,outer_coeff]
  simp only [LinearMap.comp_apply,LinearMap.proj_apply,h.single,Prod.ext_iff]
  split_ifs <;> simp_all

theorem outer_independent [Fintype ρ] (h : LinearIndependent F a) :
    LinearIndependent F (outerFrame F a) := by
  classical
  obtain ⟨l,hl⟩ := exists_dualTo h
  refine Fintype.linearIndependent_iff.mpr fun f hf i => ?_
  have he := congrArg (coeff₂ ((LinearMap.proj i.1).comp l)
    ((LinearMap.proj i.2).comp l)) hf
  simpa [map_sum,hl.outer_eq] using he

end
end OctonionRank.RankTwenty.Hilbert
