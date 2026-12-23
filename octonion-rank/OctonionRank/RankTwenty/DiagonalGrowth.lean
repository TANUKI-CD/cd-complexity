module

public import OctonionRank.RankTwenty.TangentAlternating

@[expose] public section

namespace OctonionRank.RankTwenty
open Module LinearMap
noncomputable section
variable {F : Type*} [Field F] {a b c : Factors F} {W P Y Z : Space F}
  {s G H D I : LabelSet} {x y z u v : Vec 8 F}

variable {p q w u' v' : Vec 8 F} {t r : F} {i j : Labels} {d : I → F}


variable {ι : Type*} {d₀ d₁ : ι → F}
def diagonalMap (d : ι → F) : (ι → F) →ₗ[F] (ι → F) :=
  LinearMap.pi (fun i => d i • LinearMap.proj i)

theorem diagonal_apply (d : ι → F) (q : ι → F) (i : ι) :
    diagonalMap d q i = d i * q i := rfl


/-- If the first diagonal step has room for only one extra direction,
the alternating lift gives an invariant extension by at most two. -/
theorem growth_small {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {U R : Submodule F V} {d e : V} {T : V →ₗ[F] V}
    (hu : U ≤ R) (ht : ∀ u ∈ U, T u ∈ R)
    (hd : d ∈ R) (hne : T d ∉ R) (he : T e ∈ R) (hm : T d + e ∈ R)
    (hsmall : finrank F R ≤ finrank F U + 1) :
    ∃ L : Submodule F V, U ≤ L ∧ (∀ v ∈ L, T v ∈ L) ∧ finrank F L ≤ finrank F U + 2 := by
  by_cases hh : U = R
  · subst R
    exact (hne (ht _ hd)).elim
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu hh)
  have hdu : d ∉ U := fun h => hne (ht _ h)
  have hd' := Submodule.eq_of_le_of_finrank_le
    (sup_le hu ((Submodule.span_singleton_le_iff_mem _ _).mpr hd))
    (by rw [span_grow hdu]; exact hsmall)
  let L := R ⊔ Submodule.span F {T d}
  have htl : R ≤ L.comap T := by
    rw [← hd']
    exact sup_le (fun v hv => Submodule.mem_sup_left (ht v hv))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
  have h₂ : T (T d) ∈ L := by
    have hl : T (T d + e) ∈ L := htl hm
    rw [map_add] at hl
    simpa using L.sub_mem hl (Submodule.mem_sup_left he)
  refine ⟨L,hu.trans le_sup_left,?_,?_⟩
  · have hl : L ≤ L.comap T :=
      sup_le htl ((Submodule.span_singleton_le_iff_mem _ _).mpr h₂)
    exact fun _ hv => hl hv
  unfold L
  rw [span_grow hne]
  omega

end
end OctonionRank.RankTwenty
