module

public import OctonionRank.RankTwenty.MapVolume

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {a b : Three → Vec 8 F} {l m : Form F} {W : Space F}
  {f : Vec 8 F →ₗ[F] E} {i : Three}

def skewMap (F : Type*) [Field F] : Square8 F →ₗ[F] Row F :=
  LinearMap.llcomp F (Form F) (Vec 8 F) (Form F →ₗ[F] F) (Module.Dual.eval F (Vec 8 F))

theorem skew_apply (T : Square8 F) (l m : Form F) :
    skewMap F T l m = m (T l) := rfl

theorem skew_injective (F : Type*) [Field F] : Function.Injective (skewMap F) := by
  intro S T he
  apply LinearMap.ext
  intro l
  apply polar_ext
  intro u
  exact congrArg (fun R : Row F => R l (zornPolarForm.flip u)) he

theorem skew_wedge (u v : Vec 8 F) :
    skewMap F (wedge F u v) = minorPair u v := by
  ext l m
  rw [skew_apply,wedge_apply,map_sub,map_smul,map_smul,minorPair_apply,smul_eq_mul,smul_eq_mul]

theorem assemble_single (a : Three → Vec 8 F) (i : Three) :
    assemble a (Pi.single i (1:F)) = minorPair (a (i+1)) (a (i+2)) := by
  ext l m
  simp [assemble_apply,Pi.single_apply,components]

theorem mapped_dim (p : E →ₗ[F] V) (P : Submodule F E) [FiniteDimensional F P]
    (h : Function.Injective p) : finrank F (P.map p) = finrank F P := by
  have hh := sub_rank p P
  rwa [LinearMap.ker_eq_bot.mpr h,inf_bot_eq,finrank_bot,add_zero] at hh

set_option maxHeartbeats 1500000 in
theorem rows_eq (ha : LinearIndependent F a) : (skewPart F a).map (skewMap F) = collection F a := by
  refine Submodule.eq_of_le_of_finrank_le (K := F) (V := Row F) ?_ ?_
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change skewMap F (wedge F _ _) ∈ collection F a
    rw [skew_wedge]
    have he (i : Three) : minorPair (a (i+1)) (a (i+2)) ∈ collection F a :=
      ⟨_,assemble_single a i⟩
    rcases k with ⟨⟨i,j⟩,h⟩
    change i < j at h
    fin_cases i <;> fin_cases j <;> try exact absurd h (by decide)
    · exact he 2
    · refine ⟨-Pi.single 1 (1:F),?_⟩
      change assemble a _ = minorPair (a 0) (a 2)
      rw [map_neg,assemble_single]
      change -minorPair (a 2) (a 0) = minorPair (a 0) (a 2)
      ext l m
      rw [LinearMap.neg_apply,LinearMap.neg_apply,minorPair_apply,minorPair_apply]
      ring
    exact he 0
  have hh := mapped_dim (F := F) (E := Square8 F) (V := Row F) (skewMap F)
    (skewPart F a) (skew_injective F)
  rw [hh,skewPart,
    finrank_span_eq_card (wedge_independent ha),collection_dim ha,finrank_self]
  have h := ordered_card Three
  rw [Fintype.card_fin] at h
  omega

end Triality

end
end OctonionRank.RankTwenty.Hilbert
