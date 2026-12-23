module

public import OctonionRank.RankTwenty.MapRadical

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System Matrix
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ} {o : X} {g h d : Γ}
  {A D : Three → Vec 8 F} {W : Space F} {L M : Map8 F} {H : Pack F E}
  {p q r : Row F} {l m n : Form F} {u v w : Vec 3 F} {a b c : Factors F} {T S : Maps F}

def values (A : Three → Vec 8 F) : Pack F E →ₗ[F] (Three → E) :=
  LinearMap.pi fun i => extract (dualOf A) i

theorem values_assemble (ha : LinearIndependent F A) (v : Three → E) :
    values A (assemble A v) = v :=
  funext (extract_assemble (dual_of ha) v)

theorem assemble_values (ha : LinearIndependent F A) (h : H ∈ collection E A) :
    assemble A (values A H) = H := by
  obtain ⟨v,rfl⟩ := h
  rw [values_assemble ha]

theorem values_unpack (ha : LinearIndependent F A) (T : Pack F E) (i : Three) :
    values A T i = unpack A T (A i) := (resolve_at (dual_of ha) T i).symm

theorem values_pack (ha : LinearIndependent F A) (L : Vec 8 F →ₗ[F] E) :
    values A (pack A L) = L ∘ A := values_assemble ha _

def pushPack (l : E →ₗ[F] V) : Pack F E →ₗ[F] Pack F V :=
  LinearMap.llcomp F (Form F) (Form F →ₗ[F] E) (Form F →ₗ[F] V)
    (LinearMap.llcomp F (Form F) E V l)

theorem push_apply (f : E →ₗ[F] V) (T : Pack F E) (l m : Form F) :
    pushPack f T l m = f (T l m) := rfl

theorem values_push (A : Three → Vec 8 F) (f : E →ₗ[F] V) (T : Pack F E) :
    values A (pushPack f T) = f ∘ values A T := rfl

theorem push_assemble (A : Three → Vec 8 F) (f : E →ₗ[F] V) (v : Three → E) :
    pushPack f (assemble A v) = assemble A (f ∘ v) := by
  ext l m
  rw [push_apply,assemble_apply,assemble_apply,map_sum]
  simp only [map_smul,Function.comp_apply]

theorem push_pack (A : Three → Vec 8 F) (f : E →ₗ[F] V) (L : Vec 8 F →ₗ[F] E) :
    pushPack f (pack A L) = pack A (f.comp L) := by rw [pack_apply,push_assemble]; rfl

theorem push_mem (f : E →ₗ[F] V) (h : H ∈ collection E A) :
    pushPack f H ∈ collection V A := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨_,(push_assemble A _ _).symm⟩

end Triality

end
end OctonionRank.RankTwenty.Hilbert
