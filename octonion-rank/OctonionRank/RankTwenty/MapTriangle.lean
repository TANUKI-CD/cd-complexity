module

public import OctonionRank.RankTwenty.MapSemantics
public import Mathlib.Tactic.Module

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

variable {D : Vec 8 F →ₗ[F] (Three → F)} {v : Three → E} {T : Pack F E}

set_option maxHeartbeats 900000 in
theorem pack_triangle (h : Triangular F steps a b) (f : Vec 8 F →ₗ[F] E) :
    pack b f = pack a f := by
  obtain ⟨s,t,u,h₀,h₁,h₂⟩ := triangle_expansion h
  ext l m
  rw [pack_apply,pack_apply,assembly,assembly]
  simp only [Function.comp_apply,h₀,h₁,h₂,map_add,map_smul,smul_eq_mul]
  module

theorem collection_eq_range (ha : LinearIndependent F a) :
    collection E a = (pack (E := E) a).range := by
  refine le_antisymm (fun T hT => ⟨_,collection_at ha hT⟩) ?_
  rintro _ ⟨f,rfl⟩
  exact pack_mem _ _

theorem collection_triangle (E : Type*) [AddCommGroup E] [Module F E]
    (ha : LinearIndependent F a) (h : Triangular F steps a b) :
    collection E b = collection E a := by
  rw [collection_eq_range ha,collection_eq_range (h.independent ha),
    show pack (E := E) b = pack a from LinearMap.ext (pack_triangle h)]

theorem BasisOn.swap {D : Vec 8 F →ₗ[F] (Three → F)}
    (ha : BasisOn W a) (hd : finrank F W = 3)
    (hT : T ∈ collection E a) (ht : Triangular F steps a b) (hD : DualTo D b) :
    ∀ v ∈ W, resolve D T v = unpack a T v := by
  have hT' : T ∈ collection E b := by rwa [collection_triangle _ ha.independent ht]
  intro v hv
  rw [(ha.move ht).eq_const hd hT' hD v hv]
  have hh : pack b (unpack a T) = T := (pack_triangle ht _).trans (collection_at ha.independent hT)
  exact (congrArg (fun Z => unpack b Z v) hh.symm).trans ((ha.move ht).unpack_pack hd _ v hv)

end Triality

end
end OctonionRank.RankTwenty.Hilbert
