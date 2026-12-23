module

public import OctonionRank.RankTwenty.TestCuts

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

variable {U V : Space F} {T : Maps F} {x z u v : Vec 8 F} {L : Map8 F}

def intoSpace (W : Space F) (a : Three → Vec 8 F) (U : Space F) :
    Submodule F (Maps F) where
  carrier := {T | T ∈ collection (Vec 8 F) a ∧ ∀ v ∈ W, unpack a T v ∈ U}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => by rw [map_zero,LinearMap.zero_apply]; exact U.zero_mem⟩
  add_mem' := fun {T S} hT hS => ⟨Submodule.add_mem _ hT.1 hS.1,fun v hv => by
    rw [map_add,LinearMap.add_apply]; exact U.add_mem (hT.2 _ hv) (hS.2 _ hv)⟩
  smul_mem' := fun t T hT => ⟨Submodule.smul_mem _ _ hT.1,fun v hv => by
    rw [map_smul,LinearMap.smul_apply]; exact U.smul_mem _ (hT.2 _ hv)⟩

theorem mem_into : T ∈ intoSpace W a U ↔
    T ∈ collection (Vec 8 F) a ∧ ∀ v ∈ W, unpack a T v ∈ U := Iff.rfl

def radicalB (W : Space F) (a : Three → Vec 8 F) : Submodule F (Maps F) where
  carrier := {T | T ∈ collection (Vec 8 F) a ∧ Aligned W LinearMap.id (unpack a T)}
  zero_mem' := ⟨Submodule.zero_mem _,fun u v _ _ => by
    rw [map_zero,LinearMap.zero_apply,LinearMap.zero_apply,show partner _ 0 = 0 from map_zero (partnerL _)]
    exact (map_zero (partnerL _)).symm⟩
  add_mem' := fun {T S} hT hS => ⟨Submodule.add_mem _ hT.1 hS.1,fun u v hu hv => by
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,show partner _ (_+_) = _ from
      map_add (partnerL _) _ _,show partner _ (_+_) = _ from map_add (partnerL _) _ _]
    exact congrArg₂ (·+·) (hT.2 hu hv) (hS.2 hu hv)⟩
  smul_mem' := fun t T hT => ⟨Submodule.smul_mem _ _ hT.1,fun u v hu hv => by
    rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
    exact (map_smul (partnerL u) t _).trans ((congrArg (t • ·) (hT.2 hu hv)).trans
      (map_smul (partnerL v) t _).symm)⟩

theorem mem_radicalB : T ∈ radicalB W a ↔
    T ∈ collection (Vec 8 F) a ∧ Aligned W LinearMap.id (unpack a T) := Iff.rfl

theorem polar_partner (hu : u ∈ nextKernel z) (hv : v ∈ prevKernel z) (hz : Point z) :
    partner u v = beta z v u • z := by
  apply polar_ext
  intro w
  rw [← cyc_partner_polar,cyc_rot,cyc_rot,beta_scalar hz hv hu,zornPolar_smul_left,mul_comm]

theorem align_iff (n : NullFlag W x z) (h₂ : (2:F) ≠ 0) :
    Aligned W LinearMap.id L ↔
      (∀ v ∈ W, L v ∈ prevKernel z) ∧ ∀ u ∈ W, ∀ v ∈ W, beta z (L u) v = beta z (L v) u := by
  constructor
  · intro h
    have he (v : Vec 8 F) (hv : v ∈ W) : L v ∈ prevKernel z :=
      h.right h₂ (x := x) (by simpa) (Submodule.mem_map_of_mem hv)
    refine ⟨he,fun u hu v hv => ?_⟩
    have hh := h hv hu
    rw [id_apply,id_apply,polar_partner (n.right hv) (he _ hu) n.last,
      polar_partner (n.right hu) (he _ hv) n.last] at hh
    exact smul_left_injective F n.last.1 hh
  rintro ⟨he,h⟩ u v hu hv
  rw [id_apply,id_apply,polar_partner (n.right hu) (he _ hv) n.last,
    polar_partner (n.right hv) (he _ hu) n.last,h _ hu _ hv]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
