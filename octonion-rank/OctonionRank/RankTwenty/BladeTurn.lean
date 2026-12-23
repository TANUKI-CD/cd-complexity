module

public import OctonionRank.RankTwenty.BladeRank

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X ι : Type*} {B : Cone F Γ X σ}
  {x z a b c u v w : Vec 8 F} {W : Space F}
  {o : X} {g h' k : Γ} {f : X → F} {p q r : X → Vec 8 F}

variable {t : F} {l : Vec 8 F} {A D : Three → Vec 8 F}

/-- Evaluation at any vector pairing to one with x yields the other
kernel vector, with scale determined by the ordered three-space. -/
def turn (x : Vec 8 F) (A : Three → Vec 8 F) := productMap A (normal x)

variable (n : NullFlag W x z) (h : BasisOn W A)
include n h

theorem turn_ne : turn x A ≠ 0 :=
  blade_nonzero n h (normal_one n.first.1)

theorem turn_mem : turn x A ∈ Submodule.span F {z} := blade_image n h _

theorem turn_flag : NullFlag W x (turn x A) := by
  have hm := turn_mem n h
  refine ⟨n.first,⟨turn_ne n h,next_singular n.first.1 _
    (((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_next.mpr n.product)) hm)⟩,
    n.left,mem_P_iff.mp (n.lineC.ge hm),n.dim⟩

theorem blade_formula (v : Vec 8 F) :
    productMap A v = zornPolar x v • turn x A := by
  have hp : zornPolar x (v - zornPolar x v • normal x) = 0 := by
    change zornPolarForm x _ = 0
    rw [map_sub,map_smul]
    change zornPolar x v - zornPolar x v * zornPolar x (normal x) = 0
    rw [normal_one n.first.1,mul_one,sub_self]
  have ht := blade_kill n h hp
  rw [map_sub,map_smul,sub_eq_zero] at ht
  exact ht

theorem turn_as : ∃ s : F, s ≠ 0 ∧ turn x A = s • z := by
  obtain ⟨s,he⟩ := Submodule.mem_span_singleton.mp (turn_mem n h)
  exact ⟨s,fun hs => turn_ne n h (by rw [← he,hs,zero_smul]),he.symm⟩

omit n h in
theorem turn_setup (hx : Point x) (ha : BasisOn W A) (hl : W ≤ prevKernel x)
    (hd : finrank F W = 3) : NullFlag W x (turn x A) := by
  obtain ⟨z,hz⟩ := nullFlag_of_prev hx hl hd
  exact turn_flag hz ha

omit n h in
theorem turn_apply (hx : Point x) (ha : BasisOn W A) (hl : W ≤ prevKernel x)
    (hd : finrank F W = 3) (v : Vec 8 F) :
    productMap A v = zornPolar x v • turn x A :=
  blade_formula (turn_setup hx ha hl hd) ha v

end Triality

end
end OctonionRank.RankTwenty.Hilbert
