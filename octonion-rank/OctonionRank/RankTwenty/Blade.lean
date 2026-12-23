module

public import OctonionRank.RankTwenty.KernelFlags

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
  {o : X} {g h k : Γ} {f : X → F} {p q r : X → Vec 8 F}

variable {t : F} {l : Vec 8 F} {A D : Three → Vec 8 F}

theorem nestedL (ha : zornNorm a = 0) (v : Vec 8 F) : partner a (partner v a) = 0 :=
  (partner_eq_zero _ _).mpr (partner_right ha _)

theorem nestedR (ha : zornNorm a = 0) (v : Vec 8 F) : partner (partner a v) a = 0 :=
  (partner_eq_zero _ _).mpr (mem_next.mpr (mem_prev.mp (partner_mem ha _)))

theorem commuteL (hs : Singular W) (ha : a ∈ W) (hb : b ∈ W) (v : Vec 8 F) :
    partner a (partner v b) = - partner b (partner v a) := by
  have he := nestedL (hs _ (W.add_mem ha hb)) v
  rw [partner_sum_right,partner_add,partner_sum_right,partner_sum_right,
    nestedL (hs _ ha),nestedL (hs _ hb),zero_add,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem commuteR (hs : Singular W) (ha : a ∈ W) (hb : b ∈ W) (v : Vec 8 F) :
    partner (partner a v) b = - partner (partner b v) a := by
  have he := nestedR (hs _ (W.add_mem ha hb)) v
  rw [partner_add,partner_add,partner_sum_right,partner_sum_right,
    nestedR (hs _ ha),nestedR (hs _ hb),zero_add,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

def blade (a b c : Vec 8 F) := (partnerL a).comp ((partnerR b).comp (partnerL c))

theorem blade_apply : blade a b c v = partner a (partner (partner c v) b) := rfl

theorem blade_middle (hs : Singular W) (ha : a ∈ W) (hb : b ∈ W) :
    blade a b c v = -blade b a c v := commuteL hs ha hb _

theorem blade_end (hs : Singular W) (hb : b ∈ W) (hc : c ∈ W) :
    blade a b c v = -blade a c b v := by
  rw [blade_apply,commuteR hs hc hb,← partnerL_apply,map_neg]
  rfl

theorem blade_first_mem (ha : zornNorm a = 0) : blade a b c v ∈ prevKernel a :=
  partner_mem ha _

theorem blade_zero₁ (ha : zornNorm a = 0) : blade a a c v = 0 := nestedL ha _

theorem blade_zero₂ (hb : zornNorm b = 0) : blade a b b v = 0 := by
  rw [blade_apply,nestedR hb,← partnerL_apply,map_zero]

theorem blade_zero₃ (hs : Singular W) (ha : a ∈ W) (hb : b ∈ W) :
    blade a b a v = 0 := by rw [blade_end hs hb ha,blade_zero₁ (hs _ ha),neg_zero]

theorem nested_pair (hx : x ∈ nextKernel a) (v : Vec 8 F) :
    partner x (partner a v) = zornPolar x v • a := by
  apply polar_ext
  intro g
  rw [← cyc_partner_polar,← cyc_rot (partner a v),cyc_partner hx,zornPolar_smul_left,mul_comm]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
