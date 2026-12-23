module

public import OctonionRank.RankTwenty.KernelRelations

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

def pairing (x : Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F →ₗ[F] F :=
  LinearMap.mk₂ F (fun a b => cyc a x b) (fun _ _ _ => cyc_add_left ..)
    (fun _ _ _ => cyc_smul_left ..) (fun _ _ _ => map_add (cycForm _ _) _ _)
    (fun _ _ _ => cyc_smul_end ..)

theorem pairing_apply : pairing x a b = cyc a x b := rfl

open scoped Classical in
def normal (x : Vec 8 F) := if h : x ≠ 0 then Classical.choose (exists_polar_eq_one h) else 0

theorem normal_one (h : x ≠ 0) : zornPolar x (normal x) = 1 := by
  rw [normal,dite_eq_left h]
  exact Classical.choose_spec (exists_polar_eq_one h)

def beta (x : Vec 8 F) := pairing (normal x)

theorem beta_scalar (hx : Point x) (ha : a ∈ prevKernel x) (hb : b ∈ nextKernel x)
    (u : Vec 8 F) : cyc a u b = zornPolar x u * beta x a b :=
  pair_scalar hx ha hb (normal_one hx.1) u

theorem beta_zero (hx : Point x) (ha : a ∈ prevKernel x) (hb : b ∈ nextKernel x) :
    beta x a b = 0 ↔ zorn b a = 0 :=
  pair_zero hx ha hb (normal_one hx.1)

theorem regular_beta (hp : ∀ y, Point (p y)) (hr : RegV B o k p)
    (hq : q ∈ fibers B (prevKernel ∘ p) o g)
    (ht : r ∈ fibers B (nextKernel ∘ p) o h) :
    Reg B o (g+h-k) (fun y => beta (p y) (q y) (r y)) := by
  let e := normal (p o)
  have hv : Reg B o (g+h) (fun y => cyc (q y) e (r y)) :=
    RegV.scalar.mp (hq.1.bilinear ht.1 (pairing e))
  have hx : Reg B o k (fun y => zornPolar (p y) e) := hr (zornPolarForm.flip e)
  have hx' : zornPolar (p o) e = 1 := normal_one (hp o).1
  apply (hv.div hx (by rw [hx']; exact one_ne_zero)).congr
  filter_upwards [hq.2,ht.2,hx.nonzero (by rw [hx']; exact one_ne_zero)] with y hy hz hu
  rw [Pi.div_apply,beta_scalar (hp y) hy hz,mul_div_cancel_left₀ _ hu]


end Triality

end
end OctonionRank.RankTwenty.Hilbert
