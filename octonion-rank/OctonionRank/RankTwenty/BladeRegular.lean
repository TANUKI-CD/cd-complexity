module

public import OctonionRank.RankTwenty.BladeBasis

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A D : X → Three → Vec 8 F} {a b c : X → Vec 8 F}

theorem regular_partner (ha : RegV B o u a) (hb : RegV B o v b) :
    RegV B o (u+v) (fun t => partner (a t) (b t)) :=
  RegV.apply (p := fun t => partnerL (a t)) (fun l => ha.linear (partnerR l)) hb

theorem regular_blade (ha : RegV B o u a) (hb : RegV B o v b) (hc : RegV B o w c)
    (l : Vec 8 F) : RegV B o (u+v+w) (fun t => blade (a t) (b t) (c t) l) := by
  rw [show u+v+w=u+(w+v) by abel]
  exact regular_partner ha (regular_partner (hc.linear (partnerR l)) hb)

theorem reg_solve {f : X → F} (hf : Reg B o u f) (ha : RegV B o v a)
    (he : ∀ᶠ t in B.near o, a t = f t • b t) (hn : f o ≠ 0) :
    RegV B o (v-u) b := by
  rw [sub_eq_neg_add]
  apply (RegV.smul (hf.inv hn) ha).congr
  filter_upwards [he,hf.nonzero hn] with t ht ht'
  change (f t)⁻¹ • a t = _
  rw [ht,inv_smul_smul₀ ht']

theorem reg_turn (hp : RegV B o x p) (hn : p o ≠ 0)
    (ha : RegularColumns B o (triple u v w) A)
    (he : ∀ᶠ t in B.near o, ∀ l, productMap (A t) l = zornPolar (p t) l • q t) :
    RegV B o (u+v+w-x) q := by
  let l := normal (p o)
  have hr : Reg B o x (fun t => zornPolar (p t) l) := hp (zornPolarForm.flip l)
  exact reg_solve hr (regular_blade (u := u) (v := v) (w := w) (ha 0) (ha 1) (ha 2) l)
    (he.mono fun t ht => ht l) (by change zornPolar (p o) (normal (p o)) ≠ 0; rw [normal_one hn]; exact one_ne_zero)

theorem regular_turn (hp : RegV B o x p)
    (hn : ∀ t, NullFlag (W t) (p t) (q t)) (hi : ∀ t, BasisOn (W t) (A t))
    (hf : Filtered B steps (triple u v w) A) :
    RegV B o (u+v+w-x) (fun t => turn (p t) (A t)) := by
  obtain ⟨D,hD,ht⟩ := hf.adapt o
  apply reg_turn hp (hn o).first.1 hD
  filter_upwards [ht] with t he l
  rw [blade_formula (hn t) ((hi t).move he),turn_triangle (hn t).sing
    ((hi t).mem _) ((hi t).mem _) he]

theorem family_section (hn : ∀ t, NullFlag (W t) (p t) (q t))
    (hp : ∀ t, RegV B t x p) (hq : ∀ t, RegV B t z q) : Family B W 3 := by
  have he : nulls (prevKernel ∘ p) (fun t => zornLeft (q t)) = W := by
    funext t
    exact (hn t).space.symm
  have hh := (prev_family (fun t => (hn t).first) hp).kernel
    (regularMap_of_const (p := fun t => zornLeft (q t))
      (fun t l => (hq t).linear (zornRight l)) _) (s := 3)
      (fun t => by rw [he]; exact (hn t).dim)
  rwa [he] at hh

end Triality

end
end OctonionRank.RankTwenty.Hilbert
