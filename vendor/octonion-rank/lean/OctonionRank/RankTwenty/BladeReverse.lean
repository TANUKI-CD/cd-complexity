module

public import OctonionRank.RankTwenty.KappaOther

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

variable {A D : Three → Vec 8 F}

theorem reverse_turn (hz : Point z) (ha : BasisOn W A) (hl : W ≤ nextKernel z)
    (hd : finrank F W = 3) : ∃ p, NullFlag W p z ∧ turn p A = z := by
  obtain ⟨u,n⟩ := nullFlag_of_next hz hl hd
  obtain ⟨s,hs,ht⟩ := turn_as n ha
  have hn := smul_ne_zero hs n.first.1
  refine ⟨s • u,⟨⟨hn,by rw [zornNorm_smul,n.first.2,mul_zero]⟩,hz,
    mem_N_iff.mp ((commonN W).smul_mem s (mem_N_iff.mpr n.left)),hl,hd⟩,?_⟩
  have he : ∀ v, productMap A v = zornPolar (s • u) v • z := by
    intro v
    rw [blade_formula n ha,ht,smul_smul,zornPolar_smul_left,mul_comm]
  rw [turn,he,normal_one hn,one_smul]

theorem reverse_unique (n : NullFlag W x z) (m : NullFlag W u z) (ha : BasisOn W A)
    (hx : turn x A = z) (hu : turn u A = z) : x = u := by
  apply polar_ext
  intro l
  apply smul_left_injective F n.last.1
  change zornPolar x l • z = zornPolar u l • z
  rw [← hx,← blade_formula n ha,blade_formula m ha,hu,hx]

end Triality

open Filter Hilbert.System
namespace Triality
variable {X Y ι ρ : Type*} {B : Cone F (Degrees ι) X σ}
  {p q r : X → Vec 8 F} {W U V : X → Space F}
  {x y z u v w d : Degrees ι} {o : X}

variable {A : X → Three → Vec 8 F}

theorem reg_reverse (hq : RegV B o z q) (hn : q o ≠ 0)
    (ha : RegularColumns B o (triple u v w) A)
    (he : ∀ᶠ t in B.near o, ∀ l, productMap (A t) l = zornPolar (p t) l • q t) :
    RegV B o (u+v+w-z) p := by
  intro m
  obtain ⟨l,hl⟩ := (zornPolarForm.toDual zornPolarForm_nondegenerate).surjective m
  have hm (b : Vec 8 F) : m b = zornPolar b l := by
    rw [← hl,zornPolar_symm]
    rfl
  let f := zornPolarForm.flip (normal (q o))
  have hf : f (q o) ≠ 0 := (normal_one hn).trans_ne one_ne_zero
  have hr := regular_blade (u := u) (v := v) (w := w) (ha 0) (ha 1) (ha 2) l
  apply ((hr f).div (hq f) hf).congr
  filter_upwards [he,(hq f).nonzero hf] with t ht ht'
  change f (productMap (A t) l) / f (q t) = m (p t)
  rw [ht,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ ht',hm]

end Triality

end
end OctonionRank.RankTwenty.Hilbert
