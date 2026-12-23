module

public import OctonionRank.RankTwenty.BladeAdapt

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

def plucker (F : Type*) [Field F] [Module F E] (a : Three → E) :=
  wedge F (a 0) (a 1)

theorem plucker_move {a b : Three → E} (h : Triangular F steps a b) :
    plucker F b = plucker F a := by
  obtain ⟨he,hf,_⟩ := triangle.mp h
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hf
  rw [plucker,he,sub_eq_iff_eq_add.mp ht.symm,map_add,map_smul,wedge_same,smul_zero,zero_add]
  rfl

theorem adapt_middle (hn : A o 0 ≠ 0)
    (h₀ : RegV B o u (fun t => A t 0))
    (h₁ : RegV B o (u+v) (fun t => plucker F (A t))) :
    ∃ b, RegV B o v b ∧
      ∀ᶠ t in B.near o, b t - A t 1 ∈ Submodule.span F {A t 0} := by
  let l : Module.Dual F (Vec 8 F) := zornPolarForm.flip (normal (A o 0))
  have hl : l (A o 0) ≠ 0 := (normal_one hn).trans_ne one_ne_zero
  have hh := RegV.smul ((h₀ l).inv hl) (h₁.linear (LinearMap.applyₗ l))
  rw [neg_add_cancel_left] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [(h₀ l).nonzero hl] with t ht
  change (l (A t 0))⁻¹ • wedge F (A t 0) (A t 1) l - A t 1 ∈ _
  rw [wedge_apply,smul_sub,inv_smul_smul₀ ht,sub_right_comm,sub_self,zero_sub]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self _)))

structure Volume (B : Cone F (Degrees ι) X σ) (W : X → Space F) (A : X → Three → Vec 8 F)
    (p q : X → Vec 8 F) (x z u v w : Degrees ι) : Prop where
  flag : ∀ t, NullFlag (W t) (p t) (q t)
  basis : ∀ t, BasisOn (W t) (A t)
  orient : ∀ t, turn (p t) (A t) = q t
  rp : ∀ t, RegV B t x p
  rq : ∀ t, RegV B t z q
  weight : u+v+w = x+z
  filtered : Filtered B steps (triple u v w) A

theorem of_plucker (hn : ∀ t, NullFlag (W t) (p t) (q t))
    (hi : ∀ t, BasisOn (W t) (A t)) (ht : ∀ t, turn (p t) (A t) = q t)
    (hp : ∀ t, RegV B t x p) (hq : ∀ t, RegV B t z q)
    (h₀ : ∀ o, RegV B o u (fun t => A t 0))
    (h₁ : ∀ o, RegV B o (u+v) (fun t => plucker F (A t))) (hd : u+v+w = x+z) :
    Volume B W A p q x z u v w := by
  refine ⟨hn,hi,ht,hp,hq,hd,fun t => (hi t).independent,fun o => ?_⟩
  obtain ⟨b,hb,he⟩ := adapt_middle ((hi o).independent.ne_zero 0) (h₀ o) (h₁ o)
  obtain ⟨c,hc,hf⟩ := adapt_last hn hi ht hp hq (h₀ o) hb he
  rw [← hd,show u+v+w-u-v=w by abel] at hc
  refine ⟨fun t => ![A t 0,b t,c t],?_,(he.and hf).mono fun t hh => triangle.mpr ⟨rfl,hh⟩⟩
  intro i
  fin_cases i
  · exact h₀ o
  · exact hb
  exact hc

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem geometry : Geometry B W p q x z u v w := by
  exact ⟨h.flag,h.rp,h.rq,steps,A,h.filtered,funext fun t => (h.basis t).span (h.flag t).dim⟩

theorem along (f : Y → X) :
    Volume (B.along f) (W ∘ f) (A ∘ f) (p ∘ f) (q ∘ f) x z u v w :=
  ⟨fun _ => h.flag _,fun _ => h.basis _,fun _ => h.orient _,
    fun t => (h.rp (f t)).along,fun t => (h.rq (f t)).along,h.weight,h.filtered.along f⟩

theorem first (o : X) : RegV B o u (fun t => A t 0) := by
  obtain ⟨D,hD,ht⟩ := h.filtered.adapt o
  exact (hD 0).congr (ht.mono fun _ he => (triangle.mp he).1)

theorem second (o : X) : RegV B o (u+v) (fun t => plucker F (A t)) := by
  obtain ⟨D,hD,ht⟩ := h.filtered.adapt o
  exact ((hD 0).bilinear (hD 1) (wedge F)).congr (ht.mono fun _ he => plucker_move he)

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
