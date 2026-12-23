module

public import OctonionRank.RankTwenty.MapCuts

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

variable {A : X → Three → Vec 8 F} {L M : X → Map8 F} {e : Degrees ι}
open CyclicTest

def pointPair (p : Vec 8 F) : Vec 8 F →ₗ[F] F →ₗ[F] F :=
  (LinearMap.mul F F).comp (zornPolarForm.flip (normal p))

theorem point_pair_scalar {p v : Vec 8 F} (hn : p ≠ 0) (hv : v ∈ Submodule.span F {p}) :
    zornPolar v (normal p) • p = v := by
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [zornPolar_smul_left,normal_one hn,mul_one]

theorem point_regular (hp : ∀ t, p t ≠ 0) (hr : ∀ t, RegV B t x p) :
    PairRegular B (pointPair ∘ p) (ray F p) (fun _ => ⊤) x := by
  intro o g k a b ha hb
  have hc : Reg B o (g-x) (fun t => zornPolar (a t) (normal (p t))) := by
    let l : Form F := zornPolarForm.flip (normal (p o))
    have hn : l (p o) ≠ 0 := (normal_one (hp _)).trans_ne one_ne_zero
    apply ((ha.1 l).div (hr o l) hn).congr
    filter_upwards [ha.2,(hr o l).nonzero hn] with t ht ht'
    change l (a t) / l (p t) = _
    apply (div_eq_iff ht').mpr
    exact (congrArg l (point_pair_scalar (hp t) ht)).symm.trans (map_smul l _ _)
  rw [show g+k-x = g-x+k by abel]
  exact hc.mul (RegV.scalar.mp hb.1)

theorem unit_lines (B : Cone F Γ X σ) :
    HasLines B (fun _ => (⊤ : Submodule F F)) (one 0) := by
  have h := hasLine (B := B) (u := fun _ => (1:F)) (fun _ => one_ne_zero) (fun _ => RegV.const _)
  have he : ray F (fun _ : X => (1:F)) = fun _ => ⊤ := by
    funext t
    apply top_unique
    intro v _
    exact Submodule.mem_span_singleton.mpr ⟨v,mul_one _⟩
  rw [he] at h
  exact h

namespace Volume
variable (h : Volume B W A p q x z u v w)
include h

theorem sym_cuts (h₂ : (2:F) ≠ 0) :
    ∃ l, Enumerates l (symD x z u v w) ∧
      Cuts B (radicals W A) (intoBundle W A (ray F p)) l := by
  apply (h.right_test.restrict (h.radical_le h₂)).symmetric h.geometry.lines
  · exact fun t T ht => ((align_iff (h.flag t) h₂).mp ht.2).2
  intro t T
  rw [intoBundle,mem_into,radicals,mem_radicalB,align_iff (h.flag t) h₂]
  have he := perfect_second (h.flag t)
  constructor
  · rintro ⟨hT,ht⟩
    have hh := fun v hv => (he.kernel _).mpr (ht v hv)
    refine ⟨⟨hT,fun _ hv => (hh _ hv).1,?_⟩,fun v hv w hw => (hh v hv).2 _ hw⟩
    intro v hv w hw
    exact ((hh v hv).2 _ hw).trans ((hh w hw).2 _ hv).symm
  rintro ⟨⟨hT,ht,_⟩,hg⟩
  exact ⟨hT,fun v hv => (he.kernel _).mp ⟨ht _ hv,fun w hw => hg _ hv _ hw⟩⟩

theorem point_cuts :
    ∃ l, Enumerates l (pointD x z u v w) ∧
      Cuts B (intoBundle W A (ray F p)) (fun _ => ⊥) l := by
  have hg := point_regular (fun t => (h.flag t).first.1) h.rp
  have hh := h.test (Y := intoBundle W A (ray F p)) (fun _ => le_rfl) hg
  apply hh.rectangle h.geometry.lines (unit_lines B)
  intro t T
  rw [Submodule.mem_bot]
  constructor
  · rintro rfl
    exact ⟨Submodule.zero_mem _,by rw [map_zero]; exact fun _ _ _ _ => rfl⟩
  rintro ⟨ht,he⟩
  by_contra hn
  obtain ⟨v,hv,hv'⟩ := ((h.basis t).nonzero ht.1).mp hn
  have hf : zornPolar (unpack (A t) T v) (normal (p t)) * 1 = 0 := he _ hv 1 trivial
  rw [mul_one] at hf
  have hx := point_pair_scalar (h.flag t).first.1 (ht.2 _ hv)
  rw [hf,zero_smul] at hx
  exact hv' hx.symm

end Volume

end Triality

end
end OctonionRank.RankTwenty.Hilbert
