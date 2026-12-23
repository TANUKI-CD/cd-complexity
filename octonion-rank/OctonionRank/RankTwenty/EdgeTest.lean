module

public import OctonionRank.RankTwenty.EdgeOffsets

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}

open Triality CyclicTest
variable {x z u v w : Γ} {l r : ℤ}


theorem Controlled.tested (h : A.Controlled x z u v w)
    (hl : A.small (l+r)) (hm : A.large m) (hr : 0 ≤ r) (he : l+r ≤ m) :
    Tested (A.residue - shiftedBand A l m r) (x,0) (z,0) (u,0) (v,0) (w,0) 0 := by
  have hh := h.on_residue.sub ((satisfies_cut h.left l m).sub (h.on_negative (l+r) (m+r)))
  rw [send_relations] at hh
  have hd := congrArg (incl Γ) h.det
  simp only [map_add] at hd
  exact tested_small ((satisfies_iff hd).mp hh).spinIndex (shifted_order hl hm hr he)

structure Window (P : Edge Γ × Edge Γ) (l m : ℤ) : Prop where
  first : P.1.small (l+27)
  second : P.2.small (l+26)
  hiFirst : P.1.large m
  hiSecond : P.2.large m
  le : l+27 ≤ m

structure Ready (P : Edge Γ × Edge Γ) (x z u v w : Γ) : Prop where
  first : P.1.Controlled x z u v w
  second : P.2.Controlled x z u v w

def positive (P : Edge Γ × Edge Γ) (l m : ℤ) := cut P.1.1 l m - cut P.2.1 l m

def negative (P : Edge Γ × Edge Γ) (l m : ℤ) :=
  subst (reverse Γ) (cut P.1.2 (l+27) (m+27)) -
  subst (reverse Γ) (cut P.2.2 (l+26) (m+26))

namespace Ready
variable {P : Edge Γ × Edge Γ} (h : Ready P x z u v w)
include h

theorem eventual : ∀ᶠ n : ℤ in atTop, Window P (-n) n := by
  obtain ⟨i,hi⟩ := h.first.low
  obtain ⟨j,hj⟩ := h.second.low
  obtain ⟨F,a,hF,ho⟩ := h.first.high
  obtain ⟨G,b,hG,hp⟩ := h.second.high
  filter_upwards [eventually_ge_atTop (27-i),eventually_ge_atTop (26-j),
    eventually_ge_atTop a,eventually_ge_atTop b,eventually_ge_atTop (27:ℤ)]
    with n h₁ h₂ h₃ h₄ h₅
  exact ⟨small.mono (A := P.1) (l := i) hi (by omega),
    small.mono (A := P.2) (l := j) hj (by omega),⟨F,hF.mono h₃,ho⟩,
    ⟨G,hG.mono h₄,hp⟩,by omega⟩

theorem polynomial (l m : ℤ) : Poly (positive P l m) :=
  (poly_cut h.first.poly l m).sub (poly_cut h.second.poly l m)

theorem integral (l m : ℤ) : Whole (positive P l m) :=
  (whole_cut h.first.whole l m).sub (whole_cut h.second.whole l m)

theorem pair (l m : ℤ) : Satisfies (positive P l m) (pairSet x z u v w) :=
  (satisfies_cut h.first.pair l m).sub (satisfies_cut h.second.pair l m)

theorem error (hW : Window P l m) :
    Tested ((P.1-P.2).residue - (positive P l m - negative P l m))
      (x,0) (z,0) (u,0) (v,0) (w,0) 0 := by
  have he := h.first.tested hW.first hW.hiFirst (by decide) hW.le
  have ho := h.second.tested hW.second hW.hiSecond (by decide) (by have := hW.le; omega)
  have ht := he.sub ho
  rw [residue_sub h.first.finite h.second.finite,
    show P.1.residue-P.2.residue-(positive P l m-negative P l m) =
      (P.1.residue-shiftedBand P.1 l m 27) - (P.2.residue-shiftedBand P.2 l m 26) by
      unfold shiftedBand positive negative; abel]
  rwa [sub_zero] at ht

end Ready

end Edge

end
end OctonionRank.RankTwenty.Hilbert
