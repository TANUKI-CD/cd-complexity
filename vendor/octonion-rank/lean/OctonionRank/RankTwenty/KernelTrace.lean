module

public import OctonionRank.RankTwenty.KernelWeights

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial
variable {T S : Index Γ} {x z u v w d : Γ} {a b : Twists Γ} {k : ℕ}

namespace Triality
variable {y : Γ}

variable {G : Index Γ}

def linSum (T : Index Γ) [Fintype ι] (D : ι → Γ) := ∑ i, project T (t (D i))
def sqSum (T : Index Γ) [Fintype ι] (D : ι → Γ) := ∑ i, (project T (t (D i)))^2

structure SpinEq (T : Index Γ) (x z u v w : Γ) : Prop where
  det : u+v+w = x+z
  a : linSum T (twice (first x z u v w)) = 8
  a₂ : sqSum T (twice (first x z u v w)) = 8
  b : linSum T (twice (second x z u v w)) = 8
  c : linSum T (twice (second z x u v w)) = 8

structure PairEq (T : Index Γ) (x z u v w d y : Γ) : Prop extends SpinEq T x z u v w where
  image : linSum T (first y z (u+d) (v+d) (w+d)) = linSum T (second x z u v w)
  ambient : linSum T (twice (first y z (u+d) (v+d) (w+d))) = 8
  change : bundle T y = bundle T x * (bundle T d)^3

theorem SpinEq.spinIndex (h : SpinEq T x z u v w) : SpinIndex T x z u v w := by
  obtain ⟨hd,a,a₂,b,c⟩ := h
  rw [linSum,first_trace] at a
  rw [sqSum,first_square] at a₂
  rw [linSum,second_trace] at b c
  have hh := bundle_det T hd
  exact ⟨hd,by rw [hh,xyz],a,alt_identity a a₂,b_identity hh b,c_identity hh c⟩

theorem shifted_dual {R : Type*} [CommRing R] {u v w d x y z : Rˣ}
    (h : tracePair (u*d)+tracePair (v*d)+tracePair (w*d)+tracePair (z/y)=8)
    (k : fourSum y z (u*d) (v*d) (w*d) = otherSum x z u v w) :
    fourDual x z u v w - ↑(x/z) = (d:R)*(8-otherSum x z u v w - ↑(y/z)) := by
  have e (v : Rˣ) : (d:R)*↑(v*d)⁻¹ = ↑v⁻¹ := by
    rw [mul_inv_rev,Units.val_mul,← mul_assoc,d.mul_inv,one_mul]
  rw [← k,← h]
  simp only [tracePair,fourSum,fourDual,inv_div]
  linear_combination -e u - e v - e w

theorem PairEq.pairIndex (h : PairEq T x z u v w d y) :
    PairIndex T x z u v w d y := by
  have ha := h.image
  have hb := h.ambient
  rw [linSum,linSum,first_sum,second_sum,bundle_add,bundle_add,bundle_add] at ha
  rw [linSum,first_trace,bundle_add,bundle_add,bundle_add] at hb
  refine ⟨bundle_det T h.det,h.spinIndex.spin,h.change,?_,shifted_dual hb ha⟩
  rw [← ha]
  simp only [fourSum,Units.val_mul]
  ring

end Triality

end
end OctonionRank.RankTwenty.Hilbert
