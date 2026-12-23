module

public import OctonionRank.RankTwenty.BoardPrune

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

open Initial Edge
namespace Board
variable {T : Index (Γ × ℤ)} {x z u v w : Γ} {L K : List Γ}

def Generates (x z u v : Γ) :=
  difIdeal Γ ≤ Ideal.span ({gap x,gap z,gap u,gap v} : Set (Twists Γ))

theorem Generates.extra (h : Generates x z u v) :
    difIdeal (Γ × ℤ) ≤ Ideal.span ({gap (x,0),gap (z,0),gap (u,0),gap (v,0),gap (0,1)} :
      Set (Twists (Γ × ℤ))) := by
  let I := Ideal.span ({gap (x,0),gap (z,0),gap (u,0),gap (v,0),gap (0,1)} :
      Set (Twists (Γ × ℤ)))
  have h₁ : difIdeal Γ ≤ Ideal.comap (send (incl Γ)) I := by
    apply h.trans
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl|rfl|rfl|rfl) <;> rw [SetLike.mem_coe,Ideal.mem_comap,send_gap] <;>
      apply Ideal.subset_span <;> simp [incl]
  apply dif_le
  rintro ⟨g,n⟩
  have h₂ : send (incl Γ) (gap g) ∈ I := h₁ (gap_mem _)
  rw [send_gap] at h₂
  rw [show (g,n) = incl Γ g + n • (0,(1:ℤ)) by simp [incl],gap_add]
  exact I.add_mem h₂ (I.mul_mem_left _ (gap_smul (Ideal.subset_span (by simp)) _))

def basePoint (x z u v : Γ) := pointTest (x,(0:ℤ)) (z,0) (u,0) (v,0)

def OnBase (T : Index (Γ × ℤ)) (x z u v w : Γ) :=
  SpinIndex T (x,0) (z,0) (u,0) (v,0) (w,0)

theorem point_gap (h : OnBase T x z u v w) (hp : Poly T) (hg : Generates x z u v) (g : Γ) :
    project T (basePoint x z u v * gap (g,0)) = 0 := by
  let J := baseI (loss (bundle T (x,0))) (loss (bundle T (z,0)))
    (loss (bundle T (u,0))) (loss (bundle T (v,0)))
  have hl : difIdeal Γ ≤ Ideal.comap ((project T).comp (send (incl Γ)).toRingHom) J := by
    obtain ⟨hx,hz,hu,hv⟩ := base_imem (loss (bundle T (x,0))) (loss (bundle T (z,0)))
      (loss (bundle T (u,0))) (loss (bundle T (v,0)))
    refine hg.trans (Ideal.span_le.mpr ?_)
    rintro _ (rfl|rfl|rfl|rfl) <;>
      rw [SetLike.mem_coe,Ideal.mem_comap,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom,send_gap,project_gap]
    · exact hx
    · exact hz
    · exact hu
    exact hv
  have hm : project T (send (incl Γ) (gap g)) ∈ J := hl (gap_mem g)
  rw [send_gap] at hm
  have hi : project T (basePoint x z u v) ∈ J^12 := by
    rw [basePoint,pointTest,project_topBase]
    obtain ⟨hx,hz,hu,hv⟩ := base_imem (loss (bundle T (x,0))) (loss (bundle T (z,0)))
      (loss (bundle T (u,0))) (loss (bundle T (v,0)))
    exact power_next (power_mul (power_mul (mono_pow hx 3) (mono_pow hz 6)) (mono_pow hu 2)) hv
  have ht := power_next hi hm
  have hn : J^13 = ⊥ := (SpinIndex.lines h).base_nil hp.nil
  rw [show 12+1=(13:ℕ) by rfl,hn,Submodule.mem_bot] at ht
  rw [map_mul]
  exact ht

theorem point_drop (h : OnBase T x z u v w) (hp : Poly T) (hg : Generates x z u v) (g : Γ) :
    project T (basePoint x z u v * gap (g,1)) =
      project T (basePoint x z u v * gap (0,1)) := by
  have he := point_gap h hp hg g
  rw [show (g,(1:ℤ)) = (0,1)+(g,0) by simp,gap_add,mul_add,
    mul_left_comm (basePoint ..) (t _),map_add,map_mul _ (t _),he,mul_zero,add_zero]

end Board

end
end OctonionRank.RankTwenty.Hilbert
