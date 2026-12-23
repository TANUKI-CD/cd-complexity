module

public import OctonionRank.RankTwenty.ConeSaturation

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace Cone
open MvPolynomial

variable (B : Cone F (Degrees ι) X σ)

def prodVars (F : Type*) [Field F] (w : List σ) : MvPolynomial σ F :=
  (w.map MvPolynomial.X).prod

def coordProd (w : List σ) := (w.map B.coord).prod
def degree (w : List σ) := (w.map B.deg).sum

omit [DecidableEq ι] in
theorem presents_word (w : List σ) : B.Presents (B.degree w) (B.coordProd w) (prodVars F w) := by
  induction w with
  | nil => exact B.one_presents
  | cons j w ih => exact (B.variable_presents j).prod ih

omit [DecidableEq ι] in
theorem op_word (w : List σ) (u : X → E) :
    (B.action E).word w u = B.coordProd w • u := by
  induction w with
  | nil => exact (one_smul (X → F) u).symm
  | cons j w ih =>
    rw [Action.word_cons,op,ih,← mul_smul]
    rfl

omit [DecidableEq ι] in
theorem action_count (w : List σ) : (B.action E).count w = B.degree w := rfl

omit [Field F] [DecidableEq ι] in
@[simp] theorem degree_cons (j : σ) (w : List σ) :
    B.degree (j::w) = B.deg j + B.degree w := rfl

end Cone

namespace Cone.Complete
open Cone
variable (hb : B.Complete)
include hb

theorem degree_nonneg (w : List σ) (i : ι) : 0 ≤ B.degree w i := by
  induction w with
  | nil => exact le_rfl
  | cons j w ih =>
    rw [degree_cons,Pi.add_apply]
    exact add_nonneg (Standard.nonneg (A := B.action F) hb.standard i j) ih

theorem word_ideal [Fintype ι] (w : List σ) :
    prodVars F w ∈ ∏ i, (B.block i)^(B.degree w i).toNat := by
  induction w with
  | nil =>
    simp only [prodVars,degree,List.map_nil,List.prod_nil,List.sum_nil,Pi.zero_apply,
        Int.toNat_zero,pow_zero,Finset.prod_const_one]
    simp
  | cons j w ih =>
    have hq : MvPolynomial.X j ∈ ∏ i, (B.block i)^(B.deg j i).toNat := by
      obtain ⟨k,hk⟩ := hb.standard j
      rw [Finset.prod_eq_single_of_mem k (Finset.mem_univ _)]
      · rw [hk]
        simp [axis]
        exact Ideal.subset_span ⟨j,hk,rfl⟩
      intro i _ hi
      simp [hk,axis,hi]
    have he (i : ι) : (B.degree (j :: w) i).toNat =
        (B.deg j i).toNat + (B.degree w i).toNat := by
      rw [degree_cons,Pi.add_apply]
      exact Int.toNat_add
        (Standard.nonneg (A := B.action F) hb.standard i j) (hb.degree_nonneg w i)
    simp_rw [he,pow_add,Finset.prod_mul_distrib]
    exact Ideal.mul_mem_mul hq ih

theorem word_high [Fintype ι] (w : List σ) (n : ℕ) (hw : ∀ i, (n : ℤ) ≤ B.degree w i) :
    prodVars F w ∈ (∏ i, B.block i)^n := by
  rw [← Finset.prod_pow]
  have hl : (∏ i, (B.block i)^(B.degree w i).toNat) ≤ ∏ i, (B.block i)^n := by
    apply Finset.prod_le_prod
    intro i _
    have := hw i
    exact Ideal.pow_le_pow_right (by omega)
  exact hl (hb.word_ideal w)

theorem local_word [Fintype ι] [Finite σ] [IsAlgClosed F]
    (hm : Stable (B.action E) M) (hl : ∀ x, LocalAt B M x g u) :
    ∃ n : ℕ, ∀ w : List σ, (∀ i, (n : ℤ) ≤ B.degree w i) →
      (B.action E).word w u ∈ M (g + B.degree w) := by
  obtain ⟨n,hn⟩ := hb.saturate hm hl
  refine ⟨n,fun w hw => ?_⟩
  rw [op_word]
  exact (B.presents_word w).of_local hm (hn (hb.word_high w n hw))

end Cone.Complete

end
end OctonionRank.RankTwenty.Hilbert
