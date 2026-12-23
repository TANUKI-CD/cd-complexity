module

public import OctonionRank.RankTwenty.EdgeCorner

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}

variable {l : ℤ}

def cut (P : ℤ → Index (Γ × ℤ)) (l m : ℤ) :=
  ∑ c ∈ Finset.Ico l m, twist (t (0,-c)) (P c)

def reverse (Γ : Type*) [AddCommGroup Γ] : Γ × ℤ →+ Γ × ℤ where
  toFun p := (p.1,-p.2)
  map_zero' := by simp
  map_add' := by intro p q; simp [add_comm]

def band (A : Edge Γ) (l m : ℤ) := cut A.1 l m - subst (reverse Γ) (cut A.2 l m)

def strip (P : ℤ → Index (Γ × ℤ)) (l m : ℤ) (g : Γ) (n c : ℤ) :=
  if c ∈ Finset.Ico l m then value (P c) (g,n+c) else 0

theorem strip_support (P : ℤ → Index (Γ × ℤ)) (l m : ℤ) (g : Γ) (n : ℤ) :
    Function.support (strip P l m g n) ⊆ ↑(Finset.Ico l m) := by
  intro c hc
  by_contra h
  exact hc (ite_eq_right h)

theorem value_cut (P : ℤ → Index (Γ × ℤ)) (g : Γ) (n l m : ℤ) :
    value (cut P l m) (g,n) = ∑ᶠ c, strip P l m g n c := by
  rw [finsum_eq_sum_of_support_subset _ (strip_support _ _ _ _ _)]
  unfold cut value
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c hc => ?_
  change value (twist _ _) (g,n) = _
  rw [value_shift,strip,ite_eq_left hc,Prod.mk_sub_mk,sub_zero,sub_neg_eq_add]

theorem value_band (A : Edge Γ) (g : Γ) (n l m : ℤ) :
    value (band A l m) (g,n) =
      ∑ᶠ c, (strip A.1 l m g n c - strip A.2 l m g (-n) (n+c)) := by
  have h₁ : Function.HasFiniteSupport (strip A.1 l m g n) :=
    (Finset.finite_toSet _).subset (strip_support _ _ _ _ _)
  have h₂ : Function.HasFiniteSupport (fun c => strip A.2 l m g (-n) (n+c)) := by
    refine (Set.finite_Ico (l-n) (m-n)).subset ?_
    intro c hc
    have hi := strip_support A.2 l m g (-n) (show n+c ∈ Function.support _ from hc)
    rw [Set.mem_Ico]
    change n+c ∈ Finset.Ico l m at hi
    rw [Finset.mem_Ico] at hi
    omega
  rw [finsum_sub_distrib h₁ h₂,band,value_sub,value_subst]
  change value (cut _ _ _) (g,n) - value (cut _ _ _) (g,-n) = _
  rw [value_cut,value_cut]
  exact congrArg (_ - ·) (finsum_comp (g := strip A.2 l m g (-n))
    (Equiv.addLeft n) (Equiv.addLeft n).bijective).symm

theorem cutoff (hl : ∀ i < l, A.1 i = 0 ∧ A.2 i = 0) (hc : Corner A F m) :
    residue A - correction F m = band A l m := by
  apply index_ext
  rintro ⟨g,n⟩
  rw [value_sub,value_residue,value_correction,value_band,
    ← finsum_sub_distrib (hc.finite ⟨_,hl⟩ g n) (remnant_finite _ _ _ _)]
  apply finsum_congr
  intro c
  have h₁ : value (A.1 c) (g,n+c) -
      (if m ≤ c then value F (g,n+c,c) else 0) = strip A.1 l m g n c := by
    by_cases h : m ≤ c
    · simp [strip,h,hc.1 _ h,not_lt.mpr h]
    by_cases h' : l ≤ c
    · simp [strip,h,h',lt_of_not_ge h]
    simp [strip,h,h',(hl _ (lt_of_not_ge h')).1,value]
  have h₂ : value (A.2 (n+c)) (g,c) -
      (if m ≤ n+c then value F (g,n+c,c) else 0) = strip A.2 l m g (-n) (n+c) := by
    by_cases h : m ≤ n+c
    · simp [strip,h,hc.2 _ h,not_lt.mpr h]
    by_cases h' : l ≤ n+c
    · simp [strip,h,h',lt_of_not_ge h]
    simp [strip,h,h',(hl _ (lt_of_not_ge h')).2,value]
  unfold term remnant
  rw [← h₁,← h₂]
  ring

theorem cutoff_order (hl : ∀ i < l, A.1 i = 0 ∧ A.2 i = 0) (hc : Corner A F m)
    (hk : Order F k) : Order (residue A - band A l m) (k+1) := by
  rw [← cutoff hl hc,sub_sub_cancel]
  exact correction_order hk m

end Edge

end
end OctonionRank.RankTwenty.Hilbert
