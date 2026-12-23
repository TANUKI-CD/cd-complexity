module

public import OctonionRank.RankTwenty.BoardResidue

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}

variable {P : ℤ → Index (Γ × ℤ)} {l : ℤ} {T : Index (Γ × ℤ)}

theorem poly_cut (hp : ∀ n, Poly (P n)) (l m : ℤ) : Poly (cut P l m) := by
  unfold cut
  induction Finset.Ico l m using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨0,Order.zero _⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hp i).twist _).add ih

theorem whole_cut (hp : ∀ n, Whole (P n)) (l m : ℤ) : Whole (cut P l m) := by
  unfold cut
  induction Finset.Ico l m using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Whole.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((hp i).shift _).add ih

theorem satisfies_cut {D : Set (Twists (Γ × ℤ))}
    (hp : ∀ n, Satisfies (P n) D) (l m : ℤ) : Satisfies (cut P l m) D :=
  Satisfies.sum fun i _ => (hp i).test _

theorem Records.poly {f : Table Γ} (ha : A.Records f) (hc : A.Corner F m)
    (hl : A.Lower) (hf : Poly F) : Poly (residue A) := by
  obtain ⟨l,h⟩ := hl
  obtain ⟨k,hk⟩ := hf
  have he : Poly (residue A - band A l m) := ⟨_,cutoff_order h hc (show Order F k from hk)⟩
  have hb : Poly (band A l m) :=
    (poly_cut (fun c => (ha.left c).1) l m).sub
      ((poly_cut (fun b => (ha.right b).1) l m).subst _)
  simpa only [sub_add_cancel] using he.add hb

theorem Corner.mono (ha : A.Corner F m) (hm : m ≤ n) : A.Corner F n :=
  ⟨fun i h => ha.1 i (hm.trans h),fun i h => ha.2 i (hm.trans h)⟩

theorem Corner.sub {G : Index (Γ × ℤ × ℤ)} (ha : A.Corner F m) (hb : B.Corner G m) :
    (A-B).Corner (F-G) m :=
  ⟨fun c h g b => congrArg₂ (· - ·) (ha.1 c h g b) (hb.1 c h g b),
    fun b h g c => congrArg₂ (· - ·) (ha.2 b h g c) (hb.2 b h g c)⟩

theorem Lower.sub (ha : A.Lower) (hb : B.Lower) : (A-B).Lower := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨k,hk⟩ := hb
  refine ⟨min l k,fun i hi => ?_⟩
  obtain ⟨h₁,h₂⟩ := hl i (lt_of_lt_of_le hi (min_le_left _ _))
  obtain ⟨h₃,h₄⟩ := hk i (lt_of_lt_of_le hi (min_le_right _ _))
  simp [h₁,h₂,h₃,h₄]

end Edge

end
end OctonionRank.RankTwenty.Hilbert
