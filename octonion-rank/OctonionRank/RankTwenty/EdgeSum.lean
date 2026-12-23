module

public import OctonionRank.RankTwenty.GraphTransfer
public import Mathlib.Data.Int.Interval

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

/-- The two polynomial continuations with one grading held fixed. The
first family fixes c and the second fixes b. -/
abbrev Edge (Γ : Type*) [AddCommGroup Γ] :=
  (ℤ → Index (Γ × ℤ)) × (ℤ → Index (Γ × ℤ))

namespace Edge
variable {A B C D : Edge Γ} {F : Index (Γ × ℤ × ℤ)} {k : ℕ} {g : Γ} {n b c m : ℤ}

def term (A : Edge Γ) (g : Γ) (n c : ℤ) : ℚ :=
  value (A.1 c) (g,n+c) - value (A.2 (n+c)) (g,c)

def FiniteSum (A : Edge Γ) : Prop :=
  ∀ g n, Function.HasFiniteSupport (term A g n)

def Lower (A : Edge Γ) := ∃ k, ∀ i < k, A.1 i = 0 ∧ A.2 i = 0

def Corner (A : Edge Γ) (F : Index (Γ × ℤ × ℤ)) (m : ℤ) :=
  (∀ c ≥ m, ∀ g b, value (A.1 c) (g,b) = value F (g,b,c)) ∧
  (∀ b ≥ m, ∀ g c, value (A.2 b) (g,c) = value F (g,b,c))

theorem Corner.finite (h : Corner A F m) (hl : Lower A) : A.FiniteSum := by
  obtain ⟨k,hk⟩ := hl
  intro g n
  refine (Set.finite_Icc (min k (k-n)) (max m (m-n))).subset ?_
  intro c hc
  by_contra hh
  apply hc
  rw [Set.mem_Icc] at hh
  unfold term
  by_cases h' : c < min k (k-n)
  · rw [(hk c (by omega)).1,(hk (n+c) (by omega)).2]
    exact sub_self (0:ℚ)
  rw [h.1 _ (by omega),h.2 _ (by omega),sub_self]

def residue (A : Edge Γ) : Index (Γ × ℤ) :=
  ofFun fun p => ∑ᶠ c, term A p.1 p.2 c

theorem value_residue (A : Edge Γ) (g : Γ) (n : ℤ) :
    value (residue A) (g,n) = ∑ᶠ c, term A g n c := value_ofFun _ _

theorem term_sub (A B : Edge Γ) (g : Γ) (n c : ℤ) :
    term (A-B) g n c = term A g n c - term B g n c := by
  simp [term,value]
  ring

theorem FiniteSum.sub (ha : FiniteSum A) (hb : FiniteSum B) : FiniteSum (A-B) := by
  intro g n
  rw [show term (A-B) g n = fun i => term A g n i - term B g n i from funext (term_sub _ _ _ _)]
  exact ((ha g n).union (hb g n)).subset (Function.support_sub _ _)

theorem residue_sub (ha : FiniteSum A) (hb : FiniteSum B) :
    residue (A-B) = residue A - residue B := by
  apply index_ext
  rintro ⟨g,n⟩
  change value (residue (A-B)) (g,n) = value (residue A) (g,n) - value (residue B) (g,n)
  rw [value_residue,value_residue,value_residue,← finsum_sub_distrib (ha g n) (hb g n)]
  exact finsum_congr (term_sub _ _ _ _)

def shift (A : Edge Γ) (u : Γ) (r s : ℤ) : Edge Γ :=
  (fun c => twist (t (u,r)) (A.1 (c-s)),fun b => twist (t (u,s)) (A.2 (b-r)))

theorem term_shift (A : Edge Γ) (u g : Γ) (r s n c : ℤ) :
    term (shift A u r s) g n c = term A (g-u) (n-(r-s)) (c-s) := by
  simp only [term,shift,value_shift,Prod.mk_sub_mk,show n-(r-s)+(c-s) = n+c-r by omega]

theorem residue_shift (A : Edge Γ) (u : Γ) (r s : ℤ) :
    residue (shift A u r s) = twist (t (u,r-s)) (residue A) := by
  apply index_ext
  rintro ⟨g,n⟩
  rw [value_residue,value_shift,Prod.mk_sub_mk,value_residue]
  exact finsum_eq_of_bijective (Equiv.subRight s) (Equiv.subRight s).bijective
    (term_shift A u g r s n)

theorem residue_diagonal (A : Edge Γ) (r : ℤ) : residue (shift A 0 r r) = residue A := by
  rw [residue_shift,sub_self,show ((0:Γ),(0:ℤ)) = 0 from rfl,t_zero,twist_one]

end Edge

end
end OctonionRank.RankTwenty.Hilbert
