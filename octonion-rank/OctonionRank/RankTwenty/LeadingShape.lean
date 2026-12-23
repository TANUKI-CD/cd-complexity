module

public import OctonionRank.RankTwenty.LeadingSign

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

namespace Leading
variable {T S R : Index (Degrees ι)} {g a b : Degrees ι} {n k : ℕ} {s : ℚ}

theorem poly_zero [Finite ι] (h : Poly T) (ht : TailZero T) : T = 0 := by
  obtain ⟨n,hn⟩ := h
  exact diagonal_unique ht (poly_twist_zero hn _ (pow_gap_mem 1 n))

theorem next_zero (h : twist (gap a^n) T = 0) :
    twist (gap a^(n+1)) T = 0 := by
  rw [pow_succ',twist_mul,h]
  rfl

theorem squeeze_step [Finite ι] (hp : Poly T) (h₁ : Bound S T) (h₂ : Bound T R)
    (ha : 0 ≤ a) (hs : twist (gap a^(n+1)) S = 0) (hr : twist (gap a^(n+1)) R = 0) :
    twist (gap a^(n+1)) T = 0 := by
  obtain ⟨m,hm⟩ := id hp
  have hn := poly_twist_zero (hm.mono (show m ≤ n+1+m by omega)) _ (pow_gap_mem a _)
  clear hm
  induction m generalizing n with
  | zero => simpa using hn
  | succ m ih =>
    have ht : twist (gap a^(n+1+1)) T = 0 :=
      ih (next_zero hs) (next_zero hr) (by rwa [show n+1+1+m = n+1+(m+1) by omega])
    have hl := h₁.step ha (next_zero hs) ht
    have hu := h₂.step ha ht (next_zero hr)
    rw [hs] at hl
    rw [hr] at hu
    apply poly_zero (hp.twist _)
    exact (hl.and hu).mono fun _ hh => le_antisymm hh.2 hh.1

def product (w : List (Γ × ℕ)) := (w.map (fun p => gap p.1 ^ p.2)).prod

def Shape (T : Index Γ) : List (Γ × ℕ) → Prop
  | [] => True
  | (a,k)::w => twist (gap a^(k+1)) T = 0 ∧ Shape (twist (gap a^k) T) w

def Positive (w : List (Degrees ι × ℕ)) := ∀ p ∈ w, 0 ≤ p.1

variable {w : List (Degrees ι × ℕ)}

theorem product_cons {a : Γ} {l : List (Γ × ℕ)} :
    product ((a,n)::l) = product l * gap a^n := by simp [product,mul_comm]

theorem product_append (l r : List (Γ × ℕ)) :
    product (l ++ r) = product l * product r := by simp [product]

theorem squeeze [Finite ι] (hp : Poly T) (h₁ : Bound S T) (h₂ : Bound T R)
    (hw : Positive w) (hs : Shape S w) (hr : Shape R w) :
    Shape T w ∧ Bound (twist (product w) S) (twist (product w) T) ∧
      Bound (twist (product w) T) (twist (product w) R) := by
  induction w generalizing S T R with
  | nil => simpa [Shape,product] using And.intro h₁ h₂
  | cons p w ih =>
    obtain ⟨a,k⟩ := p
    have ha := hw (a,k) List.mem_cons_self
    rw [Shape] at hs hr ⊢
    have ht := squeeze_step hp h₁ h₂ ha hs.1 hr.1
    have hl := h₁.step ha hs.1 ht
    have hu := h₂.step ha ht hr.1
    have hf := ih (hp.twist _) hl hu (fun p h => hw p (List.mem_cons_of_mem _ h)) hs.2 hr.2
    rw [product_cons,twist_mul,twist_mul,twist_mul]
    exact ⟨⟨ht,hf.1⟩,hf.2⟩

end Leading

end
end OctonionRank.RankTwenty.Hilbert
