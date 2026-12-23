module

public import OctonionRank.RankTwenty.EdgeSum

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]

variable {T S : Index Γ} {n k : ℕ} {p : Twists Γ}

def Order (T : Index Γ) (n : ℕ) := Kills (difIdeal Γ) T n

namespace Order

theorem zero (n : ℕ) : Order (0 : Index Γ) n := fun _ _ => rfl

theorem eq_zero (h : Order T 0) : T = 0 :=
  LinearMap.ext fun r => h _ (by simp)

theorem add (h : Order T n) (h' : Order S n) : Order (T+S) n := by
  intro r hr
  rw [LinearMap.add_apply,h _ hr,h' _ hr,add_zero]

theorem sub (h : Order T n) (h' : Order S n) : Order (T-S) n := by
  intro r hr
  rw [LinearMap.sub_apply,h _ hr,h' _ hr,sub_zero]

theorem mono (h : Order T n) (e : n ≤ k) : Order T k := Kills.mono h e

theorem subst (h : Order T n) (f : Δ →+ Γ) : Order (subst f T) n := kills_subst h _

theorem drop (h : Order T (n+k)) (hp : p ∈ difIdeal Γ^k) : Order (twist p T) n := by
  intro r hr
  rw [twist_apply,mul_comm]
  exact h _ (power_mul hr hp)

theorem twist (h : Order T n) (p : Twists Γ) : Order (twist p T) n :=
  fun _ hr => h _ (Ideal.mul_mem_left _ p hr)

theorem diff (h : Order T (n+1)) (g : Γ) : Order (Hilbert.twist (gap g) T) n :=
  h.drop (by simpa using gap_mem g : gap g ∈ difIdeal Γ^1)

theorem by_generators {J : Type*} (f : J → Γ)
    (hf : difIdeal Γ ≤ Ideal.span (Set.range fun j => gap (f j)))
    (ht : ∀ j, Order (Hilbert.twist (gap (f j)) T) n) :
    Order T (n+1) := by
  have h : difIdeal Γ ≤ annih (difIdeal Γ) T n := by
    apply hf.trans
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_annih.mpr fun _ h => ht i _ h
  rw [add_comm]
  apply kills_of_annih
  simpa

theorem step {T : Index (Γ × ℤ)}
    (hb : ∀ g, Order (Hilbert.twist (gap (g,0)) T) n)
    (hw : Order (Hilbert.twist (gap (0,1)) T) n) : Order T (n+1) := by
  let J := annih (difIdeal _) T n
  have ha : gap ((0:Γ),(1:ℤ)) ∈ J := mem_annih.mpr fun _ hr => hw _ hr
  have he : difIdeal _ ≤ J := by
    apply dif_le
    rintro ⟨g,r⟩
    have h₁ : gap (g,(0:ℤ)) ∈ J := mem_annih.mpr fun _ hr => hb g _ hr
    have h₂ : gap ((0:Γ),r) ∈ J := by simpa using gap_smul ha r
    rw [show (g,r) = (g,0)+(0,r) by simp, gap_add]
    exact J.add_mem h₁ (J.mul_mem_left _ h₂)
  rw [add_comm]
  exact kills_of_annih (by rwa [pow_one])

end Order

theorem twist_sub (p : Twists Γ) (T S : Index Γ) :
    twist p (T-S) = twist p T - twist p S := rfl

theorem twist_add (p : Twists Γ) (T S : Index Γ) :
    twist p (T+S) = twist p T + twist p S := rfl

theorem twist_gap (g : Γ) (T : Index Γ) : twist (gap g) T = T - twist (t g) T := by
  apply index_ext
  intro a
  rw [value_gap,← value_shift]
  rfl

theorem value_add (T S : Index Γ) (a : Γ) : value (T+S) a = value T a + value S a := rfl
theorem value_sub (T S : Index Γ) (a : Γ) : value (T-S) a = value T a - value S a := rfl

end
end OctonionRank.RankTwenty.Hilbert
