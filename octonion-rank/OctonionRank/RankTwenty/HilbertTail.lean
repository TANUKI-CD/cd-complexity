module

public import OctonionRank.RankTwenty.TwistDegree

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Numerical Module LinearMap Filter
noncomputable section
variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
variable {T S : Index (Degrees ι)} {p q : Twists (Degrees ι)} {n k : ℕ}


def TailZero (T : Index (Degrees ι)) : Prop := ∀ᶠ a in atTop, value T a = 0

theorem tail_iff : TailZero T ↔ ∃ a, ∀ b, a ≤ b → value T b = 0 :=
  eventually_atTop

theorem tail_subst {P : Degrees ι → Prop} (h : ∀ᶠ a in atTop, P a) (g : Degrees ι) :
    ∀ᶠ a in atTop, P (a-g) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨b+g,fun a ha => hb _ (le_sub_iff_add_le.mpr ha)⟩

theorem TailZero.shifts (h : TailZero T) (p : Twists (Degrees ι)) :
    TailZero (twist p T) := by
  refine twists_induction (P := fun p => TailZero (twist p T)) p ?_ ?_ ?_
  · intro g
    unfold TailZero
    simp only [value_shift]
    exact tail_subst h g
  · intro a b ha hb
    unfold TailZero at *
    filter_upwards [ha,hb] with x hx hy
    simp only [value,twist_apply,add_mul,map_add] at *
    rw [hx,hy,add_zero]
  intro c a ha
  unfold TailZero at *
  filter_upwards [ha] with x hx
  simp only [value,twist_apply,smul_mul_assoc,map_smul] at hx ⊢
  rw [hx,smul_zero]

def tailIdeal (T : Index (Degrees ι)) : Ideal (Twists (Degrees ι)) where
  carrier := {p | TailZero (twist p T)}
  zero_mem' := by
    change TailZero (twist 0 T)
    exact Eventually.of_forall fun _ => by simp [value]
  add_mem' := by
    intro a b ha hb
    change TailZero (twist (a+b) T)
    change TailZero (twist a T) at ha
    change TailZero (twist b T) at hb
    unfold TailZero at *
    filter_upwards [ha,hb] with x hx hy
    simp only [value,twist_apply,add_mul,map_add] at *
    rw [hx,hy,add_zero]
  smul_mem' := by
    intro c a ha
    change TailZero (twist (c*a) T)
    rw [twist_mul]
    exact TailZero.shifts ha _

theorem mem_tailIdeal : p ∈ tailIdeal T ↔ TailZero (twist p T) := Iff.rfl

theorem tail_mem_sub (h : p ∈ tailIdeal T) (he : TailZero (S-T)) :
    p ∈ tailIdeal S := by
  have ha := he.shifts p
  rw [mem_tailIdeal] at h ⊢
  unfold TailZero at *
  filter_upwards [h,ha] with x hx hy
  unfold value twist at *
  change S _ - T _ = 0 at hy
  exact (sub_eq_zero.mp hy).trans hx

theorem tail_order [Finite ι] [DecidableEq ι]
    (h : ∀ i, ∃ n : ℕ, gap (axis i)^n ∈ tailIdeal T) :
    ∃ n, difIdeal (Degrees ι)^n ≤ tailIdeal T := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (dif_fg _)
  rw [dif_axis,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact h i

theorem diagonal_large [Finite ι] (a b : Degrees ι) :
    ∃ n : ℕ, b ≤ a + n • (1 : Degrees ι) := by
  obtain ⟨d,hd⟩ := (Set.finite_range (b-a)).bddAbove
  refine ⟨d.toNat,fun i => ?_⟩
  have he : b i - a i ≤ d := hd (Set.mem_range_self i)
  simp
  omega

end
end OctonionRank.RankTwenty.Hilbert
