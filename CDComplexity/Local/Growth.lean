import CDComplexity.Local.Root
import CDComplexity.ArithmeticRecurrence

/-!
# Growth of the local algorithm

A polynomial code of degree three needs an alphabet of size O_a(L^(1/4)).
Its pairs have the desired square-root exponent. The extra width has
exponent at most δ once the constant a is large enough.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local

variable {a b z L m e k : ℕ} {β δ H : ℝ}

def rounding (a : ℕ) (β : ℝ) : ℝ := ((2:ℝ)^(a*a))^β

theorem rounding_pos (a : ℕ) (β : ℝ) : 0 < rounding a β := by unfold rounding;positivity

theorem root_power (hz : 1 ≤ z) (hu : z^(a*a) ≤ 2^(a*a)*L)
    (hβ : 0 ≤ β) (hk : (k:ℝ) ≤ ((a*a:ℕ):ℝ)*β) :
    (z:ℝ)^k ≤ rounding a β * growth β L := by
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hu' : (z:ℝ)^(a*a) ≤ 2^(a*a)*(L:ℝ) := by exact_mod_cast hu
  rw [← Real.rpow_natCast]
  apply (Real.rpow_le_rpow_of_exponent_le hz' hk).trans
  rw [Real.rpow_natCast_mul (by positivity)]
  apply (Real.rpow_le_rpow (by positivity) hu' hβ).trans
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (show (L:ℝ) ≤ 1+L by linarith) hβ) (by positivity)

theorem alphabet_square (ha : a*a = 4*e) (hz : 1 ≤ z) (hu : z^(a*a) ≤ 2^(a*a)*L)
    (hβ : 1/2 ≤ β) (hb : b = alphabet a * z^e) :
    (b:ℝ)^2 ≤ ((alphabet a:ℝ)^2*rounding a β)*growth β L := by
  have he : ((e*2:ℕ):ℝ) ≤ ((a*a:ℕ):ℝ)*β := by
    rw [ha]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) e]
  rw [hb,Nat.cast_mul,Nat.cast_pow,mul_pow,←pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (root_power hz hu (by linarith) he) (sq_nonneg _)

def unitBound (a : ℕ) (β : ℝ) : ℝ :=
  2*(4:ℝ)^factors a * (16*factors a*((alphabet a:ℝ)^2 * rounding a β + 1)+3)+6

theorem unitBound_pos (a : ℕ) (β : ℝ) : 0 < unitBound a β := by
  have := rounding_pos a β
  unfold unitBound
  positivity

theorem work_le (hβ : 1/2 ≤ β)
    (hb : (b:ℝ)^2 ≤ ((alphabet a:ℝ)^2*rounding a β)*growth β L) :
    ((2*work (factors a) (b^2)+6:ℕ):ℝ) ≤ unitBound a β * growth β L := by
  have hg := growth_one (show 0 ≤ β by linarith) L
  have h : (b:ℝ)^2 + 1 ≤ ((alphabet a:ℝ)^2*rounding a β + 1)*growth β L := by
    rw [add_mul,one_mul];exact add_le_add hb hg
  unfold work rate unitBound
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2*(4:ℝ)^factors a * (16*factors a:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 2*(4:ℝ)^factors a * 3 by positivity)
  linarith only [h₁,h₂,hg]

def costBound (a : ℕ) (β δ H : ℝ) : ℝ :=
  multiplier a (a+1) * ((unitBound a β + 2*H) * (2*2^a*rounding a δ))

theorem costBound_nonneg (a : ℕ) (β δ : ℝ) (hH : 0 ≤ H) :
    0 ≤ costBound a β δ H := by
  have := unitBound_pos a β
  have := rounding_pos a δ
  unfold costBound
  positivity

theorem cost_le (ρ : Plan L a b z) (hz : z^(a*a) ≤ 2^(a*a)*L)
    (ha : a*a = 4*e) (hb : b = alphabet a*z^e)
    (hβ : 1/2 ≤ β) (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hw : ((6*a:ℕ):ℝ) ≤ ((a*a:ℕ):ℝ)*δ) (hf : FourierUpperBound β H) (m : ℕ) :
    (ρ.cost (2*2^m):ℝ) ≤ costBound a β δ H * 2^(m+L) * growth (β+δ) L := by
  have hu := work_le hβ (alphabet_square ha ρ.hz hz hβ hb)
  have hv := root_power ρ.hz hz hδ hw
  have hf' : (walshCost L:ℝ) ≤ H * 2^L * growth β L := hf L
  have hg := growth_pos β L
  have hp := unitBound_pos a β
  unfold Plan.cost roundCost loss
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  apply le_trans (b := (multiplier a (a+1):ℝ) *
      (((2:ℝ)^L * (unitBound a β * growth β L) + 2*(H*2^L*growth β L)) *
        (2*2^m*(2^a*(rounding a δ * growth δ L)))))
  · push_cast at hu ⊢
    gcongr
  · unfold costBound growth
    rw [Real.rpow_add (by positivity),pow_add (2:ℝ) m L]
    exact le_of_eq (by ring)

end CDComplexity.Local
