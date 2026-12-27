import CDComplexity.Walsh.Savings

/-!
# Choosing one finite batch for each exponent

Put L = 2a+1 and use z^(2L) letters. The number of queries is
z^(2L(a+1)). An odd z makes this odd and a square. Increasing a
makes the extra exponent in the cost arbitrarily small.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh.Parameters
open Rectangles

variable {a z k L n m q : ℕ} {α : ℝ}

theorem natural_batch (hL : L = 2*a+1) (hk : k = L*(a+1)) (hz : 6*k+2 ≤ z) (ho : Odd z)
    (hn : n = z^k) (hm : m = n^2) (hq : q = z^(2*L)) :
    ∃ p c, 0 < p ∧ Batch Halves (stride m (L*q)) p c ∧
      c ≤ costConstant L * (z*n*q^2) * p := by
  classical
  have hz₀ : 0 < z := by omega
  have hn₀ : 0 < n := by rw [hn];positivity
  have hq₀ : 0 < q := by rw [hq];positivity
  have hm' : m = q^(a+1) := by
    rw [hm,hn,hq,hk,←pow_mul,←pow_mul];congr 1;ring
  have hom : Odd (n^2) := by rw [hn];exact (ho.pow).pow
  have hqm : q ≤ m := by rw [hm'];exact Nat.le_self_pow (by omega) q
  have htail : 4*(n^2)^3 ≤ 2^(z^2) := by rw [hn];exact tail hz
  obtain ⟨i,hi,hb⟩ := power_cover hz₀ hn₀
  obtain ⟨W,U,_,_,_,_,_,hu,⟨s⟩⟩ := finite_scheme unit_halves hn₀ hi htail
  let _ : NeZero z := ⟨hz₀.ne'⟩
  obtain ⟨ρ,he⟩ := routing unit_halves a (2*L) z
  let D := Axes (2*a+1) (2*L) z
  let V := Words (2*a+1) (2*L) z
  have hd : Fintype.card D = L*q := by rw [axes_card,←hL,hq]
  have hv : Fintype.card V = q^L := by rw [word_card,←hL,hq]
  have hc := paid_size (X := Letter (2*L) z) (2*a+1) a
    (by rw [letter_card,←hq];exact hq₀)
  rw [letter_card,←hq] at hc
  have hr := routes hL hz₀ hq hv hm'
    (c := Fintype.card (Paid (2*a+1) a (Letter (2*L) z))) (e := ρ.free.incidences)
    (by rw [←hL] at hc;rw [←hL];exact hc) (by
      conv_rhs => arg 1;arg 2;arg 2;rw [hL]
      exact he)
  have hd₀ : 0 < Fintype.card D := by rw [hd,hL];positivity
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp hd₀
  have hbch := template unit_halves hom o ρ s
  rw [hd,←hm] at hbch
  refine ⟨_,_,?_,hbch,?_⟩
  · rw [hv];positivity
  · rw [←hm] at hu
    exact call_bound hz₀ hn₀ hq₀ hqm hu hb hr

theorem exponent (hα : 1/2 < α) :
    ∃ a : ℕ, ∀ L k : ℕ, 0 < L → k = L*(a+1) →
      ((k+4*L+2:ℕ):ℝ) ≤ ((k*2:ℕ):ℝ) * α := by
  obtain ⟨a,ha⟩ := exists_nat_gt (6/(2*α-1))
  have ht := (div_lt_iff₀ (show 0 < 2*α-1 by linarith)).mp ha
  refine ⟨a,fun L k hL hk => ?_⟩
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast hL
  rw [hk]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ht.le (show 0 ≤ (L:ℝ) by positivity)]

theorem saving (hα : 1/2 < α) (hz : 1 ≤ z) (hc : 4*costConstant L ≤ z)
    (he : ((k+4*L+2:ℕ):ℝ) ≤ ((k*2:ℕ):ℝ) * α)
    (hn : n=z^k) (hm : m=n^2) (hq : q=z^(2*L)) :
    ((4*(costConstant L*(z*n*q^2)):ℕ):ℝ) ≤ (stride m (L*q):ℝ)^α := by
  have h₁ : 4*(costConstant L*(z*n*q^2)) ≤ z^(k+4*L+2) := by
    rw [←mul_assoc]
    refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
    rw [hn,hq,←pow_mul,show 2*L*2 = 4*L by ring,pow_add,pow_add]
    ring
  have h₂ : (z^(k+4*L+2):ℝ) ≤ ((m:ℝ))^α := by
    rw [hm,hn,←pow_mul,Nat.cast_pow,←Real.rpow_natCast,←Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hz) he
  have h₃ : m ≤ stride m (L*q) := by unfold stride;omega
  exact (Nat.cast_le.mpr h₁).trans (by
    rw [Nat.cast_pow]
    exact h₂.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h₃) (by linarith)))

theorem batch (hα : 1/2 < α) :
    ∃ s p c : ℕ, 2 ≤ s ∧ 0 < p ∧ Batch Halves s p c ∧ 4*(c:ℝ) ≤ (s:ℝ)^α*p := by
  obtain ⟨a,ha⟩ := exponent hα
  let L := 2*a+1
  let k := L*(a+1)
  let z := 2*(6*k+4*costConstant L+2)+1
  let n := z^k
  let m := n^2
  let q := z^(2*L)
  have hL : 0 < L := Nat.succ_pos _
  have hz : 6*k+2 ≤ z := by unfold z;omega
  have ho : Odd z := ⟨_,rfl⟩
  obtain ⟨p,c,hp,hb,hc⟩ := natural_batch (a := a) (m := m) (n := n) (q := q)
    rfl rfl hz ho rfl rfl rfl
  have ht := saving (m := m) (n := n) (q := q) hα (show 1 ≤ z by omega)
    (by unfold z;omega) (ha L k hL rfl) rfl rfl rfl
  have hm : 1 ≤ m := by change 0 < n^2;unfold n;positivity
  refine ⟨_,p,c,by unfold stride;omega,hp,hb,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg p))
  rw [← Nat.cast_mul,mul_assoc]
  exact_mod_cast Nat.mul_le_mul_left 4 hc

end CDComplexity.Walsh.Parameters
