import CDComplexity.Cube.WeightedShell

/-!
# Point configurations with a quadratic dimension bound

The squared norms need only be polynomial in t. We keep the number
of points separate from this parameter. The set fits inside a box
of polynomial side length in dimension 10^12 t^2.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Finset

variable {I : Type} [Fintype I] {k t w q r : ℕ}

theorem more_tests (hi : Fintype.card I ≤ 2^t) (ht : 1 ≤ t) (hk : k = 10^12*t^2) :
    Fintype.card (I ⊕ Fin k) ≤ 2^(50*t) := by
  rw [Fintype.card_sum,Fintype.card_fin,hk]
  have hh : 10^12*t^2 ≤ 2^(40+2*t) := by
    rw [pow_add,mul_comm 2 t,pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  calc
    _ ≤ 2^(40+2*t)+2^(40+2*t) := Nat.add_le_add (hi.trans
      (Nat.pow_le_pow_right (by decide) (by omega))) hh
    _ ≤ _ := by
      rw [←two_mul,←pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem small_points (hi : Fintype.card I ≤ 2^t) (ht : 1 ≤ t) (hk : k = 10^12*t^2)
    (hw : w = 10000*k*t) (r : ℕ)
    {v : I → Point k} (hv : ∀ i, energy (v i) ≤ k) :
    ∃ S ⊆ box k w, (∑ x ∈ ball k r, density w x) ≤ 2 * (∑ x ∈ S, density w x) ∧
      ∀ x ∈ S, ∀ i, |inner x (v i)| ≤ w := by
  let v' : I ⊕ Fin k → Point k := Sum.elim v basis
  have hk' : 0 < k := by rw [hk];positivity
  have hv' (i : I ⊕ Fin k) : energy (v' i) ≤ k := by
    cases i with
    | inl i => exact hv _
    | inr j =>
      change energy (basis j) ≤ k
      rw [energy,Fintype.sum_eq_single j]
      · simp only [basis,Pi.single_eq_same,one_pow]
        omega
      · intro l hl; simp [basis,hl]
  obtain ⟨S,_,hm,hs⟩ := many_small hk' ht hw (more_tests hi ht hk) hv' r
  refine ⟨S,?_,hm,fun x hx i => hs x hx (.inl i)⟩
  intro x hx
  refine box_mem.mpr fun j => ?_
  have h := hs x hx (.inr j)
  change |inner x (basis j)| ≤ w at h
  simpa [inner,basis,Pi.single_apply] using h

theorem config (hi : Fintype.card I ≤ 2^t) (ht : 1 ≤ t)
    (hk : k = 10^12*t^2) (hw : w = 10000*k*t)
    (hq : q = 30000000*t) (hr : r = k*(w+1)^2) :
    ∃ G : Cloud I (k*(2*r+1)), Fintype.card G.A ≤ (2*r+1)^k := by
  have hs : 16*((t+2)*(2*q+4)) < k := by
    rw [hk,hq]
    calc
      _ ≤ 16*(3*t*(60000004*t)) := by gcongr <;> omega
      _ < _ := by nlinarith [show 0 < t^2 by positivity]
  have hk' : 0 < k := by rw [hk];positivity
  have hw' : k ≤ w := by rw [hw];nlinarith
  have hw₀ : 0 < (w:ℤ) := by omega
  have hk₀ : 0 < (k:ℤ) := by omega
  have hr' : k ≤ r := by
    rw [hr]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hu : r ≤ k*(2*r+1) := by
    exact (show r ≤ 2*r+1 by omega).trans (Nat.le_mul_of_pos_left _ hk')
  obtain ⟨σ,hσ⟩ := directions_exist hi hs
  let v := directions σ
  have hv (i : I) (j : Fin k) : |v i j| = 1 := sign_abs _
  have hv' (i : I) : energy (v i) ≤ (k:ℤ) := (directions_energy σ i).le
  obtain ⟨S,hS,hm,hgood⟩ := small_points hi ht hk hw r hv'
  obtain ⟨j,hj,he⟩ := weighted_shell (by omega : 0 < w) (ball_nonempty k r) hm
  let A := S.filter fun x => bin w x = j
  let B := (ball k r).filter fun x => |bin w x - j| ≤ 3
  have hA (x : Point k) (hx : x ∈ A) : x ∈ ball k r := by
    have h : x ∈ box k (w+1) := box_mem.mpr fun i =>
      (box_mem.mp (hS (mem_filter.mp hx).1) i).trans (by omega)
    apply ball_mem.mpr
    rw [hr]
    exact_mod_cast box_energy h
  have hc : A.card ≤ (2*r+1)^k := by
    rw [←box_card]
    exact card_le_card fun x hx => (mem_filter.mp (hA x hx)).1
  refine ⟨⟨k,A,B,v,q,6*w,hj,?_,he,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · apply hc.trans
    rw [mul_comm k,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  · intro i x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨ball_mem.mpr ?_,?_⟩
    · rw [hr]
      exact_mod_cast box_energy (box_shift (hS h₁) (hv i))
    · rw [← h₂]
      exact bin_shift hw₀ ((hv' i).trans (by omega)) (hgood x h₁ i)
  · exact fun x hx => (ball_mem.mp (hA x hx)).trans (by omega)
  · exact fun x hx => (ball_mem.mp (mem_filter.mp hx).1).trans (by omega)
  · exact fun i => (hv' i).trans (by omega)
  · intro x hx y hy z hz i l h
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact bin_displacement hw₀ (mem_filter.mp hx).2 (mem_filter.mp hy).2 hz₂
      (hgood z hz₁ i) (hgood z hz₁ l) h
  · intro c hc hc'
    have hv₁ := hσ c (by push_cast;exact hc)
    have hb : (k:ℤ)*mass c ≤ (k:ℤ)*q := by
      apply (mul_le_mul_of_nonneg_left (mass_le_energy c) hk₀.le).trans
      apply hv₁.trans
      apply (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℤ) ≤ 100)).trans
      rw [hw,hq]
      push_cast
      nlinarith [show 0 ≤ (k:ℤ)*t by positivity]
    exact le_of_mul_le_mul_left hb hk₀
  · intro c hc hc'
    have h := hσ c (by push_cast;exact hc)
    rw [hc',energy_zero,mul_zero] at h
    exact energy_eq_zero (nonpos_of_mul_nonpos_right h hk₀)
  · exact (Fintype.card_coe A).trans_le hc

end CDComplexity.Cube
