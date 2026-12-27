import CDComplexity.Border.Fractions
import Mathlib.RingTheory.LaurentSeries

/-!
# Leading coefficients over a commutative ring

Lead k f a means that f = u^k P, where P is a power series with
constant term a. The coefficient may vanish. All rules below handle
zero divisors and use inverses only when a is a unit.
-/

set_option autoImplicit false
noncomputable section
open scoped Ring
namespace CDComplexity.Border
open HahnSeries Filter

variable {A B : Type*} [CommRing A] [CommRing B]

abbrev seriesC : A →+* LaurentSeries A := HahnSeries.C
abbrev seriesPS : PowerSeries A →+* LaurentSeries A := ofPowerSeries ℤ A

def mon (A : Type*) [CommRing A] (k : ℤ) : LaurentSeries A := single k 1

@[simp] theorem mon_zero : mon A 0 = 1 := rfl

theorem mon_add (k l : ℤ) : mon A (k+l) = mon A k * mon A l := by
  simp only [mon, single_mul_single, one_mul]

theorem mon_unit (k : ℤ) : IsUnit (mon A k) := by
  exact ⟨⟨mon A k, mon A (-k), by rw [← mon_add, add_neg_cancel, mon_zero],
    by rw [← mon_add, neg_add_cancel, mon_zero]⟩,rfl⟩

theorem mon_inv (k : ℤ) : (mon A k)⁻¹ʳ = mon A (-k) := by
  apply (mon_unit k).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ (mon_unit _), ← mon_add, add_neg_cancel, mon_zero]

theorem mon_pow (k : ℤ) (j : ℕ) : mon A k ^ j = mon A (j * k) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, mon_add]

def Lead (k : ℤ) (f : LaurentSeries A) (a : A) : Prop :=
  ∃ P : PowerSeries A, PowerSeries.constantCoeff P = a ∧ f = mon A k * seriesPS P

namespace Lead
variable {f g : LaurentSeries A} {a b : A} {k l : ℤ}

theorem of_powerSeries (P : PowerSeries A) : Lead 0 (seriesPS P) (PowerSeries.constantCoeff P) :=
  ⟨P, rfl, by simp⟩

theorem to_powerSeries (h : Lead 0 f a) :
    ∃ P : PowerSeries A, PowerSeries.constantCoeff P = a ∧ seriesPS P = f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,by simpa using he.symm⟩

theorem uniq (hf : Lead k f a) (hg : Lead k f b) : a = b := by
  obtain ⟨p,rfl,he⟩ := hf
  obtain ⟨q,rfl,he'⟩ := hg
  have h := (mon_unit k).mul_left_cancel (he.symm.trans he')
  exact congrArg _ (ofPowerSeries_injective h)

theorem zero (k : ℤ) : Lead k (0 : LaurentSeries A) 0 := ⟨0, by simp⟩

theorem const (a : A) : Lead 0 (seriesC a) a :=
  ⟨PowerSeries.C a, PowerSeries.constantCoeff_C _, by rw [mon_zero, one_mul]; exact
    (ofPowerSeries_C _).symm⟩

theorem mono (k : ℤ) : Lead k (mon A k) 1 := ⟨1, by simp⟩

theorem add (hf : Lead k f a) (hg : Lead k g b) : Lead k (f+g) (a+b) := by
  obtain ⟨p,rfl,rfl⟩ := hf
  obtain ⟨q,rfl,rfl⟩ := hg
  exact ⟨p+q, by rw [map_add], by rw [map_add, mul_add]⟩

theorem neg (hf : Lead k f a) : Lead k (-f) (-a) := by
  obtain ⟨p,rfl,rfl⟩ := hf
  exact ⟨-p, by rw [map_neg], by rw [map_neg, mul_neg]⟩

theorem sub (hf : Lead k f a) (hg : Lead k g b) : Lead k (f-g) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Lead k f a) (hg : Lead l g b) : Lead (k+l) (f*g) (a*b) := by
  obtain ⟨p,rfl,rfl⟩ := hf
  obtain ⟨q,rfl,rfl⟩ := hg
  exact ⟨p*q, by rw [map_mul], by rw [mon_add, map_mul]; ring⟩

theorem times (hf : Lead 0 f a) (hg : Lead 0 g b) : Lead 0 (f*g) (a*b) := by
  have he := hf.mul hg
  rw [zero_add] at he
  exact he

theorem congr (hf : Lead k f a) (h : k = l) (h' : a = b) : Lead l f b := by rwa [← h, ← h']

theorem mul_const (hf : Lead k f a) (b : A) : Lead k (f*seriesC b) (a*b) :=
  (hf.mul (const b)).congr (add_zero _) rfl

theorem shift (hf : Lead k f a) (l : ℤ) : Lead (l+k) (mon A l * f) a :=
  ((mono l).mul hf).congr rfl (one_mul a)

theorem sum {I : Type*} [Fintype I] {F : I → LaurentSeries A} {c : I → A}
    (h : ∀ i, Lead k (F i) (c i)) : Lead k (∑ i, F i) (∑ i, c i) := by
  unfold Lead at h
  choose p hp he using h
  exact ⟨∑ i, p i, by simp only [map_sum, hp], by simp only [map_sum, he, Finset.mul_sum]⟩

theorem weaker (hf : Lead k f a) (h : l < k) : Lead l f 0 := by
  obtain ⟨p,_,rfl⟩ := hf
  obtain ⟨n,hn⟩ : ∃ n : ℕ, k = l + (n+1 : ℕ) := ⟨(k-l-1).toNat, by omega⟩
  refine ⟨PowerSeries.X^(n+1) * p, by simp, ?_⟩
  rw [hn, mon_add, mul_assoc, map_mul]
  exact congrArg (fun t => mon A l * (t * seriesPS p)) (ofPowerSeries_X_pow (n+1)).symm

theorem unit (hf : Lead k f a) (ha : IsUnit a) : IsUnit f := by
  obtain ⟨p,rfl,rfl⟩ := hf
  exact (mon_unit _).mul ((PowerSeries.isUnit_iff_constantCoeff.mpr ha).map seriesPS)

theorem inv (hf : Lead k f a) (ha : IsUnit a) : Lead (-k) f⁻¹ʳ a⁻¹ʳ := by
  obtain ⟨p,rfl,rfl⟩ := hf
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr ha
  refine ⟨p⁻¹ʳ, map_inv_unit _ hu, ?_⟩
  rw [Ring.inverse_mul (Or.inl (mon_unit k)), mon_inv, map_inv_unit _ hu, mul_comm]

theorem exists_lead (f : LaurentSeries A) : ∃ k a, Lead k f a :=
  ⟨f.order, _, f.powerSeriesPart, rfl, f.single_order_mul_powerSeriesPart.symm⟩

/-- Substitute a sufficiently high power of u for the motion parameter.
Only finitely many coefficients occur for any given tensor. -/
theorem polynomial (P : Polynomial (LaurentSeries A)) :
    ∀ᶠ k : ℤ in atTop, Lead 0 (mon A k * P.eval (mon A k)) 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq] with k hk hk'
    rw [Polynomial.eval_add, mul_add]
    exact (hk.add hk').congr rfl (zero_add _)
  | monomial n c =>
    obtain ⟨l,a,ha⟩ := exists_lead c
    filter_upwards [eventually_ge_atTop (max 0 (1-l))] with k hk
    rw [Polynomial.eval_monomial, mon_pow]
    have h : 0 ≤ (n:ℤ) * k := mul_nonneg (by omega) (by omega)
    exact ((ha.mul (mono _)).shift _).weaker (by omega)

end Lead
end CDComplexity.Border
