module

public import OctonionRank.RankTwenty.EdgeCut
public import Mathlib.RingTheory.ReesAlgebra

@[expose] public section

namespace OctonionRank.RankTwenty.Initial
open Numerical Hilbert
noncomputable section

variable {R : Type*} [CommRing R] {I J : Ideal R} {a b c d : R} {m n k : ℕ}

open Polynomial

/-- In the Rees algebra, forget the part of each coefficient one
step deeper than the degree of that coefficient. -/
def deeper (I : Ideal R) : Ideal (reesAlgebra I) where
  carrier := { f | ∀ i, f.val.coeff i ∈ I ^ (i+1) }
  zero_mem' i := by simp
  add_mem' := by
    intro p q hp hq i
    change (p.val + q.val).coeff i ∈ _
    rw [coeff_add]
    exact Ideal.add_mem _ (hp i) (hq i)
  smul_mem' := by
    intro p q hq i
    change (p.val * q.val).coeff i ∈ _
    rw [coeff_mul]
    apply Ideal.sum_mem
    rintro ⟨j,k⟩ e
    rw [← Finset.mem_antidiagonal.mp e,add_assoc]
    exact power_mul ((mem_reesAlgebra_iff I _).mp p.property j) (hq k)

abbrev Grade (I : Ideal R) := (reesAlgebra I) ⧸ deeper I

def symbol (hn : a ∈ I^n) : Grade I :=
  Ideal.Quotient.mk _ ⟨monomial n a,reesAlgebra.monomial_mem.mpr hn⟩

theorem symbol_zero (hn : a ∈ I^n) : symbol hn = 0 ↔ a ∈ I^(n+1) := by
  rw [symbol,Ideal.Quotient.eq_zero_iff_mem]
  change (∀ i, (monomial n a).coeff i ∈ I^(i+1)) ↔ _
  refine ⟨fun h => by simpa using h n,fun h i => ?_⟩
  rw [coeff_monomial]
  split_ifs with h'
  · rwa [← h']
  exact Submodule.zero_mem _

theorem symbol_mul (ha : a ∈ I^m) (hb : b ∈ I^n) :
    symbol (power_mul ha hb) = symbol ha * symbol hb := by
  unfold symbol
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change monomial (m+n) (a*b) = monomial m a * monomial n b
  rw [monomial_mul_monomial]

theorem symbol_one (I : Ideal R) : symbol (orderZero I 1) = 1 := by
  unfold symbol
  rw [← map_one (Ideal.Quotient.mk (deeper I))]
  congr 1

theorem symbol_add (ha : a ∈ I^n) (hb : b ∈ I^n) :
    symbol (Ideal.add_mem _ ha hb) = symbol ha + symbol hb := by
  unfold symbol
  rw [← map_add]
  congr 1
  apply Subtype.ext
  exact map_add (monomial n) _ _

theorem symbol_sub (ha : a ∈ I^n) (hb : b ∈ I^n) :
    symbol (Ideal.sub_mem _ ha hb) = symbol ha - symbol hb := by
  unfold symbol
  rw [← map_sub]
  congr 1
  apply Subtype.ext
  exact map_sub (monomial n) _ _

theorem symbol_eq (ha : a ∈ I^n) (hb : b ∈ I^n) :
    symbol ha = symbol hb ↔ a-b ∈ I^(n+1) := by
  rw [← sub_eq_zero,← symbol_sub,symbol_zero]

def Lead (I : Ideal R) (n : ℕ) (a : R) (x : Grade I) : Prop :=
  ∃ ha : a ∈ I^n, symbol ha = x

theorem lead (ha : a ∈ I^n) : Lead I n a (symbol ha) := ⟨ha,rfl⟩

def lin (ha : a ∈ I) := symbol (show a ∈ I^1 by simpa)

theorem lead_lin (ha : a ∈ I) : Lead I 1 a (lin ha) := lead _

theorem lead_zero (I : Ideal R) (n : ℕ) : Lead I n 0 0 :=
  ⟨Submodule.zero_mem _, (symbol_zero _).mpr (Submodule.zero_mem _)⟩

theorem lead_one (I : Ideal R) : Lead I 0 1 1 := ⟨_,symbol_one I⟩

end
end OctonionRank.RankTwenty.Initial
