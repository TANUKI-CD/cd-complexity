module

public import OctonionRank.Sharpness.Scaled
public import OctonionRank.Sharpness.Reduced
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! Form the sixteen terms in the four orbits and add the four monomial terms. -/

namespace OctonionRank.Sharpness

variable {F : Type*} [Field F]

theorem phase_sum (ι : F) (hi : ι^2 = -1) (n : ℕ) :
    (∑ a : Fin 4, (ι^n)^a.val) = if n % 4 = 0 then 4 else 0 := by
  have hi4 : ι^4 = 1 := by
    rw [show 4 = 2*2 from rfl, pow_mul, hi]
    norm_num
  have hpow : ι^n = ι^(n % 4) := by
    conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, hi4, one_pow, mul_one]
  have geom (x : F) : (∑ a : Fin 4, x^a.val) = (1+x)*(1+x^2) := by
    norm_num [Fin.sum_univ_succ]
    ring
  have hi3 : ι^3 = -ι := by rw [pow_succ, hi]; ring
  rw [geom, hpow]
  rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with h|h|h|h <;>
    norm_num [h, hi, hi3]

abbrev Index := (Fin 4 × Fin 4) ⊕ Fin 4

def vecA (ι h b : F) : Index → Vec 8 F
  | .inl (o,a) => fun i => repA ι h b o i * (ι ^ weightA i)^a.val
  | .inr s => monoA F s

def vecB (ι h b : F) : Index → Vec 8 F
  | .inl (o,a) => fun i => repB ι h b o i * (ι ^ weightB i)^a.val
  | .inr s => monoB F s

def vecC (ι h b : F) : Index → Vec 8 F
  | .inl (o,a) => fun i => repC ι h b o i * (ι ^ weightC i)^a.val
  | .inr s => fun i => 4 * scalar h b * monoC F s i

theorem orbit_sum (ι h b : F) (hi : ι^2 = -1) (i j k : Fin 8) :
    (∑ t : Fin 4 × Fin 4, vecA ι h b (.inl t) i * vecB ι h b (.inl t) j *
      vecC ι h b (.inl t) k) =
      4 * (if totalWeight i j k % 4 = 0 then representatives ι h b i j k else 0) := by
  rw [Fintype.sum_prod_type]
  have he (o a : Fin 4) :
      vecA ι h b (.inl (o,a)) i * vecB ι h b (.inl (o,a)) j *
        vecC ι h b (.inl (o,a)) k =
      (ι ^ totalWeight i j k)^a.val * (repA ι h b o i * repB ι h b o j * repC ι h b o k) := by
    simp only [vecA, vecB, vecC, totalWeight, pow_add, mul_pow]
    ring
  simp only [he, ← Finset.sum_mul, phase_sum ι hi, ← Finset.mul_sum]
  unfold representatives
  split <;> simp

theorem family_identity (ι h b : F) (hi : ι^2 = -1) (he : b^2 = h^2+1) (i j k : Fin 8) :
    (∑ t, vecA ι h b t i * vecB ι h b t j * vecC ι h b t k) =
      4 * scalar h b * (zornTensor : Tensor 8 8 8 F) i j k := by
  have hm : (∑ s : Fin 4, vecA ι h b (.inr s) i * vecB ι h b (.inr s) j *
      vecC ι h b (.inr s) k) = 4 * scalar h b * extra F i j k := by
    rw [extra, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [vecA, vecB, vecC]
    ring
  rw [Fintype.sum_sum_type, hm, orbit_sum ι h b hi, reduced ι h b hi he]
  ring

theorem rank_le_of_conic (ι h b : F) (h₂ : (2:F) ≠ 0)
    (hi : ι^2 = -1) (hh : h ≠ 0) (hb : b ≠ 0) (he : b^2 = h^2+1) :
    tensorRank (zornTensor : Tensor 8 8 8 F) ≤ 20 := by
  have h4 : (4:F) ≠ 0 := by rw [show (4:F) = 2^2 by norm_num]; exact pow_ne_zero 2 h₂
  have h8 : (256:F) ≠ 0 := by rw [show (256:F) = 2^8 by norm_num]; exact pow_ne_zero 8 h₂
  have hn : 4 * scalar h b ≠ 0 :=
    mul_ne_zero h4 (mul_ne_zero (mul_ne_zero h8 hh) (pow_ne_zero 4 hb))
  exact of_scaled (by simp [Index]) (vecA ι h b) (vecB ι h b) (vecC ι h b) hn
    (family_identity ι h b hi he)

end OctonionRank.Sharpness
