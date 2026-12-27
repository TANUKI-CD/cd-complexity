import proofs.LoopAlgebras.Decomposition
import proofs.LoopAlgebras.HadamardMatrix
import OpenTanuki.Standard.CayleyDickson
import OpenTanuki.Standard.Convolution
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.EquivFin

/-!
# Coordinates for the standard tower

The tower uses words in most significant bit order. Open TANUKI uses natural
numbers below a power of two. We identify the actual multiplication tensors
and Walsh matrices in these two conventions, including the order of the
factors in the upper right quadrant of the doubling formula.
-/

set_option autoImplicit false
namespace CDComplexity

open MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.LoopAlgebras.Proofs
open OpenTanuki

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The product of Section 2 with every doubling parameter equal to -1. -/
abbrev product (n : ℕ) : Coordinates R n → Coordinates R n → Coordinates R n :=
  multiply (fun _ => (-1 : R)) n

/-- Numeric value of a word with its most significant bit first. -/
def number : {n : ℕ} → Index n → ℕ
  | 0, _ => 0
  | n+1, x => (if x 0 then 2 ^ n else 0) + number (Fin.tail x)

@[simp] theorem number_cons (b : Bool) (x : Index n) :
    number (Fin.cons b x) = (if b then 2 ^ n else 0) + number x := by
  simp [number]

theorem number_lt (x : Index n) : number x < 2 ^ n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    have h := ih (Fin.tail x)
    rw [number, pow_succ]
    split <;> omega

theorem testBit_number (x : Index n) (i : Fin n) :
    (number x).testBit i.rev = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [number]
    induction i using Fin.cases with
    | zero =>
      have h := Nat.testBit_eq_false_of_lt (number_lt (Fin.tail x))
      cases e : x 0 <;> simp [Nat.testBit_two_pow_add_eq, h]
    | succ i =>
      rw [Fin.rev_succ, Fin.val_castSucc]
      cases x 0
      · rw [ite_eq_right Bool.false_ne_true, zero_add]
        exact ih (Fin.tail x) i
      · rw [ite_eq_left rfl, Nat.testBit_two_pow_add_gt i.rev.isLt]
        exact ih (Fin.tail x) i

theorem number_injective (n : ℕ) : Function.Injective (@number n) := by
  intro x y h
  funext i
  rw [← testBit_number x i, ← testBit_number y i, h]

/-- Numbering in the recursively concatenated basis. -/
noncomputable def enumWord (n : ℕ) : Index n ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun x => ⟨number x, number_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => number_injective n (congrArg Fin.val h), by simp [Index]⟩)

@[simp] theorem enumWord_val (x : Index n) : (enumWord n x).val = number x := rfl

@[simp] theorem number_emptyDigits (n : ℕ) : number (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [number]; exact (zero_add _).trans ih

theorem number_eq_zero (x : Index n) : number x = 0 ↔ ∀ i, x i = false := by
  rw [← number_emptyDigits n, (number_injective n).eq_iff, funext_iff]

theorem number_xor (x y : Index n) :
    number (xorIndex x y) = number x ^^^ number y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have h (z : Index n) : (number z).testBit i = z (Fin.rev ⟨i, hi⟩) := by
      simpa using testBit_number z (Fin.rev ⟨i, hi⟩)
    simp [h, xorIndex]
  · have h (z : Index n) : (number z).testBit i = false :=
      Nat.testBit_eq_false_of_lt ((number_lt z).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h]

private theorem sign_xor (a b : Bool) :
    signCoefficient ℤ (Bool.xor a b) = signCoefficient ℤ a * signCoefficient ℤ b := by
  cases a <;> cases b <;> simp [signCoefficient]

private theorem sign_not (a : Bool) :
    signCoefficient ℤ (!a) = -signCoefficient ℤ a := by
  cases a <;> simp [signCoefficient]

private theorem sign_conj (x : Index n) :
    signCoefficient ℤ (conjugationSign x) = if number x = 0 then 1 else -1 := by
  by_cases h : ∀ i, x i = false <;> simp [signCoefficient, conjugationSign, number_eq_zero, h]

/-- The two recursive sign rules agree over the integers, before any base change. -/
theorem cdSign_number (x y : Index n) :
    cdSign n (number x) (number y) = signCoefficient ℤ (twist n x y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, x, rfl⟩ : ∃ a x', x = Fin.cons a x' := ⟨_, _, (Fin.cons_self_tail x).symm⟩
    obtain ⟨b, y, rfl⟩ : ∃ b y', y = Fin.cons b y' := ⟨_, _, (Fin.cons_self_tail y).symm⟩
    cases a <;> cases b <;>
      simp [cdSign, twist, number_lt, ih, sign_xor, sign_conj, sign_not]

/-- The actual structure constants, for an arbitrary commutative coefficient ring. -/
theorem cdTensor_entry (x y z : Index n) :
    Tensor.cayleyDickson R n (enumWord n x) (enumWord n y) (enumWord n z) =
      if xorIndex x y = z then signCoefficient R (twist n x y) else 0 := by
  simp only [Tensor.cayleyDickson, enumWord_val, ← number_xor, (number_injective n).eq_iff,
    cdSign_number]
  cases twist n x y <;> simp [signCoefficient]

/-- Evaluation of the catalogue tensor coincides with recursive doubling. -/
theorem cdTensor_eval (x y : Vec (2 ^ n) R) (k : Index n) :
    (Tensor.cayleyDickson R n).eval x y (enumWord n k) =
      product n (x ∘ enumWord n) (y ∘ enumWord n) k := by
  rw [product, standard_product_convolution, twistedProduct, Tensor.eval,
      ← (enumWord n).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (enumWord n).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cdTensor_entry]
  split <;> simp [mul_comm, mul_left_comm]

/-- Changing from low-bit test positions to word positions reverses
both sets of digits, and preserves the character pairing. -/
theorem walsh_entry (p q : Index n) :
    (walshHadamard n : Matrix _ _ R) (enumWord n p) (enumWord n q) =
      hadamardEntry p q := by
  rw [walshHadamard, ← Equiv.sum_comp (@Fin.revPerm n), ← Finset.prod_pow_eq_pow_sum]
  unfold hadamardEntry
  refine Finset.prod_congr rfl fun i _ => ?_
  change (-1 : R) ^ (if (number p).testBit i.rev && (number q).testBit i.rev then 1 else 0 : ℕ)
    = _
  rw [testBit_number, testBit_number]
  split <;> simp_all

end CDComplexity
