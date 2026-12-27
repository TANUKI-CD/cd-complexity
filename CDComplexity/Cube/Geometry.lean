import CDComplexity.Gray
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

/-!
# Short displacements for the weighted cube

The selection and edge arguments need only a lower estimate on short
*integer* combinations. We measure length by the sum of absolute values.
This lets us count the candidates directly by signed words.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras

abbrev Point (k : ℕ) := Fin k → ℤ
variable {I : Type} [Fintype I] {k u : ℕ}

def energy (x : I → ℤ) : ℤ := ∑ i, (x i)^2
def mass (x : I → ℤ) : ℤ := ∑ i, |x i|
def inner (x y : I → ℤ) : ℤ := ∑ i, x i * y i

theorem energy_nonneg (x : I → ℤ) : 0 ≤ energy x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

@[simp] theorem energy_zero : energy (0 : I → ℤ) = 0 := by simp [energy]
@[simp] theorem mass_zero : mass (0 : I → ℤ) = 0 := by simp [mass]

theorem energy_pos {x : I → ℤ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

theorem energy_eq_zero {x : I → ℤ} (h : energy x ≤ 0) : x = 0 :=
  by_contra fun hx => (energy_pos hx).not_ge h

theorem mass_le_energy (x : I → ℤ) : mass x ≤ energy x := by
  apply Finset.sum_le_sum
  intro i _
  rcases le_or_gt 0 (x i) with h | h
  · rw [abs_of_nonneg h]
    exact Int.le_self_sq _
  · rw [abs_of_neg h, ← neg_sq]
    exact Int.le_self_sq _

@[simp] theorem mass_neg (x : I → ℤ) : mass (-x) = mass x := by simp [mass]
@[simp] theorem energy_neg (x : I → ℤ) : energy (-x) = energy x := by simp [energy]

theorem mass_add (x y : I → ℤ) : mass (x+y) ≤ mass x + mass y := by
  simp only [mass, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_add_le _ _)

theorem mass_sub (x y : I → ℤ) : mass (x-y) ≤ mass x + mass y := by
  simpa [sub_eq_add_neg] using mass_add x (-y)

theorem energy_sub (x y : I → ℤ) :
    energy (x-y) = energy x + energy y - 2*inner x y := by
  simp only [energy,inner,Pi.sub_apply,Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem energy_add (x y : I → ℤ) :
    energy (x+y) = energy x + energy y + 2*inner x y := by
  simp only [energy,inner,Pi.add_apply,Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem energy_gap (x y : I → ℤ) :
    energy (x-y) ≤ 2*energy x + 2*energy y := by
  rw [energy_sub]
  have h := energy_nonneg (x+y)
  rw [energy_add] at h
  omega

theorem inner_symm (x y : I → ℤ) : inner x y = inner y x := by simp [inner,mul_comm]

theorem inner_add (x y z : I → ℤ) : inner x (y+z) = inner x y + inner x z := by
  simp [inner,mul_add,Finset.sum_add_distrib]

theorem inner_sub (x y z : I → ℤ) : inner x (y-z) = inner x y - inner x z := by
  simp [inner,mul_sub,Finset.sum_sub_distrib]

theorem inner_self (x : I → ℤ) : inner x x = energy x := by simp [inner,energy,sq]

def combine (v : I → Point k) : (I → ℤ) →ₗ[ℤ] Point k where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, mul_smul]

section
variable [DecidableEq I]

def basis (i : I) : I → ℤ := Pi.single i 1

@[simp] theorem mass_basis (i : I) : mass (basis i) = 1 := by
  rw [mass,Fintype.sum_eq_single i]
  · simp [basis]
  · intro j hj; simp [basis,hj]

@[simp] theorem combine_basis (v : I → Point k) (i : I) : combine v (basis i) = v i := by
  simp [combine, basis, Pi.single_apply]

end

/-- The properties used from the configuration in Lemma 7.1.
The parameter u bounds both bit lengths and squared norms. -/
structure Cloud (I : Type) [Fintype I] (u : ℕ) where
  k : ℕ
  A : Finset (Point k)
  B : Finset (Point k)
  v : I → Point k
  q : ℕ
  radius : ℕ
  nonempty : A.Nonempty
  small : A.card ≤ 2^u
  expansion : B.card ≤ 64*A.card
  closed : ∀ i x, x ∈ A → x + v i ∈ B
  boundA : ∀ x ∈ A, energy x ≤ u
  boundB : ∀ x ∈ B, energy x ≤ u
  boundV : ∀ i, energy (v i) ≤ u
  displacement : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ i j,
    x+y+v i = z+z+v j → energy (x-z) + energy (y-z) ≤ radius
  short : ∀ c, mass c ≤ 2*(q:ℤ)+4 → energy (combine v c) ≤ 4*(radius:ℤ) → mass c ≤ q
  faithful : ∀ c, mass c ≤ 2*(q:ℤ)+4 → combine v c = 0 → c = 0

namespace Cloud
variable (G : Cloud I u)

def shift (i : I) (x : G.A) : G.B := ⟨x.val + G.v i,G.closed _ _ x.property⟩

@[simp] theorem shift_val (i : I) (x : G.A) : (G.shift i x).val = x.val + G.v i := rfl

theorem shift_injective (i : I) : Function.Injective (G.shift i) :=
  fun _ _ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem pos : 0 < Fintype.card G.A := by
  rw [Fintype.card_coe]
  exact Finset.card_pos.mpr G.nonempty

theorem size : Fintype.card G.A ≤ 2^u := by simpa using G.small
theorem expand : Fintype.card G.B ≤ 64*Fintype.card G.A := by simpa using G.expansion

def incidence (x y z : G.A) (i j : I) : Prop :=
  x.val + y.val + G.v i = z.val + z.val + G.v j

theorem near {x y z : G.A} {i j : I} (h : G.incidence x y z i j) :
    energy (x.val-z.val) ≤ G.radius ∧ energy (z.val-y.val) ≤ G.radius := by
  have e := G.displacement _ x.property _ y.property _ z.property i j h
  rw [← neg_sub y.val, energy_neg]
  have := energy_nonneg (x.val-z.val)
  have := energy_nonneg (y.val-z.val)
  omega

end Cloud
end CDComplexity.Cube
