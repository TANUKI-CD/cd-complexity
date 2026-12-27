import CDComplexity.Walsh.Grid
import CDComplexity.Walsh.Rectangles
import CDComplexity.Paths

/-! # The recursive transform and the character of the binary field -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs
open MachineProofs.CayleyDickson Matrix Finset
open scoped Kronecker

variable {R X Y : Type} [CommRing R] {f n c : ℕ}

theorem Run.reindex [Fintype X] [DecidableEq X] [Fintype Y] {M : Matrix X X R}
    (h : Run M c) (e : Y ≃ X) : Run (M.submatrix e e) c := by
  have he : M.submatrix e e = Walsh.pull R e * M * (Walsh.pull R e)ᵀ := by
    ext i j;rw [mul_pull,pull_mul];rfl
  rw [he]
  simpa only [zero_add,add_zero] using ((Run.pull e).mul h).mul (Run.push e e.injective)

def H (R : Type) [CommRing R] (n : ℕ) : Matrix (Index n) (Index n) R := of hadamardEntry

theorem H_act {A : Type} [CommRing A] [Algebra R A] (x : Index n → A) :
    act (H R n) x = hadamard n x := by
  funext i
  simp [act,H,Algebra.smul_def,hadamard_matrix_entries,hadamardEntry,map_prod,apply_ite (algebraMap R A)]

theorem H_square (R : Type) [CommRing R] (n : ℕ) :
    H R n * H R n = ((2:R)^n) • (1 : Matrix (Index n) (Index n) R) := by
  ext i j
  have h := congrFun (hadamard_square n (Pi.single j (1:R))) i
  simpa [Matrix.mul_apply,H,hadamard_matrix_entries,Pi.single_apply,
    Matrix.one_apply,mul_ite,eq_comm] using h

theorem H_run (h2 : IsUnit (2:R)) (n : ℕ) : Run (H R n) (walshCost n) := by
  intro A _ _ x
  rw [H_act];exact walsh_steps h2 _

theorem walshCost_of_run (h : Run (H Halves n) c) : walshCost n ≤ c := by
  apply Nat.sInf_le
  change WalshProgram n c
  unfold WalshProgram
  dsimp only
  rw [←H_act (R := Halves)]
  exact h _ _

def boolEquiv : Bit ≃ Bool where
  toFun a := decide (a=1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

abbrev G (f : ℕ) := Fin f → Bit

def encode (f : ℕ) : G f ≃ Index f := Equiv.arrowCongr (Equiv.refl _) boolEquiv

def χ (R : Type) [CommRing R] (a : Bit) : R := bitSign R (boolEquiv a)

@[simp] theorem χ_zero : χ R 0 = 1 := rfl

theorem χ_add (a b : Bit) : χ R (a+b) = χ R a * χ R b := by
  have h : ∀ x y : Bit, boolEquiv (x+y) = (boolEquiv x ^^ boolEquiv y) := by decide
  rw [χ,h,bitSign_xor];rfl

@[simp] theorem χ_sq (a : Bit) : χ R a * χ R a = 1 := bitSign_sq _

theorem χ_sum (s : Finset X) (a : X → Bit) : χ R (∑ x ∈ s, a x) = ∏ x ∈ s, χ R (a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,χ_add,ih,prod_insert hi]

def binary (R : Type) [CommRing R] (f : ℕ) := (H R f).submatrix (encode f) (encode f)

theorem binary_entry (x y : G f) : binary R f x y = χ R (∑ i, x i * y i) := by
  have h : ∀ a b : Bit, boolEquiv (a*b) = (boolEquiv a && boolEquiv b) := by decide
  rw [χ_sum]
  simp only [binary,H,submatrix_apply,of_apply,hadamardEntry,χ,h,bitSign]
  rfl

theorem binary_square (R : Type) [CommRing R] (f : ℕ) :
    binary R f * binary R f = ((2:R)^f) • (1 : Matrix (G f) (G f) R) := by
  ext i j
  have h := congrArg (fun A => A (encode f i) (encode f j)) (H_square R f)
  simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,(encode f).injective.eq_iff] at h
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,←h]
  exact Equiv.sum_comp (encode f) (fun j' => H R f (encode f i) j' * H R f j' (encode f j))

theorem card_G (f : ℕ) : Fintype.card (G f) = 2^f := by
  rw [Fintype.card_congr (encode f)]
  simp [Index]

theorem fast_binary (h2 : IsUnit (2:R)) : Fast (volume G) (binary R) 1 := by
  refine ⟨0,fun f => ((H_run h2 f).reindex (encode f)).mono ?_⟩
  rw [one_mul,add_zero,volume,card_G,unitCost]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _) |>.le

end CDComplexity.Walsh
