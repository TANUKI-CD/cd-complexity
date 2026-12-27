import CDComplexity.Walsh.Wiring
import CDComplexity.Walsh.Shifts

/-!
# Joint spectral projections of the binary queries

All the matrix identities here hold over a commutative ring. In
particular the sectors may have different sizes, or even be zero.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker

structure Spectrum (R X : Type) [CommRing R] [Fintype X] [DecidableEq X] (m : ℕ) where
  proj : Index m → Matrix X X R
  complete : ∑ k, proj k = 1
  orthogonal : ∀ k l, proj k * proj l = if k=l then proj k else 0

namespace Spectrum
variable {R X I J L : Type} [CommRing R] [Fintype X] [DecidableEq X] {m : ℕ}
  (s : Spectrum R X m)

def realize (P : Index m → Matrix I J R) := ∑ k, P k ⊗ₖ s.proj k

def query (j : Fin m) := ∑ k : Index m, bitSign R (k j) • s.proj k

def total := ∑ k : Index m, parity R k • s.proj k

theorem const (A : Matrix I J R) :
    s.realize (fun _ => A) = A ⊗ₖ (1 : Matrix X X R) := by
  rw [realize,←kron_sum,s.complete]

theorem sign [DecidableEq I] :
    s.realize (fun k => parity R k • (1 : Matrix I I R)) =
      (1 : Matrix I I R) ⊗ₖ s.total := by
  simp only [realize,total,kron_sum,smul_kronecker,kronecker_smul]

theorem add (P Q : Index m → Matrix I J R) :
    s.realize (fun k => P k + Q k) = s.realize P + s.realize Q := by
  simp only [realize,add_kronecker,Finset.sum_add_distrib]

theorem sub (P Q : Index m → Matrix I J R) :
    s.realize (fun k => P k - Q k) = s.realize P - s.realize Q := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [realize,Matrix.sum_apply,sub_mul,Finset.sum_sub_distrib]

theorem scale (a : R) (P : Index m → Matrix I J R) :
    s.realize (fun k => a • P k) = a • s.realize P := by
  simp only [realize,smul_kronecker,Finset.smul_sum]

theorem mul [Fintype J] (P : Index m → Matrix I J R) (Q : Index m → Matrix J L R) :
    s.realize (fun k => P k * Q k) = s.realize P * s.realize Q := by
  rw [realize,realize,realize,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum,Fintype.sum_eq_single k]
  · rw [←mul_kronecker_mul,s.orthogonal,ite_eq_left rfl]
  · intro l hl
    rw [←mul_kronecker_mul,s.orthogonal,ite_eq_right (Ne.symm hl),kronecker_zero]

theorem pow [Fintype I] [DecidableEq I] (P : Index m → Matrix I I R) (n : ℕ) :
    s.realize (fun k => P k ^ n) = s.realize P ^ n := by
  induction n with
  | zero => simp only [pow_zero,s.const,one_kronecker_one]
  | succ n ih => simp only [pow_succ,s.mul,ih]

theorem pencil {M : Index m → Matrix I J R} (A : Matrix I J R) (B : Fin m → Matrix I J R)
    (h : ∀ k, M k = A + ∑ i, bitSign R (k i) • B i) :
    s.realize M = A ⊗ₖ (1 : Matrix X X R) + ∑ j, B j ⊗ₖ s.query j := by
  rw [show M = _ from funext h,s.add,s.const]
  simp only [realize,sum_kron,smul_kronecker,query,kron_sum,kronecker_smul]
  rw [Finset.sum_comm]

end Spectrum

theorem Corrects.expand {R W U : Type} [CommRing R] [Fintype W] [DecidableEq W] [Fintype U]
    {h z : R} {P : Matrix W W R} {H : Matrix U W R}
    {G : Matrix W U R} {T : Matrix U U R} (hc : Corrects h z P H G T) (hz : z*z=1) :
    z • (1 : Matrix W W R) =
      P + h • (P - P^3) - P * (G * T * H) * P +
      P * (G * (z • T) * H) + (G * (z • T) * H) * P - G * T * H := by
  rw [hc]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,smul_sub,smul_smul,hz,one_smul]
  abel

end CDComplexity.Walsh
