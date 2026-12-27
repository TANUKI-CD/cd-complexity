import CDComplexity.Walsh.Binary
import CDComplexity.Walsh.Parallel
import CDComplexity.Walsh.BundleCost

/-! # The spectral resolution of an action of the elementary abelian group -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset MachineProofs.LoopAlgebras
open scoped Kronecker

variable {R X : Type} [CommRing R] [Fintype X] [DecidableEq X] {m : ℕ} {h : R}

theorem H_symm (k l : Index m) : H R m k l = H R m l k := by
  simp [H,hadamardEntry,Bool.and_comm]

theorem H_xor (k l t : Index m) :
    H R m k (xorIndex l t) = H R m k l * H R m k t := by
  have hx : ∀ a b c : Bool, (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by decide
  change (∏ i, bitSign R (k i && (l i ^^ t i))) =
    (∏ i, bitSign R (k i && l i)) * ∏ i, bitSign R (k i && t i)
  simp only [hx,bitSign_xor,prod_mul_distrib]

theorem H_orth (hh : h*2=1) (k l : Index m) :
    h^m * (∑ t, H R m k t * H R m t l) = if k=l then 1 else 0 := by
  rw [←Matrix.mul_apply,H_square,Matrix.smul_apply,smul_eq_mul,←mul_assoc,←mul_pow,hh,one_pow,
    one_mul,Matrix.one_apply]

def digit {m : ℕ} (j : Fin m) : Index m := fun i => decide (i=j)

theorem H_digit (k : Index m) (j : Fin m) :
    H R m k (digit j) = bitSign R (k j) := by
  change hadamardEntry k (digit j) = _
  rw [hadamardEntry,Fintype.prod_eq_single j]
  · simp [digit,bitSign]
  · intro i hi;simp [digit,hi]

theorem H_all (k : Index m) :
    H R m k (fun _ => true) = parity R k := by
  simp [H,hadamardEntry,parity,bitSign]

structure Action (R X : Type) [CommRing R] [Fintype X] [DecidableEq X] (m : ℕ) where
  op : Index m → Matrix X X R
  id : op (fun _ => false) = 1
  mul : ∀ k l, op k * op l = op (xorIndex k l)

namespace Action
variable (a : Action R X m)

def proj (h : R) (k : Index m) : Matrix X X R :=
  h^m • (∑ t, H R m k t • a.op t)

theorem recover (hh : h*2=1) (t : Index m) :
    (∑ k, H R m k t • a.proj h k) = a.op t := by
  simp only [proj,smul_sum,smul_smul]
  rw [sum_comm]
  have he (l : Index m) :
      (∑ k, (H R m k t * (h^m * H R m k l)) • a.op l) =
      (if t=l then 1 else (0:R)) • a.op l := by
    rw [←Finset.sum_smul,←H_orth hh,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by rw [H_symm k t,mul_left_comm]
  simp only [he,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]

theorem eigen (h : R) (k l : Index m) :
    a.proj h k * a.op l = H R m k l • a.proj h k := by
  simp only [proj,Matrix.smul_mul,Matrix.sum_mul,a.mul,smul_sum,smul_smul]
  let e := shiftPerm l
  refine Fintype.sum_equiv e _ _ fun t => ?_
  have he : e t = xorIndex t l := by funext i;simp [e,shiftPerm,xorIndex,Bool.xor_comm]
  rw [he,H_xor]
  have hs : H R m k l * H R m k l = 1 := by
    rw [←H_xor];simp [H,hadamardEntry,xorIndex]
  congr 1
  calc
    _ = h^m * H R m k t * (H R m k l * H R m k l) := by rw [hs,mul_one]
    _ = _ := by ring

theorem orth (hh : h*2=1) (k l : Index m) :
    a.proj h k * a.proj h l = if k=l then a.proj h k else 0 := by
  conv_lhs => rhs;unfold proj
  rw [Matrix.mul_smul,Matrix.mul_sum]
  simp only [Matrix.mul_smul,eigen,smul_smul]
  rw [←Finset.sum_smul,smul_smul]
  have he : (∑ i, H R m l i * H R m k i) = ∑ i, H R m k i * H R m i l :=
    sum_congr rfl fun i _ => by rw [H_symm l i,mul_comm]
  rw [he,H_orth hh,ite_smul,one_smul,zero_smul]

def spectrum (hh : h*2=1) : Spectrum R X m where
  proj := a.proj h
  complete := by
    have he := a.recover hh (fun _ => false)
    simpa [H,hadamardEntry,a.id] using he
  orthogonal := a.orth hh

theorem query (hh : h*2=1) (j : Fin m) :
    (a.spectrum hh).query j = a.op (digit j) := by
  simpa only [H_digit,Spectrum.query,spectrum] using a.recover hh (digit j)

theorem total (hh : h*2=1) :
    (a.spectrum hh).total = a.op (fun _ => true) := by
  simpa only [H_all,Spectrum.total,spectrum] using a.recover hh (fun _ => true)

end Action
end CDComplexity.Walsh
