import CDComplexity.Walsh.Shifts
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Restriction of scalars for the finite spectral computation

Represent an extension element by its matrix of left multiplication.
Every input and check row acquires one independent copy per basis vector.
The size ratio is unchanged, as is the degree of the pencil.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras Matrix

variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
  {I J K F W U : Type} [Fintype F] [DecidableEq F]
  (e : Module.Basis F R E) {b m : ℕ}

def expand (M : Matrix I J E) : Matrix (I × F) (J × F) R :=
  Matrix.of fun i j => Algebra.leftMulMatrix e (M i.1 j.1) i.2 j.2

theorem expand_mul [Fintype J] (M : Matrix I J E) (N : Matrix J K E) :
    expand e (M*N) = expand e M * expand e N := by
  ext ⟨i,x⟩ ⟨k,y⟩
  simp only [expand,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,map_sum,
    Matrix.sum_apply,map_mul]

theorem expand_add (M N : Matrix I J E) : expand e (M+N) = expand e M + expand e N := by
  ext
  simp [expand]

theorem expand_sub (M N : Matrix I J E) : expand e (M-N) = expand e M - expand e N := by
  ext
  simp [expand]

theorem expand_scale (c : R) (M : Matrix I J E) :
    expand e (algebraMap R E c • M) = c • expand e M := by
  ext
  simp only [expand,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,←Algebra.smul_def,
    map_smul]

theorem expand_one [DecidableEq I] :
    expand e (1 : Matrix I I E) = (1 : Matrix (I × F) (I × F) R) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hi : i=j
  · subst j
    by_cases hx : x=y
    · subst y; simp [expand]
    · simp [expand,hx]
  · simp [expand,hi]

theorem expand_pow [Fintype I] [DecidableEq I] (M : Matrix I I E) (n : ℕ) :
    expand e (M^n) = (expand e M)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,expand_one]
  | succ n ih => rw [pow_succ,expand_mul,ih,pow_succ]

omit [Algebra R E] in
theorem map_sign (φ : R →+* E) (a : Bool) : φ (bitSign R a) = bitSign E a := by
  cases a <;> simp [bitSign]

omit [Algebra R E] in
theorem map_parity (φ : R →+* E) (k : Index m) : φ (parity R k) = parity E k := by
  simp only [parity,map_prod,map_sign]

theorem Pencil.expand {M : Index m → Matrix I J E} (h : Pencil M) :
    Pencil (fun k => Walsh.expand e (M k)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  obtain ⟨a,u,hu⟩ := h i j
  let f := Algebra.leftMulMatrix e
  refine ⟨f a x y,fun l => f (u l) x y,fun k => ?_⟩
  change f (M k i j) x y = _
  have he (l : Fin m) : f (bitSign E (k l) * u l) =
      bitSign R (k l) • f (u l) := by
    rw [←map_sign (algebraMap R E),←Algebra.smul_def,map_smul]
  simp only [hu,map_add,map_sum,he,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

variable [Fintype W] [DecidableEq W] [Fintype U]

def Scheme.expand (ρ : Scheme E m b W U) {c : R} (hc : c*2=1) :
    Scheme R m b (W × F) (U × F) where
  half := c
  twice := hc
  A := Walsh.expand e ρ.A
  M k := Walsh.expand e (ρ.M k)
  pencil := ρ.pencil.expand e
  H := Walsh.expand e ρ.H
  G := Walsh.expand e ρ.G
  T k := Walsh.expand e (ρ.T k)
  repair k := by
    have h := ρ.repair k
    have hh : algebraMap R E c = ρ.half := by
      have he := congrArg (algebraMap R E) hc
      rw [map_mul,map_one,map_ofNat] at he
      exact IsUnit.mul_right_cancel (isUnit_of_dvd_unit
        (show (2:E) ∣ algebraMap R E c * 2 from dvd_mul_left _ _)
        (he.symm ▸ isUnit_one)) (he.trans ρ.twice.symm)
    unfold Corrects at h ⊢
    rw [←hh,←map_parity (algebraMap R E)] at h
    have h' := congrArg (Walsh.expand e) h
    simpa only [expand_add,expand_scale,expand_sub,expand_pow,expand_mul,expand_one] using h'

end CDComplexity.Walsh
