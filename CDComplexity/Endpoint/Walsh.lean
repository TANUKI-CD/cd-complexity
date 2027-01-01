import CDComplexity.Endpoint.Compile

/-!
# Coefficient and index changes for the rational Walsh circuit

A vertex is identified with the set of its true bits. The character
on that set is exactly the product of the signs in hadamardEntry.
First use a polynomial algebra over the rationals, then substitute
through the given map into the coefficient ring.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Endpoint
open MachineProofs.LoopAlgebras MachineProofs.LoopAlgebras.Proofs
open MachineProofs.CayleyDickson Set Finset MvPolynomial

variable {n c t : ℕ} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

def supportBits (x : Index n) := univ.filter fun i => x i = true

@[simp] theorem support_mem (x : Index n) (i : Fin n) :
    i ∈ supportBits x ↔ x i = true := by simp [supportBits]

def subsets (n : ℕ) : Index n ≃ Finset (Fin n) where
  toFun := supportBits
  invFun s i := decide (i ∈ s)
  left_inv x := by funext i;simp
  right_inv s := by ext i;simp

theorem entries (x y : Index n) :
    Sharp.walsh n (subsets n x) (subsets n y) = hadamardEntry x y := by
  change (-1:ℚ)^((supportBits x ∩ supportBits y).card) = _
  have he : supportBits x ∩ supportBits y = univ.filter (fun i => x i && y i) := by
    ext i
    simp
  rw [he,←prod_const,prod_filter]
  rfl

theorem run_walsh (h : Sharp.HCircuit (Sharp.walsh n) c t) :
    Walsh.Run (Walsh.H ℚ n) (3*c + 2^n) := by
  have hr := (run h).reindex (subsets n)
  rw [Fintype.card_finset,Fintype.card_fin] at hr
  rwa [show Walsh.H ℚ n = (Sharp.walsh n).submatrix (subsets n) (subsets n) by
    ext i j;exact (entries i j).symm]

theorem substitute (f : ℚ →+* R) (h : Walsh.Run (Walsh.H ℚ n) c) (x : Coordinates A n) :
    Steps R (range x) c (range (hadamard n x)) := by
  let φ := (algebraMap R A).comp f
  let g := eval₂Hom φ x
  let y : Coordinates (MvPolynomial (Index n) ℚ) n := X
  have hs := h _ y
  rw [Walsh.H_act] at hs
  have ht := hs.changeRing (R' := R) g (fun a => ⟨f a,by simp [g,φ]⟩)
  have he : g ∘ y = x := by funext i;simp [g,y]
  rw [←range_comp,←range_comp,map_hadamard,he] at ht
  exact ht

theorem two_unit (f : ℚ →+* R) : IsUnit (2:R) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map f

end CDComplexity.Endpoint
