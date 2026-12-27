import CDComplexity.Cube.Midpoints
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Choosing the midpoint coefficients over a semilocal ring

The alternating determinant gives a choice of bits for each residue field.
The Chinese remainder theorem lifts all those choices at once.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix

variable {k : ℕ} {A : Finset (Point k)} {R S : Type*} [CommRing R] [CommRing S]

theorem map_middle (φ : R →+* S) (b : A → R) :
    φ.mapMatrix (middle b) = middle (φ ∘ b) := by
  ext i j
  change φ (∑ z : A, if i.val+j.val = z.val+z.val then b z else 0) = _
  simp [middle, map_sum, apply_ite φ]

theorem middle_residue (A : Finset (Point k)) (M : Ideal R) [M.IsMaximal] :
    ∃ ε : A → Bool, Ideal.Quotient.mk M (middle (Middle.bit R ε)).det ≠ 0 := by
  classical
  by_contra! h
  have he := congrArg (Ideal.Quotient.mk M) (Middle.alternating_sum R A)
  simp [map_sum, h] at he

theorem middle_unit (R : Type*) [CommRing R] [Finite {M : Ideal R // M.IsMaximal}]
    (A : Finset (Point k)) : ∃ b : A → R, IsUnit (middle b).det := by
  classical
  let I := {M : Ideal R // M.IsMaximal}
  let f : I → Ideal R := Subtype.val
  have hm (i : I) : (f i).IsMaximal := i.property
  have hc : Pairwise (Function.onFun IsCoprime f) := by
    intro i j hij
    let := hm i
    let := hm j
    exact Ideal.isCoprime_of_isMaximal (fun e => hij (Subtype.ext e))
  choose ε hε using fun i : I => @middle_residue k R _ A (f i) (hm i)
  choose b hb using fun z : A => Ideal.pi_quotient_surjective hc
    (fun i => Ideal.Quotient.mk (f i) (Middle.bit R (ε i) z))
  refine ⟨b, ?_⟩
  by_contra h
  obtain ⟨M, hM, hd⟩ := exists_max_ideal_of_mem_nonunits h
  let i : I := ⟨M,hM⟩
  let φ := Ideal.Quotient.mk (f i)
  have he : φ ∘ b = φ ∘ Middle.bit R (ε i) := funext fun z => hb z i
  apply hε i
  have hd' : φ (middle b).det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd
  rw [φ.map_det, map_middle, he, ← map_middle, ← φ.map_det] at hd'
  exact hd'

end CDComplexity.Cube
