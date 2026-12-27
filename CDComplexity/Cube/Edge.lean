import CDComplexity.Cube.RawEdge

/-! # The scaled two-endpoint identity of Lemma 7.6 -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker
variable {R : Type*} [CommRing R] {t a : R} {L u v : ℕ}

/-- Coefficients at a single weight. The intermediate index K is
shared by the two orientations of the construction. -/
structure Edge (L : ℕ) (J K : Type) [DecidableEq J] [Fintype K] (a : R) where
  P : Fin L → Matrix J K R
  T : Fin L → Matrix K J R
  C : Index L → Weight L → Matrix K J R
  E : Index L → Weight L → Matrix J K R
  edge : ∀ ξ w i, P i * C ξ w + E (toggle ξ i) w * T i =
    if w=(ξ,i) then a • (1 : Matrix J J R) else 0

namespace Cloud
variable (G : Cloud (Fin L) u) {J K : Type} [DecidableEq J] [Fintype J] [Fintype K]

abbrev Core (J : Type) := (G.A × G.A) × J

def outerLeft (t : R) (J : Type) [DecidableEq J] : Matrix (G.Core J) (G.Outside J) R :=
  ((1 : Matrix G.A G.A R) ⊗ₖ G.collapse t) ⊗ₖ (1 : Matrix J J R)

def outerRight (t : R) (J : Type) [DecidableEq J] : Matrix (G.Outside J) (G.Core J) R :=
  ((1 : Matrix G.A G.A R) ⊗ₖ G.expandRight t) ⊗ₖ (1 : Matrix J J R)

theorem sandwich (ht : IsNilpotent t) (i : Fin L) :
    G.outerLeft t J *
      (((1 : Matrix G.A G.A R) ⊗ₖ G.middle R i) ⊗ₖ (1 : Matrix J J R)) *
        G.outerRight t J = t^(2*u) • (1 : Matrix (G.Core J) (G.Core J) R) := by
  simp only [outerLeft,outerRight,← mul_kronecker_mul,one_mul,G.remove_middle ht,
    kronecker_smul,smul_kronecker,one_kronecker_one]

def edgeFrom (ht : IsNilpotent t) (H : Selection G.labels J K a) :
    Edge L (G.Core J) (G.Inside K) (a * t^(2*u)) where
  P i := G.outerLeft t J * G.rawP H i
  T i := G.rawT H i * G.outerRight t J
  C ξ w := G.rawC H ξ w * G.outerRight t J
  E η w := G.outerLeft t J * G.rawE H η w
  edge ξ w i := by
    have he := congrArg (fun b => G.outerLeft t J * b * G.outerRight t J) (G.raw_identity H ξ w i)
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] at he ⊢
    rw [he]
    split
    · rw [← Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul,G.sandwich ht,mul_smul]
    · simp

def edge (H : Cloud G.labels v) (ht : IsNilpotent t) :
    Edge L (G.Core H.A) (G.Inside H.B) (t^(2*v) * t^(2*u)) :=
  G.edgeFrom ht (H.selection ht)

end Cloud
end CDComplexity.Cube
