import CDComplexity.Cube.Labels
import CDComplexity.Cube.SharedMatrices

/-! # The two contributions to a raw edge of the weighted cube -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker
variable {R : Type*} [CommRing R] {I J K X Y Z : Type}

def piece (P : Matrix (X × I) (Y × J) R) (x : X) (y : Y) : Matrix I J R :=
  P.submatrix (Prod.mk x) (Prod.mk y)

theorem piece_mul [Fintype Y] [Fintype J] (P : X × Y → Matrix I J R)
    (Q : Y × Z → Matrix J K R) (x : X) (z : Z) :
    piece (blocks P * blocks Q) x z = ∑ y, P (x,y) * Q (y,z) := by
  ext i k
  simp [piece,blocks,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]

namespace Cloud
variable {a : R} {L u : ℕ} (G : Cloud (Fin L) u)
  [DecidableEq J] [Fintype K] (H : Selection G.labels J K a)

abbrev Outside (J : Type) := (G.A × G.Mark) × J
abbrev Inside (K : Type) := (G.B × G.Mark) × K

def rawP (i : Fin L) : Matrix (G.Outside J) (G.Inside K) R :=
  blocks fun z => if z.2.1 = G.shift i z.1.1 then
    G.middle R i z.1.2 z.2.2 • H.P (G.label i z.1.2) else 0

def rawT (i : Fin L) : Matrix (G.Inside K) (G.Outside J) R :=
  blocks fun z => if z.1.1 = G.shift i z.2.1 then
    G.middle R i z.1.2 z.2.2 • H.T (G.label i z.1.2) else 0

def rawC (ξ : Index L) (w : Weight L) : Matrix (G.Inside K) (G.Outside J) R :=
  blocks fun z => if z.1.2 = z.2.2 then G.sourceBlock H ξ w z.1.1 z.2.2 z.2.1 else 0

def rawE (η : Index L) (w : Weight L) : Matrix (G.Outside J) (G.Inside K) R :=
  blocks fun z => if z.2.2 = z.1.2 then G.targetBlock H η w z.1.1 z.1.2 z.2.1 else 0

theorem source_piece (ξ : Index L) (w : Weight L) (i : Fin L) (x y : G.A) (p q : G.Mark) :
    piece (G.rawP H i * G.rawC H ξ w) (x,p) (y,q) =
      G.middle R i p q • (H.P (G.label i p) * G.sourceBlock H ξ w (G.shift i x) q y) := by
  rw [rawP,rawC,piece_mul,Fintype.sum_eq_single (G.shift i x,q)]
  · simp only [ite_true,eq_self,Matrix.smul_mul]
  · rintro ⟨s,r⟩ hn
    by_cases hs : s = G.shift i x
    · subst s
      have hr : r ≠ q := fun he => hn (Prod.ext rfl he)
      simp [hr]
    · simp [hs]

theorem target_piece (η : Index L) (w : Weight L) (i : Fin L) (x y : G.A) (p q : G.Mark) :
    piece (G.rawE H η w * G.rawT H i) (x,p) (y,q) =
      G.middle R i p q • (G.targetBlock H η w x p (G.shift i y) * H.T (G.label i p)) := by
  rw [rawE,rawT,piece_mul,Fintype.sum_eq_single (G.shift i y,p)]
  · simp only [ite_true,eq_self,Matrix.mul_smul]
  · rintro ⟨s,r⟩ hn
    by_cases hs : s = G.shift i y
    · subst s
      have hr : r ≠ p := fun he => hn (Prod.ext rfl he)
      simp [hr]
    · simp [hs]

theorem raw_identity (ξ : Index L) (w : Weight L) (i : Fin L) :
    G.rawP H i * G.rawC H ξ w + G.rawE H (toggle ξ i) w * G.rawT H i =
      if w=(ξ,i) then a • (((1 : Matrix G.A G.A R) ⊗ₖ G.middle R i) ⊗ₖ (1 : Matrix J J R))
      else 0 := by
  ext ⟨⟨x,p⟩,l⟩ ⟨⟨y,q⟩,r⟩
  rw [Matrix.add_apply]
  change piece (G.rawP H i * G.rawC H ξ w) (x,p) (y,q) l r +
    piece (G.rawE H (toggle ξ i) w * G.rawT H i) (x,p) (y,q) l r = _
  rw [G.source_piece,G.target_piece,← Matrix.add_apply,← smul_add]
  by_cases hm : G.middle R i p q = 0
  · split <;> simp [hm]
  rw [G.block_identity H ξ w i x y p q (G.compatible i p q hm)]
  by_cases hx : x=y <;> by_cases hw : w=(ξ,i) <;>
    simp [hx,hw,Matrix.one_apply,mul_comm]

end Cloud
end CDComplexity.Cube
