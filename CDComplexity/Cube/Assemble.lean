import CDComplexity.Cube.Edge

/-!
# All edges at once

For each vertex the variable matrix acts once on all columns. The
fixed matrices enter only through pre- or postcomposition. The tensor
of coefficients is indexed by a weight, an output and an input.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open MachineProofs.LoopAlgebras Matrix
open scoped Matrix Kronecker
variable {R : Type*} [CommRing R] {J K B : Type} {a b : R} {L : ℕ}

def atomic (R : Type*) [CommRing R] (J : Type) [DecidableEq J] (w : Weight L) :
    Matrix (Index L × J) (Index L × J) R :=
  Matrix.of fun y x =>
    if x.1 = w.1 ∧ y.1 = toggle w.1 w.2 ∧ y.2=x.2 then 1 else 0

def neighbors (P : Fin L → Matrix J K R) :
    Matrix (Index L × J) (Index L × K) R :=
  blocks fun p => ∑ i, if p.1 = toggle p.2 i then P i else 0

def localMatrix (C : Index L → Weight L → Matrix J K R) (w : Weight L) :
    Matrix (Index L × J) (Index L × K) R :=
  blocks fun p => if p.1=p.2 then C p.1 w else 0

theorem source_mul [Fintype K] (P : Fin L → Matrix J K R) (C : Index L → Weight L → Matrix K J R)
    (w : Weight L) (η ξ : Index L) :
    piece (neighbors P * localMatrix C w) η ξ =
      ∑ i, if η = toggle ξ i then P i * C ξ w else 0 := by
  rw [neighbors,localMatrix,piece_mul,Fintype.sum_eq_single ξ]
  · simp only [eq_self,ite_true,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  · intro ζ hz; simp [hz]

theorem target_mul [Fintype K] (E : Index L → Weight L → Matrix J K R)
    (T : Fin L → Matrix K J R) (w : Weight L) (η ξ : Index L) :
    piece (localMatrix E w * neighbors T) η ξ =
      ∑ i, if η = toggle ξ i then E η w * T i else 0 := by
  rw [neighbors,localMatrix,piece_mul,Fintype.sum_eq_single η]
  · simp only [eq_self,ite_true,Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  · intro ζ hz; simp [Ne.symm hz]

namespace Edge
variable [DecidableEq J] [Fintype K] (H : Edge L J K a)

theorem assemble (w : Weight L) :
    neighbors H.P * localMatrix H.C w + localMatrix H.E w * neighbors H.T =
      a • atomic R J w := by
  obtain ⟨x,l⟩ := w
  ext ⟨η,j⟩ ⟨ξ,k⟩
  rw [Matrix.add_apply]
  change piece (neighbors H.P * localMatrix H.C (x,l)) η ξ j k +
    piece (localMatrix H.E (x,l) * neighbors H.T) η ξ j k = _
  rw [source_mul,target_mul,← Matrix.add_apply,← Finset.sum_add_distrib]
  have h (i : Fin L) :
      (if η = toggle ξ i then H.P i * H.C ξ (x,l) else 0) +
        (if η = toggle ξ i then H.E η (x,l) * H.T i else 0) =
      if i=l then (if x=ξ ∧ η=toggle ξ i then a • (1 : Matrix J J R) else 0) else 0 := by
    by_cases he : η=toggle ξ i
    · subst η
      simp only [eq_self,ite_true,H.edge,Prod.mk.injEq,and_true]
      by_cases hi : i=l
      · simp [hi]
      · simp [hi,Ne.symm hi]
    · simp [he]
  simp_rw [h]
  rw [Fintype.sum_eq_single l]
  · by_cases hx : x=ξ
    · subst x; by_cases he : η=toggle ξ l <;> simp [atomic,he,Matrix.one_apply]
    · simp [atomic,hx,Ne.symm hx]
  · intro i hi; simp [hi]

def copies (X : Type) [Fintype X] [DecidableEq X] :
    Edge L (J × X) (K × X) a where
  P i := H.P i ⊗ₖ (1 : Matrix X X R)
  T i := H.T i ⊗ₖ (1 : Matrix X X R)
  C ξ w := H.C ξ w ⊗ₖ (1 : Matrix X X R)
  E η w := H.E η w ⊗ₖ (1 : Matrix X X R)
  edge ξ w i := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,one_mul,← add_kronecker,H.edge]
    split
    · rw [smul_kronecker,one_kronecker_one]
    · rw [zero_kronecker]

omit [DecidableEq J] [Fintype K] in
private theorem local_factored [Fintype B] {M : Index L → Weight L → Matrix J K R}
    (h : ∀ ξ, Factored (M ξ) b B) : Factored (localMatrix M) b (Index L × B) := by
  refine (Factored.blocks h).congr ?_
  intro w
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases e : x=y <;> simp [localMatrix,blocks,e]

theorem factored [Fintype B] (hc : ∀ ξ, Factored (H.C ξ) b B)
    (he : ∀ η, Factored (H.E η) b B) :
    Factored (atomic R J (L := L)) (b*a) ((Index L × B) ⊕ (Index L × B)) := by
  have h₁ : Factored (localMatrix H.C) b (Index L × B) := local_factored hc
  have h₂ : Factored (localMatrix H.E) b (Index L × B) := local_factored he
  refine ((h₁.left (neighbors H.P)).add (h₂.right (neighbors H.T))).congr ?_
  intro w
  rw [H.assemble, mul_smul]

end Edge
end CDComplexity.Cube
