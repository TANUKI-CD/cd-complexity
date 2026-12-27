import CDComplexity.Walsh.Window
import CDComplexity.Walsh.Repair
import Mathlib.Data.Matrix.Block

/-! # All shifts of the predictor, with simultaneous repair -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R] {m n z b s : ℕ}
  {I W U : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] [Fintype U]

/-- The finite matrices in the spectral calculation. W indexes the input
rows and U the check rows. Every row of the output carries independent data. -/
structure Scheme (R : Type*) [CommRing R] (m b : ℕ)
    (W U : Type) [Fintype W] [DecidableEq W] [Fintype U] where
  half : R
  twice : half*2 = 1
  A : Matrix W W R
  M : Index m → Matrix W W R
  pencil : Pencil M
  H : Matrix U W R
  G : Matrix W U R
  T : Index m → Matrix U U R
  repair : ∀ k, Corrects half (parity R k) (A * M k ^ b) H G (T k)

def shiftPerm (k : Index m) : Equiv.Perm (Index m) where
  toFun β := xorIndex k β
  invFun β := xorIndex k β
  left_inv β := by funext i;simp [xorIndex]
  right_inv β := by funext i;simp [xorIndex]

def rowSign (P : Index m → R) (k β : Index m) := parity R β * P (xorIndex k β)

def shifted (M : Index m → Matrix I I R) (k : Index m) :
    Matrix (I × Index m) (I × Index m) R :=
  blockDiagonal fun β => M (xorIndex k β)

omit [Fintype I] [DecidableEq I] in
theorem Pencil.shifted {M : Index m → Matrix I I R} (h : Pencil M) :
    Pencil (Walsh.shifted M) := by
  rintro ⟨x,β⟩ ⟨y,γ⟩
  by_cases he : β=γ
  · subst γ
    simp only [Walsh.shifted,blockDiagonal_apply_eq]
    exact (h x y).shift β
  · simp only [Walsh.shifted,blockDiagonal_apply_ne _ _ _ he]
    exact .const 0

def signs (R : Type*) [CommRing R] (I : Type) [DecidableEq I] (m : ℕ) :
    Matrix (I × Index m) (I × Index m) R := diagonal fun y => parity R y.2

theorem shifted_power {P : Index m → R} {M : Index m → Matrix I I R}
    (h : ∀ k, M k ^ b = P k • (1 : Matrix I I R)) (k : Index m) :
    signs R I m * shifted M k ^ b = diagonal fun y => rowSign P k y.2 := by
  rw [shifted,←blockDiagonal_pow]
  ext ⟨i,β⟩ ⟨j,γ⟩
  by_cases h₁ : i=j <;> by_cases h₂ : β=γ <;>
    simp [signs,Matrix.diagonal_mul,-blockDiagonal_pow,blockDiagonal_apply,Pi.pow_apply,h,h₁,h₂,rowSign]

def faults (n z b : ℕ) (k : Index (n^2)) :
    Fin (exceptional n z b).card ↪ Index (n^2) :=
  ((exceptional n z b).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)).trans
    (shiftPerm k).toEmbedding

theorem row_correct {P : Index (n^2) → R}
    (hp : ∀ k, lower n z ≤ count k → count k ≤ lower n z + b → P k = parity R k)
    {k β : Index (n^2)} (he : rowSign P k β ≠ parity R k) :
    ∃ i, β = faults n z b k i := by
  have h : xorIndex k β ∈ exceptional n z b := by
    by_contra hn
    simp only [exceptional,Finset.mem_filter,Finset.mem_univ,true_and,not_or,not_lt] at hn
    apply he
    rw [rowSign,hp _ hn.1 hn.2,parity_mul,mul_left_comm,parity_sq,mul_one]
  let x : exceptional n z b := ⟨xorIndex k β,h⟩
  refine ⟨(exceptional n z b).equivFin x,?_⟩
  simp [faults,shiftPerm,x,xorIndex,funext_iff]

/-- One table for each joint sign pattern. Its size is independent of k. -/
theorem repair_table (u : Index (n^2) → R) (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    {a : R} (ha : a*2 = 1) {P : Index (n^2) → R}
    (hp : ∀ k, lower n z ≤ count k → count k ≤ lower n z + b → P k = parity R k)
    (k : Index (n^2)) :
    ∃ T : Matrix (I × Fin (exceptional n z b).card) (I × Fin (exceptional n z b).card) R,
      Corrects a (parity R k) (diagonal fun y => rowSign P k y.2)
        ((1 : Matrix I I R) ⊗ₖ checks u (exceptional n z b).card)
        ((1 : Matrix I I R) ⊗ₖ (checks u (exceptional n z b).card)ᵀ) T := by
  let e := faults n z b k
  obtain ⟨T,hT⟩ := supported_rows (J := I) u hu e (fun β => residue a (parity R k) (rowSign P k β))
  refine ⟨T,corrects ha (parity_sq k) _ _ _ _ ?_⟩
  rintro ⟨i,β⟩ ⟨j,γ⟩ hi hj
  obtain ⟨x,rfl⟩ := row_correct hp (k := k) (β := β) hi
  obtain ⟨y,rfl⟩ := row_correct hp (k := k) (β := γ) hj
  simpa [e,EmbeddingLike.apply_eq_iff_eq] using hT (i,x) (j,y)

theorem scheme (h2 : IsUnit (2:R)) {q : R} (hq : Principal q b)
    (n z : ℕ) (hn : Nodes R (Index (n^2))) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I),
      Nonempty (Scheme R (n^2) b (I × Index (n^2)) (I × Fin (exceptional n z b).card)) := by
  obtain ⟨P,⟨I,_,_,_,M,hm,he⟩,hp⟩ := predictor h2 hq (n^2) (lower n z)
  obtain ⟨u,hu⟩ := hn
  obtain ⟨v,hv⟩ := h2
  have ha : (↑v⁻¹:R)*2 = 1 := by rw [←hv,Units.inv_mul]
  choose T hT using repair_table (I := I) u hu ha hp
  exact ⟨I,inferInstance,inferInstance,inferInstance,
    ⟨⟨_,ha,signs R I _,_,hm.shifted,_,_,T,fun k => by rw [shifted_power he];exact hT k⟩⟩⟩

end CDComplexity.Walsh
