import CDComplexity.WalshLower.Circuit
import CDComplexity.WalshLower.Characters
import CDComplexity.WalshCircuit
import OAI.LinearAlgebra.FiniteFourier.CircuitReindex

/-! # Walsh rows as a batch of enumerated character tables -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.WalshLower
open OAI.LinearAlgebra.FiniteFourier MachineProofs.LoopAlgebras

variable {n J s : ℕ} {F : Type*} [Field F]

def reorder (n J : ℕ) : (Fin J × Index n) ≃ (Fin (2^n) × Fin J) :=
  (Equiv.prodComm _ _).trans ((enumWord n).prodCongr (Equiv.refl _))

def direct (F : Type*) [Field F] (n J : ℕ) :
    Matrix (Fin J × Index n) (Fin J × Index n) F :=
  Matrix.of fun x => walshRow F x.1 x.2

theorem batch_eq (h2 : (2:F) ≠ 0) (n J : ℕ) :
    batchMatrix (fun _ : Fin J => block h2 n) =
      Matrix.reindex (reorder n J) (reorder n J) (direct F n J) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [batchMatrix,Matrix.blockDiagonal_apply]
  change (if j=l then (block h2 n).matrix i k else 0) =
    (if l=j then hadamardEntry ((enumWord n).symm i) ((enumWord n).symm k) else 0)
  simp only [block_entry, eq_comm (a := j)]

theorem batch_realizable (h2 : (2:F) ≠ 0) (hJ : 1 ≤ J) (h : ComputesWalsh F n J s) :
    RealizableAtMost (batchMatrix (fun _ : Fin J => block h2 n)) s := by
  obtain ⟨S,c,h⟩ := h
  let _ : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  rw [batch_eq]
  exact (realize c (direct F n J) (fun x => h x.1 x.2)).reindex _ _

end CDComplexity.WalshLower
