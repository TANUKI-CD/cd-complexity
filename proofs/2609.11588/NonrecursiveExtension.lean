module

public import specs.«2609.11588».NonrecursiveExtension
public import proofs.«2609.11588».NonrecursiveProgram
public import proofs.«2609.11588».SparseExtension

/-! Proofs of the actual coefficient-algebra fusion program specified
in `specs/2609.11588/NonrecursiveExtension.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem nonrecursive_extension_correct : Statements.NonrecursiveExtensionCorrect (R := R) (S := S) := by
  intro model μ n input
  have h := lifted_bilinear_program_decode model (nonrecursiveRow n) id
    (nonrecursiveWeight μ n) (nonrecursiveLeft n) (nonrecursiveRight n) input
  have hw (term : NonrecursiveTerm n) := map_nonrecursive_weight (algebraMap R S) μ n term
  simp_rw [hw] at h
  refine h.trans ?_
  change nonrecursiveSparse (fun k => algebraMap R S (μ k)) n
    (decodeArray model (fun ih => input (false, ih)))
    (decodeArray model (fun ih => input (true, ih))) = _
  exact nonrecursive_sparse_correct _ n _ _

theorem nonrecursive_extension_counts : Statements.NonrecursiveExtensionCounts (R := R) (S := S) := by
  intro model μ n
  have h := lifted_bilinear_program_correct model (nonrecursiveRow n) id
    (nonrecursiveWeight μ n) (nonrecursiveLeft n) (nonrecursiveRight n)
  have hc : Fintype.card (NonrecursiveTerm n) = 6 * 2 ^ n := by
    simp [NonrecursiveTerm, Fintype.card_prod]
  have ho : Fintype.card (Fin (n + 1) → Bool) = 2 * 2 ^ n := by
    simp [pow_succ, Nat.mul_comm]
  refine ⟨h.2.1, h.2.2.1.trans ?_, h.2.2.2.1.trans ?_, h.2.2.2.2.trans ?_⟩
  · rw [hc]
    ring
  · rw [hc]
    ring
  · rw [hc, ho]
    ring

end MachineProofs.CayleyDickson.Proofs
