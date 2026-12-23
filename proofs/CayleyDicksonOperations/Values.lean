module

public import specs.CayleyDicksonOperations.Values
public import proofs.CayleyDicksonOperations.Loop
public import proofs.CayleyDicksonOperations.OctonionSchedule
public import Mathlib.Tactic

/-! Proofs of the propositions stated in `specs/CayleyDicksonOperations/Values.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDicksonOperations.Proofs

open Arithmetic Arithmetic.Proofs CayleyDickson CayleyDickson.Proofs LoopAlgebras
universe u
variable {R : Type u} [CommRing R]

theorem operations_at_most_mono : Statements.OperationsAtMostMono (R := R) := by
  intro ι ο _ _ f c c' ⟨p, hp, hc⟩ h
  exact ⟨p, hp, hc.trans h⟩

theorem field_multiplication_rank (F : Type u) [Field F] : Statements.FieldMultiplicationRank F := by
  intro hchar
  have hμ : ∀ k : ℕ, 1 ≤ k → (fun _ => (-1 : F)) k ≠ 0 := fun _ _ => neg_ne_zero.mpr one_ne_zero
  have h2 : IsUnit (2 : F) := Ne.isUnit (Ring.two_ne_zero hchar)
  refine ⟨fun n hn => ?_, fun hsq n hn =>
    square_parameter_ranks (F := F) (fun _ => (-1 : F)) hchar hμ (fun _ _ => hsq) n hn⟩
  have hex : ∃ r, HasBilinearRankAtMost (R := F) (multiply (fun _ => (-1 : F)) n) r :=
    ⟨_, LoopAlgebras.Proofs.standard_cd_sharp_rank (R := F) h2 n (by omega)⟩
  have hc := ((LoopAlgebras.Proofs.loop_rank_explicit_bounds (F := F) hchar).1 n hn).1
  apply ((LoopAlgebras.Proofs.bilinear_complexity_le_iff (F := F) _ hex).2 _).mp
  calc LoopAlgebras.bilinearComplexity F (multiply (fun _ => (-1 : F)) n)
      = ((LoopAlgebras.bilinearComplexity F (multiply (fun _ => (-1 : F)) n) : ℤ)).toNat :=
        (Int.toNat_natCast _).symm
    _ ≤ _ := Int.toNat_le_toNat hc

theorem field_multiplication_tensor_rank (F : Type u) [Field F] :
    Statements.FieldMultiplicationTensorRank F := by
  intro hchar
  obtain ⟨h1, h2⟩ := field_multiplication_rank F hchar
  exact ⟨fun n hn => (multiplication_tensor_rank_iff (fun _ => (-1 : F)) n _).mpr (h1 n hn),
    fun hsq n hn => (multiplication_tensor_rank_iff (fun _ => (-1 : F)) n _).mpr (h2 hsq n hn)⟩

theorem field_loop_multiplication_tensor_rank (F : Type u) [Field F] :
    Statements.FieldLoopMultiplicationTensorRank F := by
  intro hchar
  obtain ⟨h1, h2⟩ := field_multiplication_rank F hchar
  have hhalf : (1 / 2 : F) * 2 = 1 := by
    have := Ring.two_ne_zero hchar
    field_simp
  exact ⟨fun n hn => (loop_multiplication_tensor_rank_iff n _).mpr
      (loop_rank_from_cd (1 / 2 : F) hhalf n _ (h1 n hn)),
    fun hsq n hn => (loop_multiplication_tensor_rank_iff n _).mpr
      (loop_rank_from_cd (1 / 2 : F) hhalf n _ (h2 hsq n hn))⟩

theorem loop_multiplication_tensor_rank_lower_bound [Nontrivial R] :
    Statements.LoopMultiplicationTensorRankLowerBound (R := R) := by
  intro n
  exact loop_multiplication_rank_lower_bound n _
    ((loop_multiplication_tensor_rank_iff n _).mp le_rfl)

theorem loop_commutator_tensor_ranks : Statements.LoopCommutatorTensorRanks (R := R) := by
  refine ⟨fun n hn => ?_, fun htwo n hn => ?_⟩
  · rw [loop_commutator_tensor_rank_eq (Ne.isUnit two_ne_zero) n]
    exact real_commutator_tensor_rank.2.2.2 n hn
  · rw [loop_commutator_tensor_rank_eq htwo n]
    exact ring_commutator_tensor_rank htwo n hn

theorem field_loop_commutator_tensor_rank (F : Type u) [Field F] :
    Statements.FieldLoopCommutatorTensorRank F := by
  intro hchar n hn
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) n]
  exact ⟨field_commutator_tensor_rank F hchar n hn,
    fun hsq => square_root_field_commutator_tensor_rank F hchar hsq n hn,
    commutator_tensor_rank_lower_bound F hchar n hn⟩

theorem octonion_conjugation_operations : Statements.OctonionConjugationOperations (R := R) := by
  exact conjugation_operations 3

theorem octonion_norm_operations : Statements.OctonionNormOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (norm_operations 3) (by decide)

theorem octonion_squaring_operations : Statements.OctonionSquaringOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (squaring_operations 3) (by decide)

theorem octonion_commutator_real_operations : Statements.OctonionCommutatorRealOperations := by
  exact real_commutator_operations.2.1

theorem octonion_associator_real_operations : Statements.OctonionAssociatorRealOperations := by
  exact real_associator_operations.2.2.1

theorem octonion_multiplication_real_operations : Statements.OctonionMultiplicationRealOperations := by
  exact real_multiplication_operations.2.2.1

theorem octonion_commutator_ring_operations : Statements.OctonionCommutatorRingOperations (R := R) := by
  have h := commutator_program_counts 3 (octonionScheduleProgram (R := R)) octonion_schedule_correct
  refine ⟨_, h.1, ?_⟩
  rw [h.2, (octonion_schedule_counts (R := R)).2.2.2]
  decide

theorem octonion_associator_ring_operations : Statements.OctonionAssociatorRingOperations (R := R) := by
  have h := associator_program_counts 3 (octonionScheduleProgram (R := R)) octonion_schedule_correct
  refine ⟨_, h.1, ?_⟩
  rw [h.2, (octonion_schedule_counts (R := R)).2.2.2]
  decide

theorem octonion_multiplication_ring_operations : Statements.OctonionMultiplicationRingOperations (R := R) := by
  exact octonion_schedule_operations

theorem octonion_multiplication_ring_tensor_rank : Statements.OctonionMultiplicationRingTensorRank (R := R) := by
  exact (octonion_schedule_rank (R := R)).2

theorem octonion_multiplication_tensor_rank_lower_bound [Nontrivial R] : Statements.OctonionMultiplicationTensorRankLowerBound (R := R) := by
  exact le_trans (by decide) (multiplication_tensor_rank_lower_bound (R := R) 3)

theorem octonion_commutator_real_tensor_rank : Statements.OctonionCommutatorRealTensorRank := by
  exact real_commutator_tensor_rank.2.2.1

theorem octonion_commutator_field_tensor_rank (F : Type u) [Field F] : Statements.OctonionCommutatorFieldTensorRank F := by
  intro hchar
  exact (field_commutator_tensor_rank F hchar 3 (by decide)).trans (by decide)

theorem octonion_commutator_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.OctonionCommutatorSquareRootFieldTensorRank F := by
  intro hchar hsq
  exact (square_root_field_commutator_tensor_rank F hchar hsq 3 (by decide)).trans (by decide)

theorem octonion_commutator_ring_tensor_rank : Statements.OctonionCommutatorRingTensorRank (R := R) := by
  exact (commutator_tensor_rank_iff 3 44).mpr
    (commutator_rank_from_multiplication 3 44 (octonion_schedule_rank (R := R)).1)

theorem octonion_commutator_tensor_rank_lower_bound (F : Type u) [Field F] : Statements.OctonionCommutatorTensorRankLowerBound F := by
  intro hchar
  exact le_trans (by decide) (commutator_tensor_rank_lower_bound F hchar 3 (by decide))

theorem sedenion_conjugation_operations : Statements.SedenionConjugationOperations (R := R) := by
  exact conjugation_operations 4

theorem sedenion_norm_operations : Statements.SedenionNormOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (norm_operations 4) (by decide)

theorem sedenion_squaring_operations : Statements.SedenionSquaringOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (squaring_operations 4) (by decide)

theorem sedenion_commutator_real_operations : Statements.SedenionCommutatorRealOperations := by
  exact operations_at_most_mono _ _ _ (real_commutator_operations.2.2 4 (by decide)) (by decide)

theorem sedenion_associator_real_operations : Statements.SedenionAssociatorRealOperations := by
  exact operations_at_most_mono _ _ _ (real_associator_operations.2.2.2 4 (by decide)) (by decide)

theorem sedenion_multiplication_real_operations : Statements.SedenionMultiplicationRealOperations := by
  exact operations_at_most_mono _ _ _ (real_multiplication_operations.2.2.2 4 (by decide)) (by decide)

theorem sedenion_commutator_ring_operations : Statements.SedenionCommutatorRingOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (commutator_operations_direct 4) (by decide)

theorem sedenion_associator_ring_operations : Statements.SedenionAssociatorRingOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (associator_operations_direct 4) (by decide)

theorem sedenion_multiplication_ring_operations : Statements.SedenionMultiplicationRingOperations (R := R) := by
  refine ⟨_, CayleyDickson.Proofs.direct_multiplication_program_correct 4, ?_⟩
  rw [(CayleyDickson.Proofs.direct_multiplication_program_counts (R := R) 4).2.2.2.1]
  decide

theorem sedenion_multiplication_ring_tensor_rank : Statements.SedenionMultiplicationRingTensorRank (R := R) := by
  intro htwo
  exact (ring_multiplication_tensor_rank htwo 4 (by decide)).trans (by decide)

theorem sedenion_multiplication_field_tensor_rank (F : Type u) [Field F] : Statements.SedenionMultiplicationFieldTensorRank F := by
  intro hchar
  exact ((field_multiplication_tensor_rank F hchar).1 4 (by decide)).trans (by decide)

theorem sedenion_multiplication_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.SedenionMultiplicationSquareRootFieldTensorRank F := by
  intro hchar hsq
  exact ((field_multiplication_tensor_rank F hchar).2 hsq 4 (by decide)).trans (by decide)

theorem sedenion_multiplication_tensor_rank_lower_bound [Nontrivial R] : Statements.SedenionMultiplicationTensorRankLowerBound (R := R) := by
  exact le_trans (by decide) (multiplication_tensor_rank_lower_bound (R := R) 4)

theorem sedenion_commutator_real_tensor_rank : Statements.SedenionCommutatorRealTensorRank := by
  exact (real_commutator_tensor_rank.2.2.2 4 (by decide)).trans (by decide)

theorem sedenion_commutator_field_tensor_rank (F : Type u) [Field F] : Statements.SedenionCommutatorFieldTensorRank F := by
  intro hchar
  exact (field_commutator_tensor_rank F hchar 4 (by decide)).trans (by decide)

theorem sedenion_commutator_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.SedenionCommutatorSquareRootFieldTensorRank F := by
  intro hchar hsq
  exact (square_root_field_commutator_tensor_rank F hchar hsq 4 (by decide)).trans (by decide)

theorem sedenion_commutator_ring_tensor_rank : Statements.SedenionCommutatorRingTensorRank (R := R) := by
  intro htwo
  exact (ring_commutator_tensor_rank htwo 4 (by decide)).trans (by decide)

theorem sedenion_commutator_tensor_rank_lower_bound (F : Type u) [Field F] : Statements.SedenionCommutatorTensorRankLowerBound F := by
  intro hchar
  exact le_trans (by decide) (commutator_tensor_rank_lower_bound F hchar 4 (by decide))

theorem trigintaduonion_conjugation_operations : Statements.TrigintaduonionConjugationOperations (R := R) := by
  exact conjugation_operations 5

theorem trigintaduonion_norm_operations : Statements.TrigintaduonionNormOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (norm_operations 5) (by decide)

theorem trigintaduonion_squaring_operations : Statements.TrigintaduonionSquaringOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (squaring_operations 5) (by decide)

theorem trigintaduonion_commutator_real_operations : Statements.TrigintaduonionCommutatorRealOperations := by
  exact operations_at_most_mono _ _ _ (real_commutator_operations.2.2 5 (by decide)) (by decide)

theorem trigintaduonion_associator_real_operations : Statements.TrigintaduonionAssociatorRealOperations := by
  exact operations_at_most_mono _ _ _ (real_associator_operations.2.2.2 5 (by decide)) (by decide)

theorem trigintaduonion_multiplication_real_operations : Statements.TrigintaduonionMultiplicationRealOperations := by
  exact operations_at_most_mono _ _ _ (real_multiplication_operations.2.2.2 5 (by decide)) (by decide)

theorem trigintaduonion_commutator_ring_operations : Statements.TrigintaduonionCommutatorRingOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (commutator_operations_direct 5) (by decide)

theorem trigintaduonion_associator_ring_operations : Statements.TrigintaduonionAssociatorRingOperations (R := R) := by
  exact operations_at_most_mono _ _ _ (associator_operations_direct 5) (by decide)

theorem trigintaduonion_multiplication_ring_operations : Statements.TrigintaduonionMultiplicationRingOperations (R := R) := by
  refine ⟨_, CayleyDickson.Proofs.direct_multiplication_program_correct 5, ?_⟩
  rw [(CayleyDickson.Proofs.direct_multiplication_program_counts (R := R) 5).2.2.2.1]
  decide

theorem trigintaduonion_multiplication_ring_tensor_rank : Statements.TrigintaduonionMultiplicationRingTensorRank (R := R) := by
  intro htwo
  exact (ring_multiplication_tensor_rank htwo 5 (by decide)).trans (by decide)

theorem trigintaduonion_multiplication_field_tensor_rank (F : Type u) [Field F] : Statements.TrigintaduonionMultiplicationFieldTensorRank F := by
  intro hchar
  exact ((field_multiplication_tensor_rank F hchar).1 5 (by decide)).trans (by decide)

theorem trigintaduonion_multiplication_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.TrigintaduonionMultiplicationSquareRootFieldTensorRank F := by
  intro hchar hsq
  exact ((field_multiplication_tensor_rank F hchar).2 hsq 5 (by decide)).trans (by decide)

theorem trigintaduonion_multiplication_tensor_rank_lower_bound [Nontrivial R] : Statements.TrigintaduonionMultiplicationTensorRankLowerBound (R := R) := by
  exact le_trans (by decide) (multiplication_tensor_rank_lower_bound (R := R) 5)

theorem trigintaduonion_commutator_real_tensor_rank : Statements.TrigintaduonionCommutatorRealTensorRank := by
  exact (real_commutator_tensor_rank.2.2.2 5 (by decide)).trans (by decide)

theorem trigintaduonion_commutator_field_tensor_rank (F : Type u) [Field F] : Statements.TrigintaduonionCommutatorFieldTensorRank F := by
  intro hchar
  exact (field_commutator_tensor_rank F hchar 5 (by decide)).trans (by decide)

theorem trigintaduonion_commutator_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.TrigintaduonionCommutatorSquareRootFieldTensorRank F := by
  intro hchar hsq
  exact (square_root_field_commutator_tensor_rank F hchar hsq 5 (by decide)).trans (by decide)

theorem trigintaduonion_commutator_ring_tensor_rank : Statements.TrigintaduonionCommutatorRingTensorRank (R := R) := by
  intro htwo
  exact (ring_commutator_tensor_rank htwo 5 (by decide)).trans (by decide)

theorem trigintaduonion_commutator_tensor_rank_lower_bound (F : Type u) [Field F] : Statements.TrigintaduonionCommutatorTensorRankLowerBound F := by
  intro hchar
  exact le_trans (by decide) (commutator_tensor_rank_lower_bound F hchar 5 (by decide))

theorem loop3_multiplication_ring_tensor_rank : Statements.Loop3MultiplicationRingTensorRank (R := R) := by
  intro htwo
  obtain ⟨u, hu⟩ := htwo
  have hhalf : (↑u⁻¹ : R) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  exact ((loop_multiplication_tensor_rank_iff 3 _).mpr
    (loop_rank_from_cd _ hhalf 3 44 (octonion_schedule_rank (R := R)).1)).trans (by decide)

theorem loop3_multiplication_tensor_rank_lower_bound [Nontrivial R] : Statements.Loop3MultiplicationTensorRankLowerBound (R := R) := by
  exact le_trans (by decide) (loop_multiplication_tensor_rank_lower_bound (R := R) 3)

theorem loop3_commutator_real_tensor_rank : Statements.Loop3CommutatorRealTensorRank := by
  unfold Statements.Loop3CommutatorRealTensorRank
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit two_ne_zero) 3]
  exact octonion_commutator_real_tensor_rank

theorem loop3_commutator_field_tensor_rank (F : Type u) [Field F] : Statements.Loop3CommutatorFieldTensorRank F := by
  intro hchar
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 3]
  exact octonion_commutator_field_tensor_rank F hchar

theorem loop3_commutator_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.Loop3CommutatorSquareRootFieldTensorRank F := by
  intro hchar hsq
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 3]
  exact octonion_commutator_square_root_field_tensor_rank F hchar hsq

theorem loop3_commutator_ring_tensor_rank : Statements.Loop3CommutatorRingTensorRank (R := R) := by
  intro htwo
  rw [loop_commutator_tensor_rank_eq htwo 3]
  exact octonion_commutator_ring_tensor_rank

theorem loop3_commutator_tensor_rank_lower_bound (F : Type u) [Field F] : Statements.Loop3CommutatorTensorRankLowerBound F := by
  intro hchar
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 3]
  exact octonion_commutator_tensor_rank_lower_bound F hchar

theorem loop3_commutator_real_operations : Statements.Loop3CommutatorRealOperations := by
  exact real_loop_commutator_operations.2.1

theorem loop3_associator_real_operations : Statements.Loop3AssociatorRealOperations := by
  exact real_loop_associator_operations.1

theorem loop3_squaring_ring_operations : Statements.Loop3SquaringRingOperations (R := R) := by
  intro htwo
  exact operations_at_most_mono _ _ _ (loop_squaring_operations htwo 3) (by decide)

theorem loop3_commutator_ring_operations : Statements.Loop3CommutatorRingOperations (R := R) := by
  intro htwo
  obtain ⟨u, hu⟩ := htwo
  have hhalf : (↑u⁻¹ : R) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  have h := loop_commutator_program_counts _ hhalf 3 (octonionScheduleProgram (R := R))
    octonion_schedule_correct
  refine ⟨_, h.1, ?_⟩
  rw [h.2, (octonion_schedule_counts (R := R)).2.2.2]
  decide

theorem loop3_associator_ring_operations : Statements.Loop3AssociatorRingOperations (R := R) := by
  intro htwo
  obtain ⟨u, hu⟩ := htwo
  have hhalf : (↑u⁻¹ : R) * 2 = 1 := by rw [← hu]; exact u.inv_mul
  have h := loop_associator_program_counts _ hhalf 3 (octonionScheduleProgram (R := R))
    octonion_schedule_correct
  refine ⟨_, h.1, ?_⟩
  rw [h.2, (octonion_schedule_counts (R := R)).2.2.2]
  have hf := fine_scalar_cost_bound (↑u⁻¹ : R)
  omega

theorem loop4_multiplication_ring_tensor_rank : Statements.Loop4MultiplicationRingTensorRank (R := R) := by
  intro htwo
  exact ((ring_loop_multiplication_tensor_rank htwo 4 (by decide)).1).trans (by decide)

theorem loop4_multiplication_field_tensor_rank (F : Type u) [Field F] : Statements.Loop4MultiplicationFieldTensorRank F := by
  intro hchar
  exact ((field_loop_multiplication_tensor_rank F hchar).1 4 (by decide)).trans (by decide)

theorem loop4_multiplication_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.Loop4MultiplicationSquareRootFieldTensorRank F := by
  intro hchar hsq
  exact ((field_loop_multiplication_tensor_rank F hchar).2 hsq 4 (by decide)).trans (by decide)

theorem loop4_multiplication_tensor_rank_lower_bound [Nontrivial R] : Statements.Loop4MultiplicationTensorRankLowerBound (R := R) := by
  exact le_trans (by decide) (loop_multiplication_tensor_rank_lower_bound (R := R) 4)

theorem loop4_commutator_real_tensor_rank : Statements.Loop4CommutatorRealTensorRank := by
  unfold Statements.Loop4CommutatorRealTensorRank
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit two_ne_zero) 4]
  exact sedenion_commutator_real_tensor_rank

theorem loop4_commutator_field_tensor_rank (F : Type u) [Field F] : Statements.Loop4CommutatorFieldTensorRank F := by
  intro hchar
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 4]
  exact sedenion_commutator_field_tensor_rank F hchar

theorem loop4_commutator_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.Loop4CommutatorSquareRootFieldTensorRank F := by
  intro hchar hsq
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 4]
  exact sedenion_commutator_square_root_field_tensor_rank F hchar hsq

theorem loop4_commutator_ring_tensor_rank : Statements.Loop4CommutatorRingTensorRank (R := R) := by
  intro htwo
  rw [loop_commutator_tensor_rank_eq htwo 4]
  exact sedenion_commutator_ring_tensor_rank htwo

theorem loop4_commutator_tensor_rank_lower_bound (F : Type u) [Field F] : Statements.Loop4CommutatorTensorRankLowerBound F := by
  intro hchar
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 4]
  exact sedenion_commutator_tensor_rank_lower_bound F hchar

theorem loop4_commutator_real_operations : Statements.Loop4CommutatorRealOperations := by
  exact operations_at_most_mono _ _ _ (real_loop_commutator_operations.2.2 4 (by decide)) (by decide)

theorem loop4_associator_real_operations : Statements.Loop4AssociatorRealOperations := by
  exact operations_at_most_mono _ _ _ (real_loop_associator_operations.2 4 (by decide)) (by decide)

theorem loop4_squaring_ring_operations : Statements.Loop4SquaringRingOperations (R := R) := by
  intro htwo
  exact operations_at_most_mono _ _ _ (loop_squaring_operations htwo 4) (by decide)

theorem loop5_multiplication_ring_tensor_rank : Statements.Loop5MultiplicationRingTensorRank (R := R) := by
  intro htwo
  exact ((ring_loop_multiplication_tensor_rank htwo 5 (by decide)).1).trans (by decide)

theorem loop5_multiplication_field_tensor_rank (F : Type u) [Field F] : Statements.Loop5MultiplicationFieldTensorRank F := by
  intro hchar
  exact ((field_loop_multiplication_tensor_rank F hchar).1 5 (by decide)).trans (by decide)

theorem loop5_multiplication_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.Loop5MultiplicationSquareRootFieldTensorRank F := by
  intro hchar hsq
  exact ((field_loop_multiplication_tensor_rank F hchar).2 hsq 5 (by decide)).trans (by decide)

theorem loop5_multiplication_tensor_rank_lower_bound [Nontrivial R] : Statements.Loop5MultiplicationTensorRankLowerBound (R := R) := by
  exact le_trans (by decide) (loop_multiplication_tensor_rank_lower_bound (R := R) 5)

theorem loop5_commutator_real_tensor_rank : Statements.Loop5CommutatorRealTensorRank := by
  unfold Statements.Loop5CommutatorRealTensorRank
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit two_ne_zero) 5]
  exact trigintaduonion_commutator_real_tensor_rank

theorem loop5_commutator_field_tensor_rank (F : Type u) [Field F] : Statements.Loop5CommutatorFieldTensorRank F := by
  intro hchar
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 5]
  exact trigintaduonion_commutator_field_tensor_rank F hchar

theorem loop5_commutator_square_root_field_tensor_rank (F : Type u) [Field F] : Statements.Loop5CommutatorSquareRootFieldTensorRank F := by
  intro hchar hsq
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 5]
  exact trigintaduonion_commutator_square_root_field_tensor_rank F hchar hsq

theorem loop5_commutator_ring_tensor_rank : Statements.Loop5CommutatorRingTensorRank (R := R) := by
  intro htwo
  rw [loop_commutator_tensor_rank_eq htwo 5]
  exact trigintaduonion_commutator_ring_tensor_rank htwo

theorem loop5_commutator_tensor_rank_lower_bound (F : Type u) [Field F] : Statements.Loop5CommutatorTensorRankLowerBound F := by
  intro hchar
  rw [loop_commutator_tensor_rank_eq (Ne.isUnit (Ring.two_ne_zero hchar)) 5]
  exact trigintaduonion_commutator_tensor_rank_lower_bound F hchar

theorem loop5_commutator_real_operations : Statements.Loop5CommutatorRealOperations := by
  exact operations_at_most_mono _ _ _ (real_loop_commutator_operations.2.2 5 (by decide)) (by decide)

theorem loop5_associator_real_operations : Statements.Loop5AssociatorRealOperations := by
  exact operations_at_most_mono _ _ _ (real_loop_associator_operations.2 5 (by decide)) (by decide)

theorem loop5_squaring_ring_operations : Statements.Loop5SquaringRingOperations (R := R) := by
  intro htwo
  exact operations_at_most_mono _ _ _ (loop_squaring_operations htwo 5) (by decide)

end MachineProofs.CayleyDicksonOperations.Proofs
