module

public import specs.«2609.11588».RootProgram
public import proofs.«2609.11588».RootArithmetic

/-! Proofs of the complete root schedule specified in
`specs/2609.11588/RootProgram.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem root_call_placements : Statements.RootCallPlacements (R := R) (S := S) := by
  intro model μ π n child
  refine ⟨⟨Sum.inl_injective, by intros; simp⟩, ⟨?_, ?_⟩, ⟨?_, by intros; simp⟩, ⟨?_, ?_⟩⟩
  · intro a b h
    exact Sum.inl_injective (Sum.inr_injective h)
  · intros; simp [rootKernelInputs, rootPreparationFrame, rootKernelFrame]
  · intro a b h
    exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
  · intro a b h
    exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
  · intro j r
    cases j <;> simp [rootRecoveryInputs, rootResidualFrame, rootKernelFrame, rootRecoveryFrame]

theorem root_call_counts : Statements.RootCallCounts (R := R) (S := S) := by
  intro model μ π n child
  have hp := placed_program_call_counts (imaginaryInclusionProgram model n)
    (Sum.inl : (Bool × (Fin n → Bool)) → (Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child)
    (rootPreparationFrame model μ π n child)
    (Sum.inl : CallPool (imaginaryInclusionProgram model n) → RootPool model μ π n child)
  have hc := placed_program_call_counts child (rootKernelInputs model μ π n child)
    (rootKernelFrame model μ π n child) (fun c => (Sum.inr (.inl c) : RootPool model μ π n child))
  have hb := placed_program_call_counts (rootResidualProgram μ n)
    (Sum.inl : (Bool × (Fin n → Bool)) → (Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child)
    (rootResidualFrame model μ π n child) (fun c => (Sum.inr (.inr (.inl c)) : RootPool model μ π n child))
  have hr := placed_program_call_counts (rootRecoveryProgram model π n)
    (rootRecoveryInputs model μ π n child) (rootRecoveryFrame model μ π n child)
    (fun c => (Sum.inr (.inr (.inr c)) : RootPool model μ π n child))
  have hP := imaginary_inclusion_program_correct model n
  have hB := root_residual_program_correct μ n
  have hR := root_recovery_program_correct model π n
  exact ⟨⟨hp.1.trans hP.2.1, hp.2.trans hP.2.2.1⟩, hc,
    ⟨hb.1.trans hB.2.2.1, hb.2.trans hB.2.2.2.1⟩,
    ⟨hr.1.trans hR.2.1, hr.2.trans hR.2.2.1⟩⟩

theorem root_schedule_counts : Statements.RootScheduleCounts (R := R) (S := S) := by
  intro model μ π n child
  have h := root_call_counts model μ π n child
  constructor
  · simp only [rootSchedule, (schedule_append_counts _ _).1, h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1]
    ring
  · simp only [rootSchedule, (schedule_append_counts _ _).2, h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.2]
    omega

theorem root_program_storage : Statements.RootProgramStorage (R := R) (S := S) := by
  intro model μ π n child
  have h := assemble_program_counts (Fintype.equivFin (RootRegisters model μ π n child))
    (Fintype.equivFin (RootPool model μ π n child)) (rootConstants model μ π n child)
    (rootSchedule model μ π n child) (fun i => .inr (rootRecoveryFrame model μ π n child (.inl i)))
  have hp := (imaginary_inclusion_program_correct model n).2.2.2
  have hb := (root_residual_program_correct μ n).2.2.2.2
  have hr := (root_recovery_program_correct model π n).2.2.2
  have ho : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hd : Fintype.card (CoefficientIndex model n) = 2 ^ n * model.dimension := by simp [CoefficientIndex]
  have hd₂ : Fintype.card (Bool × CoefficientIndex model n) = 2 * (2 ^ n * model.dimension) := by simp [hd]
  refine h.2.2.trans ?_
  simp only [RootRegisters, RootPool, CallRegisters, CallPool, Fintype.card_sum,
    Fintype.card_option, Fintype.card_fin, ho, hd, hd₂]
  dsimp only [Program.auxiliaryStorage] at hp hb hr ⊢
  nlinarith

theorem root_schedule_correct : Statements.RootScheduleCorrect (R := R) (S := S) := by
  intro model μ π n child state i
  let c := rootConstants model μ π n child
  let sP := Schedule.execute c (rootPreparationCall model μ π n child) state
  let sC := Schedule.execute c (rootKernelCall model μ π n child) sP
  let sB := Schedule.execute c (rootResidualCall model μ π n child) sC
  have hs := root_call_placements model μ π n child
  have hprep (j : Bool × CoefficientIndex model n) :
      sP (.inr (rootPreparationFrame model μ π n child (.inl j))) =
        imaginaryInclusionMap model n (fun k => state (.inl (j.1, k))) j.2 := by
    have h := placed_program_call_correct (imaginaryInclusionProgram model n) Sum.inl
      (rootPreparationFrame model μ π n child) Sum.inl hs.1 c rfl state j
    exact h.trans (congrFun ((imaginary_inclusion_program_correct model n).1 (fun j => state (.inl j))) j)
  have hchild (j : CoefficientIndex model n) : sC (.inr (rootKernelFrame model μ π n child (.inl j))) =
      child.run (fun a => imaginaryInclusionMap model n (fun k => state (.inl (a.1, k))) a.2) j := by
    have h := placed_program_call_correct child (rootKernelInputs model μ π n child)
      (rootKernelFrame model μ π n child) (fun c => .inr (.inl c)) hs.2.1 c rfl sP j
    have he : (fun a => sP (rootKernelInputs model μ π n child a)) =
        (fun a => imaginaryInclusionMap model n (fun k => state (.inl (a.1, k))) a.2) := by
      funext a
      exact hprep a
    exact h.trans (congrArg (fun input => child.run input j) he)
  have hresidual (j : Fin n → Bool) : sB (.inr (rootResidualFrame model μ π n child (.inl j))) =
      (rootResidualProgram μ n).run (fun k => state (.inl k)) j := by
    have h := placed_program_call_correct (rootResidualProgram μ n) Sum.inl
      (rootResidualFrame model μ π n child) (fun c => .inr (.inr (.inl c))) hs.2.2.1 c rfl sC j
    have he : (fun k => sC (.inl k)) = (fun k => state (.inl k)) := by
      funext k
      dsimp [sC, sP]
      rw [execute_input, execute_input]
    exact h.trans (congrArg (fun input => (rootResidualProgram μ n).run input j) he)
  have hkept (j : CoefficientIndex model n) : sB (.inr (rootKernelFrame model μ π n child (.inl j))) =
      child.run (fun a => imaginaryInclusionMap model n (fun k => state (.inl (a.1, k))) a.2) j := by
    have h := placed_program_call_outside (rootResidualProgram μ n)
      (Sum.inl : (Bool × (Fin n → Bool)) → (Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child)
      (rootResidualFrame model μ π n child) (fun c => (Sum.inr (.inr (.inl c)) : RootPool model μ π n child)) c sC
      (.inr (rootKernelFrame model μ π n child (.inl j))) (by intros; simp [rootKernelFrame, rootResidualFrame])
    exact h.trans (hchild j)
  have hdata : (fun j => sB (rootRecoveryInputs model μ π n child j)) =
      rootData model μ n child (fun k => state (.inl k)) := by
    funext j
    cases j with
    | inl j => exact hresidual j
    | inr j => exact hkept j
  have h := placed_program_call_correct (rootRecoveryProgram model π n)
    (rootRecoveryInputs model μ π n child) (rootRecoveryFrame model μ π n child)
    (fun c => .inr (.inr (.inr c))) hs.2.2.2 c rfl sB i
  rw [hdata] at h
  simpa only [rootSchedule, rootRecoveryCall, rootResult, execute_append, sB, sC, sP, c] using h

theorem root_program_correct : Statements.RootProgramCorrect (R := R) (S := S) := by
  intro model μ π n child
  have h := assemble_program_correct (Fintype.equivFin (RootRegisters model μ π n child))
    (Fintype.equivFin (RootPool model μ π n child)) (rootConstants model μ π n child)
    (rootSchedule model μ π n child) (fun i => .inr (rootRecoveryFrame model μ π n child (.inl i)))
  have hc := assemble_program_counts (Fintype.equivFin (RootRegisters model μ π n child))
    (Fintype.equivFin (RootPool model μ π n child)) (rootConstants model μ π n child)
    (rootSchedule model μ π n child) (fun i => .inr (rootRecoveryFrame model μ π n child (.inl i)))
  refine ⟨?_, hc.1.trans (root_schedule_counts model μ π n child).1,
    hc.2.1.trans (root_schedule_counts model μ π n child).2⟩
  intro input
  funext i
  exact (congrFun (h input) i).trans (root_schedule_correct model μ π n child _ i)

theorem root_program_separated : Statements.RootProgramSeparated (R := R) (S := S) := by
  intro model μ π n child hchild
  let c := rootConstants model μ π n child
  let P := rootPreparationCall model μ π n child
  let C := rootKernelCall model μ π n child
  let B := rootResidualCall model μ π n child
  let Rec := rootRecoveryCall model μ π n child
  let states (x y : Coordinates R n) : ((Bool × (Fin n → Bool)) ⊕ RootRegisters model μ π n child) → R :=
    Sum.elim (fun j => if j.1 then y j.2 else x j.2) (fun _ => 0)
  have hs := root_call_placements model μ π n child
  have hc := root_call_counts model μ π n child
  have hP : Schedule.SeparatedFrom c P states := separated_from_no_products c P states hc.1.2
  have hC : Schedule.SeparatedFrom c C (fun x y => Schedule.execute c P (states x y)) := by
    apply placed_program_call_separated_from child (rootKernelInputs model μ π n child)
      (rootKernelFrame model μ π n child) (fun c => .inr (.inl c)) hchild hs.2.1 c rfl
      (imaginaryInclusionMap model n) (imaginaryInclusionMap model n)
      (fun x y => Schedule.execute c P (states x y))
    intro x y j
    have hprep (side : Bool) : Schedule.execute c P (states x y)
        (rootKernelInputs model μ π n child (side, j)) =
          imaginaryInclusionMap model n (if side then y else x) j := by
      have h := placed_program_call_correct (imaginaryInclusionProgram model n) Sum.inl
        (rootPreparationFrame model μ π n child) Sum.inl hs.1 c rfl (states x y) (side, j)
      have hv := congrFun ((imaginary_inclusion_program_correct model n).1
        (fun k => states x y (.inl k))) (side, j)
      cases side <;> exact h.trans hv
    exact ⟨hprep false, hprep true⟩
  have hPC := separated_from_append c P C states hP hC
  have hB : Schedule.SeparatedFrom c B (fun x y => Schedule.execute c (P ++ C) (states x y)) := by
    apply placed_program_call_separated_from (rootResidualProgram μ n) Sum.inl
      (rootResidualFrame model μ π n child) (fun c => .inr (.inr (.inl c)))
      (root_residual_program_correct μ n).2.1 hs.2.2.1 c rfl
      (LinearMap.id : Coordinates R n →ₗ[R] Coordinates R n) LinearMap.id
      (fun x y => Schedule.execute c (P ++ C) (states x y))
    intro x y j
    exact ⟨execute_input c _ _ _, execute_input c _ _ _⟩
  have hPCB := separated_from_append c (P ++ C) B states hPC hB
  have hRec : Schedule.SeparatedFrom c Rec (fun x y => Schedule.execute c (P ++ C ++ B) (states x y)) :=
    separated_from_no_products c Rec _ hc.2.2.2.2
  have hall := separated_from_append c (P ++ C ++ B) Rec states hPCB hRec
  have hraw : Schedule.SeparatedProducts c (rootSchedule model μ π n child) :=
    (separated_from_zero c _).2 hall
  exact assemble_program_separated (Fintype.equivFin (RootRegisters model μ π n child))
    (Fintype.equivFin (RootPool model μ π n child)) c (rootSchedule model μ π n child)
    (fun i => .inr (rootRecoveryFrame model μ π n child (.inl i))) hraw

theorem multiplication_program_correct : Statements.MultiplicationProgramCorrect (R := R) (S := S) := by
  intro model μ half ρ ρinv π hh hparam hπ n input
  let x : Coordinates R n := fun i => input (false, i)
  let y : Coordinates R n := fun i => input (true, i)
  let child := kernelProgram model μ (algebraMap R S half) ρ ρinv n
  have hk := kernel_program_correct model μ (algebraMap R S half) ρ ρinv n
    (fun j => imaginaryInclusionMap model n (fun i => input (j.1, i)) j.2)
  change decodeArray model (child.run (fun j => imaginaryInclusionMap model n (fun i => input (j.1, i)) j.2)) =
    recursiveAlternating (fun k => algebraMap R S (μ k)) (algebraMap R S half) ρ ρinv n
      (decodeArray model (imaginaryInclusionMap model n x)) (decodeArray model (imaginaryInclusionMap model n y)) at hk
  rw [imaginary_inclusion_decode, imaginary_inclusion_decode] at hk
  rw [recursive_alternating_correct _ _ ρ ρinv hparam n _ _
    (imaginary_part_is_imaginary n _) (imaginary_part_is_imaginary n _)] at hk
  rw [← map_imaginary_part, ← map_imaginary_part, ← map_alternating] at hk
  have hproject := (congrArg (projectCoefficients π n) hk).trans
    (project_map π hπ n (alternating μ half n (imaginaryPart x) (imaginaryPart y)))
  change (rootProgram model μ π n child).run input = _
  rw [(root_program_correct model μ π n child).1 input]
  funext i
  change (rootRecoveryProgram model π n).run (rootData model μ n child input) i = _
  rw [congrFun ((root_recovery_program_correct model π n).1 (rootData model μ n child input)) i]
  change (rootResidualProgram μ n).run input i +
    projectCoefficients π n (decodeArray model (child.run
      (fun j => imaginaryInclusionMap model n (fun k => input (j.1, k)) j.2))) i = _
  rw [hproject, (root_residual_program_correct μ n).1 input]
  have hm := scalar_imaginary_product μ half hh n (realPart x) (realPart y) (imaginaryPart x) (imaginaryPart y)
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)
  rw [← scalar_imaginary_split n x, ← scalar_imaginary_split n y] at hm
  exact (congrFun hm i).symm

theorem multiplication_program_resources : Statements.MultiplicationProgramResources (R := R) (S := S) := by
  intro model μ half ρ ρinv π n hn
  let child := kernelProgram model μ half ρ ρinv n
  have hk := kernel_program_resources model μ half ρ ρinv n
  change child.cost ≤ kernelTimeConstant model * n * 2 ^ n ∧
    child.auxiliaryStorage ≤ kernelStorageConstant model * 2 ^ n at hk
  have ht := (root_program_correct model μ π n child).2.1
  have hs := root_program_storage model μ π n child
  have hp : 0 < 2 ^ n := pow_pos (by decide) n
  have hN : 2 ^ n ≤ n * 2 ^ n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ n) hn
  refine ⟨root_program_separated model μ π n child (kernel_program_separated model μ half ρ ρinv n), ?_, ?_⟩
  · change (rootProgram model μ π n child).cost ≤ _
    rw [ht]
    calc
      _ ≤ kernelTimeConstant model * n * 2 ^ n + (14 + 6 * model.dimension) * 2 ^ n := by omega
      _ ≤ kernelTimeConstant model * n * 2 ^ n + (14 + 6 * model.dimension) * (n * 2 ^ n) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hN) _
      _ = (kernelTimeConstant model + 14 + 6 * model.dimension) * n * 2 ^ n := by ring
  · change (rootProgram model μ π n child).auxiliaryStorage ≤ _
    rw [hs]
    calc
      _ ≤ kernelStorageConstant model * 2 ^ n + (19 + 11 * model.dimension) * 2 ^ n + 8 := by omega
      _ ≤ kernelStorageConstant model * 2 ^ n + (19 + 11 * model.dimension) * 2 ^ n + 8 * 2 ^ n := by omega
      _ = (kernelStorageConstant model + 27 + 11 * model.dimension) * 2 ^ n := by ring

end MachineProofs.CayleyDickson.Proofs
