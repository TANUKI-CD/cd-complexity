module

public import specs.LoopAlgebras.AlgorithmResources
public import proofs.LoopAlgebras.UniformSchedules
public import proofs.LoopAlgebras.Schedule
public import proofs.LoopAlgebras.XorFine
public import proofs.LoopAlgebras.XorSchedule
public import proofs.LoopAlgebras.CentralAlgorithm
public import proofs.LoopAlgebras.HadamardSchedule
public import proofs.Arithmetic.Counts
public import proofs.Arithmetic.LinearCounts
public import proofs.Arithmetic.Tabulation
public import proofs.Arithmetic.Frames
public import proofs.Arithmetic.Ports
public import proofs.Arithmetic.Calls
public import proofs.Arithmetic.Schedules
public import proofs.Arithmetic.RowPrograms
public import proofs.Arithmetic.Separation
public import proofs.Arithmetic.RowSeparation
public import proofs.«2609.11588».Bilinear
public import proofs.LoopAlgebras.Hadamard

/-! Proofs of the operation-type, product-count and main-algorithm
statements specified in `specs/LoopAlgebras/AlgorithmResources.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.LoopAlgebras.Proofs

open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

omit [CommRing R] in
theorem loop_phase_type_counts : Statements.LoopPhaseTypeCounts (R := R) := by
  intro n p
  have hpv := (placed_array_counts
    (Sum.inl : (Bool × SignedIndex n) → (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)
    (fun j : Bool × Bool × Index n => loopPrepared n p.workspace j.1 j.2.1 j.2.2)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j => if j.2.1 then
      (InputOperation.subtract (j.1, false, j.2.2) (j.1, true, j.2.2) :
        InputOperation (Bool × SignedIndex n) (LoopPool p))
      else .add (j.1, false, j.2.2) (j.1, true, j.2.2))).2
  have hpl := placed_array_linear_counts
    (Sum.inl : (Bool × SignedIndex n) → (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)
    (fun j : Bool × Bool × Index n => loopPrepared n p.workspace j.1 j.2.1 j.2.2)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j => if j.2.1 then
      (InputOperation.subtract (j.1, false, j.2.2) (j.1, true, j.2.2) :
        InputOperation (Bool × SignedIndex n) (LoopPool p))
      else .add (j.1, false, j.2.2) (j.1, true, j.2.2))
  have hxv := (placed_schedule_counts
    (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 false j.2) :
      (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopXorRegister n p.workspace) (fun _ : Fin 1 => (Sum.inl true : LoopPool p)) (xorSchedule n)).2
  have hxl := schedule_placed_linear_counts
    (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 false j.2) :
      (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopXorRegister n p.workspace) (fun _ : Fin 1 => (Sum.inl true : LoopPool p)) (xorSchedule n)
  have hcv := (placed_array_counts (loopRecombineInputs n p.workspace) (loopCombined n p.workspace)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j : SignedIndex n => if j.1 then
      (InputOperation.subtract (false, j.2) (true, j.2) : InputOperation (Bool × Index n) (LoopPool p))
      else .add (false, j.2) (true, j.2))).2
  have hcl := placed_array_linear_counts (loopRecombineInputs n p.workspace) (loopCombined n p.workspace)
    (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j : SignedIndex n => if j.1 then
      (InputOperation.subtract (false, j.2) (true, j.2) : InputOperation (Bool × Index n) (LoopPool p))
      else .add (false, j.2) (true, j.2))
  have hsv := (placed_array_counts
    (fun j => (Sum.inr (loopCombined n p.workspace j) : (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopOutput n p.workspace) (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j => (InputOperation.scale (.inl false) j : InputOperation (SignedIndex n) (LoopPool p)))).2
  have hsl := placed_array_linear_counts
    (fun j => (Sum.inr (loopCombined n p.workspace j) : (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopOutput n p.workspace) (id : LoopPool p → LoopPool p) Finset.univ.toList
    (fun j => (InputOperation.scale (.inl false) j : InputOperation (SignedIndex n) (LoopPool p)))
  have hxs := xor_schedule_linear_counts n
  have hxc := (xor_schedule_counts n).2
  simp only [apply_ite] at hpv hpl hcv hcl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [loopPrepare, InputOperation.variableProducts] using hpv
  · simpa [loopPrepare, InputOperation.additions, index_cardinality, ← Nat.mul_assoc] using hpl.1
  · simpa [loopPrepare, InputOperation.fixedScalarProducts] using hpl.2
  · exact hxv.trans hxc
  · exact hxl.1.trans hxs.1
  · exact hxl.2.trans hxs.2
  · simpa [loopCombine, InputOperation.variableProducts] using hcv
  · simpa [loopCombine, InputOperation.additions, index_cardinality] using hcl.1
  · simpa [loopCombine, InputOperation.fixedScalarProducts] using hcl.2
  · simpa [loopScale, InputOperation.variableProducts] using hsv
  · simpa [loopScale, InputOperation.additions] using hsl.1
  · simpa [loopScale, InputOperation.fixedScalarProducts, index_cardinality] using hsl.2

theorem loop_program_type_counts : Statements.LoopProgramTypeCounts (R := R) := by
  intro half n p
  have hc := assemble_program_counts (Fintype.equivFin (LoopRegisters n p.workspace))
    (Fintype.equivFin (LoopPool p)) (loopConstants half n p) (loopSchedule n p)
    (fun i => .inr (loopOutput n p.workspace i))
  have hl := assemble_program_linear_counts (Fintype.equivFin (LoopRegisters n p.workspace))
    (Fintype.equivFin (LoopPool p)) (loopConstants half n p) (loopSchedule n p)
    (fun i => .inr (loopOutput n p.workspace i))
  have ht := loop_phase_type_counts n p
  have hdv := (placed_schedule_counts
    (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 true j.2) :
      (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopCDRegister n p.workspace) (Sum.inr : Option (Fin p.constantCount) → LoopPool p)
    p.callSchedule).2.trans (program_call_counts p).2
  have hdl := schedule_placed_linear_counts
    (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 true j.2) :
      (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace))
    (loopCDRegister n p.workspace) (Sum.inr : Option (Fin p.constantCount) → LoopPool p)
    p.callSchedule
  have hcl := program_call_linear_counts p
  have hdv' : Schedule.variableProducts (loopCDCall n p) = p.variableProducts := hdv
  have hda : Schedule.additions (loopCDCall n p) = p.additions := hdl.1.trans hcl.1
  have hdf : Schedule.fixedScalarProducts (loopCDCall n p) = p.fixedScalarProducts := hdl.2.trans hcl.2
  have hv : Schedule.variableProducts (loopSchedule n p) = p.variableProducts + 2 ^ n := by
    simp only [loopSchedule, (schedule_append_counts _ _).2, hdv', ht.1, ht.2.2.2.1,
      ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1]
    ring
  have ha : Schedule.additions (loopSchedule n p) = p.additions + 3 * n * 2 ^ n + 6 * 2 ^ n := by
    simp only [loopSchedule, (schedule_linear_counts_append _ _).1, hda, ht.2.1, ht.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.1]
    ring
  have hf : Schedule.fixedScalarProducts (loopSchedule n p) = p.fixedScalarProducts + 3 * 2 ^ n := by
    simp only [loopSchedule, (schedule_linear_counts_append _ _).2, hdf, ht.2.2.1,
      ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2.2]
    ring
  exact ⟨hc.2.1.trans hv, hl.1.trans ha, hl.2.trans hf⟩

theorem xor_schedule_separated_from : Statements.XorScheduleSeparatedFrom (R := R) := by
  intro n c α states A B hstates
  -- the products of the transform and save phases vanish
  have hT : ∀ inputs, Schedule.variableProducts (xorTransform n inputs) = 0 := by
    intro inputs
    exact (placed_schedule_counts inputs (xorTransformRegister n) Fin.elim0 (hadSchedule n)).2.trans
      (had_schedule_counts n).2
  have hS : ∀ side, Schedule.variableProducts (xorSave n side) = 0 := fun side => (xor_array_counts n side).2.1
  have hN : Schedule.variableProducts (xorNormalize n) = 0 := (xor_array_counts n false).2.2.2.2.2
  let pre := xorTransform n (fun i => .inl (false, i)) ++ xorSave n false ++
    xorTransform n (fun i => .inl (true, i)) ++ xorSave n true
  have hpre : Schedule.variableProducts pre = 0 := by
    simp only [pre, (schedule_append_counts _ _).2, hT, hS]
  -- values of the saved transforms after the first four phases
  have hsaved : ∀ (x y : α → R) (i : Index n),
      Schedule.execute (fun _ : Fin 1 => c) pre (states x y) (.inr (xorSaved n false i)) =
        hadamard n (A x) i ∧
      Schedule.execute (fun _ : Fin 1 => c) pre (states x y) (.inr (xorSaved n true i)) =
        hadamard n (B y) i := by
    intro x y i
    have hA : (fun j => states x y (.inl (false, j))) = A x := funext fun j => (hstates x y j).1
    have hB : (fun j => states x y (.inl (true, j))) = B y := funext fun j => (hstates x y j).2
    simp only [pre, execute_append]
    constructor
    · rw [show xorSaved n false i = xorSaved n (!true) i from rfl, xor_save_preserves_other,
        xor_transform_preserves_saved, Bool.not_true, xor_save_correct,
        xor_transform_correct n _ (xor_input_placement n false), hA]
    · rw [xor_save_correct, xor_transform_correct n _ (xor_input_placement n true)]
      simp only [execute_input]
      rw [hB]
  -- the multiplication phase reads exactly these saved values
  have hmul : Schedule.SeparatedFrom (fun _ : Fin 1 => c) (xorMultiply n)
      (fun x y => Schedule.execute (fun _ : Fin 1 => c) pre (states x y)) := by
    intro k d a b hk
    simp only [xorMultiply, placedArray, tabulateSchedule, List.map_map, List.getElem?_map,
      Option.map_eq_some_iff] at hk
    obtain ⟨key, hkey, hins⟩ := hk
    simp only [Function.comp_apply, InputOperation.emit, Instruction.place, placeAddresses,
      Instruction.multiply.injEq] at hins
    obtain ⟨-, rfl, rfl⟩ := hins
    have hlen : k < (Finset.univ : Finset (Index n)).toList.length := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hkey
      cases hkey
    have hout : ∀ (x y : α → R) (r : (Bool × Index n) ⊕ XorRegisters n),
        (∀ s, r ≠ .inr (xorProducts n s)) →
        Schedule.execute (fun _ : Fin 1 => c) ((xorMultiply n).take k)
          (Schedule.execute (fun _ : Fin 1 => c) pre (states x y)) r =
        Schedule.execute (fun _ : Fin 1 => c) pre (states x y) r := by
      intro x y r hr
      simp only [xorMultiply, placedArray, ← List.map_take]
      exact placed_execution_outside _ (xorProducts n) _ _ _ _ r hr
    let LA : (α → R) →ₗ[R] R :=
      { toFun := fun x => hadamard n (A x) key
        map_add' := by intro x x'; simp [map_add, hadamard_add]
        map_smul' := by intro r x; simp [map_smul, hadamard_smul] }
    let LB : (α → R) →ₗ[R] R :=
      { toFun := fun y => hadamard n (B y) key
        map_add' := by intro y y'; simp [map_add, hadamard_add]
        map_smul' := by intro r y; simp [map_smul, hadamard_smul] }
    refine ⟨LA, LB, fun x y => ⟨?_, ?_⟩⟩
    · rw [hout x y _ (fun s h => by cases h)]
      exact (hsaved x y key).1
    · rw [hout x y _ (fun s h => by cases h)]
      exact (hsaved x y key).2
  have hfull : xorSchedule n = (pre ++ xorMultiply n) ++ xorTransform n (fun i => .inr (xorProducts n i)) ++
      xorNormalize n := by
    simp [xorSchedule, pre, List.append_assoc]
  rw [hfull]
  refine separated_from_append _ _ _ _ (separated_from_append _ _ _ _
    (separated_from_append _ _ _ _ (separated_from_no_products _ _ _ hpre) hmul)
    (separated_from_no_products _ _ _ (hT _))) (separated_from_no_products _ _ _ hN)

theorem loop_program_separated : Statements.LoopProgramSeparated (R := R) := by
  intro half n p hp
  apply assemble_program_separated
  rw [separated_from_zero]
  set S0 : (SignedIndex n → R) → (SignedIndex n → R) →
      ((Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace) → R :=
    fun x y => Sum.elim (fun j => if j.1 then y j.2 else x j.2) (fun _ => 0) with hS0
  -- the prepared sum and difference arrays are linear in `x` and in `y`
  let Q : (SignedIndex n → R) →ₗ[R] (Index n → R) :=
    { toFun := fun x j => x (false, j) + x (true, j)
      map_add' := by intro x x'; funext j; simp; ring
      map_smul' := by intro r x; funext j; simp; ring }
  let D : (SignedIndex n → R) →ₗ[R] (Index n → R) :=
    { toFun := fun x j => x (false, j) - x (true, j)
      map_add' := by intro x x'; funext j; simp; ring
      map_smul' := by intro r x; funext j; simp; ring }
  have hprep : ∀ x y (side diff : Bool) (j : Index n),
      Schedule.execute (loopConstants half n p) (loopPrepare n p) (S0 x y)
        (.inr (loopPrepared n p.workspace side diff j)) =
      (if diff then (if side then D y j else D x j) else (if side then Q y j else Q x j)) := by
    intro x y side diff j
    rw [loop_preparation_correct]
    cases side <;> cases diff <;> simp [S0, Q, D]
  have hprods_prep : Schedule.variableProducts (loopPrepare n p) = 0 :=
    (loop_phase_type_counts n p).1
  have hprods_comb : Schedule.variableProducts (loopCombine n p) = 0 :=
    (loop_phase_type_counts n p).2.2.2.2.2.2.1
  have hprods_scale : Schedule.variableProducts (loopScale n p) = 0 :=
    (loop_phase_type_counts n p).2.2.2.2.2.2.2.2.2.1
  -- the transform step
  have hxor : Schedule.SeparatedFrom (loopConstants half n p) (loopXorCall n p)
      (fun x y => Schedule.execute (loopConstants half n p) (loopPrepare n p) (S0 x y)) := by
    have hs : SafePlacement
        (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 false j.2) :
          (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)) (loopXorRegister n p.workspace) := by
      refine ⟨?_, ?_⟩
      · intro a b h
        exact Sum.inl_injective (Sum.inr_injective h)
      · intro a b h
        cases Sum.inr_injective h
    apply placed_separated_from _ _ _ hs
    exact xor_schedule_separated_from n (half ^ n) (SignedIndex n) _ Q Q (fun x y j => by
      constructor
      · simpa [placeAddresses] using hprep x y false false j
      · simpa [placeAddresses] using hprep x y true false j)
  -- the call of the scalar schedule
  have hcd : Schedule.SeparatedFrom (loopConstants half n p) (loopCDCall n p)
      (fun x y => Schedule.execute (loopConstants half n p) (loopXorCall n p)
        (Schedule.execute (loopConstants half n p) (loopPrepare n p) (S0 x y))) := by
    have hs : SafePlacement
        (fun j : Bool × Index n => (Sum.inr (loopPrepared n p.workspace j.1 true j.2) :
          (Bool × SignedIndex n) ⊕ LoopRegisters n p.workspace)) (loopCDRegister n p.workspace) := by
      refine ⟨?_, ?_⟩
      · intro a b h
        exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))
      · intro a b h
        cases Sum.inr_injective h
    apply placed_program_call_separated_from p _ _ _ hp hs
      (loopConstants half n p) rfl D D
    intro x y j
    constructor
    · rw [loop_xor_preserves_prepared]; simpa using hprep x y false true j
    · rw [loop_xor_preserves_prepared]; simpa using hprep x y true true j
  simp only [loopSchedule]
  refine separated_from_append _ _ _ _ (separated_from_append _ _ _ _
    (separated_from_append _ _ _ _ (separated_from_append _ _ _ _
      (separated_from_no_products _ _ _ hprods_prep) hxor) (by simpa only [execute_append] using hcd))
    (separated_from_no_products _ _ _ hprods_comb)) (separated_from_no_products _ _ _ hprods_scale)

theorem central_program_products : Statements.CentralProgramProducts (R := R) := by
  intro half n m p q
  have h1 := (loop_program_type_counts half (n + m) (centralSignedProgram n m p q)).1
  have h2 := (select_program_counts (rowProgram p q) (centralIndex n m) (centralIndex n m).symm).2.1
  have h3 := row_program_products p q
  simp only [centralProgram, centralSignedProgram] at *
  rw [h1, h2, h3, pow_add]
  ring

theorem central_program_separated : Statements.CentralProgramSeparated (R := R) := by
  intro half n m p q hp hq hqc
  obtain ⟨g, hg⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : R)) m
  have hqg : q.Computes (fun input => g (fun i => input (false, i)) (fun i => input (true, i))) := by
    simpa only [hg] using hqc
  apply loop_program_separated
  exact select_program_separated (rowProgram p q) (row_program_separated p q g hp hq hqg)
    (centralIndex n m) (centralIndex n m).symm

theorem loop_algorithm_quasilinear : Statements.LoopAlgorithmQuasilinear (R := R) := by
  intro htwo
  obtain ⟨Ct, Cs, hu⟩ := uniform_scalar_schedules.{u}
  refine ⟨Ct + 13, Cs + 18, fun half hh n hn => ?_⟩
  obtain ⟨model, data, -, -, -, -, -, -, -, hsched, hcost, hstore⟩ := hu R htwo n hn
  set P := scalarProgram (CayleyDickson.packedOneMultiplicationProgram model data n)
  obtain ⟨hPc, hPcontract, hPv⟩ := hsched
  have hloop := loop_program_correct half hh n P hPc
  have htc := loop_program_type_counts half n P
  have hNle : 2 ^ n ≤ n * 2 ^ n := by simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ n) hn
  refine ⟨P, ⟨hPc, hPcontract, hPv⟩, hloop.1, ?_, ?_, loop_program_separated half n P hPcontract.2.1, ?_⟩
  · rw [hloop.2.1]
    nlinarith
  · calc (loopProgram half n P).auxiliaryStorage ≤ P.auxiliaryStorage + 18 * 2 ^ n := hloop.2.2
      _ ≤ (Cs + 18) * 2 ^ n := by nlinarith
  · rw [htc.1]
    push_cast
    rw [hPv]
    ring

theorem central_algorithm_quasilinear : Statements.CentralAlgorithmQuasilinear (R := R) := by
  intro htwo
  obtain ⟨Ct, Cs, hu⟩ := uniform_scalar_schedules.{u}
  refine ⟨Ct * Ct + Ct + 16, 2 * Cs + 23, fun half hh n m hn hm => ?_⟩
  obtain ⟨mn, dn, -, -, -, -, -, -, -, hsn, hcn, hstn⟩ := hu R htwo n hn
  obtain ⟨mm, dm, -, -, -, -, -, -, -, hsm, hcm, hstm⟩ := hu R htwo m hm
  set P := scalarProgram (CayleyDickson.packedOneMultiplicationProgram mn dn n)
  set Q := scalarProgram (CayleyDickson.packedOneMultiplicationProgram mm dm m)
  obtain ⟨hPc, hPcontract, hPv⟩ := hsn
  obtain ⟨hQc, hQcontract, hQv⟩ := hsm
  have hcentral := central_program_correct half hh n m P Q hPcontract.2.1 hPc hQc
  have hprod := central_program_products half n m P Q
  have hsep := central_program_separated half n m P Q hPcontract.2.1 hQcontract.2.1 hQc
  refine ⟨P, Q, ⟨hPc, hPcontract, hPv⟩, ⟨hQc, hQcontract, hQv⟩, hcentral.1, ?_, ?_, hsep, ?_⟩
  · rw [hcentral.2.1]
    have hpart := program_cost_parts P
    have hlin : P.additions + P.fixedScalarProducts ≤ Ct * n * 2 ^ n := by omega
    have hvar : P.variableProducts ≤ Ct * n * 2 ^ n := by omega
    have hn2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hm2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h1 : 2 ^ m * (P.additions + P.fixedScalarProducts) ≤ Ct * n * m * (2 ^ n * 2 ^ m) := by
      calc 2 ^ m * (P.additions + P.fixedScalarProducts) ≤ 2 ^ m * (Ct * n * 2 ^ n) :=
            Nat.mul_le_mul_left _ hlin
        _ = Ct * n * 1 * (2 ^ n * 2 ^ m) := by ring
        _ ≤ Ct * n * m * (2 ^ n * 2 ^ m) := by gcongr
    have h2 : P.variableProducts * Q.cost ≤ Ct * Ct * n * m * (2 ^ n * 2 ^ m) := by
      calc P.variableProducts * Q.cost ≤ (Ct * n * 2 ^ n) * (Ct * m * 2 ^ m) :=
            Nat.mul_le_mul hvar hcm
        _ = Ct * Ct * n * m * (2 ^ n * 2 ^ m) := by ring
    have hnm : 3 * (n + m) + 10 ≤ 16 * n * m := by
      have e1 := Nat.mul_le_mul_right m hn
      have e2 := Nat.mul_le_mul_left n hm
      simp only [one_mul, mul_one] at e1 e2
      nlinarith
    have h3 : 3 * (n + m) * (2 ^ n * 2 ^ m) + 10 * (2 ^ n * 2 ^ m) ≤ 16 * n * m * (2 ^ n * 2 ^ m) := by
      calc 3 * (n + m) * (2 ^ n * 2 ^ m) + 10 * (2 ^ n * 2 ^ m) = (3 * (n + m) + 10) * (2 ^ n * 2 ^ m) := by
            ring
        _ ≤ 16 * n * m * (2 ^ n * 2 ^ m) := Nat.mul_le_mul_right _ hnm
    calc 2 ^ m * (P.additions + P.fixedScalarProducts) + P.variableProducts * Q.cost +
          3 * (n + m) * (2 ^ n * 2 ^ m) + 10 * (2 ^ n * 2 ^ m)
        ≤ Ct * n * m * (2 ^ n * 2 ^ m) + Ct * Ct * n * m * (2 ^ n * 2 ^ m) +
          16 * n * m * (2 ^ n * 2 ^ m) := by omega
      _ = (Ct * Ct + Ct + 16) * n * m * (2 ^ n * 2 ^ m) := by ring
  · have a1 : P.auxiliaryStorage * 2 ^ m ≤ Cs * (2 ^ n * 2 ^ m) := by
      calc P.auxiliaryStorage * 2 ^ m ≤ (Cs * 2 ^ n) * 2 ^ m := Nat.mul_le_mul_right _ hstn
        _ = Cs * (2 ^ n * 2 ^ m) := by ring
    have hD1 : 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.le_mul_of_pos_left (2 ^ m) (by positivity)
    have a2 : Q.auxiliaryStorage ≤ Cs * (2 ^ n * 2 ^ m) := hstm.trans (Nat.mul_le_mul_left _ hD1)
    have hD2 : 1 ≤ 2 ^ n * 2 ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc (centralProgram half n m P Q).auxiliaryStorage ≤
        P.auxiliaryStorage * 2 ^ m + 20 * (2 ^ n * 2 ^ m) + 2 ^ m + Q.auxiliaryStorage + 2 := hcentral.2.2
      _ ≤ Cs * (2 ^ n * 2 ^ m) + 20 * (2 ^ n * 2 ^ m) + (2 ^ n * 2 ^ m) + Cs * (2 ^ n * 2 ^ m) +
          2 * (2 ^ n * 2 ^ m) := by omega
      _ = (2 * Cs + 23) * (2 ^ n * 2 ^ m) := by ring
  · rw [hprod]
    push_cast
    rw [hPv, hQv]

end MachineProofs.LoopAlgebras.Proofs
