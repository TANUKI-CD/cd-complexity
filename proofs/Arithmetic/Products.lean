module

public import specs.Arithmetic.Products
public import proofs.Arithmetic.SparseMatrices
public import proofs.Arithmetic.Calls

/-! Proofs of selected cross-products with counted reconstruction,
specified in `specs/Arithmetic/Products.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t
variable {R : Type u} {ι : Type v} {ο : Type w} {κ : Type z} {ε : Type t}

theorem product_terms_correct [CommRing R] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] :
    Statements.ProductTermsCorrect (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p left right state k
  have hs : SafePlacement (productInputs p left right) (Sum.inl : κ → ProductRegisters p) := by
    refine ⟨Sum.inl_injective, ?_⟩
    intro a b
    simp [productInputs]
  have h := placed_array_execution _ _ (id : Option (Fin p.constantCount) → _) hs p.callConstants
    Finset.univ.toList
    (fun k => (InputOperation.multiply (false, k) (true, k) : InputOperation (Bool × κ) (Option (Fin p.constantCount)))) state k
  simpa [productTerms, InputOperation.eval, productInputs] using h

theorem product_terms_counts [Fintype κ] :
    Statements.ProductTermsCounts (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p left right
  have h := placed_array_counts (productInputs p left right) (Sum.inl : κ → ProductRegisters p)
    (id : Option (Fin p.constantCount) → _) Finset.univ.toList
    (fun k => (InputOperation.multiply (false, k) (true, k) : InputOperation (Bool × κ) (Option (Fin p.constantCount))))
  constructor
  · simpa [productTerms, InputOperation.cost] using h.1
  · simpa [productTerms, InputOperation.variableProducts] using h.2

theorem product_reconstruction_correct [CommRing R] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] :
    Statements.ProductReconstructionCorrect (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p state o
  have hs : SafePlacement
      (fun k : κ => (Sum.inr (Sum.inl k) : (Bool × ι) ⊕ ProductRegisters p))
      (Sum.inr : (ο ⊕ Fin p.workspace) → ProductRegisters p) := by
    refine ⟨Sum.inr_injective, ?_⟩
    intro a b h
    cases Sum.inr_injective h
  have h := congrFun (placed_execution _ _ id hs p.callConstants p.callSchedule state) (.inr (.inl o))
  rw [Function.comp_id] at h
  exact h.trans (program_call_correct p _ o)

theorem product_reconstruction_counts [Fintype ο] :
    Statements.ProductReconstructionCounts (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p
  have h := placed_schedule_counts
    (fun k : κ => (Sum.inr (Sum.inl k) : (Bool × ι) ⊕ ProductRegisters p))
    (Sum.inr : (ο ⊕ Fin p.workspace) → ProductRegisters p)
    (id : Option (Fin p.constantCount) → _) p.callSchedule
  exact ⟨h.1.trans (program_call_counts p).1, h.2.trans (program_call_counts p).2⟩

theorem product_schedule_correct [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] :
    Statements.ProductScheduleCorrect (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p left right state o
  dsimp only [productSchedule]
  rw [execute_append, product_reconstruction_correct]
  apply congrArg (fun input => p.run input o)
  funext k
  exact product_terms_correct p left right state k

theorem product_schedule_counts [Fintype κ] [Fintype ο] :
    Statements.ProductScheduleCounts (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p left right
  constructor
  · simp only [productSchedule, (schedule_append_counts _ _).1,
      (product_terms_counts p left right).1, (product_reconstruction_counts p).1]
  · simp only [productSchedule, (schedule_append_counts _ _).2,
      (product_terms_counts p left right).2, (product_reconstruction_counts p).2]

theorem product_schedule_separated [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] :
    Statements.ProductScheduleSeparated (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p left right hp k d a b hk
  have hm := List.mem_of_getElem? hk
  change Instruction.multiply d a b ∈ productTerms p left right ++ productReconstruction p at hm
  rcases List.mem_append.mp hm with ht | hc
  · dsimp only [productTerms, placedArray, tabulateSchedule] at ht
    rcases List.mem_map.mp ht with ⟨op, hop, he⟩
    rcases List.mem_map.mp hop with ⟨i, _, hi⟩
    subst op
    simp only [InputOperation.emit, Instruction.place, placeAddresses, Sum.elim_inl, productInputs,
      Bool.false_eq_true, ite_false, ite_true, id_eq, Instruction.multiply.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩
    refine ⟨LinearMap.proj (left i), LinearMap.proj (right i), ?_⟩
    intro x y
    dsimp only
    constructor <;> rw [execute_input] <;> rfl
  · exact (schedule_zero_products_no_multiply _ ((product_reconstruction_counts p).2.trans hp)
      d a b hc).elim

theorem product_program_correct [CommRing R] [Fintype κ] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ο] :
    Statements.ProductProgramCorrect (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p left right
  have h := assemble_program_correct (Fintype.equivFin (ProductRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (productSchedule p left right)
    (fun o => .inr (.inr (.inl o)))
  have hc := assemble_program_counts (Fintype.equivFin (ProductRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (productSchedule p left right)
    (fun o => .inr (.inr (.inl o)))
  refine ⟨?_, ?_, hc.1.trans (product_schedule_counts p left right).1,
    hc.2.1.trans (product_schedule_counts p left right).2, ?_⟩
  · intro input
    funext o
    exact (congrFun (h input) o).trans (product_schedule_correct p left right _ o)
  · intro hp
    exact assemble_program_separated (Fintype.equivFin (ProductRegisters p))
      (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (productSchedule p left right)
      (fun o => .inr (.inr (.inl o))) (product_schedule_separated p left right hp)
  · apply hc.2.2.trans
    simp only [ProductRegisters, Fintype.card_option, Fintype.card_sum, Fintype.card_fin,
      Program.auxiliaryStorage]
    omega

theorem bilinear_sparse_program_correct [CommRing R] [Fintype κ] [Fintype ε] [Fintype ο]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ε] [DecidableEq ο] :
    Statements.BilinearSparseProgramCorrect (R := R) (ι := ι) (ο := ο) (κ := κ) (ε := ε) := by
  intro row column weight left right
  have hs := sparse_program_correct row column weight
  have hp := product_program_correct (sparseProgram row column weight) left right
  refine ⟨?_, hp.2.1 hs.2.2.1, ?_, ?_, ?_⟩
  · intro input
    exact (hp.1 input).trans (hs.1 _)
  · exact hp.2.2.1.trans (congrArg (Fintype.card κ + ·) hs.2.1)
  · simpa only [bilinearSparseProgram, hs.2.2.1, Nat.add_zero] using hp.2.2.2.1
  · rw [show (bilinearSparseProgram row column weight left right).auxiliaryStorage =
      (sparseProgram row column weight).auxiliaryStorage + Fintype.card κ + Fintype.card ο + 1 from hp.2.2.2.2]
    rw [hs.2.2.2]
    omega

end MachineProofs.Arithmetic.Proofs
