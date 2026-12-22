module

public import specs.Arithmetic.ProductResources
public import proofs.Arithmetic.Products
public import proofs.Arithmetic.FineFrames
public import proofs.Arithmetic.LinearCounts

/-! Proofs of the actual selected-product resource statements
in `specs/Arithmetic/ProductResources.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z
variable {R : Type u} {ι : Type v} {ο : Type w} {κ : Type z}

theorem product_terms_linear_counts [Fintype κ] :
    Statements.ProductTermsLinearCounts (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p left right
  have h := placed_array_linear_counts (productInputs p left right) (Sum.inl : κ → ProductRegisters p)
    (id : Option (Fin p.constantCount) → _) Finset.univ.toList
    (fun k => (InputOperation.multiply (false, k) (true, k) : InputOperation (Bool × κ) (Option (Fin p.constantCount))))
  simpa [productTerms, InputOperation.additions, InputOperation.fixedScalarProducts] using h

theorem product_reconstruction_linear_counts [Fintype ο] :
    Statements.ProductReconstructionLinearCounts (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p
  have h := schedule_placed_linear_counts
    (fun k : κ => (Sum.inr (Sum.inl k) : (Bool × ι) ⊕ ProductRegisters p))
    (Sum.inr : (ο ⊕ Fin p.workspace) → ProductRegisters p)
    (id : Option (Fin p.constantCount) → _) p.callSchedule
  exact ⟨h.1.trans (program_call_linear_counts p).1, h.2.trans (program_call_linear_counts p).2⟩

theorem product_program_linear_counts [CommRing R] [Fintype κ] [Fintype ο] :
    Statements.ProductProgramLinearCounts (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  intro p left right
  have hc := assemble_program_linear_counts (Fintype.equivFin (ProductRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (productSchedule p left right)
    (fun o => .inr (.inr (.inl o)))
  have ht := product_terms_linear_counts p left right
  have hr := product_reconstruction_linear_counts (ι := ι) p
  have ha := schedule_linear_counts_append (productTerms p left right) (productReconstruction p)
  constructor
  · exact hc.1.trans (by change (productTerms p left right ++ productReconstruction p).additions = _; rw [ha.1, ht.1, zero_add, hr.1])
  · exact hc.2.trans (by change (productTerms p left right ++ productReconstruction p).fixedScalarProducts = _; rw [ha.2, ht.2, zero_add, hr.2])

theorem product_program_fine_counts [CommRing R] [Fintype κ] [Fintype ο] :
    Statements.ProductProgramFineCounts (R := R) (ι := ι) (ο := ο) (κ := κ) := by
  classical
  intro p left right
  have hc := fine_assemble_program_counts (Fintype.equivFin (ProductRegisters p))
    (Fintype.equivFin (Option (Fin p.constantCount))) p.callConstants (productSchedule p left right)
    (fun o => .inr (.inr (.inl o)))
  have htE : (productTerms p left right).fineFixedScalarProducts p.callConstants = 0 := by
    have hb := (fine_schedule_bounds p.callConstants (productTerms p left right)).1
    rw [(product_terms_linear_counts p left right).2] at hb
    exact Nat.eq_zero_of_le_zero hb
  have hr := fine_schedule_placement
    (fun k : κ => (Sum.inr (Sum.inl k) : (Bool × ι) ⊕ ProductRegisters p))
    (Sum.inr : (ο ⊕ Fin p.workspace) → ProductRegisters p)
    (id : Option (Fin p.constantCount) → _) p.callConstants p.callConstants (fun _ => rfl) p.callSchedule
  have he : (productProgram p left right).fineFixedScalarProducts = p.fineFixedScalarProducts := by
    exact hc.2.trans (by
      change (productTerms p left right ++ productReconstruction p).fineFixedScalarProducts p.callConstants = _
      rw [(fine_schedule_append p.callConstants _ _).2, htE, zero_add]
      exact hr.2.trans (fine_call_counts p).2)
  refine ⟨he, ?_⟩
  have hp := fine_program_counts p
  have hq := fine_program_counts (productProgram p left right)
  have hm := (product_program_correct p left right).2.2.2.1
  have ha := (product_program_linear_counts p left right).1
  omega

end MachineProofs.Arithmetic.Proofs
