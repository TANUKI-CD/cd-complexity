module

public import specs.«2609.11588».BranchRoot
public import proofs.«2609.11588».PackedOneRoot

/-! Proofs of the branching base-ring routine specified in
`specs/2609.11588/BranchRoot.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic Arithmetic.Proofs
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

theorem source_root_policy_admissible : Statements.SourceRootPolicyAdmissible (R := R) (S := S) := by
  intro ρ projections hgiven k hk
  dsimp only [sourceRootPolicy]
  cases hg : projections k with
  | some π =>
    dsimp only
    exact hgiven k hk π hg
  | none =>
    dsimp only
    split_ifs with h
    · exact Classical.choose_spec h
    · exact trivial

theorem branch_root_alternating_correct : Statements.BranchRootAlternatingCorrect (R := R) (S := S) := by
  intro μ half ρ ρinv π policy hh hp hπ hpol n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hx hy
    cases n with
    | zero => exact (alternating_zero μ half x y).symm
    | succ n =>
      cases n with
      | zero => exact (alternating_one μ half hh x y hx hy).symm
      | succ n =>
        cases n with
        | zero => exact base_two_correct μ half hh x y hx hy
        | succ n =>
          have hu := imaginary_left (n + 2) x hx
          have hv := imaginary_left (n + 2) y hy
          have hs := imaginary_part_is_imaginary (n + 2) (right x)
          have ht := imaginary_part_is_imaginary (n + 2) (right y)
          have hmap : ∀ z : Coordinates R (n + 2), IsImaginary z →
              IsImaginary (mapCoefficients (algebraMap R S) (n + 2) z) := by
            intro z hz
            change conjugate (n + 2) _ = -_
            rw [← map_conjugate, hz, map_neg]
          have hk := hp.2 (n + 3) (by omega)
          have hadm := hpol (n + 3) (by omega)
          rw [branchRootAlternating]
          cases hb : policy (n + 3) with
          | oneCall π₀ π₁ =>
            rw [hb] at hadm
            obtain ⟨h₀, h₁⟩ := hadm
            simp only
            rw [recursive_alternating_correct _ _ ρ ρinv hp (n + 2) _ _
              (imaginary_add (n + 2) _ _ (hmap _ hu) (imaginary_smul (n + 2) _ _ (hmap _ hs)))
              (imaginary_add (n + 2) _ _ (hmap _ hv) (imaginary_smul (n + 2) _ _ (hmap _ ht)))]
            have hone := one_call_root μ half hh (n + 2) (ρ (n + 3)) π₀ π₁ hk.1 h₀ h₁
              (left x) (left y) (imaginaryPart (right x)) (imaginaryPart (right y))
              (realPart (right x)) (realPart (right y)) hu hv hs ht
            dsimp only at hone
            rw [← scalar_imaginary_split (n + 2) (right x), ← scalar_imaginary_split (n + 2) (right y),
              pair_halves, pair_halves] at hone
            rw [hone]
            apply halves_ext (n + 2) <;> simp [nonrecursive] <;> abel
          | baseRing r =>
            rw [hb] at hadm
            have hr2 : r * r = μ (n + 3) := by
              have h := hk.1
              rw [← hadm, ← map_mul] at h
              have h' := congrArg π h
              rwa [retracts_scalars π hπ, retracts_scalars π hπ] at h'
            have hrinv : r * π (ρinv (n + 3)) = 1 := by
              have h := hk.2
              rw [← hadm, ← Algebra.smul_def] at h
              have h' := congrArg π h
              rwa [LinearMap.map_smul, hπ, smul_eq_mul] at h'
            simp only
            rw [ih (n + 2) (by omega) _ _
              (imaginary_add (n + 2) _ _ hu (imaginary_smul (n + 2) _ _ hs))
              (imaginary_add (n + 2) _ _ hv (imaginary_smul (n + 2) _ _ ht))]
            rw [ih (n + 2) (by omega) _ _
              (imaginary_add (n + 2) _ _ hu (imaginary_smul (n + 2) _ _ hs))
              (imaginary_add (n + 2) _ _ hv (imaginary_smul (n + 2) _ _ ht))]
            exact recombine_correct μ half hh (n + 2) r (π (ρinv (n + 3))) x y hr2 hrinv hx hy
          | twoCall =>
            simp only
            have hX : IsImaginary (mapCoefficients (algebraMap R S) (n + 3) x) := by
              change conjugate (n + 3) _ = -_
              rw [← map_conjugate, hx, map_neg]
            have hY : IsImaginary (mapCoefficients (algebraMap R S) (n + 3) y) := by
              change conjugate (n + 3) _ = -_
              rw [← map_conjugate, hy, map_neg]
            have hhS : algebraMap R S half * 2 = 1 := hp.1
            have hrec := recombine_correct (fun k => algebraMap R S (μ k)) (algebraMap R S half) hhS (n + 2)
              (ρ (n + 3)) (ρinv (n + 3)) _ _ hk.1 hk.2 hX hY
            dsimp only [twoCalls] at hrec
            simp only [map_left, map_right, ← map_imaginary_part] at hrec
            rw [← map_alternating] at hrec
            rw [recursive_alternating_correct _ _ ρ ρinv hp (n + 2) _ _
              (imaginary_add (n + 2) _ _ (hmap _ hu) (imaginary_smul (n + 2) _ _ (hmap _ hs)))
              (imaginary_add (n + 2) _ _ (hmap _ hv) (imaginary_smul (n + 2) _ _ (hmap _ ht)))]
            rw [recursive_alternating_correct _ _ ρ ρinv hp (n + 2) _ _
              (imaginary_add (n + 2) _ _ (hmap _ hu) (imaginary_smul (n + 2) _ _ (hmap _ hs)))
              (imaginary_add (n + 2) _ _ (hmap _ hv) (imaginary_smul (n + 2) _ _ (hmap _ ht)))]
            have h := congrArg (projectCoefficients π (n + 3)) hrec
            rw [project_map π hπ] at h
            rw [← h]
            unfold recombine
            rw [← map_nonrecursive]
            funext i
            cases hi : i 0 <;>
              simp [projectCoefficients, mapCoefficients, pair, hi, retracts_scalars π hπ]

theorem branch_root_multiply_correct : Statements.BranchRootMultiplyCorrect (R := R) (S := S) := by
  intro μ half ρ ρinv π policy hh hp hπ hpol n x y
  rw [branchRootMultiply, branch_root_alternating_correct μ half ρ ρinv π policy hh hp hπ hpol n _ _
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)]
  have h := scalar_imaginary_product μ half hh n (realPart x) (realPart y)
    (imaginaryPart x) (imaginaryPart y)
    (imaginary_part_is_imaginary n x) (imaginary_part_is_imaginary n y)
  rw [← scalar_imaginary_split n x, ← scalar_imaginary_split n y] at h
  exact h.symm

theorem base_ring_decode : Statements.BaseRingDecode (R := R) := by
  intro a
  rw [coefficientDecode, Fintype.linearCombination_apply]
  have hu : ∀ i : Fin (baseRingModel R).dimension, i = (baseRingUnit R).index := by
    intro i
    apply Fin.ext
    have hi : i.val < 1 := i.isLt
    change i.val = 0
    omega
  rw [Finset.sum_eq_single (baseRingUnit R).index (fun b _ hb => absurd (hu b) hb)
    (fun h => absurd (Finset.mem_univ _) h)]
  change a (baseRingUnit R).index * 1 = _
  rw [mul_one]

theorem branch_base_child_decode : Statements.BranchBaseChildDecode (R := R) := by
  intro choices n r input sign side
  let M := baseRingModel R
  let I : Bool × (SharpBIndex (NonunitIndex n) × Fin M.dimension) → R :=
    pairedInput (unitArrayMap M (baseRingUnit R) (fun i => packedRootReadInput choices n input (false, i)))
      (unitArrayMap M (baseRingUnit R) (fun i => packedRootReadInput choices n input (true, i)))
  have h := packed_operand_preparation_bridge M r n I sign side
  rw [sharp_operand_program_correct] at h
  have hdecI : decodeArray M (fun j => I (side, j)) = fun i => packedRootReadInput choices n input (side, i) := by
    funext i
    change coefficientDecode M (fun h => I (side, (i, h))) = _
    rw [base_ring_decode]
    cases side <;> simp [I, pairedInput, unitArrayMap]
  have hdecL : decodeArray M (sharpOperandMap M r I) =
      fun j => sharpOperandMap M r I (j, (baseRingUnit R).index) := by
    funext j
    exact base_ring_decode _
  rw [hdecI, hdecL, packed_root_read_correct] at h
  exact h

theorem branch_base_node_correct : Statements.BranchBaseNodeCorrect (R := R) (S := S) := by
  intro model data n pivot r child input
  let M := baseRingModel R
  let d := branchBaseStepData model data n pivot r child
  let k := sharpRootKernelData M d
  let I := sharpRootIncluded M d (packedRootReadInput data.kernel.choices n input)
  let b := packedNonrecursiveProgram data.kernel.parameter n pivot
  have hdec : ∀ {ι : Type} (f : ι × Fin M.dimension → R),
      decodeArray M f = fun i => f (i, (baseRingUnit R).index) := by
    intro ι f
    funext i
    exact base_ring_decode _
  have hb : unpackSharp n (decodeArray M (k.nonrecursive.run I)) =
      nonrecursive data.kernel.parameter n (insertNonunit (n + 1) (fun i => input (false, i)))
        (insertNonunit (n + 1) (fun i => input (true, i))) := by
    have h := unit_lift_program_decode M (baseRingUnit R) b I
    have hr : (fun j => I (j.1, (j.2, (baseRingUnit R).index))) = packedRootReadInput data.kernel.choices n input :=
      sharp_root_included_read M d _
    rw [hr] at h
    change unpackSharp n (decodeArray M ((unitLiftProgram M (baseRingUnit R) b).run I)) = _
    rw [h]
    change unpackSharp n (b.run (packedRootReadInput data.kernel.choices n input)) = _
    rw [packed_nonrecursive_program_correct, packed_root_read_correct, packed_root_read_correct]
  have hd : decodeArray M (sharpStepData M k I) =
      Sum.elim (decodeArray M (k.nonrecursive.run I))
        (fun j => child.run (branchBaseChildInput data.kernel.choices n r input j.1) j.2) := by
    funext j
    rcases j with o | ⟨sign, i⟩
    · rfl
    · rw [hdec]
      change (selectProgram child (fun i => (i, (baseRingUnit R).index)) Prod.fst).run
        (sharpStepPrepared M r I sign) (i, (baseRingUnit R).index) = _
      rw [select_program_correct]
      rfl
  change insertNonunit (n + 1) ((packedRootRelabel data.kernel.choices n (sharpRootStepProgram M d)).run input) = _
  rw [packed_root_relabel_correct, sharp_root_step_projection, ← project_unpack_sharp]
  rw [sharp_kernel_step_program_decode]
  change projectCoefficients (LinearMap.id : R →ₗ[R] R) (n + 1)
    (unpackSharp n (sharpRecombinationValue (algebraMap R R data.kernel.half)
      (data.kernel.half * data.projection (data.kernel.rootInv (n + 1))) (decodeArray M (sharpStepData M k I)))) = _
  rw [hd, packed_recombination_bridge, hb]
  rfl

theorem branch_base_node_counts : Statements.BranchBaseNodeCounts (R := R) (S := S) := by
  intro model data n pivot r child
  let M := baseRingModel R
  let d := branchBaseStepData model data n pivot r child
  have hs := select_program_counts (sharpRootStepProgram M d)
    (data.kernel.choices.layout.split n) (data.kernel.choices.layout.split n).symm
  have hc := sharp_root_step_program_counts M d
  have hk := sharp_root_step_kappa_bound M d data.kernel.beta data.kernel.beta_pos
  have hch := select_program_counts child (fun i : NonunitIndex n => (i, (baseRingUnit R).index))
    (Prod.fst : NonunitIndex n × Fin (baseRingModel R).dimension → NonunitIndex n)
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [nonunit_index_card] at hc hk
  rw [Nat.sub_add_cancel hpow] at hk
  have hvp : d.child.variableProducts = child.variableProducts := hch.2.1
  have hadd : d.child.additions = child.additions := hch.2.2.1
  have hfix : d.child.fixedScalarProducts = child.fixedScalarProducts := hch.2.2.2.1
  have hd1 : M.dimension = 1 := rfl
  have hdim : 1 ≤ model.dimension := model.dimension_pos
  have hA : arithmeticKappaA M.dimension data.kernel.beta ≤ arithmeticKappaA model.dimension data.kernel.beta := by
    rw [hd1]
    unfold arithmeticKappaA
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hdim 3))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 hdim))) (Nat.mul_le_mul_left 3 hdim)
  have hE : arithmeticKappaE M.dimension data.kernel.beta ≤ arithmeticKappaE model.dimension data.kernel.beta := by
    rw [hd1]
    unfold arithmeticKappaE
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hdim 3)) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hdim 2)))
      hdim) (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hdim) 3))
  have hnode : branchBaseNode model data n pivot r child =
      selectProgram (sharpRootStepProgram M d) (data.kernel.choices.layout.split n)
        (data.kernel.choices.layout.split n).symm := rfl
  rw [hnode, hs.2.1, hs.2.2.1, hs.2.2.2.1, hc.1, hvp]
  refine ⟨rfl, ?_, ?_⟩
  · calc (sharpRootStepProgram M d).additions
        ≤ arithmeticKappaA M.dimension data.kernel.beta * 2 ^ n + 2 * d.child.additions := hk.1
      _ ≤ _ := by rw [hadd]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) _
  · calc (sharpRootStepProgram M d).fixedScalarProducts
        ≤ arithmeticKappaE M.dimension data.kernel.beta * 2 ^ n + 2 * d.child.fixedScalarProducts := hk.2
      _ ≤ _ := by rw [hfix]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hE) _

theorem branch_base_node_storage : Statements.BranchBaseNodeStorage (R := R) (S := S) := by
  intro model data n pivot r child
  let M := baseRingModel R
  let d := branchBaseStepData model data n pivot r child
  have hs := (select_program_counts (sharpRootStepProgram M d)
    (data.kernel.choices.layout.split n) (data.kernel.choices.layout.split n).symm).2.2.2.2
  have hc := sharp_root_step_program_storage M d
  have hch := (select_program_counts child (fun i : NonunitIndex n => (i, (baseRingUnit R).index))
    (Prod.fst : NonunitIndex n × Fin (baseRingModel R).dimension → NonunitIndex n)).2.2.2.2
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hd1 : M.dimension = 1 := rfl
  change (selectProgram (sharpRootStepProgram M d) _ _).auxiliaryStorage ≤ _
  rw [hs, hc, sharp_b_index_card, nonunit_index_card]
  change (selectProgram child (fun i => (i, (baseRingUnit R).index)) Prod.fst).auxiliaryStorage +
    3 * (2 ^ n - 1) * M.dimension ^ 2 + 40 * (2 ^ n - 1) * M.dimension + 11 * M.dimension +
      24 * (2 ^ n - 1) + 33 + (2 * (2 ^ n - 1) + 1) + 1 ≤ _
  rw [hch, nonunit_index_card, hd1]
  simp only [one_pow, mul_one]
  omega

theorem branch_base_node_separated : Statements.BranchBaseNodeSeparated (R := R) (S := S) := by
  intro model data n pivot r child hchild
  exact select_program_separated _
    (sharp_root_step_program_separated (baseRingModel R) (branchBaseStepData model data n pivot r child)
      (select_program_separated child hchild _ _)) _ _

theorem branch_root_program_correct : Statements.BranchRootProgramCorrect (R := R) (S := S) := by
  intro model data policy hh hp hpol n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro input
    cases n with
    | zero => exact packed_root_program_correct model data hh hp 0 input
    | succ n =>
      cases n with
      | zero => exact packed_root_program_correct model data hh hp 1 input
      | succ n =>
        cases n with
        | zero => exact packed_root_program_correct model data hh hp 2 input
        | succ n =>
          have hadm := hpol (n + 3) (by omega)
          have hk := hp.2 (n + 3) (by omega)
          change insertNonunit (n + 3) ((branchRootNode model data (policy (n + 3)) (n + 2)
            (data.kernel.choices.pivot (n + 1)) (branchRootProgram model data policy (n + 2))).run input) = _
          cases hb : policy (n + 3) with
          | twoCall => exact packed_root_program_correct model data hh hp (n + 3) input
          | oneCall π₀ π₁ =>
            rw [hb] at hadm
            exact packed_one_root_program_correct_at model (branchOneData model data π₀ π₁) hh hp (n + 3)
              (fun _ => hadm) input
          | baseRing r =>
            rw [hb] at hadm
            have hπ := data.projection_one
            have hr2 : r * r = data.kernel.parameter (n + 3) := by
              have h := hk.1
              rw [← hadm, ← map_mul] at h
              have h' := congrArg data.projection h
              rwa [retracts_scalars data.projection hπ, retracts_scalars data.projection hπ] at h'
            have hrinv : r * data.projection (data.kernel.rootInv (n + 3)) = 1 := by
              have h := hk.2
              rw [← hadm, ← Algebra.smul_def] at h
              have h' := congrArg data.projection h
              rwa [LinearMap.map_smul, hπ, smul_eq_mul] at h'
            change insertNonunit (n + 3) ((branchBaseNode model data (n + 2) (data.kernel.choices.pivot (n + 1)) r
              (branchRootProgram model data policy (n + 2))).run input) = _
            rw [branch_base_node_correct]
            have hplus : insertNonunit (n + 2) ((branchRootProgram model data policy (n + 2)).run
                  (branchBaseChildInput data.kernel.choices (n + 2) r input false)) =
                alternating data.kernel.parameter data.kernel.half (n + 2)
                  (left (insertNonunit (n + 3) (fun i => input (false, i))) +
                    r • imaginaryPart (right (insertNonunit (n + 3) (fun i => input (false, i)))))
                  (left (insertNonunit (n + 3) (fun i => input (true, i))) +
                    r • imaginaryPart (right (insertNonunit (n + 3) (fun i => input (true, i))))) := by
              rw [ih (n + 2) (by omega), branch_base_child_decode, branch_base_child_decode]
              rfl
            have hminus : insertNonunit (n + 2) ((branchRootProgram model data policy (n + 2)).run
                  (branchBaseChildInput data.kernel.choices (n + 2) r input true)) =
                alternating data.kernel.parameter data.kernel.half (n + 2)
                  (left (insertNonunit (n + 3) (fun i => input (false, i))) +
                    (-r) • imaginaryPart (right (insertNonunit (n + 3) (fun i => input (false, i)))))
                  (left (insertNonunit (n + 3) (fun i => input (true, i))) +
                    (-r) • imaginaryPart (right (insertNonunit (n + 3) (fun i => input (true, i))))) := by
              rw [ih (n + 2) (by omega), branch_base_child_decode, branch_base_child_decode]
              rfl
            rw [hplus, hminus]
            exact recombine_correct data.kernel.parameter data.kernel.half hh (n + 2) r
              (data.projection (data.kernel.rootInv (n + 3))) _ _ hr2 hrinv
              (insert_nonunit_is_imaginary (n + 3) _) (insert_nonunit_is_imaginary (n + 3) _)

theorem branch_root_program_separated : Statements.BranchRootProgramSeparated (R := R) (S := S) := by
  intro model data policy n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact packed_root_program_separated model data 0
    | succ n =>
      cases n with
      | zero => exact packed_root_program_separated model data 1
      | succ n =>
        cases n with
        | zero => exact packed_root_program_separated model data 2
        | succ n =>
          change (branchRootNode model data (policy (n + 3)) (n + 2)
            (data.kernel.choices.pivot (n + 1)) (branchRootProgram model data policy (n + 2))).SeparatedProducts
          cases policy (n + 3) with
          | twoCall => exact packed_root_program_separated model data (n + 3)
          | oneCall π₀ π₁ => exact packed_one_root_program_separated model (branchOneData model data π₀ π₁) (n + 3)
          | baseRing r => exact branch_base_node_separated model data (n + 2) _ r _ (ih (n + 2) (by omega))

theorem branch_root_program_variable_products : Statements.BranchRootProgramVariableProducts (R := R) (S := S) := by
  intro model data policy n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => exact le_of_eq (packed_root_program_variable_products model data 2 hn)
        | succ n =>
          change ((branchRootNode model data (policy (n + 3)) (n + 2)
            (data.kernel.choices.pivot (n + 1)) (branchRootProgram model data policy (n + 2))).variableProducts : ℤ) ≤ _
          have hβ : (1 : ℤ) ≤ data.kernel.beta := by exact_mod_cast data.kernel.beta_pos
          have hP : (2 : ℤ) ≤ 2 ^ (n + 1) := by
            calc (2 : ℤ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 := two_root_product_sum_formula data.kernel.beta (n + 3) (by omega)
          rw [show (n + 3 : ℕ) - 1 = n + 2 by omega] at h3
          push_cast at h3
          change _ ≤ twoRootProductSum data.kernel.beta (n + 3) + 6 * ((2 : ℤ) ^ (n + 2) - 1)
          cases policy (n + 3) with
          | twoCall => exact le_of_eq (packed_root_program_variable_products model data (n + 3) (by omega))
          | oneCall π₀ π₁ =>
            have h := packed_one_root_program_variable_products model (branchOneData model data π₀ π₁) (n + 3) (by omega)
            rw [show (n + 3 : ℕ) - 1 = n + 2 by omega] at h
            refine le_of_eq_of_le h ?_
            have h1 := one_root_product_sum_formula data.kernel.beta (n + 3) (by omega)
            rw [show (n + 3 : ℕ) - 2 = n + 1 by omega] at h1
            push_cast at h1
            change oneRootProductSum data.kernel.beta (n + 3) + _ ≤ _
            rw [h1, h3]
            have hn0 : (0 : ℤ) ≤ n := by positivity
            have hpow : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
            rw [hpow]
            nlinarith [mul_nonneg hn0 (show (0 : ℤ) ≤ 2 ^ (n + 1) by positivity)]
          | baseRing r =>
            have hc := (branch_base_node_counts model data (n + 2) (data.kernel.choices.pivot (n + 1)) r
              (branchRootProgram model data policy (n + 2))).1
            change ((branchBaseNode model data (n + 2) (data.kernel.choices.pivot (n + 1)) r
              (branchRootProgram model data policy (n + 2))).variableProducts : ℤ) ≤ _
            rw [hc]
            have hi := ih (n + 2) (by omega) (by omega)
            have h2 := two_root_product_sum_formula data.kernel.beta (n + 2) (by omega)
            rw [show (n + 2 : ℕ) - 1 = n + 1 by omega] at h2 hi
            push_cast at h2
            rw [h2] at hi
            have hpow1 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
            push_cast [Nat.cast_sub hpow1]
            rw [h3]
            have hpow : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
            rw [hpow]
            have hP1 : (1 : ℤ) ≤ 2 ^ (n + 1) := by linarith
            nlinarith [mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 hP1)]

theorem branch_root_program_linear_bounds : Statements.BranchRootProgramLinearBounds (R := R) (S := S) := by
  intro model data policy n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => exact packed_root_program_linear_bounds model data 2 hn
        | succ n =>
          change (branchRootNode model data (policy (n + 3)) (n + 2)
              (data.kernel.choices.pivot (n + 1)) (branchRootProgram model data policy (n + 2))).additions ≤ _ ∧
            (branchRootNode model data (policy (n + 3)) (n + 2)
              (data.kernel.choices.pivot (n + 1)) (branchRootProgram model data policy (n + 2))).fixedScalarProducts ≤ _
          cases policy (n + 3) with
          | twoCall => exact packed_root_program_linear_bounds model data (n + 3) (by omega)
          | oneCall π₀ π₁ =>
            exact packed_one_root_program_linear_bounds model (branchOneData model data π₀ π₁) (n + 3) (by omega)
          | baseRing r =>
            have hc := branch_base_node_counts model data (n + 2) (data.kernel.choices.pivot (n + 1)) r
              (branchRootProgram model data policy (n + 2))
            have hi := ih (n + 2) (by omega) (by omega)
            have hp : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
            simp only [show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega] at hi ⊢
            change (branchBaseNode model data (n + 2) _ r _).additions ≤ _ ∧
              (branchBaseNode model data (n + 2) _ r _).fixedScalarProducts ≤ _
            rw [hp] at hc ⊢
            constructor
            · nlinarith only [hc.2.1, hi.1]
            · nlinarith only [hc.2.2, hi.2]

theorem branch_root_program_storage : Statements.BranchRootProgramStorage (R := R) (S := S) := by
  intro model data policy n
  have hroot : packedRootStorageConstant model data ≤ branchRootStorageConstant model data := by
    unfold branchRootStorageConstant; omega
  have hone : ∀ π₀ π₁ : S →ₗ[R] R, packedOneRootStorageConstant model (branchOneData model data π₀ π₁) ≤
      branchRootStorageConstant model data := by
    intro π₀ π₁
    show packedKernelStorageConstant model data.kernel + 13 * model.dimension + 53 ≤
      packedRootStorageConstant model data + packedKernelStorageConstant model data.kernel +
        13 * model.dimension + 123
    omega
  have hbase : 70 ≤ branchRootStorageConstant model data := by
    unfold branchRootStorageConstant; omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpacked (m : ℕ) (hm : m ≤ 2) : (branchRootProgram model data policy m).auxiliaryStorage ≤
        branchRootStorageConstant model data * 2 ^ m := by
      interval_cases m <;>
        exact (packed_root_program_storage model data _).trans (Nat.mul_le_mul_right _ hroot)
    cases n with
    | zero => exact hpacked 0 (by omega)
    | succ n =>
      cases n with
      | zero => exact hpacked 1 (by omega)
      | succ n =>
        cases n with
        | zero => exact hpacked 2 (by omega)
        | succ n =>
          change (branchRootNode model data (policy (n + 3)) (n + 2)
            (data.kernel.choices.pivot (n + 1)) (branchRootProgram model data policy (n + 2))).auxiliaryStorage ≤ _
          cases policy (n + 3) with
          | twoCall =>
            exact (packed_root_program_storage model data (n + 3)).trans (Nat.mul_le_mul_right _ hroot)
          | oneCall π₀ π₁ =>
            exact (packed_one_root_program_storage model (branchOneData model data π₀ π₁) (n + 3)).trans
              (Nat.mul_le_mul_right _ (hone π₀ π₁))
          | baseRing r =>
            have hs := branch_base_node_storage model data (n + 2) (data.kernel.choices.pivot (n + 1)) r
              (branchRootProgram model data policy (n + 2))
            have hi := ih (n + 2) (by omega)
            have hp : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by rw [pow_succ]; ring
            change (branchBaseNode model data (n + 2) _ r _).auxiliaryStorage ≤ _
            rw [hp]
            have hb2 := Nat.mul_le_mul_right (2 ^ (n + 2)) hbase
            nlinarith only [hs, hi, hb2]

end MachineProofs.CayleyDickson.Proofs
