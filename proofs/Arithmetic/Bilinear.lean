module

public import specs.Arithmetic.Bilinear
public import proofs.Arithmetic.Separation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic

/-! Proofs of bilinear decomposition extraction, specified in
`specs/Arithmetic/Bilinear.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.Arithmetic.Proofs

universe u v w z t
variable {R : Type u} [CommRing R] {ι : Type v} {ο : Type w}

theorem mixed_difference_linear : Statements.MixedDifferenceLinear (R := R) (ι := ι) := by
  intro f g c
  constructor
  · ext x y
    simp only [mixedDifference, Pi.add_apply]
    ring
  · constructor
    · ext x y
      simp only [mixedDifference, Pi.sub_apply]
      ring
    · ext x y
      simp only [mixedDifference, Pi.smul_apply, smul_eq_mul]
      ring

theorem mixed_difference_constant : Statements.MixedDifferenceConstant (R := R) (ι := ι) := by
  intro c
  ext x y
  simp only [mixedDifference, sub_self, zero_sub, neg_add_cancel, Pi.zero_apply]

theorem mixed_difference_single_input : Statements.MixedDifferenceSingleInput (R := R) (ι := ι) := by
  intro f
  constructor <;> ext x y <;> simp only [mixedDifference, Pi.zero_apply] <;> ring

theorem mixed_difference_product : Statements.MixedDifferenceProduct (R := R) (ι := ι) := by
  intro L M
  ext x y
  simp only [mixedDifference, map_zero, mul_zero, zero_mul, sub_zero, add_zero]

theorem mixed_difference_instruction_step {σ : Type w} {χ : Type z} [DecidableEq ι] [DecidableEq σ] :
    Statements.MixedDifferenceInstructionStep (R := R) (ι := ι) (σ := σ) (χ := χ) := by
  intro constants states op r
  cases op <;> ext x y <;>
    simp only [Instruction.step, Instruction.linearizedStep, Function.update_apply, mixedDifference] <;>
    split_ifs <;> simp [mixedDifference, Instruction.productFunction, smul_eq_mul] <;> ring

theorem linearized_step_span {α : Type v} {σ : Type w} {χ : Type z} {W : Type t}
    [AddCommGroup W] [Module R W] [DecidableEq α] [DecidableEq σ] :
    Statements.LinearizedStepSpan (R := R) (α := α) (σ := σ) (χ := χ) (W := W) := by
  intro N constants state product hs hp op r
  cases op <;> simp only [Instruction.linearizedStep, Function.update_apply] <;> split_ifs
  all_goals first
    | exact hs _
    | exact hp
    | exact N.zero_mem
    | exact N.add_mem (hs _) (hs _)
    | exact N.sub_mem (hs _) (hs _)
    | exact N.smul_mem _ (hs _)

omit [CommRing R] in
theorem product_sites_card : Statements.ProductSitesCard (R := R) (ι := ι) (ο := ο) := by
  intro p
  unfold Program.productSites Program.variableProducts
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have he (k : Fin p.code.length) :
      (if Instruction.variableProducts p.code[k.val] = 1 then 1 else 0) =
        Instruction.variableProducts p.code[k.val] := by
    cases p.code[k.val] <;> rfl
  simp_rw [he]
  exact Fin.sum_univ_fun_getElem p.code Instruction.variableProducts

theorem program_prefix_successor [DecidableEq ι] [DecidableEq ο] :
    Statements.ProgramPrefixSuccessor (R := R) (ι := ι) (ο := ο) := by
  intro p k hk input
  simp only [Program.prefixState, List.take_succ_eq_append_getElem hk, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem product_function_mixed_mem [DecidableEq ι] [DecidableEq ο] :
    Statements.ProductFunctionMixedMem (R := R) (ι := ι) (ο := ο) := by
  intro p k
  by_cases hk : Instruction.variableProducts p.code[k.val] = 1
  · apply Submodule.subset_span
    exact ⟨⟨k, by simpa only [Program.productSites, Finset.mem_filter, Finset.mem_univ, true_and] using hk⟩, rfl⟩
  · have hz : p.productFunction k = 0 := by
      unfold Program.productFunction
      generalize he : p.code[k.val] = op at *
      cases op <;> simp only [Instruction.variableProducts, not_true_eq_false] at hk <;> rfl
    rw [hz]
    change mixedDifference (fun _ _ : ι → R => (0 : R)) ∈ _
    rw [mixed_difference_constant]
    exact p.mixedProductSpan.zero_mem

theorem prefix_mixed_span [DecidableEq ι] [DecidableEq ο] :
    Statements.PrefixMixedSpan (R := R) (ι := ι) (ο := ο) := by
  intro p k
  induction k with
  | zero =>
    intro _ r
    have hz : mixedDifference (p.registerFunction 0 r) = 0 := by
      ext x y
      cases r with
      | inl j =>
        rcases j with ⟨side, i⟩
        cases side <;> simp [Program.registerFunction, Program.prefixState, pairedInput, mixedDifference]
      | inr r => simp [Program.registerFunction, Program.prefixState, mixedDifference]
    rw [hz]
    exact p.mixedProductSpan.zero_mem
  | succ k ih =>
    intro hlen r
    have hk : k < p.code.length := by omega
    have he : p.registerFunction (k + 1) r =
        (fun x y => Instruction.step p.constants (fun a => p.registerFunction k a x y) p.code[k] r) := by
      ext x y
      exact congrFun (program_prefix_successor p k hk (pairedInput x y)) r
    rw [he, mixed_difference_instruction_step]
    apply linearized_step_span p.mixedProductSpan p.constants _ _ (ih (by omega))
    exact product_function_mixed_mem p ⟨k, hk⟩

theorem product_function_separated [DecidableEq ι] [DecidableEq ο] :
    Statements.ProductFunctionSeparated (R := R) (ι := ι) (ο := ο) := by
  intro p hp k
  have hvar : Instruction.variableProducts p.code[k.val.val] = 1 :=
    (Finset.mem_filter.mp k.property).2
  have hget := List.getElem?_eq_getElem k.val.isLt
  generalize hop : p.code[k.val.val] = op at *
  cases op with
  | constant d c => simp only [Instruction.variableProducts, zero_ne_one] at hvar
  | copy d a => simp only [Instruction.variableProducts, zero_ne_one] at hvar
  | add d a b => simp only [Instruction.variableProducts, zero_ne_one] at hvar
  | subtract d a b => simp only [Instruction.variableProducts, zero_ne_one] at hvar
  | scale d c a => simp only [Instruction.variableProducts, zero_ne_one] at hvar
  | multiply d a b =>
    obtain ⟨L, M, hLM⟩ := hp k.val.val d a b hget
    refine ⟨L, M, ?_⟩
    ext x y
    change Instruction.productFunction (p.registerFunction k.val.val) p.code[k.val.val] x y = _
    rw [hop]
    exact congrArg₂ (fun l r : R => l * r) (hLM x y).1 (hLM x y).2

theorem separated_program_bilinear_rank [DecidableEq ι] [DecidableEq ο] :
    Statements.SeparatedProgramBilinearRank (R := R) (ι := ι) (ο := ο) := by
  classical
  intro p f hsep hcomp
  let I := p.productSites
  have hforms : ∀ k : I, ∃ L M : (ι → R) →ₗ[R] R,
      p.productFunction k.val = (fun x y => L x * M y) := product_function_separated p hsep
  choose L M hLM using hforms
  have hgens : (fun k : I => mixedDifference (p.productFunction k.val)) =
      (fun k => (fun x y => L k x * M k y)) := by
    funext k
    rw [hLM k, mixed_difference_product]
  have hcoeff : ∀ o : ο, ∃ c : I → R,
      (∑ k, c k • (fun x y => L k x * M k y)) = (fun x y => f x y o) := by
    intro o
    have hs := prefix_mixed_span p p.code.length le_rfl (.inr (.inl o))
    have he : p.registerFunction p.code.length (.inr (.inl o)) = (fun x y => f x y o) := by
      ext x y
      exact congrFun (hcomp (pairedInput x y)) o
    have hm : mixedDifference (fun x y => f x y o) = (fun x y => f x y o) := by
      ext x y
      simp only [mixedDifference, map_zero, LinearMap.zero_apply, Pi.zero_apply, sub_zero, add_zero]
    rw [he, hm] at hs
    change (fun x y => f x y o) ∈ Submodule.span R (Set.range (fun k : I => mixedDifference (p.productFunction k.val))) at hs
    rw [hgens] at hs
    exact (Submodule.mem_span_range_iff_exists_fun _).mp hs
  choose c hc using hcoeff
  let e : Fin p.variableProducts ≃ I := (p.productSites.equivFinOfCardEq (product_sites_card p)).symm
  refine ⟨fun j => L (e j), fun j => M (e j), fun j o => c o (e j), ?_⟩
  intro x y
  ext o
  have hh := congrFun (congrFun (hc o) x) y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
  calc
    f x y o = ∑ k : I, c o k * (L k x * M k y) := hh.symm
    _ = ∑ j : Fin p.variableProducts, c o (e j) * (L (e j) x * M (e j) y) := (e.sum_comp _).symm
    _ = _ := by apply Finset.sum_congr rfl; intro j _; ring

theorem bilinear_normal_form_iff {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] :
    Statements.BilinearNormalFormIff (R := R) (U := U) (V := V) (W := W) := by
  classical
  intro f r
  constructor
  · rintro ⟨L, M, weight, h⟩
    refine ⟨LinearMap.pi L, LinearMap.pi M, Fintype.linearCombination R weight, ?_⟩
    intro x y
    exact h x y
  · rintro ⟨A, B, C, h⟩
    refine ⟨fun j => (LinearMap.proj j).comp A, fun j => (LinearMap.proj j).comp B,
      fun j => C (Pi.single j 1), ?_⟩
    intro x y
    rw [h x y, pi_eq_sum_univ' (fun j => A x j * B y j), map_sum]
    simp only [map_smul, LinearMap.comp_apply, LinearMap.proj_apply]

theorem bilinear_rank_monotone {U : Type v} {V : Type w} {W : Type t}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] :
    Statements.BilinearRankMonotone (R := R) (U := U) (V := V) (W := W) := by
  classical
  intro f m n hmn h
  obtain ⟨L, M, weight, hf⟩ := h
  let L' : Fin n → U →ₗ[R] R := fun j => if hj : j.val < m then L ⟨j.val, hj⟩ else 0
  let M' : Fin n → V →ₗ[R] R := fun j => if hj : j.val < m then M ⟨j.val, hj⟩ else 0
  let w' : Fin n → W := fun j => if hj : j.val < m then weight ⟨j.val, hj⟩ else 0
  let e : Fin m → Fin n := Fin.castLE hmn
  refine ⟨L', M', w', ?_⟩
  intro x y
  rw [hf x y]
  apply Finset.sum_of_injOn e
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun k : Fin n => k.val) he)
  · intro i _
    exact Finset.mem_univ _
  · intro j _ hj
    have hnot : ¬j.val < m := by
      intro hlt
      exact hj ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp only [L', M', w', hnot, dite_false, LinearMap.zero_apply, zero_mul, zero_smul]
  · intro j _
    simp [L', M', w', e]

omit [CommRing R] in
theorem variable_products_le_cost : Statements.VariableProductsLeCost (R := R) (ι := ι) (ο := ο) := by
  intro p
  unfold Program.variableProducts Program.cost
  induction p.code with
  | nil => exact le_rfl
  | cons op code ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    cases op <;> simp only [Instruction.variableProducts, Instruction.cost] <;> omega

end MachineProofs.Arithmetic.Proofs
