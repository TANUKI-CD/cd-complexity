module

public import specs.LoopAlgebras.ScalarSchedule
public import proofs.LoopAlgebras.Schedule
public import proofs.«2609.11588».Main
public import proofs.Arithmetic.CoefficientExtension
public import proofs.Arithmetic.Counts
public import proofs.«2609.11588».Bilinear
public import Mathlib.Tactic

/-! The scalar schedule's zero assignments, prefix register invariant,
actual ordered product decomposition, and uniform resource bounds. -/

set_option autoImplicit false

public section
namespace MachineProofs.LoopAlgebras.Proofs
open Arithmetic Arithmetic.Proofs
universe u
variable {R : Type u} [CommRing R]

theorem standard_cd_resources : Statements.StandardCDResources (R := R) := by
  exact standard_cd_from_general (CayleyDickson.Proofs.quasilinear_multiplication
    (R := R) (S := LoopCoefficientAlgebra R))


omit [CommRing R] in
theorem scalar_product_count : Statements.ScalarProductCount (R := R) := by
  intro n p
  exact (Fintype.card_coe _).trans (product_sites_card p)

theorem scalar_normalization_step : Statements.ScalarNormalizationStep (R := R) := by
  intro n p op state
  cases op <;> simp [scalarInstruction,Instruction.step,Instruction.coefficientStep]

theorem scalar_normalization_prefix : Statements.ScalarNormalizationPrefix (R := R) := by
  intro n p k input
  simp only [Program.prefixState,scalarProgram]
  have h (code : Schedule (Bool × Index n) (Index n ⊕ Fin p.workspace) (Fin p.constantCount)) state :
      (code.map (scalarInstruction p)).foldl (Instruction.step (scalarProgram p).constants) state =
        Schedule.coefficientExecute p.constants (LinearMap.mul R R) code state := by
    induction code generalizing state with
    | nil => rfl
    | cons op code ih =>
      simp only [List.map_cons,List.foldl_cons,Schedule.coefficientExecute]
      rw [← scalar_normalization_step n p op state]
      exact ih _
  rw [← List.map_take]
  exact h _ _

theorem scalar_normalization_correct : Statements.ScalarNormalizationCorrect (R := R) := by
  intro n p hp f hf input
  have he := coefficient_program_correct p hp f hf (LinearMap.mul R R)
    (fun i => input (false,i)) (fun i => input (true,i))
  have initial : Sum.elim (fun j : Bool × Index n =>
      if j.1 then input (true,j.2) else input (false,j.2)) (fun _ : Index n ⊕ Fin p.workspace => 0) =
      Sum.elim input (fun _ => 0) := by
    funext a
    cases a with
    | inl a => rcases a with ⟨b,i⟩; cases b <;> rfl
    | inr a => rfl
  have reconstruction (x y : Index n → R) :
      extendBilinear (LinearMap.mul R R) (fun x y => f x y) x y = f x y := by
    funext o
    conv_rhs => rw [pi_eq_sum_univ' x,pi_eq_sum_univ' y]
    simp only [extendBilinear,LinearMap.mul_apply',map_sum,LinearMap.sum_apply,map_smul,
      LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  funext o
  change (scalarProgram p).prefixState input (scalarProgram p).code.length (.inr (.inl o)) = _
  rw [scalar_normalization_prefix]
  simp only [scalarProgram,List.length_map,List.take_length]
  have he := congrFun he o
  rw [Program.coefficientRun,initial,reconstruction] at he
  exact he

theorem scalar_normalization_separated : Statements.ScalarNormalizationSeparated (R := R) := by
  intro n p hp
  constructor
  · dsimp only [Program.SeparatedProducts,scalarProgram]
    intro k d a b hk
    have hlen : k < p.code.length := by
      have := List.getElem?_eq_some_iff.mp hk
      simpa [scalarProgram] using this.1
    have horig : p.code[k]? = some (.multiply d a b) := by
      rw [List.getElem?_eq_getElem hlen]
      have hn := hk
      change (p.code.map (scalarInstruction p))[k]? = some (.multiply d a b) at hn
      rw [List.getElem?_eq_getElem (by simpa using hlen),List.getElem_map] at hn
      have hn := Option.some.inj hn
      cases hop : p.code[k] <;> simp [hop,scalarInstruction] at hn
      rcases hn with ⟨rfl,rfl,rfl⟩
      rfl
    obtain ⟨L,M,hLM⟩ := hp k d a b horig
    refine ⟨L,M,?_⟩
    intro x y
    have hreg (r) : (scalarProgram p).prefixState (pairedInput x y) k r =
        extendRegister (LinearMap.mul R R) x y (p.registerFunction k r) := by
      rw [scalar_normalization_prefix]
      exact coefficient_prefix_correct p hp (LinearMap.mul R R) x y k (Nat.le_of_lt hlen) r
    have hleft : p.registerFunction k a = fun x _ => L x := by
      funext x y; exact (hLM x y).1
    have hright : p.registerFunction k b = fun _ y => M y := by
      funext x y; exact (hLM x y).2
    have extform (F : (Index n → R) →ₗ[R] R) (x : Index n → R) : extendLinear F x = F x := by
      conv_rhs => rw [pi_eq_sum_univ' x]
      simp [extendLinear,map_sum,map_smul,smul_eq_mul,mul_comm]
    constructor
    · change (scalarProgram p).prefixState (pairedInput x y) k a = _
      rw [hreg,hleft,extend_register_left,extform]
    · change (scalarProgram p).prefixState (pairedInput x y) k b = _
      rw [hreg,hright,extend_register_right,extform]
  · intro d c hc
    obtain ⟨op,_,hop⟩ := List.mem_map.mp hc
    cases op <;> simp only [scalarInstruction,reduceCtorEq] at hop
    obtain ⟨rfl,rfl⟩ := hop
    simp

theorem scalar_normalization_counts : Statements.ScalarNormalizationCounts (R := R) := by
  intro n p
  have hc (op) : (scalarInstruction p op).cost = op.cost := by cases op <;> rfl
  have hm (op) : (scalarInstruction p op).variableProducts = op.variableProducts := by cases op <;> rfl
  simp [scalarProgram,Program.cost,Program.variableProducts,List.map_map,Function.comp_def,hc,hm,Program.auxiliaryStorage,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem scalar_register_invariant : Statements.ScalarRegisterInvariant (R := R) := by
  intro n p hz k hk
  induction k with
  | zero =>
    intro r
    cases r with
    | inl j =>
      exact Submodule.subset_span (Or.inl ⟨j,rfl⟩)
    | inr r => exact (scalarRegisterSpan p).zero_mem
  | succ k ih =>
    have hlt : k < p.code.length := by omega
    have ih := ih (by omega)
    intro r
    have hs : p.registerFunction (k+1) r = fun x y =>
        Instruction.step p.constants (fun a => p.registerFunction k a x y) p.code[k] r := by
      funext x y
      exact congrFun (program_prefix_successor p k hlt (pairedInput x y)) r
    rw [hs]
    have hprod : p.productFunction ⟨k,hlt⟩ ∈ scalarRegisterSpan p :=
      Submodule.subset_span (Or.inr ⟨⟨k,hlt⟩,rfl⟩)
    cases hop : p.code[k] with
    | constant d c =>
      have hc := hz d c (by rw [← hop]; exact List.getElem_mem hlt)
      by_cases hr : r = .inr d
      · subst r
        simp only [Instruction.step,Function.update_self,hc]
        exact (scalarRegisterSpan p).zero_mem
      · simpa [Instruction.step,Function.update_apply,hr] using ih r
    | copy d a =>
      by_cases hr : r = .inr d
      · subst r; simpa [Instruction.step] using ih a
      · simpa [Instruction.step,Function.update_apply,hr] using ih r
    | add d a b =>
      by_cases hr : r = .inr d
      · subst r; simpa [Instruction.step,Pi.add_def] using (scalarRegisterSpan p).add_mem (ih a) (ih b)
      · simpa [Instruction.step,Function.update_apply,hr] using ih r
    | subtract d a b =>
      by_cases hr : r = .inr d
      · subst r; simpa [Instruction.step,Pi.sub_def] using (scalarRegisterSpan p).sub_mem (ih a) (ih b)
      · simpa [Instruction.step,Function.update_apply,hr] using ih r
    | scale d c a =>
      by_cases hr : r = .inr d
      · subst r; simpa [Instruction.step,Pi.smul_def,smul_eq_mul] using (scalarRegisterSpan p).smul_mem (p.constants c) (ih a)
      · simpa [Instruction.step,Function.update_apply,hr] using ih r
    | multiply d a b =>
      by_cases hr : r = .inr d
      · subst r
        simpa [Instruction.step,Program.productFunction,Instruction.productFunction,hop] using hprod
      · simpa [Instruction.step,Function.update_apply,hr] using ih r

theorem scalar_schedule_contract_correct : Statements.ScalarScheduleContractCorrect (R := R) := by
  classical
  intro n p hz hp hc
  refine ⟨hz,hp,scalar_register_invariant n p hz,?_⟩
  have forms := product_function_separated p hp
  choose L M hLM using forms
  have outputs : ∀ o : Index n, ∃ c : p.productSites → R,
      ∑ k, c k • (fun x y => L k x * M k y) =
        (fun x y => CayleyDickson.multiply (fun _ => (-1 : R)) n x y o) := by
    intro o
    have hs := prefix_mixed_span p p.code.length le_rfl (.inr (.inl o))
    have he : p.registerFunction p.code.length (.inr (.inl o)) =
        fun x y => CayleyDickson.multiply (fun _ => (-1 : R)) n x y o := by
      funext x y
      exact congrFun (hc (pairedInput x y)) o
    obtain ⟨f,hf⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : R)) n
    have hm : mixedDifference (fun x y => CayleyDickson.multiply (fun _ => (-1 : R)) n x y o) =
        (fun x y => CayleyDickson.multiply (fun _ => (-1 : R)) n x y o) := by
      simp_rw [← hf]
      funext x y
      simp [mixedDifference]
    rw [he,hm] at hs
    have hgens : (fun k : p.productSites => mixedDifference (p.productFunction k.val)) =
        (fun k => fun x y => L k x * M k y) := by
      funext k
      rw [hLM,mixed_difference_product]
    change _ ∈ Submodule.span R (Set.range _) at hs
    rw [hgens] at hs
    exact (Submodule.mem_span_range_iff_exists_fun _).mp hs
  choose c hcoeff using outputs
  refine ⟨L,M,(fun k o => c o k),hLM,?_⟩
  intro x y
  funext o
  have he := congrFun (congrFun (hcoeff o) x) y
  simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he.symm

theorem standard_scalar_schedules : Statements.StandardScalarSchedules (R := R) := by
  intro htwo
  obtain ⟨Ct,Cs,h⟩ := standard_cd_resources (R := R) htwo
  refine ⟨Ct,Cs+1,?_⟩
  intro n hn
  obtain ⟨p,hp,hsep,ht,hs⟩ := h n hn
  obtain ⟨f,hf⟩ := CayleyDickson.Proofs.multiplication_bilinear_map (fun _ => (-1 : R)) n
  have hpf : p.Computes (fun input => f (fun i => input (false,i)) (fun i => input (true,i))) := by
    simpa only [hf] using hp
  have hc : (scalarProgram p).Computes (fun input => CayleyDickson.multiply (fun _ => (-1 : R)) n
      (fun i => input (false,i)) (fun i => input (true,i))) := by
    simpa only [hf] using scalar_normalization_correct n p hsep f hpf
  obtain ⟨hsep,hzero⟩ := scalar_normalization_separated n p hsep
  refine ⟨scalarProgram p,hc,scalar_schedule_contract_correct n _ hzero hsep hc,?_,?_⟩
  · simpa only [(scalar_normalization_counts n p).1] using ht
  · rw [(scalar_normalization_counts n p).2.2]
    have : 0 < 2^n := pow_pos (by decide) n
    nlinarith

end MachineProofs.LoopAlgebras.Proofs
