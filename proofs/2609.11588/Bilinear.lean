module

public import specs.«2609.11588».Bilinear
public import proofs.Arithmetic.Bilinear
public import proofs.«2609.11588».Main
public import Mathlib.LinearAlgebra.BilinearMap

/-! Proofs of the actual Cayley--Dickson bilinear decompositions
specified in `specs/2609.11588/Bilinear.lean`. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
universe u v
variable {R : Type u} [CommRing R]

theorem multiplication_bilinear_map : Statements.MultiplicationBilinearMap (R := R) := by
  intro μ n
  refine ⟨LinearMap.mk₂ R (multiply μ n) (add_multiply μ n)
    (fun r x y => smul_multiply μ n r x y) (multiply_add μ n)
    (fun r x y => multiply_smul μ n r x y), ?_⟩
  intro x y
  rfl

theorem multiplication_program_bilinear_rank {S : Type v} [CommRing S] [Algebra R S] :
    Statements.MultiplicationProgramBilinearRank (R := R) S := by
  intro model μ half ρ ρinv π hh hparam hπ n
  obtain ⟨f, hf⟩ := multiplication_bilinear_map μ n
  let p := multiplicationProgram model μ (algebraMap R S half) ρ ρinv π n
  have hsep : p.SeparatedProducts := root_program_separated model μ π n _
    (kernel_program_separated model μ (algebraMap R S half) ρ ρinv n)
  have hc : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change p.run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact multiplication_program_correct model μ half ρ ρinv π hh hparam hπ n input
  have hrank := Arithmetic.Proofs.separated_program_bilinear_rank p f hsep hc
  have hcount : p.variableProducts = 3 * model.dimension ^ 2 * (n - 1) * 2 ^ n + 4 * 2 ^ n := by
    change (rootProgram model μ π n (kernelProgram model μ (algebraMap R S half) ρ ρinv n)).variableProducts = _
    rw [(root_program_correct model μ π n _).2.2, kernel_program_variable_products]
  rw [hcount] at hrank
  simpa only [hf] using hrank

theorem quasilinear_bilinear_complexity {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S] :
    Statements.QuasilinearBilinearComplexity (R := R) S := by
  intro μ htwo hμ hext
  obtain ⟨C_time, C_space, hprograms⟩ := quasilinear_multiplication (S := S) μ htwo hμ hext
  refine ⟨C_time, ?_⟩
  intro n hn
  obtain ⟨p, hc, hs, hcost, _⟩ := hprograms n hn
  obtain ⟨f, hf⟩ := multiplication_bilinear_map μ n
  have hc' : p.Computes (fun input => f (fun i => input (false, i)) (fun i => input (true, i))) := by
    intro input
    change p.run input = f (fun i => input (false, i)) (fun i => input (true, i))
    rw [hf]
    exact hc input
  have hrank := Arithmetic.Proofs.separated_program_bilinear_rank p f hs hc'
  apply Arithmetic.Proofs.bilinear_rank_monotone (multiply μ n) p.variableProducts (C_time * n * 2 ^ n)
    ((Arithmetic.Proofs.variable_products_le_cost p).trans hcost)
  simpa only [hf] using hrank

end MachineProofs.CayleyDickson.Proofs
