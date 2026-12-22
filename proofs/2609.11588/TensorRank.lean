module

public import specs.«2609.11588».TensorRank
public import proofs.Arithmetic.BilinearTensors
public import proofs.«2609.11588».Bilinear
public import proofs.«2609.11588».SharpRank
public import proofs.«2609.11588».SharpFields

/-! Transfer the proved source decompositions to the numerical
rank of the actual standard-basis multiplication tensor. -/

set_option autoImplicit false

public section

namespace MachineProofs.CayleyDickson.Proofs

open Arithmetic
universe u v
variable {R : Type u} [CommRing R]

theorem multiplication_tensor_rank_iff : Statements.MultiplicationTensorRankIff (R := R) := by
  intro μ n r
  obtain ⟨f, hf⟩ := multiplication_bilinear_map μ n
  have hfun : (fun x y => f x y) = multiply μ n := funext (fun x => funext (hf x))
  simpa only [multiplicationTensor, hfun] using Arithmetic.Proofs.bilinear_tensor_rank_iff f r

theorem quasilinear_multiplication_tensor_rank {S : Type v} [CommRing S] [Algebra R S]
    [Module.Finite R S] : Statements.QuasilinearMultiplicationTensorRank (R := R) S := by
  intro μ htwo hμ hcoeff
  obtain ⟨C, hC⟩ := quasilinear_bilinear_complexity (S := S) μ htwo hμ hcoeff
  exact ⟨C, fun n hn => (multiplication_tensor_rank_iff μ n _).mpr (hC n hn)⟩

theorem sharp_multiplication_tensor_source_bound {S : Type v} [CommRing S] [Algebra R S] :
    Statements.SharpMultiplicationTensorSourceBound (R := R) S := by
  intro model unit β hβ formula μ ρ π htwo hμ hρ hπ n hn
  apply (multiplication_tensor_rank_iff μ n _).mpr
  exact sharp_bilinear_source_bound model unit β hβ formula μ ρ π htwo hμ hρ hπ n hn

theorem sharp_one_multiplication_tensor_source_bound {S : Type v} [CommRing S] [Algebra R S] :
    Statements.SharpOneMultiplicationTensorSourceBound (R := R) S := by
  intro model unit β hβ formula μ ρ π₀ π₁ htwo hμ hρ n hn htop
  apply (multiplication_tensor_rank_iff μ n _).mpr
  exact sharp_one_bilinear_source_bound model unit β hβ formula μ ρ π₀ π₁ htwo hμ hρ n hn htop

theorem real_multiplication_tensor_ranks : Statements.RealMultiplicationTensorRanks := by
  intro μ hμ
  obtain ⟨hgeneral, hone⟩ := real_tower_sharp_ranks μ hμ
  constructor
  · intro n hn
    exact (multiplication_tensor_rank_iff μ n _).mpr (hgeneral n hn)
  · intro n hn
    exact (multiplication_tensor_rank_iff μ n _).mpr (hone n hn)

theorem standard_real_multiplication_tensor_rank : Statements.StandardRealMultiplicationTensorRank := by
  intro n hn
  exact (multiplication_tensor_rank_iff (fun _ => (-1 : ℝ)) n _).mpr (standard_real_sharp_rank n hn)

theorem finite_field_multiplication_tensor_ranks (F : Type u) [Field F] [Finite F] :
    Statements.FiniteFieldMultiplicationTensorRanks F := by
  intro hchar μ hμ
  obtain ⟨hgeneral, hone⟩ := finite_field_tower_sharp_ranks F hchar μ hμ
  constructor
  · intro n hn
    exact (multiplication_tensor_rank_iff μ n _).mpr (hgeneral n hn)
  · intro n hn
    exact (multiplication_tensor_rank_iff μ n _).mpr (hone n hn)

theorem standard_finite_field_multiplication_tensor_rank (F : Type u) [Field F] [Finite F] :
    Statements.StandardFiniteFieldMultiplicationTensorRank F := by
  intro hchar n hn
  exact (multiplication_tensor_rank_iff (fun _ => (-1 : F)) n _).mpr
    (standard_finite_field_sharp_rank F hchar n hn)

end MachineProofs.CayleyDickson.Proofs
