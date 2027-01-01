import CDComplexity.Endpoint.Restriction
import CDComplexity.Walsh.Template

/-!
# The remaining Walsh question over a given ring

For a fixed ring with 2 a unit, either multiplication upper bound
at the endpoint is equivalent to the corresponding Walsh bound.
Over ℤ[1/2] this is exactly the FourierUpperBound of the draft.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson Set

universe u

namespace Endpoint

def SharpArithmetic (f : ℕ → ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, (f n:ℝ) ≤ B * 2^n * growth (1/2) n

variable {R : Type u} [CommRing R]

theorem via_fixed {f : ℕ → ℕ} (h : SharpArithmetic f)
    (hfix : ∀ (A : Type u) [CommRing A] [Algebra R A] (n : ℕ) (x : Coordinates A n),
      Steps R (range x) (f n) (range (product n x 1))) :
    ∃ H : ℝ, 0 ≤ H ∧ SharpWalsh R H := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨8*B+5,by positivity,fun n =>
    ⟨_,restrict (fun A _ _ => hfix A (n+2)),shifted B hB n (h (n+2))⟩⟩

theorem via_walsh [Nontrivial R] (h2 : IsUnit (2:R))
    (h : ∃ H : ℝ, 0 ≤ H ∧ SharpWalsh R H) :
    SharpArithmetic (cdArith R) ∧ SharpArithmetic (loopArith R) := by
  obtain ⟨H,hH,h⟩ := h
  obtain ⟨C,hC,hc⟩ := cube_arithmetic_pos.{u} (by norm_num : (0:ℝ) < 1/2)
  have ha := arithmetic_bounds hC hH hc h h2
  have hp : 0 < 4000*(C+H+4) := by positivity
  exact ⟨⟨_,hp,fun n => (ha n).2.1⟩,⟨_,hp,fun n => (ha n).2.2⟩⟩

theorem halves (H : ℝ) : SharpWalsh Halves H ↔ FourierUpperBound (1/2) H := by
  constructor
  · intro h n
    obtain ⟨c,hc,hd⟩ := h n
    have hle : walshCost n ≤ c :=
      Nat.sInf_le (show WalshProgram n c from hc _ _)
    exact (Nat.cast_le.mpr hle).trans hd
  · exact fun h n => ⟨_,fun _ _ _ => walsh_steps Walsh.unit_halves,h n⟩

end Endpoint

open Endpoint
variable {R : Type u} [CommRing R] [Nontrivial R]

theorem cd_sharp_iff_walsh (h2 : IsUnit (2:R)) :
    SharpArithmetic (cdArith R) ↔ ∃ H : ℝ, 0 ≤ H ∧ SharpWalsh R H :=
  ⟨fun h => via_fixed h (fun _ _ _ _ => cd_fixed R), fun h => (via_walsh h2 h).1⟩

theorem loop_sharp_iff_walsh (h2 : IsUnit (2:R)) :
    SharpArithmetic (loopArith R) ↔ ∃ H : ℝ, 0 ≤ H ∧ SharpWalsh R H :=
  ⟨fun h => via_fixed h (fun _ _ _ _ => loop_fixed h2), fun h => (via_walsh h2 h).2⟩

/-- A single sharp bound over the dyadic rationals is necessary and
sufficient for a uniform bound over all rings in the original theorem. -/
theorem sharp_iff_dyadic :
    (∃ B : ℝ, 0 < B ∧ ∀ (R : Type) [CommRing R] [Nontrivial R], IsUnit (2:R) →
      ∀ n : ℕ, let b := B * 2^n * growth (1/2) n
        (cdArith R n : ℝ) ≤ b ∧ (loopArith R n : ℝ) ≤ b) ↔
      ∃ H : ℝ, 0 ≤ H ∧ FourierUpperBound (1/2) H := by
  constructor
  · rintro ⟨B,hB,h⟩
    obtain ⟨H,hH,hf⟩ := (cd_sharp_iff_walsh Walsh.unit_halves).mp
      ⟨B,hB,fun n => (h Halves Walsh.unit_halves n).1⟩
    exact ⟨H,hH,(halves H).mp hf⟩
  · rintro ⟨H,hH,hf⟩
    obtain ⟨C,hC,hc⟩ := cube_arithmetic_pos.{0} (by norm_num : (0:ℝ) < 1/2)
    exact ⟨4000*(C+H+4),by positivity,fun _ _ _ h2 n =>
      (CDComplexity.arithmetic_bounds le_rfl hC hH hc hf h2 n).2⟩

end CDComplexity
