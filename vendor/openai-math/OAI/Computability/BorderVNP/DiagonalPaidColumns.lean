-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.TransmissionChosenPacket
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.ModelGroundImage
import OAI.Computability.BorderVNP.DiagonalCalendarNativeReaderExists

-- OAI/Computability/BorderVNP/DiagonalPrimeFieldStretch.lean
section

/-! # The profile-shortening hypothesis and the degree-component size in Theorem 3.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate

open Crossing Diagonal Filter MvPolynomial

/-- Normalizing a shortening can increase its terminal multiplicity. Quantifying
over multiplicities gives exactly the paper's existential shortening hypothesis.
The closure over the algebraically closed ground field gives the same minimum
gate count as the geometric closure used by the residue construction. -/
theorem primeFieldStretch_iff_profile (K : Type) [Field K] :
    PrimeFieldStretch K ↔
      (HasProfileShortening (AlgebraicClosure K) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
          groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n))) := by
  simp only [← borderSize_eq_groundBorderSize]
  constructor
  · intro stretch small
    obtain ⟨D,hD,m,hm,identity⟩ := (hasProfileShortening_iff_paid _).mp small
    exact stretch D hD m hm identity
  · intro stretch D hD m hm identity
    exact stretch ((hasProfileShortening_iff_paid _).mpr ⟨D,hD,m,hm,identity⟩)

/-- An installed native column for each paid identity supplies the stretch
lemma with the exponent of the schedule selected for that identity. -/
theorem primeFieldStretch_of_native_columns (K : Type) [Field K] (q : ℕ) [CharP K q]
    (construct : ∀ D ≥ 2, ∀ m > 0, ∀ G : PaidIdentity (AlgebraicClosure K) D m,
      ∃ (ι : Type) (enumeration : Fintype ι) (aux : ι → AlgebraicClosure K) (S : StretchSchedule),
        @NativeColumns (AlgebraicClosure K) _ D m ι enumeration q G aux S) : PrimeFieldStretch K := by
  rintro D hD m hm ⟨G⟩
  obtain ⟨ι,enumeration,aux,S,run⟩ := construct D hD m hm G
  let : Fintype ι := enumeration
  exact ⟨S.σ,S.positive,stretch_of_native_columns q G aux S run (AlgebraicClosure K)⟩

end Rate

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPaidColumns.lean
section

/-! # The signed native columns and the border stretch lemma -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Filter VPVNP

/-- Each fixed shortening gives one schedule for all sufficiently large
lengths, with the original paid scalars and the scalar entries of one cube.
The field chart and its charged reader are supplied after the threshold. -/
theorem paid_native_columns {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K]
    (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q] (hm : 0 < m) :
    ∃ (cube : FixedCube K) (S : StretchSchedule), NativeColumns q G (φ ∘ cube.table) S := by
  obtain ⟨cube,_,S,_,scales,C,p,coeff,A₀,a,B₀,b₀,J,j,b,select⟩ := exists_frozen_execution_calendar G φ q hm
  refine ⟨cube,b.physical,?_⟩
  intro f hf c k
  obtain ⟨addr,pow,lengths⟩ := select 1 f hf c k 1
  filter_upwards [lengths] with n length
  dsimp only
  intro l eqn
  subst n
  obtain ⟨cal,oper⟩ := length
  intro ord common chart
  let : Fact common.p.Prime := ⟨common.prime⟩
  let : Algebra (ZMod common.p) chart.E := ZMod.algebra _ _
  intro _ _ _ reader charged
  let : Fact (8 ≤ (8 : ℕ)) := ⟨le_rfl⟩
  rw [oper.grid.link_eq]
  exact cal.nativeReaderExists oper (by decide) chart reader charged

end Diagonal

namespace ProvedStretch

open Crossing Diagonal Filter MvPolynomial

/-- The algebraic closure of the scalar field satisfies the border stretch
implication for each fixed paid shortening. -/
theorem over_field (K : Type) [Field K] (q : ℕ) [CharP K q] : Rate.PrimeFieldStretch K := by
  apply Rate.primeFieldStretch_of_native_columns K q
  intro D hD m hm G
  let : NeZero D := ⟨by omega⟩
  obtain ⟨cube,S,cols⟩ := paid_native_columns G (algebraMap K (AlgebraicClosure K)) q hm
  exact ⟨Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,inferInstance,
    algebraMap K (AlgebraicClosure K) ∘ cube.table,S,cols⟩

/-- Theorem 3.2 in the ground-field image closure, from the original
profile shortening of Section 3.1. -/
theorem profile (K : Type) [Field K] (q : ℕ) [CharP K q]
    (shortening : HasProfileShortening (AlgebraicClosure K)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
      groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n)) :=
  (Rate.primeFieldStretch_iff_profile K).mp (over_field K q) shortening

/-- The characteristic-zero prime field used in the uniform rate transfer. -/
theorem rational : Rate.PrimeFieldStretch ℚ := over_field ℚ 0

/-- The positive-characteristic prime fields used in the same transfer. -/
theorem prime (p : ℕ) (hp : p.Prime) : letI : Fact p.Prime := ⟨hp⟩; Rate.PrimeFieldStretch (ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  exact over_field (ZMod p) p

end ProvedStretch

end BorderVNP
end Computability
end OAI

end
