import OpenTanuki.Border.Basic
import OpenTanuki.Tensor.Kronecker
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Polynomial.Basic

/-! Degenerations: upper bounds on border rank from families. A family `Q` of tensors
over `F[t]` whose value at `t = 0` is `T`, with a decomposition of length `r` over the
field of rational functions, shows that `T` has border rank at most `r`. The Laurent
form allows the summands to have poles in `t` while their sum has none. Degenerations
add under direct sums and multiply under Kronecker products, and a decomposition is a
constant degeneration. -/

namespace OpenTanuki

variable {F : Type*} [Field F] {m n k m' n' k' r s : ℕ}

namespace Tensor

variable {R S : Type*} [CommRing R] [CommRing S]

theorem directSum_map (f : R →+* S) (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    (fun i j o => f (T.directSum T' i j o)) =
      Tensor.directSum (fun i j o => f (T i j o)) (fun i j o => f (T' i j o)) := by
  funext i j o
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    induction o using Fin.addCases <;> simp [directSum]

theorem kron_map (f : R →+* S) (T : Tensor m n k R) (T' : Tensor m' n' k' R) :
    (fun i j o => f (T.kron T' i j o)) =
      Tensor.kron (fun i j o => f (T i j o)) (fun i j o => f (T' i j o)) := by
  funext i j o
  simp [kron]

end Tensor

/-- A polynomial degeneration of length `r`: a family over `F[t]` with value `T` at zero and a
decomposition of length `r` over `F(t)`. -/
def HasPolynomialDegeneration (T : Tensor m n k F) (r : ℕ) : Prop :=
  ∃ Q : Tensor m n k (Polynomial F),
    (∀ i j o, (Q i j o).eval 0 = T i j o) ∧
    Nonempty (Decomposition (fun i j o => algebraMap (Polynomial F) (FractionRing (Polynomial F))
      (Q i j o)) r)

theorem HasPolynomialDegeneration.borderRankLE {T : Tensor m n k F}
    (h : HasPolynomialDegeneration T r) : BorderRankLE T r := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  have he : (fun i j o => Polynomial.evalRingHom (0 : F) (Q i j o)) = T :=
    funext fun i => funext fun j => funext (hQ i j)
  rw [← he]
  exact borderRankLE_of_specialization Polynomial.C _ (by ext x; simp) _
    (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))) Q d

/-- A Laurent degeneration of length `r`: a family with power series coefficients and constant
term `T`, with a decomposition of length `r` over the Laurent series field. -/
def HasLaurentDegeneration (T : Tensor m n k F) (r : ℕ) : Prop :=
  ∃ Q : Tensor m n k (PowerSeries F),
    (∀ i j o, PowerSeries.constantCoeff (Q i j o) = T i j o) ∧
    Nonempty (Decomposition (fun i j o => HahnSeries.ofPowerSeries ℤ F (Q i j o)) r)

theorem HasLaurentDegeneration.borderRankLE {T : Tensor m n k F}
    (h : HasLaurentDegeneration T r) : BorderRankLE T r := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  have he : (fun i j o => PowerSeries.constantCoeff (Q i j o)) = T :=
    funext fun i => funext fun j => funext (hQ i j)
  rw [← he]
  apply borderRankLE_of_specialization (F := F) (R := PowerSeries F) (L := LaurentSeries F)
    PowerSeries.C PowerSeries.constantCoeff _ (HahnSeries.ofPowerSeries ℤ F)
    HahnSeries.ofPowerSeries_injective Q d
  exact RingHom.ext fun x => PowerSeries.constantCoeff_C x

theorem HasPolynomialDegeneration.borderRank_le {T : Tensor m n k F}
    (h : HasPolynomialDegeneration T r) : borderRank T ≤ r :=
  borderRank_le_iff.mpr h.borderRankLE

theorem HasLaurentDegeneration.borderRank_le {T : Tensor m n k F}
    (h : HasLaurentDegeneration T r) : borderRank T ≤ r :=
  borderRank_le_iff.mpr h.borderRankLE

section Closure

variable {T : Tensor m n k F} {T' : Tensor m' n' k' F}

/-- A decomposition is a constant polynomial degeneration. -/
theorem HasPolynomialDegeneration.of_decomposition (d : Decomposition T r) :
    HasPolynomialDegeneration T r := by
  refine ⟨fun i j o => Polynomial.C (T i j o), fun i j o => Polynomial.eval_C, ⟨?_⟩⟩
  exact d.map ((algebraMap (Polynomial F) (FractionRing (Polynomial F))).comp Polynomial.C)

theorem HasPolynomialDegeneration.directSum (h : HasPolynomialDegeneration T r)
    (h' : HasPolynomialDegeneration T' s) : HasPolynomialDegeneration (T.directSum T') (r + s) := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  obtain ⟨Q', hQ', ⟨d'⟩⟩ := h'
  refine ⟨Q.directSum Q', fun i j o => ?_, ⟨?_⟩⟩
  · have e := congrFun (congrFun (congrFun
      (Tensor.directSum_map (Polynomial.evalRingHom (0 : F)) Q Q') i) j) o
    simp only [Polynomial.coe_evalRingHom] at e
    rw [e]
    congr 1
    · exact funext fun i => funext fun j => funext (hQ i j)
    · exact funext fun i => funext fun j => funext (hQ' i j)
  · rw [Tensor.directSum_map]
    exact d.directSum d'

theorem HasPolynomialDegeneration.kron (h : HasPolynomialDegeneration T r)
    (h' : HasPolynomialDegeneration T' s) : HasPolynomialDegeneration (T.kron T') (r * s) := by
  obtain ⟨Q, hQ, ⟨d⟩⟩ := h
  obtain ⟨Q', hQ', ⟨d'⟩⟩ := h'
  refine ⟨Q.kron Q', fun i j o => ?_, ⟨?_⟩⟩
  · simp [Tensor.kron, hQ, hQ']
  · rw [Tensor.kron_map]
    exact d.kron d'

end Closure

end OpenTanuki
