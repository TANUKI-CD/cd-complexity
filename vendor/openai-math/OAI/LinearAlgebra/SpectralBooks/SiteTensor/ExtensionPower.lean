-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

-- OAI/LinearAlgebra/SpectralBooks/RawPriceTransport.lean
section

/-! # Transport and collapse for an actual spectral point

A move of one index uses one wire of the appropriate dimension. Adding such
moves gives the transport inequality for any two placements in the finite
site set. Moving indices across wires of price zero preserves the price.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Binary wire distance in the placement supplied by a scaled spectral point. -/
def rawWireDistance (s t : J) : ℝ :=
  rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group ![s, t])

theorem rawWireDistance_symm (s t : J) : rawWireDistance φ c s t = rawWireDistance φ c t s := by
  unfold rawWireDistance rawLogPrice
  rw [ofRaw_eq_iff.mpr (Raw.grouped_wire_symm K (Fin 2) s t)]

private theorem diagonal_pair_ne_zero (D : Type) [Fintype D] [Nonempty D] :
    (Raw.diagonal (Fin 2) K D).coeff ≠ 0 := by
  classical
  let d := Classical.arbitrary D
  intro hzero
  have h := congrFun hzero (fun _ => d)
  have he (a : D) : (fun _ : Fin 2 => d) = (fun _ => a) ↔ d = a :=
    ⟨fun h => congrFun h 0, by rintro rfl; rfl⟩
  change (Raw.diagonal (Fin 2) K D).coeff (fun _ => d) = (0 : K) at h
  simp [Raw.diagonal, he] at h

omit [Nonempty J] in
/-- At a single occupied site the tensor is an ordinary vector, supplied by a
local map from the one-dimensional unit. -/
theorem Raw.group_const_restricts_one (T : Raw.{0} I K) (s : J) :
    (T.group (fun _ => s)).Restricts (Raw.one J K) := by
  classical
  let M (j : J) (b : (T.group (fun _ => s)).Leg j) (_ : (Raw.one J K).Leg j) : K :=
    if h : s = j then T.coeff (fun i => b ⟨i, h⟩) else 1
  refine ⟨M, fun x => ?_⟩
  let (j : J) : Unique ((Raw.one J K).Leg j) := inferInstanceAs (Unique PUnit)
  rw [Fintype.sum_unique]
  change T.coeff (fun i => x s ⟨i, rfl⟩) = 1 * ∏ j, M j (x j) PUnit.unit
  rw [one_mul, Finset.prod_eq_single s]
  · simp [M]
  · intro j _ hj
    simp [M, Ne.symm hj]
  · simp

/-- A placement with all indices at one point has price zero. -/
theorem rawLogPrice_const (hc : 0 ≤ c) (T : Raw.{0} I K) (s : J) :
    rawLogPrice φ c (T.group (fun _ => s)) = 0 := by
  apply le_antisymm _ (rawLogPrice_nonneg φ hc _)
  have h := rawLogPrice_mono φ hc (T.group_const_restricts_one s)
  simpa [rawLogPrice, φ.property.2.1] using h

@[simp] theorem rawWireDistance_self (hc : 0 ≤ c) (s : J) : rawWireDistance φ c s s = 0 := by
  have h : (![s, s] : Fin 2 → J) = fun _ => s := by funext i; fin_cases i <;> rfl
  simpa only [rawWireDistance, h] using rawLogPrice_const φ c hc (Raw.diagonal (Fin 2) K (Fin 2)) s

/-- The price increase under one move is bounded by the binary wire distance
times the base-two logarithm of the transported local dimension. -/
theorem rawLogPrice_move_le (hc : 0 ≤ c) (T : Raw.{0} I K) (hT : T.coeff ≠ 0)
    (a b : I → J) (i : I) (hagree : ∀ j, j ≠ i → a j = b j) :
    rawLogPrice φ c (T.group b) ≤ rawLogPrice φ c (T.group a) +
      rawWireDistance φ c (a i) (b i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  classical
  obtain ⟨x, _⟩ : ∃ x, T.coeff x ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let : Nonempty (T.Leg i) := ⟨x i⟩
  let f := ![a i, b i]
  have hd := ((Raw.diagonal (Fin 2) K (T.Leg i)).group_ne_zero_iff f).mpr
    (diagonal_pair_ne_zero (K := K) (T.Leg i))
  have h := rawLogPrice_mono φ hc (Raw.move_restricts_with_wire T a b i hagree)
  rw [rawLogPrice_mul φ c _ _ ((T.group_ne_zero_iff a).mpr hT) hd,
    rawLogPrice_group_diagonal] at h
  exact h

/-- Transporting one end of a binary wire through a third site gives the
triangle inequality for its price. -/
theorem rawWireDistance_triangle (hc : 0 ≤ c) (s t u : J) :
    rawWireDistance φ c s u ≤ rawWireDistance φ c s t + rawWireDistance φ c t u := by
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have h := rawLogPrice_move_le φ c hc W (diagonal_pair_ne_zero (Fin 2))
    ![s, t] ![s, u] 1 (by intro i hi; fin_cases i <;> simp_all)
  simpa [W, rawWireDistance, Raw.diagonal, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    using h

/-- The transport inequality from the preliminaries, derived from local linear maps. -/
theorem rawLogPrice_transport (hc : 0 ≤ c) (T : Raw.{0} I K) (x y : I → J) :
    |rawLogPrice φ c (T.group x) - rawLogPrice φ c (T.group y)| ≤
      ∑ i, rawWireDistance φ c (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  by_cases hT : T.coeff = 0
  · have h (a : I → J) : (T.group a).coeff = 0 := funext fun y => congrFun hT _
    rw [rawLogPrice_zero φ c _ (h x), rawLogPrice_zero φ c _ (h y), sub_self, abs_zero]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (rawLogPrice_nonneg φ hc _)
    rcases (Fintype.card (T.Leg i)).eq_zero_or_pos with hi | hi
    · simp [hi]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hi)
  · exact abs_price_sub_le_transport _ _ _ (rawWireDistance_symm φ c)
      (rawLogPrice_move_le φ c hc T hT) x y

/-- Regrouping any number of indices over zero-distance pairs preserves their price. -/
theorem rawLogPrice_eq_of_collapsed (hc : 0 ≤ c) (T : Raw.{0} I K) (x y : I → J)
    (h : ∀ i, rawWireDistance φ c (x i) (y i) = 0) :
    rawLogPrice φ c (T.group x) = rawLogPrice φ c (T.group y) := by
  have ht := rawLogPrice_transport φ c hc T x y
  simpa [h, sub_eq_zero] using ht

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/FinitePlacementDiameter.lean
section

/-! # Wire distance is bounded by the price of a diagonal

A grouped diagonal distributes one common basis label to every recipient.
Projecting, or copying, the local basis indices restricts this tensor to any
list of recipients selected from the original placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical

variable {H I J : Type} {K : Type*} [Fintype H] [Fintype I] [Fintype J]

omit [Fintype J] in
private theorem grouped_diagonal_coeff [CommSemiring K] (σ : I → J) (D : Type) [Fintype D] :
    ((Raw.diagonal I K D).group σ).coeff =
      pushCoeff (fun d (j : J) (_ : {i // σ i = j}) ↦ d) (fun _ : D ↦ (1 : K)) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  change (if (fun i ↦ x (σ i) ⟨i, rfl⟩) = (fun _ ↦ d) then 1 else 0) =
    (if (fun _ _ ↦ d) = x then 1 else 0)
  congr 1
  apply propext
  constructor
  · intro hx
    funext j p
    obtain ⟨i, rfl⟩ := p
    exact (congrFun hx i).symm
  · intro hx
    funext i
    exact (congrFun (congrFun hx (σ i)) ⟨i, rfl⟩).symm

/-- A list of recipients, with repetitions allowed, receives a common label
by selecting basis indices independently at each occupied site. -/
theorem Raw.group_diagonal_restricts_of_comp [CommSemiring K] (σ : I → J) (f : H → I)
    (D : Type) [Fintype D] :
    ((diagonal H K D).group (σ ∘ f)).Restricts ((diagonal I K D).group σ) := by
  let crop (j : J) (a : {i // σ i = j} → D) (p : {h // (σ ∘ f) h = j}) : D :=
    a ⟨f p.val, p.property⟩
  have h := pushCoeff_restricts crop ((diagonal I K D).group σ).coeff
  change Crossing.IsRestriction _ _
  have he : ((diagonal H K D).group (σ ∘ f)).coeff =
      pushCoeff (fun x j ↦ crop j (x j)) ((diagonal I K D).group σ).coeff := by
    rw [grouped_diagonal_coeff, grouped_diagonal_coeff]
    erw [pushCoeff_comp]
    rfl
  rw [he]
  exact h

/-- The binary diagonal of an entire placement dominates the wire between
any two of its sites. -/
theorem rawWireDistance_le_group_diagonal [Field K] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {c : ℝ} (hc : 0 ≤ c) (x : I → J) (i j : I) :
    rawWireDistance φ c (x i) (x j) ≤ rawLogPrice φ c ((Raw.diagonal I K (Fin 2)).group x) := by
  have hf : x ∘ ![i, j] = ![x i, x j] := by funext k; fin_cases k <;> rfl
  simpa only [rawWireDistance, hf] using
    rawLogPrice_mono φ hc (Raw.group_diagonal_restricts_of_comp x ![i, j] (Fin 2))

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CopyLabelOneShot.lean
section

/-! # Spectral estimate for a single shared-label degeneration -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped Classical NNReal

variable {I : Type} [Fintype I] [Nonempty I] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ)

omit [Fintype I] [Nonempty I] in
private theorem Raw.grouped_label_ne_zero {D H : Type} [Fintype D] [Fintype H]
    [Nonempty H] [Nonempty D] (σ : H → I) : ((Raw.diagonal H K D).group σ).coeff ≠ 0 := by
  apply ((Raw.diagonal H K D).group_ne_zero_iff σ).mpr
  let d := Classical.arbitrary D
  intro hh
  have hd := congrFun hh (fun _ => d)
  change (Raw.diagonal H K D).coeff (fun _ => d) = (0 : K) at hd
  have he (a : D) : (fun _ : H => d) = (fun _ => a) ↔ d = a :=
    ⟨fun h => congrFun h (Classical.arbitrary H), by rintro rfl; rfl⟩
  simp [Raw.diagonal, he] at hd

/-- Zariski closure of local restrictions is monotone for the log price. -/
theorem rawLogPrice_le_of_restrictionClosure (hc : 0 ≤ c) {X Y : Raw.{0} I K}
    (h : X.coeff ∈ affineZariskiClosure {S | Crossing.IsRestriction S Y.coeff}) :
    rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc Y
  apply logPrice_le_of_mem_closure φ h hX hc
  intro U hU _
  exact rawLogPrice_mono φ hc (X := ⟨X.Leg, X.finiteLeg, U⟩) (Y := Y) hU

/-- A diagonal of width `4(q-1)+1` pays for the copy and returns an
independent wire of width `q`. -/
theorem rawLogPrice_copy_one_shot [Infinite K] (hc : 0 ≤ c) (T : Raw.{0} I K)
    (σ : Fin 3 → I) {q : ℕ} (hq : 0 < q)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun x => hA (x (σ 0)))) +
      rawWireDistance φ c (σ 0) (σ 1) * Real.logb 2 q ≤ rawLogPrice φ c T +
      rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) *
        Real.logb 2 (4 * (q - 1) + 1 : ℕ) := by
  let : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let L := 4 * (q - 1) + 1
  let w := ![σ 0, σ 1]
  let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _)
  have h := rawLogPrice_le_of_restrictionClosure φ c hc (T.copyOutput_mem_closure σ hA hB hmatch)
  have e := ofRaw_eq_iff.mpr (T.copyOutput_equivalent σ hA)
  have ep := congrArg (fun x : TensorClass I K => c * Real.logb 2 (φ.val x : ℝ)) e
  change rawLogPrice φ c (T.copyOutput σ hA) = rawLogPrice φ c _ at ep
  rw [ep, rawLogPrice_mul φ c _ _ ((T.appendLabel_nonzero_iff ..).mpr hT)
    (Raw.grouped_label_ne_zero w), rawLogPrice_mul φ c T _ hT (Raw.grouped_label_ne_zero σ),
    rawLogPrice_group_diagonal φ w c (α := Fin q),
    rawLogPrice_group_diagonal φ σ c (α := Fin L), Fintype.card_fin, Fintype.card_fin] at h
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GeometricRestriction.lean
section

/-! # Ground-field spectral values respect geometric border restriction

In a tensor power of fixed format the matrix-entry profiles give polynomially
many restrictions defined over the ground field. Their linear span contains
the powers of all restrictions over the extension field and consequently
of their Zariski closure. Descending span membership and taking powers
bounds the value at each individual spectral point of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped NNReal

universe v

variable {I K E : Type*} [Fintype I] [Nonempty I] [Field K] [Field E] [Algebra K E]
    {A B : I → Type v} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [Nonempty I] in
/-- The power of a geometric degeneration of `S` belongs to the ground-field
span of the profile restrictions in every degree. -/
theorem groupedPower_mem_span_of_geometric_restriction (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) (n : ℕ) :
    groupedPower n T ∈ Submodule.span K (Set.range (profileRestriction (B := B) n S)) := by
  classical
  apply mem_span_of_map_mem_span (E := E)
  let U := Submodule.span E (Set.range (fun p : RestrictionProfile A B n ↦
    fun x ↦ algebraMap K E (profileRestriction n S p x)))
  let f (b : ∀ i, Fin n → B i) : MvPolynomial (∀ i, B i) E := ∏ j, MvPolynomial.X (fun i ↦ b i j)
  have hmap : Set.MapsTo (fun Y w ↦ MvPolynomial.eval Y (f w))
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))} (U : Set _) := by
    intro Y hY
    have heval : (fun w ↦ MvPolynomial.eval Y (f w)) = groupedPower n Y := by
      funext w
      simp [f, groupedPower, coordinatePower]
    change (fun w ↦ MvPolynomial.eval Y (f w)) ∈ U
    rw [heval]
    exact groupedPower_mem_span_profileRestrictions n S hY
  have hh := mapsTo_affineZariskiClosure_of_polynomial f hmap hTS
  simpa [affineZariskiClosure_submodule, groupedPower, coordinatePower, f, U] using hh

/-- If a tensor belongs after scalar extension to the Zariski closure of the
sitewise linear restrictions of another tensor, its value at every spectral
point of the ground field is bounded by the value of the source. -/
theorem coeffValue_le_of_geometric_restriction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (T : (∀ i, B i) → K) (S : (∀ i, A i) → K)
    (hTS : (fun b ↦ algebraMap K E (T b)) ∈ affineZariskiClosure
      {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K E (S a))}) :
    coeffValue φ T ≤ coeffValue φ S := by
  classical
  apply nnreal_le_of_pow_le_polynomial_mul_pow (Fintype.card (Σ i, B i × A i))
  intro n _
  have hb (p : RestrictionProfile A B n) :
      coeffValue φ (profileRestriction n S p) ≤ coeffValue φ S ^ n := by
    rw [← coeffValue_groupedPower φ n S]
    exact φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (profileRestriction_restricts n S p))
  have ht := coeffValue_span_le φ (profileRestriction n S)
    (groupedPower_mem_span_of_geometric_restriction T S hTS n) hb
  simpa [RestrictionProfile, coeffValue_groupedPower] using ht

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TriangleAPDegeneration.lean
section

/-! # Specializing the wire triangle to arithmetic-progression support

The square `(i - 2j + k)²` splits into three integer weights, each depending
only on the two edge labels at one site. The local Laurent weights give a
polynomial path on the support of the triangle tensor. Its value at zero
retains exactly the arithmetic progressions, in every characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Polynomial

section

open scoped Classical

/-- For a sum of coordinate basis tensors, locally additive integer weights
with nonnegative total on each term specialize to the terms of total weight zero. -/
theorem basisTensor_zeroWeight_mem_closure (K : Type*) [Field K] [Infinite K]
    {I J : Type*} [Fintype I] [Fintype J] {A : I → Type*} [∀ i, Fintype (A i)]
    (a : J → ∀ i, A i) (w : ∀ i, A i → ℤ) (hw : ∀ j, 0 ≤ ∑ i, w i (a j i)) :
    (fun x ↦ ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
  classical
  let e (j : J) : ℤ := ∑ i, w i (a j i)
  let P (x : ∀ i, A i) : K[X] := ∑ j, if x = a j then X ^ (e j).toNat else 0
  have ht (t : K) (ht : t ≠ 0) : (fun x ↦ (P x).eval t) ∈
      {Y | Crossing.IsRestriction Y (Crossing.basisTensor (F := K) a)} := by
    apply (Crossing.restriction_basisTensor_iff _ _).mpr
    refine ⟨fun i b c ↦ if b = c then t ^ w i c else 0, fun x ↦ ?_⟩
    simp only [P, Polynomial.eval_finsetSum, Fintype.prod_ite_zero]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x = a j
    · subst x
      simp only [ite_true, eval_X_pow, ← zpow_natCast, e, Int.toNat_of_nonneg (hw j)]
      rw [ite_eq_left_of_eq_true _ _ (propext ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩)]
      exact Finset.induction_on (motive := fun s ↦ t ^ (∑ i ∈ s, w i (a j i)) =
        ∏ i ∈ s, t ^ w i (a j i)) Finset.univ (by simp) (fun i s hi ih ↦ by
          simp [hi, zpow_add₀ ht, ih])
    · simp [h, ← funext_iff]
  have hzero (x : ∀ i, A i) : (P x).eval 0 =
      ∑ j, if x = a j ∧ ∑ i, w i (a j i) = 0 then 1 else 0 := by
    simp only [P, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x = a j
    · by_cases he : e j = 0
      · have he' : ∑ i, w i (a j i) = 0 := he
        simp [hx, he, he']
      · have hpos : (e j).toNat ≠ 0 := by have hh := hw j; change 0 ≤ e j at hh; omega
        simp [hx, zero_pow hpos, ← show e j = ∑ i, w i (a j i) from rfl, he]
    · simp [hx]
  rw [← funext hzero]
  exact polynomialCurve_zero_mem_affineZariskiClosure P ht

/-- The three weights sum to a square on every term of the triangle tensor. -/
private def triangleAPWeight (q : ℕ) : Fin 3 → Fin q × Fin q → ℤ :=
  ![fun x ↦ ((x.1.val : ℤ) - 2 * x.2.val) ^ 2,
    fun x ↦ (x.2.val : ℤ) ^ 2 - 4 * x.1.val * x.2.val,
    fun x ↦ 2 * (x.1.val : ℤ) * x.2.val]

private theorem triangleAPWeight_sum {q : ℕ} (s : Fin q × Fin q × Fin q) :
    ∑ i, triangleAPWeight q i (triangleWireTerm q s i) =
      ((s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val) ^ 2 := by
  rw [Fin.sum_univ_three]
  change ((s.1.val : ℤ) - 2 * s.2.1.val) ^ 2 +
    ((s.2.2.val : ℤ) ^ 2 - 4 * s.2.1.val * s.2.2.val) +
    2 * (s.2.2.val : ℤ) * s.1.val = _
  ring

/-- The AP tensor belongs to the restriction closure of the wire triangle. -/
theorem triangleAPTensor_mem_restrictionClosure (K : Type*) [Field K] [Infinite K] (q : ℕ) :
    triangleAPTensor K q ∈ affineZariskiClosure {Y | Crossing.IsRestriction Y
      (Crossing.basisTensor (F := K) (triangleWireTerm q))} := by
  have h := basisTensor_zeroWeight_mem_closure K (triangleWireTerm q) (triangleAPWeight q)
    (fun j ↦ triangleAPWeight_sum j ▸ sq_nonneg _)
  convert h using 1
  funext x
  simp [triangleAPTensor, triangleAPWeight_sum]

/-- This comparison is valid for every spectral point of the original field,
including finite fields, by descent from the algebraic closure. -/
theorem triangleAPTensor_value_le_wire (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop)) :
    SiteTensor.coeffValue φ (triangleAPTensor K q) ≤ SiteTensor.coeffValue φ
      (Crossing.basisTensor (F := K) (triangleWireTerm q)) := by
  apply SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K)
  have ht : (fun b ↦ algebraMap K (AlgebraicClosure K) (triangleAPTensor K q b)) =
      triangleAPTensor (AlgebraicClosure K) q := by
    funext b
    simp [triangleAPTensor]
  have hs : (fun b ↦ algebraMap K (AlgebraicClosure K) (Crossing.basisTensor (triangleWireTerm q) b)) =
      Crossing.basisTensor (F := AlgebraicClosure K) (triangleWireTerm q) := by
    funext b
    simp [Crossing.basisTensor]
  rw [ht, hs]
  exact triangleAPTensor_mem_restrictionClosure (AlgebraicClosure K) q

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TriangleAPComparison.lean
section

/-! # The comparison between the triangle of wires and the common pair of labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

/-- The pair diagonal is a degeneration of the triangle of wires of dimension `2r`. -/
theorem diagonal_mem_triangleWireClosure (K : Type*) [Field K] [Infinite K] (r : ℕ) :
    (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y
        (Crossing.basisTensor (F := K) (triangleWireTerm (2*r)))} :=
  mem_restrictionClosure_of_isRestriction (diagonal_restricts_triangleAPTensor K r)
    (triangleAPTensor_mem_restrictionClosure K (2*r))

/-- Each ground-field spectral point values the common pair of labels at most
as highly as the three wires of twice the label dimension. -/
theorem triangleDiagonal_value_le (K : Type*) [Field K] (r : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2*r))) :=
  (φ.2.2.2.2.2 _ _ (show ofCoeffs (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
    ofCoeffs (triangleAPTensor K (2*r)) from diagonal_restricts_triangleAPTensor K r)).trans
    (triangleAPTensor_value_le_wire K (2*r) φ)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DiagonalMonotonicity.lean
section

/-! # Monotonicity under adjoining sites

To forget some recipients of a common label, locally forget the corresponding
basis indices. The restriction inequality at a point on the larger site set then
compares the two diagonal prices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

open SiteTensor

namespace SpectralPlacementPrices

variable {K : Type*} {X : Type} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- The price of a binary diagonal is monotone in its finite set of recipients. -/
theorem diagonal_mono : Monotone P.diagonal := by
  intro S T hST
  by_cases he : S = ∅
  · subst S
    rw [P.diagonal_empty]
    exact P.diagonal_nonneg T
  have hS := Finset.nonempty_iff_ne_empty.mpr he
  have hT := hS.mono hST
  cases subsingleton_or_nontrivial T with
  | inl hs =>
    obtain ⟨s, hsS⟩ := hS
    have hTS : T ⊆ S := fun t ht ↦ by
      have hts : t = s := congrArg Subtype.val (Subsingleton.elim (⟨t, ht⟩ : T) ⟨s,hST hsS⟩)
      exact hts.symm ▸ hsS
    rw [Finset.Subset.antisymm hST hTS]
  | inr hnt =>
    let e : T ↪ X := Function.Embedding.subtype _
    let U : Finset T := Finset.univ.filter (fun i ↦ i.val ∈ S)
    have hU : U.Nonempty := by
      obtain ⟨x,hx⟩ := hS
      exact ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
    have hUS : U.map e = S := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
        exact (Finset.mem_filter.mp hi).2
      · exact fun hx ↦ Finset.mem_map.mpr ⟨⟨x,hST hx⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hx⟩, rfl⟩
    have hUT : (Finset.univ : Finset T).map e = T := by ext; simp [e]
    obtain ⟨φ, c, hc, hm⟩ := P.exists_point_diagonal_map e
    have hle := rawLogPrice_mono φ hc
      (Raw.maskDiagonal_restricts_of_subset (K := K) (Finset.subset_univ U) (Fin 2))
    change c * Real.logb 2 _ ≤ c * Real.logb 2 _ at hle
    rw [← hm U hU, ← hm Finset.univ Finset.univ_nonempty, hUS, hUT] at hle
    exact hle

end SpectralPlacementPrices

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/Book.lean
section

/-!
# The metric of the three-page book

The positive coordinate axes in three-dimensional ℓ¹ realize the metric
tripod. Taking its Euclidean metric product with the spine identifies the
three copies of the spine. We compute the distances used for the three tips
and the two base points in the finite-rank argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open WithLp
open scoped NNReal

/-- The three positive coordinate rays, with their common origin and path metric. -/
abbrev Tripod :=
  {x : PiLp 1 (fun _ : Fin 3 => ℝ) // ∃ (i : Fin 3) (r : ℝ≥0), x = PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ)}

/-- The point at height `r` on arm `i`. -/
def tripodPoint (i : Fin 3) (r : ℝ≥0) : Tripod :=
  ⟨PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ), i, r, rfl⟩

theorem tripodPoint_zero (i j : Fin 3) : tripodPoint i 0 = tripodPoint j 0 := by
  apply Subtype.ext
  change PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (0 : ℝ) = PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (0 : ℝ)
  apply PiLp.ext
  intro k
  simp [PiLp.single_apply]

theorem tripod_dist_same (i : Fin 3) (r s : ℝ≥0) :
    dist (tripodPoint i r) (tripodPoint i s) = |(r : ℝ) - s| := by
  exact PiLp.dist_single_same 1 (fun _ : Fin 3 => ℝ) i (r : ℝ) (s : ℝ)

theorem tripod_dist_of_ne {i j : Fin 3} (hij : i ≠ j) (r s : ℝ≥0) :
    dist (tripodPoint i r) (tripodPoint j s) = (r : ℝ) + s := by
  change dist (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ) : PiLp 1 (fun _ : Fin 3 => ℝ))
    (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (s : ℝ)) = _
  rw [PiLp.dist_eq_of_L1]
  have h (k : Fin 3) : dist (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ) k) (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 j (s : ℝ) k) =
      (if k = i then (r : ℝ) else 0) + (if k = j then (s : ℝ) else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    · by_cases hj : k = j
      · subst k
        simp [hi, Real.dist_eq]
      · simp [hi, hj]
  simp_rw [h]
  simp [Finset.sum_add_distrib]

/-- The book with spine `E`. For Euclidean `E` this has the Euclidean product metric. -/
abbrev Book (E : Type*) := WithLp 2 (Tripod × E)

/-- Page coordinates. Height zero gives the same point in every page. -/
def bookPoint {E : Type*} (i : Fin 3) (r : ℝ≥0) (p : E) : Book E :=
  toLp 2 (tripodPoint i r, p)

theorem bookPoint_zero {E : Type*} (i j : Fin 3) (p : E) :
    bookPoint i 0 p = bookPoint j 0 p := by
  simp only [bookPoint, tripodPoint_zero i j]

theorem book_dist {E : Type*} [PseudoMetricSpace E] (i j : Fin 3) (r s : ℝ≥0) (p q : E) :
    dist (bookPoint i r p) (bookPoint j s q) =
      Real.sqrt ((if i = j then |(r : ℝ) - s| else (r : ℝ) + s) ^ 2 + dist p q ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  change (dist (tripodPoint i r) (tripodPoint j s) ^ (2 : ENNReal).toReal +
      dist p q ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal) = _
  rw [Real.sqrt_eq_rpow]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  by_cases h : i = j
  · subst j
    simp [tripod_dist_same]
  · simp [h, tripod_dist_of_ne h]

theorem book_dist_distinct_tips {E : Type*} [PseudoMetricSpace E] {i j : Fin 3}
    (hij : i ≠ j) (r s : ℝ≥0) (p : E) :
    dist (bookPoint i r p) (bookPoint j s p) = (r : ℝ) + s := by
  rw [book_dist]
  simp only [ite_eq_right_iff.mpr (fun h => (hij h).elim), dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq (add_nonneg r.2 s.2)

/-- The Euclidean triangle with spine endpoints at ±1 and a tip of height `r`
has half-perimeter `1 + √(1 + r²)`. -/
theorem book_triangle_half_perimeter (i : Fin 3) (r : ℝ≥0) :
    (dist (bookPoint i 0 (-1 : ℝ)) (bookPoint i 0 1) +
      dist (bookPoint i 0 (1 : ℝ)) (bookPoint i r 0) +
      dist (bookPoint i r (0 : ℝ)) (bookPoint i 0 (-1))) / 2 =
      1 + Real.sqrt (1 + (r : ℝ) ^ 2) := by
  simp only [book_dist, ite_true, eq_self, NNReal.coe_zero, sub_zero, zero_sub, abs_neg,
    NNReal.abs_eq, Real.dist_eq]
  norm_num [add_comm]
  ring

/-- The signed-height chart through pages `i` and `j`. Nonnegative heights
belong to page `i`, and negative heights belong to page `j`. -/
def bookPlane {E : Type*} (i j : Fin 3) (x : WithLp 2 (E × ℝ)) : Book E :=
  if 0 ≤ x.snd then bookPoint i x.snd.toNNReal x.fst
  else bookPoint j (-x.snd).toNNReal x.fst

theorem bookPlane_nonneg {E : Type*} (i j : Fin 3) (p : E) (r : ℝ≥0) :
    bookPlane i j (toLp 2 (p, (r : ℝ))) = bookPoint i r p := by
  change (if 0 ≤ (r : ℝ) then _ else _) = _
  simp

theorem bookPlane_isometry {E : Type*} [SeminormedAddCommGroup E] {i j : Fin 3} (hij : i ≠ j) :
    Isometry (bookPlane (E := E) i j) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [WithLp.prod_dist_eq_of_L2 x y, add_comm]
  unfold bookPlane
  split_ifs with hx hy hy <;> rw [book_dist]
  · simp [Real.toNNReal_of_nonneg hx, Real.toNNReal_of_nonneg hy, Real.dist_eq]
  · have hny : 0 ≤ -y.snd := by linarith
    simp [hij, Real.toNNReal_of_nonneg hx, Real.toNNReal_of_nonneg hny,
      Real.dist_eq, sq_abs, sub_eq_add_neg]
  · have hnx : 0 ≤ -x.snd := by linarith
    simp only [hij.symm, ite_false, Real.toNNReal_of_nonneg hy, Real.toNNReal_of_nonneg hnx,
      Real.dist_eq, sq_abs, NNReal.coe_mk]
    congr 2
    ring
  · have hnx : 0 ≤ -x.snd := by linarith
    have hny : 0 ≤ -y.snd := by linarith
    simp only [eq_self, ite_true, Real.toNNReal_of_nonneg hnx, Real.toNNReal_of_nonneg hny,
      Real.dist_eq, sq_abs, NNReal.coe_mk]
    congr 2
    ring

/-- A point on the spine of the two-dimensional book. -/
def bookSpine (p : ℝ) : Book ℝ := bookPoint 0 0 p

/-- The two points at coordinates ±1 on the spine. -/
def bookBase : Finset (Book ℝ) := {bookSpine (-1), bookSpine 1}

/-- The tip belonging to party `i` in the rectangular rank test. -/
def bookTip (r : Fin 3 → ℝ≥0) (i : Fin 3) : Book ℝ := bookPoint i (r i) 0

theorem bookTip_dist (r : Fin 3 → ℝ≥0) {i j : Fin 3} (hij : i ≠ j) :
    dist (bookTip r i) (bookTip r j) = (r i : ℝ) + r j :=
  book_dist_distinct_tips hij _ _ _

theorem bookSpine_dist : dist (bookSpine (-1)) (bookSpine 1) = 2 := by
  norm_num [bookSpine, book_dist, Real.dist_eq]

/-- The diagonal price bound of the planar book test, from its metric and
the planar half-perimeter law for each of the three triangles. -/
theorem bookTip_price_le_of_triangle_le {δ : Finset (Book ℝ) → ℝ} (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) (r : Fin 3 → ℝ≥0) (hbase : δ bookBase = 2)
    (htri : ∀ i, δ (insert (bookTip r i) bookBase) ≤
      (dist (bookSpine (-1)) (bookSpine 1) + dist (bookSpine 1) (bookTip r i) +
        dist (bookTip r i) (bookSpine (-1))) / 2) :
    δ (Finset.univ.image (bookTip r)) ≤ ∑ i, Real.sqrt (1 + (r i : ℝ) ^ 2) - 1 := by
  have hB : bookBase.Nonempty := ⟨bookSpine (-1), by simp [bookBase]⟩
  have h := conditioning_image_le hmono hsub hB Finset.univ (bookTip r)
  have htriangle (i : Fin 3) : δ (insert (bookTip r i) bookBase) ≤
      1 + Real.sqrt (1 + (r i : ℝ) ^ 2) := by
    apply (htri i).trans_eq
    simpa only [bookSpine, bookTip, bookPoint_zero i 0] using book_triangle_half_perimeter i (r i)
  simp only [hbase, Fin.sum_univ_three] at h ⊢
  linarith [htriangle 0, htriangle 1, htriangle 2]

theorem bookTip_price_le {δ : Finset (Book ℝ) → ℝ} (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) (r : Fin 3 → ℝ≥0) (hbase : δ bookBase = 2)
    (htri : ∀ i, δ (insert (bookTip r i) bookBase) =
      (dist (bookSpine (-1)) (bookSpine 1) + dist (bookSpine 1) (bookTip r i) +
        dist (bookTip r i) (bookSpine (-1))) / 2) :
    δ (Finset.univ.image (bookTip r)) ≤ ∑ i, Real.sqrt (1 + (r i : ℝ) ^ 2) - 1 :=
  bookTip_price_le_of_triangle_le hmono hsub r hbase (fun i => (htri i).le)

private theorem sqrt_scaled_sum_sq (a b c : ℝ) (ha : 0 ≤ a) :
    Real.sqrt ((a * b) ^ 2 + (a * c) ^ 2) = a * Real.sqrt (b ^ 2 + c ^ 2) := by
  rw [show (a * b) ^ 2 + (a * c) ^ 2 = a ^ 2 * (b ^ 2 + c ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Reflect one tip across the common facet. The Euclidean segment from the
reflected tip to the other tip crosses the facet at a point between the feet.
Only distances in each individual page enter this upper bound. -/
theorem dist_le_reflected_path {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace X] {x y : X} {p q : E} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (facet : E → X)
    (hx : ∀ z ∈ segment ℝ p q, dist x (facet z) = Real.sqrt (dist p z ^ 2 + r ^ 2))
    (hy : ∀ z ∈ segment ℝ p q, dist (facet z) y = Real.sqrt (dist z q ^ 2 + s ^ 2)) :
    dist x y ≤ Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
  let t := r / (r + s)
  have ht : 0 ≤ t := div_nonneg hr (add_nonneg hr hs)
  have ht₁ : t ≤ 1 := by
    rcases (add_nonneg hr hs).eq_or_lt with h | h
    · simp [t, ← h]
    · exact (div_le_one h).mpr (by linarith)
  have hr' : t * (r + s) = r := by
    rcases (add_nonneg hr hs).eq_or_lt with h | h
    · rw [← h, mul_zero]
      linarith
    · exact div_mul_cancel₀ r h.ne'
  have hs' : (1 - t) * (r + s) = s := by linarith
  let z := AffineMap.lineMap p q t
  have hz : z ∈ segment ℝ p q := lineMap_mem_segment ℝ p q ⟨ht, ht₁⟩
  have hx' : dist x (facet z) = t * Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
    rw [hx z hz, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht]
    conv_lhs => rw [← hr']
    exact sqrt_scaled_sum_sq _ _ _ ht
  have hy' : dist (facet z) y = (1 - t) * Real.sqrt (dist p q ^ 2 + (r + s) ^ 2) := by
    rw [hy z hz, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁)]
    conv_lhs => rw [← hs']
    exact sqrt_scaled_sum_sq _ _ _ (sub_nonneg.mpr ht₁)
  calc
    dist x y ≤ dist x (facet z) + dist (facet z) y := dist_triangle _ _ _
    _ = _ := by rw [hx', hy']; ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlacementConvexity.lean
section

/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Joint convexity of diagonal prices along synchronized straight lines. -/
def JointlyConvexPrice (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
      a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- On a homogeneous flat, interpolating a list indexed by the full product of
two vertex sets gives the subadditive inequality for their Minkowski sum. -/
theorem price_add_le_of_jointConvex (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT,
    Finset.product_image_snd hS] at h
  dsimp [r] at h
  linarith

omit [Module ℝ E] in
/-- Adding a singleton gives a translate, and adding its negative translates back. -/
theorem price_translate_of_add_le (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0) (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h := hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _))
        (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
      show ({0} : Finset E) = 0 by rfl] using h

/-- Adjoining a point in the convex hull leaves a monotone, jointly convex
diagonal price unchanged. -/
theorem price_insert_of_mem_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    δ (insert z S) = δ S := by
  refine le_antisymm (?_ : z ∈ {w : E | δ (insert w S) ≤ δ S})
    (hmono hS (Finset.subset_insert _ _))
  apply convexHull_min (t := {w : E | δ (insert w S) ≤ δ S}) _ _ hz
  · intro x hx
    simp [Finset.insert_eq_of_mem hx]
  · intro x hx y hy a b ha hb hab
    let P := S.image (fun s ↦ (s, s))
    have h := hjoint (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) S) ≤ δ S
    change δ (insert x S) ≤ δ S at hx
    change δ (insert y S) ≤ δ S at hy
    calc
      _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
      _ ≤ a * δ S + b * δ S := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/-- Adjoining a finite family of points in the convex hull preserves price. -/
theorem price_union_of_subset_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hzS := hT (Finset.mem_insert_self z T)
    have hT' := fun y (hy : y ∈ T) ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    rw [Finset.union_insert, price_insert_of_mem_convexHull δ hjoint hmono _
      (hS.mono Finset.subset_union_left) (convexHull_mono hsub hzS), ih hT']

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PriceContinuity.lean
section

/-! # Uniform support bounds control polytope prices

A fixed polytope containing the unit ball absorbs errors in support values.
Separation of a point from a finite convex hull detects inclusion by testing
against unit vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped RealInnerProductSpace Classical Pointwise
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mem_hull_of_forall_unit (T : Finset E) (hT : T.Nonempty) (x : E)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫) :
    x ∈ convexHull ℝ (T : Set E) := by
  by_contra hx
  obtain ⟨f, c, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isClosed_convexHull ℝ) hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  have hpos : 0 < ‖w‖ := by
    by_contra! hn
    have hw0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hz (y : E) : f y = 0 := by simpa [hw0] using (hw y).symm
    obtain ⟨t, ht⟩ := hT
    exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (hf t (subset_convexHull ℝ _ ht)).trans hfx)
  obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
  simp only [real_inner_smul_left, hw] at hxy
  exact (not_le.mpr ((hf y hy).trans hfx)) (le_of_mul_le_mul_left hxy (inv_pos.mpr hpos))

private theorem subset_hull_add_of_support_le (S T Q : Finset E) (hS : S.Nonempty)
    (hT : T.Nonempty) (hQ : Q.Nonempty)
    (hball : closedBall (0 : E) 1 ⊆ convexHull ℝ (Q : Set E))
    (ε : ℝ)
    (h : ∀ u ∈ sphere (0 : E) 1, support S hS u ≤ support T hT u + ε) :
    (S : Set E) ⊆ convexHull ℝ ((T + Q.image (ε • ·) : Finset E) : Set E) := by
  intro x hx
  apply mem_hull_of_forall_unit _ (hT.add (hQ.image _))
  intro u hu
  have hus : u ∈ sphere (0 : E) 1 := by simpa using hu
  obtain ⟨y, hy, hsup⟩ := T.exists_mem_eq_sup' hT (fun y ↦ ⟪u, y⟫)
  refine ⟨y + ε • u, ?_, ?_⟩
  · rw [Finset.coe_add, Finset.coe_image, convexHull_add]
    have hscale : ε • u ∈ convexHull ℝ ((fun y : E ↦ ε • y) '' (Q : Set E)) := by
      change ε • u ∈ convexHull ℝ (ε • (Q : Set E))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (hball (sphere_subset_closedBall hus))
    exact Set.add_mem_add (subset_convexHull ℝ (T : Set E) hy) hscale
  · have hl : ⟪u, x⟫ ≤ support S hS u := S.le_sup' _ hx
    have hr : support T hT u = ⟪u, y⟫ := hsup
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hr] using hl.trans (h u hus)

/-- Uniform support approximation on the unit sphere bounds the price error by
the same error times the price of a fixed polytope containing the unit ball. -/
theorem exists_price_lipschitz_of_jointConvex (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) :
    ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
          |δ S - δ T| ≤ C * ε := by
  obtain ⟨Q, hQball, _⟩ := (convex_closedBall (0 : E) 1).exists_subset_interior_convexHull_finset_of_isCompact
    (isCompact_closedBall _ _) (t := Set.univ) Filter.univ_mem
  have hball := hQball.trans interior_subset
  have hQ : Q.Nonempty := by
    by_contra! h
    subst Q
    simpa using hball (show (0 : E) ∈ closedBall 0 1 by simp)
  refine ⟨δ Q, ?_⟩
  intro ε he S T hS hT h
  have hdir (A B : Finset E) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ u ∈ sphere (0 : E) 1, support A hA u ≤ support B hB u + ε) :
      δ A ≤ δ B + ε * δ Q := by
    let P := B + Q.image (ε • ·)
    have hP : P.Nonempty := hB.add (hQ.image _)
    have hsub := subset_hull_add_of_support_le A B Q hA hB hQ hball ε hAB
    calc
      δ A ≤ δ (P ∪ A) := hmono hA Finset.subset_union_right
      _ = δ P := price_union_of_subset_convexHull δ hjoint hmono P A hP hsub
      _ ≤ δ B + δ (Q.image (ε • ·)) := price_add_le_of_jointConvex δ hjoint hscale
        B _ hB (hQ.image _)
      _ = _ := by rw [hscale Q hQ ε he]
  have hST := hdir S T hS hT (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).2])
  have hTS := hdir T S hT hS (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).1])
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SitePriceEval/StretchPriceModel.lean
section

/-!
# Spectral prices on the common site and its two private site families
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

namespace SitePriceEval

open SiteTensor

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C) K → _ → _))

/-- Evaluate the scaled log of a normalized point on each individual-site tensor. -/
def ofSpectralPoint (c : ℝ) (hc : 0 ≤ c) : SitePriceEval K B C where
  value T := rawLogPrice φ c (bookRaw T)
  mono h := rawLogPrice_mono φ hc ((bookRaw_restricts_iff _ _).mpr h)

variable {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
  [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)]
  [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]

/-- Product coordinates at the common and private sites describe the raw tensor
product after reindexing the basis separately at each site. -/
theorem bookRaw_splitProduct
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    ofRaw (bookRaw (splitProduct T S)) = ofRaw ((bookRaw T).mul (bookRaw S)) := by
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (bookRaw (splitProduct T S)).Leg i ≃ ((bookRaw T).mul (bookRaw S)).Leg i
    | .inl _ => Equiv.refl _
    | .inr (.inl _) => Equiv.refl _
    | .inr (.inr _) => Equiv.refl _
  exact Raw.reindex_equivalent e (fun _ => rfl)

/-- A normalized point's logarithmic price adds on nonzero book products. -/
theorem ofSpectralPoint_binaryProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).BinaryProductAdditive := by
  intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
  change rawLogPrice φ c (bookRaw (splitProduct T S)) = _
  calc
    _ = rawLogPrice φ c ((bookRaw T).mul (bookRaw S)) :=
      congrArg (fun x => c * Real.logb 2 (φ.val x : ℝ)) (bookRaw_splitProduct T S)
    _ = _ := rawLogPrice_mul φ c _ _ ((bookRaw_coeff_ne_zero_iff _).mpr hT)
      ((bookRaw_coeff_ne_zero_iff _).mpr hS)

/-- In particular the price of a product word is the sum of the letter prices. -/
theorem ofSpectralPoint_wordProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSpectralPoint_binaryProductAdditive φ c hc)

/-- The finite ordinary-sum estimate extends to a zero total or zero summands. -/
theorem ofSpectralPoint_ordinarySumBound (c : ℝ) (hc : 0 ≤ c) :
    (ofSpectralPoint φ c hc).OrdinarySumBound c := by
  intro L U X Y _ _ _ _ _ T
  let S : Tensor K U (∀ b, X b) (∀ i, Y i) := fun u x y => ∑ l, T l u x y
  let t : L → (∀ i, bookLeg U X Y i) → K := fun l => (bookRaw (T l)).coeff
  have he : (bookRaw S).coeff = ∑ l, t l := by
    funext a
    change (∑ l, t l a) = (∑ l, t l) a
    exact (Finset.sum_apply a Finset.univ t).symm
  change ∃ i, rawLogPrice φ c (bookRaw S) ≤ rawLogPrice φ c (bookRaw (T i)) + _
  by_cases hS : (bookRaw S).coeff = 0
  · refine ⟨Classical.arbitrary L, ?_⟩
    rw [rawLogPrice_zero φ c _ hS]
    apply add_nonneg (rawLogPrice_nonneg φ hc _) (mul_nonneg hc _)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  · have ht : ∑ l, t l ≠ 0 := he ▸ hS
    obtain ⟨i, _, hi⟩ := ordinary_sum_logb_le φ t ht hc
    refine ⟨i, ?_⟩
    change c * Real.logb 2 (coeffValue φ (bookRaw S).coeff) ≤ _
    rw [he]
    exact hi

/-- On a submonoid of tensor classes dominating the scalar unit, this coordinate
evaluation agrees with the scaled additive price of the same class. -/
theorem ofSpectralPoint_agrees (c : ℝ) (hc : 0 ≤ c)
    {P : Submonoid (TensorClass.{0} (BookSite B C) K)} (hu : ∀ t : P, 1 ≤ t.val)
    (T : Tensor K U (∀ b, X b) (∀ i, Y i)) (hT : ofRaw (bookRaw T) ∈ P) :
    (ofSpectralPoint φ c hc).value T =
      (c • spectralLogHom hu φ) (Additive.ofMul (⟨ofRaw (bookRaw T), hT⟩ : P)) := rfl

end SitePriceEval

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchSupportedPrice.lean
section

/-!
# Prices in the presence of auxiliary sites

The point lives on the full ambient tensor semiring. Book tensors have scalar
coordinates at the auxiliary sites. Their ordinary-sum coefficient is the
price of the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped BigOperators Classical NNReal

section

open SiteTensor

/-- Adding scalar slots preserves nonvanishing of the coefficient tensor. -/
theorem SiteTensor.Raw.withTrivial_coeff_ne_zero_iff {I K : Type*} [Zero K] (O : Type*)
    (T : Raw I K) : (Raw.withTrivial O T).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    exact congrFun h ((Raw.withTrivialIndex O T).symm x)
  · intro h
    funext x
    exact congrFun h ((Raw.withTrivialIndex O T) x)

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (BookSite B C ⊕ O) K → _ → _))

/-- Coordinate evaluation of an ambient price on tensors supported on the book sites. -/
def ofSupportedSpectralPoint (c : ℝ) (hc : 0 ≤ c) : SitePriceEval K B C where
  value T := rawLogPrice φ c (Raw.withTrivial O (bookRaw T))
  mono h := rawLogPrice_mono φ hc (Raw.withTrivial_restricts O ((bookRaw_restricts_iff _ _).mpr h))

/-- The tensor product is computed in the entire ambient site set. -/
theorem ofSupportedSpectralPoint_binaryProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).BinaryProductAdditive := by
  intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
  have he := congrArg (withTrivialHom O) (bookRaw_splitProduct T S)
  have hl := ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O (bookRaw T) (bookRaw S))
  change rawLogPrice φ c (Raw.withTrivial O (bookRaw (splitProduct T S))) = _
  calc
    _ = rawLogPrice φ c ((Raw.withTrivial O (bookRaw T)).mul (Raw.withTrivial O (bookRaw S))) :=
      congrArg (fun x => c * Real.logb 2 (φ.val x : ℝ)) (he.trans hl)
    _ = _ := rawLogPrice_mul φ c _ _
      ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr ((bookRaw_coeff_ne_zero_iff _).mpr hT))
      ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr ((bookRaw_coeff_ne_zero_iff _).mpr hS))

/-- Additivity on arbitrary products of letters with one-dimensional outside slots. -/
theorem ofSupportedSpectralPoint_wordProductAdditive (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSupportedSpectralPoint_binaryProductAdditive φ c hc)

/-- Ordinary sums of tensors supported on the book use the supported binary
diagonal as their logarithmic coefficient. -/
theorem ofSupportedSpectralPoint_ordinarySumBound (c : ℝ) (hc : 0 ≤ c) :
    (ofSupportedSpectralPoint φ c hc).OrdinarySumBound
      (rawLogPrice φ c (Raw.supportDiagonal (BookSite B C) O K (Fin 2))) := by
  intro L U X Y _ _ _ _ _ T
  let S : Tensor K U (∀ b, X b) (∀ i, Y i) := fun u x y => ∑ l, T l u x y
  let t : L → (∀ i, bookLeg U X Y i) → K := fun l => (bookRaw (T l)).coeff
  have he : (bookRaw S).coeff = ∑ l, t l := by
    funext a
    exact (Finset.sum_apply a Finset.univ t).symm
  change ∃ i, rawLogPrice φ c (Raw.withTrivial O (bookRaw S)) ≤
    rawLogPrice φ c (Raw.withTrivial O (bookRaw (T i))) + _
  by_cases hS : (bookRaw S).coeff = 0
  · refine ⟨Classical.arbitrary L, ?_⟩
    have hz : (Raw.withTrivial O (bookRaw S)).coeff = 0 :=
      not_iff_not.mp (Raw.withTrivial_coeff_ne_zero_iff O _) |>.mpr hS
    rw [rawLogPrice_zero φ c _ hz]
    apply add_nonneg (rawLogPrice_nonneg φ hc _) (mul_nonneg (rawLogPrice_nonneg φ hc _) _)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  · have ht : ∑ l, t l ≠ 0 := he ▸ hS
    obtain ⟨i, _, hi⟩ := subset_ordinary_sum_logb_le φ t ht hc
    refine ⟨i, ?_⟩
    change c * Real.logb 2 (φ.val (withTrivialHom O (ofCoeffs (bookRaw S).coeff)) : ℝ) ≤ _
    rw [he]
    exact hi

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/StretchClassPrice.lean
section

/-! # Coordinate evaluation of a spectral price on nonzero tensor classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators NNReal

section
open SiteTensor

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Extend a price from the nonzero tensor classes by zero. -/
def classPrice (g : NonzeroProduct.{v} I K →+ ℝ) (x : TensorClass.{v} I K) : ℝ :=
  if h : x = 0 then 0 else g (Additive.ofMul (⟨x, h⟩ : nonzeroClasses I K))

@[simp] theorem classPrice_eq (g : NonzeroProduct.{v} I K →+ ℝ) (x : NonzeroProduct.{v} I K) :
    classPrice g (classOfProduct x) = g x := by
  have h : classOfProduct x ≠ 0 := x.toMul.property
  simp only [classPrice, h, ↓reduceDIte]
  rfl

@[simp] theorem classPrice_zero (x : TensorClass.{v} I K) :
    classPrice 0 x = 0 := by
  simp [classPrice]

theorem classPrice_scaled_log (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))
    (c : ℝ) (x : TensorClass.{v} I K) :
    classPrice (c • logPoint φ) x = c * Real.logb 2 (φ.val x : ℝ) := by
  by_cases hx : x = 0
  · simp [classPrice, hx, φ.property.1]
  · simp only [classPrice, hx, ↓reduceDIte]
    rfl

end SiteTensor

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
variable (hg : IsSpectralPrice unit_le_nonzeroClass g)

/-- The supported coordinate evaluation for a spectral price on the nonzero
tensor classes, including the zero price of a collapsed placement. -/
def ofSupportedClassPrice : SitePriceEval K B C where
  value T := classPrice g (ofRaw (Raw.withTrivial O (bookRaw T)))
  mono := by
    intro U V X X' Y Y' _ _ _ _ _ _ T T' h
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · simp
    · simp only [classPrice_scaled_log]
      exact (ofSupportedSpectralPoint φ c hc.le).mono h

/-- This coordinate price agrees with the original additive price whenever
the given tensor represents the specified nonzero class. -/
theorem ofSupportedClassPrice_agrees {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c))
    (t : NonzeroProduct.{0} (BookSite B C ⊕ O) K)
    (ht : ofRaw (Raw.withTrivial O (bookRaw T)) = classOfProduct t) :
    (ofSupportedClassPrice g hg).value T = g t := by
  simp [ofSupportedClassPrice, ht]

theorem ofSupportedClassPrice_binaryProductAdditive :
    (ofSupportedClassPrice g hg).BinaryProductAdditive := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
    simp [ofSupportedClassPrice]
  · intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
    simp only [ofSupportedClassPrice, classPrice_scaled_log]
    exact ofSupportedSpectralPoint_binaryProductAdditive φ c hc.le T S hT hS

theorem ofSupportedClassPrice_wordProductAdditive :
    (ofSupportedClassPrice g hg).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSupportedClassPrice_binaryProductAdditive g hg)

/-- The binary diagonal on the support gives the ordinary-sum coefficient for
every spectral price, including a collapsed price. -/
theorem ofSupportedClassPrice_ordinarySumBound :
    (ofSupportedClassPrice g hg).OrdinarySumBound
      (classPrice g (ofRaw (Raw.supportDiagonal (BookSite B C) O K (Fin 2)))) := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · intro L U X Y _ _ _ _ _ T
    exact ⟨Classical.arbitrary L, by simp [ofSupportedClassPrice]⟩
  · intro L U X Y _ _ _ _ _ T
    simp only [ofSupportedClassPrice, classPrice_scaled_log]
    exact ofSupportedSpectralPoint_ordinarySumBound φ c hc.le T

/-- The book's common diagonal represents the partial diagonal in the ambient class. -/
theorem ofSupportedClassPrice_diagAll (W : Type) [Fintype W] :
    (ofSupportedClassPrice g hg).value (PermutationStretch.diagAll B C W) =
      classPrice g (ofRaw (Raw.supportDiagonal (BookSite B C) O K W)) :=
  congrArg (classPrice g) (congrArg (withTrivialHom O) (ofRaw_bookRaw_diagAll (W := W)))

/-- The sharp ordinary-sum loss in coordinates is the price of the binary common diagonal. -/
theorem ofSupportedClassPrice_ordinarySumBound_diagAll :
    let p := ofSupportedClassPrice g hg
    p.OrdinarySumBound (p.value (PermutationStretch.diagAll B C (Fin 2))) := by
  dsimp only
  rw [ofSupportedClassPrice_diagAll]
  exact ofSupportedClassPrice_ordinarySumBound g hg

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlacementPullback.lean
section

/-! # Pulling a price back to the indices of a placement

A placement can list the same metric point many times. Factor it through the
finite set of occupied points. On that set the injective placement supplies
a normalized spectral point; grouping along the surjection pulls this point
back to the original tensor semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {X K : Type*} [MetricSpace X] [Field K]

/-- All tensors placed according to a fixed list are priced by a single
spectral price on the original finite set of indices. The list may have
repetitions, and a constant list yields the zero price. -/
theorem exists_spectralPrice_of_placement (P : SpectralPlacementPrices K X) (σ : I → X) :
    ∃ g : NonzeroProduct.{0} I K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      ∀ T : Raw.{0} I K, P.price T σ = classPrice g (ofRaw T) := by
  classical
  let A := Set.range σ
  let : Fintype A := Fintype.ofFinite A
  let J := Fin (Fintype.card A)
  let e : A ≃ J := Fintype.equivFin A
  let v : J ↪ X := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let q : I → J := e ∘ Set.rangeFactorization σ
  have hq : Function.Surjective q := e.surjective.comp Set.rangeFactorization_surjective
  have hvq : v ∘ q = σ := funext fun i => congrArg Subtype.val (e.symm_apply_apply _)
  let : Nonempty J := ⟨q (Classical.arbitrary I)⟩
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · let i := Classical.arbitrary I
    have hs : σ = fun _ => σ i := by
      rw [← hvq]
      exact funext fun j => congrArg v (Subsingleton.elim (q j) (q i))
    refine ⟨0, Or.inl rfl, fun T => ?_⟩
    exact (congrArg (P.price T) hs).trans <|
      (P.collapsed T (σ i)).trans (classPrice_zero _).symm
  · obtain ⟨φ, hpos, hφ⟩ := P.normalized_group v
    let ψ := groupSpectralPoint q hq φ
    let d := P.price (Raw.diagonal J K (Fin 2)) v
    refine ⟨d • logPoint ψ, Or.inr ⟨ψ, d, hpos, rfl⟩, fun T => ?_⟩
    by_cases hT : T.coeff = 0
    · rw [P.zero_tensor T hT σ, (ofRaw_eq_zero_iff T).mpr hT]
      simp [classPrice]
    rw [← hvq, hφ q T hT, classPrice_scaled_log]
    rfl

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionPower.lean
section

/-! # Powers of placed diagonals

A diagonal whose common label consists of an `n`-tuple of symbols is a
product of `n` single-symbol diagonals, at every placement of its slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
variable (K : Type*) [CommSemiring K] (σ : A → I)

/-- A common label with `b ^ n` possible values yields the `n`th power of the
placed `b`-symbol diagonal. -/
theorem ofRaw_group_diagonal_fin_pow (b n : ℕ) :
    ofRaw ((Raw.diagonal A K (Fin (b ^ n))).group σ) =
      ofRaw ((Raw.diagonal A K (Fin b)).group σ) ^ n := by
  change groupMulHom σ (ofRaw (Raw.diagonal A K (Fin (b ^ n)))) =
    groupMulHom σ (ofRaw (Raw.diagonal A K (Fin b))) ^ n
  rw [ofRaw_diagonal_fin_eq_natCast, ofRaw_diagonal_fin_eq_natCast, Nat.cast_pow, map_pow]

/-- The same power identity with the symbols presented as a word of length `n`. -/
theorem ofRaw_group_diagonal_fun_fin (D : Type) [Fintype D] (n : ℕ) :
    ofRaw ((Raw.diagonal A K (Fin n → D)).group σ) =
      ofRaw ((Raw.diagonal A K D).group σ) ^ n := by
  change groupMulHom σ (ofRaw (Raw.diagonal A K (Fin n → D))) =
    groupMulHom σ (ofRaw (Raw.diagonal A K D)) ^ n
  rw [ofRaw_diagonal_eq_natCast, ofRaw_diagonal_eq_natCast, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
