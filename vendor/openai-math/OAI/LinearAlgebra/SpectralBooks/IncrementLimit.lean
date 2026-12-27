-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Base

-- OAI/LinearAlgebra/SpectralBooks/Prices.lean
section

/-! # Prices for the exterior-algebra relocation argument

Tensor powers and wire dimensions may change at each depth of the exterior
splitting argument. A fixed finite list of sites supplies one common scaling
factor for the ordinary addition loss throughout the argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section
namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] {K : Type*} [Field K]

/-- Group the copies of each leg of a tensor power into one leg. -/
def Raw.powerTensor (T : Raw.{0} I K) (n : ℕ) : Raw.{0} I K :=
  ⟨fun i ↦ Fin n → T.Leg i, fun _ ↦ inferInstance, groupedPower n T.coeff⟩

omit [Fintype I] in
theorem Raw.powerTensor_ne_zero (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (n : ℕ) :
    (T.powerTensor n).coeff ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, T.coeff x ≠ 0 := Function.ne_iff.mp hT
  intro h
  have hz := congrFun h (fun i _ ↦ x i)
  change (∏ _ : Fin n, T.coeff x) = 0 at hz
  exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hx) hz

variable [Nonempty I] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Every placement multiplies its log price by the exponent of the tensor power. -/
theorem rawLogPrice_group_powerTensor (T : Raw.{0} I K) (σ : I → J) (n : ℕ) :
    rawLogPrice φ c ((T.powerTensor n).group σ) = n * rawLogPrice φ c (T.group σ) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom (K := K) σ)
  have he (S : Raw.{0} I K) : φ.val (ofRaw (S.group σ)) = v (ofRaw S) := rfl
  simp only [rawLogPrice, he, Raw.powerTensor, ofRaw_groupedPower, map_pow, NNReal.coe_pow,
    Real.logb_pow]
  ring

/-- A nonzero ordinary sum of two arrays is priced within one normalization
factor of a nonzero summand. The two arrays share their format. -/
theorem rawLogPrice_add_select (hc : 0 ≤ c) {A : J → Type} [∀ j, Fintype (A j)]
    (U V : (∀ j, A j) → K) (hne : U + V ≠ 0) :
    (U ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, U⟩ + c) ∨
    (V ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, V⟩ + c) := by
  classical
  let T : Fin 2 → (∀ j, A j) → K := ![U,V]
  have hsum : ∑ i, T i = U + V := by simp [T, Fin.sum_univ_two]
  obtain ⟨i, hi, hp⟩ := ordinary_sum_logb_le φ T (hsum ▸ hne) hc
  rw [hsum] at hp
  fin_cases i
  · left
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩
  · right
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩

end SiteTensor

namespace SpectralPlacementPrices
open SiteTensor

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- For a finite list of sites, either every grouped price vanishes or one
positively scaled normalized spectral point gives all grouped prices, even
when the original list has repetitions. -/
theorem zero_or_common_group_price {J : Type} [Fintype J] [Nonempty J] (p : J → X) :
    (∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J), P.price T (p ∘ σ) = 0) ∨
    ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ),
      0 < c ∧ ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J),
        P.price T (p ∘ σ) = rawLogPrice φ c (T.group σ) := by
  obtain ⟨g, hg, hprice⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · left
    intro I _ T σ
    simp only [P.group, hprice, classPrice_zero]
  · refine Or.inr ⟨φ, c, hc, ?_⟩
    intro I _ T σ
    rw [P.group, hprice, classPrice_scaled_log]
    rfl

/-- A tensor power at any finite placement, including a collapsed one. -/
theorem price_powerTensor {I : Type} [Fintype I] [Nonempty I] (T : Raw.{0} I K)
    (x : I → X) (n : ℕ) : P.price (T.powerTensor n) x = n * P.price T x := by
  rcases P.zero_or_common_group_price x with h | ⟨φ, c, _, h⟩
  · have hT : P.price T x = 0 := h T id
    rw [hT, mul_zero]
    exact h (T.powerTensor n) id
  · simpa only [Function.comp_id] using (h (T.powerTensor n) id).trans
      ((rawLogPrice_group_powerTensor φ c T id n).trans (congrArg ((n : ℝ) * ·) (h T id).symm))

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CopyLabelPower.lean
section

/-! # Copying a coefficient label in a tensor power

Grouping the powers of a tensor with a copied label gives the same restriction
class as copying the entire label word after grouping.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.Raw

open scoped Classical

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

theorem ofRaw_powerTensor (T : Raw.{0} I K) (m : ℕ) :
    ofRaw (T.powerTensor m) = ofRaw T ^ m :=
  ofRaw_groupedPower m T.coeff

omit [Fintype I] [Nonempty I] in
/-- If two local labels agree on the support, their words also agree on
the support of any power, including after encoding the word. -/
theorem powerTensor_labels_match (T : Raw.{0} I K) {a b : I} {D E : Type*}
    (ha : T.Leg a → D) (hb : T.Leg b → D)
    (hmatch : ∀ x, T.coeff x ≠ 0 → ha (x a) = hb (x b))
    (m : ℕ) (encode : (Fin m → D) → E) (x : ∀ i, (T.powerTensor m).Leg i)
    (hx : (T.powerTensor m).coeff x ≠ 0) :
    encode (fun j => ha (x a j)) = encode (fun j => hb (x b j)) := by
  apply congrArg encode
  funext j
  apply hmatch (fun i => x i j)
  intro hj
  exact hx (Finset.prod_eq_zero (Finset.mem_univ j) hj)

private def wordCopyEquiv {A B D E : Type} {m : ℕ} (e : (Fin m → D) ≃ E) :
    (Fin m → A × (B → D)) ≃ (Fin m → A) × (B → E) where
  toFun x := (fun j => (x j).1, fun u => e (fun j => (x j).2 u))
  invFun x := fun j => (x.1 j, fun u => e.symm (x.2 u) j)
  left_inv x := by simp
  right_inv x := by simp

/-- The entire copied word may use any alphabet in bijection with words of
length `m`. Taking `D = Fin q` and `E = Fin (q ^ m)` gives the CD power step. -/
theorem ofRaw_appendLabel_power (T : Raw.{0} I K) (s : I) {D E : Type} [Fintype D] [Fintype E]
    (label : (∀ i, T.Leg i) → D) (m : ℕ) (e : (Fin m → D) ≃ E) :
    ofRaw ((T.powerTensor m).appendLabel s E (fun x => e (fun j => label (fun i => x i j)))) =
      ofRaw (T.appendLabel s D label) ^ m := by
  classical
  rw [← ofRaw_powerTensor]
  symm
  apply Quotient.sound
  apply reindex_equivalent (fun _ => wordCopyEquiv e)
  intro x
  let w : Fin m → D := fun j => (x s j).2 ⟨(), rfl⟩
  let l : Fin m → D := fun j => label (fun i => (x i j).1)
  let t : Fin m → K := fun j => T.coeff (fun i => (x i j).1)
  change (∏ j, if w j = l j then t j else 0) = if e w = e l then ∏ j, t j else 0
  by_cases h : w = l
  · simp [h]
  · rw [ite_eq_right (fun he => h (e.injective he))]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CopyLabelLimit.lean
section

/-! # Removing the bounded overhead in the copying degeneration

On a tensor power the shared word has `q ^ m` labels. The logarithm of the
auxiliary diagonal is at most `m * log₂ q + 2`; only its linear term survives
when dividing the price estimate by `m`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [Nonempty I] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ)

private theorem rawLogPrice_of_power {X Y : Raw.{0} I K} {m : ℕ}
    (h : ofRaw Y = ofRaw X ^ m) : rawLogPrice φ c Y = m * rawLogPrice φ c X := by
  let f := normalizedSpectrum.toRingHom φ
  change c * Real.logb 2 (f (ofRaw Y) : ℝ) = m * (c * Real.logb 2 (f (ofRaw X) : ℝ))
  rw [h, map_pow, NNReal.coe_pow, Real.logb_pow]
  ring

private theorem logb_copy_overhead (q m : ℕ) (hq : 0 < q) :
    Real.logb 2 (4 * (q ^ m - 1) + 1 : ℕ) ≤ 2 + m * Real.logb 2 q := by
  have hp : 0 < q ^ m := pow_pos hq m
  have hsize : 4 * (q ^ m - 1) + 1 ≤ 4 * q ^ m := by omega
  have hlog4 : Real.logb 2 4 = 2 := by
    convert Real.logb_pow 2 (2 : ℝ) 2 using 1 <;> norm_num [Real.logb_self_eq_one]
  calc
    _ ≤ Real.logb 2 (4 * (q : ℝ) ^ m) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast hsize
    _ = _ := by rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, hlog4]

variable [Infinite K]

/-- The infinite-field copying bound for any placement of the three sites.
The labels at the two original recipients need only agree on the support
of the original tensor. -/
theorem rawLogPrice_copy_infinite (hc : 0 ≤ c) (T : Raw.{0} I K) (σ : Fin 3 → I)
    {q : ℕ} (hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun z => hA (z (σ 0)))) ≤
      rawLogPrice φ c T + (rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) -
        rawWireDistance φ c (σ 0) (σ 1)) * Real.logb 2 q := by
  let a := rawLogPrice φ c T
  let b := rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun z => hA (z (σ 0))))
  let d := rawWireDistance φ c (σ 0) (σ 1)
  let δ := rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ)
  let l := Real.logb 2 q
  have hδ : 0 ≤ δ := rawLogPrice_nonneg φ hc _
  change b ≤ a + (δ - d) * l
  by_contra! h
  have hgap : 0 < b - (a + (δ - d) * l) := sub_pos.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * δ / (b - (a + (δ - d) * l)))
  let e : (Fin m → Fin q) ≃ Fin (q ^ m) := Fintype.equivFinOfCardEq (by simp)
  let A (x : (T.powerTensor m).Leg (σ 0)) := e (fun j => hA (x j))
  let B (x : (T.powerTensor m).Leg (σ 1)) := e (fun j => hB (x j))
  have finite := rawLogPrice_copy_one_shot φ c hc (T.powerTensor m) σ (pow_pos hq m) A B
    (T.powerTensor_labels_match hA hB hmatch m e) (T.powerTensor_ne_zero hT m)
  have hbase := rawLogPrice_of_power φ c (T.ofRaw_powerTensor m)
  have hcopy := rawLogPrice_of_power φ c
    (T.ofRaw_appendLabel_power (σ 2) (fun z => hA (z (σ 0))) m e)
  change rawLogPrice φ c ((T.powerTensor m).appendLabel (σ 2) (Fin (q ^ m))
    (fun x => A (x (σ 0)))) = m * b at hcopy
  rw [hcopy, hbase, Nat.cast_pow, Real.logb_pow] at finite
  have overhead := mul_le_mul_of_nonneg_left (logb_copy_overhead q m hq) hδ
  have hh : (m : ℝ) * b + d * (m * l) ≤ m * a + δ * (2 + m * l) :=
    finite.trans (add_le_add_right overhead _)
  have large := (div_lt_iff₀ hgap).mp hm
  linarith

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PrivateProducts.lean
section

/-! # Private products in the proof of doubling

We keep a coefficient tensor in its actual private format. Multiplication
pairs the local indices on its occupied side and leaves one-dimensional
slots everywhere else. This identifies the private classes with additive
submonoids of the nonzero tensor products on all sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch Foundation
open scoped Classical BigOperators

variable (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O]

/-- A nonzero coefficient tensor occupying the center and one list of sites. -/
structure PrivateData where
  Center : Type
  Leg : B → Type
  finiteCenter : Fintype Center
  finiteLeg : ∀ b, Fintype (Leg b)
  coeff : Center → (∀ b, Leg b) → K
  coeff_ne : coeff ≠ 0

attribute [instance] PrivateData.finiteCenter PrivateData.finiteLeg

variable {K B C O}

/-- Insert scalar slots at all auxiliary sites, preserving nonvanishing. -/
def bookProduct {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (O : Type) [Fintype O] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : T ≠ 0) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  Additive.ofMul ⟨ofRaw (Raw.withTrivial O (bookRaw T)), by
    change ofRaw (Raw.withTrivial O (bookRaw T)) ≠ 0
    rw [ne_eq, ofRaw_eq_zero_iff]
    intro he
    apply (bookRaw_coeff_ne_zero_iff T).mpr hT
    funext a
    exact congrFun he ((Raw.withTrivialIndex O (bookRaw T)).symm a)⟩

/-- The class of the binary diagonal occupied by both private sides. -/
def jointDiagonal (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (diagAll (K := K) B C (Fin 2)) fun h => by
    simpa [diagAll, diagonalCoeff] using congrFun (congrFun (congrFun h 0) (fun _ => 0)) (fun _ => 0)

namespace PrivateData

/-- The private unit, with a one-dimensional slot at each occupied site. -/
def unit (K : Type*) [Field K] (B : Type) : PrivateData K B where
  Center := Unit
  Leg := fun _ => Unit
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff := fun _ _ => 1
  coeff_ne h := one_ne_zero (congrFun (congrFun h ()) (fun _ => ()))

/-- A product of two private tensors is still a private tensor. -/
def mul (P Q : PrivateData K B) : PrivateData K B where
  Center := P.Center × Q.Center
  Leg b := P.Leg b × Q.Leg b
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff u x := P.coeff u.1 (fun b => (x b).1) * Q.coeff u.2 (fun b => (x b).2)
  coeff_ne := by
    obtain ⟨p, x, hx⟩ : ∃ p x, P.coeff p x ≠ 0 := by
      by_contra! h
      exact P.coeff_ne (funext fun u => funext (h u))
    obtain ⟨q, y, hy⟩ : ∃ q y, Q.coeff q y ≠ 0 := by
      by_contra! h
      exact Q.coeff_ne (funext fun u => funext (h u))
    intro hz
    exact (mul_ne_zero hx hy) (congrFun (congrFun hz (p,q)) (fun b => (x b, y b)))

/-- Embed a tensor on the first private side on all sites. -/
def left (O C : Type) [Fintype O] [Fintype C] (P : PrivateData K B) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (placeB C P.coeff) fun h => P.coeff_ne
    (funext fun u => funext fun x => congrFun (congrFun (congrFun h u) x) (fun _ => ()))

/-- Embed a tensor on the second private side on all sites. -/
def right (O B : Type) [Fintype O] [Fintype B] (Q : PrivateData K C) :
    NonzeroProduct (BookSite B C ⊕ O) K :=
  bookProduct O (placeC B Q.coeff) fun h => Q.coeff_ne
    (funext fun u => funext fun y => congrFun (congrFun (congrFun h u) (fun _ => ())) y)

@[simp] theorem left_unit :
    left O C (unit K B) = 0 := by
  apply Additive.ext <| Subtype.ext ?_
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (X := Raw.withTrivial O (bookRaw (placeB C (unit K B).coeff)))
    (Y := Raw.one (BookSite B C ⊕ O) K)
    (fun i => ?_)
  · intro a; rfl
  · rcases i with ((_ | (_ | _)) | _) <;> exact Equiv.refl _

@[simp] theorem right_unit :
    right O B (unit K C) = 0 := by
  apply Additive.ext <| Subtype.ext ?_
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (X := Raw.withTrivial O (bookRaw (placeC B (unit K C).coeff)))
    (Y := Raw.one (BookSite B C ⊕ O) K)
    (fun i => ?_)
  · intro a; rfl
  · rcases i with ((_ | (_ | _)) | _) <;> exact Equiv.refl _

@[simp] theorem left_mul (P Q : PrivateData K B) :
    left O C (P.mul Q) = left O C P + left O C Q := by
  apply Additive.ext <| Subtype.ext ?_
  let X := Raw.withTrivial O (bookRaw (placeB C (mul P Q).coeff))
  let Y := (Raw.withTrivial O (bookRaw (placeB C P.coeff))).mul
    (Raw.withTrivial O (bookRaw (placeB C Q.coeff)))
  change ofRaw X = ofRaw Y
  let e (i : BookSite B C ⊕ O) : X.Leg i ≃ Y.Leg i := by
    rcases i with ((_ | (_ | _)) | _)
    · exact Equiv.refl _
    · exact Equiv.refl _
    · exact (Equiv.prodUnique Unit Unit).symm
    · exact (Equiv.prodUnique PUnit PUnit).symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e fun _ => rfl)

@[simp] theorem right_mul (P Q : PrivateData K C) :
    right O B (P.mul Q) = right O B P + right O B Q := by
  apply Additive.ext <| Subtype.ext ?_
  let X := Raw.withTrivial O (bookRaw (placeC B (mul P Q).coeff))
  let Y := (Raw.withTrivial O (bookRaw (placeC B P.coeff))).mul
    (Raw.withTrivial O (bookRaw (placeC B Q.coeff)))
  change ofRaw X = ofRaw Y
  let e (i : BookSite B C ⊕ O) : X.Leg i ≃ Y.Leg i := by
    rcases i with ((_ | (_ | _)) | _)
    · exact Equiv.refl _
    · exact (Equiv.prodUnique Unit Unit).symm
    · exact Equiv.refl _
    · exact (Equiv.prodUnique PUnit PUnit).symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e fun _ => rfl)

end PrivateData

/-- The submonoid of products of any number of binary joint diagonals and
private tensors. It is used only after adjoining one more binary diagonal. -/
def targetProducts (K : Type*) [Field K] (B C O : Type) [Fintype B] [Fintype C] [Fintype O] :
    AddSubmonoid (NonzeroProduct (BookSite B C ⊕ O) K) where
  carrier := {t | ∃ n : ℕ, ∃ (p : PrivateData K B) (q : PrivateData K C),
    t = n • jointDiagonal K B C O + p.left O C + q.right O B}
  zero_mem' := ⟨0, PrivateData.unit K B, PrivateData.unit K C, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, p, q, rfl⟩ ⟨m, p', q', rfl⟩
    refine ⟨n+m, p.mul p', q.mul q', ?_⟩
    simp only [add_nsmul, PrivateData.left_mul, PrivateData.right_mul]
    abel

theorem left_mem (p : PrivateData K B) : p.left O C ∈ targetProducts K B C O :=
  ⟨0, p, PrivateData.unit K C, by simp⟩

theorem right_mem (q : PrivateData K C) : q.right O B ∈ targetProducts K B C O :=
  ⟨0, PrivateData.unit K B, q, by simp⟩

theorem diagonal_mem : jointDiagonal K B C O ∈ targetProducts K B C O :=
  ⟨1, PrivateData.unit K B, PrivateData.unit K C, by simp⟩

/-- Every positive power of a target has a positive diagonal exponent and
one private tensor on each side. -/
theorem power_target {x : NonzeroProduct (BookSite B C ⊕ O) K}
    (hx : x ∈ targetProducts K B C O) {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ ∃ (p : PrivateData K B) (q : PrivateData K C),
      m • (jointDiagonal K B C O + x) = k • jointDiagonal K B C O + p.left O C + q.right O B := by
  have hmx := (targetProducts K B C O).nsmul_mem hx m
  obtain ⟨n, p, q, h⟩ := hmx
  refine ⟨m + n, Nat.add_pos_left hm _, p, q, ?_⟩
  rw [nsmul_add, h, add_nsmul]
  abel

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PermutationStretch/StretchTargetClass.lean
section

/-! # The class of a stretch target

The finite coordinate expression for the permutation stretch represents the
product of the shared diagonal and both private factors in the tensor
semiring. Adjoining one-dimensional auxiliary sites preserves this product.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
namespace PermutationStretch
open SiteTensor SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  {U V : Type} [Fintype U] [Fintype V] {X : B → Type} {Y : C → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- The two private factors differ from their local product only by
one-dimensional slots on their opposite sides. -/
theorem ofRaw_joinedPrivate (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) :
    ofRaw (bookRaw (joinedPrivate P Q)) =
      ofRaw (bookRaw (placeB C P)) * ofRaw (bookRaw (placeC B Q)) := by
  apply ofRaw_eq_iff.mpr
  let e : ∀ i, (bookRaw (joinedPrivate P Q)).Leg i ≃
      ((bookRaw (placeB C P)).mul (bookRaw (placeC B Q))).Leg i
    | .inl _ => Equiv.refl _
    | .inr (.inl b) => (Equiv.prodUnique (X b) Unit).symm
    | .inr (.inr c) => (Equiv.uniqueProd (Y c) Unit).symm
  exact Raw.reindex_equivalent e (fun _ => rfl)

/-- The one-copy shared target as an actual tensor semiring product. -/
theorem ofRaw_sharedTarget (R : Type) [Fintype R] (P : U → (∀ b, X b) → K)
    (Q : V → (∀ c, Y c) → K) :
    ofRaw (bookRaw (sharedTarget (R := R) P Q)) = ofRaw (bookRaw (diagAll (K := K) B C R)) *
      ofRaw (bookRaw (placeB C P)) * ofRaw (bookRaw (placeC B Q)) := by
  have he : sharedTarget (R := R) P Q = splitProduct (diagAll B C R) (joinedPrivate P Q) := by
    funext u x y
    simp only [sharedTarget, splitProduct, diagAll, joinedPrivate, mul_assoc]
  rw [he, bookRaw_splitProduct, ofRaw_mul, ofRaw_joinedPrivate, mul_assoc]

/-- Inserting trivial auxiliary sites identifies the target with a power of
the binary diagonal times the two private tensors. -/
theorem ofRaw_withTrivial_sharedTarget {O : Type} [Fintype O] (k : ℕ)
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) :
    ofRaw (Raw.withTrivial O (bookRaw (sharedTarget (R := Fin (2^k)) P Q))) =
      ofRaw (Raw.withTrivial O (bookRaw (diagAll (K := K) B C (Fin 2)))) ^ k *
        ofRaw (Raw.withTrivial O (bookRaw (placeB C P))) *
        ofRaw (Raw.withTrivial O (bookRaw (placeC B Q))) := by
  have he : ofRaw (bookRaw (diagAll (K := K) B C (Fin (2^k)))) =
      ofRaw (bookRaw (diagAll (K := K) B C (Fin 2))) ^ k := by
    simp only [ofRaw_bookRaw_diagAll, ofRaw_diagonal_fin_eq_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have h := congrArg (withTrivialHom O) (ofRaw_sharedTarget (Fin (2^k)) P Q)
  rwa [he, map_mul, map_mul, map_pow] at h

/-- The additive notation for nonzero products used in clearing private
denominators is represented by the shared coefficient tensor. -/
theorem bookProduct_sharedTarget {O : Type} [Fintype O] (k : ℕ)
    (P : BookFactors.PrivateData K B) (Q : BookFactors.PrivateData K C) :
    BookFactors.bookProduct O (sharedTarget (R := Fin (2^k)) P.coeff Q.coeff)
      (sharedTarget_ne_zero P.coeff_ne Q.coeff_ne) =
      k • BookFactors.jointDiagonal K B C O + P.left O C + Q.right O B := by
  apply Additive.ext <| Subtype.ext ?_
  exact ofRaw_withTrivial_sharedTarget k P.coeff Q.coeff

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/DoublingSelection.lean
section

/-! # Price selection on the tensor semiring of an actual field

All tensors, including those occupying auxiliary sites, are priced on the same
restriction quotient. The only ordinary-sum estimate used in the selection is
for a positive binary diagonal power times one tensor private to each side.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor.BookFactors

open PermutationStretch
open scoped NNReal

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]

/-- The binary diagonal on a private side, retaining a basis at the common site. -/
def privateDiagonal (K : Type*) [Field K] (B : Type) : PrivateData K B where
  Center := Fin 2
  Leg _ := Fin 2
  finiteCenter := inferInstance
  finiteLeg _ := inferInstance
  coeff := diagonalCoeff
  coeff_ne h := by
    simpa [diagonalCoeff] using congrFun (congrFun h 0) (fun _ => 0)

/-- The compactness step of doubling, with all semiring and restriction data
instantiated. Its two inputs from tensor comparison are explicitly named.
Private agreement is needed here at the anchor on the first side to fix the
common scale. Agreement at all other private tensors is used in proving the
ordinary-sum estimate `stretch`. -/
theorem doubling_of_class_stretch
    (strict : StrictSpectralComparison.{0} (BookSite B C ⊕ O) K)
    (a b c : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
    (ha : IsSpectralPrice unit_le_nonzeroClass a)
    (hb : IsSpectralPrice unit_le_nonzeroClass b)
    (hc : IsSpectralPrice unit_le_nonzeroClass c)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hD : 0 < a ((privateDiagonal K B).left O C))
    (hag : b ((privateDiagonal K B).left O C) = a ((privateDiagonal K B).left O C))
    (stretch : ∀ {k L : ℕ}, 0 < k →
      ∀ (p : PrivateData K B) (q : PrivateData K C)
        (Z : Fin L → NonzeroProduct.{0} (BookSite B C ⊕ O) K),
      let x := k • jointDiagonal K B C O + p.left O C + q.right O B
      ClassOrdinarySum x L Z → ∃ l,
        (lam • a + b + c) x ≤ (lam • a + b + c) (Z l) +
          ((lam + 1) * a ((privateDiagonal K B).left O C) +
            a ((privateDiagonal K C).right O B)) * Real.logb 2 L) :
    ∃ g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ,
      IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ t, g t ≤ (lam • a + b + c) t) ∧
      (∀ p : PrivateData K B, g (p.left O C) = (lam • a + b + c) (p.left O C)) ∧
      (∀ q : PrivateData K C, g (q.right O B) = (lam • a + b + c) (q.right O B)) ∧
      g (jointDiagonal K B C O) = (lam • a + b + c) (jointDiagonal K B C O) := by
  have hne : (normalizedSpectrum
      (S := TensorClass.{0} (BookSite B C ⊕ O) K) (· ≤ ·)).Nonempty := by
    rcases ha with hz | ⟨f, _, _, _⟩
    · simp [hz] at hD
    · exact ⟨f.val, f.property⟩
  have h₂ : (2 : TensorClass.{0} (BookSite B C ⊕ O) K) ∈ nonzeroClasses _ _ := by
    obtain ⟨v, hv⟩ := hne
    let f := normalizedSpectrum.toRingHom ⟨v, hv⟩
    change (2 : TensorClass.{0} (BookSite B C ⊕ O) K) ≠ 0
    intro heq
    have hbad := congrArg f heq
    rw [map_ofNat, map_zero] at hbad
    norm_num at hbad
  have hcost : 0 ≤ (lam + 1) * a ((privateDiagonal K B).left O C) +
      a ((privateDiagonal K C).right O B) :=
    add_nonneg (mul_nonneg (by positivity) hD.le) (ha.nonneg _)
  have hanchor : 0 < (lam • a + b + c) ((privateDiagonal K B).left O C) := by
    change 0 < lam * _ + b _ + c _
    rw [hag]
    linarith only [hD, mul_nonneg hlam hD.le, hc.nonneg ((privateDiagonal K B).left O C)]
  obtain ⟨g, hg, hle, heq⟩ := spectral_price_of_permutation_stretch unit_le_nonzeroClass h₂
    exists_le_natCast hne ClassOrdinarySum (expandedStrictComparison_of_strict strict)
    (targetProducts K B C O) (jointDiagonal K B C O) ((privateDiagonal K B).left O C)
    (left_mem _) a b c ha hb hc lam _ hlam hcost hanchor (by
      intro x hx m L Z hm hZ
      obtain ⟨k, hk, p, q, heq⟩ := power_target hx hm
      rw [heq] at hZ ⊢
      exact stretch hk p q Z hZ)
  exact ⟨g, hg, hle, fun p => heq _ (left_mem p), fun q => heq _ (right_mem q), heq _ diagonal_mem⟩

end SiteTensor.BookFactors

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SiteTensor/GridPrivateFormat.lean
section

/-! # Recognizing the private tensors in a doubled-grid selection

When a nonzero coefficient tensor has subsingleton legs outside a private
page, those legs are one-dimensional. Reading its coefficients on the
remaining sites recovers a private tensor with exactly the same class.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor.BookFactors

open PermutationStretch

variable {B C O : Type} [Fintype B] [Fintype C] [Fintype O] {K : Type*} [Field K]

private def equivSingletonLeg {A D : Type} [Unique A] (d : D) (h : Subsingleton D) : A ≃ D :=
  ⟨fun _ ↦ d, fun _ ↦ default, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ h.elim _ _⟩

/-- A nonzero raw tensor trivial on the right page and auxiliary sites is a left private class. -/
theorem exists_privateData_left_of_subsingleton (T : Raw.{0} (BookSite B C ⊕ O) K)
    (hT : T.coeff ≠ 0) (hC : ∀ c, Subsingleton (T.Leg (.inl (.inr (.inr c)))))
    (hO : ∀ o, Subsingleton (T.Leg (.inr o))) :
    ∃ P : PrivateData K B, classOfProduct (P.left O C) = ofRaw T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let extend (u : T.Leg (.inl (.inl ()))) (x : ∀ b : B, T.Leg (.inl (.inr (.inl b)))) :
      ∀ i, T.Leg i
    | .inl (.inl ()) => u
    | .inl (.inr (.inl b)) => x b
    | .inl (.inr (.inr c)) => a (.inl (.inr (.inr c)))
    | .inr o => a (.inr o)
  let P : PrivateData K B := {
    Center := T.Leg (.inl (.inl ()))
    Leg := fun b ↦ T.Leg (.inl (.inr (.inl b)))
    finiteCenter := inferInstance
    finiteLeg := fun _ ↦ inferInstance
    coeff := fun u x ↦ T.coeff (extend u x)
    coeff_ne := by
      intro hz
      have he : extend (a (.inl (.inl ()))) (fun b ↦ a (.inl (.inr (.inl b)))) = a := by
        funext i
        rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl
      apply ha
      rw [← he]
      exact congrFun (congrFun hz _) _ }
  refine ⟨P, ofRaw_eq_iff.mpr ?_⟩
  let R := Raw.withTrivial O (bookRaw (placeB C P.coeff))
  let e (i : BookSite B C ⊕ O) : R.Leg i ≃ T.Leg i := by
    rcases i with ((⟨⟩ | (b | c)) | o)
    · exact Equiv.refl _
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := Unit) (a _) (hC c)
    · exact equivSingletonLeg (A := PUnit) (a _) (hO o)
  apply Raw.reindex_equivalent e
  intro y
  apply congrArg T.coeff
  funext i
  rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl

/-- A nonzero raw tensor trivial on the left page and auxiliary sites is a right private class. -/
theorem exists_privateData_right_of_subsingleton (T : Raw.{0} (BookSite B C ⊕ O) K)
    (hT : T.coeff ≠ 0) (hB : ∀ b, Subsingleton (T.Leg (.inl (.inr (.inl b)))))
    (hO : ∀ o, Subsingleton (T.Leg (.inr o))) :
    ∃ P : PrivateData K C, classOfProduct (P.right O B) = ofRaw T := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let extend (u : T.Leg (.inl (.inl ()))) (x : ∀ c : C, T.Leg (.inl (.inr (.inr c)))) :
      ∀ i, T.Leg i
    | .inl (.inl ()) => u
    | .inl (.inr (.inl b)) => a (.inl (.inr (.inl b)))
    | .inl (.inr (.inr c)) => x c
    | .inr o => a (.inr o)
  let P : PrivateData K C := {
    Center := T.Leg (.inl (.inl ()))
    Leg := fun c ↦ T.Leg (.inl (.inr (.inr c)))
    finiteCenter := inferInstance
    finiteLeg := fun _ ↦ inferInstance
    coeff := fun u x ↦ T.coeff (extend u x)
    coeff_ne := by
      intro hz
      have he : extend (a (.inl (.inl ()))) (fun c ↦ a (.inl (.inr (.inr c)))) = a := by
        funext i
        rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl
      apply ha
      rw [← he]
      exact congrFun (congrFun hz _) _ }
  refine ⟨P, ofRaw_eq_iff.mpr ?_⟩
  let R := Raw.withTrivial O (bookRaw (placeC B P.coeff))
  let e (i : BookSite B C ⊕ O) : R.Leg i ≃ T.Leg i := by
    rcases i with ((⟨⟩ | (b | c)) | o)
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := Unit) (a _) (hB b)
    · exact Equiv.refl _
    · exact equivSingletonLeg (A := PUnit) (a _) (hO o)
  apply Raw.reindex_equivalent e
  intro y
  apply congrArg T.coeff
  funext i
  rcases i with ((⟨⟩ | (_ | _)) | _) <;> rfl

end SiteTensor.BookFactors

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IncrementFormat.lean
section

/-! # Site coordinates for the one-site increment

The first summand of `IncrementSite` indexes the intersection `I`. The second
indexes the added site (`none`) and the sites of `A ∖ I` (`some j`).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Sites used to append a common label. -/
abbrev IncrementSite (k m : ℕ) := Fin (k + 1) ⊕ Option (Fin m)

/-- Basis indices for the tensor product of the supplied diagonals. -/
def incrementOldInput (q k m L : ℕ) : IncrementSite k m → Type
  | .inl _ => Fin q × Fin L
  | .inr none => Fin L
  | .inr (some _) => Fin q

/-- Basis indices after appending a second label on the intersection. -/
def incrementSiteOutput (q k m : ℕ) : IncrementSite k m → Type
  | .inl _ => Fin q × Fin q
  | .inr _ => Fin q

instance (q k m L : ℕ) (i : IncrementSite k m) : Fintype (incrementOldInput q k m L i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Fin q × Fin L))
  | .inr none => inferInstanceAs (Fintype (Fin L))
  | .inr (some _) => inferInstanceAs (Fintype (Fin q))

instance (q k m : ℕ) (i : IncrementSite k m) : Fintype (incrementSiteOutput q k m i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Fin q × Fin q))
  | .inr _ => inferInstanceAs (Fintype (Fin q))

/-- Grouping the individual output site indices into the label record used in
coefficient extraction and the two diagonal specializations. -/
def incrementOutputCoordinate (q k m : ℕ) :
    (∀ i, incrementSiteOutput q k m i) ≃ IncrementCoordinate q k m where
  toFun x := {
    h := (x (.inl 0)).1
    a := (x (.inl 0)).2
    g := x (.inr none)
    hOther := fun j ↦ (x (.inl j.succ)).1
    v := fun j ↦ (x (.inl j.succ)).2
    hExtra := fun j ↦ x (.inr (some j)) }
  invFun c := fun i ↦ match i with
    | .inl j => Fin.cases (c.h, c.a) (fun t ↦ (c.hOther t, c.v t)) j
    | .inr none => c.g
    | .inr (some j) => c.hExtra j
  left_inv x := by
    funext i
    rcases i with j | j
    · refine Fin.cases ?_ (fun t ↦ ?_) j <;> rfl
    · cases j <;> rfl
  right_inv c := by rfl

/-- The first diagonal has label `s.1` at every site and the second has
label `s.2` at each site of the intersection. -/
def incrementTargetBasis (q k m : ℕ) (s : Fin q × Fin q) : ∀ i, incrementSiteOutput q k m i
  | .inl _ => s
  | .inr _ => s.1

/-- A coordinate of the tensor product of the two target diagonals survives
exactly when both labels are shared on their respective sets of sites. -/
theorem incrementTargetBasis_apply (F : Type*) [Field F] (q k m : ℕ)
    (x : ∀ i, incrementSiteOutput q k m i) :
    Crossing.basisTensor (F := F) (incrementTargetBasis q k m) x =
      let c := incrementOutputCoordinate q k m x
      if c.shared ∧ c.g = c.h ∧ (∀ j, c.v j = c.a) then 1 else 0 := by
  classical
  let c := incrementOutputCoordinate q k m x
  have match_iff (s : Fin q × Fin q) : x = incrementTargetBasis q k m s ↔
      (c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a) ∧ s = (c.h, c.a) := by
    constructor
    · intro heq
      subst x
      exact ⟨⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl, fun _ ↦ rfl⟩, rfl⟩
    · rintro ⟨⟨hshare, hg, hv⟩, rfl⟩
      funext i
      rcases i with j | j
      · refine Fin.cases ?_ (fun t ↦ ?_) j
        · rfl
        · exact Prod.ext (hshare.1 t) (hv t)
      · cases j with
        | none => exact hg
        | some j => exact hshare.2 j
  unfold Crossing.basisTensor
  simp_rw [match_iff]
  by_cases hc : c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a <;> simp [hc, c] at *

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IncrementRestriction.lean
section

/-! # Restriction of the product of common-label diagonals

The two input diagonals have independent labels `h : Fin q` and `l : Fin L`.
Their tensor product at the specified sites is a sum of pure coordinate
tensors indexed by `(h,l)`. We expand the local coefficient maps of the
increment proof into a many-site tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {F : Type*} [Field F]

/-- A basis term of the tensor product of the original `q`-diagonal on the
old sites and the `L`-diagonal on the intersection together with the new site. -/
def incrementSourceBasis (q k m L : ℕ) (s : Fin q × Fin L) :
    ∀ i, incrementOldInput q k m L i
  | .inl _ => s
  | .inr none => s.2
  | .inr (some _) => s.1

private def incrementLocalMatrices {q k m L : ℕ}
    (U : Fin q → Fin q → Fin L → F) (V : Fin k → Fin q → Fin q → Fin L → F)
    (Z : Fin q → Fin L → F) :
    ∀ i, incrementSiteOutput q k m i → incrementOldInput q k m L i → F
  | .inl j => Fin.cases
      (fun y s ↦ if y.1 = s.1 then U y.1 y.2 s.2 else 0)
      (fun j y s ↦ if y.1 = s.1 then V j y.1 y.2 s.2 else 0) j
  | .inr none => Z
  | .inr (some _) => fun (y h : Fin q) ↦ if y = h then 1 else 0

/-- Every member of `commonLabelRestrictions` is an actual restriction by
sitewise linear maps of the specified product of diagonals. -/
theorem isRestriction_of_mem_commonLabelRestrictions {q k m L : ℕ}
    {T : IncrementCoordinate q k m → F} (hT : T ∈ commonLabelRestrictions F q k m L) :
    Crossing.IsRestriction (T ∘ incrementOutputCoordinate q k m)
      (Crossing.basisTensor (incrementSourceBasis q k m L)) := by
  classical
  obtain ⟨U, V, Z, hT⟩ := hT
  apply (Crossing.restriction_basisTensor_iff _ _).mpr
  refine ⟨incrementLocalMatrices U V Z, fun x ↦ ?_⟩
  let c := incrementOutputCoordinate q k m x
  change T c = _
  rw [hT c, Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.prod_option, Fin.prod_univ_succ]
  change _ = ∑ h : Fin q, ∑ l : Fin L,
    ((if c.h = h then U c.h c.a l else 0) *
      (∏ j, if c.hOther j = h then V j (c.hOther j) (c.v j) l else 0)) *
        (Z c.g l * ∏ j, (if c.hExtra j = h then (1 : F) else 0))
  rw [Finset.sum_eq_single c.h]
  · simp only [ite_true, Fintype.prod_ite_zero, eq_self]
    by_cases ha : ∀ j, c.hOther j = c.h <;> by_cases hb : ∀ j, c.hExtra j = c.h <;>
      simp [IncrementCoordinate.shared, ha, hb]
  · intro h _ hne
    simp [Ne.symm hne]
  · simp

/-- Passing from the explicit locally label-preserving matrices to all local
linear maps also gives an inclusion of their Zariski closures. -/
theorem mem_restrictionClosure_of_mem_commonLabelClosure {q k m L : ℕ}
    {T : IncrementCoordinate q k m → F} (hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m L)) :
    T ∈ affineZariskiClosure {S | Crossing.IsRestriction (S ∘ incrementOutputCoordinate q k m)
      (Crossing.basisTensor (incrementSourceBasis q k m L))} :=
  fun p hp ↦ hT p fun S hS ↦ hp S (isRestriction_of_mem_commonLabelRestrictions hS)

/-- In the dependent local coordinate format the limiting tensor belongs to
the Zariski closure of the many-site restrictions of the source. -/
theorem mem_siteRestrictionClosure_of_mem_commonLabelClosure {q k m L : ℕ}
    {T : IncrementCoordinate q k m → F} (hT : T ∈ affineZariskiClosure
      (commonLabelRestrictions F q k m L)) :
    T ∘ incrementOutputCoordinate q k m ∈ affineZariskiClosure {S | Crossing.IsRestriction S
      (Crossing.basisTensor (incrementSourceBasis q k m L))} := by
  let f (x : ∀ i, incrementSiteOutput q k m i) : MvPolynomial (IncrementCoordinate q k m) F :=
    MvPolynomial.X (incrementOutputCoordinate q k m x)
  have heval (S : IncrementCoordinate q k m → F) :
      (fun x ↦ MvPolynomial.eval S (f x)) = S ∘ incrementOutputCoordinate q k m := by
    funext x
    simp [f]
  refine heval T ▸ mapsTo_affineZariskiClosure_of_polynomial f (fun S hS ↦ ?_) hT
  simp only [heval]
  exact isRestriction_of_mem_commonLabelRestrictions hS

/-- Border restriction between the two explicit tensor products of diagonals
in the increment argument. The required auxiliary dimension is linear in `q`. -/
theorem commonLabel_borderRestriction (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    Crossing.basisTensor (F := F) (incrementTargetBasis q k m) ∈
      affineZariskiClosure {S | Crossing.IsRestriction S (Crossing.basisTensor
        (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)))} := by
  have ht : Crossing.basisTensor (F := F) (incrementTargetBasis q k m) =
      commonLabelTarget F ∘ incrementOutputCoordinate q k m :=
    funext (incrementTargetBasis_apply F q k m)
  rw [ht]
  exact mem_siteRestrictionClosure_of_mem_commonLabelClosure (commonLabelTarget_mem_closure F q k m)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IncrementMasks.lean
section

/-! # Factoring the source and target of the common-label degeneration

In the ambient site set the three masks are the intersection `I`, the old
sites `A`, and `I ∪ {z}`. The fourth mask, `A ∪ {z}`, is the full site set.
The two independent labels in each basis presentation give the product of
the corresponding partially supported diagonal classes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

/-- The old sites that receive both labels. -/
def incrementJointMask (k m : ℕ) : Finset (IncrementSite k m) :=
  Finset.univ.map Function.Embedding.inl

/-- The occupied sites before inserting the new site. -/
def incrementOldMask (k m : ℕ) : Finset (IncrementSite k m) :=
  Finset.univ.erase (.inr none)

/-- The sites on which the auxiliary label is initially supplied. -/
def incrementAuxMask (k m : ℕ) : Finset (IncrementSite k m) :=
  insert (.inr none) (incrementJointMask k m)

private def bothLabels {α β : Type} {P Q : Prop} (h : P) (k : Q) :
    α × β ≃ (P → α) × (Q → β) where
  toFun x := (fun _ ↦ x.1, fun _ ↦ x.2)
  invFun x := (x.1 h, x.2 k)
  left_inv _ := rfl
  right_inv _ := rfl

private def leftLabel {α β : Type} {P Q : Prop} (h : P) (k : ¬Q) :
    α ≃ (P → α) × (Q → β) where
  toFun a := (fun _ ↦ a, fun z ↦ (k z).elim)
  invFun x := x.1 h
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun z ↦ (k z).elim)

private def rightLabel {α β : Type} {P Q : Prop} (h : ¬P) (k : Q) :
    β ≃ (P → α) × (Q → β) where
  toFun b := (fun z ↦ (h z).elim, fun _ ↦ b)
  invFun x := x.2 k
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun z ↦ (h z).elim) rfl

private def sourceLegEquiv (q k m L : ℕ) (i : IncrementSite k m) : incrementOldInput q k m L i ≃
    MaskLeg (incrementOldMask k m) (Fin q) i × MaskLeg (incrementAuxMask k m) (Fin L) i := by
  rcases i with j | j
  · exact bothLabels (by simp [incrementOldMask]) (by simp [incrementAuxMask, incrementJointMask])
  · cases j with
    | none => exact rightLabel (by simp [incrementOldMask]) (by simp [incrementAuxMask])
    | some j => exact leftLabel (by simp [incrementOldMask]) (by simp [incrementAuxMask, incrementJointMask])

private def targetLegEquiv (q k m : ℕ) (i : IncrementSite k m) : incrementSiteOutput q k m i ≃
    MaskLeg Finset.univ (Fin q) i × MaskLeg (incrementJointMask k m) (Fin q) i := by
  rcases i with j | j
  · exact bothLabels (Finset.mem_univ _) (by simp [incrementJointMask])
  · exact leftLabel (Finset.mem_univ _) (by simp [incrementJointMask])

/-- The supplied tensor is the product of the old and auxiliary diagonals. -/
theorem ofCoeffs_incrementSourceBasis (K : Type*) [Field K] (q k m L : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (incrementSourceBasis q k m L)) =
      ofRaw (Raw.maskDiagonal K (incrementOldMask k m) (Fin q)) *
        ofRaw (Raw.maskDiagonal K (incrementAuxMask k m) (Fin L)) := by
  classical
  apply basisTensor_eq_maskDiagonal_mul (K := K) (incrementOldMask k m) (incrementAuxMask k m)
    (incrementSourceBasis q k m L) (sourceLegEquiv q k m L)
  intro s t i
  rcases i with j | j
  · rfl
  · cases j with
    | none => exact Prod.ext (funext fun h ↦ by simp [incrementOldMask] at h) rfl
    | some j => exact Prod.ext rfl (funext fun h ↦ by simp [incrementAuxMask, incrementJointMask] at h)

/-- On the target, the first independent label occurs at all sites and the
second independent label occurs precisely in the intersection. -/
theorem ofCoeffs_incrementTargetBasis (K : Type*) [Field K] (q k m : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) =
      ofRaw (Raw.maskDiagonal K (Finset.univ : Finset (IncrementSite k m)) (Fin q)) *
        ofRaw (Raw.maskDiagonal K (incrementJointMask k m) (Fin q)) := by
  classical
  apply basisTensor_eq_maskDiagonal_mul (K := K) Finset.univ (incrementJointMask k m)
    (incrementTargetBasis q k m) (targetLegEquiv q k m)
  intro s t i
  rcases i with j | j
  · rfl
  · exact Prod.ext rfl (funext fun h ↦ by simp [incrementJointMask] at h)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IncrementEmbedding.lean
section

/-! # Enumerating the sites in a one-site increment -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Embed the coordinate format for an increment into the original site space.
The joint, old, auxiliary and full masks map to the four sets in the
diminishing-increments inequality. -/
theorem exists_incrementSite_embedding {X : Type*} [DecidableEq X]
    {I A : Finset X} (hI : I.Nonempty) (hIA : I ⊆ A) {z : X} (hz : z ∉ A) :
    ∃ e : IncrementSite (I.card - 1) (A \ I).card ↪ X,
      (incrementJointMask _ _).map e = I ∧ (incrementOldMask _ _).map e = A ∧
      (incrementAuxMask _ _).map e = insert z I ∧ Finset.univ.map e = insert z A := by
  have hcard : 0 < I.card := Finset.card_pos.mpr hI
  let i := (I.equivFinOfCardEq (show I.card = (I.card - 1) + 1 by omega)).symm
  let j := (A \ I).equivFin.symm
  let f : IncrementSite (I.card - 1) (A \ I).card → X
    | .inl k => i k
    | .inr none => z
    | .inr (some k) => j k
  have hInject : Function.Injective f := by
    have hi (k) := (i k).property
    have hj (k) := Finset.mem_sdiff.mp (j k).property
    rintro (a | _ | a) (b | _ | b) h <;> dsimp only [f] at h
    · exact congrArg Sum.inl (i.injective (Subtype.ext h))
    · exact (hz (h ▸ hIA (hi a))).elim
    · exact ((hj b).2 (h ▸ hi a)).elim
    · exact (hz (h.symm ▸ hIA (hi b))).elim
    · rfl
    · exact (hz (h.symm ▸ (hj b).1)).elim
    · exact ((hj a).2 (h.symm ▸ hi b)).elim
    · exact (hz (h ▸ (hj a).1)).elim
    · exact congrArg (fun k => Sum.inr (some k)) (j.injective (Subtype.ext h))
  let e : IncrementSite (I.card - 1) (A \ I).card ↪ X := ⟨f, hInject⟩
  have joint : (incrementJointMask _ _).map e = I := by
    ext x
    simp only [incrementJointMask, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, exists_exists_eq_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact (i k).property
    · intro hx
      exact ⟨i.symm ⟨x,hx⟩, by change (i (i.symm _) : X) = x; simp⟩
  have old : (incrementOldMask _ _).map e = A := by
    ext x
    simp only [incrementOldMask, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rcases k with k | _ | k
      · exact hIA (i k).property
      · exact (hk rfl).elim
      · exact (Finset.mem_sdiff.mp (j k).property).1
    · intro hx
      by_cases hin : x ∈ I
      · exact ⟨.inl (i.symm ⟨x,hin⟩), by simp, by change (i (i.symm _) : X) = x; simp⟩
      · have hj : x ∈ A \ I := Finset.mem_sdiff.mpr ⟨hx,hin⟩
        exact ⟨.inr (some (j.symm ⟨x,hj⟩)), by simp, by change (j (j.symm _) : X) = x; simp⟩
  have ez : e (.inr none) = z := rfl
  refine ⟨e, joint, old, ?_, ?_⟩
  · rw [incrementAuxMask, Finset.map_insert, ez, joint]
  · calc
      Finset.univ.map e = (insert (.inr none) (incrementOldMask _ _)).map e := by
        simp [incrementOldMask]
      _ = insert z A := by rw [Finset.map_insert, old, ez]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IncrementFieldTransfer.lean
section

/-! # The common-label comparison over arbitrary ground fields

The source and target have coefficients obtained by counting compatible labels.
Base change commutes with this presentation, so the degeneration over the
algebraic closure concerns the scalar extensions of the original two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

theorem Crossing.map_basisTensor {K E I J : Type*} [CommSemiring K] [CommSemiring E]
    [Fintype I] [Fintype J] {A : I → Type*} (f : K →+* E) (a : J → ∀ i, A i) (x : ∀ i, A i) :
    f (basisTensor (F := K) a x) = basisTensor (F := E) a x := by
  simp [basisTensor]

/-- Over the algebraic closure the base-changed target is in the fixed-format
closure of restrictions of the base-changed source. -/
theorem commonLabel_geometricRestriction (K : Type*) [Field K] (q k m : ℕ) :
    (fun b ↦ algebraMap K (AlgebraicClosure K)
      (Crossing.basisTensor (F := K) (incrementTargetBasis q k m) b)) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K (AlgebraicClosure K)
        (Crossing.basisTensor (F := K)
          (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)) a))} := by
  simpa only [Crossing.map_basisTensor] using commonLabel_borderRestriction (AlgebraicClosure K) q k m

/-- Comparison at every spectral point of the original field, including all finite fields. -/
theorem commonLabel_value_le (K : Type*) [Field K] (q k m : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (IncrementSite k m) K → _ → Prop)) :
    SiteTensor.coeffValue φ (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) ≤
      SiteTensor.coeffValue φ (Crossing.basisTensor (F := K)
        (incrementSourceBasis q k m (2 * (k+1) * (q-1) + 1))) :=
  SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K) φ _ _
    (commonLabel_geometricRestriction K q k m)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/SegmentAdditivity.lean
section

/-! # Adding a segment to a polytope

The homogeneous-flat part of the flat diagonal law glues together translated
vertex lists along the direction of a segment. Intersecting submodularity
controls the price of every successive translate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

private def translates (S : Finset E) (v : E) : ℕ → Finset E
  | 0 => S
  | n + 1 => S ∪ (translates S v n + {v})

private theorem subset_translates (S : Finset E) (v : E) (n : ℕ) :
    S ⊆ translates S v n := by
  cases n with
  | zero => rfl
  | succ n => exact Finset.subset_union_left

private theorem mem_lastTranslate {S : Finset E} {x : E} (hx : x ∈ S) (v : E) (n : ℕ) :
    x + n • v ∈ translates S v n := by
  induction n with
  | zero => simpa [translates] using hx
  | succ n ih =>
    apply Finset.mem_union_right
    rw [succ_nsmul, ← add_assoc]
    exact Finset.add_mem_add ih (Finset.mem_singleton_self _)

private theorem price_translates_le (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ) (S : Finset E) (hS : S.Nonempty) (v : E) (n : ℕ) :
    δ (translates S v n) ≤ δ S + n * (δ (S ∪ (S + {v})) - δ S) := by
  induction n with
  | zero => simp [translates]
  | succ n ih =>
    let P := translates S v n
    have hSP : S ⊆ P := subset_translates S v n
    have hP := hS.mono hSP
    let X := P + {v}
    let B := S ∪ (S + {v})
    have hSX : S + {v} ⊆ X := Finset.add_subset_add_right hSP
    have hSB : S + {v} ⊆ B := Finset.subset_union_right
    have hSI : S + {v} ⊆ X ∩ B := Finset.subset_inter hSX hSB
    have hS' : (S + {v}).Nonempty := hS.add (Finset.singleton_nonempty _)
    have hU : X ∪ B = translates S v (n+1) := by
      change X ∪ (S ∪ (S + {v})) = S ∪ X
      ext x
      simp only [Finset.mem_union]
      grind
    have hstep := hsubmod (A := X) (B := B) (hS'.mono hSI)
    have hinter := hmono hS' hSI
    have hX : δ X = δ P := htrans P hP v
    rw [hU, hX] at hstep
    rw [htrans S hS v] at hinter
    dsimp [B, P] at hstep
    push_cast
    linarith

variable [NormedSpace ℝ E]

/-- For a translation-invariant, monotone, intersecting-submodular price which is
subadditive for Minkowski addition and agrees with distance on pairs, adding
a segment of displacement `v` increases the price by exactly `‖v‖`. -/
theorem price_add_segment (δ : Finset E → ℝ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hpair : ∀ x y : E, δ {x, y} = dist x y)
    (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hseg : S + {0, v} = S ∪ (S + {v}) := by
    rw [show ({0, v} : Finset E) = {0} ∪ {v} by simp, Finset.add_union]
    change S + 0 ∪ (S + {v}) = _
    rw [add_zero]
  apply le_antisymm
  · simpa [hpair] using hsubadd S {0, v} hS (Finset.insert_nonempty _ _)
  rw [hseg]
  obtain ⟨x, hx⟩ := hS
  by_contra! hlt
  have hgap : 0 < ‖v‖ - (δ (S ∪ (S + {v})) - δ S) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (δ S / (‖v‖ - (δ (S ∪ (S + {v})) - δ S)))
  have hlarge := (div_lt_iff₀ hgap).mp hn
  have hupper := price_translates_le δ hmono htrans hsubmod S ⟨x, hx⟩ v n
  have hmem : ({x, x + n • v} : Finset E) ⊆ translates S v n := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨subset_translates S v n hx, mem_lastTranslate hx v n⟩
  have hlower := hmono (Finset.insert_nonempty _ _) hmem
  rw [hpair, dist_eq_norm', add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    Real.norm_natCast] at hlower
  linarith

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TriangleAdditivity.lean
section

/-! # Adding a triangle to a polytope

Adding a triangle and then its negative has the same effect as adding the
segments along its three oriented edges. Segment additivity and the planar
triangle law therefore force additivity upon just the first addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

/-- Differences of triangle vertices are precisely the subset sums of the three
oriented edge vectors. The identity also holds for degenerate triangles. -/
theorem triangle_add_neg_eq_segments (x y z : E) :
    ({x, y, z} : Finset E) + {-x, -y, -z} =
      ({0, y - x} : Finset E) + {0, z - y} + {0, x - z} := by
  ext t
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, zero_add, add_zero]
  simp only [or_and_right, exists_or, exists_eq_left']
  abel_nf
  tauto

/-- For a subadditive price with exact segment additivity and the planar triangle
law, Minkowski addition of a triangle is exactly additive. -/
theorem price_add_triangle (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsegment : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {0, v}) = δ S + ‖v‖)
    (htriangle : ∀ x y z : E, δ {x, y, z} = (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty) (x y z : E) :
    δ (S + {x, y, z}) = δ S + δ {x, y, z} := by
  let T : Finset E := {x, y, z}
  let U : Finset E := {-x, -y, -z}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hsum : δ ((S + T) + U) = δ S + (dist x y + dist y z + dist z x) := by
    rw [add_assoc, triangle_add_neg_eq_segments, ← add_assoc, ← add_assoc]
    repeat rw [hsegment _ _ _]
    · simp only [dist_eq_norm']
      ring
    all_goals repeat first | apply Finset.Nonempty.add | exact Finset.insert_nonempty _ _ | exact hS
  have h₂ := hsubadd (S + T) U (hS.add hT) hU
  rw [hsum] at h₂
  have hpriceT := htriangle x y z
  have hpriceU := htriangle (-x) (-y) (-z)
  simp only [dist_neg_neg] at hpriceU
  change δ (S + T) = δ S + δ T
  change δ T = _ at hpriceT
  change δ U = _ at hpriceU
  exact le_antisymm (hsubadd S T hS hT) (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/IncrementLimit.lean
section

/-! # Passing from finite diagonal labels to the one-site increment inequality -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The finite diagonal comparison for labels of size `q` implies the one-site
increment bound. Here `a, az, i, iz` are the prices of `A, A ∪ {z}, I, I ∪ {z}`
respectively. Restricting to `q = 2^n` bounds the logarithmic overhead independently of `n`. -/
theorem priceIncrement_of_finite_diagonal {r : ℕ} (hr : 0 < r) {a az i iz : ℝ}
    (hiz : 0 ≤ iz)
    (hfinite : ∀ q : ℕ, 2 ≤ q →
      (az + i) * Real.logb 2 q ≤ a * Real.logb 2 q +
        iz * Real.logb 2 (2 * r * (q - 1) + 1 : ℕ)) :
    az - a ≤ iz - i := by
  by_contra! h
  have hgap : 0 < az + i - a - iz := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((iz * Real.logb 2 (2 * r : ℕ)) / (az + i - a - iz))
  let n := m + 1
  let q := 2 ^ n
  have hq : 2 ≤ q := by
    dsimp [q, n]
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ m := by positivity
    omega
  have hlogq : Real.logb 2 q = n := by
    simp [q, Nat.cast_pow, Real.logb_pow]
  have hsize : 2 * r * (q - 1) + 1 ≤ 2 * r * q := by
    have heq : q = (q - 1) + 1 := by omega
    conv_rhs => rw [heq, Nat.mul_add, Nat.mul_one]
    omega
  have hlogL : Real.logb 2 (2 * r * (q - 1) + 1 : ℕ) ≤
      Real.logb 2 (2 * r : ℕ) + n := by
    rw [← hlogq, ← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact_mod_cast hsize
  have hcomp := (hfinite q hq).trans (add_le_add_right (mul_le_mul_of_nonneg_left hlogL hiz) _)
  rw [hlogq] at hcomp
  have hlarge : iz * Real.logb 2 (2 * r : ℕ) < n * (az + i - a - iz) := by
    exact (div_lt_iff₀ hgap).mp (hm.trans_le (by exact_mod_cast Nat.le_succ m))
  linarith

/-- Intersecting submodularity follows from the finite diagonal comparison on
overlaps of at least two sites, and the single wire bound on one-site overlaps.
The two cases are those in the proof of Lemma `lem:submod`. -/
theorem intersectingSubmodular_of_finite_diagonal {α : Type*} [DecidableEq α]
    (δ : Finset α → ℝ)
    (hnonneg : ∀ S : Finset α, S.Nonempty → 0 ≤ δ S)
    (hsingle : ∀ x : α, δ {x} = 0)
    (hwire : ∀ (A : Finset α) (x z : α), x ∈ A → z ∉ A →
      δ (insert z A) ≤ δ A + δ {x, z})
    (hfinite : ∀ (I A : Finset α) (z : α), 2 ≤ I.card → I ⊆ A → z ∉ A →
      ∀ q : ℕ, 2 ≤ q →
        (δ (insert z A) + δ I) * Real.logb 2 q ≤ δ A * Real.logb 2 q +
          δ (insert z I) * Real.logb 2 (2 * I.card * (q - 1) + 1 : ℕ)) :
    IntersectingSubmodular δ := by
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  by_cases htwo : 2 ≤ I.card
  · exact priceIncrement_of_finite_diagonal hcard (hnonneg _ (Finset.insert_nonempty _ _))
      (hfinite I A z htwo hIA hz)
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show I.card = 1 by omega)
    have hw := hwire A x z (hIA (Finset.mem_singleton_self x)) hz
    rw [hsingle, sub_zero, Finset.pair_comm z x]
    linarith

end SpectralBooks
end LinearAlgebra
end OAI

end
