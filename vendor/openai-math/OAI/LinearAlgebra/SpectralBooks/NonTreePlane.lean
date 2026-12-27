-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.Sector
import OAI.LinearAlgebra.SpectralBooks.MachineLookup
import OAI.Computability.BorderVNP.ModelGroundImage
import OAI.Computability.BorderVNP.FiniteProductReplay
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib
import OAI.Geometry.HyperbolicGroups.TangentRay
import OAI.Geometry.HyperbolicGroups.ConeData
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPower
import OAI.Geometry.HyperbolicGroups.MetricProduct
import OAI.LinearAlgebra.SpectralBooks.SquaredDistance
import OAI.LinearAlgebra.SpectralBooks.PriceBlowup
import OAI.LinearAlgebra.SpectralBooks.Book.BookFacetPrice

-- OAI/LinearAlgebra/SpectralBooks/BorderCircuitTransport.lean
section

/-! # Scalar extension for degree-component border circuits -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

private theorem circuitCoefficientVectors_eq_image (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (d s : ℕ) :
    circuitCoefficientVectors L σ d s = polynomialFamilyImage L (@circuitShapeCoordinates σ K _ s d) := by
  ext v
  exact mem_circuitCoefficientVectors_iff (K := K)

/-- Over an infinite ground field, testing membership in the Zariski closure of bounded-size
degree-component circuit outputs gives the same answer after any field extension. -/
theorem circuitClosure_map_iff {K L σ : Type*} [Field K] [Field L] [Algebra K L] [Infinite K]
    (d s : ℕ) (f : MvPolynomial σ K) :
    (degreeCoefficientVector d (MvPolynomial.map (algebraMap K L) f) ∈
      zeroLocus L (vanishingIdeal L (circuitCoefficientVectors L σ d s))) ↔
    (degreeCoefficientVector d f ∈ zeroLocus K (vanishingIdeal K (circuitCoefficientVectors K σ d s))) := by
  have hmap : degreeCoefficientVector d (MvPolynomial.map (algebraMap K L) f) =
      algebraMap K L ∘ degreeCoefficientVector d f := by
    funext m
    exact coeff_map _ _ _
  rw [hmap, circuitCoefficientVectors_eq_image K L, circuitCoefficientVectors_eq_image K K]
  exact mem_polynomialFamilyClosure_baseChange_iff L _ _

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BorderCharacteristic.lean
section

/-!
# Characteristic invariance of degree-component border circuit size

For a polynomial with integer coefficients, the border complexity of its image in a field
depends only on the characteristic. The common comparison field is the algebraic closure of
the prime field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

/-- Extending the coefficient field preserves degree-component border size. -/
theorem degreeBorderSizeAtMost_map_iff {P F σ : Type*} [Field P] [Field F]
    [Algebra P F] (d s : ℕ) (f : MvPolynomial σ P) :
    DegreeBorderSizeAtMost d s (MvPolynomial.map (algebraMap P F) f) ↔
      DegreeBorderSizeAtMost d s f := by
  let : Algebra P (AlgebraicClosure F) :=
    ((algebraMap F (AlgebraicClosure F)).comp (algebraMap P F)).toAlgebra
  let e : AlgebraicClosure P →ₐ[P] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure P) (AlgebraicClosure F) := e.toRingHom.toAlgebra
  have h := circuitClosure_map_iff (K := AlgebraicClosure P) (L := AlgebraicClosure F) d s
    (MvPolynomial.map (algebraMap P (AlgebraicClosure P)) f)
  unfold DegreeBorderSizeAtMost
  simp only [MvPolynomial.map_map] at h ⊢
  convert h using 3
  congr 2
  ext a
  exact (e.commutes a).symm

private theorem map_intCast_atMost_iff {σ : Type*} (d s : ℕ) (f : MvPolynomial σ ℤ)
    (P E : Type*) [Field P] [Field E] [Algebra P E] :
    DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom E) f) ↔
    DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom P) f) := by
  have h := degreeBorderSizeAtMost_map_iff (F := E) d s (MvPolynomial.map (Int.castRingHom P) f)
  rwa [MvPolynomial.map_map, show (algebraMap P E).comp (Int.castRingHom P) =
    Int.castRingHom E from Subsingleton.elim _ _] at h

/-- The border complexity of an integer polynomial agrees over all fields of a fixed
characteristic, including characteristic zero. -/
theorem degreeBorderSize_eq_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] {σ : Type*} (d : ℕ) (f : MvPolynomial σ ℤ) :
    degreeBorderSize d (MvPolynomial.map (Int.castRingHom F) f) =
      degreeBorderSize d (MvPolynomial.map (Int.castRingHom G) f) := by
  have equiv (s : ℕ) :
      DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom F) f) ↔
      DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom G) f) := by
    have compare (P : Type) [Field P] [Algebra P F] [Algebra P G] :=
      (map_intCast_atMost_iff d s f P F).trans (map_intCast_atMost_iff d s f P G).symm
    rcases CharP.char_is_prime_or_zero F p with hp | rfl
    · let : Fact p.Prime := ⟨hp⟩
      let := ZMod.algebra F p
      let := ZMod.algebra G p
      exact compare (ZMod p)
    · let : CharZero F := (CharP.charP_zero_iff_charZero F).mp inferInstance
      let : CharZero G := (CharP.charP_zero_iff_charZero G).mp inferInstance
      exact compare ℚ
  apply le_antisymm <;> apply (degreeBorderSize_le_iff ..).mpr
  · exact (equiv _).mpr ((degreeBorderSize_le_iff ..).mp le_rfl)
  · exact (equiv _).mp ((degreeBorderSize_le_iff ..).mp le_rfl)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CompanionBorderSize.lean
section

/-! # Transfer of the companion degree-component circuit lower bound -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial OAI.Computability.BorderVNP.Homogenize

variable {F σ : Type*} [Field F]

/-- One shared gate list makes every original register available. Scalar and
variable registers are free references in the companion model. -/
private theorem companion_program_wires {r : ℕ} (p : Program F σ r) :
    ∃ q : OAI.Computability.VPVNP.Program F σ p.cost, ∀ i, HasWire q (registerPolynomial p i) := by
  induction p with
  | nil => exact ⟨.nil, fun i => i.elim0⟩
  | @step r p gate ih =>
    obtain ⟨q, wires⟩ := ih
    cases gate with
    | constant a => exact ⟨q, Fin.cases (hasWire_const q a) wires⟩
    | input x => exact ⟨q, Fin.cases (hasWire_var q x) wires⟩
    | add a b =>
      obtain ⟨q', old, new⟩ := append_binary q .add (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩
    | sub a b =>
      obtain ⟨q', old, new⟩ := append_binary q .sub (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩
    | mul a b =>
      obtain ⟨q', old, new⟩ := append_binary q .mul (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩

private theorem circuitCoefficientVectors_subset_companion (d s : ℕ) :
    circuitCoefficientVectors F σ d s ⊆ OAI.Computability.BorderVNP.circuitImage F σ d s := by
  rintro _ ⟨r, p, o, bound, rfl⟩
  obtain ⟨q, available⟩ := companion_program_wires p
  obtain ⟨wire, hwire⟩ := available o
  exact ⟨p.cost, bound, ⟨q,wire⟩, congrArg (OAI.Computability.BorderVNP.coeffVector d) hwire⟩

/-- Over an arbitrary field, a degree-component circuit approximation transfers
to the companion geometric model at the identical gate count and degree. -/
theorem companion_borderSize_le_degreeBorderSize (d : ℕ) (f : MvPolynomial σ F) :
    OAI.Computability.BorderVNP.borderSize d f ≤ degreeBorderSize d f := by
  apply OAI.Computability.BorderVNP.borderSize_le_iff.mpr
  exact OAI.Computability.BorderVNP.imageClosure_mono (circuitCoefficientVectors_subset_companion d _)
    ((degreeBorderSize_le_iff d _ f).mp le_rfl)

/-- The same comparison holds for the actual ground-field circuit image over
an infinite field. -/
theorem companion_groundBorderSize_le_degreeBorderSize [Infinite F] (d : ℕ) (f : MvPolynomial σ F) :
    OAI.Computability.BorderVNP.groundBorderSize d f ≤ degreeBorderSize d f := by
  rw [← OAI.Computability.BorderVNP.borderSize_eq_groundBorderSize]
  exact companion_borderSize_le_degreeBorderSize d f

/-- The companion's ground-field size bound on an infinite field gives the
same degree-component lower bound with no loss in its real threshold. -/
theorem degreeBorderSizeAtLeast_of_companion_ground [Infinite F]
    (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) (lower : b ≤ (OAI.Computability.BorderVNP.groundBorderSize d f : ℝ)) :
    DegreeBorderSizeAtLeast d b f :=
  lower.trans (Nat.cast_le.mpr (companion_groundBorderSize_le_degreeBorderSize d f))

/-- A prime-field algebraic-closure bound on an integral polynomial works over
every field of that characteristic, including finite fields. -/
theorem degreeBorderSizeAtLeast_intCast_of_companion {K : Type*} [Field K]
    (p d : ℕ) [CharP K p] [CharP F p] (b : ℝ) (f : MvPolynomial σ ℤ)
    (lower : b ≤ (OAI.Computability.BorderVNP.groundBorderSize d (map (Int.castRingHom (AlgebraicClosure K)) f) : ℝ)) :
    DegreeBorderSizeAtLeast d b (map (Int.castRingHom F) f) := by
  have atClosure := degreeBorderSizeAtLeast_of_companion_ground d b _ lower
  unfold DegreeBorderSizeAtLeast at atClosure ⊢
  rw [degreeBorderSize_eq_of_charP F (AlgebraicClosure K) p d f]
  exact atClosure

/-- A degree-by-length profile bound has the same threshold lengths and
exponent after changing to the native circuit model and coefficient field. -/
theorem eventually_degreeBorderSizeAtLeast_intCast_of_companion
    {K : Type*} [Field K] (p : ℕ) [CharP K p] [CharP F p]
    {ι : ℕ → Type*} (f : ∀ n, MvPolynomial (ι n) ℤ) (bound : ℕ → ℝ)
    (lower : ∀ᶠ n in Filter.atTop, bound n ≤
      (OAI.Computability.BorderVNP.groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (f n)) : ℝ)) :
    ∀ᶠ n in Filter.atTop, DegreeBorderSizeAtLeast n (bound n) (map (Int.castRingHom F) (f n)) :=
  lower.mono fun n hn => degreeBorderSizeAtLeast_intCast_of_companion p n (bound n) (f n) hn

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ParseSpan.lean
section

/-!
# Homogeneous components of arithmetic circuits in the parse table

For each degree, expand linear dependencies between gates in topological order.
In degree one only variable inputs remain. In a higher degree only products of
positive-degree components of earlier registers remain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial Finset.HasAntidiagonal

noncomputable section

variable {K σ : Type*} [CommRing K]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Multiplication of homogeneous components is convolution in the total degree. -/
theorem homogeneousComponent_product (d : ℕ) (f g : MvPolynomial σ K) :
    homogeneousComponent d (f * g) =
      ∑ uv ∈ antidiagonal d,
        homogeneousComponent uv.1 f * homogeneousComponent uv.2 g := by
  let A := homogeneousSubmodule σ K
  have h (x : MvPolynomial σ K) (j : ℕ) :
      (DirectSum.decompose A x j : MvPolynomial σ K) = homogeneousComponent j x :=
    MvPolynomial.decomposition.decompose'_apply x j
  rw [← h]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp_rw [h]

/-- The generators admitted by `M` only need to involve registers older than the output.
In the program's register convention, the most recent register has index zero. -/
private theorem homogeneousComponent_register_mem {r d : ℕ} (p : Program K σ r) (o : Fin r)
    (hd : 0 < d) (M : Submodule K (MvPolynomial σ K))
    (hX : d = 1 → ∀ x : σ, X x ∈ M)
    (hprod : ∀ a b : Fin r, o < a → o < b → ∀ u v : ℕ, 0 < u → 0 < v → u + v = d →
      homogeneousComponent u (registerPolynomial p a) *
        homogeneousComponent v (registerPolynomial p b) ∈ M) :
    homogeneousComponent d (registerPolynomial p o) ∈ M := by
  induction p with
  | nil => exact o.elim0
  | @step r p gate ih =>
    refine Fin.cases (motive := fun o ↦ (∀ a b : Fin (r+1), o < a → o < b →
        ∀ u v : ℕ, 0 < u → 0 < v → u + v = d →
          homogeneousComponent u (registerPolynomial (p.step gate) a) *
            homogeneousComponent v (registerPolynomial (p.step gate) b) ∈ M) →
        homogeneousComponent d (registerPolynomial (p.step gate) o) ∈ M)
        ?_ (fun i hi ↦ ?_) o hprod
    · intro h
      have hprev (i : Fin r) : homogeneousComponent d (registerPolynomial p i) ∈ M :=
        ih i fun a b _ _ ↦ h a.succ b.succ (Fin.succ_pos _) (Fin.succ_pos _)
      rw [registerPolynomial_zero]
      cases gate with
      | constant z =>
        simp [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_C σ z), hd.ne']
      | input x =>
        by_cases h1 : d = 1
        · simpa [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_X K x), h1] using hX h1 x
        · simp [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_X K x), h1]
      | add i j => simpa only [gatePolynomial, map_add] using M.add_mem (hprev i) (hprev j)
      | sub i j => simpa only [gatePolynomial, map_sub] using M.sub_mem (hprev i) (hprev j)
      | mul i j =>
        simp only [gatePolynomial, homogeneousComponent_product]
        apply M.sum_mem
        rintro ⟨u, v⟩ huv
        have huv' : u + v = d := mem_antidiagonal.mp huv
        by_cases hu : u = 0
        · subst u
          simp only [zero_add] at huv'
          subst v
          simpa only [homogeneousComponent_zero, MvPolynomial.smul_eq_C_mul] using
            M.smul_mem ((registerPolynomial p i).coeff 0) (hprev j)
        by_cases hv : v = 0
        · subst v
          simp only [add_zero] at huv'
          subst u
          simpa only [homogeneousComponent_zero, MvPolynomial.smul_eq_C_mul, mul_comm] using
            M.smul_mem ((registerPolynomial p j).coeff 0) (hprev i)
        exact h i.succ j.succ (Fin.succ_pos _) (Fin.succ_pos _) u v
          (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv) huv'
    · exact ih i fun a b ha hb ↦ hi a.succ b.succ (Fin.succ_lt_succ_iff.mpr ha)
          (Fin.succ_lt_succ_iff.mpr hb)

/-- Linear coefficients for a register's degree-one parse table entry. -/
theorem exists_parse_linear [Fintype σ] {r : ℕ} (p : Program K σ r) (g : Fin r) :
    ∃ c : σ → K, homogeneousComponent 1 (registerPolynomial p g) = ∑ i, C (c i) * X i := by
  let M := Submodule.span K (Set.range (X : σ → MvPolynomial σ K))
  have h := homogeneousComponent_register_mem p g (by decide : 0 < 1) M
    (fun _ x ↦ Submodule.subset_span ⟨x, rfl⟩) (fun a b _ _ u v hu hv hsum ↦ by omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  exact ⟨c, by simpa only [MvPolynomial.smul_eq_C_mul] using hc.symm⟩

/-- Product coefficients for a register's degree-`k + 2` parse table entry. -/
theorem exists_parse_product {r : ℕ} (p : Program K σ r) (g : Fin r) (k : ℕ) :
    ∃ c : Fin (k+1) × Fin r × Fin r → K,
      homogeneousComponent (k+2) (registerPolynomial p g) = ∑ q, C (c q) *
        homogeneousComponent (q.1.val+1) (registerPolynomial p q.2.1) *
        homogeneousComponent (k-q.1.val+1) (registerPolynomial p q.2.2) := by
  let product (q : Fin (k+1) × Fin r × Fin r) :=
    homogeneousComponent (q.1.val+1) (registerPolynomial p q.2.1) *
      homogeneousComponent (k-q.1.val+1) (registerPolynomial p q.2.2)
  let M := Submodule.span K (Set.range product)
  have h := homogeneousComponent_register_mem p g (by omega : 0 < k+2) M (by omega)
    (fun a b _ _ u v hu hv huv ↦ by
      apply Submodule.subset_span
      refine ⟨(⟨u-1, by omega⟩, a, b), ?_⟩
      simp only [product]
      rw [show u - 1 + 1 = u by omega, show k - (u - 1) + 1 = v by omega])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  exact ⟨c, by simpa only [product, MvPolynomial.smul_eq_C_mul, mul_assoc] using hc.symm⟩

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/GateTrim.lean
section

/-! # Bounding the register count of division-free programs

Inputs and constants cost no arithmetic operations. We can defer their
introduction until they occur as operands of a charged gate or as the output.
Each binary operation then uses at most three new registers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {F I : Type*} [CommRing F]

private def outputs {r : ℕ} (p : Program F I r) : Set (MvPolynomial I F) :=
  Set.range (registerPolynomial p)

private def available {r : ℕ} (p : Program F I r) : Set (MvPolynomial I F) :=
  outputs p ∪ (Set.range C ∪ Set.range X)

private theorem outputs_step {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    outputs p ⊆ outputs (p.step g) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, rfl⟩

private theorem available_mono {r m : ℕ} {p : Program F I r} {q : Program F I m}
    (h : outputs p ⊆ outputs q) : available p ⊆ available q :=
  Set.union_subset_union_left _ h

/-- Materialize a single deferred input or constant, if required. -/
private theorem materialize {r : ℕ} (p : Program F I r) {f : MvPolynomial I F}
    (h : f ∈ available p) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ r + 1 ∧ q.cost = p.cost ∧
      outputs p ⊆ outputs q ∧ f ∈ outputs q := by
  rcases h with h | ⟨c, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨r, p, by omega, rfl, Set.Subset.rfl, h⟩
  · exact ⟨r + 1, p.step (.constant c), le_rfl, rfl, outputs_step _ _, 0, rfl⟩
  · exact ⟨r + 1, p.step (.input i), le_rfl, rfl, outputs_step _ _, 0, rfl⟩

private theorem binary_step {r : ℕ} (p : Program F I r) {f h : MvPolynomial I F}
    (hf : f ∈ available p) (hh : h ∈ available p)
    (g : ∀ {n}, Fin n → Fin n → Gate F I (Fin n))
    (op : MvPolynomial I F → MvPolynomial I F → MvPolynomial I F)
    (hc : ∀ {n} (i j : Fin n), (g i j).cost = 1)
    (hv : ∀ {n} (i j : Fin n) (v : Fin n → MvPolynomial I F),
      gatePolynomial (g i j) v = op (v i) (v j)) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ r + 3 ∧ q.cost = p.cost + 1 ∧
      available p ⊆ available q ∧ op f h ∈ available q := by
  obtain ⟨a, A, ha, hAc, hA, hfA⟩ := materialize p hf
  obtain ⟨b, B, hb, hBc, hB, hhB⟩ := materialize A (available_mono hA hh)
  obtain ⟨i, hi⟩ := hB hfA
  obtain ⟨j, hj⟩ := hhB
  refine ⟨b + 1, B.step (g i j), by omega, ?_, ?_, Or.inl ⟨0, ?_⟩⟩
  · simp only [Program.cost, hc, hBc, hAc]
  · exact available_mono (hA.trans (hB.trans (outputs_step _ _)))
  · rw [registerPolynomial_zero, hv, hi, hj]

private theorem registers_available_step {r m : ℕ} {p : Program F I r} {q : Program F I m}
    (g : Gate F I (Fin r)) (h : ∀ i, registerPolynomial p i ∈ available q)
    (hg : gatePolynomial g (registerPolynomial p) ∈ available q) :
    ∀ i, registerPolynomial (p.step g) i ∈ available q :=
  Fin.cases hg h

private theorem defer_sources {r : ℕ} (p : Program F I r) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ 3 * p.cost ∧ q.cost = p.cost ∧
      ∀ i, registerPolynomial p i ∈ available q := by
  induction p with
  | nil => exact ⟨0, .nil, le_rfl, rfl, fun i => i.elim0⟩
  | step p gate ih =>
    obtain ⟨m, q, hm, hq, h⟩ := ih
    have binary (g : ∀ {n}, Fin n → Fin n → Gate F I (Fin n))
        (op : MvPolynomial I F → MvPolynomial I F → MvPolynomial I F)
        (hc : ∀ {n} (i j : Fin n), (g i j).cost = 1)
        (hv : ∀ {n} (i j : Fin n) (v : Fin n → MvPolynomial I F),
          gatePolynomial (g i j) v = op (v i) (v j)) (i j) :
        ∃ (k : ℕ) (Q : Program F I k), k ≤ 3 * (p.step (g i j)).cost ∧
          Q.cost = (p.step (g i j)).cost ∧
          ∀ z, registerPolynomial (p.step (g i j)) z ∈ available Q := by
      obtain ⟨k, Q, hk, hQc, hQ, hnew⟩ := binary_step q (h i) (h j) g op hc hv
      refine ⟨k, Q, ?_, ?_, registers_available_step _ (fun z => hQ (h z)) ?_⟩
      · simp only [Program.cost, hc]
        omega
      · simp only [Program.cost, hc, hQc, hq]
      · rwa [hv]
    cases gate with
    | constant c =>
      exact ⟨m, q, hm, hq, registers_available_step _ h (Or.inr (Or.inl ⟨c, rfl⟩))⟩
    | input i =>
      exact ⟨m, q, hm, hq, registers_available_step _ h (Or.inr (Or.inr ⟨i, rfl⟩))⟩
    | add i j => exact binary Gate.add (· + ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j
    | sub i j => exact binary Gate.sub (· - ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j
    | mul i j => exact binary Gate.mul (· * ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j

/-- An output computed in at most `s` arithmetic operations has a program
with the same operation bound and at most `3 * s + 1` registers. -/
theorem exists_bounded_register_program {r s : ℕ} (p : Program F I r) (o : Fin r)
    (hs : p.cost ≤ s) :
    ∃ (m : ℕ) (q : Program F I m) (i : Fin m), m ≤ 3 * s + 1 ∧ q.cost ≤ s ∧
      registerPolynomial q i = registerPolynomial p o := by
  obtain ⟨a, A, ha, hAc, hA⟩ := defer_sources p
  obtain ⟨b, B, hb, hBc, _, i, hi⟩ := materialize A (hA o)
  exact ⟨b, B, i, by omega, by omega, hi⟩

private theorem pad_output {r m : ℕ} (p : Program F I m) (o : Fin m) (hm : m ≤ r) :
    ∃ (q : Program F I r) (i : Fin r), registerPolynomial q i = registerPolynomial p o := by
  induction hm with
  | refl => exact ⟨p, o, rfl⟩
  | step h ih =>
    obtain ⟨q, i, hi⟩ := ih
    exact ⟨q.step (.constant 0), i.succ, hi⟩

/-- A circuit of cost at most `s` may use a fixed register format with its
distinguished output in slot zero, uniformly in the circuit and its output. -/
theorem exists_fixed_register_program {r s : ℕ} (p : Program F I r) (o : Fin r)
    (hs : p.cost ≤ s) :
    ∃ q : Program F I (3 * s + 3), registerPolynomial q 0 = registerPolynomial p o := by
  obtain ⟨m, q, i, hm, _, hi⟩ := exists_bounded_register_program p o hs
  obtain ⟨v, j, hj⟩ := pad_output q i hm
  refine ⟨(v.step (.constant 0)).step (.add j.succ 0), ?_⟩
  simpa [gatePolynomial] using hj.trans hi

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/VNP/WeightedClosing.lean
section

/-! # Closing the weighted contraction at a boundary point

This file proves the concluding finite identities of Sections 10 and 11 of the VNP companion.
Each monomial carries a matrix depending linearly on its coefficient. The live program and
substituted contractions are compared only after all assignments contributing to a monomial
have been added. All identities hold in positive characteristic as well as characteristic zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace VNP

open MvPolynomial Matrix

noncomputable section

variable {K E ι σ τ : Type*} [Field K] [Field E] [Algebra K E]

/-- Apply the matrix weight for each monomial and add. The weights are indexed by exponents
and are linear over the prime field in the application to the signed witness. -/
def pinMatrix (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (P : MvPolynomial σ E) : Matrix ι ι K :=
  (Finsupp.lsum K W) P.coeff

@[simp] theorem pinMatrix_monomial (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (μ : σ →₀ ℕ) (a : E) :
    pinMatrix W (monomial μ a) = W μ a := by
  apply Finsupp.lsum_single

@[simp] theorem pinMatrix_sum {η : Type*} (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K)
    (s : Finset η) (P : η → MvPolynomial σ E) :
    pinMatrix W (∑ j ∈ s, P j) = ∑ j ∈ s, pinMatrix W (P j) := by
  have he : (∑ j ∈ s, P j).coeff = ∑ j ∈ s, (P j).coeff := by
    ext; simp
  simp only [pinMatrix, he, map_sum]

/-- One designated nonzero residue makes the two finite contraction identities incompatible. -/
theorem weighted_diagonal_impossible [Fintype ι] [DecidableEq ι] (Ω Z : ι → K)
    (H : ι) (hH : Ω H ≠ 0) (M : Matrix ι ι K)
    (hrow : ∀ i, ∑ j, M i j * Ω j = Z i * Ω i)
    (hprogram : ∀ j, Z j = (if j = H then 1 else 0) + ∑ i, M i j) : False := by
  have h : (∑ j, Z j * Ω j) = Ω H + ∑ j, Z j * Ω j := calc
    _ = ∑ j, ((if j = H then 1 else 0) + ∑ i, M i j) * Ω j :=
      Finset.sum_congr rfl fun j _ => congrArg (· * Ω j) (hprogram j)
    _ = Ω H + ∑ j, ∑ i, M i j * Ω j := by
      simp [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul]
    _ = _ := by rw [Finset.sum_comm (f := fun j i => M i j * Ω j)]; simp_rw [hrow]
  apply hH
  exact add_right_cancel (show Ω H + (∑ j, Z j * Ω j) = 0 + _ by rw [zero_add]; exact h.symm)

/-- The finite contraction argument of the border stretch theorem. `F i` is the polynomial
of queried entries before any wire shortening. Its substitution by `Y` has an exact expansion
into weighted assignments, after all wires have been shortened. The live query is `F i(c)`.
This statement allows coefficients of the assignments to lie in an extension field. -/
theorem boundary_program_impossible [Fintype ι] [DecidableEq ι]
    (W : (σ →₀ ℕ) → E →ₗ[K] Matrix ι ι K) (Ω : ι → K) (H : ι) (hH : Ω H ≠ 0)
    (Y : τ → MvPolynomial σ E) (c : τ → K) (F : ι → MvPolynomial τ K)
    (L : ℕ) (degree : ∀ i, ((aeval Y) (F i)).totalDegree ≤ L)
    (hpins : ∀ G : MvPolynomial τ K, ((aeval Y) G).totalDegree ≤ L →
      pinMatrix W ((aeval Y) G) *ᵥ Ω = eval c G • Ω)
    (A : ι → Type*) [∀ i, Fintype (A i)] (μ : (i : ι) → A i → σ →₀ ℕ)
    (a : (i : ι) → A i → E)
    (hexp : ∀ i, (aeval Y) (F i) = ∑ e, monomial (μ i e) (a i e))
    (hprogram : ∀ j, eval c (F j) = (if j = H then 1 else 0) +
      ∑ i, ∑ e, W (μ i e) (a i e) i j) : False := by
  let M : Matrix ι ι K := fun i j => pinMatrix W ((aeval Y) (F i)) i j
  apply weighted_diagonal_impossible Ω (fun i => eval c (F i)) H hH M
  · intro i
    exact congrFun (hpins (F i) (degree i)) i
  · intro j
    rw [hprogram j]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [M, hexp, Matrix.sum_apply]

end
end VNP

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/AxisRigidity.lean
section

/-!
# Rigidity of the marked axes

In the normalized configuration of Lemma `axis-rigidity`, contraction of the
marked radii and equality in the sum of diameters force equality on every
radius. CAT(0) comparison then recovers the Euclidean metric between all the
points on different marked axes, including the interiors of the segments.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

variable {X : Type*} [MetricSpace X] {D : ℕ}

/-- Saturation of the total diameter forces every diameter and radius to
attain its Euclidean length. The two Boolean values index opposite signs. -/
theorem axis_diameters_and_radii_of_sum (o : X) (x : Fin D → Bool → X)
    {r : ℝ} (hr : ∀ i b, dist o (x i b) ≤ r)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * r * D) :
    (∀ i, dist (x i false) (x i true) = 2 * r) ∧
      (∀ i b, dist o (x i b) = r) := by
  have htri (i : Fin D) :
      dist (x i false) (x i true) ≤ dist o (x i false) + dist o (x i true) := by
    simpa only [dist_comm (x i false) o] using dist_triangle (x i false) o (x i true)
  have hdiam (i : Fin D) : dist (x i false) (x i true) ≤ 2 * r := by
    linarith [htri i, hr i false, hr i true]
  have hsum' : ∑ i, dist (x i false) (x i true) = ∑ _ : Fin D, (2 * r : ℝ) := by
    simpa [mul_comm] using hsum
  have heq (i : Fin D) : dist (x i false) (x i true) = 2 * r :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => hdiam k)).mp hsum' i (Finset.mem_univ i)
  refine ⟨heq, ?_⟩
  intro i b
  cases b <;> linarith [heq i, htri i, hr i false, hr i true]

/-- The unit-normalized form of diameter saturation. -/
theorem axis_diameters_and_radii (o : X) (x : Fin D → Bool → X)
    (hr : ∀ i b, dist o (x i b) ≤ 1)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * D) :
    (∀ i, dist (x i false) (x i true) = 2) ∧ (∀ i b, dist o (x i b) = 1) := by
  simpa using axis_diameters_and_radii_of_sum o x hr (by simpa using hsum)

/-- Arclength parametrization of a marked unit diameter on `[-1,1]`, from
the negative endpoint to the positive endpoint. -/
noncomputable def axisSegment (h : CATZero X) (a b : X) (s : ℝ) : X :=
  CATZero.segment h a b ((s + 1) / 2)

private theorem axis_parameter {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (s + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem dist_axisSegment (h : CATZero X) {a b : X} (hab : dist a b = 2)
    {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    dist (axisSegment h a b s) (axisSegment h a b t) = |s - t| := by
  rw [axisSegment, axisSegment, (CATZero.segment_spec h a b).2.2 _ (axis_parameter hs) _
    (axis_parameter ht), hab, ← sub_div, add_sub_add_right_eq_sub, abs_div]
  norm_num

theorem axis_origin_eq_mid (h : CATZero X) {o a b : X} (hab : dist a b = 2)
    (ha : dist o a = 1) (hb : dist o b = 1) : o = CATZero.mid h a b := by
  apply CATZero.eq_segment_of_dist h (t := 1/2) (by norm_num)
  · rw [dist_comm, ha, hab]
    norm_num
  · rw [hb, hab]
    norm_num

theorem axisSegment_zero (h : CATZero X) {o a b : X} (hab : dist a b = 2)
    (ha : dist o a = 1) (hb : dist o b = 1) : axisSegment h a b 0 = o := by
  simpa only [axisSegment, zero_add, CATZero.mid] using (axis_origin_eq_mid h hab ha hb).symm

/-- CAT(0) comparison on both halves of a marked diameter. If the squared
distances to its endpoints are bounded by the Euclidean perpendicular
values, every point on the diameter has that perpendicular distance. -/
theorem axis_perpendicular_distance (h : CATZero X) {o a b : X} (z : X)
    (hab : dist a b = 2) (ha : dist o a = 1) (hb : dist o b = 1)
    (hza : dist z a ^ 2 ≤ dist z o ^ 2 + 1)
    (hzb : dist z b ^ 2 ≤ dist z o ^ 2 + 1)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    dist z (axisSegment h a b s) ^ 2 = dist z o ^ 2 + s ^ 2 := by
  have upper (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      dist z (axisSegment h a b t) ^ 2 ≤ dist z o ^ 2 + t ^ 2 := by
    let u := (t + 1) / 2
    have hu : u ∈ Set.Icc (0 : ℝ) 1 := axis_parameter ht
    have hc := CATZero.segment_cn h a b z hu
    change dist z (axisSegment h a b t) ^ 2 ≤ _ at hc
    rw [hab] at hc
    have hl := mul_le_mul_of_nonneg_left hza (sub_nonneg.mpr hu.2)
    have hr := mul_le_mul_of_nonneg_left hzb hu.1
    dsimp only [u] at *
    linarith
  have hneg : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hsep : dist (axisSegment h a b s) (axisSegment h a b (-s)) = 2 * |s| := by
    rw [dist_axisSegment h hab hs hneg, show s - -s = 2 * s by ring, abs_mul]
    norm_num
  have hmid : o = CATZero.mid h (axisSegment h a b s) (axisSegment h a b (-s)) := by
    apply CATZero.eq_segment_of_dist h (t := 1/2) (by norm_num)
    · rw [← axisSegment_zero h hab ha hb, dist_axisSegment h hab hs hzero, hsep, sub_zero]
      ring
    · rw [← axisSegment_zero h hab ha hb, dist_axisSegment h hab hzero hneg, hsep, zero_sub,
        neg_neg]
      ring
  have hc := CATZero.mid_cn h (axisSegment h a b s) (axisSegment h a b (-s)) z
  rw [← hmid, hsep, mul_pow, sq_abs] at hc
  exact le_antisymm (upper s hs) (by linarith [upper (-s) hneg])

/-- The Euclidean cross-distance formula for all pairs of points on
distinct marked diameters, up to and including the endpoints. -/
theorem axis_cross_distance (h : CATZero X) (o : X) (x : Fin D → Bool → X)
    (hr : ∀ i b, dist o (x i b) ≤ 1)
    (hsum : ∑ i, dist (x i false) (x i true) = 2 * D)
    (hcross : ∀ i j, i ≠ j → ∀ a b, dist (x i a) (x j b) ≤ Real.sqrt 2)
    {i j : Fin D} (hij : i ≠ j) {s t : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    dist (axisSegment h (x i false) (x i true) s) (axisSegment h (x j false) (x j true) t) ^ 2 =
      s ^ 2 + t ^ 2 := by
  obtain ⟨hd, hu⟩ := axis_diameters_and_radii o x hr hsum
  let p := axisSegment h (x i false) (x i true) s
  have hpo : dist p o = |s| := by
    rw [← axisSegment_zero h (hd i) (hu i false) (hu i true)]
    exact (dist_axisSegment h (hd i) hs (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)).trans
      (by rw [sub_zero])
  have hendpoint (b : Bool) : dist p (x j b) ^ 2 = 1 + s ^ 2 := by
    have hup (a : Bool) : dist (x j b) (x i a) ^ 2 ≤ dist (x j b) o ^ 2 + 1 := by
      have hsqrt := sq_le_sq₀ (dist_nonneg (x := x j b) (y := x i a)) (Real.sqrt_nonneg 2)
      have hsquare := hsqrt.mpr (hcross j i hij.symm b a)
      rw [Real.sq_sqrt (by norm_num)] at hsquare
      rw [dist_comm (x j b) o, hu]
      linarith
    rw [dist_comm]
    have he := axis_perpendicular_distance h (x j b) (hd i) (hu i false) (hu i true)
      (hup false) (hup true) hs
    simpa [p, dist_comm (x j b) o, hu] using he
  have hup (b : Bool) : dist p (x j b) ^ 2 ≤ dist p o ^ 2 + 1 := by
    rw [hendpoint, hpo, sq_abs]
    linarith
  have he := axis_perpendicular_distance h p (hd j) (hu j false) (hu j true)
    (hup false) (hup true) ht
  rwa [hpo, sq_abs] at he

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ConeTranslate.lean
section

/-! Signed translations along an axis in a CAT(0) cone. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

variable {X : Type*} [MetricSpace X] (T : ConeData X) (h : CATZero X)

/-- Translate by a signed amount along the axis whose ends are `c` and `d`. -/
noncomputable def signedTranslate (c d : X) (t : ℝ) (x : X) : X :=
  if 0 ≤ t then T.translate h c t x else T.translate h d (-t) x

/-- On the parallel set, the pairing is affine in the signed displacement. -/
theorem pairing_signedTranslate {c d x y : X} (hop : T.Opposite c d)
    (hx : T.Parallel c d x) (hy : T.Parallel c d y) (t : ℝ) :
    T.pairing x (signedTranslate T h c d t y) = T.pairing x y + t * T.pairing c x := by
  by_cases ht : 0 ≤ t
  · simp only [signedTranslate, ht, ↓reduceIte]
    exact T.pairing_translate h hop hx hy ht
  · simp only [signedTranslate, ht, ↓reduceIte]
    rw [T.pairing_translate h (hop.symm T)
      (hx.symm T) (hy.symm T) (neg_nonneg.mpr (le_of_not_ge ht))]
    have he : T.pairing d x = -T.pairing c x := by
      unfold ConeData.Parallel at hx
      linarith
    rw [he, neg_mul_neg]

/-- The pairings of signed translates split off a Euclidean coordinate when
both base points are orthogonal to the axis. -/
theorem pairing_signedTranslates_of_orthogonal {c d x y : X} (hop : T.Opposite c d)
    (hc : T.normSq c = 1) (hcx : T.pairing c x = 0) (hdx : T.pairing d x = 0)
    (hcy : T.pairing c y = 0) (hdy : T.pairing d y = 0) (s t : ℝ) :
    T.pairing (signedTranslate T h c d s x) (signedTranslate T h c d t y) =
      T.pairing x y + s * t := by
  have hx : T.Parallel c d x := by simp [ConeData.Parallel, hcx, hdx]
  have hy : T.Parallel c d y := by simp [ConeData.Parallel, hcy, hdy]
  have hd : T.normSq d = 1 := hop.1.symm.trans hc
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
  · simp [signedTranslate, hs, ht, T.pairing_translates_same h hop hx hy hs ht, hcy, hcx, hc]
  · have ht' : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
    simp [signedTranslate, hs, ht, T.pairing_translates_opposite h hop hx hy hs ht', hcy, hcx, hc]
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    simp [signedTranslate, hs, ht, T.pairing_translates_opposite h (hop.symm T) (hx.symm T)
      (hy.symm T) hs' ht, hdy, hdx, hd]
  · have hs' : 0 ≤ -s := neg_nonneg.mpr (le_of_not_ge hs)
    have ht' : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht)
    simp [signedTranslate, hs, ht, T.pairing_translates_same h (hop.symm T) (hx.symm T)
      (hy.symm T) hs' ht', hdy, hdx, hd]

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ConeFlat.lean
section

/-!
# Euclidean flats spanned by orthogonal axes

In a CAT(0) cone, suppose the two unit endpoints of each marked axis are
opposite and every pairing between different axes vanishes. Successive
translations along the axes realize the Euclidean inner product on their
span. This proves the flat construction in Lemma `axis-rigidity`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction
open scoped BigOperators

section

variable {X : Type*} [MetricSpace X] {D : ℕ}

/-- Translate the cone vertex in the coordinate directions from a finite
set. The resulting map has the prescribed scalar products, and the unused
axes remain orthogonal to every point in its image. -/
private theorem exists_partial_flat (T : ConeData X) (h : CATZero X)
    (x : Fin D → Bool → X) (hunit : ∀ i a, T.normSq (x i a) = 1)
    (hopp : ∀ i, T.Opposite (x i false) (x i true))
    (hcross : ∀ i j, i ≠ j → ∀ a b, T.pairing (x i a) (x j b) = 0)
    (s : Finset (Fin D)) :
    ∃ f : EuclideanSpace ℝ (Fin D) → X,
      (∀ u v, T.pairing (f u) (f v) = ∑ i ∈ s, u i * v i) ∧
      ∀ j ∉ s, ∀ b u, T.pairing (x j b) (f u) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ T.vertex, by simp, ?_⟩
    intro j _ b u
    exact (T.pairing_comm _ _).trans (T.pairing_vertex _)
  | @insert i s hi ih =>
    obtain ⟨f, hdot, horth⟩ := ih
    refine ⟨fun u ↦ signedTranslate T h (x i false) (x i true) (u i) (f u), ?_, ?_⟩
    · intro u v
      rw [pairing_signedTranslates_of_orthogonal T h (hopp i) (hunit i false)
        (horth i hi false u) (horth i hi true u) (horth i hi false v) (horth i hi true v),
        hdot, Finset.sum_insert hi, add_comm]
    · intro j hj b u
      have hji : j ≠ i := fun he ↦ hj (Finset.mem_insert.mpr (Or.inl he))
      have hjs : j ∉ s := fun hs ↦ hj (Finset.mem_insert_of_mem hs)
      have hp : T.Parallel (x i false) (x i true) (x j b) := by
        simp [ConeData.Parallel, hcross i j hji.symm]
      have hfu : T.Parallel (x i false) (x i true) (f u) := by
        simp [ConeData.Parallel, horth i hi]
      rw [pairing_signedTranslate T h (hopp i) hp hfu,
        horth j hjs, hcross i j hji.symm, mul_zero, add_zero]

/-- A finite collection of opposite unit pairs which are orthogonal across
different axes spans an isometrically embedded Euclidean space. -/
theorem exists_isometry_of_orthogonal_axes (T : ConeData X) (h : CATZero X)
    (x : Fin D → Bool → X) (hunit : ∀ i a, T.normSq (x i a) = 1)
    (hopp : ∀ i, T.Opposite (x i false) (x i true))
    (hcross : ∀ i j, i ≠ j → ∀ a b, T.pairing (x i a) (x j b) = 0) :
    ∃ f : EuclideanSpace ℝ (Fin D) → X, Isometry f := by
  obtain ⟨f, hdot, _⟩ := exists_partial_flat T h x hunit hopp hcross Finset.univ
  refine ⟨f, Isometry.of_dist_eq fun u v ↦ ?_⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [T.dist_sq, ← T.pairing_self, ← T.pairing_self, hdot, hdot, hdot,
    EuclideanSpace.dist_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, sq_abs]; ring

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/TangentAxes.lean
section

/-!
# Orthogonal axes in the tangent cone

The logarithms of endpoints of unit diameters through a common center give
opposite pairs in the tangent cone. If distinct diameters have all four endpoint
distances at most `√2`, their cone pairings vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

/-- The four cross-distance bounds between each two diameters yield orthogonal
axes of the prescribed radius based at the common midpoint. -/
theorem axisLogs_orthogonal_of_radius {X : Type*} [MetricSpace X] {D : ℕ}
    (h : CATZero X) (o : X) (x : Fin D → Bool → X)
    {r : ℝ} (hr : 0 ≤ r) (hrad : ∀ i a, dist o (x i a) = r)
    (hdiam : ∀ i, dist (x i false) (x i true) = 2 * r)
    (hcross : ∀ i j, i ≠ j → ∀ a b, dist (x i a) (x j b) ≤ r * Real.sqrt 2) :
    (∀ i a, (TangentCone.coneData h o).normSq (TangentCone.log h o (x i a)) = r ^ 2) ∧
    (∀ i, (TangentCone.coneData h o).Opposite
      (TangentCone.log h o (x i false)) (TangentCone.log h o (x i true))) ∧
    (∀ i j, i ≠ j → ∀ a b, (TangentCone.coneData h o).pairing
      (TangentCone.log h o (x i a)) (TangentCone.log h o (x j b)) = 0) := by
  have hop (i) : (TangentCone.coneData h o).Opposite
      (TangentCone.log h o (x i false)) (TangentCone.log h o (x i true)) := by
    have hm : o = CATZero.mid h (x i false) (x i true) := by
      apply CATZero.eq_segment_of_dist h (by norm_num : 1 / 2 ∈ Set.Icc (0 : ℝ) 1)
      · rw [dist_comm, hrad, hdiam]
        ring
      · rw [hrad, hdiam]
        ring
    rw [hm]
    exact TangentCone.opposite_mid_logs h _ _
  refine ⟨fun i a => by rw [TangentCone.normSq_log, hrad], hop, ?_⟩
  intro i j hij a b
  have hnonneg (s : Bool) : 0 ≤ (TangentCone.coneData h o).pairing
      (TangentCone.log h o (x i s)) (TangentCone.log h o (x j b)) := by
    have hp := TangentCone.pairing_log_ge h o (x i s) (x j b)
    rw [hrad, hrad] at hp
    have hd := (sq_le_sq₀ dist_nonneg (mul_nonneg hr (Real.sqrt_nonneg 2))).2 (hcross i j hij s b)
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hd
    linarith
  have hsum := (TangentCone.coneData h o).opposite_pairing (TangentCone.catZero h o)
    (hop i) (TangentCone.log h o (x j b))
  cases a <;> linarith [hnonneg false, hnonneg true]

/-- Unit-normalized endpoint data give orthogonal unit logarithms. -/
theorem axisLogs_orthogonal {X : Type*} [MetricSpace X] {D : ℕ}
    (h : CATZero X) (o : X) (x : Fin D → Bool → X)
    (hrad : ∀ i a, dist o (x i a) = 1)
    (hdiam : ∀ i, dist (x i false) (x i true) = 2)
    (hcross : ∀ i j, i ≠ j → ∀ a b, dist (x i a) (x j b) ≤ Real.sqrt 2) :
    (∀ i a, (TangentCone.coneData h o).normSq (TangentCone.log h o (x i a)) = 1) ∧
    (∀ i, (TangentCone.coneData h o).Opposite
      (TangentCone.log h o (x i false)) (TangentCone.log h o (x i true))) ∧
    (∀ i j, i ≠ j → ∀ a b, (TangentCone.coneData h o).pairing
      (TangentCone.log h o (x i a)) (TangentCone.log h o (x j b)) = 0) := by
  simpa using axisLogs_orthogonal_of_radius h o x zero_le_one hrad
    (by simpa using hdiam) (by simpa using hcross)

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookDilation.lean
section

/-!
# Blowing up a bounded three-page book

The central unit ball in the spine, together with the unit depth of each
page, suffices to realize every finite configuration after shrinking by the
same factor. At integer magnifications every fixed pair of points eventually
has exactly its original distance. Thus any isometric copy of this bounded
book gives a copy of the whole book in a pointed metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter HyperbolicObstruction WithLp
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiply all heights and horizontal coordinates by the same factor. -/
def bookDilate (c : ℝ≥0) (x : Book E) : Book E :=
  toLp 2 (⟨(c : ℝ) • x.fst.val, by
    obtain ⟨i, r, hr⟩ := x.fst.property
    refine ⟨i, c * r, ?_⟩
    rw [hr]
    apply PiLp.ext
    intro j
    by_cases hj : j = i <;> simp [hj]⟩, (c : ℝ) • x.snd)

theorem bookDilate_dist (c : ℝ≥0) (x y : Book E) :
    dist (bookDilate c x) (bookDilate c y) = (c : ℝ) * dist x y := by
  have formula (a b : Book E) : dist a b =
      Real.sqrt (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal), Real.sqrt_eq_rpow]
    norm_num
  rw [formula, formula x y]
  change Real.sqrt (dist ((c : ℝ) • x.fst.val) ((c : ℝ) • y.fst.val) ^ 2 +
    dist ((c : ℝ) • x.snd) ((c : ℝ) • y.snd) ^ 2) = _
  rw [dist_smul₀, dist_smul₀, Real.norm_eq_abs, NNReal.abs_eq, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, NNReal.abs_eq]
  rfl

/-- The unit-depth slabs over the central closed unit ball in the spine. -/
def boundedBook (E : Type*) [NormedAddCommGroup E] : Set (Book E) :=
  {x | ‖x.fst.val‖ ≤ 1 ∧ ‖x.snd‖ ≤ 1}

omit [NormedSpace ℝ E] in
theorem bookPoint_mem_boundedBook (i : Fin 3) (r : ℝ≥0) (p : E) :
    bookPoint i r p ∈ boundedBook E ↔ r ≤ 1 ∧ ‖p‖ ≤ 1 := by
  change ‖PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ)‖ ≤ 1 ∧ ‖p‖ ≤ 1 ↔ _
  simp

/-- The common origin of the three bounded pages. -/
def boundedBookOrigin : boundedBook E :=
  ⟨bookPoint 0 0 0, (bookPoint_mem_boundedBook _ _ _).2 (by simp)⟩

private theorem bookDilate_origin (c : ℝ≥0) :
    bookDilate c (boundedBookOrigin : boundedBook E).val = boundedBookOrigin.val := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply Subtype.ext
    apply PiLp.ext
    intro j
    change (c : ℝ) • (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 0 0 j) =
      PiLp.single (β := fun _ : Fin 3 => ℝ) 1 0 0 j
    simp
  · exact smul_zero _

private def bookShrink (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

private theorem bookShrink_cancel (n : ℕ) : ((n : ℝ) + 1) * (bookShrink n : ℝ) = 1 := by
  simp [bookShrink, show (n : ℝ) + 1 ≠ 0 by positivity]

private theorem eventually_bookDilate_mem (x : Book E) :
    ∀ᶠ n in atTop, bookDilate (bookShrink n) x ∈ boundedBook E := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x.fst.val‖ ‖x.snd‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : max ‖x.fst.val‖ ‖x.snd‖ ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change ‖(bookShrink n : ℝ) • x.fst.val‖ ≤ 1 ∧ ‖(bookShrink n : ℝ) • x.snd‖ ≤ 1
  simp only [norm_smul, Real.norm_eq_abs, NNReal.abs_eq]
  simp only [bookShrink, NNReal.coe_inv,
    NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, inv_mul_eq_div]
  constructor <;> apply (div_le_one (by positivity)).2
  · exact (le_max_left _ _).trans hle
  · exact (le_max_right _ _).trans hle

/-- Every finite set of book points fits into the unit slabs after one common
positive dilation. The distance law applies simultaneously to all its pairs. -/
theorem exists_bookDilate_finset (s : Finset (Book E)) :
    ∃ c : ℝ≥0, 0 < c ∧ (∀ x ∈ s, bookDilate c x ∈ boundedBook E) ∧
      ∀ x y : Book E, dist (bookDilate c x) (bookDilate c y) = (c : ℝ) * dist x y := by
  obtain ⟨n, hn⟩ := ((s.eventually_all).2 fun x _ ↦ eventually_bookDilate_mem x).exists
  exact ⟨bookShrink n, by dsimp [bookShrink]; positivity, hn, bookDilate_dist _⟩

/-- At magnification `n+1`, use the point shrunk by `1/(n+1)` whenever it
belongs to the unit slabs. The fallback affects only finitely many indices. -/
def bookApprox (n : ℕ) (x : Book E) : boundedBook E := by
  classical
  exact if h : bookDilate (bookShrink n) x ∈ boundedBook E then ⟨_, h⟩ else boundedBookOrigin

theorem eventually_bookApprox_dist (x y : Book E) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * dist (bookApprox n x) (bookApprox n y) = dist x y := by
  filter_upwards [eventually_bookDilate_mem x, eventually_bookDilate_mem y] with n hx hy
  simp only [bookApprox, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq, bookDilate_dist, ← mul_assoc,
    bookShrink_cancel, one_mul]

private theorem bookApprox_bound (n : ℕ) (x : Book E) :
    ((n : ℝ) + 1) * dist boundedBookOrigin (bookApprox n x) ≤ dist boundedBookOrigin.val x := by
  unfold bookApprox
  split_ifs with h
  · change ((n : ℝ) + 1) * dist boundedBookOrigin.val (bookDilate (bookShrink n) x) ≤ _
    calc
      _ = ((n : ℝ) + 1) * dist (bookDilate (bookShrink n) boundedBookOrigin.val)
          (bookDilate (bookShrink n) x) := by rw [bookDilate_origin]
      _ ≤ _ := by rw [bookDilate_dist, ← mul_assoc, bookShrink_cancel, one_mul]
  · simp

/-- The ambient pointed blowup with integer magnifications about `o`. -/
abbrev IntegerBlowup {X : Type*} [MetricSpace X] (U : Ultrafilter ℕ) (o : X) :=
  MetricLimit.Space (U := U) (X := fun n ↦ MetricScale.Space ((n : ℝ) + 1) (by positivity) X)
    (o := fun _ ↦ ⟨o⟩)

/-- An isometric bounded book in an ambient space induces an isometric copy
of the entire book in its pointed blowup at the center of the spine. -/
theorem isometry_integerBlowup_of_boundedBook {X : Type*} [MetricSpace X]
    (f : boundedBook E → X) (hf : Isometry f) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ g : Book E → IntegerBlowup U (f boundedBookOrigin), Isometry g := by
  let S (x : Book E) := (show MetricLimit.Bounded U
    (fun n ↦ MetricScale.Space ((n : ℝ) + 1) (by positivity) X)
    (fun _ ↦ ⟨f boundedBookOrigin⟩) from
    ⟨fun n ↦ ⟨f (bookApprox n x)⟩, dist boundedBookOrigin.val x, fun n ↦ by
      rw [MetricScale.dist_eq, hf.dist_eq]
      exact bookApprox_bound n x⟩)
  refine ⟨fun x ↦ MetricLimit.point (S x), Isometry.of_dist_eq fun x y ↦ ?_⟩
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist (S x) (S y))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_bookApprox_dist x y).filter_mono hU] with n hn
  change dist x y = ((n : ℝ) + 1) * dist (f (bookApprox n x)) (f (bookApprox n y))
  rw [hf.dist_eq]
  exact hn.symm

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookSlabs.lean
section

/-!
# The bounded book in a doubled cube

The common upper facet supplies the spine. Its inward slab lies in both charts,
and each chart supplies a separate outward slab. Their cross-distance formula
identifies the metric on their union with the metric on the bounded book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Set
open scoped NNReal

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

/-- Coordinates at signed height `t` over the facet with normal axis `none`. -/
private def slabCoordinates (p : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 (fun j ↦ j.elim (1 + t) p)

private theorem slabCoordinates_dist_sq (p q : EuclideanSpace ℝ ι) (r s : ℝ) :
    dist (slabCoordinates p r) (slabCoordinates q s) ^ 2 =
      (r - s) ^ 2 + dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_option, EuclideanSpace.dist_sq_eq]
  change dist (1 + r) (1 + s) ^ 2 + _ = _
  rw [Real.dist_eq, add_sub_add_left_eq_sub, sq_abs]
  rfl

private theorem slabCoordinates_in_cube {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ 1)
    {a t : ℝ} (ha : 1 ≤ a) (ht : 1 + t ∈ Icc (-a) a) :
    slabCoordinates p t ∈ coordinateCube (Option ι) a := by
  rintro (_ | j)
  · exact ht
  · have h : |p j| ≤ a := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le p j).trans (hp.trans ha)
    exact abs_le.mp h

private theorem slabCoordinates_facet {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ 1) :
    slabCoordinates p 0 ∈ upperUnitCubeFacet none :=
  ⟨slabCoordinates_in_cube hp le_rfl (by norm_num), by change 1 + 0 = (1 : ℝ); ring⟩

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem slabCoordinates_translate (p : EuclideanSpace ℝ ι) (t : ℝ) :
    slabCoordinates p 0 + t • EuclideanSpace.single none 1 = slabCoordinates p t := by
  apply PiLp.ext
  rintro (_ | j) <;> simp [slabCoordinates, PiLp.add_apply, PiLp.smul_apply]

private def slabPage (b c : EuclideanSpace ℝ (Option ι) → X) (i : Fin 3)
    (r : ℝ≥0) (p : EuclideanSpace ℝ ι) : X :=
  if i = 0 then b (slabCoordinates p (-r)) else if i = 1 then b (slabCoordinates p r)
  else c (slabCoordinates p r)

/-- Two isometric doubled cubes agreeing on their unit cube contain a unit
three-page book whenever their outward slabs have the reflected Euclidean
cross distances. -/
theorem exists_isometry_boundedBook_of_cross_distances {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcross : ∀ {p q : EuclideanSpace ℝ (Option ι)}, p ∈ upperUnitCubeFacet none →
      q ∈ upperUnitCubeFacet none → ∀ {r s : ℝ}, r ∈ Icc 0 1 → s ∈ Icc 0 1 →
      dist (b (p + r • EuclideanSpace.single none 1)) (c (q + s • EuclideanSpace.single none 1)) ^ 2 =
        dist p q ^ 2 + (r + s) ^ 2) :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f := by
  have repr (x : boundedBook (EuclideanSpace ℝ ι)) :
      ∃ i r, bookPoint i r x.val.snd = x.val := by
    obtain ⟨i, r, hir⟩ := x.val.fst.property
    exact ⟨i, r, (WithLp.equiv 2 _).injective (Prod.ext (Subtype.ext hir.symm) rfl)⟩
  choose i r hir using repr
  have mem (x : boundedBook (EuclideanSpace ℝ ι)) :
      r x ≤ 1 ∧ ‖x.val.snd‖ ≤ 1 := by
    apply (bookPoint_mem_boundedBook _ _ _).mp
    rw [hir]
    exact x.property
  have outward (p : EuclideanSpace ℝ ι) (hp : ‖p‖ ≤ 1) (h : ℝ≥0) (hh : h ≤ 1) :
      slabCoordinates p h ∈ coordinateCube _ 2 ∧
      slabCoordinates p (-(h : ℝ)) ∈ coordinateCube _ 2 ∧
      slabCoordinates p (-(h : ℝ)) ∈ coordinateCube _ 1 := by
    have hle : (h : ℝ) ≤ 1 := hh
    have hge := h.property
    refine ⟨slabCoordinates_in_cube hp (by norm_num) ?_,
      slabCoordinates_in_cube hp (by norm_num) ?_, slabCoordinates_in_cube hp le_rfl ?_⟩ <;>
      constructor <;> linarith
  have bc (p q : EuclideanSpace ℝ ι) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
      (r s : ℝ≥0) (hr : r ≤ 1) (hs : s ≤ 1) :
      dist (b (slabCoordinates p r)) (c (slabCoordinates q s)) ^ 2 =
        ((r : ℝ) + s) ^ 2 + dist p q ^ 2 := by
    have h := hcross (slabCoordinates_facet hp) (slabCoordinates_facet hq)
      (show (r : ℝ) ∈ Icc 0 1 from ⟨r.property, hr⟩)
      (show (s : ℝ) ∈ Icc 0 1 from ⟨s.property, hs⟩)
    simpa only [slabCoordinates_translate, slabCoordinates_dist_sq, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, add_comm] using h
  refine ⟨fun x ↦ slabPage b c (i x) (r x) x.val.snd, Isometry.of_dist_eq fun x y ↦ ?_⟩
  set p := x.val.snd
  set q := y.val.snd
  let a := r x
  let d := r y
  have hX := outward p (mem x).2 a (mem x).1
  have hY := outward q (mem y).2 d (mem y).1
  have hD : dist x y = Real.sqrt
      ((if i x = i y then |(a : ℝ) - d| else (a : ℝ) + d) ^ 2 + dist p q ^ 2) :=
    (show dist x y = dist (bookPoint (i x) a p) (bookPoint (i y) d q) by rw [hir, hir]; rfl).trans
      (book_dist _ _ _ _ _ _)
  rw [hD, ← Real.sqrt_sq (dist_nonneg (x := slabPage b c (i x) a p)
    (y := slabPage b c (i y) d q))]
  congr 1
  have hinX := hbc hX.2.2
  have hinY := hbc hY.2.2
  have hcrossXY := bc p q (mem x).2 (mem y).2 a d (mem x).1 (mem y).1
  have hcrossYX := bc q p (mem y).2 (mem x).2 d a (mem y).1 (mem x).1
  rw [dist_comm (b _), dist_comm q p, add_comm (d : ℝ)] at hcrossYX
  generalize i x = ix, i y = iy
  fin_cases ix <;> fin_cases iy <;> norm_num [slabPage, sq_abs] <;> first
    | exact hcrossXY
    | exact hcrossYX
    | rw [hb _ hX.1 _ hY.1, slabCoordinates_dist_sq]
    | rw [hc _ hX.1 _ hY.1, slabCoordinates_dist_sq]
    | rw [hb _ hX.2.1 _ hY.2.1, slabCoordinates_dist_sq]; ring
    | rw [hb _ hX.2.1 _ hY.1, slabCoordinates_dist_sq]; ring
    | rw [hb _ hX.1 _ hY.2.1, slabCoordinates_dist_sq]; ring
    | rw [hinX, hc _ hX.2.1 _ hY.1, slabCoordinates_dist_sq]; ring
    | rw [hinY, hc _ hX.1 _ hY.2.1, slabCoordinates_dist_sq]; ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/BookDilationPrices.lean
section

/-! # Spectral prices on the whole three-page book

An isometric copy of the central bounded slabs in a spectral space over a
field induces a spectral price on the entire book over that same field.
All finite placed tensors use the same ultrafilter of integer magnifications.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology

variable {E X K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace X] [Field K]

/-- The prices are divided by this length scale at the integer magnifications. -/
private def bookScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem bookApprox_tendsto (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (f : boundedBook E → X) (hf : Isometry f) (p q : Book E) :
    Tendsto (fun n => dist (f (bookApprox n p)) (f (bookApprox n q)) / bookScale n)
      (U : Filter ℕ) (𝓝 (dist p q)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_bookApprox_dist p q).filter_mono hU] with n hn
  simpa only [bookScale, hf.dist_eq, div_inv_eq_mul, mul_comm] using hn.symm

/-- Rescale the prices from the bounded slabs by the same integer factors
as their distances. This computes all limiting prices over the original field. -/
def SpectralPlacementPrices.bookOfIsometry (P : SpectralPlacementPrices K X)
    (f : boundedBook E → X) (hf : Isometry f) : SpectralPlacementPrices K (Book E) :=
  P.blowup (Ultrafilter.of atTop) bookScale (fun n => by dsimp [bookScale]; positivity)
    (fun n p => f (bookApprox n p)) boundedBookOrigin.val
    (bookApprox_tendsto _ (Ultrafilter.of_le _) f hf)

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PricePlanePatch.lean
section

/-! # A spectral plane from a nonhorizontal tangent direction

The convex hull of a line and a positive-height apex contains the entire
open strip strictly between them. Blowing up at half the height gives
spectral prices on the whole Euclidean plane over the same field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology Set WithLp

/-- The hull of a horizontal flat and a positive-height apex contains
the entire strip of intermediate heights. -/
theorem mem_flatApexHull_of_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E) {H : ℝ} (hH : 0 < H) (z : Book.Lift E) (hz : z.snd ∈ Ioo 0 H) :
    z ∈ flatApexHull a H := by
  let t := z.snd / H
  have ht₀ : 0 ≤ t := div_nonneg hz.1.le hH.le
  have ht₁ : t < 1 := (div_lt_one hH).2 hz.2
  let v := (1-t)⁻¹ • (z.fst - t • a)
  have hm := (convex_convexHull ℝ _)
    (flatApexHull_base_mem a H v) (flatApexHull_apex_mem a H)
    (sub_nonneg.mpr ht₁.le) ht₀ (sub_add_cancel 1 t)
  have he : (1-t) • toLp 2 (v, (0 : ℝ)) + t • toLp 2 (a, H) = z := by
    apply ofLp_injective
    apply Prod.ext
    · change (1-t) • ((1-t)⁻¹ • (z.fst - t • a)) + t • a = z.fst
      rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr ht₁).ne', one_smul, sub_add_cancel]
    · change (1-t) * 0 + (z.snd / H) * H = z.snd
      simp [hH.ne']
  rwa [he] at hm

/-- Prices on a neighborhood of a point of a Euclidean space induce prices
on the entire space by integer magnification about that point. -/
def SpectralPlacementPrices.ofNeighborhood {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] {U : Set E} {o : E} (hU : U ∈ 𝓝 o) (P : SpectralPlacementPrices K U) :
    SpectralPlacementPrices K E := by
  classical
  let φ (x : E) : U := if h : x ∈ U then ⟨x,h⟩ else ⟨o, mem_of_mem_nhds hU⟩
  have hφ : ∀ x ∈ U, ∀ y ∈ U, dist (φ x) (φ y) = dist x y := by
    intro x hx y hy
    simp only [φ, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq]
  let ω := Ultrafilter.of (atTop : Filter ℕ)
  let s (n : ℕ) : ℝ := 1 / (n+1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  exact (Book.blowupSpectralPrices ω hs (φ o) P).pullback (Book.tangentFlat ω hs hφ hU)
    (Book.isometry_tangentFlat ω hs hφ hU (Ultrafilter.of_le _)
      tendsto_one_div_add_atTop_nhds_zero_nat)

/-- A nonhorizontal apex over a spectral line yields the same field's
spectral prices on the full two-dimensional Euclidean space. -/
def SpectralPlacementPrices.planeOfFlatApexHull {K : Type*} [Field K] {a H : ℝ} (hH : 0 < H)
    (P : SpectralPlacementPrices K (flatApexHull a H)) :
    SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)) := by
  let c : Book.Lift ℝ := toLp 2 (a, H/2)
  have hc : c.snd ∈ Ioo (0 : ℝ) H := ⟨by change 0 < H/2; linarith, by change H/2 < H; linarith⟩
  have hn : flatApexHull a H ∈ 𝓝 c :=
    mem_of_superset ((show Continuous (fun x : Book.Lift ℝ ↦ x.snd) from WithLp.continuous_snd ..).continuousAt (Ioo_mem_nhds hc.1 hc.2))
      (fun z hz ↦ mem_flatApexHull_of_height a hH z hz)
  let f (x : EuclideanSpace ℝ (Fin 2)) : Book.Lift ℝ := toLp 2 (x 0, x 1)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [WithLp.prod_dist_eq_of_L2, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    rfl
  exact (P.ofNeighborhood hn).pullback f hf

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/NonTreePlane.lean
section

/-! # A four-point violation yields a spectral Euclidean plane

This is the non-tree implication of the spectral geometry theorem used in both
manuscripts. The ambient space carries the tensor prices and satisfies the
CAT(0) comparison condition. A four-point violation gives an interval on
which distance to an off-segment point has an interior derivative of norm
strictly below one. Its tangent hull contains an open Euclidean disk.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set HyperbolicObstruction
open scoped Topology

variable {F X : Type*} [Field F] [MetricSpace X] (P : SpectralPlacementPrices F X) (hX : CATZero X)

include P hX

private theorem plane_of_side_defect {L t : ℝ} {c : ℝ → X} {z : X}
    (hc : ∀ s ∈ Icc 0 L, ∀ u ∈ Icc 0 L, dist (c s) (c u) = dist s u)
    (ht : t ∈ Ioo 0 L) (hpos : 0 < dist (c t) z)
    (hl : dist (c 0) z - t < dist (c t) z)
    (hr : dist (c L) z - (L-t) < dist (c t) z) :
    Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
  let f (s : ℝ) := dist (c s) z
  have hLip : LipschitzOnWith 1 f (Icc 0 L) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, ← hc x hx y hy] using
      abs_dist_sub_le (c x) (c y) z
  have hcv := cat0_patch_convexOn_dist (isCAT0_of_catZero hX) (convex_Icc 0 L) hc z
  obtain ⟨y, hy, hfy, hdiff, hsmall⟩ := exists_nonunit_slope hLip hcv ht hpos hl hr
  let ω := Ultrafilter.of (atTop : Filter ℕ)
  let s (n : ℕ) : ℝ := 1 / (n+1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hU : Icc 0 L ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  obtain ⟨_, Q, _⟩ := Book.exists_tangentHull_spectralPrices ω hs hc hU hX z
    (M := 1) zero_le_one (Ultrafilter.of_le _)
    tendsto_one_div_add_atTop_nhds_zero_nat P hdiff.hasDerivAt.hasGradientAt'
  apply Nonempty.intro (Q.planeOfFlatApexHull ?_)
  change 0 < (1 : ℝ) * (f y * Real.sqrt (1 - ‖deriv f y‖ ^ 2))
  rw [one_mul]
  apply mul_pos hfy (Real.sqrt_pos.mpr ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (deriv f y), abs_nonneg (deriv f y),
    mul_pos (sub_pos.mpr hsmall) (show 0 < 1 + |deriv f y| by positivity)]

/-- Price-preserving CAT(0) realization of a strict four-point violation
suffices to produce a spectral plane over the same field. -/
theorem spectralPlane_of_fourPointDefect (a b z w : X)
    (hbad : max (dist a z + dist b w) (dist a w + dist b z) < dist a b + dist z w) :
    Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
  let L := dist a b
  have hL : 0 < L := by
    apply dist_pos.mpr
    rintro rfl
    rw [dist_self, zero_add, max_lt_iff] at hbad
    linarith [dist_triangle_left z w a]
  let c (t : ℝ) := CATZero.segment hX a b (t/L)
  have hfrac {t : ℝ} (ht : t ∈ Icc 0 L) : t/L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
  have hc (s : ℝ) (hs : s ∈ Icc 0 L) (u : ℝ) (hu : u ∈ Icc 0 L) :
      dist (c s) (c u) = dist s u := by
    dsimp only [c]
    rw [CATZero.segment_dist hX a b (hfrac hs) (hfrac hu)]
    change |s/L - u/L| * L = _
    rw [← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne', Real.dist_eq]
  have hc0 : c 0 = a := by simp [c, (CATZero.segment_spec hX a b).1]
  have hcL : c L = b := by simp [c, hL.ne', (CATZero.segment_spec hX a b).2.1]
  let t (x : X) := (dist a x - dist b x + L)/2
  let h (x : X) := (dist a x + dist b x - L)/2
  have ht (x : X) : t x ∈ Icc 0 L := by
    dsimp [t,L]
    constructor <;> linarith [dist_triangle_left b x a, dist_triangle a b x, dist_comm b a]
  have hh (x : X) : 0 ≤ h x := by
    dsimp [h,L]
    linarith [dist_triangle_right a b x]
  have deficient : h z < dist (c (t z)) z ∨ h w < dist (c (t w)) w := by
    by_contra! hneg
    have tri := dist_triangle z (c (t z)) w
    have tri' := dist_triangle (c (t z)) (c (t w)) w
    rw [dist_comm z (c (t z))] at tri
    rw [hc _ (ht z) _ (ht w), Real.dist_eq] at tri'
    rw [max_lt_iff] at hbad
    cases le_total (t z) (t w) with
    | inl hz =>
      rw [abs_of_nonpos (sub_nonpos.mpr hz)] at tri'
      dsimp [h,t,L] at hneg tri'
      linarith [hneg.1,hneg.2,hbad.1,hbad.2]
    | inr hw =>
      rw [abs_of_nonneg (sub_nonneg.mpr hw)] at tri'
      dsimp [h,t,L] at hneg tri'
      linarith [hneg.1,hneg.2,hbad.1,hbad.2]
  have directly (x : X) (hd : h x < dist (c (t x)) x) :
      Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))) := by
    have hl : dist a x - t x = h x := by dsimp [t,h]; ring
    have hr : dist b x - (L - t x) = h x := by dsimp [t,h]; ring
    have hit : t x ∈ Ioo 0 L := by
      constructor
      · apply lt_of_le_of_ne (ht x).1
        intro eq
        rw [← eq, hc0] at hd
        linarith [hl]
      · apply lt_of_le_of_ne (ht x).2
        intro eq
        rw [eq, hcL] at hd
        linarith [hr]
    exact plane_of_side_defect P hX hc hit ((hh x).trans_lt hd)
      (by rwa [hc0,hl]) (by rwa [hcL,hr])
  exact deficient.elim (directly z) (directly w)

end SpectralBooks
end LinearAlgebra
end OAI

end
