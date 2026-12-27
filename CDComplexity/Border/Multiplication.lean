import CDComplexity.Border.Formal
import CDComplexity.Border.FixedFactors

/-!
# Formal and Zariski bounds for the multiplication tensor (Theorem D)

We let the three slots range over arbitrary finite lists of test vectors.
This also permits the tagged substitutions for the mirror pairings and
the signed projection from a loop algebra.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open MachineProofs.CayleyDickson MachineProofs.CayleyDickson.Proofs
open MachineProofs.LoopAlgebras OpenTanuki Filter Border

variable {n : ℕ} {R S I J K : Type*} [CommRing R] [CommRing S]

theorem map_triple (φ : R →+* S) (x y z : Coordinates R n) :
    φ (triple x y z) = triple (φ ∘ x) (φ ∘ y) (φ ∘ z) := by
  simp only [triple, form_sum, map_sum, map_mul, map_product, Function.comp_apply]

theorem map_conj (φ : R →+* S) (x : Coordinates R n) :
    φ ∘ conjugate n x = conjugate n (φ ∘ x) := map_conjugate φ n x

private theorem fixed_vector (x : Coordinates R n) :
    bar R ∘ (algebraMap R (Quad R) ∘ x) = algebraMap R (Quad R) ∘ x := by
  funext i
  simp only [Function.comp_apply, bar_base]

/-- A single substitution works for all the requested entries, and each
of the 3N−1 factors descends from the quadratic algebra separately. -/
theorem formal_triple [Finite I] [Finite J] [Finite K] (htwo : IsUnit (2:R))
    (x : I → Coordinates R n) (y : J → Coordinates R n) (z : K → Coordinates R n) :
    FormalLE (fun i j o => triple (x i) (y j) (z o)) (3 * 2^n - 1) := by
  let φ := algebraMap R (Quad R)
  let ι := loopCoefficientRoot (R := R)
  have hi : ι^2 = -1 := root_sq
  obtain ⟨half,hh⟩ := exists_half htwo
  have h2 : IsUnit (2 : Quad R) := by simpa only [map_ofNat] using htwo.map φ
  let F := poles hi h2 n
  let T := turns (φ half) (n := n)
  let X i := φ ∘ x i
  let Y j := φ ∘ y j
  let Z o := φ ∘ conjugate n (z o)
  have hall : ∀ᶠ k : ℤ in atTop, ∀ i j o,
      Lead 0 (family hi h2 (φ half) (X i) (Y j) (Z o) k)
        (φ (triple (x i) (y j) (z o))) := by
    simp only [eventually_all]
    intro i j o
    have h := family_limit hi h2 (map_half φ hh) (X i) (Y j) (Z o)
    have hZ : conjugate n (Z o) = φ ∘ z o := by
      rw [show Z o = _ from map_conj φ (z o), conjugate_conjugate]
    simpa only [hZ, map_triple, X, Y] using h
  obtain ⟨k,hk⟩ := hall.exists
  let L := component F T (seriesC ι) (seriesC (φ half)) (mon (Quad R) k)
  let w := multiplier F (mon (Quad R) k)
  have hw (v : Terms n) : changeRing φ (realSeries (w v)) = w v :=
    descend_fixed htwo (multiplier_fixed hi h2 bar_root k v)
  have hL (m : Fin 3) (a : Coordinates R n) (v : Terms n) :
      changeRing φ (realSeries (L m (seriesC ∘ (φ ∘ a)) v)) = L m (seriesC ∘ (φ ∘ a)) v :=
    descend_fixed htwo (component_fixed hi h2 bar_root (bar_base half) k m _ (fixed_vector a) v)
  rw [← terms_card n]
  refine FormalLE.of_sum
    (fun v i => realSeries (w v) * realSeries (L 0 (seriesC ∘ X i) v))
    (fun v j => realSeries (L 1 (seriesC ∘ Y j) v))
    (fun v o => realSeries (L 2 (seriesC ∘ Z o) v)) ?_
  intro i j o
  apply Lead.reflect φ (base_inj R)
  simp only [map_sum, map_mul, hw, X, Y, Z, hL]
  have h := hk i j o
  rw [family, deform_sum] at h
  exact h

def unitVector (R : Type*) [CommRing R] (n : ℕ) (i : Fin (2^n)) : Coordinates R n :=
  Pi.single i 1 ∘ enumWord n

@[simp] theorem unitVector_apply (i : Fin (2^n)) (q : Index n) :
    unitVector R n i q = if enumWord n q = i then 1 else 0 := by
  simp [unitVector, Pi.single_apply]

theorem unitVector_at (i : Fin (2^n)) :
    unitVector R n i = Pi.single ((enumWord n).symm i) 1 := by
  funext q
  simp only [unitVector_apply, Pi.single_apply, Equiv.eq_symm_apply]

theorem entry_product (i j o : Fin (2^n)) :
    Tensor.cayleyDickson R n i j o =
      product n (unitVector R n i) (unitVector R n j) ((enumWord n).symm o) := by
  have h := cdTensor_eval (Pi.single i (1:R)) (Pi.single j 1) ((enumWord n).symm o)
  rw [Equiv.apply_symm_apply, Tensor.eval_single] at h
  exact h

theorem entry_triple (i j o : Fin (2^n)) :
    Tensor.cayleyDickson R n i j o =
      triple (unitVector R n i) (unitVector R n j) (unitVector R n o) := by
  rw [entry_product, triple, form_sum, unitVector_at (R := R) o]
  simp [Pi.single_apply, mul_ite]

theorem cd_minor (R : Type*) [CommRing R] (n : ℕ) : OutputMinor (Tensor.cayleyDickson R n) := by
  let o := enumWord n (fun _ => false)
  have hu : unitVector R n o = scalar n 1 := by
    funext q
    simp [unitVector_apply, o, scalar_coordinate_formula]
  refine ⟨id, fun _ => o, fun i j => ?_⟩
  rw [entry_product, hu, product, (scalar_multiplication _ n).2, one_smul, unitVector_apply,
    Equiv.apply_symm_apply]
  rfl

/-- The formal border-rank assertion in Theorem D. -/
theorem theoremD [Nontrivial R] (htwo : IsUnit (2:R)) (n : ℕ) :
    2^n ≤ formalRank (Tensor.cayleyDickson R n) ∧
    formalRank (Tensor.cayleyDickson R n) ≤ 3*2^n-1 := by
  exact ⟨(cd_minor R n).formal, formalRank_le_iff.mpr
    ((formal_triple htwo (unitVector R n) (unitVector R n) (unitVector R n)).congr
      (fun i j o => (entry_triple i j o).symm))⟩

/-- Secant-equation border rank over fields, in particular algebraically
closed fields of characteristic different from two. -/
theorem theoremD_field {F : Type*} [Field F] (h2 : (2:F) ≠ 0) (n : ℕ) :
    2^n ≤ borderRank (Tensor.cayleyDickson F n) ∧
    borderRank (Tensor.cayleyDickson F n) ≤ 3*2^n-1 :=
  ⟨(cd_minor F n).border, (borderRank_le_formalRank _).trans
    (theoremD (isUnit_iff_ne_zero.mpr h2) n).2⟩

end CDComplexity
