-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ModelExtension
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Polynomial.AlgebraMap
import OAI.Computability.BorderVNP.CubeFirstMinimum

-- OAI/Computability/BorderVNP/OrderedModel.lean
section

/-!
# Ordered circuits and degree-component approximation

The free associative algebra has a basis indexed by words. Section 13 uses ordered binary
multiplication, with arbitrary reuse of previous gates. Approximation in degree `d` uses only
the coordinates of the words of length `d`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

/-- Noncommutative polynomials in the alphabet `σ`, with their word basis. -/
abbrev WordPoly (K σ : Type*) [CommRing K] := MonoidAlgebra K (FreeMonoid σ)

/-- The word with the given letters in the order of their positions. -/
def word {σ : Type*} {d : ℕ} (a : Fin d → σ) : FreeMonoid σ :=
  FreeMonoid.ofList (List.ofFn a)

/-- The degree-`d` word coefficients. -/
def coefficients {K σ : Type*} [CommRing K] (d : ℕ) (p : WordPoly K σ) :
    (Fin d → σ) → K := fun a => p.coeff (word a)

/-- Interpretation of a shared circuit in the word algebra. -/
noncomputable def output {K σ : Type*} [CommRing K] {s : ℕ} (c : VPVNP.Circuit K σ s) :
    WordPoly K σ :=
  c.eval (MonoidAlgebra.single 1) (fun a => MonoidAlgebra.single (FreeMonoid.of a) 1)

/-- The projected image of all ordered circuit shapes at a fixed binary gate bound. -/
def degreeImage (K σ : Type*) [Field K] (d s : ℕ) : Set ((Fin d → σ) → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coefficients d (output c) = v}

/-- Geometric border approximation over the algebraic closure of the coefficient field. -/
def approximates {F σ : Type*} [Field F] (d s : ℕ) (p : WordPoly F σ) : Prop :=
  (fun a => algebraMap F (AlgebraicClosure F) (coefficients d p a)) ∈
    imageClosure (degreeImage (AlgebraicClosure F) σ d s)

/-- Any word polynomial is computed by a finite shared ordered circuit. -/
theorem exists_output {K σ : Type*} [CommRing K] (p : WordPoly K σ) :
    ∃ n, ∃ c : VPVNP.Circuit K σ n, output c = p := by
  let P (f : WordPoly K σ) := ∃ n, ∃ c : VPVNP.Circuit K σ n, output c = f
  have combine (op : VPVNP.BinOp) {f g : WordPoly K σ} (hf : P f) (hg : P g) :
      P (op.apply f g) := by
    obtain ⟨_, c, rfl⟩ := hf
    obtain ⟨_, e, rfl⟩ := hg
    exact ⟨_, VPVNP.Circuit.combine op c e, VPVNP.Circuit.eval_combine ..⟩
  have constant (r : K) : P (MonoidAlgebra.single 1 r) :=
    ⟨0, VPVNP.Circuit.constant r, rfl⟩
  refine MonoidAlgebra.induction_on (motive := P) p ?_ (fun _ _ => combine .add) ?_
  · intro w
    induction w using FreeMonoid.recOn with
    | one => exact constant 1
    | of_mul a w ih =>
      rw [map_mul]
      exact combine .mul ⟨0, VPVNP.Circuit.variable a, rfl⟩ ih
  · intro r f hf
    rw [Algebra.smul_def]
    exact combine .mul (constant r) hf

/-- Every word polynomial has some finite border approximation in any specified degree. -/
theorem exists_approximation {F σ : Type*} [Field F] (d : ℕ) (p : WordPoly F σ) :
    ∃ s, approximates d s p := by
  obtain ⟨m, c, hc⟩ := exists_output
    (MonoidAlgebra.mapRingHom (FreeMonoid σ) (algebraMap F (AlgebraicClosure F)) p)
  refine ⟨m, subset_imageClosure _ ⟨m, le_rfl, c, ?_⟩⟩
  rw [hc]
  funext a
  exact MonoidAlgebra.coeff_mapRingHom ..

/-- Least gate count for approximating the specified length of words. -/
noncomputable def borderSize {F σ : Type*} [Field F] (d : ℕ) (p : WordPoly F σ) : ℕ := by
  classical
  exact Nat.find (exists_approximation d p)

/-- The minimum is equivalent to the projected image-closure definition. -/
theorem borderSize_le_iff {F σ : Type*} [Field F] {d s : ℕ} {p : WordPoly F σ} :
    borderSize d p ≤ s ↔ approximates d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  refine ⟨?_, fun h => ⟨_, le_rfl, h⟩⟩
  rintro ⟨t, ht, h⟩
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans ht, c, hc⟩

/-- The permutation word in increasing row order, with its sign in the determinant case. -/
noncomputable def rowPolynomial (F : Type*) [CommRing F] (n : ℕ) (signed : Bool) :
    WordPoly F (Fin n × Fin n) :=
  ∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single (word fun i => (i, π i))
    (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : F) else 1)

/-- Substitution of arbitrary, possibly noncommuting, elements for the letters. -/
noncomputable def substitute {K σ A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (v : σ → A) : WordPoly K σ →ₐ[K] A :=
  MonoidAlgebra.lift K A (FreeMonoid σ) (FreeMonoid.lift v)

/-- After substitution the matrix entries in each term are still multiplied in row order. -/
theorem substitute_rowPolynomial {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    (n : ℕ) (signed : Bool) (v : Fin n × Fin n → A) :
    substitute v (rowPolynomial F n signed) =
      ∑ π : Equiv.Perm (Fin n), (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : F) else 1)
        • (List.ofFn fun i => v (i, π i)).prod := by
  simp only [rowPolynomial, map_sum, substitute, MonoidAlgebra.lift_single, word,
    FreeMonoid.lift_ofList, List.map_ofFn, Function.comp_def]

end Ordered

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/OrderedMatrixComponents.lean
section

/-!
# Marking the source word length in a substitution

Multiplying each substituted letter by a central formal indeterminate lets one recover
the homogeneous part *before* the substitution, even when the substituted letters have
nonzero constant terms or take values in a matrix algebra.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

variable {K σ A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Coefficient of a central marker recording the number of source letters. -/
noncomputable def markedComponent (d : ℕ) (v : σ → A) (p : WordPoly K σ) : A :=
  (substitute (fun x => Polynomial.C (v x) * Polynomial.X) p).coeff d

private theorem lift_marked (v : σ → A) (w : FreeMonoid σ) :
    FreeMonoid.lift (fun x => Polynomial.C (v x) * Polynomial.X) w =
      Polynomial.monomial w.toList.length (FreeMonoid.lift v w) := by
  induction w using FreeMonoid.recOn with
  | one => simp
  | of_mul x w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ih]
    rw [Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_mul_monomial]
    simp [Nat.add_comm]

/-- Word indices enumerate each word of the specified length exactly once. -/
theorem word_injective {d : ℕ} : Function.Injective (word (σ := σ) (d := d)) :=
  FreeMonoid.ofList.injective.comp List.ofFn_injective

/-- On basis words, the marker retains precisely the prescribed source length. -/
theorem markedComponent_single (d : ℕ) (v : σ → A) (w : FreeMonoid σ) (r : K) :
    markedComponent d v (MonoidAlgebra.single w r) =
      if w.toList.length = d then r • FreeMonoid.lift v w else 0 := by
  by_cases h : w.toList.length = d <;> simp [markedComponent, substitute,
    MonoidAlgebra.lift_single, lift_marked, Polynomial.coeff_monomial, h]

/-- After marking, only the length-`d` coefficients of the input polynomial are read. -/
theorem markedComponent_eq_sum [Fintype σ] (d : ℕ) (v : σ → A) (p : WordPoly K σ) :
    markedComponent d v p =
      ∑ a : Fin d → σ, coefficients d p a • FreeMonoid.lift v (word a) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp [markedComponent, coefficients]
  | add x y hx hy =>
    simp only [markedComponent, map_add, Polynomial.coeff_add] at hx hy ⊢
    rw [hx, hy, ← Finset.sum_add_distrib]
    simp [coefficients, MonoidAlgebra.coeff_add, add_smul]
  | single w r =>
    rw [markedComponent_single]
    by_cases h : w.toList.length = d
    · subst d
      let a := w.toList.get
      have ha : word a = w := by simp [a, word, List.ofFn_get]
      simp only [ite_true]
      symm
      rw [Finset.sum_eq_single a]
      · simp [coefficients, ha]
      · intro b _ hb
        have hne : word b ≠ w := fun e => hb (word_injective (e.trans ha.symm))
        simp [coefficients, hne.symm]
      · simp
    · simp only [h, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have hne : w ≠ word b := by
        rintro rfl
        exact h (by simp [word])
      simp [coefficients, hne]

/-- For a polynomial supported in a single source degree, extracting that degree
before substitution has the same value as the unmarked substitution. -/
theorem markedComponent_eq_substitute (d : ℕ) (v : σ → A) (p : WordPoly K σ)
    (hp : ∀ w ∈ p.coeff.support, (FreeMonoid.toList w).length = d) :
    markedComponent d v p = substitute v p := by
  conv_lhs => rw [← p.sum_coeff_single]
  conv_rhs => rw [← p.sum_coeff_single]
  change (substitute (fun x => Polynomial.C (v x) * Polynomial.X) (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))).coeff d =
    substitute v (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))
  rw [map_sum, Polynomial.finsetSum_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  change markedComponent d v (MonoidAlgebra.single w (p.coeff w)) = _
  rw [markedComponent_single]
  simp [hp w hw, substitute, MonoidAlgebra.lift_single]

end Ordered

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/OrderedIntervalMap.lean
section

/-!
# Degree-coordinate maps for specialization to words

Reading a fixed target word after marking the source degree is a linear function
of the source coefficients. This supplies the map on affine spaces used in the
closure step of Lemma 13.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

variable {K E σ τ : Type*} [Field K] [Field E]

/-- The coordinate polynomial of one target word after source-degree marking. -/
noncomputable def wordCoordinate [Fintype σ] (d e : ℕ) (v : σ → WordPoly K τ)
    (w : Fin e → τ) : MvPolynomial (Fin d → σ) K :=
  ∑ a : Fin d → σ, MvPolynomial.X a * MvPolynomial.C ((FreeMonoid.lift v (word a)).coeff (word w))

/-- The affine coordinate map agrees with marking the input and reading its output words. -/
theorem eval_wordCoordinate [Fintype σ] (d e : ℕ) (v : σ → WordPoly K τ)
    (p : WordPoly K σ) :
    (fun w => MvPolynomial.eval (coefficients d p) (wordCoordinate d e v w)) =
      coefficients e (markedComponent d v p) := by
  classical
  funext w
  rw [markedComponent_eq_sum]
  simp [wordCoordinate, coefficients, MonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply]

/-- Scalar extension of the row-ordered permanent or determinant is the same family
with coefficients in the extended field. -/
theorem map_rowPolynomial (f : K →+* E) (n : ℕ) (signed : Bool) :
    MonoidAlgebra.mapRingHom (FreeMonoid (Fin n × Fin n)) f (rowPolynomial K n signed) =
      rowPolynomial E n signed := by
  simp [rowPolynomial, map_sum, apply_ite f]

/-- The row-ordered permutation sums have only words of length `n` in their support. -/
theorem rowPolynomial_word_length (n : ℕ) (signed : Bool) (w : FreeMonoid (Fin n × Fin n))
    (hw : w ∈ (rowPolynomial K n signed).coeff.support) : w.toList.length = n := by
  classical
  by_contra hn
  apply Finsupp.mem_support_iff.mp hw
  change (∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single (word fun i => (i, π i))
    (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : K) else 1)).coeff w = 0
  have hz (π : Equiv.Perm (Fin n)) : word (fun i => (i,π i)) ≠ w :=
    fun h => hn (by rw [← h]; simp [word])
  simp [hz, Finsupp.finsetSum_apply]

/-- Marked substitution of the output is evaluation of the same shared program
in the marker polynomial algebra. -/
theorem marked_word_output {s : ℕ} (c : VPVNP.Circuit K σ s)
    (v : σ → WordPoly K τ) (d : ℕ) :
    markedComponent d v (output c) =
      (c.eval (algebraMap K (Polynomial (WordPoly K τ)))
        (fun x => Polynomial.C (v x) * Polynomial.X)).coeff d := by
  let y := fun x => Polynomial.C (v x) * Polynomial.X
  unfold markedComponent output
  change ((substitute y).toRingHom (c.eval _ _)).coeff d = _
  rw [c.eval_hom]
  apply congrArg (fun g : Polynomial _ => g.coeff d)
  congr 1
  · funext r
    simp [y, substitute, MonoidAlgebra.lift_single, Algebra.smul_def]
  · funext x
    simp [y, substitute, MonoidAlgebra.lift_single]

end Ordered

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/OrderedRankDescent.lean
section

/-!
# Characteristic invariance of ordered border size

The constants of a fixed ordered circuit may be replaced by independent scalar
parameters. An equation for its degree component over an infinite field therefore
continues to hold over every extension. This permits the two-cut dichotomy to be
run over a single algebraic closure for each characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

open MvPolynomial
open VPVNP

/-- Extending the scalars of a circuit extends each formal word coefficient. -/
theorem coefficients_mapConstants {R S σ : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (d : ℕ) (c : Circuit R σ m) (f : R →+* S) :
    coefficients d (output (c.mapConstants f)) = f ∘ coefficients d (output c) := by
  let h := MonoidAlgebra.mapRingHom (FreeMonoid σ) f
  have he : output (c.mapConstants f) = h (output c) := by
    unfold output Circuit.mapConstants
    rw [Circuit.eval_subst, Circuit.eval_hom]
    congr 1
    · funext r
      simp [h]
    · funext i
      simp [h]
  rw [he]
  funext a
  exact MonoidAlgebra.coeff_mapRingHom f _ _

private theorem eval_generic_word {K T α σ : Type*} [Field K] [CommRing T] {m d : ℕ}
    (c : Circuit (MvPolynomial α K) σ m) (t : MvPolynomial (Fin d → σ) K)
    (f : MvPolynomial α K →+* T) :
    eval₂ (f.comp C) (coefficients d (output (c.mapConstants f))) t =
      f (eval₂ C (coefficients d (output c)) t) := by
  rw [hom_eval₂, coefficients_mapConstants]
  rfl

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

/-- Polynomial equations for the finite-gate image over an infinite field remain
valid after extending the scalar labels and coefficients. -/
theorem degreeImage_equation_extend [Infinite K] {d s : ℕ}
    (t : MvPolynomial (Fin d → σ) K)
    (ht : ∀ v ∈ degreeImage K σ d s, eval v t = 0) :
    ∀ v ∈ degreeImage E σ d s, eval v (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (coefficients d (output g)) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← eval_generic_word g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext z; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [Circuit.mapConstants_comp]
    apply Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext x; simp [f]
  rw [eval_map, ← hf, ← hc, eval_generic_word]
  change f u = 0
  rw [hu, map_zero]

/-- Closure membership for a word coefficient vector over an infinite ground
field is invariant under extension of the ambient field. -/
theorem degreeImage_closure_extend_iff [Infinite K] {d s : ℕ} (v : (Fin d → σ) → K) :
    (algebraMap K E ∘ v) ∈ imageClosure (degreeImage E σ d s) ↔
    v ∈ imageClosure (degreeImage K σ d s) := by
  constructor
  · intro h t ht
    have he := h (map (algebraMap K E) t) (degreeImage_equation_extend t ht)
    rw [← map_eval] at he
    exact (algebraMap K E).injective (he.trans (map_zero _).symm)
  · apply map_mem_imageClosure
    rintro _ ⟨m, hm, c, rfl⟩
    exact ⟨m, hm, c.mapConstants (algebraMap K E), coefficients_mapConstants ..⟩

private theorem rowImage_extend_iff [Infinite K] (n s : ℕ) (signed : Bool) :
    coefficients n (rowPolynomial E n signed) ∈ imageClosure (degreeImage E _ n s) ↔
      coefficients n (rowPolynomial K n signed) ∈ imageClosure (degreeImage K _ n s) := by
  rw [← map_rowPolynomial (algebraMap K E) n signed]
  have he : coefficients n (MonoidAlgebra.mapRingHom _ (algebraMap K E) (rowPolynomial K n signed)) =
      algebraMap K E ∘ coefficients n (rowPolynomial K n signed) := by
    funext a
    exact MonoidAlgebra.coeff_mapRingHom ..
  rw [he, degreeImage_closure_extend_iff]

private theorem rowSize_le_iff (F : Type*) [Field F] (n s : ℕ) (signed : Bool) :
    borderSize n (rowPolynomial F n signed) ≤ s ↔
      coefficients n (rowPolynomial (AlgebraicClosure F) n signed) ∈
        imageClosure (degreeImage (AlgebraicClosure F) _ n s) := by
  rw [borderSize_le_iff, ← map_rowPolynomial (algebraMap F (AlgebraicClosure F)) n signed]
  have he : coefficients n (MonoidAlgebra.mapRingHom _ (algebraMap F (AlgebraicClosure F))
      (rowPolynomial F n signed)) = fun a =>
        algebraMap F (AlgebraicClosure F) (coefficients n (rowPolynomial F n signed) a) := by
    funext a
    exact MonoidAlgebra.coeff_mapRingHom ..
  rw [he]
  rfl

/-- The ordered border size of either row-permutation family is invariant under field
extensions, with the algebraic closure convention on both sides. -/
theorem row_borderSize_extension (n : ℕ) (signed : Bool) :
    borderSize n (rowPolynomial E n signed) = borderSize n (rowPolynomial K n signed) := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hi (s : ℕ) : borderSize n (rowPolynomial E n signed) ≤ s ↔
      borderSize n (rowPolynomial K n signed) ≤ s := by
    rw [rowSize_le_iff, rowSize_le_iff]
    exact rowImage_extend_iff (K := AlgebraicClosure K) (E := AlgebraicClosure E) n s signed
  exact Nat.le_antisymm ((hi _).mpr le_rfl) ((hi _).mp le_rfl)

/-- The ordered border circuit size of the row permanent and row determinant depends
only on the characteristic. In characteristic zero it equals its value over the rationals. -/
theorem row_borderSize_characteristic (F E : Type*) [Field F] [Field E] (q n : ℕ)
    [CharP F q] [CharP E q] (signed : Bool) :
    borderSize n (rowPolynomial F n signed) = borderSize n (rowPolynomial E n signed) := by
  have through (k : Type) [Field k] [Algebra k F] [Algebra k E] :
      borderSize n (rowPolynomial F n signed) = borderSize n (rowPolynomial E n signed) :=
    (row_borderSize_extension (K := k) (E := F) n signed).trans
      (row_borderSize_extension (K := k) (E := E) n signed).symm
  rcases CharP.char_is_prime_or_zero F q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra F q
    let := ZMod.algebra E q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero F
    let := CharP.charP_to_charZero E
    exact through ℚ

end Ordered

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ModelGroundImage.lean
section

/-!
# Border size using circuits with constants in the ground field

Section 2.1 takes the circuit image over the algebraic closure of the ground
field. This file compares that image with the Zariski closure of outputs of
circuits whose constants lie in the ground field. A lower bound for the
geometric image gives the same gate-count lower bound for this second model.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {F σ : Type*} [Field F]

/-- Least size using the Zariski closure of the degree components of actual
circuits whose constants are drawn from `F`. -/
noncomputable def groundBorderSize (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, geometricApprox d s p from ⟨_, geometricApprox_circuitSize d p⟩)

/-- Any approximation by ground-field circuits is allowed in the geometric model. -/
theorem borderApprox_of_ground {d s : ℕ} {p : MvPolynomial σ F}
    (hp : geometricApprox d s p) : BorderApprox d s p := by
  unfold BorderApprox geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ hp
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants _, by rw [c.map_polynomial, coeffVector_map]⟩

/-- Transfers a geometric border-size lower bound to the literal ground-field
image at each length and in every characteristic. -/
theorem borderSize_le_groundBorderSize (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p ≤ groundBorderSize d p := by
  classical
  exact borderSize_le_iff.mpr (borderApprox_of_ground
    (Nat.find_spec (show ∃ s, geometricApprox d s p from ⟨_, geometricApprox_circuitSize d p⟩)))

/-- Over an infinite field the two minima agree. -/
theorem borderSize_eq_groundBorderSize [Infinite F] (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p = groundBorderSize d p := by
  classical
  refine le_antisymm (borderSize_le_groundBorderSize ..) (Nat.find_min' _ ?_)
  exact geometricApprox_of_baseChange (E := AlgebraicClosure F) (borderSize_spec d p)

namespace Ordered

private theorem exists_ground_approximation (d : ℕ) (p : WordPoly F σ) :
    ∃ s, coefficients d p ∈ imageClosure (degreeImage F σ d s) := by
  obtain ⟨m, c, hc⟩ := exists_output p
  exact ⟨m, subset_imageClosure _ ⟨m, le_rfl, c, congrArg (coefficients d) hc⟩⟩

/-- Least size for the closure of actual ground-field word coefficient vectors. -/
noncomputable def groundBorderSize (d : ℕ) (p : WordPoly F σ) : ℕ := by
  classical
  exact Nat.find (exists_ground_approximation d p)

/-- Extending the constants preserves an approximation of a word coefficient
vector on the ground-field image. -/
theorem approximates_of_ground {d s : ℕ} {p : WordPoly F σ}
    (hp : coefficients d p ∈ imageClosure (degreeImage F σ d s)) : approximates d s p := by
  apply map_mem_imageClosure _ hp
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants _, coefficients_mapConstants ..⟩

/-- A geometric lower bound for ordered circuits applies to the original field. -/
theorem borderSize_le_groundBorderSize (d : ℕ) (p : WordPoly F σ) :
    borderSize d p ≤ groundBorderSize d p := by
  classical
  exact borderSize_le_iff.mpr (approximates_of_ground (Nat.find_spec (exists_ground_approximation d p)))

/-- The two ordered sizes agree for all infinite ground fields. -/
theorem borderSize_eq_groundBorderSize [Infinite F] (d : ℕ) (p : WordPoly F σ) :
    borderSize d p = groundBorderSize d p := by
  classical
  refine le_antisymm (borderSize_le_groundBorderSize ..) (Nat.find_min' _ ?_)
  exact (degreeImage_closure_extend_iff (E := AlgebraicClosure F) _).mp (borderSize_le_iff.mp le_rfl)

end Ordered

end BorderVNP
end Computability
end OAI

end
