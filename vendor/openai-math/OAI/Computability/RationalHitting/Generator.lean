-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.RationalHitting.BlockDivision

-- OAI/Computability/RationalHitting/Deformation.lean
section

namespace OAI

namespace RationalHitting.QuantumLift
open HahnSeries Matrix MvPolynomial
open RationalHitting.QuantumMatrices RationalHitting.PolynomialHahn
open RationalHitting.BlockDivision
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
variable (χ : AddChar (ZMod d) K)

/-- The two-parameter polynomial lift. -/
def polynomialLift (R : Matrix (ZMod d) (ZMod d) K) :
    Matrix (ZMod d) (ZMod d) (MvPolynomial (Fin 2) K) := fun i j =>
  ∑ a : ZMod d, ∑ b : ZMod d,
    monomial (Finsupp.single 0 a.val + Finsupp.single 1 b.val)
      (fourierCoeff χ R a b * weyl χ a b i j)

lemma polynomialLift_embed (R : Matrix (ZMod d) (ZMod d) K) :
    PolynomialHahn.embed.mapMatrix (polynomialLift χ R) = representation χ (liftD χ R) := by
  ext i j g
  change (PolynomialHahn.embed (polynomialLift χ R i j)).coeff g = (lift χ R).coeff g i j
  simp only [polynomialLift, map_sum, HahnSeries.coeff_sum, embed_monomial,
    lift, Matrix.sum_apply, ]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have he : exponent (Finsupp.single 0 a.val + Finsupp.single 1 b.val) =
      toLex ((a.val : ℤ), (b.val : ℤ)) := by simp [exponent]
  rw [he]
  simp only [HahnSeries.coeff_single]
  split_ifs <;> rfl

lemma polynomialLift_specialize (hχ : χ.IsPrimitive) (R : Matrix (ZMod d) (ZMod d) K) :
    (MvPolynomial.aeval (fun _ : Fin 2 => (1 : K))).toRingHom.mapMatrix
      (polynomialLift χ R) = R := by
  have h := fourier_reconstruction χ hχ R
  ext i j
  have hij := congrFun (congrFun h i) j
  simpa [polynomialLift, eval_monomial, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] using hij

variable {m : Type*} [Fintype m] [DecidableEq m]

def blockPolynomial (A : Matrix m m (Matrix (ZMod d) (ZMod d) K)) :
    Matrix (m × ZMod d) (m × ZMod d) (MvPolynomial (Fin 2) K) :=
  fun i j => polynomialLift χ (A i.1 j.1) i.2 j.2

def blockOriginal (A : Matrix m m (Matrix (ZMod d) (ZMod d) K)) :
    Matrix (m × ZMod d) (m × ZMod d) K := fun i j => A i.1 j.1 i.2 j.2

lemma blockPolynomial_embed (A : Matrix m m (Matrix (ZMod d) (ZMod d) K)) :
    PolynomialHahn.embed.mapMatrix (blockPolynomial χ A) =
      blockEmbedding (representation χ) (fun i j => liftD χ (A i j)) := by
  funext ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (polynomialLift_embed χ (A i j)) a) b

lemma blockPolynomial_specialize (hχ : χ.IsPrimitive)
    (A : Matrix m m (Matrix (ZMod d) (ZMod d) K)) :
    (MvPolynomial.aeval (fun _ : Fin 2 => (1 : K))).toRingHom.mapMatrix
      (blockPolynomial χ A) = blockOriginal A := by
  funext ⟨i,a⟩ ⟨j,b⟩
  exact congrFun (congrFun (polynomialLift_specialize χ hχ (A i j)) a) b

/-- The rank gap forces the determinant of the actual polynomial lift to be
nonzero. The Hahn division ring is only a proof device; the resulting polynomial
is the original finite Fourier lift, not a new generator. -/
theorem blockPolynomial_det_ne_zero (hχ : χ.IsPrimitive)
    (A : Matrix m m (Matrix (ZMod d) (ZMod d) K))
    (hm : 1 ≤ Fintype.card m)
    (hA : (Fintype.card m - 1)*d < (blockOriginal A).rank) :
    (blockPolynomial χ A).det ≠ 0 := by
  let B := blockPolynomial χ A
  have hrank := RationalHitting.RankSpecialization.rank_le
    (MvPolynomial.aeval (fun _ : Fin 2 => (1 : K))) PolynomialHahn.embed
    PolynomialHahn.embed_injective B
  rw [blockPolynomial_specialize χ hχ, blockPolynomial_embed] at hrank
  have hu := isUnit_of_rank_gt (representation χ) (fun i j => liftD χ (A i j)) hm
    (by simpa [ZMod.card] using hA.trans_le hrank)
  have hdet : (PolynomialHahn.embed.mapMatrix B).det ≠ 0 := by
    rw [blockPolynomial_embed]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
  intro hz
  rw [← RingHom.map_det, hz, map_zero] at hdet
  exact hdet rfl

end
end RationalHitting.QuantumLift

namespace RationalHitting.ThreeLift
open Matrix Polynomial MvPolynomial
open QuantumMatrices QuantumLift
open scoped BigOperators
noncomputable section
variable {K E : Type*} [Field K] [Field E] {d : ℕ} [NeZero d]
variable (χ : AddChar (ZMod d) K)

/-- Coefficient polynomials for the exact cyclic-diagonal Fourier transform. -/
def coeffP (R : Matrix (ZMod d) (ZMod d) K[X]) (a b : ZMod d) : K[X] :=
  Polynomial.C ((d : K)⁻¹) * ∑ j, Polynomial.C (χ (-a*j)) * R j (j-b)

def uni : K[X] →+* MvPolynomial (Fin 3) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)

/-- The three-parameter polynomial lift, before specialization. -/
def lift (R : Matrix (ZMod d) (ZMod d) K[X]) :
    Matrix (ZMod d) (ZMod d) (MvPolynomial (Fin 3) K) := fun i j =>
  ∑ a : ZMod d, ∑ b : ZMod d,
    uni (coeffP χ R a b) * MvPolynomial.C (weyl χ a b i j) *
      MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val

/-- Embed t into a coefficient field, leaving p,r polynomial indeterminates. -/
def specialize (φ : K →+* E) (t : E) :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) E :=
  eval₂Hom (MvPolynomial.C.comp φ) (Fin.cases (MvPolynomial.C t) MvPolynomial.X)

lemma specialize_uni (φ : K →+* E) (t : E) (p : K[X]) :
    specialize φ t (uni p) = MvPolynomial.C (p.eval₂ φ t) := by
  have he : (specialize φ t).comp uni =
      MvPolynomial.C.comp (Polynomial.eval₂RingHom φ t) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [specialize,uni]
    · simp [specialize,uni]
  exact congrArg (fun h : K[X] →+* MvPolynomial (Fin 2) E => h p) he

lemma coeffP_eval (φ : K →+* E) (t : E)
    (R : Matrix (ZMod d) (ZMod d) K[X]) (a b : ZMod d) :
    (coeffP χ R a b).eval₂ φ t =
      QuantumMatrices.fourierCoeff (φ.toMonoidHom.compAddChar χ) ((Polynomial.eval₂RingHom φ t).mapMatrix R) a b := by
  simp [coeffP,QuantumMatrices.fourierCoeff,Polynomial.eval₂_mul,Polynomial.eval₂_finsetSum]

lemma weyl_map.{v_1, v_2} {K : Type v_1} {E : Type v_2} [Field K] [Field E]
  {d : ℕ} [NeZero d] (χ : AddChar (ZMod d) K) (φ : K →+* E) (a b i j : ZMod d) :
  φ (weyl χ a b i j) = weyl (φ.toMonoidHom.compAddChar χ) a b i j := by
  by_cases h : i = j+b <;> simp [weyl,h]

lemma specialize_lift (φ : K →+* E) (t : E)
    (R : Matrix (ZMod d) (ZMod d) K[X]) :
    (specialize φ t).mapMatrix (lift χ R) =
      polynomialLift (φ.toMonoidHom.compAddChar χ) ((Polynomial.eval₂RingHom φ t).mapMatrix R) := by
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,lift,map_sum,map_mul,map_pow,
    specialize_uni,coeffP_eval]
  simp only [specialize,eval₂Hom_X',eval₂Hom_C,RingHom.comp_apply,weyl_map,polynomialLift]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [MvPolynomial.monomial_add_single, ← MvPolynomial.C_mul_X_pow_eq_monomial,map_mul]
  rfl

lemma uni_totalDegree_le (p : K[X]) : (uni p).totalDegree ≤ p.natDegree := by
  classical
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum,map_mul,map_pow]
  apply totalDegree_finsetSum_le
  intro j hj
  simp only [uni,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_C _).le (totalDegree_pow _ _)).trans
  simp only [zero_add,totalDegree_X,Nat.mul_one]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

lemma coeffP_natDegree_le (R : Matrix (ZMod d) (ZMod d) K[X]) (D : ℕ)
    (hR : ∀ i j, (R i j).natDegree ≤ D) (a b : ZMod d) :
    (coeffP χ R a b).natDegree ≤ D := by
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hR _ _)

lemma lift_totalDegree_le (R : Matrix (ZMod d) (ZMod d) K[X]) (D : ℕ)
    (hR : ∀ i j, (R i j).natDegree ≤ D) (i j : ZMod d) :
    (lift χ R i j).totalDegree ≤ D+2*(d-1) := by
  apply totalDegree_finsetSum_le
  intro a _
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_mul _ _) (totalDegree_pow _ _)).trans
  apply (Nat.add_le_add (Nat.add_le_add (totalDegree_mul _ _) (totalDegree_pow _ _)) le_rfl).trans
  simp only [totalDegree_C,totalDegree_X,Nat.mul_one,Nat.add_zero]
  have hh := (uni_totalDegree_le (coeffP χ R a b)).trans (coeffP_natDegree_le χ R D hR a b)
  have ha : a.val ≤ d-1 := Nat.le_sub_one_of_lt (ZMod.val_lt a)
  have hb : b.val ≤ d-1 := Nat.le_sub_one_of_lt (ZMod.val_lt b)
  omega

end
end RationalHitting.ThreeLift

namespace RationalHitting.PencilDeformation
open Matrix Polynomial MvPolynomial
open TestPolynomial LaurentReduction
open scoped BigOperators
noncomputable section
variable {K E : Type*} [Field K] [CharZero K] [Field E] [CharZero E]
variable {w q M N : ℕ} [NeZero M]

def test (M N : ℕ) [NeZero M] (a : K) : Matrix (ZMod M) (ZMod M) K[X] :=
  (padded M N a).reindex (ZMod.finEquiv M).toEquiv (ZMod.finEquiv M).toEquiv

def polyBlocks (A : Fin w → Matrix (Fin q) (Fin q) K) (points : Fin w → K) :
    Matrix (Fin q) (Fin q) (Matrix (ZMod M) (ZMod M) K[X]) :=
  fun α β => ∑ i, A i α β • test M N (points i)

def polynomial (χ : AddChar (ZMod M) K)
    (A : Fin w → Matrix (Fin q) (Fin q) K) (points : Fin w → K) :
    Matrix (Fin q × ZMod M) (Fin q × ZMod M) (MvPolynomial (Fin 3) K) :=
  fun a b => ThreeLift.lift χ (polyBlocks (M := M) (N := N) A points a.1 b.1) a.2 b.2

lemma specialize.{v_1, v_2} {K : Type v_1} {E : Type v_2} [Field K]
  [CharZero K] [Field E] [CharZero E] {w q M N : ℕ} [NeZero M] (χ : AddChar (ZMod M) K)
  (φ : K →+* E) (t : E) (A : Fin w → Matrix (Fin q) (Fin q) K) (points : Fin w → K) :
  (ThreeLift.specialize φ t).mapMatrix (polynomial (N := N) χ A points) =
    QuantumLift.blockPolynomial (φ.toMonoidHom.compAddChar χ)
      (fun α β => (Polynomial.eval₂RingHom φ t).mapMatrix
        (polyBlocks (M := M) (N := N) A points α β)) := by
  funext ⟨α,i⟩ ⟨β,j⟩
  exact congrFun (congrFun (ThreeLift.specialize_lift χ φ t (polyBlocks A points α β)) i) j

lemma raw_specialize.{v_1, v_2} {K : Type v_1} {E : Type v_2}
  [Field K] [CharZero K] [Field E] [CharZero E] {w q M N : ℕ} [NeZero M] (φ : K →+* E)
  (A : Fin w → Matrix (Fin q) (Fin q) K) (points : Fin w → K) :
  QuantumLift.blockOriginal
      (fun α β => (Polynomial.eval₂RingHom ((HahnSeries.C : E →+* F E).comp φ)
        (HahnSeries.single 1 1)).mapMatrix (polyBlocks (M := M) (N := N) A points α β)) =
    (PaddedRank.raw (fun i => ((HahnSeries.C : E →+* F E).comp φ).mapMatrix (A i))
      (fun i => embed.mapMatrix (padded M N (φ (points i))))).reindex
        (Equiv.prodCongr (Equiv.refl (Fin q)) (ZMod.finEquiv M).toEquiv)
        (Equiv.prodCongr (Equiv.refl (Fin q)) (ZMod.finEquiv M).toEquiv) := by
  funext ⟨α,j⟩ ⟨β,k⟩
  simp only [QuantumLift.blockOriginal,polyBlocks,Matrix.sum_apply,Matrix.smul_apply,
    Polynomial.smul_eq_C_mul,RingHom.mapMatrix_apply,Matrix.map_apply,
    Polynomial.coe_eval₂RingHom,Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,
    Polynomial.eval₂_C,Matrix.reindex_apply,Equiv.prodCongr_symm,
    Equiv.prodCongr_apply,Equiv.refl_symm,test]
  apply Finset.sum_congr rfl
  intro i _
  change ((HahnSeries.C : E →+* F E).comp φ) (A i α β) *
    (padded M N (points i) ((ZMod.finEquiv M).symm j) ((ZMod.finEquiv M).symm k)).eval₂
      ((HahnSeries.C : E →+* F E).comp φ) (HahnSeries.single 1 1) =
    ((HahnSeries.C : E →+* F E).comp φ) (A i α β) *
      embed (padded M N (φ (points i)) ((ZMod.finEquiv M).symm j) ((ZMod.finEquiv M).symm k))
  rw [eval₂_padded]

/-- The three-variable determinant is nonzero. The witness can lie over an
extension field and is never an input to the generator. -/

theorem det_ne_zero (χ : AddChar (ZMod M) K) (hχ : χ.IsPrimitive)
    (φ : K →+* E) (points : Fin w → K) (hp : Function.Injective points)
    (A : Fin w → Matrix (Fin q) (Fin q) K)
    (B e : ℕ) (hw : 1 ≤ w) (hq : 1 ≤ q) (hqB : q ≤ B)
    (hN : 1 ≤ N) (hMN : M = N+2*w^3*B) (hM : B*(2*w^3*B) < M) (he : 0 < e)
    (X : Fin w → Matrix (Fin e) (Fin e) (F E))
    (hX : Function.Injective (Rectangular.blockEval
      (fun i => ((HahnSeries.C : E →+* F E).comp φ).mapMatrix (A i)) X)) :
    (polynomial (N := N) χ A points).det ≠ 0 := by
  let : CharZero (F E) := CharZero.of_addMonoidHom
    (HahnSeries.C : E →+* F E).toAddMonoidHom (map_one (HahnSeries.C : E →+* F E))
    HahnSeries.C_injective
  let ψ : K →+* F E := (HahnSeries.C : E →+* F E).comp φ
  let τ : F E := HahnSeries.single 1 1
  let A' := fun i => ψ.mapMatrix (A i)
  let W := fun α β => (Polynomial.eval₂RingHom ψ τ).mapMatrix (polyBlocks (M := M) (N := N) A points α β)
  have hr := PaddedRank.rank_ge w B M N q e hw hN hMN hqB he
    (fun i => φ (points i)) (φ.injective.comp hp) A' X hX
  have hr' : (q-1)*M < (QuantumLift.blockOriginal W).rank := by
    rw [show QuantumLift.blockOriginal W = _ from raw_specialize φ A points, Matrix.rank_reindex]
    exact (PaddedRank.numeric_gap w B M N q hq hqB hMN hM).trans_le hr
  have hχ' : (ψ.toMonoidHom.compAddChar χ).IsPrimitive :=
    hχ.compMulHom_of_isPrimitive ψ.injective
  have hd := QuantumLift.blockPolynomial_det_ne_zero (ψ.toMonoidHom.compAddChar χ) hχ' W
    (by simpa using hq) (by simpa using hr')
  intro hz
  have hm := congrArg (ThreeLift.specialize ψ τ) hz
  rw [map_zero, RingHom.map_det, specialize χ ψ τ] at hm
  exact hd hm

lemma polyBlocks_degree.{v_1} {K : Type v_1} [Field K] [CharZero K]
  {w q M N : ℕ} [NeZero M] (A : Fin w → Matrix (Fin q) (Fin q) K) (points : Fin w → K)
  (α β : Fin q) (i j : ZMod M) :
  (polyBlocks (M := M) (N := N) A points α β i j).natDegree ≤ M - 1 := by
  simp only [polyBlocks,Matrix.sum_apply,Matrix.smul_apply,Polynomial.smul_eq_C_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r _
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  exact padded_natDegree_le M N (points r) _ _

lemma entry_degree (χ : AddChar (ZMod M) K)
    (A : Fin w → Matrix (Fin q) (Fin q) K) (points : Fin w → K)
    (a b : Fin q × ZMod M) :
    (polynomial (N := N) χ A points a b).totalDegree ≤ 3*M := by
  have hh := ThreeLift.lift_totalDegree_le χ (polyBlocks (M := M) (N := N) A points a.1 b.1)
    (M-1) (polyBlocks_degree A points a.1 b.1) a.2 b.2
  exact hh.trans (by omega)
end
end RationalHitting.PencilDeformation


namespace RationalHitting.ThreeLift
open Matrix Polynomial MvPolynomial
open QuantumMatrices
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] {d : ℕ} [NeZero d]
variable (χ : AddChar (ZMod d) K)

lemma coeffP_zero (a b : ZMod d) : coeffP χ 0 a b = 0 := by simp [coeffP]
lemma coeffP_add (R S : Matrix (ZMod d) (ZMod d) K[X]) (a b : ZMod d) :
    coeffP χ (R+S) a b = coeffP χ R a b + coeffP χ S a b := by
  simp [coeffP,mul_add,Finset.sum_add_distrib]
lemma coeffP_smul (c : K) (R : Matrix (ZMod d) (ZMod d) K[X]) (a b : ZMod d) :
    coeffP χ (c • R) a b = Polynomial.C c * coeffP χ R a b := by
  simp only [coeffP,Matrix.smul_apply,Polynomial.smul_eq_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma lift_zero : lift χ 0 = 0 := by
  funext i j
  simp [lift,coeffP_zero]
lemma lift_add (R S : Matrix (ZMod d) (ZMod d) K[X]) :
    lift χ (R+S) = lift χ R + lift χ S := by
  funext i j
  simp [lift,coeffP_add,map_add,add_mul,Finset.sum_add_distrib]
lemma lift_smul (c : K) (R : Matrix (ZMod d) (ZMod d) K[X]) :
    lift χ (c • R) = c • lift χ R := by
  funext i j
  simp only [lift,coeffP_smul,map_mul,uni,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
    Matrix.smul_apply,MvPolynomial.smul_eq_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def linear : Matrix (ZMod d) (ZMod d) K[X] →ₗ[K]
    Matrix (ZMod d) (ZMod d) (MvPolynomial (Fin 3) K) where
  toFun := lift χ
  map_add' := lift_add χ
  map_smul' := by intro c R; simpa using lift_smul χ c R

lemma lift_sum {ι : Type*} (S : Finset ι) (R : ι → Matrix (ZMod d) (ZMod d) K[X]) :
    lift χ (∑ i ∈ S, R i) = ∑ i ∈ S, lift χ (R i) := map_sum (linear χ) R S
end
end RationalHitting.ThreeLift

end OAI

end

-- OAI/Computability/RationalHitting/CyclotomicGrid.lean
section

namespace OAI

namespace RationalHitting.CyclotomicRing
open Polynomial Matrix Module
noncomputable section

def modulus (e : ℕ) : ℚ[X] := X^(2^e)+1

def degree (e : ℕ) : ℕ := 2^e

def dimension (e : ℕ) : ℕ := 2^(e+1)

lemma modulus_eq_cyclotomic (e : ℕ) : modulus e = cyclotomic (dimension e) ℚ := by
  rw [dimension,cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [modulus,Finset.sum_range_succ,add_comm]

instance modulus_irreducible (e : ℕ) : Fact (Irreducible (modulus e)) :=
  ⟨by rw [modulus_eq_cyclotomic]; exact cyclotomic.irreducible_rat (by unfold dimension; positivity)⟩

abbrev R (e : ℕ) := AdjoinRoot (modulus e)

lemma degree_pos (e : ℕ) : 0 < degree e := by unfold degree; positivity
lemma dimension_pos (e : ℕ) : 0 < dimension e := by unfold dimension; positivity

lemma modulus_monic (e : ℕ) : (modulus e).Monic := by
  simpa [modulus] using monic_X_pow_add_C (1 : ℚ) (pow_ne_zero e (by norm_num : (2 : ℕ) ≠ 0))

lemma modulus_natDegree (e : ℕ) : (modulus e).natDegree = degree e := by
  simp [modulus,degree]

def powerBasis (e : ℕ) : PowerBasis ℚ (R e) := AdjoinRoot.powerBasis' (modulus_monic e)

def basis (e : ℕ) : Basis (Fin (degree e)) ℚ (R e) :=
  (powerBasis e).basis.reindex (finCongr (modulus_natDegree e))

lemma basis_apply (e : ℕ) (i : Fin (degree e)) :
    basis e i = AdjoinRoot.root (modulus e)^i.val := by
  rw [basis,Basis.reindex_apply]
  exact (powerBasis e).basis_eq_pow _

instance dimension_neZero (e : ℕ) : NeZero (dimension e) := ⟨(dimension_pos e).ne'⟩

instance charZero (e : ℕ) : CharZero (R e) :=
  CharZero.of_addMonoidHom (algebraMap ℚ (R e)).toAddMonoidHom
    (map_one (algebraMap ℚ (R e))) (algebraMap ℚ (R e)).injective

instance finite (e : ℕ) : Module.Finite ℚ (R e) :=
  (modulus_monic e).finite_adjoinRoot

def intoComplex (e : ℕ) : R e →ₐ[ℚ] ℂ := IsAlgClosed.lift

/-- The cyclotomic quotient is a field for the chosen powers of two.
Irreducibility allows regular-representation invertibility to be proved
at a single primitive root. -/
lemma root_primitive (e : ℕ) : IsPrimitiveRoot (AdjoinRoot.root (modulus e)) (dimension e) := by
  apply (Polynomial.isRoot_cyclotomic_iff).mp
  have hh := AdjoinRoot.isRoot_root (modulus e)
  rw [← Polynomial.map_cyclotomic (dimension e) (algebraMap ℚ (R e)),
    ← modulus_eq_cyclotomic e]
  exact hh

def character (e : ℕ) : AddChar (ZMod (dimension e)) (R e) :=
  AddChar.zmodChar (dimension e) (root_primitive e).pow_eq_one

lemma character_primitive (e : ℕ) : (character e).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root _ (root_primitive e)

def rho (e : ℕ) : R e →ₐ[ℚ] Matrix (Fin (degree e)) (Fin (degree e)) ℚ :=
  Algebra.leftMulMatrix (basis e)

lemma rho_root_apply (e : ℕ) (i j : Fin (degree e)) :
    rho e (AdjoinRoot.root (modulus e)) i j =
      (basis e).repr (AdjoinRoot.root (modulus e)^(j.val+1)) i := by
  rw [rho,Algebra.leftMulMatrix_eq_repr_mul,basis_apply,pow_succ']

end
end RationalHitting.CyclotomicRing


namespace RationalHitting.FiniteGrid
open MvPolynomial Matrix
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] {k : ℕ}

/-- The fixed grid, independent of the coefficients, finds a nonzero value. -/
theorem exists_eval_ne_zero (p : MvPolynomial (Fin k) K) (hp : p ≠ 0)
    (S : Finset K) (hS : p.totalDegree < S.card) :
    ∃ x : Fin k → K, (∀ i, x i ∈ S) ∧ eval x p ≠ 0 := by
  classical
  by_contra! hz
  have hh := schwartz_zippel_totalDegree hp S
  have he : (Fintype.piFinset (fun _ : Fin k => S)).filter (fun x => eval x p = 0) =
      Fintype.piFinset (fun _ : Fin k => S) := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    exact hz x (Fintype.mem_piFinset.mp hx)
  rw [he] at hh
  have hpos : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) hS
  have hpos' : (0 : ℚ≥0) < S.card := by exact_mod_cast hpos
  have hpow : (S.card : ℚ≥0)^k ≠ 0 := pow_ne_zero _ (ne_of_gt hpos')
  have hcard : (Fintype.piFinset (fun _ : Fin k => S)).card = S.card^k := by simp
  rw [hcard,Nat.cast_pow,div_self hpow] at hh
  have hlt : (p.totalDegree : ℚ≥0) / S.card < 1 :=
    (div_lt_one hpos').mpr (by exact_mod_cast hS)
  exact (not_lt_of_ge hh) hlt

lemma det_totalDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial (Fin k) K)) (d : ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  calc
    ∑ i : ι, (A (σ i) i).totalDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum (fun i _ => hA _ _)
    _ = Fintype.card ι * d := by simp

/-- The common grid specializes a list of determinant conditions
simultaneously, rather than one formula gate at a time. -/
theorem simultaneous (P : List (MvPolynomial (Fin k) K))
    (hP : ∀ p ∈ P, p ≠ 0) (d : ℕ) (hd : ∀ p ∈ P, p.totalDegree ≤ d)
    (S : Finset K) (hS : P.length * d < S.card) :
    ∃ x : Fin k → K, (∀ i, x i ∈ S) ∧ ∀ p ∈ P, eval x p ≠ 0 := by
  have hprod : P.prod ≠ 0 := List.prod_ne_zero (by intro hz; exact hP 0 hz rfl)
  have hdeg : P.prod.totalDegree ≤ P.length*d := by
    apply (totalDegree_list_prod P).trans
    clear hS hprod hP
    induction P with
    | nil => simp
    | cons p P ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have hh := hd p (by simp)
      have htail := ih (fun z hz => hd z (by simp [hz]))
      rw [Nat.add_mul,Nat.one_mul]
      omega
  obtain ⟨x,hx,hxp⟩ := exists_eval_ne_zero P.prod hprod S (hdeg.trans_lt hS)
  refine ⟨x,hx,?_⟩
  intro p hp hz
  apply hxp
  change eval₂Hom (RingHom.id K) x P.prod = 0
  rw [map_list_prod]
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨p,hp,hz⟩

end
end RationalHitting.FiniteGrid

end OAI

end

-- OAI/Computability/RationalHitting/Certificates.lean
section

namespace OAI


namespace RationalHitting.LocalSpecialization
open IsLocalization Matrix
noncomputable section
variable {P K E : Type*} [CommRing P] [Field K] [Field E]

def denominators (ev : P →+* K) : Submonoid P where
  carrier := {p | ev p ≠ 0}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change ev (x*y) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hx hy

abbrev Regular (ev : P →+* K) := Localization (denominators ev)

def evaluate (ev : P →+* K) : Regular ev →+* K :=
  IsLocalization.lift (fun y : denominators ev => isUnit_iff_ne_zero.mpr y.property)

@[simp] lemma evaluate_algebraMap (ev : P →+* K) (p : P) :
    evaluate ev (algebraMap P (Regular ev) p) = ev p := IsLocalization.lift_eq _ _

/-- Only fractions whose denominator is nonzero at the point are evaluated.
The entire division algebra is deliberately not given a specialization. -/
lemma evaluate_reflects_units (ev : P →+* K) (x : Regular ev)
    (hx : IsUnit (evaluate ev x)) : IsUnit x := by
  obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq (denominators ev) x
  have heq : ev a = ev b * evaluate ev (IsLocalization.mk' (Regular ev) a b) :=
    (IsLocalization.lift_mk'_spec _ a _ b).mp rfl
  have ha : ev a ≠ 0 := by rw [heq]; exact mul_ne_zero b.property hx.ne_zero
  let a' : denominators ev := ⟨a,ha⟩
  apply isUnit_iff_exists_inv.mpr
  exact ⟨IsLocalization.mk' (Regular ev) (b : P) a', IsLocalization.mk'_mul_mk'_eq_one a' b⟩

def intoField (ev : P →+* K) (j : P →+* E) (hj : Function.Injective j) :
    Regular ev →+* E :=
  IsLocalization.lift (fun y : denominators ev => isUnit_iff_ne_zero.mpr (by
    intro hz
    have hy : (y : P) = 0 := hj (hz.trans (map_zero j).symm)
    exact y.property (by rw [hy,map_zero])))

@[simp] lemma intoField_algebraMap (ev : P →+* K) (j : P →+* E)
    (hj : Function.Injective j) (p : P) :
    intoField ev j hj (algebraMap P (Regular ev) p) = j p := IsLocalization.lift_eq _ _

lemma intoField_injective (ev : P →+* K) (j : P →+* E) (hj : Function.Injective j) :
    Function.Injective (intoField ev j hj) := by
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  constructor
  · intro h
    simpa only [intoField_algebraMap] using congrArg (intoField ev j hj) h
  · intro h
    rw [hj h]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma matrix_reflects_units (ev : P →+* K) (A : Matrix ι ι (Regular ev))
    (hA : IsUnit ((evaluate ev).mapMatrix A)) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
  apply evaluate_reflects_units ev
  rwa [RingHom.map_det]

end
end RationalHitting.LocalSpecialization

namespace RationalHitting.QuantumLift
open Matrix HahnSeries
open RationalHitting.LocalSpecialization RationalHitting.PolynomialHahn
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
  {n : ℕ} (χ : AddChar (ZMod d) K)

/-- The original tree remains defined after the generic deformation. A nonzero
original value becomes invertible. Domain preservation uses the localization
regular at (1,1), while final invertibility uses the division subring. -/
theorem formula_invertible_value (hχ : χ.IsPrimitive) (f : Formula n)
    (W : Fin n → Matrix (ZMod d) (ZMod d) K) (a : Matrix (ZMod d) (ZMod d) K)
    (ha : f.Eval (algebraMap ℚ _) W a) (ha0 : a ≠ 0) :
    ∃ b : Matrix (ZMod d) (ZMod d) (HahnSeries Exponents K),
      f.Eval (algebraMap ℚ _) (fun i => representation χ (liftD χ (W i))) b ∧ IsUnit b := by
  let P := MvPolynomial (Fin 2) K
  let ev : P →+* K := (MvPolynomial.aeval (fun _ : Fin 2 => (1 : K))).toRingHom
  let O := Regular ev
  let cO : ℚ →+* Matrix (ZMod d) (ZMod d) O :=
    (algebraMap O _).comp ((algebraMap P O).comp (MvPolynomial.C.comp (algebraMap ℚ K)))
  let X : Fin n → Matrix (ZMod d) (ZMod d) O := fun i =>
    (algebraMap P O).mapMatrix (polynomialLift χ (W i))
  let eps : Matrix (ZMod d) (ZMod d) O →+* Matrix (ZMod d) (ZMod d) K :=
    (evaluate ev).mapMatrix
  let inc : Matrix (ZMod d) (ZMod d) O →+*
      Matrix (ZMod d) (ZMod d) (HahnSeries Exponents K) :=
    (intoField ev PolynomialHahn.embed PolynomialHahn.embed_injective).mapMatrix
  have hX : (fun i => eps (X i)) = W := by
    funext i
    change (evaluate ev).mapMatrix ((algebraMap P O).mapMatrix (polynomialLift χ (W i))) = W i
    have heq : (evaluate ev).mapMatrix ((algebraMap P O).mapMatrix (polynomialLift χ (W i))) =
        ev.mapMatrix (polynomialLift χ (W i)) := by
      ext j k
      exact evaluate_algebraMap ev _
    rw [heq]
    exact polynomialLift_specialize χ hχ (W i)
  have ha' : f.Eval (eps.comp cO) (fun i => eps (X i)) a := by
    rw [hX, RingHom.ext_rat (eps.comp cO) (algebraMap ℚ _)]
    exact ha
  obtain ⟨y,hy,hyval⟩ := ha'.lift eps (matrix_reflects_units ev)
  have hy0 : y ≠ 0 := by
    intro hz
    apply ha0
    rw [← hyval,hz,map_zero]
  have hinc : Function.Injective inc := Matrix.map_injective (intoField_injective ev _ _)
  have hb0 : inc y ≠ 0 := by
    intro hz
    exact hy0 (hinc (hz.trans (map_zero inc).symm))
  have hiX : (fun i => inc (X i)) = (fun i => representation χ (liftD χ (W i))) := by
    funext i
    have heq : inc (X i) = PolynomialHahn.embed.mapMatrix (polynomialLift χ (W i)) := by
      funext j k
      exact intoField_algebraMap ev PolynomialHahn.embed PolynomialHahn.embed_injective _
    rw [heq]
    exact polynomialLift_embed χ (W i)
  have hb : f.Eval (algebraMap ℚ _) (fun i => representation χ (liftD χ (W i))) (inc y) := by
    have hh := hy.map inc
    rw [hiX, RingHom.ext_rat (inc.comp cO) (algebraMap ℚ _)] at hh
    exact hh
  let : CharZero (Matrix (ZMod d) (ZMod d) (HahnSeries Exponents K)) :=
    charZero_of_inj_zero fun m hm => by
      have hh := congrFun (congrFun hm (0 : ZMod d)) (0 : ZMod d)
      have hh0 := congrArg (fun z : HahnSeries Exponents K => z.coeff 0) hh
      simpa [Matrix.natCast_apply, ← HahnSeries.single_zero_natCast] using hh0
  let : CharZero (DivisionSubring χ) :=
    (representation χ).charZero
  refine ⟨inc y,hb,?_⟩
  apply Formula.Eval.unit_of_division_lift (representation χ) (c := Rat.castHom (DivisionSubring χ))
    (X := fun i => liftD χ (W i)) (h := f) _ hb0
  rwa [RingHom.ext_rat ((representation χ).comp (Rat.castHom (DivisionSubring χ)))
    (algebraMap ℚ _)]

end
end RationalHitting.QuantumLift

namespace RationalHitting
open Matrix
noncomputable section

theorem formula_invertible_witness {n d : ℕ} (hd : 0 < d) (f : Formula n)
    (W : Fin n → Matrix (Fin d) (Fin d) ℚ) (a : Matrix (Fin d) (Fin d) ℚ)
    (ha : f.Eval (algebraMap ℚ _) W a) (ha0 : a ≠ 0) :
    ∃ (X : Fin n → Matrix (Fin d) (Fin d) (HahnSeries QuantumLift.Exponents ℂ))
      (v : Matrix (Fin d) (Fin d) (HahnSeries QuantumLift.Exponents ℂ)),
      f.Eval (algebraMap ℚ _) X v ∧ IsUnit v := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let e := Matrix.reindexRingEquiv ℂ (ZMod.finEquiv d).toEquiv
  let j : Matrix (Fin d) (Fin d) ℚ →+* Matrix (ZMod d) (ZMod d) ℂ :=
    e.toRingHom.comp (algebraMap ℚ ℂ).mapMatrix
  have hj : Function.Injective j := e.injective.comp (Matrix.map_injective (algebraMap ℚ ℂ).injective)
  have ha' : f.Eval (algebraMap ℚ _) (fun i => j (W i)) (j a) := by
    have hh := ha.map j
    rwa [RingHom.ext_rat (j.comp (algebraMap ℚ _)) (algebraMap ℚ _)] at hh
  have ha0' : j a ≠ 0 := by
    intro hz
    exact ha0 (hj (hz.trans (map_zero j).symm))
  have hζ := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  let χ := AddChar.zmodChar d hζ.pow_eq_one
  have hχ : χ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root d hζ
  obtain ⟨b,hb,hbu⟩ := QuantumLift.formula_invertible_value χ hχ f
    (fun i => j (W i)) (j a) ha' ha0'
  let r := Matrix.reindexRingEquiv (HahnSeries QuantumLift.Exponents ℂ) (ZMod.finEquiv d).toEquiv.symm
  refine ⟨fun i => r (QuantumLift.representation χ (QuantumLift.liftD χ (j (W i)))), r b, ?_, hbu.map r⟩
  have hh := hb.map r.toRingHom
  rwa [RingHom.ext_rat (r.toRingHom.comp (algebraMap ℚ _)) (algebraMap ℚ _)] at hh

end
end RationalHitting

namespace RationalHitting.PencilCertificates
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {K E : Type*} [Field K] [CharZero K] [Field E] [CharZero E]
instance laurentCharZero {E : Type*} [Field E] [CharZero E] : CharZero (LaurentReduction.F E) :=
  CharZero.of_addMonoidHom (HahnSeries.C : E →+* LaurentReduction.F E).toAddMonoidHom
    (map_one (HahnSeries.C : E →+* LaurentReduction.F E)) HahnSeries.C_injective

variable {n q M N : ℕ} [NeZero M]

def coefficients (L : Matrix (Fin q) (Fin q) (Affine.Form n)) :
    Fin (n+1) → Matrix (Fin q) (Fin q) K :=
  fun i a b => (algebraMap ℚ K) (Affine.coeff (L a b) i)

def lifts (χ : AddChar (ZMod M) K) (N n : ℕ) :
    Fin (n+1) → Matrix (ZMod M) (ZMod M) (MvPolynomial (Fin 3) K) :=
  fun i => ThreeLift.lift χ (PencilDeformation.test M N (i.val : K))

def polynomial (χ : AddChar (ZMod M) K) (N : ℕ)
    (L : Matrix (Fin q) (Fin q) (Affine.Form n)) :=
  PencilDeformation.polynomial (N := N) χ (coefficients (K := K) L) (fun i => (i.val : K))

def determinant (χ : AddChar (ZMod M) K) (N : ℕ)
    (L : Matrix (Fin q) (Fin q) (Affine.Form n)) := (polynomial χ N L).det

lemma polynomial_apply (χ : AddChar (ZMod M) K)
    (L : Matrix (Fin q) (Fin q) (Affine.Form n)) (a b : Fin q × ZMod M) :
    polynomial χ N L a b = ∑ i, MvPolynomial.C ((algebraMap ℚ K) (Affine.coeff (L a.1 b.1) i)) *
      lifts χ N n i a.2 b.2 := by
  unfold polynomial PencilDeformation.polynomial PencilDeformation.polyBlocks
  rw [ThreeLift.lift_sum]
  simp only [Matrix.sum_apply,ThreeLift.lift_smul,Matrix.smul_apply,
    MvPolynomial.smul_eq_C_mul,coefficients,lifts]

lemma specialized (χ : AddChar (ZMod M) K)
    (L : Matrix (Fin q) (Fin q) (Affine.Form n)) (x : Fin 3 → K) :
    (eval₂Hom (RingHom.id K) x).mapMatrix (polynomial χ N L) =
      Matrix.compRingEquiv (Fin q) (ZMod M) K
        (L.map (Affine.homogeneous (algebraMap ℚ _) (fun i =>
          (eval₂Hom (RingHom.id K) x).mapMatrix (lifts χ N n i)))) := by
  rw [Affine.homogeneous_flat]
  funext a b
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,polynomial_apply,map_sum,map_mul,
    eval₂Hom_C,RingHom.id_apply]

lemma block_eq (φ : K →+* E) (L : Matrix (Fin q) (Fin q) (Affine.Form n))
    {d : ℕ} (X : Fin n → Matrix (Fin d) (Fin d) E) :
    Rectangular.blockMatrix (fun i => φ.mapMatrix (coefficients (K := K) L i)) (Fin.cases 1 X) =
      Matrix.compRingEquiv (Fin q) (Fin d) E (L.map (Affine.eval (algebraMap ℚ _) X)) := by
  have hc (a : ℚ) : φ ((algebraMap ℚ K) a) = (algebraMap ℚ E) a :=
    DFunLike.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ K)) (algebraMap ℚ E)) a
  have hm : L.map (Affine.eval (algebraMap ℚ _) X) =
      L.map (Affine.homogeneous (algebraMap ℚ _) (Fin.cases 1 X)) := by
    funext a b
    exact (Affine.homogeneous_one _ X (L a b)).symm
  rw [hm,Affine.homogeneous_flat]
  funext a b
  simp only [Rectangular.blockMatrix,Matrix.sum_apply,Matrix.kroneckerMap_apply,
    RingHom.mapMatrix_apply,Matrix.map_apply,coefficients,hc]

lemma determinant_ne_zero (χ : AddChar (ZMod M) K) (hχ : χ.IsPrimitive)
    (φ : K →+* E) (L : Matrix (Fin q) (Fin q) (Affine.Form n))
    (B d : ℕ) (hq : 1 ≤ q) (hqB : q ≤ B) (hN : 1 ≤ N)
    (hMN : M = N+2*(n+1)^3*B) (hM : B*(2*(n+1)^3*B) < M) (hd : 0 < d)
    (X : Fin n → Matrix (Fin d) (Fin d) (LaurentReduction.F E))
    (hX : IsUnit (L.map (Affine.eval (algebraMap ℚ _) X))) :
    determinant χ N L ≠ 0 := by
  apply PencilDeformation.det_ne_zero χ hχ φ (fun i : Fin (n+1) => (i.val : K))
    (by intro i j h; apply Fin.ext; change (i.val : K) = (j.val : K) at h; exact Nat.cast_injective h) (coefficients L) B d
      (by omega) hq hqB hN hMN hM hd (Fin.cases 1 X)
  apply Rectangular.blockEval_injective_of_isUnit
  rw [block_eq]
  exact hX.map (Matrix.compRingEquiv (Fin q) (Fin d) (LaurentReduction.F E))


lemma degree_le (χ : AddChar (ZMod M) K)
    (L : Matrix (Fin q) (Fin q) (Affine.Form n)) :
    (determinant χ N L).totalDegree ≤ 3*q*M^2 := by
  have hh := FiniteGrid.det_totalDegree_le (polynomial χ N L) (3*M)
    (PencilDeformation.entry_degree χ (coefficients L) (fun i => (i.val : K)))
  simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card] at hh
  exact hh.trans_eq (by ring)

end
end RationalHitting.PencilCertificates

end OAI

end

-- OAI/Computability/RationalHitting/Generator.lean
section

namespace OAI

namespace RationalHitting.Generator
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

def D (e : ℕ) : ℕ := CyclotomicRing.dimension e * CyclotomicRing.degree e

/-- Entrywise regular representation, flattening and fixed row-major reindexing. -/
def regular (e : ℕ) : Matrix (ZMod (CyclotomicRing.dimension e)) (ZMod (CyclotomicRing.dimension e))
    (CyclotomicRing.R e) →+* Mat (D e) :=
  (Matrix.reindexRingEquiv ℚ ((Equiv.prodCongr (ZMod.finEquiv (CyclotomicRing.dimension e)).symm.toEquiv
    (Equiv.refl (Fin (CyclotomicRing.degree e)))).trans finProdFinEquiv)).toRingHom.comp
    ((Matrix.compRingEquiv _ _ ℚ).toRingHom.comp (CyclotomicRing.rho e).toRingHom.mapMatrix)

/-- The fixed lexicographic three-dimensional integer grid, encoded by Fin H. -/
def grid (H : ℕ) : List (Fin 3 → Fin H) :=
  (List.finRange H).flatMap fun t => (List.finRange H).flatMap fun p =>
    (List.finRange H).map fun r => ![t,p,r]

lemma mem_grid (H : ℕ) (x : Fin 3 → Fin H) : x ∈ grid H := by
  simp only [grid,List.mem_flatMap,List.mem_map]
  refine ⟨x 0,by simp, x 1,by simp,x 2,by simp,?_⟩
  funext i
  fin_cases i <;> rfl

lemma grid_length (H : ℕ) : (grid H).length = H^3 := by
  simp [grid,List.length_flatMap,pow_succ,Nat.mul_assoc]

/-- The polynomial lift is evaluated over the exact rational quotient. -/
def Zring (n N e : ℕ) (x : Fin 3 → ℕ) (i : Fin (n+1)) :
    Matrix (ZMod (CyclotomicRing.dimension e)) (ZMod (CyclotomicRing.dimension e)) (CyclotomicRing.R e) :=
  (eval₂Hom (RingHom.id _) (fun j => (x j : CyclotomicRing.R e))).mapMatrix
    (PencilCertificates.lifts (CyclotomicRing.character e) N n i)

def Z (n N e : ℕ) (x : Fin 3 → ℕ) (i : Fin (n+1)) : Mat (D e) := regular e (Zring n N e x i)

def tupleAt (n N e : ℕ) (x : Fin 3 → ℕ) : Tuple n (D e) :=
  fun i => (Z n N e x 0)⁻¹ * Z n N e x i.succ

/-- The filtering step tests only Z_0, and receives no formula. -/
def atPoint (n N e : ℕ) (x : Fin 3 → ℕ) : Option (Tuple n (D e)) :=
  if (Z n N e x 0).det = 0 then none else some (tupleAt n N e x)

def output (n N e H : ℕ) : Output n where
  dimension := D e
  dimension_pos := Nat.mul_pos (CyclotomicRing.dimension_pos e) (CyclotomicRing.degree_pos e)
  tuples := (grid H).filterMap (fun x => atPoint n N e (fun i => (x i).val+1))

lemma length_output_le (n N e H : ℕ) : (output n N e H).tuples.length ≤ H^3 :=
  (List.length_filterMap_le _ _).trans_eq (grid_length H)

/-- The actual emitted rational normalization is the homomorphic image of the
quotient normalization. Consequently every original inverse occurrence is kept. -/
lemma transfer {n N e : ℕ} (x : Fin 3 → ℕ) (f : Formula n)
    (z : (Matrix (ZMod (CyclotomicRing.dimension e)) (ZMod (CyclotomicRing.dimension e))
      (CyclotomicRing.R e))ˣ)
    (hz : (z : Matrix _ _ _) = Zring n N e x 0)
    (v : Matrix (ZMod (CyclotomicRing.dimension e)) (ZMod (CyclotomicRing.dimension e)) (CyclotomicRing.R e))
    (hf : f.Eval (algebraMap ℚ _) (fun i => (↑z⁻¹ : Matrix _ _ _) * Zring n N e x i.succ) v)
    (hu : IsUnit v) :
    ∃ a, Evaluates f (tupleAt n N e x) a ∧ IsUnit a := by
  have hzinv : regular e (↑z⁻¹ : Matrix _ _ _) = (Z n N e x 0)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    change regular e (↑z⁻¹ : Matrix _ _ _) * regular e (Zring n N e x 0) = 1
    simp only [← map_mul,← hz,Units.inv_mul,map_one]
  refine ⟨regular e v,?_,hu.map (regular e)⟩
  have hh := hf.map (regular e)
  rw [RingHom.ext_rat ((regular e).comp (algebraMap ℚ _)) (algebraMap ℚ _)] at hh
  change f.Eval (algebraMap ℚ _) (tupleAt n N e x) (regular e v)
  change f.Eval (algebraMap ℚ _) (fun i => (regular e (Zring n N e x 0))⁻¹ * regular e (Zring n N e x i.succ)) (regular e v)
  simpa only [map_mul,hzinv,Z] using hh

lemma emitted {n N e H : ℕ} (x : Fin 3 → Fin H)
    (hz : IsUnit (Zring n N e (fun i => (x i).val+1) 0)) :
    tupleAt n N e (fun i => (x i).val+1) ∈ (output n N e H).tuples := by
  apply List.mem_filterMap.mpr
  refine ⟨x,mem_grid H x,?_⟩
  have hq := (Matrix.isUnit_iff_isUnit_det _).mp (hz.map (regular e))
  have hne : (Z n N e (fun i => (x i).val+1) 0).det ≠ 0 := hq.ne_zero
  simp [atPoint,hne]

end
end RationalHitting.Generator

namespace RationalHitting.Generator
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

abbrev WitnessField := HahnSeries QuantumLift.Exponents ℂ
instance witnessCharZero : CharZero WitnessField :=
  CharZero.of_addMonoidHom (HahnSeries.C : ℂ →+* WitnessField).toAddMonoidHom
    (map_one (HahnSeries.C : ℂ →+* WitnessField)) HahnSeries.C_injective

def witnessEmbedding (e : ℕ) : CyclotomicRing.R e →+* WitnessField :=
  (HahnSeries.C : ℂ →+* WitnessField).comp (CyclotomicRing.intoComplex e).toRingHom

def finPencil {n : ℕ} (f : Formula n) :
    Matrix (Fin (Fintype.card f.Index)) (Fin (Fintype.card f.Index)) (Affine.Form n) :=
  (Formula.pencil f).reindex (Fintype.equivFin f.Index) (Fintype.equivFin f.Index)

lemma finPencil_unit {n : ℕ} {R : Type*} [Ring R] (c : ℚ →+* R)
    (X : Fin n → R) (f : Formula n) :
    IsUnit ((finPencil f).map (Affine.eval c X)) ↔ IsUnit (Formula.realized c X f) := by
  let E := Matrix.reindexRingEquiv R (Fintype.equivFin f.Index)
  change IsUnit (E (Formula.realized c X f)) ↔ IsUnit (Formula.realized c X f)
  constructor
  · intro h; simpa using h.map E.symm
  · exact fun h => h.map E

def onePencil (n : ℕ) : Matrix (Fin 1) (Fin 1) (Affine.Form n) := fun _ _ => Affine.constant 1

def conditions {n : ℕ} (N e : ℕ) (f : Formula n) : List (MvPolynomial (Fin 3) (CyclotomicRing.R e)) :=
  PencilCertificates.determinant (CyclotomicRing.character e) N (onePencil n) ::
    f.certificates.map (fun h => PencilCertificates.determinant (CyclotomicRing.character e) N (finPencil h))

lemma condition_nonzero {n s N e : ℕ} (hs : 1 ≤ s) (f : Formula n) (hf : f.size ≤ s)
    (hnz : Nonzero f)
    (hN : 1 ≤ N) (hMN : CyclotomicRing.dimension e = N+2*(n+1)^3*(2*s+1))
    (hM : (2*s+1)*(2*(n+1)^3*(2*s+1)) < CyclotomicRing.dimension e) :
    ∀ p ∈ conditions N e f, p ≠ 0 := by
  obtain ⟨d,hd,W,a,ha,ha0⟩ := hnz
  obtain ⟨X,v,hv,hvu⟩ := formula_invertible_witness hd f W a ha ha0
  let C : WitnessField →+* LaurentReduction.F WitnessField := HahnSeries.C
  let Y : Fin n → Matrix (Fin d) (Fin d) (LaurentReduction.F WitnessField) := fun i => C.mapMatrix (X i)
  have hv' : Formula.Eval (algebraMap ℚ (Matrix (Fin d) (Fin d) (LaurentReduction.F WitnessField)))
      Y f (C.mapMatrix v) := by
    convert hv.map C.mapMatrix using 1
    exact RingHom.ext_rat _ _
  have hcert : ∀ h ∈ f.certificates, IsUnit (Formula.realized (algebraMap ℚ _) Y h) :=
    (Formula.certificates_iff (algebraMap ℚ _) Y f).mpr ⟨_,hv',hvu.map C.mapMatrix⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · apply PencilCertificates.determinant_ne_zero (CyclotomicRing.character e)
      (CyclotomicRing.character_primitive e) (witnessEmbedding e) (onePencil n)
      (2*s+1) 1 (by omega) (by omega) hN hMN hM (by omega) (fun _ => 0)
    have heq : (onePencil n).map (Affine.eval (algebraMap ℚ (Matrix (Fin 1) (Fin 1)
        (LaurentReduction.F WitnessField))) (fun _ => 0)) = 1 := by
      ext i j
      simp [onePencil,Affine.eval_constant,Matrix.one_apply,Subsingleton.elim i j]
    rw [heq]
    exact isUnit_one
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hp
    have hb := (Formula.certificate_bounds f s hs hf).2 h hh
    apply PencilCertificates.determinant_ne_zero (CyclotomicRing.character e)
      (CyclotomicRing.character_primitive e) (witnessEmbedding e) (finPencil h)
      (2*s+1) d hb.1 hb.2 hN hMN hM hd Y
    exact (finPencil_unit _ _ h).mpr (hcert h hh)

lemma condition_degree {n s N e : ℕ} (hs : 1 ≤ s) (f : Formula n) (hf : f.size ≤ s) :
    (conditions N e f).length ≤ s+2 ∧
    ∀ p ∈ conditions N e f, p.totalDegree ≤ 3*(2*s+1)*(CyclotomicRing.dimension e)^2 := by
  refine ⟨?_,?_⟩
  · have hh := (Formula.certificate_bounds f s hs hf).1
    simpa only [conditions,List.length_cons,List.length_map] using Nat.succ_le_succ hh
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (PencilCertificates.degree_le _ _).trans (by gcongr; omega)
    · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hp
      exact (PencilCertificates.degree_le _ _).trans (by gcongr; exact (Formula.certificate_bounds f s hs hf).2 h hh |>.2)

lemma integer_grid {K : Type*} [Field K] [CharZero K] (P : List (MvPolynomial (Fin 3) K))
    (hP : ∀ p ∈ P, p ≠ 0) (d H : ℕ) (hd : ∀ p ∈ P, p.totalDegree ≤ d)
    (hH : P.length*d < H) :
    ∃ x : Fin 3 → Fin H, ∀ p ∈ P, eval (fun i => (((x i).val+1 : ℕ) : K)) p ≠ 0 := by
  classical
  let S : Finset K := (Finset.range H).image (fun i => ((i+1 : ℕ) : K))
  have hS : S.card = H := by
    rw [Finset.card_image_of_injective,Finset.card_range]
    intro i j h
    have hh : i+1=j+1 := Nat.cast_injective h
    omega
  obtain ⟨x,hx,hxp⟩ := FiniteGrid.simultaneous P hP d hd S (by rwa [hS])
  have hm (i : Fin 3) : ∃ k : Fin H, ((k.val+1 : ℕ) : K) = x i := by
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (hx i)
    exact ⟨⟨k,Finset.mem_range.mp hk⟩,he⟩
  choose y hy using hm
  refine ⟨y,?_⟩
  intro p hp
  have heq : (fun i => (((y i).val+1 : ℕ) : K)) = x := funext hy
  simpa only [heq] using hxp p hp

lemma specialized_unit {K : Type*} [Field K] [CharZero K] {n q M N : ℕ} [NeZero M]
    (χ : AddChar (ZMod M) K) (L : Matrix (Fin q) (Fin q) (Affine.Form n)) (x : Fin 3 → K)
    (hx : eval x (PencilCertificates.determinant χ N L) ≠ 0) :
    IsUnit (L.map (Affine.homogeneous (algebraMap ℚ _) (fun i =>
      (eval₂Hom (RingHom.id K) x).mapMatrix (PencilCertificates.lifts χ N n i)))) := by
  have hd : IsUnit ((eval₂Hom (RingHom.id K) x).mapMatrix (PencilCertificates.polynomial χ N L)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.map_det]
    exact hx
  rw [PencilCertificates.specialized] at hd
  simpa using hd.map (Matrix.compRingEquiv (Fin q) (ZMod M) K).symm

lemma onePencil_unit {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Fin (n+1) → Matrix ι ι K)
    (h : IsUnit ((onePencil n).map (Affine.homogeneous (algebraMap ℚ _) Z))) : IsUnit (Z 0) := by
  have hh := h.map (Matrix.uniqueRingEquiv (m := Fin 1) (A := Matrix ι ι K)).toRingHom
  have heq : (Matrix.uniqueRingEquiv (m := Fin 1) (A := Matrix ι ι K))
      ((onePencil n).map (Affine.homogeneous (algebraMap ℚ _) Z)) = Z 0 := by
    change Affine.homogeneous (algebraMap ℚ _) Z (Affine.constant 1) = Z 0
    simp [Affine.homogeneous,Affine.coeff,Affine.constant,Fin.sum_univ_succ]
  change IsUnit ((Matrix.uniqueRingEquiv (m := Fin 1) (A := Matrix ι ι K))
      ((onePencil n).map (Affine.homogeneous (algebraMap ℚ _) Z))) at hh
  rwa [heq] at hh

/-- The finite formula-independent list hits every admissible nonzero formula
at a defined and invertible original-tree value. -/

theorem output_hits {n s N e H : ℕ} (hs : 1 ≤ s)
    (hN : 1 ≤ N) (hMN : CyclotomicRing.dimension e = N+2*(n+1)^3*(2*s+1))
    (hM : (2*s+1)*(2*(n+1)^3*(2*s+1)) < CyclotomicRing.dimension e)
    (hH : (s+2)*(3*(2*s+1)*(CyclotomicRing.dimension e)^2) < H) :
    Hits s (output n N e H) := by
  intro f hf _ha hnz
  have hb := condition_degree hs f hf (N := N) (e := e)
  obtain ⟨x,hx⟩ := integer_grid (conditions N e f)
    (condition_nonzero hs f hf hnz hN hMN hM) _ H hb.2 (lt_of_le_of_lt (Nat.mul_le_mul_right _ hb.1) hH)
  let t : Fin 3 → ℕ := fun i => (x i).val+1
  let Zr := Zring n N e t
  have hz : IsUnit (Zr 0) := by
    apply onePencil_unit Zr
    exact specialized_unit _ _ _ (hx _ (List.mem_cons_self ..))
  obtain ⟨z,hz'⟩ := hz
  have hcert : ∀ h ∈ f.certificates,
      IsUnit (Formula.realized (algebraMap ℚ _) (fun i => (↑z⁻¹ : Matrix _ _ _)*Zr i.succ) h) := by
    intro h hh
    apply (finPencil_unit _ _ h).mp
    apply Affine.normalized_pencil_unit (finPencil h) Zr z hz'
    apply specialized_unit
    exact hx _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨h,hh,rfl⟩))
  obtain ⟨v,hv,hu⟩ := (Formula.certificates_iff _ _ f).mp hcert
  obtain ⟨a,ha,hua⟩ := transfer t f z hz' v hv hu
  exact ⟨tupleAt n N e t,emitted x ⟨z,hz'⟩,a,ha,hua⟩

end
end RationalHitting.Generator

namespace RationalHitting.Parameters

/-- The parameters, with M the least power of two strictly above BΔ. -/
def w (n : ℕ) := n+1
def B (s : ℕ) := 2*s+1
def delta (n s : ℕ) := 2*(w n)^3*B s
def exponent (n s : ℕ) := Nat.log 2 (B s * delta n s)
def M (n s : ℕ) := 2^(exponent n s+1)
def N (n s : ℕ) := M n s-delta n s
def H (n s : ℕ) := 1+3*(s+2)*B s*(M n s)^3

theorem threshold_pos (n s : ℕ) : 0 < B s * delta n s := by
  simp only [B,delta,w]
  positivity

theorem threshold_lt (n s : ℕ) : B s * delta n s < M n s :=
  Nat.lt_pow_succ_log_self (by omega) _

theorem M_le (n s : ℕ) : M n s ≤ 2*(B s*delta n s) := by
  unfold M
  rw [pow_succ]
  have h := Nat.pow_log_le_self 2 (threshold_pos n s).ne'
  unfold exponent
  omega

theorem M_minimal (n s k : ℕ) (hk : B s*delta n s < 2^k) : M n s ≤ 2^k := by
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (threshold_pos n s).ne' hk)

theorem N_pos (n s : ℕ) : 1 ≤ N n s := by
  have hh := threshold_lt n s
  have hb : 1 ≤ B s := by unfold B; omega
  have hd : delta n s ≤ B s*delta n s := by nlinarith
  unfold N
  omega

theorem M_eq (n s : ℕ) : M n s = N n s+delta n s := by
  have hh := N_pos n s
  unfold N at *
  omega

theorem grid_large (n s : ℕ) : (s+2)*(3*B s*(M n s)^2) < H n s := by
  have hp : 1 ≤ M n s := Nat.one_le_iff_ne_zero.mpr (by unfold M; positivity)
  have hpow : (M n s)^2 ≤ (M n s)^3 := Nat.pow_le_pow_right hp (by omega)
  unfold H
  nlinarith [Nat.mul_le_mul_left (3*(s+2)*B s) hpow]

theorem w_bound (n s : ℕ) : w n ≤ n+s+1 := by unfold w; omega

theorem B_bound (n s : ℕ) : B s ≤ 2*(n+s+1) := by unfold B; omega

theorem delta_bound (n s : ℕ) : delta n s ≤ 4*(n+s+1)^4 := by
  calc delta n s ≤ 2*(n+s+1)^3*(2*(n+s+1)) := by
         unfold delta
         gcongr
         · exact w_bound n s
         · exact B_bound n s
       _ = _ := by ring

theorem polynomial_M (n s : ℕ) : M n s ≤ 16*(n+s+1)^5 := by
  calc M n s ≤ 2*(B s*delta n s) := M_le n s
       _ ≤ 2*((2*(n+s+1))*(4*(n+s+1)^4)) := by
          gcongr
          · exact B_bound n s
          · exact delta_bound n s
       _ = _ := by ring

theorem polynomial_H (n s : ℕ) (hn : 1 ≤ n) : H n s ≤ 24577*(n+s+1)^17 := by
  have hp : 1 ≤ (n+s+1)^17 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc H n s ≤ 1+3*(n+s+1)*(2*(n+s+1))*(16*(n+s+1)^5)^3 := by
         unfold H
         apply Nat.add_le_add_left
         apply Nat.mul_le_mul
         · apply Nat.mul_le_mul
           · exact Nat.mul_le_mul_left 3 (by omega)
           · exact B_bound n s
         · exact Nat.pow_le_pow_left (polynomial_M n s) 3
       _ = 1+24576*(n+s+1)^17 := by ring
       _ ≤ _ := by omega

end RationalHitting.Parameters

namespace RationalHitting.Generator
noncomputable section

/-- The list with all parameters fixed by the unary inputs. -/
def list (n s : ℕ) : Output n :=
  output n (Parameters.N n s) (Parameters.exponent n s) (Parameters.H n s)

theorem list_hits (n s : ℕ) (hs : 1 ≤ s) : Hits s (list n s) := by
  apply output_hits hs
  · exact Parameters.N_pos n s
  · exact Parameters.M_eq n s
  · exact Parameters.threshold_lt n s
  · exact Parameters.grid_large n s

theorem list_dimension_bound (n s : ℕ) : (list n s).dimension ≤ 256*(n+s+1)^10 := by
  have hd : CyclotomicRing.degree (Parameters.exponent n s) ≤ Parameters.M n s := by
    unfold CyclotomicRing.degree Parameters.M
    exact Nat.pow_le_pow_right (by omega) (by omega)
  change Parameters.M n s * CyclotomicRing.degree (Parameters.exponent n s) ≤ _
  calc _ ≤ (16*(n+s+1)^5)*(16*(n+s+1)^5) :=
             Nat.mul_le_mul (Parameters.polynomial_M n s) (hd.trans (Parameters.polynomial_M n s))
       _ = _ := by ring

theorem list_length_bound (n s : ℕ) (hn : 1 ≤ n) :
    (list n s).tuples.length ≤ 24577^3*(n+s+1)^51 := by
  calc _ ≤ (Parameters.H n s)^3 := length_output_le ..
       _ ≤ (24577*(n+s+1)^17)^3 := Nat.pow_le_pow_left (Parameters.polynomial_H n s hn) 3
       _ = _ := by rw [mul_pow,← pow_mul]

/-- The algebraic hitting property and the polynomial list-cardinality bound. -/

theorem algebraic_generator : ∃ G : (n s : ℕ) → Output n,
    ∀ n s, 1 ≤ n → 1 ≤ s →
      (G n s).dimension ≤ 256*(n+s+1)^10 ∧
      (G n s).tuples.length ≤ 24577^3*(n+s+1)^51 ∧ Hits s (G n s) := by
  exact ⟨list,fun n s hn hs => ⟨list_dimension_bound n s,list_length_bound n s hn,list_hits n s hs⟩⟩

end
end RationalHitting.Generator

end OAI

end
