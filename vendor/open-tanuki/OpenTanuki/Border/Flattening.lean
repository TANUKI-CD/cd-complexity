import OpenTanuki.Border.Basic
import OpenTanuki.Tensor.Koszul
import Mathlib.Algebra.Ring.ULift

/-! Flattening lower bounds for border rank. A natural flattening is defined over every
commutative ring, commutes with ring homomorphisms, and is a flattening method with
constant `s` over every field. Its `q × q` minors are then polynomial equations of the
secant variety whenever `s * r < q`. So a nonzero `q × q` minor of the flattening of `T`
gives `q ≤ s * borderRank T`. The three ordinary flattenings and the Koszul flattenings of
each mode are natural. An integer minor gives the same bound over fields where its value is
nonzero. A scaled integer right inverse gives the bound over all fields where the scale is
nonzero using a single matrix multiplication identity. -/

universe u

namespace OpenTanuki

open MvPolynomial Matrix

variable {m n k : ℕ}

/-- A flattening defined over every commutative ring and compatible with ring homomorphisms,
which is a flattening method with constant `s` over every field. -/
structure NaturalFlattening (m n k : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (s : ℕ) where
  toFun : ∀ {R : Type u} [CommRing R], Tensor m n k R → Matrix ι κ R
  map_ringHom : ∀ {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (T : Tensor m n k R),
    toFun (fun i j o => f (T i j o)) = (toFun T).map f
  method : ∀ (F : Type u) [Field F], FlatteningMethod (toFun (R := F)) s

/-- The tensor whose coordinates are independent variables. -/
noncomputable def genericTensor (F : Type*) [CommRing F] (m n k : ℕ) :
    Tensor m n k (MvPolynomial (TensorCoordinate m n k) F) :=
  fun i j o => X (i, j, o)

/-- The generic decomposition of length `r`, as a decomposition over the field of rational
functions in the decomposition variables. -/
noncomputable def genericDecompositionOverFractions (F : Type*) [Field F] (m n k r : ℕ) :
    Decomposition (fun i j o => algebraMap (MvPolynomial (DecompositionVariable m n k r) F)
      (FractionRing (MvPolynomial (DecompositionVariable m n k r) F))
      (genericDecomposition F m n k r (i, j, o))) r where
  a t i := algebraMap (MvPolynomial (DecompositionVariable m n k r) F) _ (X (t, .inl i))
  b t j := algebraMap (MvPolynomial (DecompositionVariable m n k r) F) _ (X (t, .inr (.inl j)))
  c t o := algebraMap (MvPolynomial (DecompositionVariable m n k r) F) _ (X (t, .inr (.inr o)))
  coefficients i j o := by simp [genericDecomposition, map_sum, map_mul]

namespace NaturalFlattening

variable {ι κ : Type} [Fintype ι] [Fintype κ] {s q : ℕ}

/-- Taking a minor of a natural flattening commutes with a change of coefficient ring. -/
theorem det_submatrix_map (Φ : NaturalFlattening.{u} m n k ι κ s)
    {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (T : Tensor m n k R)
    (rows : Fin q → ι) (cols : Fin q → κ) :
    ((Φ.toFun (fun i j o => f (T i j o))).submatrix rows cols).det =
      f ((Φ.toFun T).submatrix rows cols).det := by
  rw [Φ.map_ringHom, Matrix.submatrix_map]
  exact (f.map_det _).symm

/-- A nonzero `q × q` minor of a natural flattening of `T` gives `q ≤ s * borderRank T`. -/
theorem le_borderRank_of_det_ne_zero (Φ : NaturalFlattening.{u} m n k ι κ s) {F : Type u}
    [Field F] (T : Tensor m n k F) (rows : Fin q → ι) (cols : Fin q → κ)
    (hdet : ((Φ.toFun T).submatrix rows cols).det ≠ 0) : q ≤ s * borderRank T := by
  by_contra hlt
  rw [not_le] at hlt
  let r := borderRank T
  let Q := MvPolynomial (DecompositionVariable m n k r) F
  let L := FractionRing Q
  let f := ((Φ.toFun (genericTensor F m n k)).submatrix rows cols).det
  have hval : MvPolynomial.eval (tensorCoordinates T) f = ((Φ.toFun T).submatrix rows cols).det := by
    simp only [f, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, ← Φ.map_ringHom]
    congr 3
    funext i j o
    simp [genericTensor, tensorCoordinates]
  have hgen : algebraMap Q L (bind₁ (genericDecomposition F m n k r) f) =
      ((Φ.toFun (fun i j o => algebraMap Q L (genericDecomposition F m n k r (i, j, o)))).submatrix
        rows cols).det := by
    let ψ : MvPolynomial (TensorCoordinate m n k) F →+* L :=
      (algebraMap Q L).comp (bind₁ (genericDecomposition F m n k r)).toRingHom
    change ψ f = _
    simp only [f, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, ← Φ.map_ringHom]
    congr 3
    funext i j o
    simp [ψ, genericTensor, bind₁_X_right]
  have hzero : bind₁ (genericDecomposition F m n k r) f = 0 := by
    apply IsFractionRing.injective Q L
    rw [map_zero, hgen]
    by_contra hne
    have h₁ := le_rank_of_det_submatrix_ne_zero _ rows cols hne
    have h₂ := (Φ.method L).rank_le_of_decomposition (genericDecompositionOverFractions F m n k r)
    exact absurd (h₁.trans h₂) (not_le.mpr hlt)
  exact hdet (hval ▸ borderRankLE_borderRank T f hzero)

/-- A right inverse of a `q × q` submatrix of a natural flattening gives `q ≤ s * borderRank T`. -/
theorem le_borderRank_of_mul_eq_one (Φ : NaturalFlattening.{u} m n k ι κ s) {F : Type u}
    [Field F] (T : Tensor m n k F) (rows : Fin q → ι) (cols : Fin q → κ)
    (B : Matrix (Fin q) (Fin q) F) (h : (Φ.toFun T).submatrix rows cols * B = 1) :
    q ≤ s * borderRank T :=
  Φ.le_borderRank_of_det_ne_zero T rows cols (Matrix.det_ne_zero_of_right_inverse h)

/-- The matrix of a natural flattening over the integers. -/
def intMatrix (Φ : NaturalFlattening.{u} m n k ι κ s) (T : Tensor m n k ℤ) : Matrix ι κ ℤ :=
  (Φ.toFun (fun i j o => ULift.up (T i j o) : Tensor m n k (ULift.{u} ℤ))).map ULift.down

/-- Casting the integer matrix gives the flattening of the tensor with cast coefficients. -/
theorem cast_intMatrix (Φ : NaturalFlattening.{u} m n k ι κ s) (T : Tensor m n k ℤ)
    {R : Type u} [CommRing R] : (Φ.intMatrix T).map (Int.castRingHom R) =
      Φ.toFun (fun i j o => (T i j o : R)) := by
  let f : ULift.{u} ℤ →+* R := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  exact (Φ.map_ringHom f (fun i j o => ULift.up (T i j o))).symm

/-- In `Type`, the integer matrix agrees with the flattening applied directly over `ℤ`. -/
theorem intMatrix_eq (Φ : NaturalFlattening.{0} m n k ι κ s) (T : Tensor m n k ℤ) :
    Φ.intMatrix T = Φ.toFun T :=
  Φ.cast_intMatrix (R := ℤ) T

/-- A scaled integer right inverse bounds border rank over every field where the scale is nonzero. -/
theorem le_borderRank_of_int_mul_eq_smul_one (Φ : NaturalFlattening.{u} m n k ι κ s)
    {F : Type u} [Field F] (T : Tensor m n k ℤ) (rows : Fin q → ι) (cols : Fin q → κ)
    (B : Matrix (Fin q) (Fin q) ℤ) {d : ℤ}
    (h : (Φ.intMatrix T).submatrix rows cols * B = d • 1) (hd : (d : F) ≠ 0) :
    q ≤ s * borderRank (fun i j o => (T i j o : F)) := by
  apply Φ.le_borderRank_of_mul_eq_one _ rows cols ((d : F)⁻¹ • B.map (Int.castRingHom F))
  rw [← Φ.cast_intMatrix, Matrix.submatrix_map]
  exact map_mul_inv_smul_eq_one (Int.castRingHom F) _ B h hd

/-- A scaled integer right inverse also bounds tensor rank in those fields. -/
theorem le_tensorRank_of_int_mul_eq_smul_one (Φ : NaturalFlattening.{u} m n k ι κ s)
    {F : Type u} [Field F] (T : Tensor m n k ℤ) (rows : Fin q → ι) (cols : Fin q → κ)
    (B : Matrix (Fin q) (Fin q) ℤ) {d : ℤ}
    (h : (Φ.intMatrix T).submatrix rows cols * B = d • 1) (hd : (d : F) ≠ 0) :
    q ≤ s * tensorRank (fun i j o => (T i j o : F)) :=
  (Φ.le_borderRank_of_int_mul_eq_smul_one T rows cols B h hd).trans
    (Nat.mul_le_mul_left s (borderRank_le_tensorRank _))

/-- The selected minor of the flattening of an integer tensor, computed over the integers. -/
noncomputable def intMinor (Φ : NaturalFlattening.{u} m n k ι κ s) (T : Tensor m n k ℤ)
    (rows : Fin q → ι) (cols : Fin q → κ) : ℤ :=
  let lifted : Tensor m n k (ULift.{u} ℤ) := fun i j o => ULift.up (T i j o)
  ((Φ.toFun lifted).submatrix rows cols).det.down

/-- Casting the integer minor gives the same minor of the tensor with cast coefficients. -/
theorem cast_intMinor (Φ : NaturalFlattening.{u} m n k ι κ s) (T : Tensor m n k ℤ)
    (rows : Fin q → ι) (cols : Fin q → κ) {R : Type u} [CommRing R] :
    (Φ.intMinor T rows cols : R) = ((Φ.toFun (fun i j o => (T i j o : R))).submatrix rows cols).det := by
  let f : ULift.{u} ℤ →+* R := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  exact (Φ.det_submatrix_map f (fun i j o => ULift.up (T i j o)) rows cols).symm

/-- The integer minor of a natural flattening in `Type` is its determinant over `ℤ`. -/
theorem intMinor_eq_det (Φ : NaturalFlattening.{0} m n k ι κ s) (T : Tensor m n k ℤ)
    (rows : Fin q → ι) (cols : Fin q → κ) :
    Φ.intMinor T rows cols = ((Φ.toFun T).submatrix rows cols).det :=
  Φ.cast_intMinor (R := ℤ) T rows cols

/-- A single integer minor bounds border rank over every field in which its value is nonzero. -/
theorem le_borderRank_of_int_minor (Φ : NaturalFlattening.{u} m n k ι κ s) {F : Type u} [Field F]
    (T : Tensor m n k ℤ) (rows : Fin q → ι) (cols : Fin q → κ) {d : ℤ}
    (hdet : Φ.intMinor T rows cols = d) (hd : (d : F) ≠ 0) :
    q ≤ s * borderRank (fun i j o => (T i j o : F)) := by
  apply Φ.le_borderRank_of_det_ne_zero _ rows cols
  rwa [← Φ.cast_intMinor, hdet]

/-- A single integer minor bounds tensor rank over every field in which its value is nonzero. -/
theorem le_tensorRank_of_int_minor (Φ : NaturalFlattening.{u} m n k ι κ s) {F : Type u} [Field F]
    (T : Tensor m n k ℤ) (rows : Fin q → ι) (cols : Fin q → κ) {d : ℤ}
    (hdet : Φ.intMinor T rows cols = d) (hd : (d : F) ≠ 0) :
    q ≤ s * tensorRank (fun i j o => (T i j o : F)) :=
  (Φ.le_borderRank_of_int_minor T rows cols hdet hd).trans
    (Nat.mul_le_mul_left s (borderRank_le_tensorRank _))

/-- Compose a natural flattening with the cyclic permutation of the modes. -/
def compCycle (Φ : NaturalFlattening.{u} n k m ι κ s) : NaturalFlattening.{u} m n k ι κ s where
  toFun T := Φ.toFun T.cycle
  map_ringHom f T := Φ.map_ringHom f T.cycle
  method F _ := (Φ.method F).comp_cycle

/-- The first flattening. -/
def flatFirst : NaturalFlattening.{u} m n k (Fin m) (Fin n × Fin k) 1 where
  toFun T := T.flatFirst
  map_ringHom _ _ := rfl
  method _ _ := flatFirst_method

/-- The second flattening. -/
def flatSecond : NaturalFlattening.{u} m n k (Fin n) (Fin k × Fin m) 1 := flatFirst.compCycle

/-- The third flattening. -/
def flatThird : NaturalFlattening.{u} m n k (Fin k) (Fin m × Fin n) 1 :=
  flatFirst.compCycle.compCycle

/-- The Koszul flattening of the first mode. -/
def koszulFirst : NaturalFlattening.{u} m n k (Fin m × Fin n) ((Fin m × Fin m) × Fin k) (m - 1) where
  toFun T := T.koszulFirst
  map_ringHom f T := by
    funext ij col
    simp only [Tensor.koszulFirst, Matrix.map_apply]
    split_ifs <;> simp
  method _ _ := koszulFirst_method

/-- The Koszul flattening of the second mode. -/
def koszulSecond : NaturalFlattening.{u} m n k (Fin n × Fin k) ((Fin n × Fin n) × Fin m) (n - 1) :=
  koszulFirst.compCycle

/-- The Koszul flattening of the third mode. -/
def koszulThird : NaturalFlattening.{u} m n k (Fin k × Fin m) ((Fin k × Fin k) × Fin n) (k - 1) :=
  koszulFirst.compCycle.compCycle

end NaturalFlattening

end OpenTanuki
