import OpenTanuki.Tensor.Transform
import Mathlib.Algebra.MvPolynomial.Monad

/-! Border rank as membership in the secant variety. Let
`DecompositionVariable m n k r` index the coordinates of `r` triples of vectors. The
generic decomposition of length `r` is the tensor of polynomials
`∑ t, X (t, a i) * X (t, b j) * X (t, c o)`. A tensor `T` has border rank at most `r`
when every polynomial in its coordinates that vanishes on the generic decomposition
also vanishes at `T`. Over an algebraically closed field this is the Zariski closure
of the tensors of rank at most `r`. The definition needs no topology, so it applies
over finite fields as well. -/

namespace OpenTanuki

open MvPolynomial

variable {m n k m' n' k' r s : ℕ}

/-- The coordinates of a tensor, as one index. -/
abbrev TensorCoordinate (m n k : ℕ) := Fin m × Fin n × Fin k

/-- The coordinates of the vectors in a decomposition of length `r`. -/
abbrev DecompositionVariable (m n k r : ℕ) := Fin r × (Fin m ⊕ Fin n ⊕ Fin k)

/-- The coordinates of `T`, as a function on one index. -/
def tensorCoordinates {R : Type*} (T : Tensor m n k R) (i : TensorCoordinate m n k) : R :=
  T i.1 i.2.1 i.2.2

/-- The generic decomposition of length `r`. -/
noncomputable def genericDecomposition (F : Type*) [CommRing F] (m n k r : ℕ)
    (i : TensorCoordinate m n k) : MvPolynomial (DecompositionVariable m n k r) F :=
  ∑ t, X (t, .inl i.1) * X (t, .inr (.inl i.2.1)) * X (t, .inr (.inr i.2.2))

/-- `T` has border rank at most `r`: it satisfies every polynomial equation of the
`r`-th secant variety. -/
def BorderRankLE {F : Type*} [Field F] (T : Tensor m n k F) (r : ℕ) : Prop :=
  ∀ f : MvPolynomial (TensorCoordinate m n k) F,
    bind₁ (genericDecomposition F m n k r) f = 0 → MvPolynomial.eval (tensorCoordinates T) f = 0

/-- The values of the vectors of a decomposition, as an assignment of the variables. -/
def Decomposition.assignment {R : Type*} [CommRing R] {T : Tensor m n k R}
    (d : Decomposition T r) : DecompositionVariable m n k r → R
  | (t, .inl i) => d.a t i
  | (t, .inr (.inl j)) => d.b t j
  | (t, .inr (.inr o)) => d.c t o

/-- A decomposition over any field that receives `F` satisfies the equations of the secant
variety. -/
theorem secant_equation_of_decomposition {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    {T : Tensor m n k L} (d : Decomposition T r) {f : MvPolynomial (TensorCoordinate m n k) F}
    (hf : bind₁ (genericDecomposition F m n k r) f = 0) :
    eval₂Hom φ (tensorCoordinates T) f = 0 := by
  have h := congrArg (eval₂Hom φ d.assignment) hf
  rw [eval₂Hom_bind₁, map_zero] at h
  have he : (fun i => eval₂Hom φ d.assignment (genericDecomposition F m n k r i)) =
      tensorCoordinates T := by
    funext i
    simp only [genericDecomposition, map_sum, map_mul, eval₂Hom_X']
    exact (d.coefficients i.1 i.2.1 i.2.2).symm
  rwa [he] at h

theorem borderRankLE_of_decomposition {F : Type*} [Field F] {T : Tensor m n k F}
    (d : Decomposition T r) : BorderRankLE T r :=
  fun _ hf => secant_equation_of_decomposition (RingHom.id F) d hf

/-- A family `Q` over a ring `R` that has a section `ι` and a specialization `s`, with a
decomposition of length `r` after an injective map into a field, has border rank at most `r`
at the specialization. -/
theorem borderRankLE_of_specialization {F R L : Type*} [Field F] [CommRing R] [Field L]
    (ι : F →+* R) (s : R →+* F) (hs : s.comp ι = RingHom.id F)
    (φ : R →+* L) (hφ : Function.Injective φ) (Q : Tensor m n k R)
    (d : Decomposition (fun i j o => φ (Q i j o)) r) :
    BorderRankLE (fun i j o => s (Q i j o)) r := by
  intro f hf
  have hQ : eval₂Hom ι (tensorCoordinates Q) f = 0 := by
    apply hφ
    rw [map_zero, map_eval₂Hom]
    exact secant_equation_of_decomposition (φ.comp ι) d hf
  have h := congrArg s hQ
  rw [map_eval₂Hom, hs, map_zero] at h
  exact h

section BorderRank

variable {F : Type*} [Field F] {T : Tensor m n k F}

/-- The border rank: the least `r` whose secant variety contains `T`. -/
noncomputable def borderRank (T : Tensor m n k F) : ℕ := sInf {t | BorderRankLE T t}

theorem BorderRankLE.mono (h : BorderRankLE T r) (hrs : r ≤ s) : BorderRankLE T s := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hrs
  intro f hf
  apply h
  let v (j : DecompositionVariable m n k (r + e)) : MvPolynomial (DecompositionVariable m n k r) F :=
    Fin.addCases (fun t => X (t, j.2)) (fun _ => 0) j.1
  have he (i : TensorCoordinate m n k) :
      bind₁ v (genericDecomposition F m n k (r + e) i) = genericDecomposition F m n k r i := by
    simp [genericDecomposition, Fin.sum_univ_add, v, bind₁_X_right]
  have hzero := congrArg (bind₁ v) hf
  simpa only [bind₁_bind₁, he, map_zero] using hzero

theorem borderRankLE_tensorRank (T : Tensor m n k F) : BorderRankLE T (tensorRank T) := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  exact borderRankLE_of_decomposition d

theorem borderRank_le_iff : borderRank T ≤ r ↔ BorderRankLE T r := by
  have hne : {t | BorderRankLE T t}.Nonempty := ⟨_, borderRankLE_tensorRank T⟩
  exact ⟨fun hr => (Nat.sInf_mem hne : BorderRankLE T (borderRank T)).mono hr,
    fun hr => Nat.sInf_le hr⟩

theorem borderRankLE_borderRank (T : Tensor m n k F) : BorderRankLE T (borderRank T) :=
  borderRank_le_iff.mp le_rfl

theorem borderRank_le_of_decomposition (d : Decomposition T r) : borderRank T ≤ r :=
  borderRank_le_iff.mpr (borderRankLE_of_decomposition d)

theorem borderRank_le_tensorRank (T : Tensor m n k F) : borderRank T ≤ tensorRank T :=
  borderRank_le_iff.mpr (borderRankLE_tensorRank T)

theorem lt_borderRank_iff : r < borderRank T ↔ ¬ BorderRankLE T r := by
  rw [← not_le, borderRank_le_iff]

/-- A lower bound on the border rank from a polynomial equation of the secant variety that
fails at `T`. -/
theorem lt_borderRank_of_equation (f : MvPolynomial (TensorCoordinate m n k) F)
    (hf : bind₁ (genericDecomposition F m n k r) f = 0)
    (hT : MvPolynomial.eval (tensorCoordinates T) f ≠ 0) : r < borderRank T :=
  lt_borderRank_iff.mpr fun h => hT (h f hf)

end BorderRank

end OpenTanuki
