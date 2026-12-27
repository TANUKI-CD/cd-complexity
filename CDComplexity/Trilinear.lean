import proofs.Arithmetic.BilinearOperations
import OpenTanuki.Tensor.Rank

/-!
# Rank of a trilinear form

We work over arbitrary commutative rings. A length bound is witnessed by
three lists of linear forms. In coordinates this agrees with both the
bilinear algorithms of this repository and Open TANUKI tensor rank.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity

open MachineProofs.Arithmetic OpenTanuki
variable {R X Y Z X' Y' Z' I J K : Type*} [CommRing R]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module R X] [Module R Y] [Module R Z]
  [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup Z']
  [Module R X'] [Module R Y'] [Module R Z']
  {r s : ℕ}

def TriRankLE (f : X → Y → Z → R) (r : ℕ) : Prop :=
  ∃ (a : Fin r → X →ₗ[R] R) (b : Fin r → Y →ₗ[R] R) (c : Fin r → Z →ₗ[R] R),
    ∀ x y z, f x y z = ∑ i, a i x * b i y * c i z

namespace TriRankLE
variable {f g : X → Y → Z → R}

theorem of_sum [Fintype I] (a : I → X →ₗ[R] R) (b : I → Y →ₗ[R] R)
    (c : I → Z →ₗ[R] R) (h : ∀ x y z, f x y z = ∑ i, a i x * b i y * c i z) :
    TriRankLE f (Fintype.card I) := by
  let e := (Fintype.equivFin I).symm
  refine ⟨a ∘ e, b ∘ e, c ∘ e, fun x y z => ?_⟩
  rw [h]
  exact (e.sum_comp (fun i => a i x * b i y * c i z)).symm

theorem zero : TriRankLE (fun (_ : X) (_ : Y) (_ : Z) => (0 : R)) 0 :=
  ⟨0, 0, 0, by simp⟩

theorem pure (a : X →ₗ[R] R) (b : Y →ₗ[R] R) (c : Z →ₗ[R] R) :
    TriRankLE (fun x y z => a x * b y * c z) 1 :=
  ⟨fun _ => a, fun _ => b, fun _ => c, by simp⟩

theorem add (hf : TriRankLE f r) (hg : TriRankLE g s) :
    TriRankLE (fun x y z => f x y z + g x y z) (r+s) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨a',b',c',h'⟩ := hg
  rw [← Fintype.card_fin r, ← Fintype.card_fin s, ← Fintype.card_sum]
  apply of_sum (Sum.elim a a') (Sum.elim b b') (Sum.elim c c')
  intro x y z
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (h x y z) (h' x y z)

theorem mono (hf : TriRankLE f r) (h : r ≤ s) : TriRankLE f s := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  have hzero : TriRankLE (fun (_ : X) (_ : Y) (_ : Z) => (0 : R)) t :=
    ⟨0, 0, 0, by simp⟩
  simpa only [add_zero] using hf.add hzero

theorem scale (hf : TriRankLE f r) (a : R) :
    TriRankLE (fun x y z => a * f x y z) r := by
  obtain ⟨l,m,p,h⟩ := hf
  refine ⟨fun i => a • l i, m, p, fun x y z => ?_⟩
  simp only [h, Finset.mul_sum, LinearMap.smul_apply, smul_eq_mul, mul_assoc]

theorem sub (hf : TriRankLE f r) (hg : TriRankLE g s) :
    TriRankLE (fun x y z => f x y z - g x y z) (r+s) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem rotate (hf : TriRankLE f r) : TriRankLE (fun y z x => f x y z) r := by
  obtain ⟨a,b,c,h⟩ := hf
  refine ⟨b,c,a, fun y z x => ?_⟩
  simp only [h, mul_assoc, mul_comm]

theorem swap (hf : TriRankLE f r) : TriRankLE (fun y x z => f x y z) r := by
  obtain ⟨a,b,c,h⟩ := hf
  refine ⟨b,a,c, fun y x z => ?_⟩
  simp only [h, mul_comm (a _ _) (b _ _)]

theorem comp (hf : TriRankLE f r) (l : X' →ₗ[R] X) (m : Y' →ₗ[R] Y) (p : Z' →ₗ[R] Z) :
    TriRankLE (fun x y z => f (l x) (m y) (p z)) r := by
  obtain ⟨a,b,c,h⟩ := hf
  exact ⟨fun i => (a i).comp l, fun i => (b i).comp m, fun i => (c i).comp p,
    fun x y z => h _ _ _⟩

theorem congr (hf : TriRankLE f r) (h : ∀ x y z, f x y z = g x y z) : TriRankLE g r := by
  rwa [show g = f by funext x y z; exact (h x y z).symm]

theorem sum [Fintype I] {F : I → X → Y → Z → R}
    (h : ∀ i, TriRankLE (F i) r) :
    TriRankLE (fun x y z => ∑ i, F i x y z) (Fintype.card I * r) := by
  unfold TriRankLE at h
  choose a b c h using h
  rw [← Fintype.card_fin r, ← Fintype.card_prod]
  apply of_sum (fun i => a i.1 i.2) (fun i => b i.1 i.2) (fun i => c i.1 i.2)
  intro x y z
  simp only [Fintype.sum_prod_type, h]

end TriRankLE

def row [Fintype I] (a : I → R) : (I → R) →ₗ[R] R where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

theorem row_apply [Fintype I] (a x : I → R) : row a x = ∑ i, a i * x i := rfl

@[simp] theorem row_single [Fintype I] [DecidableEq I] (a : I → R) (i : I) :
    row a (Pi.single i 1) = a i := by simp [row_apply, Pi.single_apply, mul_ite]

/-- Identifying the output with its coordinate dual preserves rank. -/
theorem triRank_iff_bilinear [Fintype K] (f : X → Y → K → R) :
    TriRankLE (fun x y z => row (f x y) z) r ↔ HasBilinearRankAtMost (R := R) f r := by
  classical
  constructor
  · rintro ⟨a,b,c,h⟩
    refine ⟨a,b,fun i k => c i (Pi.single k 1), fun x y => ?_⟩
    funext k
    simpa only [row_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using h x y (Pi.single k 1)
  · rintro ⟨a,b,c,h⟩
    refine ⟨a,b,fun i => row (c i), fun x y z => ?_⟩
    simp only [row_apply, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

def numberedRow {b : ℕ} (a : Vec b R) (u : I ≃ Fin b) : (I → R) →ₗ[R] R where
  toFun x := dot a (x ∘ u.symm)
  map_add' _ _ := dot_add_right _ _ _
  map_smul' _ _ := dot_smul_right _ _ _

/-- A tensor presented in arbitrary finite coordinates, via its evaluation. -/
theorem tensorRank_iff_bilinear {m n k : ℕ} (T : Tensor m n k R)
    (e : I ≃ Fin m) (d : J ≃ Fin n) (p : K ≃ Fin k)
    (f : (I → R) → (J → R) → K → R)
    (hf : ∀ x y o, T.eval x y (p o) = f (x ∘ e) (y ∘ d) o) :
    tensorRank T ≤ r ↔ HasBilinearRankAtMost (R := R) f r := by
  classical
  rw [tensorRank_le_iff]
  constructor
  · rintro ⟨D⟩
    refine ⟨fun i => numberedRow (D.a i) e, fun i => numberedRow (D.b i) d, fun i => D.c i ∘ p, fun x y => ?_⟩
    funext o
    have h := hf (x ∘ e.symm) (y ∘ d.symm) o
    rw [D.eval_eq] at h
    simpa [numberedRow, Finset.sum_apply, Function.comp_def] using h.symm
  · rintro ⟨a,b,c,h⟩
    refine ⟨⟨fun i j => a i (Pi.single j 1 ∘ e), fun i j => b i (Pi.single j 1 ∘ d),
      fun i j => c i (p.symm j), fun i j o => ?_⟩⟩
    have he := hf (Pi.single i 1) (Pi.single j 1) (p.symm o)
    simpa only [Equiv.apply_symm_apply, Tensor.eval_single, h, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using he

/-- Expand an arbitrary linear form using the unit vectors. -/
theorem expand_row [Fintype I] [DecidableEq I] (a : (I → R) →ₗ[R] R) (x : I → R) :
    a x = ∑ i, a (Pi.single i 1) * x i := by
  have hx : x = ∑ i, x i • Pi.single i (1 : R) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [hx]
  simp [map_sum, mul_comm]

/-- Evaluation of structure constants in a choice of bases. -/
theorem eval_coordinates {m n k : ℕ} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (T : Tensor m n k R) (e : I ≃ Fin m) (d : J ≃ Fin n) (p : K ≃ Fin k)
    (f : (I → R) → (J → R) → K → R)
    (l : (J → R) → K → (I → R) →ₗ[R] R) (q : (I → R) → K → (J → R) →ₗ[R] R)
    (hl : ∀ x y o, l y o x = f x y o) (hq : ∀ x y o, q x o y = f x y o)
    (h : ∀ i j o, T (e i) (d j) (p o) = f (Pi.single i 1) (Pi.single j 1) o)
    (x : Vec m R) (y : Vec n R) (o : K) :
    T.eval x y (p o) = f (x ∘ e) (y ∘ d) o := by
  rw [Tensor.eval, ← e.sum_comp, ← hl, expand_row, Finset.sum_congr rfl
    (fun i _ => (d.sum_comp (fun j => T (e i) j (p o) * x (e i) * y j)).symm)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hl, ← hq, expand_row, Finset.sum_mul]
  simp only [Function.comp_apply, h, hq, mul_right_comm]

end CDComplexity
