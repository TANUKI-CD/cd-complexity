module

public import OctonionRank.Algebra

@[expose] public section

namespace OctonionRank

variable {F : Type*} [Field F]

theorem zorn_conjugate_product (x y : Vec 8 F) :
    zornConjugate (zorn x y) = zorn (zornConjugate y) (zornConjugate x) := by
  funext i
  fin_cases i <;> simp [zorn, zornConjugate] <;> ring

theorem zorn_flexible (a b : Vec 8 F) :
    zorn (zorn a b) a = zorn a (zorn b a) := by
  funext i
  fin_cases i <;> simp [zorn] <;> ring

theorem zorn_moufang_left (a x y : Vec 8 F) :
    zorn (zorn (zorn a x) a) y = zorn a (zorn x (zorn a y)) := by
  funext i
  fin_cases i <;> simp [zorn] <;> ring

def zornRight (a : Vec 8 F) : Vec 8 F →ₗ[F] Vec 8 F where
  toFun x := zorn x a
  map_add' x y := zorn_add_left x y a
  map_smul' s x := zorn_smul_left s x a

theorem zornRight_conjugate_mul (a x : Vec 8 F) :
    zorn (zorn x a) (zornConjugate a) = zornNorm a • x := by
  funext i
  fin_cases i <;> simp [zorn, zornConjugate, zornNorm] <;> ring

def zornLeftEquiv (a : Vec 8 F) (ha : zornNorm a ≠ 0) : Vec 8 F ≃ₗ[F] Vec 8 F :=
  LinearEquiv.ofLinearMap (zornLeft a) ((zornNorm a)⁻¹ • zornLeft (zornConjugate a))
    (by
      apply LinearMap.ext
      intro v
      change (zornLeft a) ((zornNorm a)⁻¹ • zorn (zornConjugate a) v) = v
      rw [map_smul]
      change (zornNorm a)⁻¹ • zorn a (zorn (zornConjugate a) v) = v
      rw [zorn_left_conjugate, smul_smul, inv_mul_cancel₀ ha, one_smul])
    (by
      apply LinearMap.ext
      intro v
      change (zornNorm a)⁻¹ • zorn (zornConjugate a) (zorn a v) = v
      rw [zorn_conjugate_left, smul_smul, inv_mul_cancel₀ ha, one_smul])

def zornRightEquiv (a : Vec 8 F) (ha : zornNorm a ≠ 0) : Vec 8 F ≃ₗ[F] Vec 8 F :=
  LinearEquiv.ofLinearMap (zornRight a) ((zornNorm a)⁻¹ • zornRight (zornConjugate a))
    (by
      apply LinearMap.ext
      intro v
      change (zornRight a) ((zornNorm a)⁻¹ • zorn v (zornConjugate a)) = v
      rw [map_smul]
      change (zornNorm a)⁻¹ • zorn (zorn v (zornConjugate a)) a = v
      have h := zornRight_conjugate_mul (zornConjugate a) v
      rw [zornConjugate_involutive, zornNorm_conjugate] at h
      rw [h, smul_smul, inv_mul_cancel₀ ha, one_smul])
    (by
      apply LinearMap.ext
      intro v
      change (zornNorm a)⁻¹ • zorn (zorn v a) (zornConjugate a) = v
      rw [zornRight_conjugate_mul, smul_smul, inv_mul_cancel₀ ha, one_smul])

/-- An autotopy acts on the first input, second input and output by three
invertible linear changes preserving the multiplication law. -/
structure ZornAutotopy (F : Type*) [Field F] where
  first : Vec 8 F ≃ₗ[F] Vec 8 F
  second : Vec 8 F ≃ₗ[F] Vec 8 F
  output : Vec 8 F ≃ₗ[F] Vec 8 F
  law : ∀ x y, zorn (first x) (second y) = output (zorn x y)

def ZornAutotopy.trans (g h : ZornAutotopy F) : ZornAutotopy F where
  first := g.first.trans h.first
  second := g.second.trans h.second
  output := g.output.trans h.output
  law x y := by
    change zorn (h.first (g.first x)) (h.second (g.second y)) =
      h.output (g.output (zorn x y))
    rw [h.law, g.law]

def unitNormScaleEquiv (c : F) (hc : c ≠ 0) : Vec 8 F ≃ₗ[F] Vec 8 F :=
  LinearEquiv.ofLinearMap (c • LinearMap.id) (c⁻¹ • LinearMap.id)
    (by
      apply LinearMap.ext
      intro v
      change c • (c⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul])
    (by
      apply LinearMap.ext
      intro v
      change c⁻¹ • (c • v) = v
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul])

def zornMoufangAutotopy (a : Vec 8 F) (ha : zornNorm a ≠ 0) : ZornAutotopy F where
  first := (zornLeftEquiv a ha).trans (zornRightEquiv a ha)
  second := (zornLeftEquiv a ha).symm
  output := zornLeftEquiv a ha
  law x y := by
    change zorn (zorn (zorn a x) a) ((zornLeftEquiv a ha).symm y) = zorn a (zorn x y)
    rw [zorn_moufang_left]
    have h := (zornLeftEquiv a ha).apply_symm_apply y
    change zorn a ((zornLeftEquiv a ha).symm y) = y at h
    rw [h]

def ZornAutotopy.scale (g : ZornAutotopy F) (c : F) (hc : c ≠ 0) : ZornAutotopy F where
  first := g.first.trans (unitNormScaleEquiv c hc)
  second := g.second
  output := g.output.trans (unitNormScaleEquiv c hc)
  law x y := by
    change zorn (c • g.first x) (g.second y) = c • g.output (zorn x y)
    rw [zorn_smul_left, g.law]

def zornReflection (a x : Vec 8 F) : Vec 8 F :=
  x - (zornPolar a x / zornNorm a) • a

theorem zornNorm_smul (c : F) (x : Vec 8 F) :
    zornNorm (c • x) = c ^ 2 * zornNorm x := by
  simp [zornNorm]
  ring

theorem zornNorm_add (x y : Vec 8 F) :
    zornNorm (x + y) = zornNorm x + zornNorm y + zornPolar x y := by
  have h := zornNorm_polar x y
  rw [sub_sub] at h
  rw [add_comm (zornNorm x + zornNorm y)]
  exact sub_eq_iff_eq_add.mp h

theorem zornPolar_add_left (x y z : Vec 8 F) :
    zornPolar (x + y) z = zornPolar x z + zornPolar y z := by
  exact DFunLike.congr_fun (map_add (zornPolarForm (R := F)) x y) z

theorem zornPolar_add_right (x y z : Vec 8 F) :
    zornPolar x (y + z) = zornPolar x y + zornPolar x z :=
  map_add (zornPolarForm x) y z

theorem zornPolar_smul_left (c : F) (x y : Vec 8 F) :
    zornPolar (c • x) y = c * zornPolar x y := by
  exact DFunLike.congr_fun ((zornPolarForm (R := F)).map_smul c x) y

theorem zornPolar_smul_right (c : F) (x y : Vec 8 F) :
    zornPolar x (c • y) = c * zornPolar x y :=
  (zornPolarForm x).map_smul c y

theorem zornPolar_sub_left (x y z : Vec 8 F) :
    zornPolar (x - y) z = zornPolar x z - zornPolar y z :=
  DFunLike.congr_fun (map_sub (zornPolarForm (R := F)) x y) z

theorem zornPolar_sub_right (x y z : Vec 8 F) :
    zornPolar x (y - z) = zornPolar x y - zornPolar x z :=
  map_sub (zornPolarForm x) y z

theorem zornPolar_self (x : Vec 8 F) : zornPolar x x = 2 * zornNorm x := by
  simp [zornPolar, zornNorm]
  ring

theorem zornReflection_norm (a x : Vec 8 F) (ha : zornNorm a ≠ 0) :
    zornNorm (zornReflection a x) = zornNorm x := by
  rw [zornReflection, sub_eq_add_neg, ← neg_smul, zornNorm_add, zornNorm_smul,
    zornPolar_smul_right, zornPolar_symm x a]
  rw [neg_sq, neg_mul, ← sub_eq_add_neg, add_sub_assoc, sub_eq_zero_of_eq]
  · exact add_zero _
  · rw [pow_two, mul_assoc, div_mul_cancel₀ _ ha]

theorem zornReflection_fixes (a x : Vec 8 F) (h : zornPolar a x = 0) :
    zornReflection a x = x := by simp [zornReflection, h]

theorem zornReflection_map_of_equal_norm {x y : Vec 8 F} (h : zornNorm x = zornNorm y)
    (ha : zornNorm (x - y) ≠ 0) :
    zornReflection (x - y) x = y := by
  have hp : zornPolar (x - y) x = zornNorm (x - y) := by
    rw [sub_eq_add_neg, ← neg_one_smul F y, zornNorm_add, zornNorm_smul,
      zornPolar_add_left, zornPolar_smul_left, zornPolar_smul_right, zornPolar_symm y x,
      zornPolar_self, h]
    ring
  rw [zornReflection, hp, div_self ha, one_smul, sub_sub_cancel]

theorem zornReflection_as_product (a x : Vec 8 F) (ha : zornNorm a ≠ 0) :
    zornReflection a x = -((zornNorm a)⁻¹ • zorn (zorn a (zornConjugate x)) a) := by
  have h := zorn_reverse_polarized_composition a x a
  have hu := zorn_conjugate_left a (zornOne : Vec 8 F)
  rw [zorn_one_right] at hu
  rw [← zorn_flexible, hu, zorn_smul_right, zorn_one_right] at h
  have h' : zorn (zorn a (zornConjugate x)) a =
      zornPolar a x • a - zornNorm a • x := eq_sub_iff_add_eq.mpr h
  rw [zornReflection, h', smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, neg_sub,
    div_eq_mul_inv, mul_comm]

theorem zornConjugate_smul (k : F) (x : Vec 8 F) :
    zornConjugate (k • x) = k • zornConjugate x := by
  funext i
  fin_cases i <;> simp [zornConjugate]

def zornConjugateLinear : Vec 8 F →ₗ[F] Vec 8 F where
  toFun := zornConjugate
  map_add' x y := by
    funext i
    fin_cases i <;> simp [zornConjugate, add_comm]
  map_smul' := zornConjugate_smul

def zornNormalizedMoufang (a : Vec 8 F) (ha : zornNorm a ≠ 0) : ZornAutotopy F :=
  (zornMoufangAutotopy a ha).scale (-(zornNorm a)⁻¹) (neg_ne_zero.mpr (inv_ne_zero ha))

theorem zornReflection_first (a x : Vec 8 F) (ha : zornNorm a ≠ 0) :
    zornReflection a x = (zornNormalizedMoufang a ha).first (zornConjugate x) := by
  rw [zornReflection_as_product a x ha]
  exact (neg_smul _ _).symm

/-- A product of two norm reflections is the first component of an autotopy. -/
theorem zornReflection_pair (a b : Vec 8 F) (ha : zornNorm a ≠ 0) (hb : zornNorm b ≠ 0) :
    ∃ g : ZornAutotopy F, ∀ x, g.first x = zornReflection a (zornReflection b x) := by
  have hbar : zornNorm (zornConjugate b) ≠ 0 := by rwa [zornNorm_conjugate]
  refine ⟨(zornNormalizedMoufang (zornConjugate b) hbar).trans (zornNormalizedMoufang a ha), ?_⟩
  intro x
  rw [zornReflection_first a _ ha, zornReflection_first b _ hb]
  change (zornNormalizedMoufang a ha).first
      ((zornNormalizedMoufang (zornConjugate b) hbar).first x) =
    (zornNormalizedMoufang a ha).first
      (zornConjugate ((zornNormalizedMoufang b hb).first (zornConjugate x)))
  apply congrArg (zornNormalizedMoufang a ha).first
  change (-(zornNorm (zornConjugate b))⁻¹) • zorn (zorn (zornConjugate b) x) (zornConjugate b) =
    zornConjugate ((-(zornNorm b)⁻¹) • zorn (zorn b (zornConjugate x)) b)
  rw [zornNorm_conjugate, zornConjugate_smul, zorn_conjugate_product, zorn_conjugate_product,
    zornConjugate_involutive, zorn_flexible]

end OctonionRank
