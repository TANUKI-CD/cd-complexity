module

public import OctonionRank.Zorn
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace OctonionRank

variable {R : Type*} [CommRing R]

def zornConjugate (x : Vec 8 R) : Vec 8 R :=
  ![x 7, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, x 0]

def zornPolar (x y : Vec 8 R) : R :=
  x 0 * y 7 + x 7 * y 0 -
    (x 1 * y 4 + x 2 * y 5 + x 3 * y 6 + x 4 * y 1 + x 5 * y 2 + x 6 * y 3)

@[simp] theorem zorn_zero_right (x : Vec 8 R) : zorn x 0 = 0 := by
  funext o
  fin_cases o <;> simp [zorn]

theorem zornNorm_polar (x y : Vec 8 R) :
    zornNorm (x + y) - zornNorm x - zornNorm y = zornPolar x y := by
  simp [zornNorm, zornPolar]; ring

/-- Composition holds as an identity of operators on arbitrary inputs. -/
theorem zorn_conjugate_left (x y : Vec 8 R) :
    zorn (zornConjugate x) (zorn x y) = zornNorm x • y := by
  funext o
  fin_cases o <;> simp [zorn, zornConjugate, zornNorm] <;> ring

theorem zorn_left_conjugate (x y : Vec 8 R) :
    zorn x (zorn (zornConjugate x) y) = zornNorm x • y := by
  funext o
  fin_cases o <;> simp [zorn, zornConjugate, zornNorm] <;> ring

theorem zorn_polarized_composition (x y z : Vec 8 R) :
    zorn (zornConjugate x) (zorn y z) + zorn (zornConjugate y) (zorn x z) =
      zornPolar x y • z := by
  funext o
  fin_cases o <;> simp [zorn, zornConjugate, zornPolar] <;> ring

theorem zorn_polar_adjoint (x y z : Vec 8 R) :
    zornPolar (zorn x y) z = zornPolar y (zorn (zornConjugate x) z) := by
  simp [zorn, zornConjugate, zornPolar]; ring

theorem zorn_reverse_polarized_composition (x y z : Vec 8 R) :
    zorn x (zorn (zornConjugate y) z) + zorn y (zorn (zornConjugate x) z) =
      zornPolar x y • z := by
  funext o
  fin_cases o <;> simp [zorn, zornConjugate, zornPolar] <;> ring

/-- Composition for the actual coordinate norm. -/
theorem zornNorm_mul (x y : Vec 8 R) :
    zornNorm (zorn x y) = zornNorm x * zornNorm y := by
  simp [zornNorm, zorn]
  ring

theorem zornNorm_conjugate (x : Vec 8 R) :
    zornNorm (zornConjugate x) = zornNorm x := by
  simp [zornConjugate, zornNorm]
  ring

theorem zornPolar_symm (x y : Vec 8 R) : zornPolar x y = zornPolar y x := by
  simp [zornPolar]
  ring

def zornLeft (x : Vec 8 R) : Vec 8 R →ₗ[R] Vec 8 R where
  toFun := zorn x
  map_add' := zorn_add_right x
  map_smul' := fun s y => zorn_smul_right s x y

def zornPolarForm : LinearMap.BilinForm R (Vec 8 R) :=
  LinearMap.mk₂ R zornPolar
    (fun x y z => by simp [zornPolar]; ring)
    (fun s x y => by simp [zornPolar]; ring)
    (fun x y z => by simp [zornPolar]; ring)
    (fun s x y => by simp [zornPolar]; ring)

@[simp] theorem zornPolarForm_apply (x y : Vec 8 R) :
    zornPolarForm x y = zornPolar x y := rfl

theorem zornPolarForm_nondegenerate : (zornPolarForm (R := R)).Nondegenerate := by
  have left : ∀ x : Vec 8 R, (∀ y : Vec 8 R, zornPolar x y = 0) → x = 0 := by
    intro x h
    have h0 := h (Pi.single 7 1)
    have h1 := h (Pi.single 4 1)
    have h2 := h (Pi.single 5 1)
    have h3 := h (Pi.single 6 1)
    have h4 := h (Pi.single 1 1)
    have h5 := h (Pi.single 2 1)
    have h6 := h (Pi.single 3 1)
    have h7 := h (Pi.single 0 1)
    simp [zornPolar] at h0 h1 h2 h3 h4 h5 h6 h7
    funext i
    fin_cases i <;> assumption
  refine ⟨left, ?_⟩
  intro y hy
  apply left y
  intro x
  rw [zornPolar_symm]
  exact hy x

section Field

variable {K : Type*} [Field K]

def TotallySingular (W : Submodule K (Vec 8 K)) : Prop :=
  ∀ x ∈ W, zornNorm x = 0

theorem totallySingular_finrank_le_four {W : Submodule K (Vec 8 K)}
    (hW : TotallySingular W) : Module.finrank K W ≤ 4 := by
  have hin : W ≤ (zornPolarForm (R := K)).orthogonal W := by
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    have h := zornNorm_polar x y
    rw [hW (x + y) (W.add_mem hx hy), hW x hx, hW y hy] at h
    simpa [zornPolar_symm] using h.symm
  have hle := Submodule.finrank_mono hin
  rw [LinearMap.BilinForm.finrank_orthogonal zornPolarForm_nondegenerate,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  omega

theorem exists_polar_eq_one {x : Vec 8 K} (hx : x ≠ 0) :
    ∃ w : Vec 8 K, zornPolar x w = 1 := by
  by_contra! h
  obtain ⟨w, hw⟩ : ∃ w : Vec 8 K, zornPolar x w ≠ 0 := by
    by_contra! hall
    exact hx (zornPolarForm_nondegenerate.1 x hall)
  let B := zornPolarForm (R := K)
  refine h ((zornPolar x w)⁻¹ • w) ?_
  change B x ((zornPolar x w)⁻¹ • w) = 1
  rw [(B x).map_smul]
  exact inv_mul_cancel₀ hw

theorem zornLeft_ker_eq_range_conjugate {x : Vec 8 K}
    (hx : x ≠ 0) (hn : zornNorm x = 0) :
    LinearMap.ker (zornLeft x) = LinearMap.range (zornLeft (zornConjugate x)) := by
  obtain ⟨w, hw⟩ := exists_polar_eq_one hx
  ext u
  constructor
  · intro hu
    change zorn x u = 0 at hu
    refine ⟨zorn w u, ?_⟩
    have h := zorn_polarized_composition x w u
    rw [hu, zorn_zero_right, add_zero, hw, one_smul] at h
    exact h
  · rintro ⟨v, rfl⟩
    change zorn x (zorn (zornConjugate x) v) = 0
    rw [zorn_left_conjugate, hn, zero_smul]

theorem zornConjugate_involutive (x : Vec 8 K) :
    zornConjugate (zornConjugate x) = x := by
  funext i
  fin_cases i <;> simp [zornConjugate]

theorem zornLeft_four_at_null {x : Vec 8 K} (hx : x ≠ 0) (hn : zornNorm x = 0) :
    Module.finrank K (LinearMap.range (zornLeft x)) = 4 := by
  have hcx : zornConjugate x ≠ 0 := by
    intro h
    apply hx
    have hz : zornConjugate (0 : Vec 8 K) = 0 := by
      funext i
      fin_cases i <;> simp [zornConjugate]
    exact (zornConjugate_involutive x).symm.trans
      ((congrArg zornConjugate h).trans hz)
  have hcn := zornNorm_conjugate x
  rw [hn] at hcn
  have h1 := zornLeft_ker_eq_range_conjugate hx hn
  have h2 := zornLeft_ker_eq_range_conjugate hcx hcn
  rw [zornConjugate_involutive] at h2
  have htotal (v : Vec 8 K) (hv : zornNorm v = 0) :
      TotallySingular (LinearMap.range (zornLeft v)) := by
    rintro _ ⟨w, rfl⟩
    change zornNorm (zorn v w) = 0
    rw [zornNorm_mul, hv, zero_mul]
  have hu := totallySingular_finrank_le_four (htotal x hn)
  have huv := totallySingular_finrank_le_four (htotal (zornConjugate x) hcn)
  have hdim := LinearMap.finrank_range_add_finrank_ker (zornLeft x)
  rw [h1, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega

end Field

end OctonionRank
