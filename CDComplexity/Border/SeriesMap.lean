import CDComplexity.Border.Leading
import CDComplexity.Descent

/-!
# Coefficient maps on Laurent series and quadratic descent

Conjugation acts coefficient by coefficient. When 2 is invertible,
each fixed series descends individually. This preserves the number
of summands in the construction for multiplication.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Border
open MachineProofs.LoopAlgebras
variable {R S : Type*} [CommRing R] [CommRing S]

def changeRing (φ : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun f := HahnSeries.map f φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero φ.toZeroHom
  map_add' _ _ := HahnSeries.map_add φ.toAddMonoidHom

@[simp] theorem changeRing_coeff (φ : R →+* S) (f : LaurentSeries R) (j : ℤ) :
    (changeRing φ f).coeff j = φ (f.coeff j) := rfl

@[simp] theorem changeRing_mon (φ : R →+* S) (j : ℤ) :
    changeRing φ (mon R j) = mon S j := by
  change (HahnSeries.single j 1 : LaurentSeries R).map φ.toZeroHom = _
  rw [HahnSeries.map_single]
  change HahnSeries.single j (φ 1) = _
  rw [map_one]
  rfl

@[simp] theorem changeRing_const (φ : R →+* S) (a : R) :
    changeRing φ (seriesC a) = seriesC (φ a) :=
  HahnSeries.map_single φ.toZeroHom

theorem lead_zero_iff (f : LaurentSeries R) (a : R) :
    Lead 0 f a ↔ f.coeff 0 = a ∧ ∀ j : ℤ, j < 0 → f.coeff j = 0 := by
  constructor
  · intro h
    obtain ⟨p,rfl,rfl⟩ := h.to_powerSeries
    change ((p : LaurentSeries R).coeff 0 = _ ∧ ∀ j : ℤ, j < 0 → (p : LaurentSeries R).coeff j = 0)
    constructor
    · rw [PowerSeries.coeff_coe]; simp
    · intro j hj
      rw [PowerSeries.coeff_coe, ite_eq_left hj]
  · rintro ⟨h0,h⟩
    let p := PowerSeries.mk (fun i => f.coeff (i:ℤ))
    refine ⟨p,h0,?_⟩
    rw [mon_zero, one_mul]
    change f = (p : LaurentSeries R)
    ext j
    rw [PowerSeries.coeff_coe]
    split
    · next hj => exact h j hj
    · next hj =>
        simp only [p, PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hj)]

theorem Lead.map {f : LaurentSeries R} {a : R} (h : Lead 0 f a) (φ : R →+* S) :
    Lead 0 (changeRing φ f) (φ a) := by
  rw [lead_zero_iff] at h ⊢
  exact ⟨congrArg φ h.1,fun j hj => by simp [h.2 j hj]⟩

theorem Lead.reflect (φ : R →+* S) (hφ : Function.Injective φ) {f : LaurentSeries R} {a : R}
    (h : Lead 0 (changeRing φ f) (φ a)) : Lead 0 f a := by
  rw [lead_zero_iff] at h ⊢
  exact ⟨hφ h.1,fun j hj => hφ (by simpa using h.2 j hj)⟩

def bar (R : Type*) [CommRing R] : Quad R →+* Quad R where
  toFun := star
  map_one' := star_one _
  map_mul' _ _ := star_mul' _ _
  map_zero' := star_zero _
  map_add' _ _ := star_add _ _

@[simp] theorem bar_base (a : R) : bar R (algebraMap R (Quad R) a) = algebraMap R (Quad R) a := by
  change star _ = _
  ext <;> simp

@[simp] theorem bar_root : bar R loopCoefficientRoot = -loopCoefficientRoot := by
  change star _ = _
  ext <;> simp [loopCoefficientRoot, QuadraticAlgebra.omega]

theorem base_inj (R : Type*) [CommRing R] : Function.Injective (algebraMap R (Quad R)) :=
  Function.LeftInverse.injective (show Function.LeftInverse loopCoefficientReal
    (algebraMap R (Quad R)) from real_incl)

def realSeries (f : LaurentSeries (Quad R)) : LaurentSeries R :=
  HahnSeries.map f loopCoefficientReal

def imSeries (f : LaurentSeries (Quad R)) : LaurentSeries R :=
  HahnSeries.map f loopCoefficientImaginary

theorem descend_fixed (htwo : IsUnit (2:R)) {f : LaurentSeries (Quad R)}
    (hf : changeRing (bar R) f = f) :
    changeRing (algebraMap R (Quad R)) (realSeries f) = f := by
  ext j
  · rfl
  · have h := congrArg (fun g : LaurentSeries (Quad R) => (g.coeff j).im) hf
    change -(f.coeff j).im = (f.coeff j).im at h
    change 0 = (f.coeff j).im
    apply htwo.mul_left_cancel
    rw [mul_zero, two_mul]
    exact (eq_neg_iff_add_eq_zero.mp h.symm).symm

theorem Lead.real {f : LaurentSeries (Quad R)} {a : Quad R}
    (h : Lead 0 f a) : Lead 0 (realSeries f) a.re := by
  rw [lead_zero_iff] at h ⊢
  constructor
  · exact congrArg (fun z : Quad R => z.re) h.1
  · intro j hj
    change (f.coeff j).re = 0
    rw [h.2 j hj]
    rfl

end CDComplexity.Border
