import CDComplexity.Border.FirstLimit
import CDComplexity.Border.Leading

/-!
# Pole placement and separation (Lemmas 8.5–8.6)

We specialize w = u and t = u^10 at the outset and use the raw tree.
Every raw bit contributes ±ι at its scale. This has the same conjugation
symmetry as the Gray placement and makes the leading coefficients at
every fork identical. Pole shifts use powers 1, 2 and 3 of u. The
largest possible loss from two shifts is six, strictly below ten.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Border

variable {n : ℕ} {A : Type*} [CommRing A]

def offset (ι : A) (b : Bool) := -ι * bitSign A b

@[simp] theorem offset_not (ι : A) (b : Bool) : offset ι (!b) = -offset ι b := by
  rw [offset, offset, bitSign_not, mul_neg]

theorem offset_unit {ι : A} (hi : ι^2 = -1) (b : Bool) : IsUnit (offset ι b) := by
  have hu : IsUnit ι := isUnit_of_mul_isUnit_left (show IsUnit (ι*ι) by rw [← sq, hi]; simp)
  cases b <;> simp [offset, bitSign, hu]

def pole (ι : A) (m : Fin 3) : {n : ℕ} → Node n → LaurentSeries A
  | _, .root => mon A (m.val+1)
  | _, .down b p => seriesC (offset ι b) + mon A 20 * pole ι m p

def amplitude (A : Type*) [CommRing A] (p : Node n) : LaurentSeries A :=
  -mon A (30*(p.depth : ℤ)+10)

def point (A : Type*) [CommRing A] (v : Samples n) : LaurentSeries A :=
  mon A (((Fintype.equivFin (Samples n) v).val : ℤ) + 4)

theorem lead_pole (ι : A) (m : Fin 3) (p : Node n) :
    Lead 0 (pole ι m p) (match p with | .root => 0 | .down b _ => offset ι b) := by
  induction p with
  | root => exact (Lead.mono _).weaker (by omega)
  | down b p ih =>
    rw [pole]
    exact ((Lead.const _).add ((ih.shift 20).weaker (l := 0) (by decide))).congr rfl (add_zero _)

theorem lead_down (ι : A) (m : Fin 3) (b : Bool) (p : Node n) :
    Lead 0 (pole ι m (.down b p)) (offset ι b) := lead_pole ι m _

theorem lead_root (ι : A) (m : Fin 3) :
    Lead 0 (pole ι m (.root : Node (n+1))) 0 := lead_pole ι m _

theorem lead_mon_sub {k l : ℤ} (h : k ≠ l) :
    ∃ a : A, IsUnit a ∧ Lead (min k l) (mon A k - mon A l) a := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [min_eq_left h.le]
    exact ⟨1,isUnit_one, ((Lead.mono k).sub ((Lead.mono l).weaker h)).congr rfl (sub_zero _)⟩
  · rw [min_eq_right h.le]
    exact ⟨-1,isUnit_neg_one, (((Lead.mono k).weaker h).sub (Lead.mono l)).congr rfl
      (zero_sub _)⟩

theorem point_unit (v w : Samples n) (h : v ≠ w) : IsUnit (point A v - point A w) := by
  have hne : (Fintype.equivFin (Samples n) v).val ≠ (Fintype.equivFin (Samples n) w).val :=
    fun e => h ((Fintype.equivFin _).injective (Fin.ext e))
  unfold point
  obtain ⟨a,hu,hl⟩ := lead_mon_sub (A := A)
    (k := ((Fintype.equivFin (Samples n) v).val : ℤ)+4)
    (l := ((Fintype.equivFin (Samples n) w).val : ℤ)+4) (by omega)
  exact hl.unit hu

variable {ι : A}

theorem point_pole_unit (hi : ι^2 = -1) (v : Samples n) (m : Fin 3) (p : Node n) :
    IsUnit (point A v - pole ι m p) := by
  have hv : Lead (((Fintype.equivFin (Samples n) v).val : ℤ)+4) (point A v) 1 := Lead.mono _
  cases p with
  | root =>
    rw [pole]
    exact ((hv.weaker (l := (m.val:ℤ)+1) (by omega)).sub (Lead.mono _)).unit (by simp)
  | down b p =>
    exact ((hv.weaker (l := 0) (by omega)).sub (lead_down ι m b p)).unit
      (by simpa using offset_unit hi b)

/-- A proper split contributes exactly twice the common depth in
t-order. At equal words the shift contributes at most three more
powers of u. The stated enclosure suffices in both cases. -/
theorem separation (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (i j : Fin 3)
    (p q : Node n) (hne : (i,p) ≠ (j,q)) :
    ∃ (k : ℤ) (a : A), 20*(p.common q : ℤ) ≤ k ∧ k ≤ 20*(p.common q : ℤ)+3 ∧
      IsUnit a ∧ Lead k (pole ι i p - pole ι j q) a := by
  induction p with
  | root =>
    cases q with
    | root =>
      have hij : i ≠ j := fun e => hne (by rw [e])
      have hval : i.val ≠ j.val := fun e => hij (Fin.ext e)
      obtain ⟨a,ha,hl⟩ := lead_mon_sub (A := A) (k := (i.val:ℤ)+1) (l := (j.val:ℤ)+1) (by omega)
      rw [Node.common, pole, pole]
      exact ⟨_,a,by omega,by omega,ha,hl⟩
    | down c q =>
      rw [Node.common]
      exact ⟨0,_,by decide,by decide,by simpa using offset_unit hi c,
        (lead_root ι i).sub (lead_down ι j c q)⟩
  | down b p ih =>
    cases q with
    | root =>
      rw [Node.common]
      exact ⟨0,_,by decide,by decide,by simpa using offset_unit hi b,
        (lead_down ι i b p).sub (lead_root ι j)⟩
    | down c q =>
      by_cases e : b = c
      · subst c
        have h : (i,p) ≠ (j,q) := fun he => hne (by
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          rfl)
        obtain ⟨k,a,hk,hk',ha,hl⟩ := ih q h
        rw [Node.common, ite_eq_left rfl, pole, pole, add_sub_add_left_eq_sub, ← mul_sub]
        exact ⟨20+k,a,by omega,by omega,ha,hl.shift 20⟩
      · have h : c = !b := by cases b <;> cases c <;> simp_all
        rw [Node.common, ite_eq_right e]
        refine ⟨0,offset ι b - offset ι c,by decide,by decide,?_,
          (lead_down ι i b p).sub (lead_down ι j c q)⟩
        rw [h, offset_not, sub_neg_eq_add, ← two_mul]
        exact htwo.mul (offset_unit hi _)

def poles (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (n : ℕ) :
    Fractions (Slot n) (LaurentSeries A) where
  a i := pole ι i.1 i.2
  α i := amplitude A i.2
  v x := point A x
  ha := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    obtain ⟨k,a,_,_,hu,hl⟩ := separation hi htwo i j p q h
    exact hl.unit hu
  hα i := (mon_unit _).neg
  hv x y h := point_unit x y h
  hva x i := point_pole_unit hi x i.1 i.2

end CDComplexity.Border
