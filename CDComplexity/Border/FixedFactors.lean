import CDComplexity.Border.Specialize
import CDComplexity.Border.SeriesMap
import CDComplexity.Border.Symmetry

/-!
# Each factor is fixed under conjugation

The involution on the coefficients corresponds to complementing every
digit of a raw word. This permutes the oriented edges, including those
that cross at the root, and preserves the entire skew motion.
-/

set_option autoImplicit false
noncomputable section
open scoped Ring
namespace CDComplexity.Border
open MachineProofs.CayleyDickson

variable {n : ℕ} {A : Type*} [CommRing A] {ι half : A} {σ : A →+* A}

def slotOpp (n : ℕ) : Equiv.Perm (Slot n) :=
  Equiv.prodCongr (Equiv.refl _) (Node.opposite n)

@[simp] theorem slotOpp_apply (m : Fin 3) (p : Node n) : slotOpp n (m,p) = (m,p.opp) := rfl

theorem pole_map (hs : σ ι = -ι) (m : Fin 3) (p : Node n) :
    changeRing σ (pole ι m p) = pole ι m p.opp := by
  induction p with
  | root => simp [Node.opp, pole]
  | down b p ih =>
    have h : σ (offset ι b) = offset ι (!b) := by
      cases b <;> simp [offset, bitSign, hs]
    simp only [Node.opp, pole, map_add, map_mul, changeRing_mon, changeRing_const, h, ih]

theorem poles_symm (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (hs : σ ι = -ι) (n : ℕ) :
    (poles hi htwo n).Symmetry (changeRing σ) (slotOpp n) where
  pole i := pole_map hs i.1 i.2
  amplitude := by rintro ⟨m,p⟩; simp [poles, amplitude]
  nodes := by intro x; simp [poles, point]

theorem rotation_map (hh : σ half = half) (e : Edge n) :
    changeRing σ (rotation half e) = rotation half e.opp := by
  simp only [rotation, map_mul, changeRing_mon, changeRing_const, map_neg, map_pow, hh,
    Edge.opp_tip, Edge.opp_src, Node.depth_opp]

theorem turns_map (hh : σ half = half) (p q : Node n) :
    changeRing σ (turns half p q) = turns half p.opp q.opp := by
  unfold turns
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Edge.opposite n)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have ho (x y : Node n) : x.opp = y.opp ↔ x = y :=
    (Node.opposite n).injective.eq_iff
  simp only [Edge.opposite, Equiv.coe_fn_mk, Edge.opp_src, Edge.opp_dst, ho,
    apply_ite (changeRing σ), rotation_map hh, map_zero]

theorem skew_map (hh : σ half = half) (i j : Slot n) :
    changeRing σ (skew (turns half) i j) =
      skew (turns half) (slotOpp n i) (slotOpp n j) := by
  obtain ⟨m,p⟩ := i
  obtain ⟨l,q⟩ := j
  simp only [skew, map_sub, apply_ite (changeRing σ), turns_map hh, map_zero, slotOpp_apply]
  rfl

theorem paired_map (hh : σ half = half) (i j : Slot n) :
    changeRing σ (paired (seriesC half) i j) =
      paired (seriesC half) (slotOpp n i) (slotOpp n j) := by
  obtain ⟨m,p⟩ := i
  obtain ⟨l,q⟩ := j
  have ho : q = p.opp ↔ q.opp = p :=
    ⟨fun h => by rw [h, Node.opp_opp], fun h => by rw [← h, Node.opp_opp]⟩
  simp only [paired, apply_ite (changeRing σ), map_neg, map_pow, changeRing_const, hh, ho,
    map_zero, slotOpp_apply, Node.opp_opp, Node.depth_opp]

variable (hi : ι^2 = -1) (htwo : IsUnit (2:A))

theorem multiplier_fixed (hs : σ ι = -ι) (k : ℤ) (x : Terms n) :
    changeRing σ (multiplier (poles hi htwo n) (mon A k) x) =
      multiplier (poles hi htwo n) (mon A k) x := by
  have h := (poles_symm hi htwo hs n).weight
  cases x <;> simp only [multiplier, map_mul, map_sub, map_one,
    map_inv_unit _ ((mon_unit _).pow _), map_pow, changeRing_mon, h]

theorem signal_fixed (hs : σ ι = -ι) (hh : σ half = half) (k : ℤ)
    (m : Fin 3) (x : Coordinates A n) (hx : σ ∘ x = x) :
    onValues (changeRing σ) (Samples n)
      (signal (poles hi htwo n) (turns half) (seriesC ι) (seriesC half) m
        (seriesC ∘ x) (mon A k)) =
      signal (poles hi htwo n) (turns half) (seriesC ι) (seriesC half) m
        (seriesC ∘ x) (mon A k) := by
  have h := (poles_symm hi htwo hs n).motion_map (skew_map hh) (paired_map hh)
    (by rw [changeRing_const, hh]) (mon A k) (changeRing_mon _ _)
  unfold signal
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Node.opposite n)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [onValues_smul, h, ← map_g, changeRing_const, conjugate_g σ ι ι hs, hx, map_g]
  rfl

theorem component_fixed (hs : σ ι = -ι) (hh : σ half = half) (k : ℤ)
    (m : Fin 3) (x : Coordinates A n) (hx : σ ∘ x = x) (v : Terms n) :
    changeRing σ (component (poles hi htwo n) (turns half) (seriesC ι) (seriesC half)
        (mon A k) m (seriesC ∘ x) v) =
      component (poles hi htwo n) (turns half) (seriesC ι) (seriesC half)
        (mon A k) m (seriesC ∘ x) v := by
  have hsx : changeRing σ (realPart (seriesC ∘ x)) = realPart (seriesC ∘ x) := by
    change changeRing σ (seriesC (realPart x)) = seriesC (realPart x)
    rw [changeRing_const]
    exact congrArg seriesC (congrFun hx (fun _ => false))
  cases v with
  | none => exact hsx
  | some v =>
    have h := congrFun (signal_fixed hi htwo hs hh k m x hx) v
    simp only [onValues, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Function.comp_apply] at h
    simp only [component, factor, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      mul_one, map_add, hsx, map_mul, changeRing_mon, h]

end CDComplexity.Border
