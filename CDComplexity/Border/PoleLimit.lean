import CDComplexity.Border.Poles

/-!
# The coefficient selected by a pole difference

For an edge e every coefficient vanishes except at its tip. The
integer orders in the other cases follow from Edge.order_gap and
the separation of the poles. This is Lemma 8.6 with w = u, t = u^10.
-/

set_option autoImplicit false
noncomputable section
open scoped Ring
namespace CDComplexity.Border

variable {n : ℕ} {A : Type*} [CommRing A] {ι half : A}

theorem lead_tip (ι : A) (m j : Fin 3) (e : Edge n) :
    Lead (20 * (e.tip.depth:ℤ)) (pole ι m e.src - pole ι j e.tip) (offset ι e.digit) ∧
    Lead (20 * (e.tip.depth:ℤ)) (pole ι m e.dst - pole ι j e.tip) (-offset ι e.digit) := by
  induction e with
  | fork b p =>
    simpa only [Edge.src, Edge.dst, Edge.tip, Node.depth, Nat.cast_zero, mul_zero, Edge.digit,
      sub_zero, offset_not] using And.intro
      ((lead_down ι m b p).sub (lead_root ι j))
      ((lead_down ι m (!b) p.opp).sub (lead_root ι j))
  | inside b e ih =>
    simp only [Edge.src, Edge.dst, Edge.tip, Node.depth, Edge.digit, pole,
      add_sub_add_left_eq_sub, ← mul_sub]
    exact ⟨(ih.1.shift 20).congr (by omega) rfl, (ih.2.shift 20).congr (by omega) rfl⟩

theorem offset_inv (hi : ι^2 = -1) (b : Bool) : (offset ι b)⁻¹ʳ = ι * bitSign A b := by
  apply (offset_unit hi b).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ (offset_unit hi _), offset, mul_mul_mul_comm, bitSign_sq,
    mul_one, neg_mul, ← sq, hi, neg_neg]

def rotation (half : A) (e : Edge n) : LaurentSeries A :=
  mon A (-(10*(e.tip.depth:ℤ)+10)) * seriesC (-(half^(e.src.depth+1)))

theorem rotation_lead (half : A) (e : Edge n) :
    Lead (-(10*(e.tip.depth:ℤ)+10)) (rotation half e) (-(half^(e.src.depth+1))) :=
  ((Lead.mono _).mul_const _).congr rfl (one_mul _)

theorem amplitude_lead (p : Node n) :
    Lead (30*(p.depth:ℤ)+10) (amplitude A p) (-1) := (Lead.mono _).neg

def edgeCoeff (ι half : A) (i j k : Fin 3) (e : Edge n) (q : Node n) :=
  rotation half e * amplitude A q *
    ((pole ι j e.dst - pole ι k q)⁻¹ʳ - (pole ι i e.src - pole ι k q)⁻¹ʳ)

def selected (ι half : A) (e : Edge n) := -ι * half^e.src.depth * bitSign A e.digit

theorem edgeCoeff_tip (hi : ι^2 = -1) (hh : half*2 = 1)
    (i j k : Fin 3) (e : Edge n) :
    Lead 0 (edgeCoeff ι half i j k e e.tip) (selected ι half e) := by
  have hu := offset_unit hi e.digit
  have hl := ((lead_tip ι j k e).2.inv hu.neg).sub ((lead_tip ι i k e).1.inv hu)
  refine (((rotation_lead half e).mul (amplitude_lead e.tip)).mul hl).congr (by omega) ?_
  rw [inv_neg_unit hu, offset_inv hi, selected, pow_succ]
  linear_combination -ι * half^e.src.depth * bitSign A e.digit * hh

theorem edgeCoeff_other (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (half : A)
    {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k)
    (e : Edge n) (q : Node n) (hq : q ≠ e.tip) :
    Lead 0 (edgeCoeff ι half i j k e q) 0 := by
  have h₁ : (i,e.src) ≠ (k,q) := fun h => hik (congrArg Prod.fst h)
  have h₂ : (j,e.dst) ≠ (k,q) := fun h => hjk (congrArg Prod.fst h)
  have h₃ : (i,e.src) ≠ (j,e.dst) := by
    intro h
    have he : e.src = e.dst := congrArg Prod.snd h
    have hdepth := e.common
    rw [← he, Node.common_self] at hdepth
    exact e.tip_lt.ne hdepth.symm
  obtain ⟨a,c,_,ha,hc,hx⟩ := separation hi htwo _ _ _ _ h₁
  obtain ⟨b,d,_,hb,hd,hy⟩ := separation hi htwo _ _ _ _ h₂
  obtain ⟨u,v,hu,_,_,hz⟩ := separation hi htwo _ _ _ _ h₃
  rw [edgeCoeff, inv_diff (hy.unit hd) (hx.unit hc), sub_sub_sub_cancel_right]
  have h := ((rotation_lead half e).mul (amplitude_lead q)).mul
    ((hz.mul (hy.inv hd)).mul (hx.inv hc))
  rw [Edge.common] at hu
  have hg := e.order_gap q hq
  exact h.weaker (by omega)

/-- Each directed edge selects its common prefix and no other node. -/
theorem edgeCoeff_limit (hi : ι^2 = -1) (htwo : IsUnit (2:A)) (hh : half*2 = 1)
    {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (e : Edge n) (q : Node n) :
    Lead 0 (edgeCoeff ι half i j k e q) (if q = e.tip then selected ι half e else 0) := by
  split
  · next h => subst q; exact edgeCoeff_tip hi hh i j k e
  · next h => exact edgeCoeff_other hi htwo half hik hjk e q h

end CDComplexity.Border
