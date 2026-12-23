module

public import specs.LoopAlgebras.Splitting
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! Proofs of the central-involution statements and the splitting
lemma specified in `specs/LoopAlgebras/Splitting.lean`. -/

set_option autoImplicit false

public section

open Classical

namespace MachineProofs.LoopAlgebras.Proofs

universe u v
variable {R : Type v} [CommRing R] {L : Type u}

theorem involution_signs : Statements.InvolutionSigns (L := L) := by
  intro S z hz hord v w η θ
  obtain ⟨hzz, _⟩ := hord
  have hzv : S.mul v (S.mul z w) = S.mul z (S.mul v w) := by
    rw [← (hz v w).2.2.1, ← (hz v w).1, (hz v w).2.1]
  have hzz' : S.mul (S.mul z v) (S.mul z w) = S.mul v w := by
    rw [(hz v (S.mul z w)).2.1, hzv, ← (hz z (S.mul v w)).2.1, hzz, S.one_mul]
  cases η <;> cases θ <;> simp [hzv, hzz', (hz v w).2.1]

theorem involution_class_pairs : Statements.InvolutionClassPairs (L := L) := by
  intro S z hz hord a b
  obtain ⟨hzz, hzone⟩ := hord
  have hzza : ∀ c, S.mul z (S.mul z c) = c := by
    intro c; rw [← (hz z c).2.1, hzz, S.one_mul]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have hrel : Relation.EqvGen (fun a b => b = S.mul z a) a b := Quotient.exact h
    clear h
    induction hrel with
    | rel x y hxy => exact Or.inr hxy
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
        rcases ih with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, hzza])
    | trans x y w _ _ ih₁ ih₂ =>
        rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
        · exact Or.inl (h₂.trans h₁)
        · exact Or.inr (by rw [h₂, h₁])
        · exact Or.inr (by rw [h₂, h₁])
        · exact Or.inl (by rw [h₂, h₁, hzza])
  · rcases h with h | h
    · rw [h]
    · exact Quotient.sound (Relation.EqvGen.rel _ _ h)
  · apply hzone
    apply (S.right_bijective a).1
    simpa [S.one_mul] using h

theorem involution_quotient_product : Statements.InvolutionQuotientProduct (L := L) := by
  intro S z hz hord
  have hpairs := involution_class_pairs S z hz hord
  have hsigns := involution_signs S z hz hord
  have hout : ∀ a : L, ∃ η : Bool, (involutionClass S z a).out = if η then S.mul z a else a := by
    intro a
    have h : involutionClass S z (involutionClass S z a).out = involutionClass S z a := Quotient.out_eq _
    rcases ((hpairs a _).1.mp h.symm) with h' | h'
    · exact ⟨false, by simp [h']⟩
    · exact ⟨true, by simp [h']⟩
  have hmul : ∀ a b : L, involutionQuotientMul S z (involutionClass S z a) (involutionClass S z b) =
      involutionClass S z (S.mul a b) := by
    intro a b
    obtain ⟨η, hη⟩ := hout a
    obtain ⟨θ, hθ⟩ := hout b
    unfold involutionQuotientMul
    rw [hη, hθ, hsigns a b η θ]
    by_cases hx : xor η θ = true
    · simp only [hx, ↓reduceIte]
      exact ((hpairs (S.mul a b) (S.mul z (S.mul a b))).1.mpr (Or.inr rfl)).symm
    · simp [hx]
  refine ⟨hmul, fun t => ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  change involutionQuotientMul S z (involutionClass S z S.one) (involutionClass S z a) = involutionClass S z a ∧
    involutionQuotientMul S z (involutionClass S z a) (involutionClass S z S.one) = involutionClass S z a
  rw [hmul, hmul, S.one_mul, S.mul_one]
  exact ⟨rfl, rfl⟩

theorem transversal_unique_expression : Statements.TransversalUniqueExpression (L := L) := by
  intro S z hz hord u hu w
  have hpairs := involution_class_pairs S z hz hord
  have hzclass : ∀ c, involutionClass S z (S.mul z c) = involutionClass S z c :=
    fun c => ((hpairs c (S.mul z c)).1.mpr (Or.inr rfl)).symm
  have hclass : ∀ (η : Bool) (t : InvolutionQuotient S z),
      involutionClass S z (if η then S.mul z (u t) else u t) = t := by
    intro η t
    cases η
    · simp [hu]
    · simp [hzclass, hu]
  rcases (hpairs (u (involutionClass S z w)) w).1.mp (hu _) with h | h
  · refine ⟨(false, involutionClass S z w), by simp only [Bool.false_eq_true, ite_false]; exact h, ?_⟩
    rintro ⟨η, t⟩ hw
    have ht : t = involutionClass S z w := by rw [hw, hclass]
    subst ht
    cases η
    · rfl
    · simp only [↓reduceIte] at hw
      exact absurd (hw.symm.trans h) ((hpairs _ w).2)
  · refine ⟨(true, involutionClass S z w), by simp only [ite_true]; exact h, ?_⟩
    rintro ⟨η, t⟩ hw
    have ht : t = involutionClass S z w := by rw [hw, hclass]
    subst ht
    cases η
    · simp only [Bool.false_eq_true, ↓reduceIte] at hw
      exact absurd (h.symm.trans hw) ((hpairs _ w).2)
    · rfl

theorem transversal_sign_equation : Statements.TransversalSignEquation (L := L) := by
  intro S z hz hord u hu hone
  have hpairs := involution_class_pairs S z hz hord
  have hprod := involution_quotient_product S z hz hord
  have hsame : ∀ s t, involutionClass S z (u (involutionQuotientMul S z s t)) =
      involutionClass S z (S.mul (u s) (u t)) := by
    intro s t
    rw [hu, ← hprod.1, hu, hu]
  refine ⟨fun s t => ?_, fun t => ⟨?_, ?_⟩⟩
  · unfold transversalTwist
    by_cases h : S.mul (u s) (u t) = u (involutionQuotientMul S z s t)
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte]
      rcases (hpairs _ _).1.mp (hsame s t) with h' | h'
      · exact absurd h' h
      · exact h'
  · unfold transversalTwist
    rw [(hprod.2 t).1, hone, S.one_mul]
    simp
  · unfold transversalTwist
    rw [(hprod.2 t).2, hone, S.mul_one]
    simp

theorem splitting_lemma [Fintype L] [DecidableEq L] : Statements.SplittingLemma (R := R) (L := L) := by
  intro S z hz hord u hu hone half hhalf
  have hpairs := involution_class_pairs S z hz hord
  have hprod := (involution_quotient_product S z hz hord).1
  have hsigns := involution_signs S z hz hord
  have huniq := transversal_unique_expression S z hz hord u hu
  have hsign := (transversal_sign_equation S z hz hord u hu hone).1
  have hzclass : ∀ c, involutionClass S z (S.mul z c) = involutionClass S z c :=
    fun c => ((hpairs c (S.mul z c)).1.mpr (Or.inr rfl)).symm
  have hzne : ∀ c, S.mul z c ≠ c := fun c => (hpairs c c).2
  have hzza : ∀ c, S.mul z (S.mul z c) = c := by
    intro c; rw [← (hz z c).2.1, hord.1, S.one_mul]
  have hcases : ∀ w, w = u (involutionClass S z w) ∨ w = S.mul z (u (involutionClass S z w)) :=
    fun w => (hpairs _ _).1.mp (hu _)
  have hclassmul : ∀ a b, involutionClass S z (S.mul a b) =
      involutionQuotientMul S z (involutionClass S z a) (involutionClass S z b) := fun a b => (hprod a b).symm
  have p01 : ∀ v w, S.mul v (S.mul z w) = S.mul z (S.mul v w) := fun v w => by
    simpa using hsigns v w false true
  have p10 : ∀ v w, S.mul (S.mul z v) w = S.mul z (S.mul v w) := fun v w => by
    simpa using hsigns v w true false
  have p11 : ∀ v w, S.mul (S.mul z v) (S.mul z w) = S.mul v w := fun v w => by
    simpa using hsigns v w true true
  -- the transversal and its negative enumerate `L`
  have hbij : Function.Bijective
      (fun p : Bool × InvolutionQuotient S z => if p.1 then S.mul z (u p.2) else u p.2) := by
    refine ⟨fun p q hpq => ?_, fun w => ?_⟩
    · obtain ⟨r, _, hr⟩ := huniq (if p.1 then S.mul z (u p.2) else u p.2)
      exact (hr p rfl).trans (hr q hpq).symm
    · obtain ⟨r, hr, _⟩ := huniq w
      exact ⟨r, hr.symm⟩
  have hsum : ∀ F : L → R, ∑ a, F a = ∑ t, (F (u t) + F (S.mul z (u t))) := by
    intro F
    rw [← Fintype.sum_bijective _ hbij
      (fun p : Bool × InvolutionQuotient S z => F (if p.1 then S.mul z (u p.2) else u p.2)) F
      (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [add_comm]
  have hsum2 : ∀ F : L → L → R, ∑ a, ∑ b, F a b = ∑ s, ∑ t,
      (F (u s) (u t) + F (u s) (S.mul z (u t)) + F (S.mul z (u s)) (u t) +
        F (S.mul z (u s)) (S.mul z (u t))) := by
    intro F
    rw [hsum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hsum (F (u s)), hsum (F (S.mul z (u s))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    ring
  -- the sign of an element relative to the transversal
  let sg : L → R := fun w => if w = u (involutionClass S z w) then 1 else -1
  have hsgz : ∀ w, sg (S.mul z w) = -sg w := by
    intro w
    have hcl : involutionClass S z (S.mul z w) = involutionClass S z w := hzclass w
    simp only [sg, hcl]
    rcases hcases w with h | h
    · have h1 : S.mul z w ≠ u (involutionClass S z w) := by
        intro h1; exact hzne w (h1.trans h.symm)
      rw [ite_eq_right h1, ite_eq_left h]
    · have h1 : S.mul z w = u (involutionClass S z w) := by
        conv_lhs => rw [h]
        exact hzza _
      have h2 : w ≠ u (involutionClass S z w) := fun h' => hzne _ (h.symm.trans h')
      rw [ite_eq_left h1, ite_eq_right h2]
      ring
  have hsgmul : ∀ s t, sg (S.mul (u s) (u t)) = transversalSign R S z u s t := by
    intro s t
    unfold transversalSign
    rw [hsign s t]
    cases transversalTwist S z u s t
    · simp [sg, hu]
    · simp only [↓reduceIte]
      rw [hsgz]
      simp [sg, hu]
  have hind1 : ∀ (v : L) (k : InvolutionQuotient S z) (c : R),
      (@ite R (v = u k) (Classical.propDecidable _) c 0 +
        @ite R (v = S.mul z (u k)) (Classical.propDecidable _) c 0) =
        @ite R (involutionClass S z v = k) (Classical.propDecidable _) c 0 := by
    intro v k c
    by_cases hk : involutionClass S z v = k
    · subst hk
      rw [ite_eq_left rfl]
      rcases hcases v with h | h
      · have h' : v ≠ S.mul z (u (involutionClass S z v)) := fun h' => hzne _ (h'.symm.trans h)
        rw [ite_eq_left h, ite_eq_right h', add_zero]
      · have h' : v ≠ u (involutionClass S z v) := fun h' => hzne _ (h.symm.trans h')
        rw [ite_eq_right h', ite_eq_left h, zero_add]
    · rw [ite_eq_right, ite_eq_right, ite_eq_right hk, add_zero]
      · intro h; apply hk; rw [h, hzclass, hu]
      · intro h; apply hk; rw [h, hu]
  have hind2 : ∀ (v : L) (k : InvolutionQuotient S z) (c : R),
      (@ite R (v = u k) (Classical.propDecidable _) c 0 -
        @ite R (v = S.mul z (u k)) (Classical.propDecidable _) c 0) =
        @ite R (involutionClass S z v = k) (Classical.propDecidable _) (sg v * c) 0 := by
    intro v k c
    by_cases hk : involutionClass S z v = k
    · subst hk
      rw [ite_eq_left rfl]
      rcases hcases v with h | h
      · have h' : v ≠ S.mul z (u (involutionClass S z v)) := fun h' => hzne _ (h'.symm.trans h)
        rw [ite_eq_left h, ite_eq_right h', sub_zero]
        simp only [sg, ite_eq_left h, one_mul]
      · have h' : v ≠ u (involutionClass S z v) := fun h' => hzne _ (h.symm.trans h')
        rw [ite_eq_right h', ite_eq_left h, zero_sub]
        simp only [sg, ite_eq_right h']
        ring
    · rw [ite_eq_right, ite_eq_right, ite_eq_right hk, sub_zero]
      · intro h; apply hk; rw [h, hzclass, hu]
      · intro h; apply hk; rw [h, hu]
  let E : (L → R) ≃ₗ[R] ((InvolutionQuotient S z → R) × (InvolutionQuotient S z → R)) :=
    { toFun := fun x => (splitQuotient S z u x, splitSigned S z u x)
      invFun := fun p => splitInverse S z u half p.1 p.2
      map_add' := by
        intro x y
        ext t <;> simp [splitQuotient, splitSigned] <;> ring
      map_smul' := by
        intro r x
        ext t <;> simp [splitQuotient, splitSigned] <;> ring
      left_inv := by
        intro x
        funext w
        simp only [splitInverse, splitQuotient, splitSigned]
        rcases hcases w with h | h
        · rw [ite_eq_left h, ← h]
          linear_combination (x w) * hhalf
        · have hne : w ≠ u (involutionClass S z w) := fun h' => hzne _ (h.symm.trans h')
          rw [ite_eq_right hne, ← h]
          linear_combination (x w) * hhalf
      right_inv := by
        rintro ⟨c, d⟩
        ext t
        · simp only [splitQuotient, splitInverse, hu, hzclass, ite_true]
          rw [ite_eq_right (hzne (u t))]
          linear_combination (c t) * hhalf
        · simp only [splitSigned, splitInverse, hu, hzclass, ite_true]
          rw [ite_eq_right (hzne (u t))]
          linear_combination (d t) * hhalf }
  refine ⟨E, fun _ => rfl, fun _ _ => rfl, fun x y => ?_, ?_⟩
  · show (splitQuotient S z u (finiteConvolution S.mul x y), splitSigned S z u (finiteConvolution S.mul x y)) =
      (finiteConvolution (involutionQuotientMul S z) (splitQuotient S z u x) (splitQuotient S z u y),
        twistedConvolution (involutionQuotientMul S z) (transversalSign R S z u)
          (splitSigned S z u x) (splitSigned S z u y))
    ext k
    · simp only [splitQuotient, finiteConvolution, ← Finset.sum_add_distrib]
      simp only [hind1]
      rw [hsum2]
      simp only [p01, p10, hzza]
      simp only [hzclass]
      simp only [hclassmul, hu]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
      split_ifs <;> ring
    · simp only [splitSigned, finiteConvolution, twistedConvolution, ← Finset.sum_sub_distrib]
      simp only [hind2]
      rw [hsum2]
      simp only [p01, p10, hzza]
      simp only [hzclass, hsgz]
      simp only [hclassmul, hu, hsgmul]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
      split_ifs <;> ring
  · ext t
    · show (Pi.single S.one (1 : R) : L → R) (u t) + (Pi.single S.one (1 : R) : L → R) (S.mul z (u t)) = _
      by_cases ht : t = involutionClass S z S.one
      · subst ht
        rw [hone, S.mul_one]
        simp [hord.2]
      · have h1 : u t ≠ S.one := fun h => ht (by rw [← hu t, h])
        have h2 : S.mul z (u t) ≠ S.one := fun h => ht (by rw [← hu t, ← hzclass, h])
        simp [h1, h2, ht]
    · show (Pi.single S.one (1 : R) : L → R) (u t) - (Pi.single S.one (1 : R) : L → R) (S.mul z (u t)) = _
      by_cases ht : t = involutionClass S z S.one
      · subst ht
        rw [hone, S.mul_one]
        simp [hord.2]
      · have h1 : u t ≠ S.one := fun h => ht (by rw [← hu t, h])
        have h2 : S.mul z (u t) ≠ S.one := fun h => ht (by rw [← hu t, ← hzclass, h])
        simp [h1, h2, ht]

end MachineProofs.LoopAlgebras.Proofs
