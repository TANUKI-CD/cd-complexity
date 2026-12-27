-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Nullstellensatz

-- OAI/LinearAlgebra/FiniteFourier/BatchedValuation.lean
section

/-! # Valuative specialization of affine coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks MvPolynomial
open scoped Classical

universe u v
variable {K : Type u} [Field K] {S : Type v} {ι κ : Type}

/-- Evaluate a polynomial simultaneously at a family of affine points. -/
noncomputable def familyEval (x : S → ι → K) : MvPolynomial ι K →+* (S → K) :=
  RingHom.pi (fun s => eval (x s))

theorem familyEval_apply (x : S → ι → K) (p : MvPolynomial ι K) (s : S) :
    familyEval x p s = eval (x s) p := rfl

private theorem exists_dominating_valuation {A L : Type*} [CommRing A] [Field L]
    (g : A →+* L) (I : Ideal A) [I.IsPrime] (h : RingHom.ker g ≤ I) :
    ∃ V : ValuationSubring L, (∀ p, g p ∈ V) ∧ ∀ p ∈ I, g p ∈ V.nonunits := by
  let J := I.map g.rangeRestrict
  have hJ : J ≠ ⊤ := by
    have he : J.comap g.rangeRestrict = I := by
      rw [Ideal.comap_map_of_surjective _ g.rangeRestrict_surjective, sup_eq_left]
      intro p hp
      apply h
      exact congrArg Subtype.val (RingHom.mem_ker.mp hp)
    intro ht
    exact (inferInstance : I.IsPrime).ne_top (he.symm.trans (by rw [ht, Ideal.comap_top]))
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring J hJ
  exact ⟨V, fun p => hV ⟨p, rfl⟩, fun p hp =>
    hm ⟨g.rangeRestrict p, Ideal.mem_map_of_mem _ hp, rfl⟩⟩

theorem exists_valuation_specialization (x : S → ι → K) (x₀ : ι → K)
    (hx : x₀ ∈ affineZariskiClosure (Set.range x)) :
    ∃ (L : Type (max u v)) (_ : Field L) (f : (S → K) →+* L) (V : ValuationSubring L),
      (∀ p, f (familyEval x p) ∈ V) ∧
      ∀ p, eval x₀ p = 0 → f (familyEval x p) ∈ V.nonunits := by
  let I := RingHom.ker (eval x₀)
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have hle : (⊥ : Ideal (S → K)).comap (familyEval x) ≤ I := by
    intro p hp
    have he : familyEval x p = 0 := hp
    apply hx p
    rintro _ ⟨s, rfl⟩
    exact congrFun he s
  obtain ⟨J, _, hJ, hJI⟩ := Ideal.exists_ideal_comap_le_prime I _ hle
  let L := FractionRing ((S → K) ⧸ J)
  let f := (algebraMap ((S → K) ⧸ J) L).comp (Ideal.Quotient.mk J)
  have hf : RingHom.ker (f.comp (familyEval x)) ≤ I := by
    intro p hp
    apply hJI
    change familyEval x p ∈ J
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective ((S → K) ⧸ J) L
    rw [map_zero]
    exact hp
  obtain ⟨V, hV, hm⟩ := exists_dominating_valuation _ I hf
  exact ⟨L, inferInstance, f, V, hV, hm⟩

theorem exists_residue_tuple [Finite ι] [IsAlgClosed K] {L : Type*} [Field L]
    (f : (S → K) →+* L) (V : ValuationSubring L) (x : S → ι → K)
    (hc : ∀ c : K, f (fun _ => c) ∈ V) (hx : ∀ i, f (fun s => x s i) ∈ V) :
    ∃ z : ι → K, ∀ p, f (familyEval x p) ∈ V.nonunits → eval z p = 0 := by
  have hb (p : MvPolynomial ι K) : f (familyEval x p) ∈ V := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show familyEval x (C c) = fun _ => c from funext fun s => by simp [familyEval_apply]]
      exact hc c
    | add p q hp hq => rw [map_add, map_add]; exact V.toSubring.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, show familyEval x (X i) = fun s => x s i from
        funext fun s => by simp [familyEval_apply]]
      exact V.toSubring.mul_mem hp (hx i)
  let g := (f.comp (familyEval x)).codRestrict V.toSubring hb
  let I := (IsLocalRing.maximalIdeal V).comap g
  have hI : I ≠ ⊤ := Ideal.comap_ne_top g (IsLocalRing.maximalIdeal.isMaximal V).ne_top
  obtain ⟨J, hJ, hIJ⟩ := I.exists_le_maximal hI
  obtain ⟨z, hz⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨z, fun p hp => (MvPolynomial.mem_vanishingIdeal_singleton_iff z p).mp ?_⟩
  rw [← hz]
  exact hIJ (V.coe_mem_nonunits_iff.mp hp : g p ∈ IsLocalRing.maximalIdeal V)

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/BatchedProjective.lean
section

/-! # Lifting an affine specialization with one projective coordinate -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks MvPolynomial
open scoped Classical

variable {K L S : Type*} [Field K] [Field L] {ι κ : Type} [Fintype κ] [Nonempty κ]

omit [Nonempty κ] in
private theorem generic_nonzero_coordinate (f : (S → K) →+* L) (y : S → κ → K)
    (hy : ∀ s, ∃ i, y s i ≠ 0) : ∃ i, f (fun s => y s i) ≠ 0 := by
  let u (i : κ) : S → K := fun s => y s i
  have hz : ∏ i, (1 - u i * (u i)⁻¹) = 0 := by
    funext s
    rw [Finset.prod_apply]
    obtain ⟨i, hi⟩ := hy s
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [u, hi])
  by_contra! h
  have he := congrArg f hz
  have hu : ∀ i, f (u i) = 0 := h
  simp [map_prod, hu] at he

private theorem generic_normalized_coordinates (f : (S → K) →+* L)
    (V : ValuationSubring L) (y : S → κ → K) (hy : ∀ s, ∃ i, y s i ≠ 0) :
    ∃ i, f (fun s => y s i) ≠ 0 ∧ ∀ j, f (fun s => y s j / y s i) ∈ V := by
  let u (i : κ) : S → K := fun s => y s i
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => V.valuation (f (u i))) Finset.univ_nonempty
  have hi : f (u i) ≠ 0 := by
    obtain ⟨j, hj⟩ := generic_nonzero_coordinate f y hy
    intro he
    have hj' := hmax j (Finset.mem_univ j)
    rw [he, map_zero, nonpos_iff_eq_zero, map_eq_zero] at hj'
    exact hj hj'
  refine ⟨i, hi, fun j => ?_⟩
  obtain ⟨t, ht⟩ := (V.valuation_le_iff _ _).mp (hmax j (Finset.mem_univ j))
  have he : (u j / u i) * u i * u i = u j * u i := by
    funext s
    simp only [Pi.mul_apply, Pi.div_apply]
    by_cases hs : u i s = 0
    · simp [hs]
    · rw [div_mul_cancel₀ _ hs]
  have h := congrArg f he
  simp only [map_mul] at h
  have heq := mul_right_cancel₀ hi ((mul_right_cancel₀ hi h).trans ht.symm)
  exact show f (u j / u i) ∈ V from heq.symm ▸ t.property

theorem projective_chart_specialization [Finite ι] [IsAlgClosed K]
    (x : S → ι → K) (y : S → κ → K) (hy : ∀ s, ∃ i, y s i ≠ 0)
    (x₀ : ι → K) (hx : x₀ ∈ affineZariskiClosure (Set.range x)) :
    ∃ (i : κ) (z : κ → K), z i = 1 ∧
      Sum.elim x₀ z ∈ affineZariskiClosure
        ((fun s => Sum.elim (x s) (fun j => y s j / y s i)) '' {s | y s i ≠ 0}) := by
  obtain ⟨L, fieldL, f, V, hb, hm⟩ := exists_valuation_specialization x x₀ hx
  obtain ⟨i, hi, hn⟩ := generic_normalized_coordinates f V y hy
  let w (s : S) := Sum.elim (x s) (fun j => y s j / y s i)
  have hc (c : K) : f (fun _ => c) ∈ V := by
    simpa only [show familyEval x (C c) = fun _ => c from funext fun s => by
      simp [familyEval_apply]] using hb (C c)
  have hw (k : ι ⊕ κ) : f (fun s => w s k) ∈ V := by
    cases k with
    | inl j =>
      have he : familyEval x (X j) = fun s => x s j := funext fun s => by simp [familyEval_apply]
      exact he ▸ hb (X j)
    | inr j => exact hn j
  obtain ⟨t, ht⟩ := exists_residue_tuple f V w hc hw
  have hx' (j : ι) : t (.inl j) = x₀ j := by
    have he : familyEval w (X (.inl j) - C (x₀ j)) = familyEval x (X j - C (x₀ j)) := by
      funext s
      simp [familyEval_apply, w]
    have hp := ht (X (.inl j) - C (x₀ j)) (by rw [he]; exact hm _ (by simp))
    simpa [sub_eq_zero] using hp
  have hcl : t ∈ affineZariskiClosure (w '' {s | y s i ≠ 0}) := by
    intro p hp
    have he : familyEval w p * (fun s => y s i) = 0 := by
      funext s
      rw [Pi.mul_apply, familyEval_apply]
      by_cases hs : y s i = 0
      · simp [hs]
      · rw [hp _ ⟨s, hs, rfl⟩, zero_mul]; rfl
    apply ht
    have hzero : f (familyEval w p) = 0 := (mul_eq_zero.mp (by
      rw [← map_mul, he, map_zero])).resolve_right hi
    rw [hzero]
    exact V.nonunits.zero_mem
  have hti := hcl (X (.inr i) - 1) (by
    rintro _ ⟨s, hs, rfl⟩
    simp [w, div_self (show y s i ≠ 0 from hs)])
  refine ⟨i, fun j => t (.inr j), by simpa [sub_eq_zero] using hti, ?_⟩
  have he : Sum.elim x₀ (fun j => t (.inr j)) = t := by
    funext k
    cases k with
    | inl j => exact (hx' j).symm
    | inr j => rfl
  rw [he]
  exact hcl

end FiniteFourier
end LinearAlgebra
end OAI

end
