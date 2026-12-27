import CDComplexity.Walsh.Slice

/-!
# Reusing one partial transform for many different input orderings

Suppose the relative permutation fixes the active subspace pointwise.
On each coset the relative permutation is a translation, acting on the
Fourier rows of that coset by a diagonal sign and a permutation.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open Matrix Finset Classical

variable {D Z : Type} [DecidableEq D] [AddCommGroup Z] [Module Bit Z] {f : ℕ} {S : Finset D}

abbrev Motion (D Z : Type) [AddCommGroup Z] [Module Bit Z] (f : ℕ) :=
  Plane D Z f ≃ₗ[Bit] Plane D Z f

def Fixes (S : Finset D) (e : Motion D Z f) := ∀ x, Supported S x → e x = x

def splice (S : Finset D) (e : Motion D Z f) (x : Plane D Z f) : Plane D Z f :=
  (fun i => if i ∈ S then x.1 i else (e x).1 i,(e x).2)

namespace Fixes
variable {e : Motion D Z f} (he : Fixes S e)

include he

omit [DecidableEq D] in
theorem iff (x y : Plane D Z f) :
    Supported S (e x - e y) ↔ Supported S (x-y) := by
  rw [←map_sub]
  exact ⟨fun h => e.injective (he _ h) ▸ h,fun h => by rwa [he _ h]⟩

theorem coset (x y : Plane D Z f) :
    Supported S (splice S e x - e y) ↔ Supported S (x-y) := by
  rw [←he.iff x y]
  simp only [Supported,splice,Prod.snd_sub,Prod.fst_sub,Pi.sub_apply]
  exact and_congr Iff.rfl (forall_congr' fun _ => imp_congr_right fun hn => by rw [ite_eq_right hn])

theorem injective : Function.Injective (splice S e) := by
  intro x y h
  have hs : Supported S (x-y) := by
    rw [←he.coset,h]
    refine ⟨sub_self _,fun i hi => ?_⟩
    simp [splice,hi]
  apply sub_eq_zero.mp
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ S
    · have hx := congrArg (fun z => z.1 i) h
      simpa [splice,hi] using (sub_eq_zero.mpr hx)
    · exact hs.2 i hi
  · exact hs.1

variable {R : Type} [CommRing R] [Fintype D] [DecidableEq Z]

theorem entry (h : R) (x y : Plane D Z f) :
    slice h S Z f x y = χ R (value S x (x-e x)) * slice h S Z f (splice S e x) (e y) := by
  rw [slice_entry,slice_entry,he.coset]
  split
  · rename_i hs
    have hv : x-e x+e y = y := by
      have ha := he _ hs
      rw [map_sub] at ha
      calc
        _ = x - (e x - e y) := by abel
        _ = _ := by rw [ha];abel
    have ht : value S x (x-e x) + value S (splice S e x) (e y) = value S x y := by
      unfold value
      rw [←sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [show (splice S e x).1 i = x.1 i by simp [splice,hi],←form_add]
      exact congrArg (form (x.1 i)) (congrArg (fun z => z.1 i) hv)
    rw [mul_left_comm,←χ_add,ht]
  · rw [mul_zero]

end Fixes

variable {R : Type} [CommRing R] [Fintype D] [Fintype Z] [DecidableEq Z]

def signsAlong (R : Type) [CommRing R] (S : Finset D) (e : Motion D Z f) :
    Matrix (Plane D Z f) (Plane D Z f) R :=
  of fun x y => if splice S e x = y then χ R (value S x (x-e x)) else 0

omit [Fintype Z] in
theorem signs_sparse (S : Finset D) (e : Motion D Z f) (x : Plane D Z f) :
    ∃ y, ∀ z, z ≠ y → signsAlong R S e x z = 0 :=
  ⟨splice S e x,fun _ h => by rw [signsAlong,of_apply,ite_eq_right (Ne.symm h)]⟩

omit [Fintype Z] in
theorem signs_sparse_t {e : Motion D Z f} (he : Fixes S e) (x : Plane D Z f) :
    (∀ z, (signsAlong R S e)ᵀ x z = 0) ∨ ∃ y, ∀ z, z ≠ y → (signsAlong R S e)ᵀ x z = 0 := by
  by_cases hx : ∃ y, splice S e y = x
  · obtain ⟨y,rfl⟩ := hx
    exact .inr ⟨y,fun z hz => by simp [signsAlong,he.injective.ne hz]⟩
  · push Not at hx
    exact .inl fun z => by simp [signsAlong,hx z]

theorem reuse {X : Type} [AddCommGroup X] [Module Bit X] (h : R)
    (P Q : X ≃ₗ[Bit] Plane D Z f) (he : Fixes S (P.symm.trans Q)) :
    slice h S Z f * (pull R P)ᵀ =
      signsAlong R S (P.symm.trans Q) * (slice h S Z f * (pull R Q)ᵀ) := by
  ext y x
  rw [mul_pull,he.entry h,Matrix.mul_apply,Fintype.sum_eq_single (splice S (P.symm.trans Q) y)]
  · simp only [mul_pull,signsAlong,of_apply,ite_true,LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]
  · intro z hz
    simp [signsAlong,Ne.symm hz]

end CDComplexity.Walsh
