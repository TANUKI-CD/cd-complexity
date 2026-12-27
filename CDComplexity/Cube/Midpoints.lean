import CDComplexity.Cube.Kernel

/-!
# The alternating determinant in Lemma 7.3

A nonidentity permutation misses a midpoint. Pair the terms in its
Boolean sum by changing the unused bit. This argument is over the
coefficient ring itself, including in characteristic two.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Cube
open Matrix

variable {k : ℕ} {A : Finset (Point k)} {R : Type*} [CommRing R]

def middle (b : A → R) : Matrix A A R :=
  Matrix.of fun x y => ∑ z : A, if x.val + y.val = z.val + z.val then b z else 0

theorem middle_diag (b : A → R) (x : A) : middle b x x = b x := by
  rw [middle,Matrix.of_apply,Fintype.sum_eq_single x]
  · simp
  · intro y hy
    exact ite_eq_right fun e => hy (Subtype.ext (twice_injective e.symm))

namespace Middle

theorem exhaustive (σ : Equiv.Perm A)
    (h : ∀ z : A, ∃ x : A, (σ x).val + x.val = z.val + z.val) :
    σ = 1 := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (twice_injective ((hf x).symm.trans (by rw [he,hf y])))
  let e : Equiv.Perm A := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  let E : A → ℤ := fun z => energy z.val
  let cost (z : A) := energy ((σ (f z)).val - z.val) + energy ((f z).val - z.val)
  have heq (z : A) : cost z = E ((e.trans σ) z) + E (e z) - 2 * E z :=
    midpoint_energy (hf z)
  have hs : ∑ z, cost z = 0 := by
    simp only [heq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Equiv.sum_comp]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
    show 0 ≤ cost z from add_nonneg (energy_nonneg _) (energy_nonneg _))).mp hs
  apply Equiv.ext
  intro z
  have hz' := hz z (Finset.mem_univ _)
  unfold cost at hz'
  have h₁ := energy_nonneg ((σ (f z)).val - z.val)
  have h₂ := energy_nonneg ((f z).val - z.val)
  have hfz : f z = z := Subtype.ext (sub_eq_zero.mp (energy_eq_zero (by omega)))
  have hσ : σ (f z) = z := Subtype.ext (sub_eq_zero.mp (energy_eq_zero (by omega)))
  change σ z = z
  rw [hfz] at hσ
  exact hσ

variable {X : Type} [Fintype X] [DecidableEq X]

def changeBit (z : X) (ε : X → Bool) (x : X) : Bool :=
  if x = z then !(ε x) else ε x

def parity (R : Type*) [CommRing R] (ε : X → Bool) : R :=
  ∏ x, if ε x then 1 else -1

theorem parity_change (z : X) (ε : X → Bool) :
    parity R (changeBit z ε) = -parity R ε := by
  unfold parity
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ z),
    ← Finset.prod_erase_mul _ (fun x => if ε x then (1:R) else -1) (Finset.mem_univ z)]
  have hp : (∏ x ∈ Finset.univ.erase z, if changeBit z ε x then (1:R) else -1) =
      ∏ x ∈ Finset.univ.erase z, if ε x then 1 else -1 := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [changeBit, ite_eq_right (Finset.mem_erase.mp hx).1]
  rw [hp]
  cases he : ε z <;> simp [changeBit, he]

def bit (R : Type*) [CommRing R] (ε : A → Bool) (x : A) : R := if ε x then 1 else 0

theorem missing (σ : Equiv.Perm A) (hσ : σ ≠ 1) (a : R) :
    ∑ ε : A → Bool, parity R ε * (a * ∏ x : A, middle (bit R ε) (σ x) x) = 0 := by
  classical
  have h : ¬ ∀ z : A, ∃ x : A, (σ x).val + x.val = z.val + z.val :=
    fun h => hσ (exhaustive σ h)
  push Not at h
  obtain ⟨z,hz⟩ := h
  apply Finset.sum_involution (fun ε _ => changeBit z ε)
  · intro ε _
    have he (x : A) :
        middle (bit R (changeBit z ε)) (σ x) x = middle (bit R ε) (σ x) x := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y=z
      · subst y; simp [hz]
      · simp [bit, changeBit, hy]
    simp only [parity_change, he, neg_mul, add_neg_cancel]
  · intro ε _ _ he
    have hx := congrFun he z
    cases hv : ε z <;> simp [changeBit,hv] at hx
  · exact fun _ _ => Finset.mem_univ _
  · intro ε _
    funext x
    by_cases hx : x=z <;> simp [changeBit,hx]

theorem alternating_sum (R : Type*) [CommRing R] (A : Finset (Point k)) :
    ∑ ε : A → Bool, parity R ε * (middle (bit R ε)).det = 1 := by
  classical
  simp only [Matrix.det_apply', Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_eq_single (1 : Equiv.Perm A)]
  · rw [Fintype.sum_eq_single (fun _ => true)]
    · simp [middle_diag, parity, bit]
    · intro ε hε
      obtain ⟨x,hx⟩ := Function.ne_iff.mp hε
      have he : middle (bit R ε) ((1 : Equiv.Perm A) x) x = 0 := by
        simp [middle_diag, bit, hx]
      rw [Finset.prod_eq_zero (f := fun a : A => middle (bit R ε) ((1 : Equiv.Perm A) a) a)
        (Finset.mem_univ x) he, mul_zero, mul_zero]
  · intro σ hσ;exact missing σ hσ _

end Middle
end CDComplexity.Cube
