import CDComplexity.Arithmetic.Fourier
import CDComplexity.Recovery

/-!
# Linear-cost work around the Walsh transforms

A phase needs only the four possible values ±1 and ±ι. The Haar tree
returns its total together with all its contrasts so that the two
subtree sums are reused at the parent.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MachineProofs.CayleyDickson MachineProofs.LoopAlgebras

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {S : Set A} {n : ℕ} {ι : A}

theorem four_phases (hi : ι^2 = -1) (p : Index n) :
    phase ι p = 1 ∨ phase ι p = -1 ∨ phase ι p = ι ∨ phase ι p = -ι := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    cases p using Fin.consCases with
    | cons b p =>
      rw [phase_cons]
      cases b
      · simpa using ih p
      · simp only [ite_true]
        rcases ih p with h | h | h | h <;> simp [h,← sq,hi]

namespace Steps

theorem phase_value (hi : ι^2 = -1) (h : Steps R S 1 {ι}) (p : Index n) :
    Steps R S 2 {phase ι p} := by
  rcases four_phases hi p with e | e | e | e <;> rw [e]
  · exact Steps.one.mono (by decide)
  · exact Steps.one.negate.mono (by decide)
  · exact h.mono (by decide)
  · exact h.negate

theorem forward (h2 : IsUnit (2:R)) (hi : ι^2 = -1) (hι : ι ∈ S)
    (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (2^n*3 + walshCost n) (range (psi ι x)) := by
  have h : Steps R S 1 {-ι} := .neg hι
  have h' : (-ι)^2 = -1 := by rwa [neg_sq]
  exact (onWords (fun p => phase (-ι) p * x p)
    (fun p => (phase_value h' h p).times (.use (hx p)))).thenDo (walsh_steps h2 _)

theorem diagonal (hi : ι^2 = -1) (hι : ι ∈ S) (half : R)
    (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (2^n*4) (range fun i => phase ι i * ((algebraMap R A half)^n * x i)) := by
  rw [← map_pow]
  have h : Steps R S 1 {ι} := (Steps.use hι).mono (by decide)
  exact onWords _ (fun p => (phase_value hi h p).times ((Steps.use (hx p)).scale (half^n)))

theorem inverse (h2 : IsUnit (2:R)) (hi : ι^2 = -1) (hι : ι ∈ S) (half : R)
    (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (walshCost n + 2^n*4) (range (unpsi ι (algebraMap R A half) x)) :=
  ((walsh_steps h2 x).weaken (range_subset_iff.mpr hx)).chain
    (diagonal hi (Or.inl hι) half _ (fun p => Or.inr (mem_range_self p)))

theorem transpose (h2 : IsUnit (2:R)) (hi : ι^2 = -1) (hι : ι ∈ S) (half : R)
    (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (2^n*4 + walshCost n) (range (inverseTranspose ι (algebraMap R A half) x)) :=
  (diagonal hi hι half x hx).thenDo (walsh_steps h2 _)

theorem tagged (h2 : IsUnit (2:R)) (hi : ι^2 = -1) (hι : ι ∈ S) (half : R)
    (t : Index 2) (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (walshCost (n+2) + 2^(n+2)*4)
      (range (taggedInput ι (algebraMap R A half) t x)) := by
  rw [← zero_add (walshCost _ + _)]
  refine (Steps.zero (S := S) (R := R)).chain
    (Steps.inverse h2 hi (Or.inl hι) half (atTag t x) ?_)
  intro p
  unfold atTag
  split
  · exact Or.inl (hx _)
  · exact Or.inr rfl

theorem contrasts_total (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (2 * Fintype.card (Node n)) ({total x} ∪ range (fun p => delta p x)) := by
  induction n with
  | zero =>
    refine (Steps.read ?_).mono (Nat.zero_le _)
    rintro _ (rfl | ⟨p,rfl⟩)
    · rw [total_zero_depth]
      exact hx _
    · exact isEmptyElim p
  | succ n ih =>
    have h := (ih (left x) (fun i => hx _)).join (ih (right x) (fun i => hx _))
    let T := ({total (left x)} ∪ range (fun p => delta p (left x))) ∪
      ({total (right x)} ∪ range (fun p => delta p (right x)))
    have hl : total (left x) ∈ T := Or.inl (Or.inl rfl)
    have hr : total (right x) ∈ T := Or.inr (Or.inl rfl)
    have hg := (Steps.add (R := R) hl hr).join (.sub hl hr)
    refine (h.thenDo hg.keep).mono ?_ |>.outputs ?_
    · rw [Node.card,Node.card,pow_succ]
      have hp : 0 < 2^n := by positivity
      omega
    · rintro _ (rfl | ⟨p,rfl⟩)
      · exact Or.inr (Or.inl (total_split x))
      · cases p with
        | root => exact Or.inr (Or.inr rfl)
        | down b p =>
          cases b
          · exact Or.inl (Or.inl (Or.inr ⟨p,rfl⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨p,rfl⟩))

theorem contrasts (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (2 * 2^n) (range (fun p => delta p x)) := by
  refine ((contrasts_total x hx).outputs subset_union_right).mono (Nat.mul_le_mul_left _ ?_)
  rw [Node.card]
  exact Nat.sub_le _ _

theorem haar (x : Coordinates A n) (hx : ∀ i, x i ∈ S) :
    Steps R S (2 * 2^n + 2^n*1) (range (haarWeight x)) := by
  refine (contrasts x hx).thenDo (onNodes _ fun p => ?_)
  simpa only [haarWeight, map_pow, map_ofNat] using
    (Steps.use (mem_range_self (f := fun q => delta q x) p)).scale ((2:R)^p.depth)

end Steps
end CDComplexity
