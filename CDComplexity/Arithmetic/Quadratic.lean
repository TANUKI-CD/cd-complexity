import CDComplexity.Arithmetic.Steps
import CDComplexity.Descent

/-!
# Circuit cost over a quadratic algebra

Restrict a program on two-coordinate values to the base algebra. This
also works when the base algebra is itself a polynomial algebra over R.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MachineProofs.LoopAlgebras

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {c d : ℕ}

namespace Steps
variable {S : Set A} {x y : A}

theorem plus (h : Steps R S c {x}) (g : Steps R S d {y}) :
    Steps R S (c+d+1) {x+y} :=
  (h.join g).thenDo (.add (Or.inl rfl) (Or.inr rfl))

theorem minus (h : Steps R S c {x}) (g : Steps R S d {y}) :
    Steps R S (c+d+1) {x-y} :=
  (h.join g).thenDo (.sub (Or.inl rfl) (Or.inr rfl))

theorem times (h : Steps R S c {x}) (g : Steps R S d {y}) :
    Steps R S (c+d+1) {x*y} :=
  (h.join g).thenDo (.mul (Or.inl rfl) (Or.inr rfl))

theorem scale (h : Steps R S c {x}) (a : R) :
    Steps R S (c+1) {algebraMap R A a * x} := by
  simpa [Algebra.smul_def] using h.thenDo (Steps.smul a (mem_singleton x))

theorem negate (h : Steps R S c {x}) : Steps R S (c+1) {-x} :=
  h.thenDo (.neg (mem_singleton x))

end Steps

def components (S : Set (Quad A)) : Set A := QuadraticAlgebra.re '' S ∪ QuadraticAlgebra.im '' S

@[simp] theorem components_union (S T : Set (Quad A)) :
    components (S ∪ T) = components S ∪ components T := by
  simp only [components,image_union]
  ac_rfl

@[simp] theorem components_single (x : Quad A) :
    components {x} = {x.re} ∪ {x.im} := by simp [components]

theorem mem_real {S : Set (Quad A)} {x : Quad A} (h : x ∈ S) : x.re ∈ components S :=
  Or.inl (mem_image_of_mem _ h)

theorem mem_imag {S : Set (Quad A)} {x : Quad A} (h : x ∈ S) : x.im ∈ components S :=
  Or.inr (mem_image_of_mem _ h)

theorem Steps.descend {S T : Set (Quad A)} (h : Steps R S c T) :
    Steps R (components S) (6*c) (components T) := by
  induction h with
  | read h => exact .read (union_subset_union (image_mono h) (image_mono h))
  | lit a =>
    rw [components_single]
    exact (Steps.lit a).join Steps.zero
  | add a b =>
    rw [components_single, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    exact ((Steps.add (mem_real a) (mem_real b)).join
      (Steps.add (mem_imag a) (mem_imag b))).mono (by decide)
  | sub a b =>
    rw [components_single, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
    exact ((Steps.sub (mem_real a) (mem_real b)).join
      (Steps.sub (mem_imag a) (mem_imag b))).mono (by decide)
  | @mul S a b ha hb =>
    have h₁ : Steps R (components S) 3 {a.re*b.re - a.im*b.im} :=
      (Steps.mul (mem_real ha) (mem_real hb)).minus (Steps.mul (mem_imag ha) (mem_imag hb))
    have h₂ : Steps R (components S) 3 {a.re*b.im + a.im*b.re} :=
      (Steps.mul (mem_real ha) (mem_imag hb)).plus (Steps.mul (mem_imag ha) (mem_real hb))
    rw [components_single, show (a*b).re = a.re*b.re - a.im*b.im by
      rw [QuadraticAlgebra.re_mul]; ring, show (a*b).im = a.re*b.im + a.im*b.re by
      rw [QuadraticAlgebra.im_mul]; ring]
    exact h₁.join h₂
  | chain _ _ ih ig =>
    rw [components_union] at ig
    rw [Nat.mul_add]
    exact ih.chain ig
  | mono _ e ih => exact ih.mono (Nat.mul_le_mul_left _ e)

def liftInputs (S : Set A) : Set (Quad A) :=
  algebraMap A (Quad A) '' S ∪ {loopCoefficientRoot}

theorem Steps.project {S T : Set A}
    (h : Steps R (liftInputs S) c (algebraMap A (Quad A) '' T)) : Steps R S (6*c) T := by
  have h0 := (Steps.zero (R := R) (S := S)).join Steps.one
  have hs : components (liftInputs S) ⊆ S ∪ ({0} ∪ {1}) := by
    rintro _ (⟨_, (⟨x,hx,rfl⟩ | rfl), rfl⟩ | ⟨_, (⟨x,hx,rfl⟩ | rfl), rfl⟩)
    · exact Or.inl hx
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rw [← zero_add (6*c)]
  refine h0.chain ((h.descend.weaken hs).outputs ?_)
  intro x hx
  exact mem_real (mem_image_of_mem (algebraMap A (Quad A)) hx)

end CDComplexity
