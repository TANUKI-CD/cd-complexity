import CDComplexity.Arithmetic.Quadratic
import CDComplexity.Transform
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Walsh upper bound and change of coefficients

The upper bound cited in Section 2 is only needed for one radix and
one coefficient ring. Walsh.Upper proves the binary estimate, and
here we specialize to arbitrary commutative rings with 2 a unit.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity
open Set MvPolynomial MachineProofs.CayleyDickson MachineProofs.LoopAlgebras
open MachineProofs.LoopAlgebras.Proofs

variable {R R' A B : Type*} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R' B] {S T : Set A} {n c : ℕ}

theorem Steps.changeRing (h : Steps R S c T) (f : A →+* B)
    (hl : ∀ a : R, ∃ b : R', f (algebraMap R A a) = algebraMap R' B b) :
    Steps R' (f '' S) c (f '' T) := by
  induction h with
  | read h => exact .read (image_mono h)
  | lit a =>
    obtain ⟨b,hb⟩ := hl a
    rw [image_singleton, hb]
    exact .lit b
  | add a b =>
    rw [image_singleton, map_add]
    exact .add (mem_image_of_mem _ a) (mem_image_of_mem _ b)
  | sub a b =>
    rw [image_singleton, map_sub]
    exact .sub (mem_image_of_mem _ a) (mem_image_of_mem _ b)
  | mul a b =>
    rw [image_singleton, map_mul]
    exact .mul (mem_image_of_mem _ a) (mem_image_of_mem _ b)
  | chain _ _ ih ig =>
    rw [image_union] at ig
    exact ih.chain ig
  | mono _ e ih => exact ih.mono e

theorem Steps.onWords (f : Coordinates A n) (h : ∀ i, Steps R S c {f i}) :
    Steps R S (2^n*c) (range f) := by
  simpa [Index] using Steps.tabulate f h

theorem Steps.onNodes (f : Node n → A) (h : ∀ i, Steps R S c {f i}) :
    Steps R S (2^n*c) (range f) := by
  refine (Steps.tabulate f h).mono (Nat.mul_le_mul_right _ ?_)
  rw [Node.card]
  exact Nat.sub_le _ _

theorem butterflies (x : Coordinates A n) :
    Steps R (range x) (n*2^n) (range (hadamard n x)) := by
  induction n with
  | zero => rw [zero_mul,hadamard]; exact .read Subset.rfl
  | succ n ih =>
    have ha : Steps R (range x) (2^n*1) (range (left x + right x)) :=
      .onWords _ (fun i => .add (mem_range_self _) (mem_range_self _))
    have hb : Steps R (range x) (2^n*1) (range (left x - right x)) :=
      .onWords _ (fun i => .sub (mem_range_self _) (mem_range_self _))
    rw [hadamard]
    refine (((ha.thenDo (ih _)).join (hb.thenDo (ih _))).mono (by rw [pow_succ]; exact le_of_eq (by ring))).outputs ?_
    rintro _ ⟨i,rfl⟩
    cases i using Fin.consCases with
    | cons b i =>
      cases b
      · exact Or.inl ⟨i,by simp [pair]⟩
      · exact Or.inr ⟨i,by simp [pair]⟩

abbrev Halves := Localization.Away (2:ℤ)

def halfMap (h2 : IsUnit (2:R)) : Halves →+* R :=
  IsLocalization.Away.lift 2 (g := Int.castRingHom R) (by simpa using h2)

def WalshProgram (n c : ℕ) : Prop :=
  let x : Coordinates (MvPolynomial (Index n) Halves) n := X
  Steps Halves (range x) c (range (hadamard n x))

def walshCost (n : ℕ) : ℕ := sInf {c | WalshProgram n c}

theorem walshCost_le (n : ℕ) : walshCost n ≤ n*2^n :=
  Nat.sInf_le (show WalshProgram n (n*2^n) from butterflies _)

theorem walshCost_works (n : ℕ) : WalshProgram n (walshCost n) :=
  Nat.sInf_mem (s := {c | WalshProgram n c}) ⟨_,butterflies _⟩

theorem map_hadamard (φ : A →+* B) (x : Coordinates A n) :
    φ ∘ hadamard n x = hadamard n (φ ∘ x) := by
  funext i
  simp [hadamard_matrix_entries, hadamardEntry, map_sum, map_prod, apply_ite φ]

theorem walsh_steps (h2 : IsUnit (2:R)) (x : Coordinates A n) :
    Steps R (range x) (walshCost n) (range (hadamard n x)) := by
  let φ := (algebraMap R A).comp (halfMap h2)
  let f := eval₂Hom φ x
  have h : Steps Halves (range X) (walshCost n)
      (range (hadamard n (X : Index n → MvPolynomial (Index n) Halves))) := walshCost_works n
  have ht := h.changeRing (R' := R) f (fun a => ⟨halfMap h2 a, by simp [f,φ]⟩)
  have he : f ∘ X = x := by funext i; simp [f]
  rw [← range_comp, ← range_comp] at ht
  have hu := map_hadamard (n := n) f (X : Index n → MvPolynomial (Index n) Halves)
  rw [he] at hu
  rw [← hu]
  exact ht.weaken (by rw [he])

theorem inverse_walsh_steps (h2 : IsUnit (2:R)) (half : R) (x : Coordinates A n) :
    Steps R (range x) (walshCost n + 2^n) (range ((algebraMap R A half)^n • hadamard n x)) := by
  rw [← map_pow]
  refine (walsh_steps h2 x).thenDo ?_
  rw [← Nat.mul_one (2^n)]
  exact Steps.onWords _ (fun i => (Steps.use (mem_range_self i)).scale (half^n))

/-- Upper-bound input from the fixed prime radix case of the cited
Fourier theorem. All costs below use only the radix 2 specialization. -/
def FourierUpperBound (α C : ℝ) : Prop :=
  ∀ n : ℕ, (walshCost n : ℝ) ≤ C * 2^n * (1+n:ℝ)^α

end CDComplexity
