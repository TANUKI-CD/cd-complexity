import OpenTanuki.Complexity.StraightLine
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Module.Pi

/-!
# Linear parts of arithmetic circuits

A row records the coefficients of a linear form. In each state we keep
all scalar multiples of each individual available row, as permitted by
the input coefficients and output convention of Section 2. One gate
adds two such rows. No linear span operation is free.

To track both the constant and the linear part, run the original program
in the square-zero extension of a field by the space of rows. This also
performs a change of coefficients and input restriction in the same pass.
-/

set_option autoImplicit false

namespace CDComplexity
open OpenTanuki.StraightLine TrivSqZeroExt

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- The rows selectable before any gates have been used. -/
def inputRows (F : Type*) [Field F] (ι : Type*) [DecidableEq ι] : Set (ι → F) :=
  {u | u = 0 ∨ ∃ (i : ι) (a : F), u = a • Pi.single i 1}

/-- Exactly `s` two-input gates, retaining all previously available values. -/
inductive LinearCircuit (F : Type*) [Field F] (ι : Type*) [DecidableEq ι] :
    ℕ → Set (ι → F) → Prop
  | input : LinearCircuit F ι 0 (inputRows F ι)
  | gate {s : ℕ} {S : Set (ι → F)} {u v : ι → F} :
      LinearCircuit F ι s S → u ∈ S → v ∈ S →
      LinearCircuit F ι (s+1) (S ∪ {w | ∃ c : F, w = c • (u+v)})

namespace LinearCircuit

variable {s : ℕ} {S : Set (ι → F)}

theorem zero_mem (C : LinearCircuit F ι s S) : 0 ∈ S := by
  induction C with
  | input => exact Or.inl rfl
  | gate _ _ _ ih => exact Or.inl ih

theorem scale (C : LinearCircuit F ι s S) (a : F) {u : ι → F} (hu : u ∈ S) :
    a • u ∈ S := by
  induction C generalizing u with
  | input =>
    rcases hu with rfl | ⟨i,b,rfl⟩
    · exact Or.inl (smul_zero _)
    · exact Or.inr ⟨i,a*b, (mul_smul _ _ _).symm⟩
  | gate _ _ _ ih =>
    rcases hu with h | ⟨b,rfl⟩
    · exact Or.inl (ih h)
    · exact Or.inr ⟨a*b,(mul_smul _ _ _).symm⟩

theorem combine (C : LinearCircuit F ι s S) {u v : ι → F} (hu : u ∈ S) (hv : v ∈ S)
    (a b : F) : ∃ T, LinearCircuit F ι (s+1) T ∧ S ⊆ T ∧ a • u + b • v ∈ T :=
  ⟨_, C.gate (C.scale a hu) (C.scale b hv), Set.subset_union_left,
    Or.inr ⟨1,(one_smul _ _).symm⟩⟩

end LinearCircuit

/-- First-order Taylor data with all input directions recorded at once. -/
abbrev Jet (F : Type*) (ι : Type*) := TrivSqZeroExt F (ι → F)

variable {R : Type*} [CommRing R] [Algebra R F]
variable {d m s : ℕ}

private theorem extend_linear {S : Set (ι → F)} (C : LinearCircuit F ι s S)
    (x : Fin m → Jet F ι) (hx : ∀ i, (x i).snd ∈ S) (ins : Instr R m) :
    ∃ t T, t ≤ s + ins.cost Costs.total ∧ LinearCircuit F ι t T ∧ S ⊆ T ∧
      (ins.eval x).snd ∈ T := by
  cases ins with
  | const c =>
    exact ⟨s, S, le_rfl, C, Set.Subset.rfl, C.zero_mem⟩
  | smul c i =>
    refine ⟨s, S, Nat.le_add_right _ _, C, Set.Subset.rfl, ?_⟩
    simpa only [Instr.eval, snd_smul, algebraMap_smul] using C.scale (algebraMap R F c) (hx i)
  | add i j =>
    obtain ⟨T,hT,hsub,h⟩ := C.combine (hx i) (hx j) 1 1
    exact ⟨_,T,le_rfl,hT,hsub,by simpa [Instr.eval] using h⟩
  | sub i j =>
    obtain ⟨T,hT,hsub,h⟩ := C.combine (hx i) (hx j) 1 (-1)
    exact ⟨_,T,le_rfl,hT,hsub,by simpa [Instr.eval, sub_eq_add_neg] using h⟩
  | mul i j =>
    obtain ⟨T,hT,hsub,h⟩ := C.combine (hx j) (hx i) (x i).fst (x j).fst
    exact ⟨_,T,le_rfl,hT,hsub,by simpa only [Instr.eval, snd_mul, op_smul_eq_smul] using h⟩

/-- Lemma 3.3, allowing input variables to be replaced by constants or
scaled inputs. All wires of the arithmetic program are covered by one
linear circuit, even if the program mixes several batches. -/
theorem linear_parts (P : Program R d m) (x : Fin d → Jet F ι)
    (hx : ∀ i, (x i).snd ∈ inputRows F ι) :
    ∃ s S, s ≤ P.cost Costs.total ∧ LinearCircuit F ι s S ∧
      ∀ i, (P.run x i).snd ∈ S := by
  induction P with
  | input => exact ⟨0, _, le_rfl, .input, hx⟩
  | step prev ins ih =>
    obtain ⟨s,S,hs,C,h⟩ := ih
    obtain ⟨t,T,ht,D,hsub,hlast⟩ := extend_linear C _ h ins
    refine ⟨t,T,ht.trans (Nat.add_le_add_right hs _),D,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Program.run, Fin.snoc_last] using hlast
    | cast j => simpa only [Program.run, Fin.snoc_castSucc] using hsub (h j)

end CDComplexity
