module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card

/-!
# Finite normal subloops and their quotient fibers

Source: de Barros, *Loop Rings of I.P. Loops* (1994),
Proposition 3.1, preserved in `sources/literature/DeBarros1994/paper.pdf`.
This proposition applies to arbitrary loops, not only I.P. loops.

The normal subloop N is represented by the identity fiber of its
natural quotient epimorphism q : L → L/N. Both L and L/N have the
loop division laws. The finite list `kernel` is exactly N. This is
the quotient-map formulation of a finite normal subloop, with no
associativity, centrality, or finiteness assumption on L.

Fibers are defined by translating N by a chosen representative.
The statements below prove that these are the actual fibers, have
cardinality |N|, and are permuted by left and right translations.
These are the facts needed for de Barros's averaging argument.
-/

set_option autoImplicit false

@[expose] public section

open Classical

namespace MachineProofs.LoopAlgebras

universe u v

/-- The defining division property of a loop: every left and
right translation is bijective. A two-sided unit is supplied
separately by `MulOneClass`; associativity is not required. -/
def HasLoopDivision (L : Type u) [Mul L] : Prop :=
  ∀ a : L, Function.Bijective (fun b => a * b) ∧ Function.Bijective (fun b => b * a)

/-- The data of the finite normal subloop and its natural quotient
used in Proposition 3.1. The identity fiber is exactly the given
finite N, rather than a chosen subset of that fiber. -/
structure FiniteNormalQuotient (L : Type u) (Q : Type v) [MulOneClass L] [MulOneClass Q] where
  /-- The natural quotient map q : L → L/N. -/
  quotient : L →* Q
  /-- Every quotient coset has a representative. -/
  onto : Function.Surjective quotient
  /-- The loop division laws in L. -/
  source_division : HasLoopDivision L
  /-- The loop division laws in L/N. -/
  quotient_division : HasLoopDivision Q
  /-- The finite normal subloop N. -/
  kernel : Finset L
  /-- N is exactly the identity coset of the quotient map. -/
  mem_kernel : ∀ a : L, a ∈ kernel ↔ quotient a = 1

variable {L : Type u} {Q : Type v} [MulOneClass L] [MulOneClass Q]

/-- An arbitrary representative of each quotient coset; the
averaging map will be independent of this choice. -/
noncomputable def normalQuotientRepresentative (D : FiniteNormalQuotient L Q) (t : Q) : L :=
  Classical.choose (D.onto t)

/-- The finite coset represented by t, as the image of N under
left multiplication by the chosen representative. Its equality
with the actual q-fiber is proved below. -/
noncomputable def normalQuotientFiber (D : FiniteNormalQuotient L Q) (t : Q) : Finset L := by
  classical
  exact D.kernel.image (fun n => normalQuotientRepresentative D t * n)

namespace Statements

/-- N contains the unit, so its cardinality is positive. -/
abbrev NormalQuotientKernelOne : Prop := ∀ D : FiniteNormalQuotient L Q, (1 : L) ∈ D.kernel

/-- The identity fiber is closed under the original loop product. -/
abbrev NormalQuotientKernelMultiply : Prop := ∀ (D : FiniteNormalQuotient L Q) (a b : L),
  a ∈ D.kernel → b ∈ D.kernel → a * b ∈ D.kernel

/-- The chosen element really represents its quotient coset. -/
abbrev NormalQuotientRepresentativeMap : Prop := ∀ (D : FiniteNormalQuotient L Q) (t : Q),
  D.quotient (normalQuotientRepresentative D t) = t

/-- The finite coset is exactly the actual fiber, with neither
missing representatives nor additional elements. -/
abbrev NormalQuotientFiberMembership : Prop := ∀ (D : FiniteNormalQuotient L Q) (t : Q) (a : L),
  a ∈ normalQuotientFiber D t ↔ D.quotient a = t

/-- Every coset has precisely |N| elements, including when L
and its quotient are infinite. -/
abbrev NormalQuotientFiberCard : Prop := ∀ (D : FiniteNormalQuotient L Q) (t : Q),
  (normalQuotientFiber D t).card = D.kernel.card

/-- Left translation carries a coset bijectively to the
coset of the product, the first normality identity in de Barros. -/
abbrev NormalQuotientFiberLeft : Prop := ∀ (D : FiniteNormalQuotient L Q) (a : L) (t : Q),
  (normalQuotientFiber D t).image (fun b => a * b) = normalQuotientFiber D (D.quotient a * t)

/-- The corresponding right-translation normality identity. -/
abbrev NormalQuotientFiberRight : Prop := ∀ (D : FiniteNormalQuotient L Q) (a : L) (t : Q),
  (normalQuotientFiber D t).image (fun b => b * a) = normalQuotientFiber D (t * D.quotient a)

/-- Both left and right cosets aN and Na are the identity
fiber translated to the actual quotient class q(a). -/
abbrev NormalQuotientCosets : Prop := ∀ (D : FiniteNormalQuotient L Q) (a : L),
  D.kernel.image (fun n => a * n) = normalQuotientFiber D (D.quotient a) ∧
    D.kernel.image (fun n => n * a) = normalQuotientFiber D (D.quotient a)

/-- The positive integer inverted in Proposition 3.1. -/
abbrev NormalQuotientKernelCardPositive : Prop := ∀ D : FiniteNormalQuotient L Q, 0 < D.kernel.card

end Statements
end MachineProofs.LoopAlgebras
