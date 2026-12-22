module

public import specs.«2609.11588».PackedNonrecursive

/-!
# Nonunit coordinates across one recursive split

Source: `sources/2609.11588/main.tex`, equation
`eq:imaginary-splitting`, the standard-coordinate convention in
Algorithm `alg:multiplication`, and Proposition `prop:workspace`.
The recursive kernel stores only the `2^n-1` nonunit coordinates.
Its doubled split `(u,γ,s)` is an equivalent fixed indexing of
those same coordinates. The layout below records that equivalence
with the exact source addresses, rather than choosing an arbitrary
bijection of finite sets of the same cardinality.

All maps here select addresses or insert zeros. They introduce no
base-ring arithmetic and do not choose variable coefficient representatives.
-/

set_option autoImplicit false

@[expose] public section

namespace MachineProofs.CayleyDickson

universe u
variable {R : Type u} [CommRing R]

/-- One fixed family of exact coordinate equivalences between
the source split `(u,γ,s)` and the nonunit coordinates of each level.
The address law identifies every coordinate with the source basis. -/
structure PackedTowerLayout where
  split : ∀ n : ℕ, SharpBIndex (NonunitIndex n) ≃ NonunitIndex (n + 1)
  address : ∀ (n : ℕ) (o : SharpBIndex (NonunitIndex n)), (split n o).val = sharpBFullIndex n o

/-- Read exactly the nonunit coordinates of a full tower array. -/
def restrictNonunit (n : ℕ) : Coordinates R n →ₗ[R] (NonunitIndex n → R) :=
  LinearMap.pi (fun i => LinearMap.proj i.val)

/-- Insert the stored coordinates and set the whole-unit coordinate
to zero. This gives an imaginary element without invoking a coordinate section. -/
def insertNonunit (n : ℕ) : (NonunitIndex n → R) →ₗ[R] Coordinates R n :=
  LinearMap.pi (fun i => if hi : i = (fun _ => false) then 0 else LinearMap.proj ⟨i, hi⟩)

/-- Relabel the original nonunit array into `(u,γ,s)` by fixed
source addresses. This is the input placement of one kernel step. -/
def splitNonunit (layout : PackedTowerLayout) (n : ℕ) :
    (NonunitIndex (n + 1) → R) →ₗ[R] (SharpBIndex (NonunitIndex n) → R) :=
  LinearMap.pi (fun o => LinearMap.proj (layout.split n o))

/-- Relabel a split result back to the public nonunit array,
with no arithmetic and no extra coordinate representation. -/
def joinNonunit (layout : PackedTowerLayout) (n : ℕ) :
    (SharpBIndex (NonunitIndex n) → R) →ₗ[R] (NonunitIndex (n + 1) → R) :=
  LinearMap.pi (fun i => LinearMap.proj ((layout.split n).symm i))

namespace Statements

/-- Every coordinate in `(u,γ,s)` selects a nonunit full address. -/
abbrev SharpBFullIndexNonzero : Prop := ∀ (n : ℕ) (o : SharpBIndex (NonunitIndex n)),
  sharpBFullIndex n o ≠ (fun _ => false)

/-- The exact fixed layout exists at every level, including the
one-dimensional imaginary base level. No freeness of `S` is involved. -/
abbrev PackedTowerLayoutExists : Prop := Nonempty PackedTowerLayout

/-- Restricting an inserted array recovers every stored entry. -/
abbrev RestrictInsertNonunit : Prop := ∀ (n : ℕ) (x : NonunitIndex n → R),
  restrictNonunit n (insertNonunit n x) = x

/-- Inserting the restricted original array is exactly imaginary
part extraction, including the masked unit coordinate. -/
abbrev InsertRestrictNonunit : Prop := ∀ (n : ℕ) (x : Coordinates R n),
  insertNonunit n (restrictNonunit n x) = imaginaryPart x

/-- Inserted nonunit arrays have zero scalar coordinate. -/
abbrev InsertNonunitRealPart : Prop := ∀ (n : ℕ) (x : NonunitIndex n → R), realPart (insertNonunit n x) = 0

/-- Insertion always produces an imaginary element, even before
the inverse-of-two hypothesis is used to identify all imaginary elements. -/
abbrev InsertNonunitIsImaginary : Prop := ∀ (n : ℕ) (x : NonunitIndex n → R), IsImaginary (insertNonunit n x)

/-- Under the source's inverse-of-two hypothesis every imaginary
element is recovered from its stored nonunit coordinates. -/
abbrev ImaginaryInsertRestrict : Prop := ∀ half : R, half * 2 = 1 →
  ∀ (n : ℕ) (x : Coordinates R n), IsImaginary x → insertNonunit n (restrictNonunit n x) = x

/-- Split and join are inverse fixed linear address selections. -/
abbrev SplitJoinNonunit : Prop := ∀ (layout : PackedTowerLayout) (n : ℕ),
  (∀ x : SharpBIndex (NonunitIndex n) → R, splitNonunit layout n (joinNonunit layout n x) = x) ∧
  (∀ x : NonunitIndex (n + 1) → R, joinNonunit layout n (splitNonunit layout n x) = x)

/-- The exact layout's split of a restricted full array agrees
with the previously proved source-coordinate packing map. -/
abbrev SplitRestrictNonunit : Prop := ∀ (layout : PackedTowerLayout) (n : ℕ) (x : Coordinates R (n + 1)),
  splitNonunit layout n (restrictNonunit (n + 1) x) = packSharp n x

/-- Joining the split result and inserting its zero unit coordinate
is exactly the previously specified source-coordinate unpacking map. -/
abbrev InsertJoinNonunit : Prop := ∀ (layout : PackedTowerLayout) (n : ℕ) (x : SharpBIndex (NonunitIndex n) → R),
  insertNonunit (n + 1) (joinNonunit layout n x) = unpackSharp n x

/-- Splitting an already stored nonunit array and unpacking it
recovers the full array with its zero whole-unit coordinate. -/
abbrev UnpackSplitNonunit : Prop := ∀ (layout : PackedTowerLayout) (n : ℕ) (x : NonunitIndex (n + 1) → R),
  unpackSharp n (splitNonunit layout n x) = insertNonunit (n + 1) x

/-- Equation `eq:imaginary-splitting`: the first lower vector
is exactly its stored nonunit array with a zero unit inserted. -/
abbrev UnpackSharpLeftNonunit : Prop := ∀ (n : ℕ) (x : SharpBIndex (NonunitIndex n) → R),
  left (unpackSharp n x) = insertNonunit n (fun i => x (.inl i))

/-- The second lower vector after removal of its scalar `γ`
is exactly the stored `s` array with a zero unit inserted. -/
abbrev UnpackSharpRightImaginaryNonunit : Prop := ∀ (n : ℕ) (x : SharpBIndex (NonunitIndex n) → R),
  imaginaryPart (right (unpackSharp n x)) = insertNonunit n (fun i => x (.inr (.inr i)))

end Statements
end MachineProofs.CayleyDickson
