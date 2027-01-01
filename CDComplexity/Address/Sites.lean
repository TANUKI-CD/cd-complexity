import CDComplexity.Address.Patterns

/-!
# Packing grid inputs

A site consists of one pattern of marked slots and an arbitrary
ordinary letter at each unmarked slot. Both the input and output
wiring can recover the site from its word.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Classical Fintype

variable {C D K : Type}

def mark (K : Type) : Letter K := some none

def Off (a : D → K) := {s : D × K // ¬ On a s}

instance (a : D → K) [Fintype D] [Fintype K] : Fintype (Off a) :=
  inferInstanceAs (Fintype {s : D × K // ¬ On a s})

def selected (a : D → K) : D ≃ {s : D × K // On a s} where
  toFun i := ⟨slot a i,rfl⟩
  invFun s := s.val.1
  left_inv _ := rfl
  right_inv s := Subtype.ext (Prod.ext rfl s.property.symm)

variable [Fintype D] [Fintype K]

abbrev Spare (D K : Type) [Fintype D] [Fintype K] := Fin (card (D × K) - card D)

theorem card_off (a : D → K) : card (Off a) = card (Spare D K) := by
  rw [card_fin]
  exact (Fintype.card_subtype_compl (On a)).trans (by rw [card_congr (selected a).symm])

def spare (a : D → K) := Fintype.equivOfCardEq (card_off a)

abbrev Site (C D K : Type) [Fintype D] [Fintype K] := C × (Spare D K → K)

def line (a : D → K) (t : Spare D K → K) : Word D K := fun s =>
  if h : On a s then mark K else star (t (spare a ⟨s,h⟩))

variable {s : D × K} {a : D → K} {t u : Spare D K → K}

theorem line_on (h : On a s) : line a t s = mark K := by rw [line,dite_eq_left h]

theorem line_off (h : ¬ On a s) : line a t s = star (t (spare a ⟨s,h⟩)) := by
  rw [line,dite_eq_right h]

theorem line_slot (a : D → K) (t : Spare D K → K) (i : D) :
    line a t (slot a i) = mark K := line_on rfl

theorem line_ext (h : ∀ s, ¬ On a s → line a t s = line a u s) : t = u := by
  funext i
  obtain ⟨q,rfl⟩ := (spare a).surjective i
  have he := h q.val q.property
  rw [line_off q.property,line_off q.property] at he
  exact Option.some.inj (Option.some.inj he)

end CDComplexity.Address
