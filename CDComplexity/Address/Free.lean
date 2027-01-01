import CDComplexity.Walsh.Binary

/-!
# Reading a free action of a binary vector space

A permutation of the wires is free in the circuit model. If translations
on a second register form a free action, a permutation exchanges these
translations with ordinary bit flips on the vertex register. The choice
of one representative per orbit only determines this permutation.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Walsh Set

variable {D M : Type}

abbrev Bits (D : Type) := D → Bit

@[simp] theorem bit_twice (x : Bit) : x + x = 0 := by
  exact (by decide : ∀ t : Bit, t+t = 0) x

@[simp] theorem bits_twice (x : Bits D) : x + x = 0 := by
  funext i
  exact bit_twice _

@[simp] theorem twice_right (x y : Bits D) : x + y + y = x := by
  rw [add_assoc,bits_twice,add_zero]

structure Free (f : Bits D → M → M) : Prop where
  zero : ∀ s, f 0 s = s
  add : ∀ x y s, f (x+y) s = f x (f y s)
  free : ∀ x s, f x s = s → x = 0

namespace Free
variable {f : Bits D → M → M} (h : Free f)
include h

theorem injective (s : M) : Function.Injective fun x => f x s := by
  intro x y he
  change f x s = f y s at he
  have e : f (x+y) s = s := by rw [h.add,←he,←h.add,bits_twice,h.zero]
  have := h.free _ _ e
  rw [←twice_right x y,this,zero_add]

theorem decoder : ∃ g : M → Bits D, ∀ x s, g (f x s) = g s + x := by
  let orbit (s : M) := range fun x => f x s
  have hn (s : M) : (orbit s).Nonempty := ⟨f 0 s,0,rfl⟩
  have same (x : Bits D) (s : M) : orbit (f x s) = orbit s := by
    ext t
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y+x,h.add _ _ _⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y+x,by dsimp only; rw [←h.add,twice_right]⟩
  let rep (T : Set M) (ht : T.Nonempty) := ht.choose
  have hr (s : M) : ∃ y, f y s = rep (orbit s) (hn s) := (hn s).choose_spec
  choose g hg using hr
  refine ⟨g,fun x s => h.injective (f x s) ?_⟩
  dsimp only
  rw [hg,←h.add,twice_right,hg]
  exact congrArg (fun T : {T : Set M // T.Nonempty} => rep T.val T.property)
    (show (⟨orbit (f x s),hn _⟩ : {T : Set M // T.Nonempty}) = ⟨orbit s,hn s⟩ from
      Subtype.ext (same x s))

/-- The second register has the same size before and after this rearrangement. -/
theorem exchange :
    ∃ e : Equiv.Perm (Bits D × M), ∀ x y s,
      e (y+x,s) = ((e (y,s)).1, f x (e (y,s)).2) := by
  obtain ⟨g,hg⟩ := h.decoder
  let a (p : Bits D × M) := (p.1,f p.1 p.2)
  let b (p : Bits D × M) := (p.1 + g p.2,p.2)
  have ha : Function.Involutive a := by
    intro p
    simp only [a,←h.add,bits_twice,h.zero]
  have hb : Function.Involutive b := by
    intro p
    simp only [b,twice_right]
  refine ⟨ha.toPerm.trans hb.toPerm,?_⟩
  intro x y s
  change (y+x + g (f (y+x) s),f (y+x) s) = (y + g (f y s),f x (f y s))
  rw [add_comm y x,h.add,hg,add_comm (g (f y s)),add_add_add_comm,bits_twice,zero_add]

end Free
end CDComplexity.Address
