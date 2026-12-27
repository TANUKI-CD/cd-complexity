import CDComplexity.Walsh.Rectangles
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option

/-!
# Rectangles from the first unequal digit

A letter has h digits in an alphabet of size r. For a fixed letter on
either side there are at most 1 + hr certificates. The two sides of
one certificate can be combined independently.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh.Rectangles
open Finset
open Classical

abbrev Letter (h r : ℕ) := Fin h → Fin r
abbrev Tag (h r : ℕ) := Letter h r × Option (Fin h × Fin r × Fin r)
abbrev Choice (h r : ℕ) := Option (Fin h × Fin r)

variable {h r : ℕ} [NeZero r]

def leading (x : Letter h r) (i : Fin h) : Letter h r := fun j => if j < i then x j else 0

def specifies (x y : Letter h r) (t : Tag h r) : Prop :=
  match t.2 with
  | none => x=t.1 ∧ y=t.1
  | some (i,a,b) => a≠b ∧ x i=a ∧ y i=b ∧ leading x i=t.1 ∧ leading y i=t.1

theorem earlier {x y : Letter h r} {i : Fin h} (he : leading x i = leading y i)
    {j : Fin h} (hj : j < i) : x j = y j := by
  simpa [leading,hj] using congrFun he j

theorem tag_exists (x y : Letter h r) : ∃ t, specifies x y t := by
  by_cases e : x=y
  · exact ⟨(x,none),rfl,e.symm⟩
  let S := univ.filter fun j => x j ≠ y j
  obtain ⟨j,hj⟩ := Function.ne_iff.mp e
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let i := S.min' hs
  have hi : x i ≠ y i := (mem_filter.mp (S.min'_mem hs)).2
  refine ⟨(leading x i,some (i,x i,y i)),hi,rfl,rfl,rfl,?_⟩
  funext j
  by_cases h : j < i
  · have he : x j = y j := by
      by_contra hn
      exact h.not_ge (S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hn⟩))
    simp [leading,h,he]
  · simp [leading,h]

theorem tag_unique {x y : Letter h r} {u v : Tag h r}
    (hu : specifies x y u) (hv : specifies x y v) : u=v := by
  rcases u with ⟨s,_|⟨i,a,b⟩⟩ <;> rcases v with ⟨t,_|⟨j,c,d⟩⟩ <;>
    simp only [specifies] at hu hv
  · rw [←hu.1,←hv.1]
  · obtain ⟨rfl,rfl⟩ := hu
    exact (hv.1 (hv.2.1.symm.trans hv.2.2.1)).elim
  · obtain ⟨rfl,rfl⟩ := hv
    exact (hu.1 (hu.2.1.symm.trans hu.2.2.1)).elim
  · obtain ⟨hab,rfl,rfl,rfl,hs⟩ := hu
    obtain ⟨hcd,rfl,rfl,rfl,ht⟩ := hv
    rcases lt_trichotomy i j with h|h|h
    · exact (hab (earlier ht.symm h)).elim
    · rw [h]
    · exact (hcd (earlier hs.symm h)).elim

def tag (x y : Letter h r) := (tag_exists x y).choose

theorem tag_spec (x y : Letter h r) : specifies x y (tag x y) := (tag_exists x y).choose_spec

theorem tag_eq {x y : Letter h r} {t : Tag h r} : tag x y = t ↔ specifies x y t :=
  ⟨fun e => e ▸ tag_spec x y,tag_unique (tag_spec x y)⟩

theorem tag_cross {x y x' y' : Letter h r} {t : Tag h r}
    (h₁ : tag x y' = t) (h₂ : tag x' y = t) : tag x y = t := by
  rw [tag_eq] at *
  rcases t with ⟨p,_|⟨i,a,b⟩⟩ <;> simp only [specifies] at *
  · exact ⟨h₁.1,h₂.2⟩
  · exact ⟨h₁.1,h₁.2.1,h₂.2.2.1,h₁.2.2.2.1,h₂.2.2.2.2⟩

theorem tag_equal (x y : Letter h r) : (tag x y).2=none ↔ x=y := by
  have hs := tag_spec x y
  cases ht : tag x y with
  | mk p t =>
    rw [ht] at hs
    rcases t with _|⟨i,a,b⟩ <;> simp only [specifies] at hs
    · exact iff_of_true rfl (hs.1.trans hs.2.symm)
    · refine iff_of_false (by simp) ?_
      rintro rfl
      exact hs.1 (hs.2.1.symm.trans hs.2.2.1)

def leftCode (x : Letter h r) : Choice h r → Tag h r
  | none => (x,none)
  | some (i,b) => (leading x i,some (i,x i,b))

def rightCode (y : Letter h r) : Choice h r → Tag h r
  | none => (y,none)
  | some (i,a) => (leading y i,some (i,a,y i))

theorem local_codes (x y : Letter h r) :
    (∃ a, leftCode x a = tag x y) ∧ (∃ b, rightCode y b = tag x y) := by
  have hs := tag_spec x y
  cases ht : tag x y with
  | mk p t =>
    rw [ht] at hs
    rcases t with _|⟨i,a,b⟩ <;> simp only [specifies] at hs
    · exact ⟨⟨none,by simp [leftCode,hs.1]⟩,⟨none,by simp [rightCode,hs.2]⟩⟩
    · exact ⟨⟨some (i,b),by simp [leftCode,hs.2.1,hs.2.2.2.1]⟩,
        ⟨some (i,a),by simp [rightCode,hs.2.2.1,hs.2.2.2.2]⟩⟩

end CDComplexity.Walsh.Rectangles
