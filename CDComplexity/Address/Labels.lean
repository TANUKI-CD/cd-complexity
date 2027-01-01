import CDComplexity.Address.Free
import Mathlib.Data.Fintype.Powerset

/-!
# Local tests on triples of slots

At a chosen pattern the translation changes every test bit. At any
other pattern there is a missed row. Together with two candidate
rows this gives an unchanged bit tested by both. Thus two different
orientations can never occur across the translation at such a pattern.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Walsh Finset Classical

abbrev Trace (D : Type) := Bits (D × D × D)

variable {D : Type} [DecidableEq D] [Nonempty D]

def first (S : Finset D) : D := if h : S.Nonempty then h.choose else Classical.arbitrary D

omit [DecidableEq D] in
theorem first_mem {S : Finset D} (h : S.Nonempty) : first S ∈ S := by
  rw [first,dite_eq_left h]
  exact h.choose_spec

def pivot (S : Finset D) := (first S,first S,first S)

/-- One label from a complementary pair, extended by zero. -/
def label (S : Finset D) (v : Trace D) : Trace D := fun p =>
  if p.1 ∈ S ∧ p.2.1 ∈ S then v p + v (pivot S) else 0

def Valid (S : Finset D) (l : Trace D) : Prop :=
  l (pivot S) = 0 ∧ ∀ i j k, ¬ (i ∈ S ∧ j ∈ S) → l (i,j,k) = 0

def Hits (S : Finset D) (l v : Trace D) (i : D) (o : Bit) : Prop :=
  i ∈ S ∧ Valid S l ∧ ∀ j ∈ S, ∀ k,
    v (i,j,k) = l (i,j,k) + o ∧ v (j,i,k) = l (j,i,k) + o

def enabled (S : Finset D) (l v : Trace D) : Bits D :=
  fun i => if ∃ o, Hits S l v i o then 1 else 0

def Back (S : Finset D) (l v : Trace D) : Prop := ∃ i, Hits S l v i 1

variable {S : Finset D} {l v w : Trace D} {i j : D} {o p : Bit}

omit [DecidableEq D] in
theorem Hits.same (h : Hits S l v i o) (g : Hits S l w j p)
    {k : D} (he : v (i,j,k) = w (i,j,k)) : o = p :=
  add_left_cancel (((h.2.2 j g.1 k).1.symm.trans he).trans (g.2.2 i h.1 k).2)

omit [DecidableEq D] in
theorem Hits.back (h : Hits S l v i o) : Back S l v ↔ o = 1 :=
  ⟨fun ⟨_,g⟩ => h.same g (k := i) rfl,fun he => ⟨i,he ▸ h⟩⟩

omit [DecidableEq D] in
theorem Hits.unique (h : Hits S l v i o) (g : Hits S l v j p) : o = p :=
  h.same g (k := i) rfl

theorem hits_label (v : Trace D) (hi : i ∈ S) : Hits S (label S v) v i (v (pivot S)) := by
  refine ⟨hi,⟨?_,?_⟩,?_⟩
  · simp [label,pivot,first_mem (show S.Nonempty from ⟨i,hi⟩)]
  · intro j k t ht
    simp only [label,ite_eq_right ht]
  · intro j hj k
    simp only [label,hi,hj,and_self,ite_true,add_assoc,bit_twice,add_zero]

theorem full (hs : S.Nonempty) (v l : Trace D) :
    (∀ i ∈ S, ∃ o, Hits S l v i o) ↔ l = label S v := by
  refine ⟨fun h => ?_,by rintro rfl i hi;exact ⟨_,hits_label v hi⟩⟩
  obtain ⟨o,ho⟩ := h (first S) (first_mem hs)
  have he : v (pivot S) = o := by
    exact ((ho.2.2 _ ho.1 (first S)).1.trans (congrArg (· + o) ho.2.1.1)).trans (zero_add o)
  funext ⟨i,j,k⟩
  by_cases hij : i ∈ S ∧ j ∈ S
  · obtain ⟨p,hp⟩ := h i hij.1
    simp only [label,ite_eq_left hij,(hp.2.2 j hij.2 k).1,hp.unique ho,he,add_assoc,bit_twice,add_zero]
  · rw [ho.2.1.2 i j k hij]
    exact (ite_eq_right hij).symm

theorem enabled_total [Fintype D] (hs : S.Nonempty) (v : Trace D) :
    (∑ l, ∏ i ∈ S, enabled S l v i) = 1 := by
  simp only [enabled,prod_boole,full hs v]
  simp

omit [DecidableEq D] in
/-- A complemented trace reverses the orientation of every enabled row. -/
theorem hits_complement (he : ∀ t, w t = v t + 1) :
    Hits S l w i (o+1) ↔ Hits S l v i o := by
  simp only [Hits,he,←add_assoc,add_left_inj]

omit [DecidableEq D] in
theorem complement (he : ∀ t, w t = v t + 1) :
    enabled S l w = enabled S l v ∧
    ((Back S l v ↔ ¬ Back S l w) ∨ enabled S l v = 0) := by
  have h (i : D) : (∃ o, Hits S l w i o) ↔ ∃ o, Hits S l v i o := by
    constructor
    · rintro ⟨q,hq⟩
      refine ⟨q+1,(hits_complement he).mp ?_⟩
      rwa [add_assoc,bit_twice,add_zero]
    · rintro ⟨q,hq⟩
      exact ⟨_,(hits_complement he).mpr hq⟩
  refine ⟨by funext i;simp only [enabled,h],?_⟩
  by_cases ht : ∃ i o, Hits S l v i o
  · obtain ⟨j,q,hq⟩ := ht
    left
    rw [hq.back,((hits_complement he).mpr hq).back]
    exact (by decide : ∀ x : Bit, x = 1 ↔ ¬ x+1 = 1) q
  · right
    funext i
    exact ite_eq_right (fun hi => ht ⟨i,hi⟩)

omit [DecidableEq D] in
/-- If one whole slice is unchanged, one orientation works at both ends.
An endpoint with no enabled rows imposes no condition. -/
theorem missed {k : D} (he : ∀ i j, v (i,j,k) = w (i,j,k)) :
    (Back S l w → Back S l v ∨ enabled S l v = 0) := by
  rintro ⟨j,g⟩
  by_cases h : ∃ i o, Hits S l v i o
  · obtain ⟨i,o,h⟩ := h
    exact Or.inl (h.back.mpr (h.same g (he _ _)))
  · right
    funext i
    exact ite_eq_right (fun hi => h ⟨i,hi⟩)

omit [DecidableEq D] in
theorem enabled_eq (he : ∀ j k, v (i,j,k) = w (i,j,k) ∧ v (j,i,k) = w (j,i,k)) :
    enabled S l v i = enabled S l w i := by
  have h : (∃ o, Hits S l v i o) ↔ (∃ o, Hits S l w i o) := by
    simp only [Hits,fun j k => (he j k).1,fun j k => (he j k).2]
  simp only [enabled,h]

end CDComplexity.Address
