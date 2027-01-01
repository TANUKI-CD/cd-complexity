import CDComplexity.Address.Patterns

/-!
# The contribution of a single label

In the reverse orientation a flip adds the change of the monomial
to the shared register. In the selected pattern the same working bits
flip twice and exactly one orientation contributes. Everywhere else
we can use one orientation at both endpoints and telescope.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Walsh Classical

variable {D K : Type} [Nonempty D]

def bump (S : Finset D) (t : D → K) (l v : Trace D) (u r : Block D K) :=
  if Back S l v then changeAt S t u r else 0

def correction (S : Finset D) (t : D → K) (l v v' : Trace D) (u : Block D K) :=
  if Back S l v ∨ Back S l v' then monoAt S t u else 0

variable [DecidableEq K] {S : Finset D} {l v v' : Trace D}
  {a c x : D → K} {w : Word D K} (z : Control D K)

theorem inactive_bump (t : D → K) (u : Block D K)
    (h₁ : Back S l v' → Back S l v ∨ enabled S l v = 0)
    (h₂ : Back S l v → Back S l v' ∨ enabled S l v' = 0) :
    let r := move c w v S l
    let r' := move c w v' S l
    bump S t l v u r + bump S t l v' (u+r) r' =
      correction S t l v v' u + correction S t l v v' (u + (r+r')) := by
  intro r r'
  by_cases ha : Back S l v ∨ Back S l v'
  · have h : bump S t l v u r = changeAt S t u r := by
      by_cases hb : Back S l v
      · rw [bump,ite_eq_left hb]
      · have hz := (h₁ (ha.resolve_left hb)).resolve_left hb
        simp [bump,hb,r,move_zero hz]
    have h' : bump S t l v' (u+r) r' = changeAt S t (u+r) r' := by
      by_cases hb : Back S l v'
      · rw [bump,ite_eq_left hb]
      · have hz := (h₂ (ha.resolve_right hb)).resolve_left hb
        simp [bump,hb,r',move_zero hz]
    rw [h,h',change_add,correction,correction,ite_eq_left ha,ite_eq_left ha]
    rfl
  · obtain ⟨h,h'⟩ := not_or.mp ha
    simp [bump,correction,h,h']

theorem active_bump (hw : Matches a x w) (t : D → K) (S : Finset D) (l : Trace D)
    (u : Block D K) :
    let v := traceAt a z
    let v' := traceAt a (z + delta a)
    let r := move a w v S l
    let r' := move a w v' S l
    bump S t l v u r + bump S t l v' (u+r) r' =
      changeAt S t u (write (enabled S l v) x) := by
  dsimp only
  rw [move_active,move_match hw]
  obtain ⟨_,h|h⟩ := complement (l := l) (S := S) (trace_active z a)
  · by_cases hb : Back S l (traceAt a (z + delta a))
    · simp only [bump,h,hb,not_true_eq_false,ite_false,ite_true,zero_add,changeAt,
        twice_right]
      exact add_comm ..
    · simp [bump,h,hb]
  · have he : write (enabled S l (traceAt a z)) x = 0 := by funext p;simp [write,h]
    simp [bump,he]

theorem crossing (hw : Matches a x w) (c t : D → K) (S : Finset D) (l : Trace D)
    (u : Block D K) :
    let v := traceAt c z
    let v' := traceAt c (z + delta a)
    let r := move c w v S l
    let r' := move c w v' S l
    bump S t l v u r + bump S t l v' (u+r) r' =
      (correction S t l v v' u + correction S t l v v' (u + leftover a c x z S l)) +
      if c = a then changeAt S t u (write (enabled S l v) x) else 0 := by
  dsimp only
  by_cases hc : c = a
  · subst c
    rw [ite_eq_left rfl,leftover_active,Pi.zero_apply,Pi.zero_apply,add_zero,bit_twice,zero_add]
    exact active_bump z hw t S l u
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp hc
    rw [ite_eq_right hc,add_zero,←move_sum z hw]
    exact inactive_bump t u (missed (fun i j => (trace_missed z hk i j).symm))
      (missed (trace_missed z hk))

end CDComplexity.Address
