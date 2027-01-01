import CDComplexity.Address.Motion

/-!
# One selected slot per row

A pattern a specifies the slot (i,a i) in each row i. Its translation
flips triples with all three slots selected. We track the working bits
changed by visiting a middle word before and after that translation.
Only the letters at the selected slots can affect the net movement.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Walsh Classical

abbrev Letter (K : Type) := Option (Option K)
abbrev Word (D K : Type) := D × K → Letter K
abbrev Control (D K : Type) := Trace (D × K)

def star {K : Type} (k : K) : Letter K := some (some k)

variable {D K : Type} [DecidableEq K]

def slot (a : D → K) (i : D) : D × K := (i,a i)

def On (a : D → K) (s : D × K) : Prop := s.2 = a s.1

def Matches (a x : D → K) (w : Word D K) : Prop := ∀ i, w (slot a i) = star (x i)

def traceAt (c : D → K) (z : Control D K) : Trace D :=
  fun ijk => z (slot c ijk.1,slot c ijk.2.1,slot c ijk.2.2)

def delta (a : D → K) : Control D K :=
  fun t => if On a t.1 ∧ On a t.2.1 ∧ On a t.2.2 then 1 else 0

variable {a c x : D → K} {w : Word D K} {i k : D} (z : Control D K)

omit [DecidableEq K] in
theorem trace_active (a : D → K) (t) :
    traceAt a (z + delta a) t = traceAt a z t + 1 := by
  simp [traceAt,delta,On,slot]

omit [DecidableEq K] in
theorem trace_missed (h : c k ≠ a k) (i j : D) :
    traceAt c (z + delta a) (i,j,k) = traceAt c z (i,j,k) := by
  simp [traceAt,delta,On,slot,h]

omit [DecidableEq K] in
theorem trace_outside (h : c i ≠ a i) (j k : D) :
    traceAt c (z + delta a) (i,j,k) = traceAt c z (i,j,k) ∧
    traceAt c (z + delta a) (j,i,k) = traceAt c z (j,i,k) := by
  simp [traceAt,delta,On,slot,h]

variable [Nonempty D] {S : Finset D} {l : Trace D}

def move (c : D → K) (w : Word D K) (v : Trace D) (S : Finset D) (l : Trace D) : Block D K :=
  fun p => enabled S l v p.1 * if w (slot c p.1) = star p.2 then 1 else 0

theorem move_match (hw : Matches a x w) (v : Trace D) (S : Finset D) (l : Trace D) :
    move a w v S l = write (enabled S l v) x := by
  funext ⟨i,t⟩
  simp [move,write,hw i,star]

theorem move_zero {v : Trace D} (h : enabled S l v = 0) :
    move c w v S l = 0 := by
  funext p
  simp [move,h]

theorem move_active (a : D → K) (w : Word D K) (S : Finset D) (l : Trace D) :
    move a w (traceAt a (z + delta a)) S l = move a w (traceAt a z) S l := by
  funext p
  rw [move,move,(complement (l := l) (S := S) (trace_active z a)).1]

def leftover (a c x : D → K) (z : Control D K) (S : Finset D) (l : Trace D) : Block D K :=
  write (enabled S l (traceAt c z) + enabled S l (traceAt c (z + delta a))) x

theorem leftover_active (a x : D → K) :
    leftover a a x z = 0 := by
  funext S l p
  simp only [leftover,(complement (S := S) (l := l) (trace_active z a)).1,bits_twice]
  simp [write]

theorem move_sum (hw : Matches a x w) (c : D → K) (S : Finset D) (l : Trace D) :
    move c w (traceAt c z) S l + move c w (traceAt c (z + delta a)) S l =
    leftover a c x z S l := by
  funext ⟨i,t⟩
  simp only [move,leftover,write,Pi.add_apply,←add_mul]
  by_cases h : c i = a i
  · have he : slot c i = slot a i := by rw [slot,slot,h]
    simp [he,hw i,star]
  · rw [enabled_eq (S := S) (l := l) (trace_outside z h),bit_twice,zero_mul,zero_mul]

end CDComplexity.Address
