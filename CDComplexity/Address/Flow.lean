import CDComplexity.Address.Wiring
import CDComplexity.Address.GridCost
import CDComplexity.Address.MixedCost

/-!
# The neighbor circuit in physical coordinates

The middle map is called once per grid word and physical position.
Both visits to the working registers are just changes of wire indices.
We first compute the effect of a single summand, then add the local
matrix entries for all directions.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Local Finset Classical

variable {A : Type*} [CommRing A] {C D K I J T : Type} {L : ℕ}
  [Fintype C] [Fintype D] [DecidableEq D] [Nonempty D] [Fintype K] [DecidableEq K]

abbrev Position (L : ℕ) (C D K : Type) := Physical L (Memory C D K)
abbrev Panel (A : Type*) (L : ℕ) (C D K T I : Type) [Fintype D] [Fintype K] :=
  Site C D K → Control D K → Position L C D K → T → I → A

variable (p : C ↪ (D → K)) (x : Fin L ↪ (D → K))

def visit (w : Word D K) (z : Control D K) (q : Position L C D K) : Position L C D K :=
  (q.1,advance p z w q.2)

def step (a : C) (i : Fin L) (z : Control D K) (q : Position L C D K) : Position L C D K :=
  (q.1,action p x a z (Pi.single i 1) q.2)

theorem pass_identity (a : C) (i : Fin L) (z : Control D K) (q : Position L C D K)
    (s : Site C D K) (f : Site C D K → Position L C D K → A) :
    (∑ w, (after D K (face p s) w : A) * (flag A (Matches (p a) (x i) w) *
      pass (before D K) (face p) (fun t =>
        f t (visit p w (z + delta (p a)) (visit p w z q))) w)) =
        if s.1 = a then f s (step p x a i z q) else 0 := by
  simp only [pass,mul_sum]
  rw [sum_comm]
  let g (t : Site C D K) (w : Word D K) :=
    if Matches (p a) (x i) w then
      after D K (face p s) w * before D K w (face p t) else 0
  trans ∑ t, (↑(∑ w, g t w) : A) * f t (step p x a i z q)
  · refine sum_congr rfl fun t _ => ?_
    rw [Int.cast_sum,sum_mul]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : Matches (p a) (x i) w
    · simp only [g,ite_eq_left hw,flag_yes hw,one_mul,visit,step,advance_twice p x a z i _ hw,
        Int.cast_mul,mul_assoc]
    · simp [g,hw]
  · simp only [g,isolate]
    by_cases hs : s.1 = a <;> simp [hs]

def load (y : Panel A L C D K T I) (w : Word D K) (q : Position L C D K) :
    Bank A ((D × K) × (D × K) × (D × K)) T I :=
  fun z b k => pass (before D K) (face p) (fun s => y s z (visit p w z q) b k) w

variable [Fintype I] (N : Family (Fin L) I J)

def combine (y : Panel A L C D K T I) (w : Word D K) (q : Position L C D K) :=
  mix N (fun i a => Matches (p a) (x i) w) (fun a => delta (p a)) (load p y w q)

def flow (y : Panel A L C D K T I) : Panel A L C D K T J :=
  fun s z q b j => pass (after D K) id
    (fun w => combine p x N y w (visit p w z q) z b j) (face p s)

theorem flow_eq (y : Panel A L C D K T I) (s : Site C D K) (z : Control D K)
    (q : Position L C D K) (b : T) (j : J) :
    flow p x N y s z q b j =
      ∑ i, ∑ k, flag A (N i k j) * y s (z + delta (p s.1)) (step p x s.1 i z q) b k := by
  rw [flow,pass]
  simp only [id_eq,combine,mix,mul_sum,load]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  have e (a : C) := pass_identity p x a i z q s (fun t r => y t (z + delta (p a)) r b k)
  simp_rw [mul_left_comm _ (flag A (N i k j)),←mul_sum,e]
  simp

end CDComplexity.Address
