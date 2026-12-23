module

public import OctonionRank.RankTwenty.ExchangePair

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

open Numerical Filter Cone

namespace Board

variable {X ι α : Type*} {B : Cone F (Degrees ι) X σ}
  {a : Basis α F E} {x : X} {g h : Degrees ι} {b c : ℤ}
  {M : Pieces F (Degrees (More (More ι))) ((X × E) × E → V)}
  {P Q : System ((B.wide a).wide a) V}


def swaps (d : Γ) : List Γ → Edge Γ × Edge Γ → Edge Γ × Edge Γ
  | [],A => A
  | g::l,A => swaps d l (oneSwap (g+d) A)

def moveBoth (A : Edge Γ × Edge Γ) (g : Γ) (r : ℤ) :=
  (Edge.shift A.1 g r (-r), Edge.shift A.2 g r (-r))

theorem move_zero (A : Edge Γ × Edge Γ) : moveBoth A 0 0 = A := by
  simp only [moveBoth,neg_zero,zero_shift]

theorem move_add (A : Edge Γ × Edge Γ) (g h : Γ) (r s : ℤ) :
    moveBoth (moveBoth A g r) h s = moveBoth A (h+g) (s+r) := by
  simp only [moveBoth,shift_twice,neg_add]

theorem swap_move (A : Edge Γ × Edge Γ) (g h : Γ) (r : ℤ) :
    oneSwap g (moveBoth A h r) = moveBoth (oneSwap g A) h r := by
  simp only [oneSwap,moveBoth,shift_twice,add_comm]

theorem two_swaps (A : Edge Γ × Edge Γ) (g h : Γ) :
    oneSwap g (oneSwap h A) = moveBoth A (g+h) 1 := by
  simp [oneSwap,moveBoth,shift_twice]

theorem swaps_move (d : Γ) (l : List Γ) (A : Edge Γ × Edge Γ) (g : Γ) (r : ℤ) :
    swaps d l (moveBoth A g r) = moveBoth (swaps d l A) g r := by
  induction l generalizing A with
  | nil => rfl
  | cons h l ih => rw [swaps,swap_move,ih,swaps]

theorem swaps_even (d : Γ) (l : List Γ) (A : Edge Γ × Edge Γ) (n : ℕ)
    (hn : l.length = 2*n) :
    swaps d l A = moveBoth A (l.sum + l.length • d) n := by
  induction n generalizing l with
  | zero =>
    have hz : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [swaps,move_zero]
  | succ n ih =>
    match l with
    | [] => simp at hn
    | [_] => simp at hn; omega
    | g::h::l =>
      simp only [List.length_cons] at hn
      rw [swaps,swaps,two_swaps,swaps_move,ih l (by omega),move_add]
      simp only [List.sum_cons,List.length_cons,add_smul,one_smul,Nat.cast_add,Nat.cast_one]
      congr 1 <;> abel

theorem swaps_fifteen (d : Γ) (l : List Γ) (A : Edge Γ × Edge Γ)
    (hn : l.length = 15) :
    swaps d l A =
      (Edge.shift A.2 (l.sum + 15 • d) 8 (-7),Edge.shift A.1 (l.sum + 15 • d) 7 (-8)) := by
  match l with
  | [] => contradiction
  | g::l =>
    have he : l.length = 14 := by simp at hn; omega
    rw [swaps,swaps_even _ _ _ 7 he]
    simp only [moveBoth,oneSwap,shift_twice,he,List.sum_cons]
    norm_num
    constructor <;> congr 1 <;> abel

end Board

end
end OctonionRank.RankTwenty.Hilbert
