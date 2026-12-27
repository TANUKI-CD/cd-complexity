import CDComplexity.Local.Link

/-!
# Expressions for alternating steps

Only the last two sets of marks must be stored. The older positions
form one family of endomorphisms on P. A history h records all past
direction choices, so a coefficient is an original weight or zero.
The roles of the vertex arrays are exchanged after each step.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open MachineProofs.LoopAlgebras Classical

variable {L a b d : ℕ} {P H T : Type} {A : Type*} [CommRing A]

structure State (L a b : ℕ) (P H : Type) where
  X : Slice a b
  Y : Slice a b
  old : Family H P P
  q : H → Fin L
  p : H → Fin L

abbrev Coefs (A : Type*) (L : ℕ) (H : Type) := Index L → Fin L → H → A

namespace State
variable (E : State L a b P H) (κ : Code L a b)

abbrev Space := P × E.X.Full × E.Y.Full

abbrev Fresh (d : ℕ) := P × E.X.Full × E.Y.Full × Block a b d
abbrev Target (d : ℕ) := P × E.X.Full × E.Y.Sub × Block a b (d+1)

def leftMaps (d : ℕ) : Family (Fin L × H) (E.Fresh d) (E.Target d) :=
  fun jh => timesRel (E.old jh.2) (timesRel (slide κ E.X (jh.1,E.q jh.2))
    (up κ E.Y d (E.p jh.2,jh.1)))

def rightMaps (d : ℕ) : Family (Fin L) (E.Fresh d) (E.Target d) :=
  fun i => timesRel Eq (timesRel Eq (up κ E.Y d (i,i)))

def freshData (x : Arrays A L (T × Block a b d) E.Space) : Arrays A L T (E.Fresh d) :=
  fun v t z => x v (t,z.2.2.2) (z.1,z.2.1,z.2.2.1)

def next (d : ℕ) (m : Mask a) : State L a b (P × E.X.Full) (Fin L × H) where
  X := E.Y
  Y := Slice.mark b d m
  old := fun jh => timesRel (fun v u => E.old jh.2 u v) (slide κ E.X (E.q jh.2,jh.1))
  q := fun jh => E.p jh.2
  p := Prod.fst

def nextData (m : Mask a) (x : Arrays A L (T × Block a b d) E.Space) :
    Arrays A L T (E.next κ d m).Space :=
  fun v t z => x v (t,z.2.2) (z.1.1,z.1.2,z.2.1)

def nextCoefs (m : Mask a) (c : Coefs A L H) : Coefs A L (Fin L × H) :=
  fun v i jh => if κ.matches i jh.1 m then c (toggle v i) jh.1 jh.2 else 0

abbrev Start := P × E.X.Sub × E.Y.Full
abbrev Finish := P × E.X.Full × E.Y.Sub

def lastMaps : Family H E.Start E.Finish :=
  fun h => timesRel (E.old h) (close κ E.X E.Y (E.q h,E.p h))

def restrictLeft (i : Fin L) (x : T → E.Space → A) : T → E.Start → A :=
  fun t z => x t (z.1,E.X.emb κ i z.2.1,z.2.2)

def restrictRight (i : Fin L) (y : T → E.Space → A) : T → E.Finish → A :=
  fun t z => y t (z.1,z.2.1,E.Y.emb κ i z.2.2)

variable [Fintype P]

def entry (i : Fin L) (h : H) (f g : E.Space → A) : A :=
  link (E.old h) fun u v =>
    ∑ s, ∑ t, f (u,E.X.emb κ i s,E.Y.emb κ (E.p h) t) *
      g (v,E.X.emb κ (E.q h) s,E.Y.emb κ i t)

variable [Fintype H] [Fintype T]

def value (c : Coefs A L H) (x y : Arrays A L T E.Space) : A :=
  ∑ v, ∑ i, ∑ h, c v i h * ∑ t, E.entry κ i h (x v t) (y (toggle v i) t)

def mainTerm (c : Coefs A L H) (x y : Arrays A L (T × Block a b d) E.Space) : A :=
  centered (E.leftMaps κ d) (E.rightMaps κ d) (fun v jh => c v jh.1 jh.2)
    (E.freshData x) (E.freshData y)

def remainder (m : Mask a) (c : Coefs A L H) (x y : Arrays A L (T × Block a b d) E.Space) : A :=
  (E.next κ d m).value κ (nextCoefs κ m c) (E.nextData κ m y) (E.nextData κ m x)

end State
end CDComplexity.Local
