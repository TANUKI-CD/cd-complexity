import CDComplexity.SmallPower.Paired

/-!
# Evaluating an alternating state with a longer code

The state, its spaces, data reindexing, coefficients and pairings
are those of Local.State. The maps here use the new letters and
masks, so the number of allowed collisions can increase with the
fixed code length.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (State Slice Coefs timesRel Family Arrays Block centered link)
open MachineProofs.LoopAlgebras Classical

variable {L a b d : ℕ} {P H T : Type} {A : Type*} [CommRing A]

namespace Code
variable (κ : Code L a b) (E : State L a b P H)

def leftMaps (d : ℕ) : Family (Fin L × H) (E.Fresh d) (E.Target d) :=
  fun jh => timesRel (E.old jh.2) (timesRel (slide κ E.X (jh.1,E.q jh.2))
    (up κ E.Y d (E.p jh.2,jh.1)))

def rightMaps (d : ℕ) : Family (Fin L) (E.Fresh d) (E.Target d) :=
  fun i => timesRel Eq (timesRel Eq (up κ E.Y d (i,i)))

def next (d : ℕ) (m : Mask a) : State L a b (P × E.X.Full) (Fin L × H) where
  X := E.Y
  Y := mark b d m
  old := fun jh => timesRel (fun v u => E.old jh.2 u v) (slide κ E.X (E.q jh.2,jh.1))
  q := fun jh => E.p jh.2
  p := Prod.fst

def nextData (m : Mask a) (x : Arrays A L (T × Block a b d) E.Space) :
    Arrays A L T (κ.next E d m).Space :=
  fun v t z => x v (t,z.2.2) (z.1.1,z.1.2,z.2.1)

def nextCoefs (m : Mask a) (c : Coefs A L H) : Coefs A L (Fin L × H) :=
  fun v i jh => if κ.matches i jh.1 m then c (toggle v i) jh.1 jh.2 else 0

def lastMaps : Family H E.Start E.Finish :=
  fun h => timesRel (E.old h) (close κ E.X E.Y (E.q h,E.p h))

def restrictLeft (i : Fin L) (x : T → E.Space → A) : T → E.Start → A :=
  fun t z => x t (z.1,κ.emb E.X i z.2.1,z.2.2)

def restrictRight (i : Fin L) (y : T → E.Space → A) : T → E.Finish → A :=
  fun t z => y t (z.1,z.2.1,κ.emb E.Y i z.2.2)

variable [Fintype P]

def entry (i : Fin L) (h : H) (f g : E.Space → A) : A :=
  link (E.old h) fun u v =>
    ∑ s, ∑ t, f (u,κ.emb E.X i s,κ.emb E.Y (E.p h) t) *
      g (v,κ.emb E.X (E.q h) s,κ.emb E.Y i t)

variable [Fintype H] [Fintype T]

def value (c : Coefs A L H) (x y : Arrays A L T E.Space) : A :=
  ∑ v, ∑ i, ∑ h, c v i h * ∑ t, κ.entry E i h (x v t) (y (toggle v i) t)

def mainTerm (c : Coefs A L H) (x y : Arrays A L (T × Block a b d) E.Space) : A :=
  centered (κ.leftMaps E d) (κ.rightMaps E d) (fun v jh => c v jh.1 jh.2)
    (E.freshData x) (E.freshData y)

def remainder (m : Mask a) (c : Coefs A L H) (x y : Arrays A L (T × Block a b d) E.Space) : A :=
  κ.value (κ.next E d m) (nextCoefs κ m c) (κ.nextData E m y) (κ.nextData E m x)

end Code
end CDComplexity.SmallPower
