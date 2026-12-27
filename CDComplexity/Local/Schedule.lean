import CDComplexity.Local.Cost

/-!
# Schedule and invariants of the alternating construction

There are a+1 steps. At step t the degree bound on the new block
is b divided by z^(t+1). At the end the two latest shrink factors
are at least z^a.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
universe u
variable {L a b z n t f B d : ℕ} {P H T : Type}

def factors (a : ℕ) := (a+3)*a
def keys (L a : ℕ) := L^(a+2)
def fullTable (L a b : ℕ) := tableSize (factors a) (b^2) (keys L a)*L

structure Plan (L a b z : ℕ) where
  code : Code L a b
  d : ℕ → ℕ
  hl : 1 ≤ L
  hb : 0 < b
  hz : 1 ≤ z
  covers : L ≤ z^(a*a)
  ratio : ∀ t, t ≤ a → (d t+1)*z^(t+1) = b

namespace Plan
variable (ρ : Plan L a b z)

def volume : ℕ → ℕ → ℕ
  | _, 0 => 1
  | t, n+1 => volume (t+1) n * Fintype.card (Block a b (ρ.d t))

def batch := 2^(factors a*b^2) * ρ.volume 0 (a+1)

theorem volume_pos (t n : ℕ) : 0 < ρ.volume t n := by
  induction n generalizing t with
  | zero => simp [volume]
  | succ n ih =>
    rw [volume]
    apply Nat.mul_pos (ih ..)
    unfold Block
    rw [Fintype.card_pi_const]
    exact pow_pos (Mon.pos ..) _

theorem batch_pos : 0 < ρ.batch := Nat.mul_pos (by positivity) (ρ.volume_pos ..)

include ρ in
theorem room (h : fullTable L a b ≤ B) :
    Room L (factors a) (b^2) (keys L a) (B*loss z a) :=
  ⟨ρ.hl,Nat.le_self_pow (by omega) L,h.trans (Nat.le_mul_of_pos_right _ (loss_pos ρ.hz _))⟩

end Plan

variable [Fintype P] [Fintype H]

structure Ready (ρ : Plan L a b z) (E : State L a b P H) (t : ℕ) : Prop where
  valid : E.Valid.{u} (t*a)
  first : E.X.Good z (t-1)
  second : E.Y.Good z t
  histories : Fintype.card H ≤ L^t

namespace Ready
variable {ρ : Plan L a b z} {E : State L a b P H} (h : Ready.{u} ρ E t)
include h

theorem next (ht : t ≤ a) (m : Mask a) :
    Ready.{u} ρ (E.next ρ.code (ρ.d t) m) (t+1) := by
  constructor
  · rw [Nat.succ_mul]
    exact h.valid.next _ _ _
  · exact h.second
  · exact Slice.mark_good m (ρ.ratio t ht)
  · rw [Fintype.card_prod,Fintype.card_fin,pow_succ']
    exact Nat.mul_le_mul_left _ h.histories

theorem main_keys (ht : t ≤ a) : Fintype.card (Fin L × H) ≤ keys L a := by
  rw [Fintype.card_prod,Fintype.card_fin,keys]
  apply le_trans (Nat.mul_le_mul_left _ h.histories)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right ρ.hl (by omega)

theorem main_width (ht : t ≤ a) (N : ℕ) :
    N * E.width (ρ.d t) ≤
      N * Fintype.card (Block a b (ρ.d t)) * Fintype.card E.Space * loss z a := by
  have hh := upWidth_bound E.Y h.second ht ρ.hz (ρ.ratio t ht)
  unfold State.width State.Space
  rw [Fintype.card_prod,Fintype.card_prod E.X.Full]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh))).trans
    (le_of_eq (by ring))

theorem last_width (ht : t = a+1) (N : ℕ) :
    N * (Fintype.card P * endWidth E.X E.Y) * L ≤ N * Fintype.card E.Space * loss z a := by
  subst t
  have he := endWidth_bound E.X E.Y h.first (h.second.mono ρ.hz (Nat.le_succ a))
    ρ.hz ρ.hb ρ.covers
  unfold State.Space loss
  rw [Fintype.card_prod,Fintype.card_prod E.X.Full]
  rw [mul_assoc N _ L,mul_assoc (Fintype.card P) _ L]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a)))
  exact le_of_eq (by ring)

end Ready

omit [Fintype H] in
theorem size_next (κ : Code L a b) (E : State L a b P H) (m : Mask a) (N d : ℕ) :
    N * Fintype.card (E.next κ d m).Space =
      N * Fintype.card (Block a b d) * Fintype.card E.Space := by
  change N * Fintype.card ((P × E.X.Full) × E.Y.Full × Block a b d) = _
  simp only [State.Space,Fintype.card_prod]
  ring

theorem factors_main (ht : t ≤ a) : t*a+(a+a) ≤ factors a := by
  unfold factors
  nlinarith

theorem factors_last (a : ℕ) : (a+1)*a+a ≤ factors a := by
  unfold factors
  nlinarith

end CDComplexity.Local
