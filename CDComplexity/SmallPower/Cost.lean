import CDComplexity.SmallPower.Valid

/-!
# Cost of a routed alternating step

The variable-weight side still uses Local.Fast.run. On the other
side a route supplies the simultaneous labeled neighbor sum. The
terminal expression has no such sum and keeps the old edge bound.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (work Room multiplier edgeCost budget_scaled Fast Family Arrays values
  parallel neighbors centered dot budget_mono budget_bound in_values in_wires)
open MachineProofs.LoopAlgebras Set
universe u

def round (L p r c Z : ℕ) := 2^L*((2*work p r + c + 6)*Z)

variable {L p r c Z K D a n B : ℕ}

theorem terminal_cost (h : Room L p r K Z) (hd : D*L ≤ Z) :
    2^L*(L*(edgeCost p r K D + 1)+1) ≤ round L p r c Z := by
  apply Nat.mul_le_mul_left
  unfold edgeCost
  nlinarith [budget_scaled h.fits hd,h.directions,h.size]

theorem step_cost (h : Room L p r K Z) (a n : ℕ) :
    round L p r c Z + Fintype.card (Mask a)*(multiplier a n * round L p r c Z + 1) + 1 ≤
      multiplier a (n+1) * round L p r c Z := by
  have hr : 1 ≤ round L p r c Z := by
    change 0 < _
    have := h.size
    unfold round
    positivity
  rw [multiplier]
  apply le_trans (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.mul_le_mul (Mask.card a) (Nat.add_le_add_left hr _))) hr)
  exact le_of_eq (by ring)

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {H T I J : Type} [Fintype H] [Fintype T] [Fintype I] [Fintype J]
  {S : Set A} {q W V P : ℕ}

theorem center_steps {M : Family H I J} {N : Family (Fin L) I J}
    (route : Address.Route.{u} L P r B c) (room : Room L P r K Z)
    (hm : Fast.{u} r p W M) (hn : Fast.{u} r q V N) (h2 : IsUnit (2:R))
    (hp : p ≤ P) (hq : q ≤ P) (hc : 2^(P*r)*B ∣ Fintype.card T)
    (hk : Fintype.card H ≤ K) (hw : Fintype.card T * W ≤ Z) (hv : Fintype.card T * V ≤ Z)
    (a : Index L → H → A) (ha : ∀ v h, Steps R S 0 {a v h}) (x y : Arrays A L T I)
    (hx : ∀ v t i, x v t i ∈ S) (hy : ∀ v t i, y v t i ∈ S) :
    Steps R S (round L P r c Z) {centered M N a x y} := by
  have hf := dvd_of_mul_right_dvd hc
  have h₁ := Steps.gather (fun v => values (parallel M (a v) (x v)))
    (fun v => hm.run h2 ((pow_dvd_pow _ (Nat.mul_le_mul_right r hp)).trans hf)
      (a v) (ha v) (x v) (hx v))
  have h₂ := route hn h2 hq hc y hy
  have h₃ := h₁.join h₂
  have h : Fintype.card (Index L) = 2^L := by simp [Index]
  rw [h] at h₃
  refine (h₃.thenDo (Steps.sumOf (fun v => dot (parallel M (a v) (x v)) (neighbors N y v))
    (c := Fintype.card T*Fintype.card J*2) ?_)).mono ?_
  · intro v
    rw [dot,← Fintype.card_prod]
    exact Steps.sumOf _ fun z => .mul (Or.inl (mem_iUnion.mpr ⟨v,in_values _ _ _⟩))
      (Or.inr (in_wires _ v z.1 z.2))
  · rw [h,←mul_add,←mul_add]
    apply Nat.mul_le_mul_left
    have hu := (budget_mono hp hk hw).trans (budget_bound room.table)
    have hj := (Nat.mul_le_mul_left _ hm.output).trans hw
    nlinarith [room.size,Nat.mul_le_mul_left c hv]

end CDComplexity.SmallPower
