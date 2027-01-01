import CDComplexity.SmallPower.Schedule

/-!
# Straight-line programs for the main and terminal expressions

All coefficient lookups cost zero, including the zero coefficients
assigned to histories in the wrong mask. All operations on the data,
the tables, and the final sums are counted.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.SmallPower
open Local (State Coefs Arrays Block Available factors keys factors_main factors_last Room edgeCost edge_steps)
open MachineProofs.LoopAlgebras Set Classical
universe u

variable {L a b z n t B : ℕ} {P H T : Type} [Fintype P] [Fintype H] [Fintype T]
  {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {S : Set A}
  {M g : ℕ} {ρ : Plan L a b z} {E : State L a b P H}

theorem Code.reindex (κ : Code L a b) (E : State L a b P H) {T' : Type} [Fintype T']
    (e : T' ≃ T) (c : Coefs A L H) (x y : Arrays A L T E.Space) :
    κ.value E c x y =
    κ.value E c (fun v t' => x v (e t')) (fun v t' => y v (e t')) := by
  unfold value
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
  exact (Equiv.sum_comp e _).symm

omit [Fintype H] in
theorem Code.available_next {c : Coefs A L H} (hc : Available R S c) (κ : Code L a b) (m : Mask a) :
    Available R S (Code.nextCoefs κ m c) := by
  intro v i jh
  unfold Code.nextCoefs
  split
  · exact hc _ _ _
  · exact .zero

namespace Ready

theorem main (h : Ready.{u} ρ E t)
    (route : Address.Route.{u} L (factors a) (b^2) M g)
    (room : Room L (factors a) (b^2) (keys L a) (B*loss z a)) (h2 : IsUnit (2:R)) (ht : t ≤ a)
    (hf : 2^(factors a*b^2)*M ∣ Fintype.card T)
    (hb : Fintype.card T * Fintype.card (Block a b (ρ.d t)) * Fintype.card E.Space = B)
    (c : Coefs A L H) (hc : Available R S c)
    (x y : Arrays A L (T × Block a b (ρ.d t)) E.Space)
    (hx : ∀ v s i, x v s i ∈ S) (hy : ∀ v s i, y v s i ∈ S) :
    Steps R S (round L (factors a) (b^2) g (B*loss z a))
      {ρ.code.mainTerm E c x y} := by
  have hw := h.main_width ht (Fintype.card T)
  rw [hb] at hw
  have h₁ := factors_main ht
  exact center_steps route room (ρ.code.valid_left h.valid (ρ.d t)) (ρ.code.fast_right E (ρ.d t))
    h2 h₁ (by omega) hf (h.main_keys ht) hw hw _ (fun _ _ => hc _ _ _)
    (E.freshData x) (E.freshData y) (fun _ _ _ => hx _ _ _) (fun _ _ _ => hy _ _ _)

theorem last (h : Ready.{u} ρ E (a+1)) (h2 : IsUnit (2:R))
    (hf : 2^(factors a*b^2) ∣ Fintype.card T)
    (hb : Fintype.card T * Fintype.card E.Space = B)
    (room : Room L (factors a) (b^2) (keys L a) (B*loss z a))
    (c : Coefs A L H) (hc : Available R S c)
    (x y : Arrays A L T E.Space) (hx : ∀ v s i, x v s i ∈ S) (hy : ∀ v s i, y v s i ∈ S) :
    Steps R S (round L (factors a) (b^2) g (B*loss z a)) {ρ.code.value E c x y} := by
  have hw := h.last_width rfl (Fintype.card T)
  rw [hb] at hw
  have hk : Fintype.card H ≤ keys L a :=
    h.histories.trans (Nat.pow_le_pow_right ρ.hl (by omega))
  rw [Code.terminal]
  apply Steps.mono _ (terminal_cost room hw)
  rw [← show Fintype.card (Index L) = 2^L by simp [Index]]
  apply Steps.sumOf
  intro v
  rw (occs := .pos [1]) [← Fintype.card_fin L]
  apply Steps.sumOf
  intro i
  exact edge_steps (ρ.code.valid_last h.valid) h2 (factors_last a) hf hk le_rfl _ (hc v i)
    _ _ (fun _ _ => hx _ _ _) (fun _ _ => hy _ _ _)

end Ready
end CDComplexity.SmallPower
