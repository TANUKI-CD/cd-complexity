import CDComplexity.Local.Schedule

/-!
# Straight-line programs for the main and terminal expressions

All coefficient lookups cost zero, including the zero coefficients
assigned to histories in the wrong mask. All operations on the data,
the tables, and the final sums are counted.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Local
open MachineProofs.LoopAlgebras Set Classical
universe u

variable {L a b z n t B : ℕ} {P H T : Type} [Fintype P] [Fintype H] [Fintype T]
  {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {S : Set A}
  {ρ : Plan L a b z} {E : State L a b P H}

theorem State.reindex (E : State L a b P H) (κ : Code L a b) {T' : Type} [Fintype T']
    (e : T' ≃ T) (c : Coefs A L H) (x y : Arrays A L T E.Space) :
    E.value κ c x y =
    E.value κ c (fun v t' => x v (e t')) (fun v t' => y v (e t')) := by
  unfold value
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) ?_
  exact (Equiv.sum_comp e _).symm

def Available (R : Type u) [CommRing R] [Algebra R A] (S : Set A) (c : Coefs A L H) :=
  ∀ v i h, Steps R S 0 {c v i h}

omit [Fintype H] in
theorem Available.next {c : Coefs A L H} (hc : Available R S c) (κ : Code L a b) (m : Mask a) :
    Available R S (State.nextCoefs κ m c) := by
  intro v i jh
  unfold State.nextCoefs
  split
  · exact hc _ _ _
  · exact .zero

namespace Ready

theorem main (h : Ready.{u} ρ E t) (h2 : IsUnit (2:R)) (ht : t ≤ a)
    (hf : 2^(factors a*b^2) ∣ Fintype.card T)
    (hb : Fintype.card T * Fintype.card (Block a b (ρ.d t)) * Fintype.card E.Space = B)
    (c : Coefs A L H) (hc : Available R S c)
    (x y : Arrays A L (T × Block a b (ρ.d t)) E.Space)
    (hx : ∀ v s i, x v s i ∈ S) (hy : ∀ v s i, y v s i ∈ S) :
    Steps R S (centerCost L (factors a) (b^2) (keys L a) (B*loss z a))
      {E.mainTerm ρ.code c x y} := by
  have hw := h.main_width ht (Fintype.card T)
  rw [hb] at hw
  have h₁ := factors_main ht
  exact center_steps (h.valid.left ρ.code (ρ.d t)) (E.fast_right ρ.code (ρ.d t))
    h2 h₁ (by omega) hf (h.main_keys ht) hw hw _ (fun _ _ => hc _ _ _)
    (E.freshData x) (E.freshData y) (fun _ _ _ => hx _ _ _) (fun _ _ _ => hy _ _ _)

theorem last (h : Ready.{u} ρ E (a+1)) (h2 : IsUnit (2:R))
    (hf : 2^(factors a*b^2) ∣ Fintype.card T)
    (hb : Fintype.card T * Fintype.card E.Space = B)
    (room : Room L (factors a) (b^2) (keys L a) (B*loss z a))
    (c : Coefs A L H) (hc : Available R S c)
    (x y : Arrays A L T E.Space) (hx : ∀ v s i, x v s i ∈ S) (hy : ∀ v s i, y v s i ∈ S) :
    Steps R S (roundCost L (factors a) (b^2) (B*loss z a)) {E.value ρ.code c x y} := by
  have hw := h.last_width rfl (Fintype.card T)
  rw [hb] at hw
  have hk : Fintype.card H ≤ keys L a :=
    h.histories.trans (Nat.pow_le_pow_right ρ.hl (by omega))
  rw [State.terminal]
  apply Steps.mono _ (room.terminal hw)
  rw [← show Fintype.card (Index L) = 2^L by simp [Index]]
  apply Steps.sumOf
  intro v
  rw (occs := .pos [1]) [← Fintype.card_fin L]
  apply Steps.sumOf
  intro i
  exact edge_steps (h.valid.last ρ.code) h2 (factors_last a) hf hk le_rfl _ (hc v i)
    _ _ (fun _ _ => hx _ _ _) (fun _ _ => hy _ _ _)

end Ready
end CDComplexity.Local
