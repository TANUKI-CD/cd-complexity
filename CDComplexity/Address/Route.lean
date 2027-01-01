import CDComplexity.Address.Neighbors

/-!
# Interface to the local algorithm

A route specifies a multiple of the local copy count and the cost
per entry for applying a sum of labeled bit flips. The multiple allows
for the grid, the control and working bits, and a coefficient table
for each frequency.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section
namespace CDComplexity.Address
open Local Set Fintype
open MachineProofs.LoopAlgebras
universe u

def Route (L n r B c : ℕ) : Prop :=
  ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {T I J : Type} [Fintype I] [Fintype J] [Fintype T]
    {p V : ℕ} {N : Family (Fin L) I J} {S : Set A},
    Fast.{u} r p V N → IsUnit (2:R) → p ≤ n → 2^(n*r)*B ∣ card T →
    ∀ y : Arrays A L T I, (∀ v t i, y v t i ∈ S) →
    Steps R S (2^L * (c * (card T * V))) (wires (neighbors N y))

variable {C D K : Type} [Fintype C] [Fintype D] [Fintype K] [DecidableEq C]
  [DecidableEq D] [DecidableEq K] [Nonempty D] {L n r h : ℕ}

theorem work_mono {p : ℕ} (hp : p ≤ n) : work p r ≤ work n r := by
  unfold work rate
  gcongr

theorem route (p : C ↪ (D → K)) (x : Fin L ↪ (D → K))
    (hh : card (Word D K) ≤ h * card (Site C D K)) (n r : ℕ) :
    Route.{u} L n r (card (Copies C D K) * (L*2)) (h * flowRate D K n r) := by
  intro R A _ _ _ T I J _ _ _ q V N S hn h2 hq ht y hy
  by_cases he : card T * V = 0
  · refine Steps.mono (.read ?_) (Nat.zero_le _)
    intro a ha
    obtain ⟨v,⟨⟨t,j⟩,rfl⟩⟩ := mem_iUnion.mp ha
    have hp := Nat.mul_pos (card_pos_iff.mpr ⟨t⟩) ((card_pos_iff.mpr ⟨j⟩).trans_le hn.output)
    exact (hp.ne' he).elim
  obtain ⟨k,hk⟩ := ht
  let b := 2^(n*r)*(L*2)*k
  have hT : card T = card (Copies C D K)*b := by rw [hk];unfold b;ring
  have hb : 2^(q*r) ∣ card (Fin b) := by
    rw [card_fin]
    exact (pow_dvd_pow _ (Nat.mul_le_mul_right _ hq)).trans (dvd_mul_of_dvd_left
      (dvd_mul_right _ _) _)
  have he' : tableSize q r L ≤ card (Fin b) * V := by
    rw [hT] at he
    have := left_ne_zero_of_mul he
    have hp := right_ne_zero_of_mul this
    have hv := Nat.pos_of_ne_zero (right_ne_zero_of_mul he)
    rw [card_fin]
    apply le_trans _ (Nat.le_mul_of_pos_right _ hv)
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hp)
      (dvd_mul_of_dvd_left (mul_dvd_mul_right (pow_dvd_pow 2 (Nat.mul_le_mul_right r hq)) _) _)
  let e : (Copies C D K × Fin b) ≃ T := equivOfCardEq (by rw [card_prod,card_fin,hT])
  have hc := neighbor_steps p x hn h2 hb he' (fun v s => y v (e s)) (fun _ _ _ => hy _ _ _)
  refine (hc.outputs ?_).mono ?_
  · intro a ha
    obtain ⟨v,⟨⟨t,j⟩,rfl⟩⟩ := mem_iUnion.mp ha
    obtain ⟨z,rfl⟩ := e.surjective t
    exact in_wires _ v z j
  · have hs : flowRate D K q r ≤ flowRate D K n r := by
      unfold flowRate
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (work_mono hq) _) _) _
    have hP : card (Position L C D K) = 2^L * card (Memory C D K) := by
      rw [card_prod,show card (Index L) = 2^L by simp [Index]]
    rw [hT,card_fin,hP,show card (Copies C D K) =
      card (Site C D K) * (card (Control D K) * card (Memory C D K)) by simp only [card_prod]]
    apply le_trans (Nat.mul_le_mul hs (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))))
    exact le_of_eq (by ring)

end CDComplexity.Address
