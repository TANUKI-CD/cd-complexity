import CDComplexity.Address.Middle

/-!
# Paying for the middle map

The bit count of the control word, rather than the dimension of the
vertex cube, enters the butterfly estimate.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Address
open Local Finset Set
open MachineProofs.LoopAlgebras
universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {C U T I J : Type} [Fintype C] [Fintype I] [Fintype J] [Fintype T]
  [Fintype U] [DecidableEq U] {L p r W : ℕ} {S : Set A}

theorem bits_card (U : Type) [Fintype U] [DecidableEq U] :
    Fintype.card (Bits U) = 2^Fintype.card U := by
  rw [Fintype.card_congr (asWord U)]
  simp [Index]

theorem mix_steps {N : Family (Fin L) I J} (hn : Fast.{u} r p W N)
    (h2 : IsUnit (2:R)) (ht : 2^(p*r) ∣ Fintype.card T)
    (he : tableSize p r L ≤ Fintype.card T * W)
    (mask : Fin L → C → Prop) (d : C → Bits U)
    (x : Bank A U T I) (hx : ∀ z t i, x z t i ∈ S) :
    Steps R S ((work p r + 2 * Fintype.card U + 1) *
        (Fintype.card (Bits U) * (Fintype.card T * W)))
      (⋃ z, values (mix N mask d x z)) := by
  let q := Fintype.card U
  have h₁ := walsh_array_steps h2 (unpack x) (fun _ _ _ => hx _ _ _)
  have h₂ : Steps R (wires (walsh (unpack x))) (Fintype.card (Index q) *
      budget p r (Fintype.card (Fin L)) (Fintype.card T*W))
      (wires (walsh (unpack (mix N mask d x)))) := by
    refine Steps.gather _ fun v => ?_
    rw [walsh_mix]
    exact hn.run h2 ht _ (fun i => by rw [←freq_map (R := R)];exact .lit _)
      _ (in_wires _ v)
  rw [show Fintype.card (Index q) = 2^q by simp [Index],Fintype.card_fin] at h₂
  rw [bits_card]
  refine (((h₁.thenDo h₂).thenDo (inverse_array_steps h2 _)).outputs ?_).mono ?_
  · intro a ha
    obtain ⟨z,hz⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨asWord U z,by simpa only [unpack,Equiv.symm_apply_apply] using hz⟩
  · apply le_trans (b := Fintype.card T*W*(q*2^q) +
        2^q * (work p r * (Fintype.card T*W)) + Fintype.card T*W*(q*2^q+2^q))
    · have := hn.input
      have := hn.output
      have hb := budget_bound he
      have hw := walshCost_le q
      gcongr
    · unfold q
      exact le_of_eq (by ring)

end CDComplexity.Address
