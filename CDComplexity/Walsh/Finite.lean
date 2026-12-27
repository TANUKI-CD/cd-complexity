import CDComplexity.Walsh.Expansion

/-! # The finite binary version of simultaneous spectral repair -/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.Walsh
open MachineProofs.LoopAlgebras

variable {R : Type*} [CommRing R] [Nontrivial R] {n z a : ℕ}

/-- A full-rate program over the base ring. For m = n² queries its pencil
is raised to the power 2^a. The check rows are at most 1/(2m³) of
the input rows. No lower bound on residue field sizes is needed. -/
theorem finite_scheme (h2 : IsUnit (2:R)) (hn : 0 < n) (ha : 2*z*n+1 ≤ 2^a)
    (hz : 4*(n^2)^3 ≤ 2^(z^2)) :
    ∃ (W U : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nonempty W)
      (_ : Fintype U) (_ : DecidableEq U),
      2*(n^2)^3 * Fintype.card U ≤ Fintype.card W ∧
        Nonempty (Scheme R (n^2) (2^a) W U) := by
  let m := n^2
  let E := Cyclo.Ext R (a+m)
  have hE : IsUnit (2:E) := by simpa only [map_ofNat] using h2.map (algebraMap R E)
  obtain ⟨⟨q,hq⟩,hN⟩ := Cyclo.supply h2 a m (Index m) (by simp [Index])
  obtain ⟨I,_,_,_,⟨ρ⟩⟩ := scheme hE hq n z hN
  let F := Fin (2^(a+m))
  let W := (I × Index (n^2)) × F
  let U := (I × Fin (exceptional n z (2^a)).card) × F
  obtain ⟨u,hu⟩ := h2
  have hc : (↑u⁻¹:R)*2=1 := by rw [←hu,Units.inv_mul]
  refine ⟨W,U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_,
    ⟨ρ.expand (Cyclo.basis R (a+m)) hc⟩⟩
  have h : 2*m^3 * (exceptional n z (2^a)).card ≤ 2^m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [←mul_assoc,show 2*(2*m^3) = 4*m^3 by ring,mul_comm (4*m^3)]
    exact (Nat.mul_le_mul_left _ hz).trans (exceptional_card hn ha)
  simp only [W,U,Fintype.card_prod,Fintype.card_fin,
    show Fintype.card (Index (n^2)) = 2^m by simp [Index,m]]
  rw [←mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

end CDComplexity.Walsh
