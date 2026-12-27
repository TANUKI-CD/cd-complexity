import CDComplexity.WalshLower.Batched

/-!
# Distinct Walsh outputs need distinct gates

This elementary bound covers every order below the cutoff in the
geometric argument. It gives an explicit constant independent of the
field, the universe of scalars, and the size of the batch.
-/

set_option autoImplicit false
noncomputable section
namespace CDComplexity.WalshLower
open MachineProofs.LoopAlgebras OAI.LinearAlgebra.FiniteFourier

variable {F : Type*} [Field F] {n J s : ℕ}

private theorem on_block (j : Fin J) (r x : Index n) :
    walshRow F j r (j,x) ≠ 0 := by
  simp only [walshRow, ite_true, hadamardEntry]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split <;> simp

private theorem reads_gate (p : Program F (Fin J × Index n) s) (hn : 1 ≤ n)
    (j : Fin J) (r : Index n) (h : Reads p (walshRow F j r)) :
    ∃ (g : Fin s) (a : F), a ≠ 0 ∧ ∀ i, a * wire p (.inr g) i = walshRow F j r i := by
  obtain ⟨a,z,hz⟩ := h
  cases z with
  | inr g =>
    refine ⟨g,a,?_,hz⟩
    intro ha
    exact on_block (F := F) j r r (by rw [← hz,ha,zero_mul])
  | inl i =>
    have hi (x : Index n) : i = (j,x) := by
      by_contra he
      apply on_block (F := F) j r x
      rw [← hz]
      simp [wire, he]
    have hh := congrArg Prod.snd ((hi (fun _ => false)).symm.trans (hi (fun _ => true)))
    exact (Bool.false_ne_true (congrFun hh ⟨0,hn⟩)).elim

private theorem identify (h2 : (2:F) ≠ 0) (u v : Fin J × Index n) (a b : F) (hb : b ≠ 0)
    (h : ∀ i, b * walshRow F u.1 u.2 i = a * walshRow F v.1 v.2 i) : u = v := by
  rcases u with ⟨j,r⟩
  rcases v with ⟨l,t⟩
  have he := h (j,Walsh.encode n 0)
  simp only [walshRow, entry_zero, ite_true, mul_one] at he
  have hj : j = l := by
    by_contra hn
    rw [ite_eq_right hn,mul_zero] at he
    exact hb he
  subst l
  rw [ite_eq_left rfl, mul_one] at he
  subst a
  refine Prod.ext rfl ((enumerate h2 n).injective ?_)
  apply MonoidHom.ext
  intro x
  apply Units.ext
  exact mul_left_cancel₀ hb (by
    simpa only [walshRow,ite_true] using! h (j,Walsh.encode n x.toAdd))

/-- At positive binary length no Walsh output can be an input wire,
and two different outputs cannot be scalar multiples. -/
theorem output_count (h2 : (2:F) ≠ 0) (hn : 1 ≤ n) (hJ : 1 ≤ J)
    (h : ComputesWalsh F n J s) : J * 2^n ≤ s := by
  let _ : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
  obtain ⟨S,c,h⟩ := h
  obtain ⟨p,hp⟩ := compile c
  choose g a ha hg using fun u : Fin J × Index n => reads_gate p hn u.1 u.2 (hp _ (h _ _))
  have hi : Function.Injective g := by
    intro u v he
    refine identify h2 u v (a u) (a v) (ha v) (fun i => ?_)
    rw [← hg u i, ← hg v i, he, mul_left_comm]
  simpa [Index] using Fintype.card_le_of_injective g hi

/-- The same positive constant suffices on both sides of the cutoff. -/
def coefficient : ℝ := (2 : ℝ)^(-(100 : ℤ)) / 400 / 128

theorem coefficient_pos : 0 < coefficient := by unfold coefficient; positivity

theorem small_order (h2 : (2:F) ≠ 0) (hn : 1 ≤ n) (hJ : 1 ≤ J)
    (h : ComputesWalsh F n J s) (hs : Real.sqrt n ≤ 1000) :
    coefficient * J * 2^n * Real.sqrt n ≤ s := by
  have he : coefficient * Real.sqrt n ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hs coefficient_pos.le).trans ?_
    norm_num [coefficient]
  have hb : (J:ℝ) * 2^n ≤ s := by exact_mod_cast output_count h2 hn hJ h
  rw [show coefficient * (J:ℝ) * 2^n * Real.sqrt n =
    J * 2^n * (coefficient * Real.sqrt n) by ring]
  exact (mul_le_of_le_one_right (by positivity) he).trans hb

end CDComplexity.WalshLower
