-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.FiniteFourier.ForceLift
import OAI.LinearAlgebra.SpectralBooks.WireEvaluation
import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
import OAI.LinearAlgebra.FiniteFourier.WeightedCoefficients
import OAI.LinearAlgebra.FiniteFourier.Saturation

-- OAI/LinearAlgebra/FiniteFourier/PlaneCopying.lean
section

/-! # Copying a common basis label in the spectral plane

A label present on two legs can be appended at a third site at a cost bounded
by half the extra path length times the logarithm of its dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {K : Type*} [Field K]

/-- The common-label copying law of Theorem `geo:spectrum`, on arbitrary finite lists
of sites, including repeated positions. -/
def PlaneCopying (P : SpectralPlacementPrices K Plane) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (T : Raw.{0} I K) (x : I → Plane) (σ : Fin 3 → I)
    {q : ℕ} (_hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q),
    (∀ z, T.coeff z ≠ 0 → hA (z (σ 0)) = hB (z (σ 1))) →
    P.price (T.appendLabel (σ 2) (Fin q) (fun z ↦ hA (z (σ 0)))) x ≤ P.price T x +
      ((dist (x (σ 0)) (x (σ 2)) + dist (x (σ 1)) (x (σ 2)) - dist (x (σ 0)) (x (σ 1))) / 2) *
        Real.logb 2 q

/-- If the receiving site is the center of two opposite points, copying the
common label there has zero extra price. -/
theorem PlaneCopying.copy_midpoint {P : SpectralPlacementPrices K Plane} (hc : PlaneCopying P)
    {I : Type} [Fintype I] [Nonempty I] (T : Raw.{0} I K) (x : I → Plane) (σ : Fin 3 → I)
    {q : ℕ} (hq : 0 < q) (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ z, T.coeff z ≠ 0 → hA (z (σ 0)) = hB (z (σ 1)))
    (hopp : x (σ 1) = -x (σ 0)) (horig : x (σ 2) = 0) :
    P.price (T.appendLabel (σ 2) (Fin q) (fun z ↦ hA (z (σ 0)))) x ≤ P.price T x := by
  have h := hc T x σ hq hA hB hmatch
  have hd (v : Plane) : dist v (-v) = 2 * ‖v‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul]
    norm_num
  simpa only [hopp, horig, dist_zero_right, norm_neg, hd, ← two_mul, sub_self, zero_div,
    zero_mul, add_zero] using h

noncomputable local instance planeCopyingDecidableEq : DecidableEq Plane := Classical.decEq _
private theorem diagonal_price_three_le (P : SpectralPlacementPrices K Plane) (y : Fin 3 → Plane) :
    P.price (Raw.diagonal (Fin 3) K (Fin 2)) y ≤ (dist (y 0) (y 1) + dist (y 1) (y 2) +
      dist (y 0) (y 2)) / 2 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [P.price_binaryDiagonal_eq, hu, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    dist_comm (y 0) (y 2)]
  exact P.diagonal_triangle_le_half_perimeter _ _ _


/-- The copying degeneration and the triangle semiperimeter upper bound
give formula (geo:copy) over every field and at every placement. -/
theorem planeCopying_of_spectralPrices (P : SpectralPlacementPrices K Plane) : PlaneCopying P := by
  intro I _ _ T x σ q hq hA hB hm
  apply (P.copyLabel_price_le T x σ hq hA hB hm).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ (Real.logb_nonneg (by norm_num) (by exact_mod_cast hq))
  have h := diagonal_price_three_le P (x ∘ σ)
  simp only [Function.comp_apply] at h
  linarith

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/CopyMove.lean
section

/-! # Moving matching phase labels by copying

When a label at one index is determined by an index at a second position, it
can be copied to a third position and the old copy erased by a local map.
The row and column labels of a controlled phase admit two such moves.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Field K]

/-- Erase the old index after its label has been appended at its destination.
The local coefficient sums have just one contributing tuple: all other old
coordinates are fixed by the output, and the appended label fixes the moved
coordinate by injectivity. -/
theorem move_restricts_appendLabel (T : Raw.{0} I K) (p q : I → J) (i₀ : I)
    (hagree : ∀ i, i ≠ i₀ → p i = q i) {D : Type} [Fintype D] (e : T.Leg i₀ ↪ D) :
    (T.group q).Restricts ((T.group p).appendLabel (q i₀) D
      (fun z ↦ e (z (p i₀) ⟨i₀, rfl⟩))) := by
  let S := (T.group p).appendLabel (q i₀) D (fun z ↦ e (z (p i₀) ⟨i₀,rfl⟩))
  let ok (j : J) (x : (T.group q).Leg j) (y : S.Leg j) : Prop :=
    (∀ i, i ≠ i₀ → ∀ (h : p i = j) (h' : q i = j), y.1 ⟨i,h⟩ = x ⟨i,h'⟩) ∧
    ∀ h : q i₀ = j, y.2 ⟨(),h⟩ = e (x ⟨i₀,h⟩)
  refine ⟨fun j x y ↦ if ok j x y then 1 else 0, fun x ↦ ?_⟩
  let v (i : I) := x (q i) ⟨i,rfl⟩
  let keep (j : J) : S.Leg j := (fun i ↦ v i.val, fun _ ↦ e (v i₀))
  have hok (j : J) : ok j (x j) (keep j) := by
    refine ⟨?_, ?_⟩
    · rintro i _ _ rfl
      rfl
    · rintro rfl
      rfl
  let matchLabel (y : ∀ j, S.Leg j) :=
    (y (q i₀)).2 ⟨(),rfl⟩ = e ((y (p i₀)).1 ⟨i₀,rfl⟩)
  have hcoeff (y : ∀ j, S.Leg j) : S.coeff y = if matchLabel y then
      T.coeff (fun i ↦ (y (p i)).1 ⟨i,rfl⟩) else 0 := rfl
  change T.coeff v = ∑ y : ∀ j, S.Leg j, S.coeff y * ∏ j, if ok j (x j) (y j) then 1 else 0
  have hprod (y : ∀ j, S.Leg j) : (∏ j, if ok j (x j) (y j) then (1 : K) else 0) =
      if ∀ j, ok j (x j) (y j) then 1 else 0 := Fintype.prod_boole
  simp_rw [hprod]
  rw [Finset.sum_eq_single keep]
  · rw [hcoeff, ite_eq_left (show matchLabel keep from rfl), ite_eq_left hok, mul_one]
  · intro y _ hy
    by_cases hm : matchLabel y
    · by_cases ho : ∀ j, ok j (x j) (y j)
      · exfalso
        apply hy
        have hlabel := (ho (q i₀)).2 rfl
        funext j
        apply Prod.ext
        · funext ⟨i, hi⟩
          subst j
          by_cases h : i = i₀
          · subst i
            exact e.injective (hm.symm.trans hlabel)
          · have transport (j : J) (hj : q i = j) : x j ⟨i,hj⟩ = v i := by
              subst j; rfl
            exact ((ho _).1 i h rfl (hagree i h).symm).trans (transport _ _)
        · funext ⟨_, hj⟩
          subst j
          exact hlabel
      · simp [ho]
    · simp [hcoeff, hm]
  · simp

/-- Copying a matching label between three positions and then forgetting the
old copy moves one basis-indexed register. The second endpoint is retained. -/
theorem PlaneCopying.move_matched {P : SpectralPlacementPrices K Plane} (hc : PlaneCopying P)
    (T : Raw.{0} I K) (a b : I) {d : ℕ} (hd : 0 < d) (e : T.Leg a ↪ Fin d)
    (e' : T.Leg b → Fin d) (hmatch : ∀ z, T.coeff z ≠ 0 → e (z a) = e' (z b))
    (u v : I → Plane) (hmove : ∀ i, i ≠ a → v i = u i) :
    P.price T v ≤ P.price T u +
      (dist (u a) (v a) + dist (u b) (v a) - dist (u a) (u b)) / 2 * Real.logb 2 d := by
  let p (i : I) : Option I := some i
  let q (i : I) : Option I := if i = a then none else some i
  let y (j : Option I) := j.elim (v a) u
  let σ : Fin 3 → Option I := ![some a, some b, none]
  let hA (z : (T.group p).Leg (σ 0)) := e (z ⟨a, rfl⟩)
  let hB (z : (T.group p).Leg (σ 1)) := e' (z ⟨b, rfl⟩)
  have ho : y ∘ p = u := rfl
  have hn : y ∘ q = v := by
    funext i
    by_cases hi : i = a <;> simp [q,y,hi,hmove]
  have h₁ := hc (T.group p) y σ hd hA hB (fun z ht ↦
    hmatch (fun i ↦ z (p i) ⟨i,rfl⟩) ht)
  have hloc := move_restricts_appendLabel T p q a (fun i hi ↦ by simp [p,q,hi]) e
  have h₂ := placed_price_mono P y hloc
  have hq : q a = none := by simp [q]
  rw [hq] at h₂
  rw [show y (σ 0) = u a from rfl, show y (σ 1) = u b from rfl,
    show y (σ 2) = v a from rfl] at h₁
  calc
    P.price T v = P.price (T.group q) y := by simpa only [hn] using P.group T q y
    _ ≤ P.price (T.group p) y + _ := h₂.trans h₁
    _ = _ := by rw [← P.group T p y, ho]

variable {G : Type} [Fintype G] [Nonempty G]

/-- The long-move copying estimate for the phase tensor of a square matrix.
Its row and column indices each have `card G` labels. -/
theorem fourierPhasePrice_longMove {P : SpectralPlacementPrices K Plane} (hc : PlaneCopying P)
    (M : Matrix G G K) (A B A' B' X Y : Plane) :
    fourierPhasePrice P M ![X, Y, A', B'] ≤ fourierPhasePrice P M ![A, B, A', B'] +
      Real.logb 2 (Fintype.card G) / 2 *
        (‖X-A‖ + ‖X-A'‖ - ‖A-A'‖ + ‖Y-B‖ + ‖Y-B'‖ - ‖B-B'‖) := by
  let e := Fintype.equivFin G
  have hmatch (z : ∀ i, (phaseRaw M).Leg i) (hz : (phaseRaw M).coeff z ≠ 0) :
      z 0 = z 2 ∧ z 1 = z 3 := by
    by_contra h
    apply hz
    rw [phaseRaw_coeff M z]
    exact ite_eq_right (fun h' ↦ False.elim (h h'))
  have hr := hc.move_matched (phaseRaw M) 0 2 Fintype.card_pos e.toEmbedding e
    (fun z hz ↦ congrArg e (hmatch z hz).1) ![A,B,A',B'] ![X,B,A',B']
    (fun i hi ↦ by fin_cases i <;> simp_all)
  have hd := hc.move_matched (phaseRaw M) 1 3 Fintype.card_pos e.toEmbedding e
    (fun z hz ↦ congrArg e (hmatch z hz).2) ![X,B,A',B'] ![X,Y,A',B']
    (fun i hi ↦ by fin_cases i <;> simp_all)
  change P.price (phaseRaw M) ![X,B,A',B'] ≤ P.price (phaseRaw M) ![A,B,A',B'] +
    (dist A X + dist A' X - dist A A') / 2 * Real.logb 2 (Fintype.card G) at hr
  change P.price (phaseRaw M) ![X,Y,A',B'] ≤ P.price (phaseRaw M) ![X,B,A',B'] +
    (dist B Y + dist B' Y - dist B B') / 2 * Real.logb 2 (Fintype.card G) at hd
  change P.price (phaseRaw M) _ ≤ P.price (phaseRaw M) _ + _
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
  rw [dist_comm X A, dist_comm X A', dist_comm Y B, dist_comm Y B']
  linarith only [hr, hd]

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/CopySwap.lean
section

/-! # Copying both swap labels to the center

The first and fourth legs share a label across the first diameter. Copying it
does not affect the label shared across the second diameter. A local change of
basis at the center then identifies the two copies with the ordered output pair.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

variable {G : Type} [Fintype G] {K : Type*} [Field K]

private theorem swapRaw_support (w : G × G → K) (z : ∀ i, phaseLeg G G i)
    (hz : (swapRaw w).coeff z ≠ 0) : (z 0 : G) = z 3 ∧ (z 1 : G) = z 2 := by
  rw [swapRaw_coeff] at hz
  unfold weightedSwapEntry at hz
  split at hz
  · assumption
  · contradiction

/-- At the intersection of the two diameters, the pair of output labels
can both be copied to the central leg at zero extra price. -/
theorem copiedSwap_price_le (P : SpectralPlacementPrices K Plane) (hc : PlaneCopying P)
    (w : G × G → K) (p r : Plane) :
    P.price (copiedSwapRaw w) (fun j ↦ j.elim 0 (![p,r,-r,-p] : Fin 4 → Plane)) ≤
      P.price (swapRaw w) ![p,r,-r,-p] := by
  cases isEmpty_or_nonempty G with
  | inl =>
    have h₁ : (copiedSwapRaw w).coeff = 0 := funext fun z ↦ isEmptyElim (α := G) (z (some 0) : G)
    have h₂ : (swapRaw w).coeff = 0 := funext fun z ↦ isEmptyElim (α := G) (z 0 : G)
    rw [P.zero_tensor _ h₁, P.zero_tensor _ h₂]
  | inr =>
    let x : Fin 4 → Plane := ![p,r,-r,-p]
    let y (i : Option (Fin 4)) := i.elim 0 x
    let σ : Fin 3 → Option (Fin 4) := ![some 3, some 0, none]
    let τ : Fin 3 → Option (Fin 4) := ![some 2, some 1, none]
    let e := Fintype.equivFin G
    have h₁ : P.price (firstSwapCopy w) y ≤ P.price ((swapRaw w).group some) y := by
      apply hc.copy_midpoint ((swapRaw w).group some) y σ Fintype.card_pos (thirdSwapLabel w)
        (fun b ↦ e (b ⟨0,rfl⟩))
      · intro z hz
        have he := swapRaw_support w (fun i ↦ z (some i) ⟨i,rfl⟩) hz
        exact congrArg e he.1.symm
      · change p = - -p
        simp
      · rfl
    have h₂ : P.price (secondSwapCopy w) y ≤ P.price (firstSwapCopy w) y := by
      apply hc.copy_midpoint (firstSwapCopy w) y τ Fintype.card_pos (secondSwapLabel w)
        (fun b ↦ e (b.1 ⟨1,rfl⟩))
      · intro z hz
        let old (i : Option (Fin 4)) := (z i).1
        have hold : ((swapRaw w).group some).coeff old ≠ 0 := by
          intro h
          apply hz
          change @ite K _ (Classical.propDecidable _) (((swapRaw w).group some).coeff old) 0 = 0
          rw [h, ite_self]
        have he := swapRaw_support w (fun i ↦ old (some i) ⟨i,rfl⟩) hold
        exact congrArg e he.2.symm
      · change r = - -r
        simp
      · rfl
    calc
      _ = P.price (secondSwapCopy w) y :=
        placed_price_class_eq P y (ofRaw_eq_iff.mpr (secondSwapCopy_equivalent w)).symm
      _ ≤ P.price ((swapRaw w).group some) y := h₂.trans h₁
      _ = _ := (P.group _ some y).symm

/-- A weighted swap with all weights nonzero has the full two-wire price
on a pair of unit diameters. -/
theorem weightedSwap_diameter_lower_of_copying [Nonempty G] (P : SpectralPlacementPrices K Plane)
    (hc : PlaneCopying P) (w : G × G → Kˣ) {p r : Plane} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
    4 * Real.logb 2 (Fintype.card G) ≤ P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p] :=
  weightedSwap_diameter_lower P w hp hr (copiedSwap_price_le P hc _ p r)

/-- Applying any diagonal multiplier at the center of the copied unweighted swap
produces the weighted swap by one local contraction. -/
theorem weightedSwap_restricts_plain_copied (w : G × G → K) :
    ((swapRaw w).group some).Restricts (copiedSwapRaw (fun _ : G × G ↦ (1 : K))) := by
  apply centralLabel_contracts _ (G × G) w
  intro z
  have h (i j i' j' : G) : weightedSwapEntry w i j i' j' = ∑ t : G × G,
      (@ite K (t = (i',j')) (Classical.propDecidable _)
        (weightedSwapEntry (fun _ ↦ (1 : K)) i j i' j') 0) * w t := by
    by_cases H : i = j' ∧ j = i' <;> simp [weightedSwapEntry, H, ite_mul]
  exact h (z 0) (z 1) (z 2) (z 3)

/-- Nonzero coefficient weights leave the full price of two intersecting
diameters unchanged. This also covers two collinear diameters and the origin. -/
theorem weightedSwap_diameter_price_eq (P : SpectralPlacementPrices K Plane) (w : G × G → Kˣ)
    (p r : Plane) : P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p] =
      P.price (swapRaw (fun _ : G × G ↦ (1 : K))) ![p,r,-r,-p] := by
  let x : Fin 4 → Plane := ![p,r,-r,-p]
  let y (j : Option (Fin 4)) := j.elim 0 x
  have hc : PlaneCopying P := planeCopying_of_spectralPrices P
  apply le_antisymm
  · calc
      _ = P.price ((swapRaw fun j ↦ (w j : K)).group some) y := P.group _ some y
      _ ≤ P.price (copiedSwapRaw (fun _ : G × G ↦ (1 : K))) y :=
        placed_price_mono P y (weightedSwap_restricts_plain_copied (fun j ↦ (w j : K)))
      _ ≤ _ := copiedSwap_price_le P hc _ p r
  · exact (unweightedSwap_price_le_copied P w x 0).trans (copiedSwap_price_le P hc _ p r)

/-- On unit diameters, the complete weighted swap price is four times the
logarithm of the register dimension. -/
theorem weightedSwap_unit_diameter_price [Nonempty G] (P : SpectralPlacementPrices K Plane)
    (w : G × G → Kˣ) {p r : Plane} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1) :
    P.price (swapRaw fun j ↦ (w j : K)) ![p,r,-r,-p] = 4 * Real.logb 2 (Fintype.card G) := by
  rw [weightedSwap_diameter_price_eq, swapRaw_one_price]
  change (dist p (-p) + dist r (-r)) * _ = _
  have hd (v : Plane) (hv : ‖v‖ = 1) : dist v (-v) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, hv]
    norm_num
  rw [hd p hp, hd r hr]
  norm_num

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/FiniteFourier/CharacterSaturation.lean
section

/-! # The character-table price on every rectangle

This section applies the spectral plane and copying hypotheses of the
manuscript to the actual full Fourier matrix over the input field. All
aspect ratios, including collapsed sides, are allowed.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped Classical

/-- The additional geometric properties of the planar prices in the
spectral-plane and copying theorem. -/
structure FourierPlaneLaws {K : Type*} [Field K] (P : SpectralPlacementPrices K Plane) : Prop where
  sublinear : ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), SublinearPrice (P.price T)
  flat : ∀ (S : Finset Plane) (hS : S.Nonempty), P.diagonal S = meanWidth S hS

variable {K : Type*} [Field K] {G : Type} [AddCommGroup G] [Fintype G]

theorem fourierMatrix_ne_zero (G : Type) [AddCommGroup G] (K : Type*) [Field K] :
    fourierMatrix G K ≠ 0 := by
  intro h
  have hv := congrFun (congrFun h (1 : Character G K)) (0 : G)
  simp [fourierMatrix] at hv

/-- Over a field in any universe, enumerating the characters by `G` gives a
four-leg tensor in the finite index universe of spectral placement prices. -/
theorem enumerated_fourier_rectanglePrice (P : SpectralPlacementPrices K Plane)
    (hP : FourierPlaneLaws P) (h : Admissible G K) (e : G ≃ Character G K)
    {L W : ℝ} (hL : 0 ≤ L) :
    rectanglePrice (fourierPhasePrice P) ((fourierMatrix G K).submatrix e id) L W =
      (L + Real.sqrt (L^2 + W^2)) * Real.logb 2 (Fintype.card G) := by
  let M := (fourierMatrix G K).submatrix e id
  have hM : M ≠ 0 := by
    intro hz
    have he := congrFun (congrFun hz (e.symm 1)) 0
    simp [M, fourierMatrix] at he
  apply rectanglePrice_eq_of_twoPhases P hM
    (twoPhases_characterTable_weightedSwap h.1 (card_character G K h) e) hP.sublinear
    (phaseCommonLabel_le P hP.flat M rfl)
    (fun w p r _ _ ↦ copiedSwap_price_le P (planeCopying_of_spectralPrices P) (fun j ↦ (w j : K)) p r)
    (fourierPhasePrice_longMove (planeCopying_of_spectralPrices P) M) hL

variable {F : Type} [Field F]

/-- The spectral rectangle price of the full character table, given the
planar spectral data. It equals the common-label bound at every aspect ratio. -/
theorem fourier_rectanglePrice (P : SpectralPlacementPrices F Plane) (hP : FourierPlaneLaws P)
    (h : Admissible G F) {L W : ℝ} (hL : 0 ≤ L) :
    rectanglePrice (fourierPhasePrice P) (fourierMatrix G F) L W =
      (L + Real.sqrt (L^2 + W^2)) * Real.logb 2 (Fintype.card G) := by
  let e := Fintype.equivOfCardEq (card_character G F h).symm
  change fourierPhasePrice P (fourierMatrix G F) _ = _
  rw [← fourierPhasePrice_reindex P _ (fourierMatrix G F) e (Equiv.refl G)]
  exact enumerated_fourier_rectanglePrice P hP h e hL

/-- The exact spectral value used at the thin rectangle in the lower bound. -/
theorem fourier_rectangleValue (P : SpectralPlacementPrices F Plane) (hP : FourierPlaneLaws P)
    (h : Admissible G F) {s c : ℝ} (hs : 0 ≤ s) (hu : c^2+s^2=1) :
    rectangleValue (fourierPhasePrice P) (fourierMatrix G F) s c =
      (2:ℝ) ^ ((2+2*s)*Real.logb 2 (Fintype.card G)/(2*(c+s))) :=
  normalized_rectangle_saturation (fourierMatrix_ne_zero G F) hu
    (fourier_rectanglePrice P hP h (mul_nonneg (by norm_num) hs))

end

end

end FiniteFourier
end LinearAlgebra
end OAI

end
