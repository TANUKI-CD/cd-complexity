-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeISARowAccumDecoder
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.CubeISAOwnedDigits
import OAI.Computability.BorderVNP.CrossingJunctionCost
import OAI.Computability.BorderVNP.CubeMeanPacked
import OAI.Computability.BorderVNP.CrossingSplitRate
import OAI.Computability.BorderVNP.TeamNativeNonzeroCongr
import OAI.Computability.BorderVNP.ResidueGeometricBranch

-- OAI/Computability/BorderVNP/CrossingNetworkSplit.lean
section

/-!
# Closure of the three-junction layouts

The parameters of each first-side split vary independently in (4.3). Contracting
against the fixed opposite sides and summing is polynomial in all those parameters.
Each actual split gives genuine local tables on the same fixed layouts, so this
polynomial map puts the full tensor in the closure of sums of these networks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP
open scoped BigOperators

/-- The two-side contraction at the external ports. The same bridge label is read on
both sides, while opposite terminals enter the two side tables. -/
noncomputable def sidesContraction {D p m : ℕ} {K : Type*} [CommSemiring K]
    (A opposite : (Fin D → Bool) → ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (x : Ports (fun _ : Fin D × Bool => m)) : K :=
  ∑ o, ∑ j, opposite o (junctionLabels m (fun i => !o i) x j) * A o (junctionLabels m o x j)

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- Replacing each approximated side by an actual balanced split gives tables on
these same finite network layouts. Only the tensor entries vary inside the closure. -/
theorem split_contraction_mem_closure
    (A opposite : (Fin D → Bool) → ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (hA : ∀ o, A o ∈ imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2 ^ m)) K r))
    (g : BalancedPlacements D p) :
    sidesContraction A opposite ∈ imageClosure
      (Set.range fun tab : ∀ t, (g.net m r t).Tables K => fun x => ∑ t, (g.net m r t).value (tab t) x) := by
  classical
  let S := balancedCutSums (Fin D ⊕ Fin p) (Fin (2 ^ m)) K r
  have hRange : Set.range (fun u : S => u.val) = S := Set.Subset.antisymm
    (fun _ ⟨u, hu⟩ => hu ▸ u.property) (fun u hu => ⟨⟨u, hu⟩, rfl⟩)
  let Q (x : Ports (fun _ : Fin D × Bool => m)) :
      MvPolynomial ((_ : Fin D → Bool) × ((Fin D ⊕ Fin p) → Fin (2 ^ m))) K :=
    ∑ o, ∑ j, C (opposite o (junctionLabels m (fun i => !o i) x j)) * X ⟨o, junctionLabels m o x j⟩
  have h := imageClosure_joint_contraction (fun (_ : Fin D → Bool) (u : S) => u.val) A
    (fun o => hRange.symm ▸ hA o) Q
  simp only [Q, map_sum, map_mul, eval_C, eval_X, Sigma.uncurry] at h
  apply imageClosure_mono _ h
  rintro y ⟨u, rfl⟩
  have hu (o : Fin D → Bool) := (u o).property
  choose F hF using hu
  refine ⟨fun t : LayoutIndex D p => junctionTables t.1 t.2.val (g.moved t) (g.point t) (g.in_ball t)
    (F t.1 t.2.val) (opposite t.1), ?_⟩
  funext x
  simp only [BalancedPlacements.net, Fintype.sum_prod_type, junctionNetwork_value]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, hF o (junctionLabels m o x j)]
  congr 1
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact (Finset.sum_coe_sort (balancedCuts D p) (fun I => (F o I).matrix
    (fun i => junctionLabels m o x j i.val) (fun i => junctionLabels m o x j i.val)))

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingBorderNetwork.lean
section

/-!
# The border identity with a strict wire saving

For a fixed width, the orientation sum of the two explicitly numbered integral side
tables is the antipodal tensor. Replacing its first sides by independent balanced
approximations yields fixed, affordable three-junction networks. Border interpolation
and the selector charge then give an exact paid identity at a positive multiple of
the original width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- A pair of integer side tensors with `D` terminal groups and `p` bridge groups.
The orientation selects one terminal from each antipodal pair. -/
abbrev SidePair (D p m : ℕ) :=
  Bool → (Fin D → Bool) → (Fin D → Fin (2^m)) → (Fin p → Fin (2^m)) → ℤ

/-- Extend the integer entries to a field and collect the two types of ports into one tensor. -/
def fieldSide (K : Type*) [Field K] (B : SidePair D p m)
    (left : Bool) (o : Fin D → Bool) (labels : (Fin D ⊕ Fin p) → Fin (2^m)) : K :=
  B left o (fun i ↦ labels (.inl i)) (fun i ↦ labels (.inr i))

/-- An exact sum of fused two-side integer contractions, before extension to a field. -/
def IsAntipodalDecomposition (B : SidePair D p m) : Prop :=
  ∀ x y, (∑ o, ∑ j, B true o (sideInputs o x y) j * B false o (sideInputs o y x) j) =
    ∏ i, if x i = y i then 1 else 0

/-- The integral mixed-radix side as a field-valued tensor on the terminal and bridge parties. -/
noncomputable abbrev scalarSide (K : Type*) [Field K] (w : WireStates (leastEnergy m) (2 ^ m))
    (num : StateNumbering) (D : ℕ) :=
  fieldSide K (fun left ↦ sideTable w num left D)

/-- Contracting the integral fused sides on bit-word ports gives the antipodal tensor
after any change of characteristic. -/
theorem sidesContraction_fieldSide (B : SidePair D p m) (hB : IsAntipodalDecomposition B) :
    sidesContraction (fieldSide K B true) (fieldSide K B false) =
      antipodalTensor K D m := by
  classical
  funext x
  let X (i : Fin D) := cableLabels m (x (i,true))
  let Y (i : Fin D) := cableLabels m (x (i,false))
  have h := congrArg (Int.castRingHom K) (hB X Y)
  simp only [map_sum, map_mul, map_prod, apply_ite, map_one, map_zero] at h
  have hL (o : Fin D → Bool) (j : Fin p → Fin (2^m)) :
      fieldSide K B true o (junctionLabels m o x j) =
        (B true o (sideInputs o X Y) j : ℤ) := by
    unfold fieldSide
    congr 2
    funext i
    cases ho : o i <;> simp [X, Y, junctionLabels, sideLabels, sideInputs, ho] <;> rw [ho]
  have hR (o : Fin D → Bool) (j : Fin p → Fin (2^m)) :
      fieldSide K B false o (junctionLabels m (fun i ↦ !o i) x j) =
        (B false o (sideInputs o Y X) j : ℤ) := by
    unfold fieldSide
    congr 2
    funext i
    cases ho : o i <;> simp [X, Y, junctionLabels, sideLabels, sideInputs, ho] <;> rw [ho] <;> rfl
  unfold sidesContraction
  simp_rw [hL, hR]
  have heq : (∏ i, if X i = Y i then (1 : K) else 0) = antipodalTensor K D m x := by
    rw [Fintype.prod_boole]
    simp only [X, Y, Equiv.apply_eq_iff_eq, antipodalTensor, eq_comm]
  rw [← heq, ← h]
  apply Finset.sum_congr rfl
  intro o _
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Section 4.4, including the actual fixed topologies, the finite term count,
antipodal placement and bit-cable cost. The hypothesis is exactly the balanced
border approximation (4.3) of each of the first sides. -/
theorem antipodal_border_networks_of_decomposition (B : SidePair D p m) (hB : IsAntipodalDecomposition B)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K B true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (p)) (Fin (2^m)) K r)) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 2 ^ (D + (D + p)) ∧
      ∃ N : Fin L → Network D (Fin D × Bool) (fun _ ↦ m),
        (∀ i, (N i).PlacedAt antipodalPosition) ∧
        (∀ i, (N i).cost ≤ 2 * D * m - m/500) ∧
        antipodalTensor K D m ∈ imageClosure
          (Set.range fun T : ∀ i, (N i).Tables K ↦ ∑ i, (N i).value (T i)) := by
  classical
  obtain ⟨g, hcost⟩ := exists_balancedPlacements hD hp hlarge hrank
  let e := (Fintype.equivFin (LayoutIndex D p)).symm
  let N (i : Fin (Fintype.card (LayoutIndex D p))) := g.net m r (e i)
  have h := split_contraction_mem_closure (fieldSide K B true)
    (fieldSide K B false) hA g
  rw [sidesContraction_fieldSide B hB] at h
  refine ⟨_, card_layoutIndex_pos (D := D) (p := p) (by omega), card_layoutIndex_le D p,
    N, fun _ _ ↦ rfl, fun i ↦ hcost (e i), imageClosure_mono ?_ h⟩
  rintro _ ⟨tab, rfl⟩
  refine ⟨fun i ↦ tab (e i), ?_⟩
  funext x
  simp only [Finset.sum_apply]
  exact e.sum_comp fun i ↦ (g.net m r i).value (tab i) x

/-- Choosing the dimension constant as on page 14 pays for the broadcast selector.
The resulting finite identity is exact over the same field as the approximations. -/
theorem paidIdentity_of_decomposition (hm : 0 < m) (B : SidePair D p m) (hB : IsAntipodalDecomposition B)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K B true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (p)) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) := by
  obtain ⟨L, hL, hcount, N, hplace, hcost, hclosure⟩ :=
    antipodal_border_networks_of_decomposition B hB hD hp hlarge hrank hA
  exact paidIdentity_of_border (by omega) hL N (fun T ↦ T) hclosure hplace hcost
    (strict_selector_budget hm hD hp hc hdir hcount hL le_rfl)

/-- Application to the manuscript’s mixed-radix encoding of the integral side tables. -/
theorem paidIdentity_of_balanced_sides (hm : 0 < m) (w : WireStates (leastEnergy m) (2 ^ m))
    (num : StateNumbering) (hD : 441 ≤ D) (hp : (bridgePorts m D : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, scalarSide K w num D true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (bridgePorts m D)) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) :=
  paidIdentity_of_decomposition hm (fun left ↦ sideTable w num left D)
    (sideTable_identity hm w num D) hD hp hlarge hrank hA hc hdir

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingBinaryBorderNetwork.lean
section

/-!
# Border shortening for the binary-field encoding of the fused sides

The state rank and crossing modes may occupy separately rounded binary fields.
The concrete decoding identity uses the dynamic-programming state numbering and
still gives an exact antipodal contraction. The two extra padded bridge groups
are charged in the same width estimate as the mixed-radix construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- Independent approximations of the explicitly checkable binary first sides produce
an exact shortening identity after one tensor power. -/
theorem paidIdentity_of_binary_sides (hm : 0 < m) (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K (binarySide w addr) true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) :=
  paidIdentity_of_decomposition hm (binarySide w addr) (binarySide_identity w addr)
    hD hp hlarge hrank hA hc hdir

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingSplitProjection.lean
section

/-!
# Equation (4.3) for the signed source polynomial

The degree-`n` coefficient vector is approximated over the specified ambient field.
The substitution is applied to the exact degree-`n` component. The selected degree-`ℓ`
coefficients then have a balanced factorization in closure with a common rank bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J] {n s : ℕ}

/-- The balanced split of a projected side of the signed polynomial, with explicit
gate and rank overhead. The target is the closure of the sums, prior to any choice
of approximating tables at a boundary point. -/
theorem Pstar_projection_balancedCutSums (A : (I → J) → K)
    (φ : Projection K (Fin n × Bool) (I × J))
    (hφ : φ.hom (map (Int.castRingHom K) (Pstar n)) = sidePolynomial A)
    (hI : 3 ≤ Fintype.card I)
    (approx : geometricApprox n s (map (Int.castRingHom K) (Pstar n))) :
    A ∈ imageClosure (balancedCutSums I J K (splitWidth n (Fintype.card I) (Fintype.card J) s)) := by
  have hh := geometricApprox_projection φ (Fintype.card I) approx
  rw [homogeneousComponent_eq_self ((Pstar_isHomogeneous n).map (Int.castRingHom K)), hφ] at hh
  simpa only [coeff_sidePolynomial] using geometricApprox_balancedCutSums hI hh
    (r := splitWidth n (Fintype.card I) (Fintype.card J) s) le_rfl

/-- Pinning the program and taking its one-hot choices gives the complete splitting
step of §4.3 for a verified signed side program, including rejection of malformed rows. -/
theorem oneHot_balancedCutSums {P : Type*} [Fintype P]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) (A : (I → J) → ℤ)
    (correct : ∀ a, signedCount (oneHotWord layout pins a) = A a)
    (reject : ∀ x : Fin n → Bool, (∀ u, x (layout.symm (.inl u)) = pins u) →
      (¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) → signedCount x = 0)
    (hI : 3 ≤ Fintype.card I)
    (approx : geometricApprox n s (map (Int.castRingHom K) (Pstar n))) :
    (fun a => (A a : K)) ∈
      imageClosure (balancedCutSums I J K (splitWidth n (Fintype.card I) (Fintype.card J) s)) :=
  Pstar_projection_balancedCutSums _ _ (oneHotProjection_Pstar K layout pins A correct reject) hI approx

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFromApproximation.lean
section

/-!
# From an exceptional border approximation to a fixed shortening

All wire-width, dimension, group and rank estimates hold simultaneously from
one absolute length threshold. At any such length where the fused signed
programs are projections of the universal polynomial, a circuit meeting
(4.2) supplies a fixed paid antipodal identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing
universe u

open Filter MvPolynomial VPVNP

/-- The two-padded-port encoding of the side programs, specialized by honest
variable-or-scalar projections of the signed universal source. -/
def HasBinarySideProjections (K : Type*) [Field K] (n m D : ℕ) : Prop :=
  let p := bridgePorts m D + 2
  ∃ (w : WireStates (leastEnergy m) (2^m))
      (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m),
    ∀ o : Fin D → Bool, ∃ φ : Projection K (Fin n × Bool) ((Fin D ⊕ Fin p) × Fin (2^m)),
      φ.hom (map (Int.castRingHom K) (Pstar n)) = sidePolynomial (fieldSide K (binarySide w addr) true o)

private theorem alphabet_le_source {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n : ℕ} (hn : 0 < n) :
    2 ^ width c n ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn'
  have hm : (width c n : ℝ) ≤ Real.logb 2 n :=
    (Nat.floor_le (mul_nonneg hc.le hl)).trans (mul_le_of_le_one_left hl hc1)
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm
  rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)] at hp
  exact_mod_cast hp

private theorem group_count_le_alphabet {D p m : ℕ} (hD : 441 ≤ D) (hdm : D ≤ m)
    (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D) : D + p ≤ 2^m := by
  have hr : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  have hpr : (p : ℝ) ≤ D := by
    nlinarith only [hp, mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (D:ℝ)),
      Real.mul_self_sqrt (Nat.cast_nonneg D), Real.sqrt_nonneg (D:ℝ)]
  have hpd : p ≤ D := by exact_mod_cast hpr
  have hm : 2 * m ≤ 2^m := by
    cases m with
    | zero => norm_num
    | succ k => rw [pow_succ]; have h := Nat.lt_two_pow_self (n := k); omega
  omega

/-- Numerical estimates needed for the placement, valid at every sufficiently large
input length and with the same bounds for all orientations and scalar fields. -/
theorem eventual_layout_dimensions {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc₁ : c₁ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let m := width c₁ n
      let D := directions c₀ m
      let p := bridgePorts m D + 2
      0 < m ∧ 441 ≤ D ∧ D ≤ m ∧ (p : ℝ) ≤ 21/20 * Real.sqrt D ∧
        100 ≤ (m : ℝ) * Real.sqrt D ∧ D + p ≤ n ∧ 2^m ≤ n := by
  have hm := tendsto_width h₁
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hroot.const_mul_atTop h₀)
  filter_upwards [hm.eventually (binary_bridge_eventual h₀),
    (hd.comp hm).eventually_ge_atTop 441, hm.eventually_ge_atTop 100,
    eventually_gt_atTop (0 : ℕ)] with n hcap hD hm' hn
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  change D ≤ m ∧ (p : ℝ) ≤ 21/20 * Real.sqrt D at hcap
  change 441 ≤ D at hD
  change 100 ≤ m at hm'
  have hq := alphabet_le_source h₁ hc₁ hn
  refine ⟨by omega, hD, hcap.1, hcap.2, ?_, (group_count_le_alphabet hD hcap.1 hcap.2).trans hq, hq⟩
  have hrootD : 1 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ D by omega))
  exact (show (100:ℝ) ≤ m by exact_mod_cast hm').trans (le_mul_of_one_le_right (Nat.cast_nonneg m) hrootD)

/-- Applying degree-component approximation, (4.3), the actual rank-bounded networks
and their selector charge at the same length. In particular, all three parameters
`m,D,t` of the resulting fixed shortening are positive and `D≥2`. -/
theorem eventually_paidIdentity_of_small_approximation {c₀ c₁ : ℝ}
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc₁ : c₁ ≤ 1) (hc₀ : 6 * c₀ ^ 2 < 1/500) :
    ∀ᶠ n : ℕ in atTop, let m := width c₁ n
      let D := directions c₀ m
      ∀ (K : Type u) [Field K], HasBinarySideProjections K n m D → ∀ s : ℕ,
        (s : ℝ) ≤ (2 : ℝ) ^ (1/100 * (m * Real.sqrt D)) →
        geometricApprox n s (map (Int.castRingHom K) (Pstar n)) →
        2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m)) := by
  filter_upwards [eventual_layout_dimensions h₀ h₁ hc₁, eventually_splitWidth_le h₀ h₁] with n hg hr
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  obtain ⟨hm, hD, _, hp, hlarge, hℓ, hq⟩ := hg
  change 441 ≤ D at hD
  change (p : ℝ) ≤ 21/20 * Real.sqrt D at hp
  change ∀ (K : Type u) [Field K], HasBinarySideProjections K n m D → ∀ s : ℕ,
    (s : ℝ) ≤ (2 : ℝ) ^ (1/100 * (m * Real.sqrt D)) →
    geometricApprox n s (map (Int.castRingHom K) (Pstar n)) →
    2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m))
  intro K _ hprojection s hs happrox
  obtain ⟨w, addr, hproj⟩ := hprojection
  let r := splitWidth n (D+p) (2^m) s
  have hR : (r : ℝ) ≤ (2:ℝ)^(1/50 * m * Real.sqrt D) := by
    have h := hr (D+p) (2^m) s hℓ hq (show (s : ℝ) ≤ (2:ℝ)^((m * Real.sqrt D)/100) by
      convert hs using 2; ring)
    convert h using 2; ring
  have hA (o : Fin D → Bool) : fieldSide K (binarySide w addr) true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2^m)) K r) := by
    obtain ⟨φ, hφ⟩ := hproj o
    have hcard : 3 ≤ Fintype.card (Fin D ⊕ Fin p) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    simpa only [r, Fintype.card_sum, Fintype.card_fin] using
      Pstar_projection_balancedCutSums _ φ hφ hcard happrox
  have hdir : (D : ℝ) ≤ c₀ * Real.sqrt m :=
    Nat.floor_le (mul_nonneg h₀.le (Real.sqrt_nonneg _))
  obtain ⟨t, ht, he⟩ := paidIdentity_of_binary_sides hm w addr hD hp hlarge hR hA hc₀ hdir
  exact ⟨by omega, t, Nat.mul_pos ht hm, he⟩

end Crossing

end BorderVNP
end Computability
end OAI

end
