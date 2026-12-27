-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.CubeLabelBinOrdinals
import OAI.Computability.BorderVNP.ResidueGeometricBranch
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Computability.VPVNP.MonicGraphRelation
import OAI.Computability.BorderVNP.DiagonalCubeNetwork

-- OAI/Computability/BorderVNP/CrossingFusionTables.lean
section

/-!
# The integral side tables of the fused cut

Only the occupation-state numbering is supplied as an argument. A mode-state
pair, a sequence of modes, and the padded bridge word are all numbered by
mixed-radix arithmetic. Out-of-range mode or bridge codes give zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing

/-- Numbering of the states at each integral energy cutoff. -/
abbrev StateNumbering := ∀ E : ℕ, Fin (stateCountAt E) ≃ EnergyState E

private def extendByZero {r t : ℕ} (f : Fin r → ℤ) (k : Fin t) : ℤ :=
  if h : k.val < r then f ⟨k.val,h⟩ else 0

private theorem sum_extendByZero {r t : ℕ} (h : r ≤ t) (f g : Fin r → ℤ) :
    ∑ k : Fin t, extendByZero f k * extendByZero g k = ∑ k, f k * g k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_trunc (hf := fun k => by simp [extendByZero, Fin.natAdd])]
  simp [extendByZero]

/-- Section 4.1 coefficient with the `2H` mode padding and explicit
numbering of the state coordinates on the two adjacent cuts. -/
noncomputable def numberedFactor {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (E : ℕ) (reverse left : Bool) (u : Fin ((2*H)*stateCountAt (E+H)))
    (x : Fin q) (i : Fin (stateCountAt E)) : ℤ :=
  let jk := finProdFinEquiv.symm u
  extendByZero (fun j => w.factors E reverse left (j, num _ jk.2) x (num E i)) jk.1

private theorem numbered_contraction {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (E : ℕ) (r : Bool) (x y : Fin q) (i h : Fin (stateCountAt E)) :
    (∑ u, numberedFactor w num E r true u x i * numberedFactor w num E r false u y h) =
    ∑ jk, w.factors E r true jk x (num E i) * w.factors E r false jk y (num E h) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [numberedFactor, Equiv.symm_apply_apply]
  simp_rw [sum_extendByZero w.weight_le]
  exact (num (E+H)).sum_comp (fun K => ∑ j,
    w.factors E r true (j,K) x (num E i) * w.factors E r false (j,K) y (num E h))

private noncomputable def stepAt {H q : ℕ} (w : WireStates H q) (num : StateNumbering) (E : ℕ) :
    IntegralCrossing q (stateCountAt E) ((2*H)*stateCountAt (E+H)) ((2*H)*stateCountAt (E+H)) := by
  refine ⟨numberedFactor w num _ false true, numberedFactor w num _ false false,
    numberedFactor w num _ true true, numberedFactor w num _ true false, ?_⟩
  intro x y i h
  rw [numbered_contraction, numbered_contraction, w.coefficient_identity]
  simp

private def transportStep {q s M t t' : ℕ} (h : t=t') (T : IntegralCrossing q s (M*t) (M*t)) :
    IntegralCrossing q s (M*t') (M*t') := h ▸ T

private theorem sideFactor_transport {q s M t t' : ℕ} (h : t=t') (T : IntegralCrossing q s (M*t) (M*t))
    (left b : Bool) (x : Fin q) (j : Fin M) (i : Fin s) (k : Fin t') :
    sideFactor (transportStep h T) left b x j i k = sideFactor T left b x j i (Fin.cast h.symm k) := by
  cases h
  rfl

/-- One numbered step uses the same wire-label slice at every incoming
energy. Its four arrays retain the actual coefficients from Appendix A. -/
noncomputable def numberedStep {H q : ℕ} (w : WireStates H q) (num : StateNumbering) (d : ℕ) :
    IntegralCrossing q (stateCountAt (d*H)) ((2*H)*stateCountAt ((d+1)*H))
      ((2*H)*stateCountAt ((d+1)*H)) :=
  transportStep (congrArg stateCountAt (Nat.succ_mul d H).symm) (stepAt w num (d*H))

/-- Numbered next state interpreted at the cutoff used by the operator. -/
def nextState (num : StateNumbering) (d H : ℕ) (k : Fin (stateCountAt ((d+1)*H))) :
    EnergyState (d*H+H) := num _ (Fin.cast (congrArg stateCountAt (Nat.succ_mul d H)) k)

/-- Each factor in the opened state-path expansion is exactly one of the
four signed coefficient tables, with zero at unused mode codes. -/
theorem sideFactor_numbered {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (d : ℕ) (left b : Bool) (x : Fin q) (j : Fin (2*H))
    (i : Fin (stateCountAt (d*H))) (k : Fin (stateCountAt ((d+1)*H))) :
    sideFactor (numberedStep w num d) left b x j i k =
      if h : j.val < w.weight then w.factors (d*H) (!b) (if b then left else !left)
        (⟨j.val,h⟩, nextState num d H k) x (num _ i) else 0 := by
  rw [numberedStep, sideFactor_transport]
  cases left <;> cases b <;>
    change numberedFactor w num _ _ _ (finProdFinEquiv (j,_)) x i = _ <;>
    simp [numberedFactor, extendByZero, nextState]

private def cutNumbering (d M s : ℕ) :
    (Fin d → Fin M) × Fin s ≃ Fin (M^d*s) :=
  (finFunctionFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The ceiling in the manuscript accommodates every mixed-radix bridge code. -/
theorem cut_capacity (m d : ℕ) (hm : 0 < m) :
    (2*leastEnergy m)^d * stateCountAt (d*leastEnergy m) ≤ (2^m)^(bridgePorts m d) := by
  let H := leastEnergy m
  have hH : (0:ℝ) < H := by exact_mod_cast (leastEnergy_spec m).1
  have hq : (0:ℝ) < stateCountAt (d*H) := by exact_mod_cast cutoffCount_pos _
  have h := Nat.le_ceil ((d * Real.logb 2 (2*(H:ℝ)) + Real.logb 2 (stateCountAt (d*H))) / m)
  have hlog : Real.logb 2 (((2*H)^d * stateCountAt (d*H) : ℕ):ℝ) ≤ (m * bridgePorts m d : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.logb_mul (by positivity) hq.ne', Real.logb_pow, Nat.cast_mul, mul_comm (m:ℝ)]
    exact (div_le_iff₀ (by exact_mod_cast hm)).mp h
  have hp : (0:ℝ) < (((2*H)^d * stateCountAt (d*H):ℕ):ℝ) := by push_cast; positivity
  have hc := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).mp hlog
  rw [Real.rpow_natCast] at hc
  rw [← pow_mul]
  exact_mod_cast hc

/-- The side tensor as a function of `d` terminal ports and `p₀` bridge ports.
The bridge word decodes to the old modes and final state, with unused words
sent to zero. -/
noncomputable def sideTable {m : ℕ} (w : WireStates (leastEnergy m) (2^m)) (num : StateNumbering)
    (left : Bool) (d : ℕ) (b : Fin d → Bool) (x : Fin d → Fin (2^m))
    (u : Fin (bridgePorts m d) → Fin (2^m)) : ℤ :=
  extendByZero (fun i =>
    let jk := (cutNumbering d (2*leastEnergy m) (stateCountAt (d*leastEnergy m))).symm i
    fusedSide (numberedStep w num) left d b x jk.1 jk.2) (finFunctionFinEquiv u)

/-- Section 4.2's antipodal tensor with the full cut padded to base-`2^m`
ports. Every one of the `2^d` summands uses the same port count. -/
theorem sideTable_identity {m : ℕ} (hm : 0 < m)
    (w : WireStates (leastEnergy m) (2^m)) (num : StateNumbering) (d : ℕ)
    (x y : Fin d → Fin (2^m)) :
    (∑ b, ∑ u, sideTable w num true d b (sideInputs b x y) u *
      sideTable w num false d b (sideInputs b y x) u) = ∏ i, if x i = y i then 1 else 0 := by
  have vacuum : stateCountAt (0 * leastEnergy m) = 1 := by
    simp [stateCountAt, cutoffCount, Lemmata.FockCircuits.partitionDimension_zero]
  rw [← fusedSides_identity vacuum (numberedStep w num)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [sideTable]
  rw [finFunctionFinEquiv.sum_comp (fun i => _ * _), sum_extendByZero (cut_capacity m d hm)]
  rw [← (cutNumbering d (2*leastEnergy m) (stateCountAt (d*leastEnergy m))).sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingFusionBinary.lean
section

/-!
# Binary fields for a uniformly checkable fused cut

Each mode and the final occupation rank get their own fixed-width binary
field. This costs at most two extra base-`2^m` ports when `D ≤ m`, and each
field bit can then be checked at a single fixed position on a bridge port.
The exact mixed-radix encoding is given in `CrossingFusionTables`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP VPVNP.Crossing Filter
open scoped Topology

/-- The actual dynamic-programming numbering used in the checkable side tables. -/
def rankedStates : StateNumbering := fun E => (StateIndex.energyStateEquiv E).symm

/-- One bit position for a mode label or for the final occupation-state rank. -/
abbrev CutBit (d M s : ℕ) := (Fin d × Fin (Nat.clog 2 M)) ⊕ Fin (Nat.clog 2 s)

private theorem clog_lt (a : ℕ) (ha : 0 < a) :
    (Nat.clog 2 a : ℝ) < Real.logb 2 a + 1 := by
  rw [← Real.natCeil_logb_natCast]
  exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast ha))

/-- At the manuscript's direction count the field-wise padding requires at
most two extra bridge ports. -/
theorem binary_capacity {m d : ℕ} (hm : 0 < m) (hd : d ≤ m) :
    d * Nat.clog 2 (2*leastEnergy m) + Nat.clog 2 (stateCountAt (d*leastEnergy m)) ≤
      (bridgePorts m d + 2)*m := by
  let H := leastEnergy m
  have hH : 0 < H := (leastEnergy_spec m).1
  have h₁ := (clog_lt (2*H) (by omega)).le
  have h₂ := (clog_lt (stateCountAt (d*H)) (VPVNP.Crossing.cutoffCount_pos _)).le
  have h₃ := Nat.le_ceil (((d:ℝ)*Real.logb 2 (2*(H:ℝ))+Real.logb 2 (stateCountAt (d*H)))/m)
  have h₄ := (div_le_iff₀ (show (0:ℝ)<m by exact_mod_cast hm)).mp h₃
  change _ ≤ (bridgePorts m d : ℝ) * m at h₄
  push_cast at h₁
  have hdm : (d:ℝ) ≤ m := by exact_mod_cast hd
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact_mod_cast (show (d:ℝ)*(Nat.clog 2 (2*H):ℝ) + Nat.clog 2 (stateCountAt (d*H)) ≤
      (bridgePorts m d+2:ℝ)*m by nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        h₂, h₄, hdm, hm1])

/-- Contiguous placement of the individual fields across the bridge ports. -/
def cutBitAddress {d M s p m : ℕ} (fits : d * Nat.clog 2 M + Nat.clog 2 s ≤ p*m) :
    CutBit d M s ↪ Fin p × Fin m :=
  ((((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).toEmbedding).trans
    (Fin.castLEEmb fits)).trans finProdFinEquiv.symm.toEmbedding

/-- The bit selected by a field coordinate in the modes and the occupation rank. -/
def cutValueBit {d M s : ℕ} (v : (Fin d → Fin M) × Fin s) : CutBit d M s → Bool
  | .inl (i,b) => (v.1 i).val.testBit b.val
  | .inr b => v.2.val.testBit b.val

private theorem fin_testBits_injective (t : ℕ) :
    Function.Injective (fun a : Fin t => fun b : Fin (Nat.clog 2 t) => a.val.testBit b.val) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < Nat.clog 2 t
  · exact congrFun hij ⟨b,hb⟩
  · have h := (Nat.le_pow_clog Nat.one_lt_two t).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb))
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le h), Nat.testBit_eq_false_of_lt (j.isLt.trans_le h)]

private theorem cutValueBit_injective {d M s : ℕ} :
    Function.Injective (cutValueBit (d := d) (M := M) (s := s)) := by
  intro u v h
  apply Prod.ext
  · funext i
    apply fin_testBits_injective M
    exact funext (fun b => congrFun h (.inl (i,b)))
  · apply fin_testBits_injective s
    exact funext (fun b => congrFun h (.inr b))

/-- The bridge tuple seen by the two tensors, with zeroes at all unused bit
positions. The embedding is fixed before either tensor is evaluated. -/
noncomputable def binaryBridge {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) : Fin p → Fin (2^m) := fun a =>
  (RAMSerialization.wordBits m).symm (fun b => Function.extend addr (cutValueBit v) (fun _ => false) (a,b))

/-- Checking an occupied bridge position reads exactly its original bit. -/
theorem binaryBridge_bit {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) (b : CutBit d M s) :
    ((binaryBridge addr v (addr b).1).val).testBit (addr b).2.val = cutValueBit v b := by
  rw [LiveHeader.testBit_wordBits, binaryBridge, Equiv.apply_symm_apply, Prod.mk.eta]
  exact addr.injective.extend_apply _ _ _

/-- Bits outside the fields are zero and do not supply extra encodings. -/
theorem binaryBridge_unused {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) (a : Fin p × Fin m) (h : a ∉ Set.range addr) :
    ((binaryBridge addr v a.1).val).testBit a.2.val = false := by
  rw [LiveHeader.testBit_wordBits, binaryBridge, Equiv.apply_symm_apply, Prod.mk.eta]
  exact Function.extend_apply' _ _ _ h

/-- There is at most one internal mode sequence and occupation rank for a given bridge word. -/
theorem binaryBridge_injective {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m) :
    Function.Injective (binaryBridge addr) := by
  intro u v huv
  apply cutValueBit_injective
  funext b
  rw [← binaryBridge_bit addr u b, ← binaryBridge_bit addr v b, huv]

/-- Sum of a product of two zero-padded tables along a common injective port encoding. -/
theorem sum_padded_tables {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) (a b : I → ℤ) :
    (∑ j, Function.extend e a (fun _ => 0) j * Function.extend e b (fun _ => 0) j) =
      ∑ i, a i * b i := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image e.injective.injOn]
  · simp only [e.injective.extend_apply]
  · intro j _ hj
    have h : ¬ ∃ i, e i = j := by simpa using hj
    simp only [Function.extend_apply' _ _ _ h, zero_mul]

/-- The side table with bit fields, expressed directly on the canonical state
numbering and padded by zero on unavailable bridge words. -/
noncomputable def binarySide {m d p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) (x : Fin d → Fin (2^m)) (u : Fin p → Fin (2^m)) : ℤ :=
  Function.extend (binaryBridge addr) (fun v =>
    fusedSide (numberedStep w rankedStates) left d b x v.1 v.2) (fun _ => 0) u

/-- The cut tensor identity with the explicit state-ranking algorithm and binary fields. -/
theorem binarySide_identity {m d p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (x y : Fin d → Fin (2^m)) :
    (∑ b, ∑ u, binarySide w addr true b (sideInputs b x y) u *
      binarySide w addr false b (sideInputs b y x) u) = ∏ i, if x i = y i then 1 else 0 := by
  have vacuum : stateCountAt (0 * leastEnergy m) = 1 := by
    simp [stateCountAt, cutoffCount, Lemmata.FockCircuits.partitionDimension_zero]
  rw [← fusedSides_identity vacuum (numberedStep w rankedStates)]
  apply Finset.sum_congr rfl
  intro b _
  let e := Function.Embedding.mk _ (binaryBridge_injective addr)
  change (∑ u, Function.extend e _ _ u * Function.extend e _ _ u) = _
  rw [sum_padded_tables, Fintype.sum_prod_type]

/-- Two extra ports still leave the displacement margin from §4.4 at every
sufficiently large width. -/
theorem binary_bridge_eventual {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m ∧
      ((bridgePorts m (directions c₀ m) + 2 : ℕ):ℝ) ≤ 21/20 * Real.sqrt (directions c₀ m) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hc)
  have hm : ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m := by
    filter_upwards [hs.eventually_ge_atTop c₀] with m h
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (directions c₀ m:ℝ) ≤ c₀ * Real.sqrt m := Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
      _ ≤ _ := by simpa only [Function.comp_apply, Real.mul_self_sqrt (Nat.cast_nonneg m)] using
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  have htwo : Tendsto (fun m : ℕ => (2:ℝ) / Real.sqrt (directions c₀ m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hd))
  have h := (bridgePorts_limit hd hm).add htwo
  rw [add_zero] at h
  filter_upwards [hm, h.eventually_lt_const (by norm_num : (1:ℝ)<21/20), hd.eventually_gt_atTop 0]
    with m hdm hlim hdpos
  rw [← add_div] at hlim
  refine ⟨hdm, ?_⟩
  push_cast
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hdpos))).mp hlim).le

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanPacked.lean
section

/-! # Packing the crossing bits with the incident-row label chooser

The algorithm visits every cell once in a prescribed order. Its choices balance the
live cable widths and incoming data simultaneously, and therefore determine an injection
of the live bits into the common packet capacity in Section 8.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Integer labels selected using the two sets of actual bits. -/
noncomputable def meanPackedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  MeanChoice.follow (MeanChoice.loads (fun b : LiveBit N cell => crossSrc N cell b.1)
    (fun b : LiveBit N cell => crossDst N cell b.1) (fun b : Balancing.Bits dataWidth => recv b.1))
    cs ∅ (fun _ => 0)

/-- Product labels decoded from the chosen numeric codes. -/
noncomputable def meanPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ meanPackedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- The incident-row chooser satisfies both capacity inequalities on the packed network. -/
theorem meanPackedLoads (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ)
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have slack := h.variance
  change (Z : ℝ)^2*(4*W*M)+Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at slack
  rw [← hzR] at slack
  obtain ⟨hc,ha⟩ := MeanChoice.balanced (z := z)
    (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
    (fun b : Balancing.Bits dataWidth => recv b.1) cs nodup cover W M (fun b => b.1.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence slack
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (meanPackedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    meanPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, meanPackedCodes, z, Z] using hx

/-- The physical crossing-bit embedding obtained by the incident-row chooser. -/
noncomputable def meanPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (meanPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (meanPackedLoads N cell recv dataWidth
      cs nodup cover n d hd h).1

/-- Exact bin and offset after labeling. This applies also to an edge whose endpoint labels agree. -/
theorem meanPackedEmbedding_address (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    let s := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb h ⟨e,j⟩
    s.1 = (label (crossSrc N cell e), label (crossDst N cell e)) ∧
      s.2.val = intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  exact packedSlot_address N cell ord _ _ _ _ e j

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
