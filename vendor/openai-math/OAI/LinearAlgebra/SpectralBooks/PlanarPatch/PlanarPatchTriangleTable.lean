-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.LinearAlgebra.SpectralBooks.StudentHeight
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.PlanarSlotIntervals
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import OAI.LinearAlgebra.SpectralBooks.PortWiring
import Mathlib.Data.Fintype.BigOperators

-- OAI/LinearAlgebra/SpectralBooks/CrossingShortening.lean
section

/-!
# A fixed-format shortening from strict spectral comparison

The terminals and pair costs here are concrete. The only spectral inputs to the
final theorem are the price gap and its implication, by strict spectral comparison,
for restrictions of tensor powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

/-- The center's coordinate is trivial; each signed endpoint carries a bit string. -/
def AxisLeg {D : ℕ} (m : ℕ) : AxisSite D → Type
  | none => Unit
  | some _ => BitString m

/-- `C_{D,m}` as a tensor with a separate coordinate at every site. -/
def crossingTensor (F : Type*) [CommSemiring F] (D m : ℕ)
    (x : ∀ i : AxisSite D, AxisLeg m i) : F :=
  crossingEntry F (x none) (fun i => x (some (i, false))) (fun i => x (some (i, true)))

/-- A wire on the given pair. Its order only names its two ends. -/
def axisWire {D : ℕ} (e : AxisPair D) (width : ℕ) : Wire (AxisSite D) :=
  ⟨e.val.out.1, e.val.out.2, endpoints_ne e, width⟩

/-- The fixed-format hypothesis of the shortening criterion, witnessed by networks all
of whose wires join marked positions. Arbitrary local tables are allowed. -/
def ShortenedCrossing (F : Type*) [CommSemiring F] (D m : ℕ) : Prop :=
  ∃ (A : ℕ) (budget : ℝ) (count : Fin A → ℕ)
      (wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D))
      (T : (a : Fin A) → LocalTables (B := AxisLeg m) (wires a) F),
    0 < A ∧
    (∀ x, crossingTensor F D m x = ∑ a, network (wires a) (T a) x) ∧
    (∀ a, ∑ t, wireCost (fun p q => dist (axisPoint p) (axisPoint q)) (wires a t) ≤ budget) ∧
    budget + 2 * D * Real.logb 2 A < 2 * D * m

/-- A strict spectral comparison giving the stated repeated restrictions supplies
a concrete shortening, after paying for selection among all powers of the wires. -/
theorem exists_shortenedCrossing {F X : Type*} [CommSemiring F] [TopologicalSpace X]
    [CompactSpace X] {D : ℕ} (hD : 2 ≤ D)
    (price : AxisPair D → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / axisLength e) * price e x)
    (comparison : ∀ (m : ℕ), 0 < m → ∀ b : AxisPair D → ℕ, (∀ e, 0 < b e) →
      (∀ x, ∃ e, (m : ℝ) * crossing x < b e * price e x) →
      ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, 0 < j → RestrictsWirePower (crossingTensor F D (m * j))
        (fun e => axisWire e (b e)) K j) :
    ∃ n : ℕ, 0 < n ∧ ShortenedCrossing F D n := by
  classical
  let i : Fin D := ⟨0, by omega⟩
  have : Nonempty (AxisPair D) := ⟨⟨Sym2.mk none (some (i, true)), by simp⟩⟩
  obtain ⟨m, hm, b, hb, hcover, hbudget⟩ := exists_shorter_wire_products (by omega : 0 < D)
    axisLength axisLength_pos price crossing hprice hcrossing hnonneg hstrict
  obtain ⟨K, hK, hres⟩ := comparison m hm b hb hcover
  obtain ⟨j, hj, v, hcost, hsave⟩ := hbudget K hK
  let wire e := axisWire e (b e)
  obtain ⟨T, hT⟩ := restriction_copiesOfWirePower wire (crossingTensor F D (m * j)) (hres j hj)
  let W := Fin K × (Fin j → AxisPair D)
  let ord := Fintype.equivFin W
  refine ⟨m * j, Nat.mul_pos hm hj, Fintype.card W, v, fun _ => j,
    fun a => wire ∘ (ord.symm a).2, fun a => T (ord.symm a).1 (ord.symm a).2, ?_, ?_, ?_, ?_⟩
  · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact Fintype.card_pos
  · intro x
    rw [hT, ← Fintype.sum_prod_type']
    exact (ord.symm.sum_comp _).symm
  · exact fun a => hcost (ord.symm a).2
  · simpa [W, mul_assoc] using hsave

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ProfileWireCost.lean
section

/-! # Cost of the grouped wires and selector cables of one profile -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators
noncomputable section

/-- A block of `n` width-`b` strings carries exactly `n*b` bits. -/
def blockCable (n b : ℕ) : (Fin n → Fin b → Bool) ≃ (Fin (n*b) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

/-- The number of cables is fixed by the one-copy configuration. Data widths are multiples of
letter counts, and each center-to-endpoint selector cable carries `j*b` bits. -/
def profileWireCost {D A : ℕ} (count : Fin A → ℕ)
    (wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)) (π : Fin A → ℕ) (j b : ℕ) : ℝ :=
  (∑ a, ∑ u, ((π a * (wires a u).width : ℕ) : ℝ) *
    dist (axisPoint (wires a u).left) (axisPoint (wires a u).right)) +
  ∑ v : Fin D × Bool, ((j * b : ℕ) : ℝ) * dist (axisPoint none) (axisPoint (some v))

theorem profileWireCost_le {D A m j b : ℕ} {budget ν : ℝ} {count : Fin A → ℕ}
    {wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)} {π : Fin A → ℕ}
    (hπ : ∑ a, π a = j)
    (hcost : ∀ a, ∑ u, wireCost (fun p q ↦ dist (axisPoint p) (axisPoint q)) (wires a u) ≤ budget)
    (hsave : budget + 2 * D * b ≤ (1 - ν) * 2 * D * m) :
    profileWireCost count wires π j b ≤ (1 - ν) * 2 * D * m * j := by
  have hunit (v : Fin D × Bool) : dist (axisPoint none) (axisPoint (some v)) = 1 := by
    rcases v with ⟨i, e⟩
    cases e <;> simp [axisPoint]
  have hc (a : Fin A) :
      ∑ u, ((π a * (wires a u).width : ℕ) : ℝ) *
          dist (axisPoint (wires a u).left) (axisPoint (wires a u).right) ≤ (π a : ℝ) * budget := by
    simpa only [wireCost, Finset.mul_sum, Nat.cast_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hcost a) (Nat.cast_nonneg (π a))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ hc a)
  rw [← Finset.sum_mul, ← Nat.cast_sum, hπ] at hsum
  simp only [Nat.cast_mul] at hsum
  unfold profileWireCost
  simp only [hunit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right hsave (Nat.cast_nonneg j)]

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ProfileAmplification.lean
section

/-!
# Amplifying a fixed-format sum of crossing networks

Expanding a tensor power assigns one network to each word of summand indices. Concatenating
the wires of that word and multiplying its local tables realizes its summand. A common block
of copies amortizes the cost of rounding selector tags to an integral bit width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators Classical

noncomputable section

/-- An exact sum of networks with a common bound on their individual costs. -/
structure CrossingNetworkSum (F : Type*) [CommSemiring F] (D m A : ℕ) (budget : ℝ) where
  count : Fin A → ℕ
  wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)
  tables : (a : Fin A) → LocalTables (B := AxisLeg m) (wires a) F
  realizes : ∀ x, crossingTensor F D m x = ∑ a, network (wires a) (tables a) x
  cost_le : ∀ a, ∑ i, wireCost (fun p q => dist (axisPoint p) (axisPoint q)) (wires a i) ≤ budget

variable {F : Type*} [CommSemiring F] {A D m : ℕ} {budget : ℝ}

private def axisLegBlock {t : ℕ} (i : AxisSite D) (x : AxisLeg (m * t) i) (r : Fin t) :
    AxisLeg m i := match i with
  | none => ()
  | some _ => fun s => x (finProdFinEquiv (s, r))

private theorem crossingTensor_blocks (t : ℕ) (x : ∀ i : AxisSite D, AxisLeg (m * t) i) :
    crossingTensor F D (m * t) x =
      ∏ r : Fin t, crossingTensor F D m (fun i => axisLegBlock i (x i) r) := by
  exact crossingEntry_tensorPower F () (fun i => x (some (i, false))) (fun i => x (some (i, true)))

/-- A tensor power of an exact sum has one network for every word of summands. Its wires
are the concatenation of the chosen networks' wires and their costs add. -/
def CrossingNetworkSum.amplify (S : CrossingNetworkSum F D m A budget) (t : ℕ) :
    CrossingNetworkSum F D (t * m) (A ^ t) (t * budget) := by
  rw [Nat.mul_comm t m]
  let ord : (Fin t → Fin A) ≃ Fin (A ^ t) := Fintype.equivFinOfCardEq (by simp)
  let block := @axisLegBlock D m t
  have hprod (w : Fin t → Fin A) := exists_parallelNetwork
    (fun r => S.count (w r)) (fun r => S.wires (w r)) (fun r => S.tables (w r)) block
  choose c W T hentry hcost using hprod
  refine ⟨c ∘ ord.symm, W ∘' ord.symm, T ∘' ord.symm, ?_, ?_⟩
  · intro x
    rw [crossingTensor_blocks]
    simp_rw [S.realizes, Fintype.prod_sum]
    calc
      _ = ∑ w : Fin t → Fin A, network (W w) (T w) x :=
        Finset.sum_congr rfl fun w _ => (hentry w x).symm
      _ = _ := (ord.symm.sum_comp _).symm
  · intro a
    change ∑ i, wireCost _ (W (ord.symm a) i) ≤ _
    rw [hcost]
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
      (fun r _ => S.cost_le (ord.symm a r))

/-- Blocking a shortened crossing gives fixed binary tags and a positive relative saving,
including their broadcast from the origin to all endpoints. -/
theorem ShortenedCrossing.exists_profile_block (hs : ShortenedCrossing F D m) (hD : 0 < D)
    (hm : 0 < m) : ∃ (M A b : ℕ) (budget ν : ℝ),
      0 < M ∧ 0 < A ∧ 0 < ν ∧ ν < 1 ∧ budget + 2 * D * b ≤ (1 - ν) * 2 * D * M ∧
      Nonempty (Fin A ↪ (Fin b → Bool)) ∧ Nonempty (CrossingNetworkSum F D M A budget) := by
  obtain ⟨A, w, c, W, T, hA, hentry, hcost, hshort⟩ := hs
  let S : CrossingNetworkSum F D m A w := ⟨c, W, T, hentry, hcost⟩
  obtain ⟨t, b, ν, ht, hb, hν, hν', hbudget⟩ := exists_profile_selector_block hA hD hm hshort
  exact ⟨t * m, A ^ t, b, t * w, ν, Nat.mul_pos ht hm, pow_pos hA t, hν, hν', hbudget,
    ⟨profileSelectorTag hb⟩, ⟨S.amplify t⟩⟩

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/ProfileShortening.lean
section

/-! # Shortening with profiles from an exact sum of crossing networks

The finite set of term cables is reused at every power. The endpoints reorder their external
slots by the common selector. A cable of one term carries the strings of its consecutive
occurrences, ordered by their positions in the selected word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

noncomputable section
open scoped BigOperators Classical

variable {F : Type*} [CommSemiring F] {D M A b j : ℕ} {budget : ℝ}

/-- Data assigned to all shared wires of one summand. -/
abbrev CrossingNetworkSum.Assignment (S : CrossingNetworkSum F D M A budget) (a : Fin A) :=
  (u : Fin (S.count a)) → BitString (S.wires a u).width

/-- At one vertex use its incident bits and the external data in the original word slot. -/
private def profileEntry (S : CrossingNetworkSum F D M A budget)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v)
    (a : Fin A) (i : Fin j) (s : S.Assignment a) (v : AxisSite D) : F :=
  S.tables a v (x i v) (fun u ↦ (S.wires a u).basisTerm (s u) v)

/-- Local contraction for a fixed histogram. The selectors have `j*b` bits each. For each wire
of summand `a`, the corresponding block in `z` has `π a` strings of that wire's width. -/
def profileContraction (S : CrossingNetworkSum F D M A budget)
    (code : Fin A ↪ BitString b) (π : Fin A → ℕ)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v) : F :=
  ∑ z : (a : Fin A) → Fin (π a) → S.Assignment a,
    selectorBroadcast (profileCode (π := π) (j := j) code) fun v w ↦
      ∏ a, ∏ k, profileEntry S x a (w.occurrence a k).val (z a k) v

/-- The original multiplicities and external slots are preserved, in every characteristic. -/
theorem profileContraction_eq (S : CrossingNetworkSum F D M A budget)
    (code : Fin A ↪ BitString b) (π : Fin A → ℕ)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v) :
    profileContraction S code π x =
      ∑ w : WordsOfContent (Fin j) (Fin A) π,
        ∏ i, network (S.wires (w.val i)) (S.tables (w.val i)) (x i) := by
  simp only [profileContraction, selectorBroadcast_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [network, Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (w.assignmentEquiv S.Assignment)
  intro s
  let entry (a : Fin A) (i : Fin j) (u : S.Assignment a) := ∏ v, profileEntry S x a i u v
  change ∏ i, entry (w.val i) i (s i) = _
  rw [w.contraction_prod_blocks entry]
  dsimp [entry]
  conv_lhs =>
    congr
    · skip
    · ext a
      rw [Finset.prod_comm]
  rw [Finset.prod_comm]

/-- A fixed one-copy identity and profile shortening at every power. The same local wiring rule
and finite sets of terminals and data cables work for every histogram, and all selector cables
are included in the relative saving. -/
def HasProfileShortening (F : Type*) [CommSemiring F] (D : ℕ) : Prop :=
    ∃ (m A b : ℕ) (budget ν : ℝ) (S : CrossingNetworkSum F D m A budget)
      (code : Fin A ↪ BitString b), 0 < m ∧ 0 < A ∧ 0 < ν ∧ ν < 1 ∧
      ∀ (j : ℕ) (π : Fin A → ℕ), ∑ a, π a = j →
        profileWireCost S.count S.wires π j b ≤ (1 - ν) * 2 * D * m * j ∧
        ∀ x : Fin j → (v : AxisSite D) → AxisLeg m v,
          profileContraction S code π x =
            ∑ w : WordsOfContent (Fin j) (Fin A) π,
              ∏ i, network (S.wires (w.val i)) (S.tables (w.val i)) (x i)

/-- The exact-identity case of the companion manuscript's shortening lemma. -/
theorem ShortenedCrossing.hasProfileShortening (h : ShortenedCrossing F D M)
    (hD : 2 ≤ D) (hM : 0 < M) : HasProfileShortening F D := by
  obtain ⟨m, A, b, budget, ν, hm, hA, hν, hν', hsave, ⟨code⟩, ⟨S⟩⟩ :=
    h.exists_profile_block (by omega) hM
  exact ⟨m, A, b, budget, ν, S, code, hm, hA, hν, hν', fun j π hπ ↦
    ⟨profileWireCost_le hπ S.cost_le hsave, profileContraction_eq S code π⟩⟩

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CompanionPaidFromProfile.lean
section

/-! Convert the original crossing's explicit selectors and shared wire strings to
the companion's paid identity at the original block width. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CompanionBridge

open scoped BigOperators Classical
open Crossing
noncomputable section
variable {D m A b : ℕ} {K : Type*} [Field K] {budget : ℝ}

private def external (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    (v : AxisSite D) → AxisLeg m v
  | none => ()
  | some p => x p

private def portValue (v : AxisSite D) :
    ((p : {p : Fin D × Bool // some p = v}) → BitString m) → AxisLeg m v :=
  match v with
  | none => fun _ => ()
  | some p => fun x => x ⟨p,rfl⟩

private def net {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    OAI.Computability.BorderVNP.Crossing.Network D (Fin D × Bool) (fun _ => m) where
  Site := AxisSite D
  Edge := Fin n
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := (w e).left
  dst e := (w e).right
  width e := (w e).width
  attach := some
  position v := -axisPoint v
  in_ball v := by
    simpa only [norm_neg, Metric.mem_closedBall, dist_zero_right] using axisPoint_in_ball v

private theorem placed {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    (net (m:=m) w).PlacedAt OAI.Computability.BorderVNP.Crossing.antipodalPosition := by
  rintro ⟨i,b⟩
  cases b <;> simp [net, axisPoint, OAI.Computability.BorderVNP.Crossing.antipodalPosition, EuclideanSpace.single, PiLp.single_neg]

private def tables {n : ℕ} (w : Fin n → Wire (AxisSite D)) (T : LocalTables (B:=AxisLeg m) w K) :
    (net (m:=m) w).Tables K :=
  fun v internal ports => T v (portValue v ports) (fun e t =>
    internal ⟨e,t.property.imp Eq.symm Eq.symm⟩ t.val)

private theorem net_value {n : ℕ} (w : Fin n → Wire (AxisSite D)) (T : LocalTables (B:=AxisLeg m) w K)
    (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    (net w).value (tables w T) x = network w T (external x) := by
  classical
  unfold OAI.Computability.BorderVNP.Crossing.Network.value network
  let E : (net (m:=m) w).Assignment ≃ ((e : Fin n) → BitString (w e).width) := Equiv.refl _
  refine Fintype.sum_equiv E _ _ fun s => ?_
  let sites : (net (m:=m) w).Site ≃ AxisSite D := Equiv.refl _
  refine Fintype.prod_equiv sites _ _ fun v => ?_
  change AxisSite D at v
  cases v <;> rfl

private theorem tensor_eq (x : OAI.Computability.BorderVNP.Crossing.Ports (fun _ : Fin D × Bool => m)) :
    OAI.Computability.BorderVNP.Crossing.antipodalTensor K D m x = crossingTensor K D m (external x) := by
  simp only [OAI.Computability.BorderVNP.Crossing.antipodalTensor, crossingTensor, crossingEntry_eq_indicator, funext_iff, external]

private theorem cost_eq {n : ℕ} (w : Fin n → Wire (AxisSite D)) :
    (net (m:=m) w).cost = ∑ e, wireCost (fun s t => dist (axisPoint s) (axisPoint t)) (w e) := by
  unfold OAI.Computability.BorderVNP.Crossing.Network.cost
  let edges : (net (m:=m) w).Edge ≃ Fin n := Equiv.refl _
  refine Fintype.sum_equiv edges _ _ fun i => ?_
  simp [net, edges, wireCost]
  rfl

/-- The selector budget on each one-letter profile already pays the full one-copy selector. -/
private theorem oneHot (S : CrossingNetworkSum K D m A budget) (a : Fin A) :
    profileWireCost S.count S.wires (fun i => if i = a then 1 else 0) 1 b =
      (net (m:=m) (S.wires a)).cost + 2*D*b := by
  have unitDist (v : Fin D × Bool) : dist (axisPoint none) (axisPoint (some v)) = 1 := by
    rcases v with ⟨i,t⟩
    cases t <;> simp [axisPoint]
  rw [cost_eq, profileWireCost]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp [wireCost]
    · intro i _ h
      simp [h]
    · simp
  · simp only [Nat.one_mul, unitDist, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- A one-copy paid identity over exactly the same scalar field at exactly the certified width. -/
theorem paidIdentity_of_profile (hD : 2 ≤ D) (h : HasProfileShortening K D) :
    ∃ m > 0, Nonempty (OAI.Computability.BorderVNP.Crossing.PaidIdentity K D m) := by
  classical
  obtain ⟨m,A,b,B,ν,S,code,hm,_hA,hν,_hν',save⟩ := h
  have logWidth : Nat.clog 2 A ≤ b := by
    apply Nat.clog_le_of_le_pow
    simpa [BitString] using Fintype.card_le_of_injective _ code.injective
  let cap : ℝ := (1-ν)*2*D*m - 2*D*b
  refine ⟨m,hm,⟨{
    count := A
    net := fun a => net (m:=m) (S.wires a)
    table := fun a => tables (S.wires a) (S.tables a)
    placed := fun a => placed (S.wires a)
    identity := ?_
    cap := cap
    cost_le := ?_
    strict := ?_ }⟩⟩
  · intro x
    rw [tensor_eq, S.realizes]
    exact Finset.sum_congr rfl fun a _ => (net_value (S.wires a) (S.tables a) x).symm
  · intro a
    have step := (save 1 (fun i => if i = a then 1 else 0) (by simp)).1
    rw [oneHot, Nat.cast_one, mul_one] at step
    dsimp [cap]
    linarith
  · have scale : 0 < 2*(D : ℝ)*m := by
      have : 0 < D := by omega
      positivity
    have round : 2*(D:ℝ)*(Nat.clog 2 A : ℝ) ≤ 2*D*b := by gcongr
    dsimp [cap]
    nlinarith [mul_pos hν scale]

theorem companionProfile (hD : 2 ≤ D) (h : HasProfileShortening K D) :
    OAI.Computability.BorderVNP.Crossing.HasProfileShortening K := by
  obtain ⟨m,hm,⟨e⟩⟩ := paidIdentity_of_profile hD h
  exact ⟨D,hD,m,hm,e.profileShortening (by omega) hm⟩

end
end CompanionBridge

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/CompanionProfileScalarExtension.lean
section

/-! Transport the certified one-copy decomposition to the field where the companion
measures its image closure. Every table entry is mapped by the supplied ring homomorphism. -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CompanionBridge

open scoped BigOperators Classical
open OAI.Computability.BorderVNP.Crossing
noncomputable section
variable {K L : Type*} [Field K] [Field L] {D m : ℕ}

def mapPaid (φ : K →+* L) (e : PaidIdentity K D m) : PaidIdentity L D m where
  count := e.count
  net := e.net
  table := fun a v s x => φ (e.table a v s x)
  placed := e.placed
  identity x := by
    calc
      antipodalTensor L D m x = φ (antipodalTensor K D m x) := by simp [antipodalTensor, apply_ite]
      _ = φ (∑ a, (e.net a).value (e.table a) x) := congrArg φ (e.identity x)
      _ = ∑ a, (e.net a).value (fun v s u => φ (e.table a v s u)) x := by
        simp [Network.value, Network.read, map_sum, map_prod]
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict

theorem companionProfile_map (φ : K →+* L) (hD : 2 ≤ D) (h : Crossing.HasProfileShortening K D) :
    OAI.Computability.BorderVNP.Crossing.HasProfileShortening L := by
  obtain ⟨m,hm,⟨e⟩⟩ := paidIdentity_of_profile hD h
  exact ⟨D,hD,m,hm,(mapPaid φ e).profileShortening (by omega) hm⟩

theorem companionProfile_algebraicClosure (hD : 2 ≤ D) (h : Crossing.HasProfileShortening K D) :
    OAI.Computability.BorderVNP.Crossing.HasProfileShortening (AlgebraicClosure K) :=
  companionProfile_map (algebraMap K (AlgebraicClosure K)) hD h

end
end CompanionBridge

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarSeparatorCharge.lean
section

/-! # Charging balanced separators to vertices

The planar separator theorem supplies a hereditary bound on the size of a vertex
separator. Splitting at that separator recursively until all components are small
deletes a uniformly small fraction of the vertices. The argument applies to any
finite induced subgraph satisfying the same separator bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

universe u

variable {V : Type*} [DecidableEq V]

/-- The connected components of a finite induced subgraph, as vertex sets. -/
structure ComponentPieces (G : SimpleGraph V) (T : Finset V) (blocks : Finset (Finset V)) : Prop where
  subset : ∀ P ∈ blocks, P ⊆ T
  cover : ∀ x ∈ T, ∃ P ∈ blocks, x ∈ P
  disjoint : (blocks : Set (Finset V)).PairwiseDisjoint id
  closed : ∀ P ∈ blocks, ∀ x ∈ P, ∀ y ∈ T, G.Adj x y → y ∈ P
  connected : ∀ P ∈ blocks, (G.induce (P : Set V)).Connected

/-- Every nonempty induced subgraph has a square-root separator whose remaining
components have size at most two thirds of the original size. -/
def BalancedSeparators (G : SimpleGraph V) (S : Finset V) (c : ℝ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ D ⊆ T, ∃ blocks, ComponentPieces G (T \ D) blocks ∧
    (D.card : ℝ) ≤ c * Real.sqrt T.card ∧ ∀ P ∈ blocks, 3 * P.card ≤ 2 * T.card

/-- Decompose a finite induced graph into its connected vertex sets. -/
theorem componentPieces_exists (G : SimpleGraph V) (T : Finset V) :
    ∃ blocks, ComponentPieces G T blocks := by
  classical
  let H := G.induce (T : Set V)
  let part (c : H.ConnectedComponent) := T.filter (fun x => ∃ h : x ∈ T, H.connectedComponentMk ⟨x, h⟩ = c)
  have hpart (c : H.ConnectedComponent) (x : V) : x ∈ part c ↔ ∃ h : x ∈ T, H.connectedComponentMk ⟨x, h⟩ = c := by
    simp only [part, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun ⟨hx, _⟩ => hx
  let blocks := T.attach.image (fun x => part (H.connectedComponentMk x))
  have get {P} (hP : P ∈ blocks) : ∃ c, P = part c := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    exact ⟨_, rfl⟩
  refine ⟨blocks, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro P hP x hx
    obtain ⟨c, rfl⟩ := get hP
    exact ((hpart c x).mp hx).choose
  · intro x hx
    let v : T := ⟨x, hx⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ v), (hpart _ x).mpr ⟨hx, rfl⟩⟩
  · intro P hP Q hQ hne
    obtain ⟨c, rfl⟩ := get hP
    obtain ⟨d, rfl⟩ := get hQ
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_, hc⟩ := (hpart c x).mp hx
    obtain ⟨_, hd⟩ := (hpart d x).mp hy
    exact hne (congrArg part (hc.symm.trans hd))
  · intro P hP x hx y hy hxy
    obtain ⟨c, rfl⟩ := get hP
    obtain ⟨ht, hc⟩ := (hpart c x).mp hx
    exact (hpart c y).mpr ⟨hy, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (show H.Adj ⟨x, ht⟩ ⟨y, hy⟩ from hxy)).symm.trans hc⟩
  · intro P hP
    obtain ⟨c, rfl⟩ := get hP
    let e : c.toSimpleGraph ≃g G.induce (part c : Set V) := {
      toFun := fun x => ⟨x.1.1, (hpart _ _).mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, ((hpart _ _).mp x.2).choose⟩, ((hpart _ _).mp x.2).choose_spec⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mp c.connected_toSimpleGraph

private theorem ComponentPieces.sum_card_le {G : SimpleGraph V} {T : Finset V} {B : Finset (Finset V)}
    (h : ComponentPieces G T B) : ∑ P ∈ B, P.card ≤ T.card := by
  classical
  calc
    ∑ P ∈ B, P.card = (B.biUnion id).card := (Finset.card_biUnion h.disjoint).symm
    _ ≤ T.card := Finset.card_le_card (by simpa [Finset.biUnion_subset_iff_forall_subset] using h.subset)

/-- Independent deletions in separated components can be performed together. -/
private theorem ComponentPieces.glue {G : SimpleGraph V} {S A : Finset V} {B : Finset (Finset V)}
    (hB : ComponentPieces G (S \ A) B) (d : Finset V → Finset V)
    (p : Finset V → Finset (Finset V)) (hd : ∀ Q ∈ B, d Q ⊆ Q)
    (hp : ∀ Q ∈ B, ComponentPieces G (Q \ d Q) (p Q)) :
    ComponentPieces G (S \ (A ∪ B.biUnion d)) (B.biUnion p) := by
  classical
  have uniq {Q R : Finset V} (hQ : Q ∈ B) (hR : R ∈ B) {x} (hx : x ∈ Q) (hy : x ∈ R) : Q = R := by
    by_contra hne
    exact Finset.disjoint_left.mp (hB.disjoint hQ hR hne) hx hy
  have local_mem {Q : Finset V} (hQ : Q ∈ B) {x} (hx : x ∈ Q) :
      x ∈ S \ (A ∪ B.biUnion d) ↔ x ∈ Q \ d Q := by
    constructor
    · intro h
      exact Finset.mem_sdiff.mpr ⟨hx, fun hxd => (Finset.mem_sdiff.mp h).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Q, hQ, hxd⟩))⟩
    · intro h
      obtain ⟨hS, hA⟩ := Finset.mem_sdiff.mp (hB.subset Q hQ hx)
      refine Finset.mem_sdiff.mpr ⟨hS, ?_⟩
      intro ha
      rcases Finset.mem_union.mp ha with ha | hD
      · exact hA ha
      · obtain ⟨R, hR, hxR⟩ := Finset.mem_biUnion.mp hD
        obtain rfl := uniq hQ hR hx (hd R hR hxR)
        exact (Finset.mem_sdiff.mp h).2 hxR
  have survivor {x} (hx : x ∈ S \ (A ∪ B.biUnion d)) : x ∈ S \ A :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P hP x hx
    obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
    have h := (hp Q hQ).subset P hPQ hx
    exact (local_mem hQ (Finset.mem_sdiff.mp h).1).mpr h
  · intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hB.cover x (survivor hx)
    obtain ⟨P, hP, hxP⟩ := (hp Q hQ).cover x ((local_mem hQ hxQ).mp hx)
    exact ⟨P, Finset.mem_biUnion.mpr ⟨Q, hQ, hP⟩, hxP⟩
  · intro P hP R hR hne
    obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨U, hU, hRU⟩ := Finset.mem_biUnion.mp hR
    apply Finset.disjoint_left.mpr
    intro x hxP hxR
    obtain rfl := uniq hQ hU (Finset.mem_sdiff.mp ((hp Q hQ).subset P hPQ hxP)).1
      (Finset.mem_sdiff.mp ((hp U hU).subset R hRU hxR)).1
    exact Finset.disjoint_left.mp ((hp Q hQ).disjoint hPQ hRU hne) hxP hxR
  · intro P hP x hx y hy hxy
    obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
    have hxQ := (Finset.mem_sdiff.mp ((hp Q hQ).subset P hPQ hx)).1
    have hyQ := hB.closed Q hQ x hxQ y (survivor hy) hxy
    exact (hp Q hQ).closed P hPQ x hx y ((local_mem hQ hyQ).mp hy) hxy
  · intro P hP
    obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
    exact (hp Q hQ).connected P hPQ

/-- A bound of `c √m` on balanced separators suffices to delete an arbitrarily
small fraction of the vertices and leave components of bounded size. The cutoff
depends only on `c` and `ε`, uniformly in the graph and its vertex set. -/
theorem exists_smallPieces_of_balancedSeparators (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (G : SimpleGraph V) (S : Finset V), BalancedSeparators G S c →
      ∃ D ⊆ S, ∃ blocks, ComponentPieces G (S \ D) blocks ∧ (∀ P ∈ blocks, P.card ≤ K) ∧
        (D.card : ℝ) ≤ ε * S.card := by
  classical
  obtain ⟨b, hb⟩ := exists_nat_gt (max 1 (6 * c / ε))
  have hb1 : (1 : ℝ) ≤ b := (le_max_left _ _).trans hb.le
  have hb0 : (0 : ℝ) < b := zero_lt_one.trans_le hb1
  have hbound : 6 * c / b ≤ ε := by
    apply (div_le_iff₀ hb0).mpr
    have := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hb.le)
    linarith
  refine ⟨b ^ 2, fun V _ G S hsep => ?_⟩
  -- At level `r`, the largest set has size `t r ^ 2`. The charge to one
  -- vertex from splitting a set above the preceding level is at most `c / t r`.
  let t (r : ℕ) := (b : ℝ) * (6 / 5 : ℝ) ^ r
  let charge (r : ℕ) := 6 * c / b - 6 * c / t r
  have tpos (r) : 0 < t r := by dsimp [t]; positivity
  have tnext (r) : t (r + 1) = t r * (6 / 5) := by simp [t, pow_succ, mul_assoc]
  have hstep (r) : charge (r + 1) = charge r + c / t r := by
    simp only [charge, tnext]
    field_simp
    ring
  have cpos (r) : 0 ≤ charge r := by
    induction r with
    | zero => simp [charge, t]
    | succ r ih => rw [hstep]; exact add_nonneg ih (div_nonneg hc (tpos r).le)
  have aux (r : ℕ) : ∀ T ⊆ S, (T.card : ℝ) ≤ t r ^ 2 →
      ∃ D ⊆ T, ∃ blocks, ComponentPieces G (T \ D) blocks ∧ (∀ P ∈ blocks, P.card ≤ b ^ 2) ∧
        (D.card : ℝ) ≤ charge r * T.card := by
    induction r with
    | zero =>
      intro T hTS ht
      obtain ⟨blocks, hp⟩ := componentPieces_exists G T
      have ht' : T.card ≤ b ^ 2 := by
        simp [t] at ht
        exact_mod_cast ht
      exact ⟨∅, Finset.empty_subset _, blocks, by simpa using hp,
        fun P hP => (Finset.card_le_card (hp.subset P hP)).trans ht', by simp [charge, t]⟩
    | succ r ih =>
      intro T hTS ht
      by_cases hsmall : (T.card : ℝ) ≤ t r ^ 2
      · obtain ⟨D, hd, blocks, hp, hsz, hcost⟩ := ih T hTS hsmall
        refine ⟨D, hd, blocks, hp, hsz, hcost.trans ?_⟩
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hstep]
        exact le_add_of_nonneg_right (div_nonneg hc (tpos r).le)
      have hlarge := lt_of_not_ge hsmall
      have hnonempty : T.Nonempty := Finset.card_pos.mp (by exact_mod_cast (lt_of_le_of_lt (sq_nonneg _) hlarge))
      obtain ⟨A, hAT, B, hB, hA, hsize⟩ := hsep T hTS hnonempty
      have sub (Q) (hQ : Q ∈ B) : Q ⊆ T := (hB.subset Q hQ).trans Finset.sdiff_subset
      have child (Q) (hQ : Q ∈ B) : (Q.card : ℝ) ≤ t r ^ 2 := by
        have hs : 3 * (Q.card : ℝ) ≤ 2 * T.card := by exact_mod_cast hsize Q hQ
        rw [tnext] at ht
        nlinarith [sq_nonneg (t r)]
      choose d hd p hp hsz hcost using fun Q hQ => ih Q ((sub Q hQ).trans hTS) (child Q hQ)
      -- Extend the choices over `B` to functions of unrestricted finite subsets.
      let d' (Q : Finset V) := if h : Q ∈ B then d Q h else ∅
      let p' (Q : Finset V) := if h : Q ∈ B then p Q h else ∅
      have hd' (Q) (hQ : Q ∈ B) : d' Q ⊆ Q := by simpa [d', hQ] using hd Q hQ
      have hp' (Q) (hQ : Q ∈ B) : ComponentPieces G (Q \ d' Q) (p' Q) := by
        simpa [d', p', hQ] using hp Q hQ
      have hsum : (∑ Q ∈ B, ((d' Q).card : ℝ)) ≤ charge r * T.card := by
        calc
          _ ≤ ∑ Q ∈ B, charge r * Q.card := Finset.sum_le_sum fun Q hQ => by
            simpa [d', hQ] using hcost Q hQ
          _ = charge r * ∑ Q ∈ B, (Q.card : ℝ) := (Finset.mul_sum ..).symm
          _ ≤ charge r * T.card := by
            apply mul_le_mul_of_nonneg_left _ (cpos r)
            exact_mod_cast hB.sum_card_le.trans (Finset.card_le_card Finset.sdiff_subset)
      have hsqrt := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ T.card)
      have hroot : t r ≤ Real.sqrt T.card := by nlinarith [Real.sqrt_nonneg T.card, tpos r]
      have hsepCost : (A.card : ℝ) ≤ (c / t r) * T.card := by
        apply hA.trans
        calc
          c * Real.sqrt T.card = (c / t r) * (t r * Real.sqrt T.card) := by field_simp [(tpos r).ne']
          _ ≤ (c / t r) * T.card := by
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hc (tpos r).le)
            nlinarith [mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg T.card)]
      refine ⟨A ∪ B.biUnion d', Finset.union_subset hAT ?_, B.biUnion p', hB.glue d' p' hd' hp', ?_, ?_⟩
      · exact Finset.biUnion_subset_iff_forall_subset.mpr (fun Q hQ => (hd' Q hQ).trans (sub Q hQ))
      · intro P hP
        obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
        exact hsz Q hQ P (by simpa [p', hQ] using hPQ)
      · calc
          ((A ∪ B.biUnion d').card : ℝ) ≤ A.card + ∑ Q ∈ B, ((d' Q).card : ℝ) := by
            exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
          _ ≤ (c / t r) * T.card + charge r * T.card := add_le_add hsepCost hsum
          _ = charge (r + 1) * T.card := by rw [hstep]; ring
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (S.card : ℝ) (by norm_num : (1 : ℝ) < 6 / 5)
  have hone : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have ht1 : 1 ≤ t r := one_le_mul_of_one_le_of_one_le hb1 hone
  have ht : (S.card : ℝ) ≤ t r ^ 2 := by
    have := mul_le_mul_of_nonneg_right hb1 (le_trans zero_le_one hone)
    change (1 : ℝ) * _ ≤ t r at this
    nlinarith
  obtain ⟨D, hd, blocks, hp, hsz, hcost⟩ := aux r S (Finset.Subset.refl _) ht
  refine ⟨D, hd, blocks, hp, hsz, hcost.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  exact (sub_le_self _ (div_nonneg (by positivity) (tpos r).le)).trans hbound

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchTriangulation.lean
section

/-! # Completing noncrossing wires to a triangulation

A triangulation rooted at the closing polygon side splits a vertex interval
at a third corner. The maximal neighbour of the left endpoint determines a
split such that every prescribed chord belongs to one of the two intervals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

/-- The rooted dual of a triangulation, including the polygon sides as leaves. -/
inductive Triangulation : ℕ → ℕ → Type
  | side (lo : ℕ) : Triangulation lo (lo+1)
  | split {lo mid hi : ℕ} (h₁ : lo < mid) (h₂ : mid < hi)
      (left : Triangulation lo mid) (right : Triangulation mid hi) : Triangulation lo hi

namespace Triangulation

/-- Sorted vertex pairs of every rooted side, both boundary and internal. -/
def edges {lo hi : ℕ} (T : Triangulation lo hi) : Finset (ℕ × ℕ) :=
  match T with
  | .side lo => {(lo, lo+1)}
  | .split (lo := lo) (hi := hi) _ _ left right => insert (lo,hi) (left.edges ∪ right.edges)

def HasEdge {lo hi : ℕ} (T : Triangulation lo hi) (a b : ℕ) := (a,b) ∈ T.edges

theorem mem_edges {lo hi a b : ℕ} {T : Triangulation lo hi} :
    (a,b) ∈ T.edges ↔ T.HasEdge a b := Iff.rfl

@[simp] theorem side_hasEdge {lo a b : ℕ} :
    (side lo).HasEdge a b ↔ a=lo ∧ b=lo+1 := by simp [HasEdge, edges]

@[simp] theorem split_hasEdge {lo mid hi a b : ℕ} {hl : lo < mid} {hr : mid < hi}
    {l : Triangulation lo mid} {r : Triangulation mid hi} :
    (split hl hr l r).HasEdge a b ↔ (a=lo ∧ b=hi) ∨ l.HasEdge a b ∨ r.HasEdge a b := by
  simp [HasEdge, edges]

@[simp] theorem root_mem {lo hi : ℕ} (T : Triangulation lo hi) : (lo,hi) ∈ T.edges := by
  cases T <;> simp [edges]

theorem bounds_of_mem_edges {lo hi a b : ℕ} (T : Triangulation lo hi)
    (h : (a,b) ∈ T.edges) : lo ≤ a ∧ a < b ∧ b ≤ hi := by
  induction T with
  | side lo =>
    obtain ⟨rfl,rfl⟩ := side_hasEdge.mp h
    omega
  | split hl hr l r ihl ihr =>
    rcases split_hasEdge.mp h with ⟨rfl,rfl⟩ | hx | hx
    · omega
    · obtain ⟨_,_,_⟩ := ihl hx
      omega
    · obtain ⟨_,_,_⟩ := ihr hx
      omega

/-- The two recursive edge sets are disjoint, so each prescribed wire has
a unique node to which its equality test can be assigned. -/
theorem disjoint_branches {lo mid hi : ℕ} (l : Triangulation lo mid) (r : Triangulation mid hi) :
    Disjoint l.edges r.edges := by
  apply disjoint_left.mpr
  rintro ⟨a,b⟩ hl hr
  have := l.bounds_of_mem_edges hl
  have := r.bounds_of_mem_edges hr
  omega

end Triangulation

/-- Every set of noncrossing sorted chords in an interval is contained in
a rooted triangulation on that same vertex order. -/
theorem exists_triangulation (W : ℕ → ℕ → Prop)
    (hW : ∀ a b c d, W a c → W b d → a<b → b<c → c<d → False)
    (lo hi : ℕ) (h : lo < hi) :
    ∃ T : Triangulation lo hi, ∀ a b, lo ≤ a → a < b → b ≤ hi → W a b → T.HasEdge a b := by
  classical
  by_cases he : hi = lo+1
  · subst hi
    refine ⟨.side lo, fun a b ha hab hb _ ↦ Triangulation.side_hasEdge.mpr ?_⟩
    omega
  let S := (range hi).filter (fun v ↦ lo < v ∧ (v=lo+1 ∨ W lo v))
  have hs : lo+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp⟩
  let m := S.max' ⟨_,hs⟩
  obtain ⟨hmt, hlm, hmW⟩ := mem_filter.mp (S.max'_mem ⟨_,hs⟩)
  have hml : lo < m := hlm
  have hmr : m < hi := mem_range.mp hmt
  obtain ⟨l,hl⟩ := exists_triangulation W hW lo m hml
  obtain ⟨r,hr⟩ := exists_triangulation W hW m hi hmr
  refine ⟨.split hml hmr l r, fun a b ha hab hb hw ↦ Triangulation.split_hasEdge.mpr ?_⟩
  by_cases he : a=lo ∧ b=hi
  · exact Or.inl he
  by_cases hb' : b ≤ m
  · exact Or.inr (Or.inl (hl _ _ ha hab hb' hw))
  by_cases ha' : m ≤ a
  · exact Or.inr (Or.inr (hr _ _ ha' hab hb hw))
  exfalso
  by_cases hal : a=lo
  · subst a
    apply hb'
    apply S.le_max'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hab, Or.inr hw⟩
  · change m = lo+1 ∨ W lo m at hmW
    rcases hmW with he | hmW
    · omega
    · exact hW lo a m b hmW hw (by omega) (by omega) (by omega)
termination_by hi-lo
decreasing_by
  · change m - lo < hi - lo
    omega
  · change hi - m < hi - lo
    omega

/-- Complete the positive-width wires of a polygon whose ordered vertices are
indexed by `Fin k`. The closing side runs from vertex zero to vertex `k-1`. -/
theorem exists_triangulation_fin {k : ℕ} (hk : 2 ≤ k) (W : Fin k → Fin k → Prop)
    (hW : ∀ a b c d, W a c → W b d → a<b → b<c → c<d → False) :
    ∃ T : Triangulation 0 (k-1), ∀ a b : Fin k, a < b → W a b → T.HasEdge a.val b.val := by
  let E (a b : ℕ) := ∃ x y : Fin k, x.val = a ∧ y.val = b ∧ W x y
  have hE (a b c d : ℕ) (hac : E a c) (hbd : E b d) (hab : a<b) (hbc : b<c)
      (hcd : c<d) : False := by
    obtain ⟨p,r,rfl,rfl,hpr⟩ := hac
    obtain ⟨q,s,rfl,rfl,hqs⟩ := hbd
    exact hW p q r s hpr hqs hab hbc hcd
  obtain ⟨T,hT⟩ := exists_triangulation E hE 0 (k-1) (by omega)
  exact ⟨T, fun a b hab h ↦ hT _ _ (Nat.zero_le _) hab (by have := b.isLt; omega)
    ⟨a,b,rfl,rfl,h⟩⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PlanarPatchWiring.lean
section

/-! # Placing port equality checks on triangulation edges

One separator table checks every original wire with those endpoints. This
includes parallel wires in either direction. A wire having a singleton state
space is automatically consistent.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PortGraph

variable {n : ℕ} {E K : Type*} [CommSemiring K]
variable (G : PortGraph (Fin n) E) (A : E → Type*) (S : ℕ → Type*)
variable (read : (i : Fin n) → S i.val → G.State A i)

/-- Sorted integer endpoints used to assign a wire its triangulation edge. -/
def sortedEnds (e : E) : ℕ × ℕ :=
  (min (G.tail e).val (G.head e).val, max (G.tail e).val (G.head e).val)

private def checkForward (u v : ℕ) (x : S u) (y : S v) : Prop :=
  ∀ (e : E) (hu : (G.tail e).val = u) (hv : (G.head e).val = v),
    read (G.tail e) (hu.symm ▸ x) ⟨(e,false),rfl⟩ =
      read (G.head e) (hv.symm ▸ y) ⟨(e,true),rfl⟩

/-- Local equality factor at a triangulation edge. Each direction checks the
fiber of wires with the indicated tail and head. -/
def edgeFactor (u v : ℕ) (x : S u) (y : S v) : K :=
  if G.checkForward A S read u v x y ∧ G.checkForward A S read v u y x then 1 else 0

/-- At fixed vertex states, the product of the edge tables is the indicator
of compatibility of every original wire assignment. -/
theorem wiring_eq_prod_edgeFactor {lo hi : ℕ} (T : PlanarPatch.Triangulation lo hi)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges) (s : ∀ i, S i) :
    G.wiring (K := K) A (fun i ↦ read i (s i.val)) =
      ∏ uv ∈ T.edges, G.edgeFactor A S read uv.1 uv.2 (s uv.1) (s uv.2) := by
  unfold wiring edgeFactor
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · rintro h ⟨u,v⟩ _
    constructor <;> rintro e ht hh <;> dsimp only at ht hh <;> subst u <;> subst v <;> exact h e
  · intro h e
    by_cases hs : Subsingleton (A e)
    · exact hs.elim _ _
    · have he := h (G.sortedEnds e) (hT e hs)
      by_cases ht : (G.tail e).val ≤ (G.head e).val
      · rw [show G.sortedEnds e = ((G.tail e).val,(G.head e).val) from
          Prod.ext (min_eq_left ht) (max_eq_right ht)] at he
        exact he.1 e rfl rfl
      · have hn := le_of_not_ge ht
        rw [show G.sortedEnds e = ((G.head e).val,(G.tail e).val) from
          Prod.ext (min_eq_right hn) (max_eq_left hn)] at he
        exact he.2 e rfl rfl

/-- Reindex the vertex states by local bijections. The contraction becomes the
sum of vertex-table products times their triangulation edge factors. -/
theorem contraction_eq_triangulation [Fintype E] [∀ e, Fintype (A e)] [∀ i, Fintype (S i)]
    (eqv : ∀ i : Fin n, S i.val ≃ G.State A i) (U : ∀ i, G.State A i → K)
    {lo hi : ℕ} (T : PlanarPatch.Triangulation lo hi)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges)
    (extend : ((i : Fin n) → S i.val) → (i : ℕ) → S i)
    (hext : ∀ x (i : Fin n), extend x i.val = x i) :
    G.contraction U = ∑ x : (i : Fin n) → S i.val,
      (∏ i, U i (eqv i (x i))) *
        ∏ uv ∈ T.edges, G.edgeFactor A S (fun i ↦ eqv i) uv.1 uv.2
          (extend x uv.1) (extend x uv.2) := by
  refine (G.contraction_eq_wiring A U).trans ?_
  symm
  let e : ((i : Fin n) → S i.val) ≃ ((i : Fin n) → G.State A i) := Equiv.piCongrRight eqv
  let B (x : (i : Fin n) → S i.val) := (∏ i, U i (eqv i (x i))) *
    ∏ uv ∈ T.edges, G.edgeFactor A S (fun i ↦ eqv i) uv.1 uv.2 (extend x uv.1) (extend x uv.2)
  let D (y : (i : Fin n) → G.State A i) := G.wiring A y * ∏ i,U i (y i)
  have h (x : (i : Fin n) → S i.val) : B x = D (e x) := by
    have hw := G.wiring_eq_prod_edgeFactor (K := K) A S (fun i ↦ eqv i) T hT (extend x)
    simp only [hext] at hw
    change _ = G.wiring A (fun i ↦ eqv i (x i)) * ∏ i, U i (eqv i (x i))
    rw [hw, mul_comm]
  refine (Fintype.sum_equiv e B D h).trans ?_
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PortPatchContraction.lean
section

/-! # Contraction across a partition into patches

An edge with both endpoints in the same patch is summed out there. A cut
edge carries one shared index into the two patch tensors. This separates
the original scalar contraction into open patch contractions and permits
their independent replacement by sums of open tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace PortGraph

variable {V E J : Type*} (G : PortGraph V E) (p : V → J)

/-- Edges whose two endpoint vertices belong to different patches. -/
abbrev CrossEdge := {e : E // p (G.tail e) ≠ p (G.head e)}

/-- The edges internal to patch `j`, including loops. -/
abbrev PatchInternal (j : J) := {e : E // p (G.tail e) = j ∧ p (G.head e) = j}

/-- The cut edges incident to patch `j`. Each contributes one stub there. -/
abbrev PatchBoundary (j : J) :=
  {e : G.CrossEdge p // p (G.tail e.val) = j ∨ p (G.head e.val) = j}

/-- Wire assignments split into one assignment on the cut edges and one
assignment on the internal edges of each patch. -/
def patchAssignmentEquiv (A : E → Type*) :
    ((e : E) → A e) ≃
      ((e : G.CrossEdge p) → A e.val) × ((j : J) → (e : G.PatchInternal p j) → A e.val) where
  toFun a := (fun e => a e.val, fun _ e => a e.val)
  invFun z e := if h : p (G.tail e) = p (G.head e) then
    z.2 (p (G.tail e)) ⟨e, rfl, h.symm⟩ else z.1 ⟨e, h⟩
  left_inv a := by funext e; dsimp; split <;> rfl
  right_inv z := by
    refine Prod.ext (funext fun e => by simp [e.property]) ?_
    funext j e
    obtain ⟨e, rfl, h⟩ := e
    simp [h]

variable {A : E → Type*}

/-- Read all local indices at a vertex from this patch's internal assignment
and its fixed stub indices. -/
def patchAtVertex {j : J} (x : (e : G.PatchBoundary p j) → A e.1.1)
    (y : (e : G.PatchInternal p j) → A e.val) (v : {v : V // p v = j}) :
    G.State A v.val := by
  rintro ⟨⟨e, b⟩, hv⟩
  have hit : p (G.tail e) = j ∨ p (G.head e) = j := by
    have h := (congrArg p hv).trans v.property
    cases b with
    | false => exact Or.inl h
    | true => exact Or.inr h
  by_cases h : p (G.tail e) = p (G.head e)
  · have inside : p (G.tail e) = j ∧ p (G.head e) = j := by
      rcases hit with ht | hh
      · exact ⟨ht, h.symm.trans ht⟩
      · exact ⟨h.trans hh, hh⟩
    exact y ⟨e, inside⟩
  · exact x ⟨⟨e, h⟩, hit⟩

private theorem patchAtVertex_of_global (a : (e : E) → A e) {j : J} (v : {v : V // p v = j}) :
    G.patchAtVertex p (fun e => a e.1.1) (fun e => a e.1) v = G.atVertex a v.1 := by
  funext port
  obtain ⟨⟨e,b⟩, hv⟩ := port
  simp only [patchAtVertex, atVertex]
  split <;> rfl

variable {K : Type*} [CommSemiring K] [Fintype V] [Fintype E] [∀ e, Fintype (A e)]

/-- Contract all internal wires of a patch with its incident stub indices fixed. -/
def patchContraction (U : (v : V) → G.State A v → K) (j : J)
    (x : (e : G.PatchBoundary p j) → A e.1.1) : K :=
  ∑ y : (e : G.PatchInternal p j) → A e.1, ∏ v : {v : V // p v = j},
    U v.val (G.patchAtVertex p x y v)

variable [Fintype J]

/-- Independent patch contractions glue to the original scalar network.
Every cut wire is identified once and summed over once. -/
theorem contraction_eq_patchContractions (U : (v : V) → G.State A v → K) :
    G.contraction U = ∑ x : (e : G.CrossEdge p) → A e.val,
      ∏ j, G.patchContraction p U j (fun e => x e.val) := by
  unfold contraction patchContraction
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (G.patchAssignmentEquiv p A)
  intro a
  simp only [patchAssignmentEquiv, Equiv.coe_fn_mk, patchAtVertex_of_global]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv p).symm _ _ (fun _ => rfl)

/-- Replacing each open patch tensor by a finite sum expands the network
as a sum indexed by one choice of replacement in each patch. -/
theorem contraction_eq_sum_patchReplacements (U : (v : V) → G.State A v → K)
    (R : J → Type*) [∀ j, Fintype (R j)]
    (T : (j : J) → R j → ((e : G.PatchBoundary p j) → A e.1.1) → K)
    (h : ∀ j s, G.patchContraction p U j s = ∑ r, T j r s) :
    G.contraction U = ∑ r : (j : J) → R j, ∑ x : (e : G.CrossEdge p) → A e.val,
      ∏ j, T j (r j) (fun e => x e.val) := by
  rw [G.contraction_eq_patchContractions p U]
  simp_rw [h, Fintype.prod_sum]
  exact Finset.sum_comm

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/PortPatchSubstitution.lean
section

/-!
# Simultaneous substitution of open tensor networks

A replacement keeps one stub for each original cut edge at each end. Its
internal wires have their own alphabets. Splicing attaches the cut edges at
the prescribed local vertices and retains every internal wire. This applies
in particular to a trivalent tree with boundary stubs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace PortGraph

universe u v w

/-- A finite tensor network with named open stubs. A local entry reads the
internal ports and the open stubs attached at that vertex. -/
structure OpenNetwork (S : Type*) (D : S → Type u) (K : Type*) where
  Vertex : Type v
  Wire : Type w
  graph : PortGraph Vertex Wire
  Index : Wire → Type u
  attach : S → Vertex
  table : (v : Vertex) → graph.State Index v → ((s : {s : S // attach s = v}) → D s.val) → K
  [vertexFintype : Fintype Vertex]
  [wireFintype : Fintype Wire]
  [indexFintype : ∀ e, Fintype (Index e)]

attribute [instance] OpenNetwork.vertexFintype OpenNetwork.wireFintype OpenNetwork.indexFintype

/-- Sum the internal assignments, holding the stub assignment fixed. -/
def OpenNetwork.eval {S K : Type*} {D : S → Type*} [CommSemiring K]
    (T : OpenNetwork S D K) (s : (b : S) → D b) : K :=
  ∑ y : (e : T.Wire) → T.Index e, ∏ v, T.table v (T.graph.atVertex y v) (fun b => s b.val)

variable {V E J K : Type*} (G : PortGraph V E) (p : V → J) {A : E → Type u}

/-- One finite open network for each patch, with the original cut wires as
its boundary and the corresponding original index types on those wires. -/
abbrev PatchNetworks (A : E → Type u) (K : Type*) :=
  (j : J) → OpenNetwork.{u,v,v} (G.PatchBoundary p j) (fun b => A b.1.1) K

variable (T : G.PatchNetworks p A K)

/-- Keep the cut wires, add each new internal wire in its own patch, and
attach each end of each cut wire at its prescribed replacement vertex. -/
def splice : PortGraph ((j : J) × (T j).Vertex)
    (G.CrossEdge p ⊕ ((j : J) × (T j).Wire)) where
  tail
    | .inl e => ⟨p (G.tail e.1), (T _).attach ⟨e, Or.inl rfl⟩⟩
    | .inr ⟨j, e⟩ => ⟨j, (T j).graph.tail e⟩
  head
    | .inl e => ⟨p (G.head e.1), (T _).attach ⟨e, Or.inr rfl⟩⟩
    | .inr ⟨j, e⟩ => ⟨j, (T j).graph.head e⟩

/-- The old alphabet on cut wires and each replacement's alphabet on its
own internal wires. -/
def spliceIndex : G.CrossEdge p ⊕ ((j : J) × (T j).Wire) → Type u
  | .inl e => A e.1
  | .inr ⟨j, e⟩ => (T j).Index e

instance [∀ e, Fintype (A e)] (e) : Fintype (G.spliceIndex p T e) := by
  cases e with
  | inl e => exact inferInstanceAs (Fintype (A e.1))
  | inr e => exact (T e.1).indexFintype e.2

private def spliceInternalPort {j : J} {v : (T j).Vertex} (b : (T j).graph.Port v) :
    (G.splice p T).Port ⟨j, v⟩ :=
  ⟨(.inr ⟨j, b.1.1⟩, b.1.2), by
    obtain ⟨⟨e,i⟩, he⟩ := b
    cases i <;> exact congrArg (Sigma.mk j) he⟩

private def spliceBoundaryPort {j : J} {v : (T j).Vertex}
    (b : {s : G.PatchBoundary p j // (T j).attach s = v}) : (G.splice p T).Port ⟨j, v⟩ :=
  ⟨(.inl b.1.1, if p (G.tail b.1.1.1) = j then false else true), by
    obtain ⟨⟨e, he⟩, rfl⟩ := b
    dsimp only
    split_ifs with h
    · subst j
      rfl
    · obtain ht | rfl := he
      · exact (h ht).elim
      · rfl⟩

/-- Read a table of the spliced graph by indexing the internal ports and
the external ports landing at this vertex. -/
def spliceTable (v : (j : J) × (T j).Vertex) :
    (G.splice p T).State (G.spliceIndex p T) v → K :=
  fun z => (T v.1).table v.2 (fun b => z (G.spliceInternalPort p T b))
    (fun b => z (G.spliceBoundaryPort p T b))

variable [Fintype J] [Fintype E] [∀ e, Fintype (A e)] [CommSemiring K]

/-- Gluing the open network on each patch has exactly the contraction of the
explicit spliced port graph. -/
theorem contraction_splice :
    (G.splice p T).contraction (G.spliceTable p T) =
      ∑ x : (e : G.CrossEdge p) → A e.1, ∏ j, (T j).eval (fun b => x b.1) := by
  unfold contraction OpenNetwork.eval
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let : DecidableEq (G.CrossEdge p ⊕ ((j : J) × (T j).Wire)) := Classical.decEq _
  apply Fintype.sum_equiv ((Equiv.sumPiEquivProdPi (G.spliceIndex p T)).trans
    ((Equiv.refl _).prodCongr (Equiv.piCurry (fun j e => (T j).Index e))))
  intro z
  rw [Fintype.prod_sigma]
  rfl

/-- Simultaneous local replacement by a finite sum of open networks yields a
sum of contractions of genuine spliced port graphs. -/
theorem contraction_eq_sum_splices [Fintype V] (U : (v : V) → G.State A v → K)
    (R : J → Type*) [∀ j, Fintype (R j)]
    (N : (j : J) → R j → OpenNetwork (G.PatchBoundary p j) (fun b => A b.1.1) K)
    (h : ∀ j s, G.patchContraction p U j s = ∑ r, (N j r).eval s) :
    G.contraction U = ∑ r : (j : J) → R j,
      (G.splice p (fun j => N j (r j))).contraction (G.spliceTable p (fun j => N j (r j))) := by
  simp_rw [G.contraction_splice p]
  exact G.contraction_eq_sum_patchReplacements p U R (fun j r => (N j r).eval) h

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PortGraph/ReplacementAssembly.lean
section

/-!
# Assembling patches by their named boundary ports

The cut wires and their attachment to the *named stubs* survive replacement.
The vertex at a stub can change. A single boundary pairing therefore specifies
both the old and new closed graphs, even in configurations with parallel wires
or loops inside a patch. Each cut wire has exactly one tail and one head.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

universe u

/-- The incidence data of a finite patch, with one attachment vertex per
named stub. -/
structure OpenPiece (S : Type u) where
  Vertex : Type u
  Edge : Type u
  graph : PortGraph Vertex Edge
  attach : S → Vertex
  [vertexFintype : Fintype Vertex]
  [edgeFintype : Fintype Edge]

attribute [instance] OpenPiece.vertexFintype OpenPiece.edgeFintype

/-- A pairing of the stubs of the different occurrences. The equivalence
keeps both ports of every exterior edge and precludes dangling stubs. -/
structure StubPairing {J : Type u} (S : J → Type u) where
  Wire : Type u
  [wireFintype : Fintype Wire]
  ends : Wire × Bool ≃ Σ j, S j
  cross : ∀ e, (ends (e,false)).1 ≠ (ends (e,true)).1

attribute [instance] StubPairing.wireFintype

namespace StubPairing

variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))

/-- One copy of every piece vertex. -/
abbrev Vertex := Σ j, (P j).Vertex

/-- Retain the single set of exterior wires and allocate disjoint copies
of the wires internal to each occurrence. -/
abbrev Edge := C.Wire ⊕ Σ j, (P j).Edge

/-- The landing site of either end of a cut wire. -/
def outside (e : C.Wire) (b : Bool) : Vertex P :=
  ⟨(C.ends (e,b)).1, (P _).attach (C.ends (e,b)).2⟩

/-- Gluing along the pairing gives an oriented multigraph. -/
def assemble : PortGraph (Vertex P) (C.Edge P) where
  tail
    | .inl e => C.outside P e false
    | .inr ⟨j,e⟩ => ⟨j, (P j).graph.tail e⟩
  head
    | .inl e => C.outside P e true
    | .inr ⟨j,e⟩ => ⟨j, (P j).graph.head e⟩

@[simp] theorem vertex_exterior (e : C.Wire) (b : Bool) :
    (C.assemble P).vertex (.inl e) b = C.outside P e b := by cases b <;> rfl

@[simp] theorem vertex_internal (j : J) (e : (P j).Edge) (b : Bool) :
    (C.assemble P).vertex (.inr ⟨j,e⟩) b = ⟨j, (P j).graph.vertex e b⟩ := by cases b <;> rfl

/-- The cut wires of the assembled graph are exactly the original paired
wires. In particular deleting the internal wires does not identify any
parallel cut edges. -/
def exteriorEquiv : C.Wire ≃ (C.assemble P).CrossEdge Sigma.fst where
  toFun e := ⟨.inl e, C.cross e⟩
  invFun e := match e with
    | ⟨.inl e,_⟩ => e
    | ⟨.inr ⟨_,_⟩, h⟩ => False.elim (h rfl)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e,h⟩
    rcases e with e | ⟨j,e⟩
    · rfl
    · exact False.elim (h rfl)

/-- The internal wires of an assembled occurrence recover its local wire
set, with loops retained. -/
def internalEquiv (j : J) : (P j).Edge ≃ (C.assemble P).PatchInternal Sigma.fst j where
  toFun e := ⟨.inr ⟨j,e⟩, rfl, rfl⟩
  invFun
    | ⟨.inl e,ht,hh⟩ => False.elim (C.cross e (ht.trans hh.symm))
    | ⟨.inr ⟨k,e⟩,ht,_⟩ => (show k = j from ht) ▸ e
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e,ht,hh⟩
    rcases e with e | ⟨k,e⟩
    · exact False.elim (C.cross e (ht.trans hh.symm))
    · change k = j at ht
      subst k
      rfl

/-- Relabel a global dart by its occurrence and its local internal dart
or stub. -/
def dartEquiv : C.Edge P × Bool ≃ Σ j, (((P j).Edge × Bool) ⊕ S j) where
  toFun
    | (.inl e,b) => ⟨(C.ends (e,b)).1,.inr (C.ends (e,b)).2⟩
    | (.inr ⟨j,e⟩,b) => ⟨j,.inl (e,b)⟩
  invFun
    | ⟨_,.inr s⟩ => let q := C.ends.symm ⟨_,s⟩; (.inl q.1,q.2)
    | ⟨j,.inl (e,b)⟩ => (.inr ⟨j,e⟩,b)
  left_inv := by
    rintro ⟨e,b⟩
    rcases e with e | ⟨j,e⟩
    · simp
    · rfl
  right_inv := by
    rintro ⟨j,(⟨e,b⟩ | s)⟩
    · rfl
    · change (fun d : Σ j, S j => (⟨d.1, Sum.inr d.2⟩ : Σ j, (((P j).Edge × Bool) ⊕ S j)))
        (C.ends (C.ends.symm ⟨j,s⟩)) = _
      rw [Equiv.apply_symm_apply]

/-- The local vertex of an internal dart or named stub. -/
def owner (j : J) : ((P j).Edge × Bool) ⊕ S j → (P j).Vertex
  | .inl (e,b) => (P j).graph.vertex e b
  | .inr s => (P j).attach s

theorem dartEquiv_owner (q : C.Edge P × Bool) :
    (C.assemble P).vertex q.1 q.2 =
      ⟨(C.dartEquiv P q).1, owner P _ (C.dartEquiv P q).2⟩ := by
  rcases q with ⟨(e | ⟨j,e⟩),b⟩ <;> cases b <;> rfl

private def localFiber {D V : J → Type u} (f : (j : J) → D j → V j) (j : J) (v : V j) :
    {q : Σ j, D j // (⟨q.1,f q.1 q.2⟩ : Σ j, V j) = ⟨j,v⟩} ≃ {d : D j // f j d = v} where
  toFun := by
    rintro ⟨⟨k,d⟩,h⟩
    obtain rfl : k = j := congrArg Sigma.fst h
    exact ⟨d, (Sigma.mk.inj_iff.mp h).2.eq⟩
  invFun d := ⟨⟨j,d.1⟩, congrArg (Sigma.mk j) d.2⟩
  left_inv := by
    rintro ⟨⟨k,d⟩,h⟩
    obtain rfl : k = j := congrArg Sigma.fst h
    rfl
  right_inv _ := rfl

/-- At an assembled vertex the local ports consist exactly of the internal
ports and the stubs attached at that vertex. -/
def portEquiv (j : J) (v : (P j).Vertex) :
    (C.assemble P).Port ⟨j,v⟩ ≃ (P j).graph.Port v ⊕ {s : S j // (P j).attach s = v} :=
  ((C.dartEquiv P).subtypeEquiv (fun q => by rw [C.dartEquiv_owner P q])).trans
    ((localFiber (owner P) j v).trans Equiv.subtypeSum)

end StubPairing
end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI

end

-- OAI/LinearAlgebra/SpectralBooks/PlanarPatch/PlanarPatchTriangleTable.lean
section

/-! # The trivalent table of a polygon triangle -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical
namespace PlanarPatch

variable {K : Type*} [CommSemiring K]

/-- A triangle receives one pair of vertex states across each of its three
sides. Its scalar weight is the check belonging to its root edge. -/
def triangleTable {A B C : Type*} (e : A → C → K) (p : A × C) (q : A × B) (r : B × C) : K :=
  if q.1 = p.1 ∧ r.2 = p.2 ∧ r.1 = q.2 then e p.1 p.2 else 0

/-- Summing the two child side indices leaves exactly the single sum over
the third corner, with multiplicity one. -/
theorem contract_triangleTable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (e : A → C → K) (f : A → B → K) (g : B → C → K) (a : A) (c : C) :
    (∑ q : A × B, ∑ r : B × C, triangleTable e (a,c) q r * f q.1 q.2 * g r.1 r.2) =
      e a c * ∑ b : B, f a b * g b c := by
  simp only [Fintype.sum_prod_type, triangleTable]
  simp [ite_and, ite_mul, mul_assoc, Finset.mul_sum]

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI

end
