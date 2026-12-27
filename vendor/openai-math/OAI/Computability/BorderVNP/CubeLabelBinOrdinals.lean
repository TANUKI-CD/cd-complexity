-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.SpectralMidpointToCAT
import Lemmata.FockCircuits.Families
import OAI.Computability.BorderVNP.CubeCableChoice
import OAI.Computability.BorderVNP.CubeLabelISAPassImage
import Mathlib.Logic.Equiv.Fin.Basic

-- OAI/Computability/BorderVNP/CrossingFusion.lean
section

/-!
# Successively crossing a state wire with fresh equality wires

In §4.2 of *An explicit VNP family requires superpolynomial border circuit
size over every field*, each crossing keeps its orientation and its mode on
the cut. Only the occupation state changes. The two side tables below are
obtained by summing out the old state at each step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing

/-- A side receives exactly one terminal from each pair, selected by the
orientation of that crossing. Reversing the two inputs gives the other side. -/
def sideInputs {d q : ℕ} (bits : Fin d → Bool) (x y : Fin d → Fin q) :
    Fin d → Fin q := fun i => if bits i then x i else y i

private def localLeft {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (b : Bool) (a : Fin q) (j : Fin M) (k : Fin t) (i : Fin s) : ℤ :=
  if b then T.leftPlus (finProdFinEquiv (j,k)) a i
  else T.rightMinus (finProdFinEquiv (j,k)) a i

private def localRight {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (b : Bool) (a : Fin q) (j : Fin M) (k : Fin t) (i : Fin s) : ℤ :=
  if b then T.rightPlus (finProdFinEquiv (j,k)) a i
  else T.leftMinus (finProdFinEquiv (j,k)) a i

private theorem local_identity {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (x y : Fin q) (i h : Fin s) :
    ∑ b : Bool, ∑ j, ∑ k,
      localLeft T b (if b then x else y) j k i *
      localRight T b (if b then y else x) j k h =
      (if x = y then 1 else 0) * (if i = h then 1 else 0) := by
  have sums (f : Fin (M*t) → ℤ) :
      (∑ j, ∑ k, f (finProdFinEquiv (j,k))) = ∑ u, f u := by
    rw [← Fintype.sum_prod_type']
    exact finProdFinEquiv.sum_comp f
  rw [Fintype.sum_bool]
  simp only [localLeft, localRight, Bool.false_eq_true, ↓reduceIte]
  rw [show (∑ j, ∑ k, T.rightMinus (finProdFinEquiv (j,k)) y i *
    T.leftMinus (finProdFinEquiv (j,k)) x h) =
    ∑ k, T.leftMinus k x h * T.rightMinus k y i by
      simpa only [mul_comm] using sums (fun k => T.rightMinus k y i * T.leftMinus k x h)]
  exact congrArg (fun z => z + _) (sums (fun k => T.leftPlus k x i * T.rightPlus k y h))
    |>.trans (T.identity x y i h)

private theorem weight_contraction {q s M t : ℕ}
    (T : IntegralCrossing q s (M*t) (M*t)) (x y : Fin q) (a e : Fin s → ℤ) :
    ∑ b : Bool, ∑ j, ∑ k,
      (∑ i, a i * localLeft T b (if b then x else y) j k i) *
      (∑ h, e h * localRight T b (if b then y else x) j k h) =
      (if x = y then 1 else 0) * ∑ i, a i * e i := by
  let L b j k i := localLeft T b (if b then x else y) j k i
  let R b j k h := localRight T b (if b then y else x) j k h
  have commute {I J U V W : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype W]
      (f : I → J → U → V → W → ℤ) :
      (∑ i, ∑ j, ∑ u, ∑ v, ∑ w, f i j u v w) =
      ∑ v, ∑ w, ∑ i, ∑ j, ∑ u, f i j u v w := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p : I × J × U) (z : V × W) => f p.1 p.2.1 p.2.2 z.1 z.2))
  change (∑ b, ∑ j, ∑ k, (∑ i, a i * L b j k i) * ∑ h, e h * R b j k h) = _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [commute]
  have aux b j k i h : a i * L b j k i * (e h * R b j k h) =
      (a i * e h) * (L b j k i * R b j k h) := by ring
  simp_rw [aux, ← Finset.mul_sum]
  dsimp only [L,R]
  simp_rw [local_identity]
  by_cases h : x = y <;> simp [h, mul_ite]

/-- Left or right side of an iterated crossing, with all intermediate states
summed internally. The cut exposes one mode per step and one final state. -/
def fusedSide {q M : ℕ} {s : ℕ → ℕ}
    (steps : ∀ d, IntegralCrossing q (s d) (M * s (d+1)) (M * s (d+1)))
    (left : Bool) : (d : ℕ) → (Fin d → Bool) → (Fin d → Fin q) →
      (Fin d → Fin M) → Fin (s d) → ℤ
  | 0, _, _, _, _ => 1
  | d+1, b, x, j, k => ∑ i,
      fusedSide steps left d (Fin.tail b) (Fin.tail x) (Fin.tail j) i *
      (if left then localLeft else localRight) (steps d) (b 0) (x 0) (j 0) k i

private theorem sum_cons {A : Type} [Fintype A] {d : ℕ} (f : (Fin (d+1) → A) → ℤ) :
    (∑ w, f w) = ∑ w : Fin d → A, ∑ a, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => A)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

/-- With the vacuum as initial state, the two side tables give an exact
integer decomposition of the product of all equality tensors. There are
`2^d` choices of sides and `M^d * s d` choices of the cut index. -/
theorem fusedSides_identity {q M : ℕ} {s : ℕ → ℕ} (vacuum : s 0 = 1)
    (steps : ∀ d, IntegralCrossing q (s d) (M * s (d+1)) (M * s (d+1)))
    (d : ℕ) (x y : Fin d → Fin q) :
    (∑ b, ∑ j, ∑ k, fusedSide steps true d b (sideInputs b x y) j k *
      fusedSide steps false d b (sideInputs b y x) j k) =
      ∏ i, if x i = y i then 1 else 0 := by
  induction d with
  | zero => simp [fusedSide, vacuum]
  | succ d ih =>
    rw [sum_cons, Fin.prod_univ_succ]
    simp_rw [sum_cons (A := Fin M)]
    have commute (f : Bool → (Fin d → Fin M) → ℤ) :
        (∑ b, ∑ j, f b j) = ∑ j, ∑ b, f b j := Finset.sum_comm
    simp_rw [commute]
    simp only [fusedSide, ↓reduceIte, Bool.false_eq_true, sideInputs,
      Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
    simp_rw [weight_contraction]
    rw [← ih (fun i => x i.succ) (fun i => y i.succ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    rfl

/-- The local factor at a single vertex on one side. In the reverse cut the
old left state is paired with the new right terminal. -/
def sideFactor {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (left b : Bool) (x : Fin q) (j : Fin M) (i : Fin s) (k : Fin t) : ℤ :=
  (if left then localLeft else localRight) T b x j k i

/-- Open the local contraction as a single guess of the intermediate states,
followed by a product of independent single-crossing factors. States are in
order of increasing energy budget. The corresponding terminal indices occur
in reverse order because a new pair is added at the head. -/
theorem fusedSide_paths {q M : ℕ} {s : ℕ → ℕ}
    (steps : ∀ t, IntegralCrossing q (s t) (M * s (t+1)) (M * s (t+1)))
    (left : Bool) (d : ℕ) (b : Fin d → Bool) (x : Fin d → Fin q) (j : Fin d → Fin M)
    (k : Fin (s d)) :
    fusedSide steps left d b x j k =
      ∑ z : (i : Fin d) → Fin (s i.val), ∏ i : Fin d,
        sideFactor (steps i.val) left (b i.rev) (x i.rev) (j i.rev)
          (z i) (Fin.snoc (α := fun i : Fin (d+1) => Fin (s i.val)) z k i.succ) := by
  induction d with
  | zero => simp [fusedSide]
  | succ d ih =>
    rw [fusedSide, ← (Fin.snocEquiv (fun i : Fin (d+1) => Fin (s i.val))).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro old _
    rw [ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.rev_last, Fin.succ_last, Fin.rev_castSucc, Fin.tail_def]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (sideFactor (steps i.val) left (b i.rev.succ) (x i.rev.succ)
      (j i.rev.succ) (z i)) (Fin.snoc_castSucc (α := fun t : Fin (d+2) => Fin (s t.val)) k
        (fun t => Fin.snoc (α := fun t : Fin (d+1) => Fin (s t.val)) z old t) i.succ).symm

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingIntegral.lean
section

/-!
# The two-wire identity with integral coefficients

Section 4.1 of *An explicit VNP family requires superpolynomial border circuit size over every
field* uses a wire carrying a subset of the modes, together with a wire carrying an element of
`Fin q`. The paper's energy is half the integer `doubledEnergy`. The shared index is a pair
consisting of a mode and an actual occupation state, which can serve as the state wire for
the next application of the identity.

The homogeneous dual family and marked-mode identity come from Kirill Khoruzhii's Lemmata entry
[Crossing Decomposition for Subquadratic Noncommutative Circuits](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/crossing-decomposition/index.md),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit Lemmata.FockCircuits.Families
open VPVNP.Crossing (cutoffCount IntegralCrossing integralCrossing_of_factors)
open scoped BigOperators

/-- A subset of modes of energy at most `E`, in the manuscript's half-integral units. -/
abbrev EnergyState (E : ℕ) := ↥(fullCutoff E)

/-- Conversion between the cutoffs used by the two papers. -/
theorem energyState_card (E : ℕ) : Fintype.card (EnergyState E) = cutoffCount (2 * E) :=
  (Fintype.card_coe _).trans (card_fullCutoff_eq_sum E)

/-- The wire labels are represented by distinct states of the same positive energy. One
choice works for every incoming state energy bound `E`. -/
structure WireStates (H q : ℕ) where
  /-- Twice the common energy of the states, also the number of mode labels. -/
  weight : ℕ
  /-- Positivity excludes the vacuum slice. -/
  positive : 0 < weight
  /-- The number of modes is at most `2H`. -/
  weight_le : weight ≤ 2 * H
  /-- Distinct wire labels select distinct occupation states. -/
  states : Fin q ↪ EnergyState H
  /-- All chosen states belong to the indicated homogeneous slice. -/
  energy_eq : ∀ i, doubledEnergy (states i).val = weight

/-- Pigeonholing the nonvacuum states into positive half-integral energy levels yields the
choice of states used by the crossing. -/
theorem exists_wireStates (H q : ℕ) (hH : 0 < H) (hcap : 2 * H * q < cutoffCount (2 * H)) :
    Nonempty (WireStates H q) := by
  have hcount : stateCount H = cutoffCount (2 * H) := card_fullCutoff_eq_sum H
  obtain ⟨W, S, hW, hWH, hcard, hS⟩ := exists_homogeneous_family H q hH (by omega)
  let e := (Finset.equivFinOfCardEq hcard).symm
  let toState (s : ↥S) : EnergyState H :=
    ⟨s.val, mem_fullCutoff.mpr ((hS s.val s.property).le.trans hWH)⟩
  have inj : Function.Injective toState := fun _ _ h => Subtype.ext (congrArg (fun z : EnergyState H => z.val) h)
  exact ⟨⟨W, hW, hWH, e.toEmbedding.trans ⟨toState, inj⟩, fun i => hS _ (e i).property⟩⟩

namespace WireStates

variable {H q : ℕ} (w : WireStates H q) (E : ℕ)

/-- Regard the input labels as states in the common `E + H`-mode Fock space. -/
def labels : Fin q ↪ Index (E + H) :=
  w.states.trans (cutoffEmbedding (Nat.le_add_left H E))

private abbrev action : EnergyState E ↪ Index (E + H) := cutoffEmbedding (Nat.le_add_right E H)
private abbrev middle : EnergyState (E + H) ↪ Index (E + H) := cutoffEmbedding le_rfl

/-- Coefficients for the two cuts. Each entry is an integral fermionic mode matrix entry.
The reverse-cut sign is included in its left factor. -/
noncomputable def factors (reverse left : Bool) :
    Fin w.weight × EnergyState (E + H) → Fin q → EnergyState E → ℤ :=
  match reverse, left with
  | false, true => coefficientA ℤ (dualFamily ℤ (w.labels E)) (action E) (middle (E := E))
  | false, false => coefficientB ℤ (bareFamily ℤ (w.labels E)) (action E) (middle (E := E))
  | true, true => fun s i I => -sigma w.weight *
      coefficientC ℤ (dualFamily ℤ (w.labels E)) (action E) (middle (E := E)) s i I
  | true, false => coefficientD ℤ (bareFamily ℤ (w.labels E)) (action E) (middle (E := E))

/-- Lemma 4.1 on actual occupation states. Both matrix products in (A.2) have the same
intermediate cutoff. The second product reverses the assignments of the two endpoint states. -/
theorem coefficient_identity (i j : Fin q) (I J : EnergyState E) :
    (∑ k, w.factors E false true k i I * w.factors E false false k j J) +
      (∑ k, w.factors E true true k i J * w.factors E true false k j I) =
      (if i = j then 1 else 0) * (if I = J then 1 else 0) := by
  have h := family_coefficient_identity ℤ (w.labels E) (action E) (middle (E := E)) w.positive
    w.energy_eq (cutoffEmbedding_energy _) (cutoffEmbedding_covers _) (by have := w.weight_le; omega)
    i j I J
  simp only [Int.cast_id] at h
  simp only [factors, mul_assoc, ← Finset.mul_sum]
  rw [neg_mul, ← sub_eq_add_neg, h]
  split_ifs <;> simp

end WireStates

/-- Numbered-wire form of the integral crossing in Section 4.1, ready for iteration.
There are `2H` mode labels after padding and `Q(E+H)` intermediate states on each cut. -/
theorem integralCrossing (H E q : ℕ) (hH : 0 < H) (hcap : 2 * H * q < cutoffCount (2 * H)) :
    Nonempty (IntegralCrossing q (cutoffCount (2 * E))
      ((2 * H) * cutoffCount (2 * (E + H))) ((2 * H) * cutoffCount (2 * (E + H)))) := by
  obtain ⟨w⟩ := exists_wireStates H q hH hcap
  have hcard : Fintype.card (Fin w.weight × EnergyState (E + H)) ≤
      2 * H * cutoffCount (2 * (E + H)) := by
    rw [Fintype.card_prod, Fintype.card_fin, energyState_card]
    exact Nat.mul_le_mul_right _ w.weight_le
  exact integralCrossing_of_factors (Fintype.card_fin q) (energyState_card E) hcard hcard
    (w.factors E false true) (w.factors E false false)
    (w.factors E true true) (w.factors E true false) (w.coefficient_identity E)

end Crossing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CrossingStateIndex.lean
section

/-!
# Indexing the shared occupation state

Section 4.2 numbers the subsets of odd mode weights below a budget. The numbering puts subsets
which omit the largest available mode first. Both directions use the include-or-exclude counts
computed by dynamic programming. `row` stores its counts in an array-backed `Vector`. A call
at `k` modes and budget `b` constructs `k + 1` rows of `b + 1` cells. Each cell needs at most
`k + 1` bits. Ranking or unranking makes at most one such call at each available mode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open Lemmata.FockCircuits
open VPVNP.Crossing (cutoffCount)

/-- The include-or-exclude specification. -/
private def completions : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => completions k b + if 2 * k + 1 ≤ b then completions k (b - (2 * k + 1)) else 0

/-- Counts at all residual budgets up to `B`, after processing modes below `k`. -/
def row (B : ℕ) : ℕ → Vector ℕ (B + 1)
  | 0 => Vector.replicate (B + 1) 1
  | k + 1 =>
    let prev := row B k
    Vector.ofFn fun b => prev[b.val] + if 2 * k + 1 ≤ b.val then
      prev[b.val - (2 * k + 1)]'(by omega) else 0

private theorem row_eq (B k : ℕ) (b : Fin (B + 1)) : (row B k)[b.val] = completions k b.val := by
  induction k generalizing b with
  | zero => simp [row, completions]
  | succ k ih =>
    rw [row, Vector.getElem_ofFn, completions, ih b]
    split_ifs with hb
    · exact congrArg (completions k b.val + ·) (ih ⟨_, by omega⟩)
    · rfl

/-- Number of subsets available at one residual budget, computed by tabulating rows. -/
def count (k b : ℕ) : ℕ := (row b k)[b]

private theorem count_eq (k b : ℕ) : count k b = completions k b := row_eq b k ⟨b, by omega⟩

private theorem count_zero (b : ℕ) : count 0 b = 1 := by rw [count_eq]; rfl

private theorem count_succ (k b : ℕ) : count (k + 1) b = count k b +
    if 2 * k + 1 ≤ b then count k (b - (2 * k + 1)) else 0 := by
  simp only [count_eq, completions]

/-- The count in a cell fits in at most `k + 1` binary digits. -/
theorem count_bound (k b : ℕ) : count k b ≤ 2 ^ k := by
  induction k generalizing b with
  | zero => rw [count_zero, pow_zero]
  | succ k ih =>
    rw [count_succ, pow_succ, Nat.mul_two]
    apply Nat.add_le_add (ih _) _
    split_ifs <;> first | exact ih _ | exact Nat.zero_le _

/-- Rank of a subset among the admissible subsets of the first `k` modes. -/
def rank : ℕ → ℕ → Finset ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, b, S =>
    if k ∈ S then count k b + rank k (b - (2 * k + 1)) (S.erase k) else rank k b S

/-- Decode a rank by testing each mode against the size of the branch which omits it. -/
def unrank : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | k + 1, b, r =>
    let skip := count k b
    if r < skip then unrank k b r else insert k (unrank k (b - (2 * k + 1)) (r - skip))

private def Admissible (k b : ℕ) (S : Finset ℕ) := S ⊆ Finset.range k ∧ doubledEnergy S ≤ b

private theorem pivot_absent {k b : ℕ} {S : Finset ℕ} (h : Admissible k b S) : k ∉ S :=
  fun hmem => Nat.lt_irrefl _ (Finset.mem_range.mp (h.1 hmem))

private theorem admissible_insert {k b : ℕ} {S : Finset ℕ}
    (hb : 2 * k + 1 ≤ b) (h : Admissible k (b - (2 * k + 1)) S) : Admissible (k+1) b (insert k S) := by
  constructor
  · rw [Finset.range_add_one]
    exact Finset.insert_subset_insert _ h.1
  · have he : doubledEnergy (insert k S) = 2*k+1 + doubledEnergy S :=
      Finset.sum_insert (pivot_absent h)
    have := h.2
    omega

private theorem admissible_erase {k b : ℕ} {S : Finset ℕ} (h : Admissible (k+1) b S) (hk : k ∈ S) :
    2 * k + 1 ≤ b ∧ Admissible k (b - (2 * k + 1)) (S.erase k) := by
  have he : doubledEnergy (S.erase k) + (2 * k + 1) = doubledEnergy S := S.sum_erase_add _ hk
  have := h.2
  refine ⟨by omega, ?_, by omega⟩
  intro i hi
  obtain ⟨hi', hiS⟩ := Finset.mem_erase.mp hi
  have := Finset.mem_range.mp (h.1 hiS)
  exact Finset.mem_range.mpr (by omega)

private theorem unrank_spec (k b r : ℕ) (hr : r < count k b) :
    Admissible k b (unrank k b r) ∧ rank k b (unrank k b r) = r := by
  induction k generalizing b r with
  | zero =>
    rw [count_zero] at hr
    simp [Admissible, unrank, rank, doubledEnergy, show r = 0 by omega]
  | succ k ih =>
    rw [unrank]
    by_cases hskip : r < count k b
    · rw [ite_eq_left hskip]
      obtain ⟨h, he⟩ := ih b r hskip
      exact ⟨⟨h.1.trans (Finset.range_mono (by omega)), h.2⟩, by rw [rank, ite_eq_right (pivot_absent h), he]⟩
    · rw [ite_eq_right hskip]
      rw [count_succ] at hr
      have hb : 2 * k + 1 ≤ b := by
        by_contra h
        rw [ite_eq_right h] at hr
        omega
      rw [ite_eq_left hb] at hr
      obtain ⟨h, he⟩ := ih (b - (2 * k + 1)) (r - count k b) (by omega)
      refine ⟨admissible_insert hb h, ?_⟩
      rw [rank, ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert (pivot_absent h), he]
      omega

private theorem rank_spec (k b : ℕ) (S : Finset ℕ) (h : Admissible k b S) :
    rank k b S < count k b ∧ unrank k b (rank k b S) = S := by
  induction k generalizing b S with
  | zero =>
    have hS : S = ∅ := Finset.subset_empty.mp h.1
    simp [rank, unrank, count_zero, hS]
  | succ k ih =>
    rw [rank, count_succ]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk]
      obtain ⟨hb, h'⟩ := admissible_erase h hk
      obtain ⟨hlt, he⟩ := ih _ _ h'
      rw [ite_eq_left hb]
      exact ⟨by omega, by simp [unrank, he, Finset.insert_erase hk]⟩
    · rw [ite_eq_right hk]
      have hs := h.1
      rw [Finset.range_add_one, Finset.subset_insert_iff_of_notMem hk] at hs
      obtain ⟨hlt, he⟩ := ih b S ⟨hs, h.2⟩
      exact ⟨by omega, by simp [unrank, hlt, he]⟩

private theorem state_admissible {E : ℕ} (S : EnergyState E) : Admissible E (2*E) S.val :=
  ⟨Finset.mem_powerset.mp (CrossingCircuit.cutoffEmbedding (E := E) le_rfl S).property,
    mem_fullCutoff.mp S.property⟩

private def stateEquiv (E : ℕ) : EnergyState E ≃ Fin (count E (2*E)) where
  toFun S := ⟨rank E (2*E) S.val, (rank_spec _ _ _ (state_admissible S)).1⟩
  invFun r := ⟨unrank E (2*E) r.val, mem_fullCutoff.mpr (unrank_spec _ _ _ r.isLt).1.2⟩
  left_inv S := Subtype.ext (rank_spec _ _ _ (state_admissible S)).2
  right_inv r := Fin.ext (unrank_spec _ _ _ r.isLt).2

/-- The dynamic-programming count agrees with the number `Q(E)` in the crossing. -/
theorem count_eq_cutoff (E : ℕ) : count E (2*E) = cutoffCount (2*E) := by
  simpa only [Fintype.card_fin, energyState_card] using (Fintype.card_congr (stateEquiv E)).symm

/-- Executable rank/unrank equivalence for the final shared state wire. -/
def energyStateEquiv (E : ℕ) : EnergyState E ≃ Fin (cutoffCount (2*E)) :=
  (stateEquiv E).trans (finCongr (count_eq_cutoff E))

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanChoice.lean
section

/-! # Balancing by the increments of conditional bin means

At a fresh cell choose a candidate minimizing the scalar product of its new mean loads
with the old mean loads. The scalar product of the increment with the old vector is
then nonpositive. The initial target is constant on each load group and the group totals
are conserved, so its scalar product with the increment vanishes. Each squared increment
is bounded by the squared width incident to the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] {z : ℕ}

/-- Scalar product on the list of cable and delivery bins. -/
def dot (x y : J → ℝ) : ℝ := ∑ j, x j * y j

/-- Squared distance of the conditional mean vector from its initial value. -/
def energy (x target : J → ℝ) : ℝ := ∑ j, (x j - target j)^2

/-- The vector of actual conditional means of the load in each bin. -/
noncomputable def mean (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) : J → ℝ := fun j => conditioned (load j) s x

/-- Full candidate score. Subtracting the contribution of unaffected rows preserves its
least minimizer and gives the incident-row implementation. -/
noncomputable def trial (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℝ :=
  dot (mean load s x) (mean load (insert c s) (Function.update x c v))

/-- Process cells in public order, choosing the first minimizing label at every fresh cell. -/
noncomputable def follow (load : J → (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x => if c ∈ s then follow load cs s x else
    follow load cs (insert c s) (Function.update x c (firstMinimum (trial load s x c)))

private theorem dot_expected (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) (c : C) (hc : c ∉ s) :
    (𝔼 v, trial load s x c v) = dot (mean load s x) (mean load s x) := by
  unfold trial dot mean
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_expect, conditioned_insert _ _ _ hc]

/-- Choosing the minimum guarantees a nonpositive scalar product of the mean change with
the old loads, since averaging the candidate means gives back the old means. -/
theorem trial_le_self (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (hc : c ∉ s) : trial load s x c (firstMinimum (trial load s x c)) ≤
      dot (mean load s x) (mean load s x) := by
  rw [← dot_expected load s x c hc]
  exact Finset.le_expect Finset.univ_nonempty fun v _ => firstMinimum_le _ v

/-- The exact algebraic change of squared distance. -/
theorem energy_change (x y target : J → ℝ) :
    energy y target = energy x target + 2*(dot x y-dot x x) -
      2*(dot target y-dot target x) + ∑ j, (y j-x j)^2 := by
  unfold energy dot
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _; ring

/-- The candidate update increases the squared error by at most the sum of squared
per-bin incidence bounds, including when a neighboring endpoint was already fixed. -/
theorem energy_step (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (hc : c ∉ s) (target bound : J → ℝ)
    (conserve : ∀ v, dot target (mean load (insert c s) (Function.update x c v)) =
      dot target (mean load s x))
    (jump : ∀ v j, |mean load (insert c s) (Function.update x c v) j - mean load s x j| ≤ bound j) :
    let next := mean load (insert c s) (Function.update x c (firstMinimum (trial load s x c)))
    energy next target ≤ energy (mean load s x) target + ∑ j, (bound j)^2 := by
  intro next
  have hmin := trial_le_self load s x c hc
  change dot (mean load s x) next ≤ dot (mean load s x) (mean load s x) at hmin
  have htarget := conserve (firstMinimum (trial load s x c))
  change dot target next = _ at htarget
  have hsq : (∑ j, (next j-mean load s x j)^2) ≤ ∑ j, (bound j)^2 := by
    apply sum_le_sum
    intro j _
    have h := jump (firstMinimum (trial load s x c)) j
    change |next j-mean load s x j| ≤ bound j at h
    nlinarith only [sq_abs (next j-mean load s x j), mul_self_le_mul_self (abs_nonneg _) h]
  rw [energy_change (mean load s x) next target, htarget]
  linarith

/-- Accumulate the charges for each visited cell. Repeated names are skipped. -/
theorem follow_le (load : J → (C → Fin (z+1)) → ℝ) (cs : List C) (s : Finset C)
    (x : C → Fin (z+1)) (target : J → ℝ) (bound : C → J → ℝ)
    (conserve : ∀ s x c v, dot target (mean load (insert c s) (Function.update x c v)) =
      dot target (mean load s x))
    (jump : ∀ s x c v j, |mean load (insert c s) (Function.update x c v) j - mean load s x j| ≤ bound c j) :
    energy (mean load (cs.toFinset ∪ s) (follow load cs s x)) target ≤
      energy (mean load s x) target + (cs.map (fun c => ∑ j, (bound c j)^2)).sum := by
  induction cs generalizing s x with
  | nil => simp [follow]
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ s := by ext; simp; grind
      rw [he, follow, ite_eq_left hc, List.map_cons, List.sum_cons]
      have hn : 0 ≤ ∑ j, (bound c j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith only [ih s x, hn]
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ insert c s := by ext; simp
      rw [he, follow, ite_eq_right hc, List.map_cons, List.sum_cons]
      have h₁ := energy_step load s x c hc target (bound c) (conserve s x c) (jump s x c)
      have h₂ := ih (insert c s) (Function.update x c (firstMinimum (trial load s x c)))
      dsimp only at h₁
      linarith

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanFactors.lean
section

/-! # Integer numerators for conditioned cable and delivery records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C : Type*} [DecidableEq C] {z : ℕ}

/-- A single endpoint has probability numerator one while free and zero or the full
denominator after its label is pinned. -/
def factor (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℕ :=
  if c ∈ s then if x c = v then z+1 else 0 else 1

/-- The endpoint numerator fits the common one-symbol denominator. -/
theorem factor_le (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor s x c v ≤ z+1 := by unfold factor; split_ifs <;> omega

/-- Fixing an unrelated cell leaves this endpoint's probability unchanged. -/
theorem factor_unaffected (s : Finset C) (x : C → Fin (z+1)) (c k : C) (v t : Fin (z+1)) (hk : k ≠ c) :
    factor (insert c s) (Function.update x c v) k t = factor s x k t := by simp [factor,hk]

private theorem one_sdiff (s : Finset C) (c : C) :
    ({c} \ s : Finset C) = if c ∈ s then ∅ else {c} := by
  ext i; by_cases hc : c ∈ s <;> simp [hc] <;> aesop

variable [Fintype C]

/-- The data numerator represents exactly the conditioned one-endpoint probability. -/
theorem factor_datum (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    (factor s x c v : ℝ) = (z+1 : ℝ)*pinnedChance (datum (fun _ : Unit => c) v ()) s x := by
  by_cases hc : c ∈ s <;> by_cases hv : x c = v <;>
    simp [factor,pinnedChance,datum,one_sdiff,hc,hv] <;> field_simp

/-- The two endpoint numerators represent the conditioned joint cable probability
even when the two requested labels coincide. Only the cable's cells must be distinct. -/
theorem factor_cable (s : Finset C) (x : C → Fin (z+1)) (a b : C) (u v : Fin (z+1)) (hne : a ≠ b) :
    (factor s x a u * factor s x b v : ℕ) = (z+1 : ℝ)^2*
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
  have dis : Disjoint (datum (fun _ : Unit => a) u ()).sites (datum (fun _ : Unit => b) v ()).sites := by
    simp [datum,hne]
  have together := pinned_independent (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x dis
  have hit_product (y : C → Fin (z+1)) :
      hit (datum (fun _ : Unit => a) u ()) y * hit (datum (fun _ : Unit => b) v ()) y =
      hit (cable (fun _ : Unit => a) (fun _ => b) u v ()) y := by
    by_cases hu : y a = u <;> by_cases hv : y b = v <;> simp [hit,datum,cable,hne.symm,hu,hv]
  have combined : jointChance (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x =
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
    rw [← expect_pinned_product,← expect_pinned_hit]; simp_rw [hit_product]
  rw [Nat.cast_mul,factor_datum s x a u,factor_datum s x b v,← combined,together]
  ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanLoads.lean
section

/-! # Conditional mean loads, endpoint incidence, and conserved totals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Ordered cable bins and single-symbol data-delivery bins. -/
abbrev Bins (z : ℕ) := (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1)

/-- Load functions for the two kinds of bins, on individual cable bits and data bits. -/
def loads (src dst : E → C) (recv : A → C) : Bins z → (C → Fin (z+1)) → ℝ
  | .inl (u,v) => Balancing.load (cable src dst u v)
  | .inr u => Balancing.load (datum recv u)

/-- Uniform target in each bin, before the first cell is pinned. -/
noncomputable def target (E A : Type*) [Fintype E] [Fintype A] (z : ℕ) : Bins z → ℝ
  | .inl _ => Fintype.card E/(z+1 : ℝ)^2
  | .inr _ => Fintype.card A/(z+1 : ℝ)

/-- Width of the cables or deliveries incident to the current cell. -/
def limits (src dst : E → C) (recv : A → C) (c : C) : Bins z → ℝ
  | .inl _ => (univ.filter (fun e => c ∈ ({src e,dst e} : Finset C))).card
  | .inr _ => (univ.filter (fun a => c = recv a)).card

omit [Fintype E] in
/-- A cable between distinct cells contributes precisely to the bin of the ordered pair of
its endpoint labels, also when those labels coincide. -/
theorem cable_hit {L : Type*} [DecidableEq L] (src dst : E → C) (h : ∀ e, src e ≠ dst e)
    (x : C → L) (e : E) (u v : L) :
    hit (cable src dst u v e) x = if (x (src e),x (dst e)) = (u,v) then 1 else 0 := by
  simp [hit,cable,(h e).symm, Prod.ext_iff]

omit [Fintype A] in
/-- A delivery contributes once, in the bin of its receiving cell. -/
theorem datum_hit {L : Type*} [DecidableEq L] (recv : A → C) (x : C → L) (a : A) (u : L) :
    hit (datum recv u a) x = if x (recv a) = u then 1 else 0 := by simp [hit,datum]

private theorem totals (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) :
    (∑ j : Fin (z+1) × Fin (z+1), loads src dst recv (.inl j) x) = Fintype.card E ∧
    (∑ j : Fin (z+1), loads src dst recv (.inr j) x) = Fintype.card A := by
  constructor
  · change (∑ j : Fin (z+1) × Fin (z+1), ∑ e, hit (cable src dst j.1 j.2 e) x) = _
    rw [sum_comm]
    simp [cable_hit src dst h]
  · change (∑ j : Fin (z+1), ∑ a, hit (datum recv j a) x) = _
    rw [sum_comm]
    simp [datum_hit]

private theorem constant_target (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) : dot (target E A z) (fun j => loads src dst recv j x) =
      (Fintype.card E/(z+1 : ℝ)^2) * Fintype.card E + (Fintype.card A/(z+1 : ℝ))* Fintype.card A := by
  obtain ⟨he, ha⟩ := totals src dst recv h x
  rw [dot,Fintype.sum_sum_type]
  dsimp only [target]
  rw [← mul_sum, ← mul_sum, he, ha]

/-- The scalar product with the uniform target stays constant under every pinning,
because each cable still has one ordered label pair and each datum one receiving label. -/
theorem conserve (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    dot (target E A z) (mean (loads src dst recv) (insert c s) (Function.update x c v)) =
      dot (target E A z) (mean (loads src dst recv) s x) := by
  have fixed (s : Finset C) (x : C → Fin (z+1)) : dot (target E A z) (mean (loads src dst recv) s x) =
      (Fintype.card E/(z+1 : ℝ)^2)*Fintype.card E+(Fintype.card A/(z+1 : ℝ))*Fintype.card A := by
    unfold dot mean conditioned
    simp_rw [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    change (𝔼 y, dot (target E A z) (fun j => loads src dst recv j (fill s x y))) = _
    simp_rw [constant_target src dst recv h]
    exact Fintype.expect_const _
  rw [fixed, fixed]

private theorem prob_bound {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (p : Pattern C L) (s : Finset C)
    (x : C → L) : 0 ≤ pinnedChance p s x ∧ pinnedChance p s x ≤ 1 := by
  have hz : 1 ≤ (Fintype.card L : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hzinv : (Fintype.card L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  unfold pinnedChance
  split
  · exact ⟨by positivity, pow_le_one₀ (by positivity) hzinv⟩
  · norm_num

private theorem mean_count {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] {I : Type*} [Fintype I]
    (p : I → Pattern C L) (s : Finset C) (x : C → L) :
    conditioned (Balancing.load p) s x = ∑ i, pinnedChance (p i) s x := by
  unfold conditioned Balancing.load
  rw [Finset.expect_sum_comm]; simp_rw [expect_pinned_hit]

private theorem jump_count {I : Type*} [Fintype I] (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    |conditioned (Balancing.load p) (insert c s) (Function.update x c v) -
      conditioned (Balancing.load p) s x| ≤ (univ.filter fun i => c ∈ (p i).sites).card := by
  classical
  rw [mean_count,mean_count,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [card_filter, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases hc : c ∈ (p i).sites
  · simp only [hc,ite_true,Nat.cast_one]
    have h₁ := prob_bound (p i) (insert c s) (Function.update x c v)
    have h₂ := prob_bound (p i) s x
    rw [abs_le]; constructor <;> linarith
  · simp [hc,pinnedChance_unchanged (p i) s x c hc v]

/-- Fixing one cell changes a bin by at most the total incident width. Other cells'
already pinned labels are arbitrary. -/
theorem mean_jump (src dst : E → C) (recv : A → C) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (v : Fin (z+1)) (j : Bins z) :
    |mean (loads src dst recv) (insert c s) (Function.update x c v) j -
      mean (loads src dst recv) s x j| ≤ limits src dst recv c j := by
  cases j with
  | inl j => exact jump_count (cable src dst j.1 j.2) s x c v
  | inr j => simpa [mean, loads, limits, datum] using jump_count (datum recv j) s x c v

/-- With no pinned cells, the mean vector is the uniform target, also for equal-label bins. -/
theorem mean_empty (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e) (x : C → Fin (z+1)) :
    mean (loads src dst recv) ∅ x = target E A z := by
  funext j
  cases j with
  | inl p =>
    change conditioned (Balancing.load (cable src dst p.1 p.2)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,cable,target,Finset.card_pair (h _),div_eq_mul_inv,inv_pow]
  | inr u =>
    change conditioned (Balancing.load (datum recv u)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,datum,target,div_eq_mul_inv]

/-- With every cell pinned the cached mean is exactly the actual bit load. -/
theorem mean_univ (src dst : E → C) (recv : A → C) (x : C → Fin (z+1)) :
    mean (loads src dst recv) univ x = fun j => loads src dst recv j x := by
  funext j
  have hf (y : C → Fin (z+1)) : fill univ x y = x := by funext c; simp [fill]
  simp [mean,conditioned,hf]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanRows.lean
section

/-! # Incident-row arithmetic for the public cube-label scan

Each record carries the original integer width. The public cache contains the conditional bin
means scaled by the square of the alphabet size. Recomputing an incident subtotal before and
after one pin gives an exact update using natural subtraction without underflow.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

/-- One publicly oriented cable or one delivered block of data. -/
inductive Traffic (C : Type*) where
  | cable (src dst : C) (width : ℕ)
  | delivery (recv : C) (width : ℕ)
  deriving DecidableEq

variable {C I : Type*} [DecidableEq C] {z : ℕ}

/-- Number of unit bits in a public record. -/
def Traffic.width : Traffic C → ℕ
  | .cable _ _ w | .delivery _ w => w

/-- Exactly the records whose conditioned contribution can change at this pin. -/
def touches (c : C) : Traffic C → Prop
  | .cable a b _ => a = c ∨ b = c
  | .delivery a _ => a = c

instance (c : C) (r : Traffic C) : Decidable (touches c r) := by
  cases r <;> unfold touches <;> infer_instance

/-- Width times the common-denominator numerator of this row's conditioned bin hit. -/
def rowNat (s : Finset C) (x : C → Fin (z+1)) : Bins z → Traffic C → ℕ
  | .inl (u,v), .cable a b w => w*factor s x a u*factor s x b v
  | .inr u, .delivery a w => w*(z+1)*factor s x a u
  | _, _ => 0

/-- Each nonnegative bin contribution is at most the width times the common denominator. -/
theorem rowNat_le (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) (r : Traffic C) :
    rowNat s x j r ≤ r.width*(z+1)^2 := by
  rcases j with ⟨u,v⟩ | u
  · cases r with
    | cable a b w =>
      simpa only [rowNat,Traffic.width,pow_two,Nat.mul_assoc] using
        Nat.mul_le_mul (Nat.mul_le_mul_left w (factor_le s x a u)) (factor_le s x b v)
    | delivery a w => exact Nat.zero_le _
  · cases r with
    | cable a b w => exact Nat.zero_le _
    | delivery a w =>
      simpa only [rowNat,Traffic.width,pow_two,Nat.mul_assoc] using
        Nat.mul_le_mul_left (w*(z+1)) (factor_le s x a u)

/-- Only incident rows change, even if some other endpoint had been fixed earlier. -/
theorem rowNat_unaffected (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (j : Bins z) (r : Traffic C) (hn : ¬touches c r) :
    rowNat (insert c s) (Function.update x c v) j r = rowNat s x j r := by
  cases r with
  | cable a b w =>
    change ¬(a = c ∨ b = c) at hn
    rcases j with ⟨u,t⟩|u
    · simp only [rowNat,factor_unaffected s x c a v u (fun h => hn (.inl h)),
        factor_unaffected s x c b v t (fun h => hn (.inr h))]
    · rfl
  | delivery a w =>
    rcases j with j|u
    · rcases j with ⟨u,t⟩; rfl
    · simp only [rowNat,factor_unaffected s x c a v u hn]

variable [Fintype I]

/-- The common scaled mean of a bin, summed over all descriptors. -/
def cache (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i, rowNat s x j (rows i)

/-- The subtotal obtained from the publicly indexed incident rows. -/
def incidentSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i ∈ univ.filter (fun i => touches c (rows i)), rowNat s x j (rows i)

private def restSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i ∈ univ.filter (fun i => ¬touches c (rows i)), rowNat s x j (rows i)

private theorem splitSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    incidentSum rows c s x j + restSum rows c s x j = cache rows s x j :=
  Finset.sum_filter_add_sum_filter_not _ _ _

private theorem restSum_unaffected (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1))
    (v : Fin (z+1)) (j : Bins z) :
    restSum rows c (insert c s) (Function.update x c v) j = restSum rows c s x j :=
  sum_congr rfl fun _ hi => rowNat_unaffected _ _ _ _ _ _ (mem_filter.mp hi).2

/-- A commit updates an existing cache by replacing only the incident subtotal. -/
def commit (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (old : Bins z → ℕ) (j : Bins z) : ℕ :=
  old j - incidentSum rows c s x j + incidentSum rows c (insert c s) (Function.update x c v) j

/-- Committing a pin returns its exact new cache. -/
theorem commit_cache (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    commit rows s x c v (cache rows s x) = cache rows (insert c s) (Function.update x c v) := by
  funext j
  have h := splitSum rows c s x j
  have k := splitSum rows c (insert c s) (Function.update x c v) j
  rw [restSum_unaffected] at k
  unfold commit
  omega

/-- The incident-row candidate score, computed with an already materialized mean array. -/
def candidate (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C)
    (old : Bins z → ℕ) (v : Fin (z+1)) : ℕ :=
  ∑ j, old j*incidentSum rows c (insert c s) (Function.update x c v) j

/-- The incident-row score on the exact old means. -/
def scoreNat (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) :=
  candidate rows s x c (cache rows s x)

/-- The omitted part of the full dot product is a single constant for every trial label. -/
theorem exists_offset (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) :
    ∃ off : ℕ, ∀ v, scoreNat rows s x c v + off =
      ∑ j, cache rows s x j * cache rows (insert c s) (Function.update x c v) j := by
  refine ⟨∑ j, cache rows s x j * restSum rows c s x j, fun v => ?_⟩
  unfold scoreNat candidate
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := splitSum rows c (insert c s) (Function.update x c v) j
  rw [restSum_unaffected] at h
  rw [← Nat.mul_add,h]

/-- Sum of all delivered and cable widths. -/
def totalWidth (rows : I → Traffic C) := ∑ i, (rows i).width

/-- All maintained bin registers fit this uniform cap, including every trial cache. -/
theorem cache_le (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    cache rows s x j ≤ totalWidth rows*(z+1)^2 := by
  unfold cache totalWidth
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => rowNat_le _ _ _ _

/-- The nonnegative candidate fits the stated public word budget. -/
theorem scoreNat_le (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    scoreNat rows s x c v ≤ 2*(z+1)^6*(totalWidth rows)^2 := by
  let sj := insert c s
  let y := Function.update x c v
  have cap (j : Bins z) : incidentSum rows c sj y j ≤ cache rows sj y j := by
    have eq := splitSum rows c sj y j
    omega
  change (∑ j, cache rows s x j * incidentSum rows c sj y j) ≤ _
  calc (∑ j, cache rows s x j * incidentSum rows c sj y j) ≤ ∑ _j : Bins z, (totalWidth rows*(z+1)^2)^2 :=
         sum_le_sum fun j _ => (Nat.mul_le_mul (cache_le rows s x j) ((cap j).trans (cache_le rows sj y j))).trans_eq
           (pow_two _).symm
       _ = ((z+1)^2+(z+1))*(totalWidth rows*(z+1)^2)^2 := by simp [Bins,pow_two]
       _ ≤ (2*(z+1)^2)*(totalWidth rows*(z+1)^2)^2 := by
         gcongr; nlinarith
       _ = _ := by ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanExact.lean
section

/-! # Exact agreement of the sparse integer label scan with the conditional-mean chooser

A descriptor represents every one of its bits with the same endpoint labels. Each bin's integer
cache is its true conditional mean times the square of the number of labels. The omitted
nonincident part of the trial score is constant across candidate labels, so natural-number
comparisons preserve both the order and the public first-minimum tie rule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Descriptor array consisting of all oriented cables and deliveries in their public order. -/
def trafficRows (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) : E ⊕ A → Traffic C :=
  Sum.elim (fun e => .cable (src e) (dst e) (w e)) (fun a => .delivery (recv a) (v a))

/-- Actual loads of all unit wires and data bits in the supplied descriptors. -/
abbrev bitLoads (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :=
  loads (z := z) (fun b : Bits w => src b.1) (fun b : Bits w => dst b.1) (fun b : Bits v => recv b.1)

private theorem bits_mean {I : Type*} [Fintype I] (w : I → ℕ) (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) :
    conditioned (load (fun b : Bits w => p b.1)) s x = ∑ i, (w i : ℝ)*pinnedChance (p i) s x := by
  unfold conditioned load
  rw [expect_sum_comm]
  simp_rw [expect_pinned_hit]
  exact sum_bits w (fun i => pinnedChance (p i) s x)

/-- The physical bin cache equals the conditioned mean of the expanded bits with common
denominator `(z+1)^2`, including bins whose two label symbols agree. -/
theorem cache_scaled (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    (cache (trafficRows src dst recv w v) s x j : ℝ) =
      (z+1 : ℝ)^2 * mean (bitLoads src dst recv w v) s x j := by
  rcases j with ⟨u,t⟩|u
  · change _ = (z+1 : ℝ)^2 * conditioned (load (fun b : Bits w => cable src dst u t b.1)) s x
    rw [bits_mean, mul_sum]
    simp only [cache,Fintype.sum_sum_type,trafficRows,Sum.elim_inl,Sum.elim_inr,rowNat,
      Finset.sum_const_zero,add_zero,Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    have scaled := factor_cable s x (src e) (dst e) u t (hne e)
    change (factor s x (src e) u * factor s x (dst e) t : ℕ) = (z+1 : ℝ)^2 * pinnedChance (cable src dst u t e) s x at scaled
    rw [Nat.mul_assoc,Nat.cast_mul,scaled]
    ring
  · change _ = (z+1 : ℝ)^2 * conditioned (load (fun b : Bits v => datum recv u b.1)) s x
    rw [bits_mean,mul_sum]
    simp only [cache,Fintype.sum_sum_type,trafficRows,Sum.elim_inl,Sum.elim_inr,rowNat,
      Finset.sum_const_zero,zero_add,Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    have scaled := factor_datum s x (recv a) u
    change (factor s x (recv a) u : ℝ) = (z+1 : ℝ)*pinnedChance (datum recv u a) s x at scaled
    rw [Nat.cast_mul,Nat.cast_mul,scaled]
    push_cast
    ring

/-- Each row-score comparison is the corresponding comparison of the full real trial
scores; equality is therefore preserved too. -/
theorem scoreNat_le_iff (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (u t : Fin (z+1)) :
    scoreNat (trafficRows src dst recv w v) s x c u ≤ scoreNat (trafficRows src dst recv w v) s x c t ↔
      trial (bitLoads src dst recv w v) s x c u ≤ trial (bitLoads src dst recv w v) s x c t := by
  let rows := trafficRows src dst recv w v
  obtain ⟨off, hoff⟩ := exists_offset rows s x c
  have scaled (q : Fin (z+1)) : (scoreNat rows s x c q : ℝ)+off =
      (z+1 : ℝ)^4*trial (bitLoads src dst recv w v) s x c q := by
    calc (scoreNat rows s x c q : ℝ)+off =
           ∑ j, (cache rows s x j : ℝ)*(cache rows (insert c s) (Function.update x c q) j : ℝ) := by
             exact_mod_cast hoff q
         _ = _ := by
           dsimp only [rows,trial,dot]
           rw [mul_sum]
           apply sum_congr rfl
           intro j _
           rw [cache_scaled src dst recv w v hne,cache_scaled src dst recv w v hne]
           ring
  change scoreNat rows s x c u ≤ scoreNat rows s x c t ↔ _
  rw [← Nat.cast_le (α := ℝ), ← add_le_add_iff_right (off : ℝ), scaled u, scaled t]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- A finite increasing-order scan preserves its exact first result whenever all score
comparisons agree, even in the presence of repeated minimal values. -/
theorem firstMinimum_of_compare {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (f : Fin (z+1) → X) (g : Fin (z+1) → Y) (h : ∀ a b, f a ≤ f b ↔ g a ≤ g b) :
    firstMinimum f = firstMinimum g := by
  have same (l : List (Fin (z+1))) : l.argmin f = l.argmin g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.argmin_cons,List.argmin_cons,ih]
      cases l.argmin g with
      | none => rfl
      | some b =>
        have cmp : f b < f a ↔ g b < g a := lt_iff_not_ge.trans ((not_congr (h a b)).trans lt_iff_not_ge.symm)
        change (if f b < f a then some b else some a) = if g b < g a then some b else some a
        by_cases hlt : f b < f a
        · rw [ite_eq_left hlt,ite_eq_left (cmp.mp hlt)]
        · rw [ite_eq_right hlt,ite_eq_right (fun h => hlt (cmp.mpr h))]
  exact congrArg (fun m : Option (Fin (z+1)) => m.getD 0) (same _)

/-- An integer-only scan in public cell order, updating its existing cache after each pin. -/
def scanNat {I : Type*} [Fintype I] (rows : I → Traffic C) : List C → Finset C →
    (C → Fin (z+1)) → (Bins z → ℕ) → (C → Fin (z+1))
  | [], _, x, _ => x
  | c :: cs, s, x, old =>
    if c ∈ s then scanNat rows cs s x old else
      let u := firstMinimum (candidate rows s x c old)
      scanNat rows cs (insert c s) (Function.update x c u) (commit rows s x c u old)

/-- The returned labeling is exactly the one from the true conditioned-mean scan. -/
theorem scanNat_eq_follow (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) (hne : ∀ e, src e ≠ dst e)
    (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    scanNat (trafficRows src dst recv w v) cs s x (cache (trafficRows src dst recv w v) s x) =
      follow (bitLoads src dst recv w v) cs s x := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [scanNat,follow,ite_eq_left hc] using ih s x
    · have choose : firstMinimum (candidate (trafficRows src dst recv w v) s x c (cache (trafficRows src dst recv w v) s x)) =
          firstMinimum (trial (bitLoads src dst recv w v) s x c) :=
        firstMinimum_of_compare _ _ (scoreNat_le_iff src dst recv w v hne s x c)
      simp only [scanNat,follow,ite_eq_right hc,choose,commit_cache]
      exact ih _ _

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelStages.lean
section

/-! # Forward stages of the public sparse-label minimizer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Finset

/-- The cells already visited by the native ascending loop. -/
def cellsBefore (n k : ℕ) : Finset (Fin n) := univ.filter fun c => c.val < k

/-- The numeric labels after the first `k` cells have been pinned. -/
def stage {n : ℕ} {I : Type*} [Fintype I] (rows : I → Traffic (Fin n)) (z : ℕ) : ℕ → Fin n → Fin (z+1)
  | 0 => fun _ => 0
  | k+1 => let x := stage rows z k
           if h : k < n then Function.update x ⟨k,h⟩ (firstMinimum (scoreNat rows (cellsBefore n k) x ⟨k,h⟩))
           else x

/-- Extending the assigned prefix inserts exactly its next cell. -/
theorem cellsBefore_succ {n k : ℕ} (h : k < n) : cellsBefore n (k+1) = insert ⟨k,h⟩ (cellsBefore n k) := by
  ext c
  simp [cellsBefore,Fin.ext_iff]; omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanReindex.lean
section

/-! # Reindexing live traffic into sparse public row slots

The cell names may be arbitrary public ordinals. Unoccupied rows and absorbed same-cell
cables contribute zero width. The integer scan still returns the same labels when zero-width
rows use dummy endpoint names, including actual crossing cables of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Finset
open scoped BigOperators

variable {C D I K : Type*} [DecidableEq C] [DecidableEq D] [Fintype I] [Fintype K] {z : ℕ}

/-- Transport both endpoint names into the public numbering. -/
def Traffic.mapCells (e : C → D) : Traffic C → Traffic D
  | .cable a b w => .cable (e a) (e b) w
  | .delivery a w => .delivery (e a) w

/-- A zero-width descriptor may carry different dummy endpoint names. -/
def rowEquivalent (a b : Traffic C) : Prop := a = b ∨ a.width = 0 ∧ b.width = 0

/-- Indexed live rows and zero padding characterize the public input needed by the chooser. -/
structure RowPlacement (rows : I → Traffic C) (raw : K → Traffic D) (cells : C ≃ D) (slots : I ↪ K) : Prop where
  /-- The slot carries this row's width and named endpoints whenever its width is positive. -/
  live : ∀ i, rowEquivalent (raw (slots i)) ((rows i).mapCells cells)
  /-- Every other slot has zero width, regardless of its endpoint names. -/
  unused : ∀ k ∉ Set.range slots, (raw k).width = 0

private theorem update_map (cells : C ≃ D) (x : C → Fin (z+1)) (c : C) (u : Fin (z+1)) :
    (Function.update x c u) ∘ cells.symm = Function.update (x ∘ cells.symm) (cells c) u := by
  funext k
  obtain ⟨a,rfl⟩ := cells.surjective k
  by_cases h : a = c
  · subst a; simp
  · simp [Function.update_of_ne h,show cells a ≠ cells c from cells.injective.ne h]

private theorem factor_map (cells : C ≃ D) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c) v = factor s x c v := by
  simp [factor]

private theorem rowNat_map (cells : C ≃ D) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) (r : Traffic C) :
    rowNat (s.map cells.toEmbedding) (x ∘ cells.symm) j (r.mapCells cells) = rowNat s x j r := by
  rcases j with ⟨u,v⟩|u <;> cases r <;> simp [rowNat,Traffic.mapCells,factor_map]

private theorem rowNat_zero (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) {r : Traffic C} (h : r.width = 0) :
    rowNat s x j r = 0 := Nat.eq_zero_of_le_zero (by simpa [h] using rowNat_le s x j r)

private theorem sum_slots (slots : I ↪ K) (f : K → ℕ) (g : I → ℕ) (live : ∀ i, f (slots i) = g i)
    (unused : ∀ k ∉ Set.range slots, f k = 0) : ∑ k, f k = ∑ i, g i := by
  classical
  rw [← sum_subset (subset_univ (univ.map slots)) (fun k _ h => unused k (by
    rintro ⟨i,rfl⟩; exact h (mem_map.mpr ⟨i,mem_univ _,rfl⟩))),sum_map]
  exact sum_congr rfl fun i _ => live i

/-- Sparse row packing and public cell renaming preserve every scaled conditional mean. -/
theorem RowPlacement.cache_eq {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    cache raw (s.map cells.toEmbedding) (x ∘ cells.symm) j = cache rows s x j := by
  apply sum_slots slots
  · intro i
    rcases p.live i with same|⟨hraw,htyped⟩
    · rw [same,rowNat_map]
    · rw [rowNat_zero _ _ _ hraw,← rowNat_map cells s x j (rows i),rowNat_zero _ _ _ htyped]
  · intro k hk
    exact rowNat_zero _ _ _ (p.unused k hk)

private theorem RowPlacement.choose {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (s : Finset C) (x : C → Fin (z+1)) (c : C) :
    firstMinimum (scoreNat raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c)) =
      firstMinimum (scoreNat rows s x c) := by
  obtain ⟨off,h⟩ := exists_offset rows s x c
  obtain ⟨off',h'⟩ := exists_offset raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c)
  have eq (v : Fin (z+1)) : scoreNat raw (s.map cells.toEmbedding) (x ∘ cells.symm) (cells c) v + off' =
      scoreNat rows s x c v + off := by
    have next (j : Bins z) := p.cache_eq (insert c s) (Function.update x c v) j
    simp only [map_insert,Equiv.coe_toEmbedding,update_map] at next
    rw [h' v,h v]
    simp only [p.cache_eq,next]
  apply firstMinimum_of_compare
  intro u v
  have := eq u
  have := eq v
  omega

/-- Visiting the corresponding public cells in the same order produces identical
labels under the given renaming. -/
theorem RowPlacement.scan {rows : I → Traffic C} {raw : K → Traffic D} {cells : C ≃ D} {slots : I ↪ K}
    (p : RowPlacement rows raw cells slots) (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    scanNat raw (cs.map cells) (s.map cells.toEmbedding) (x ∘ cells.symm) (cache raw (s.map cells.toEmbedding) (x ∘ cells.symm)) =
      (scanNat rows cs s x (cache rows s x)) ∘ cells.symm := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [List.map_cons,scanNat,mem_map_equiv,Equiv.symm_apply_apply,ite_eq_left hc] using ih s x
    · have sel := p.choose s x c
      unfold scoreNat at sel
      simp only [List.map_cons,scanNat,mem_map_equiv,Equiv.symm_apply_apply,ite_eq_right hc,sel,commit_cache]
      simpa only [map_insert,Equiv.coe_toEmbedding,update_map] using
        ih (insert c s) (Function.update x c (firstMinimum (candidate rows s x c (cache rows s x))))

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeMeanBudget.lean
section

/-! # Uniform load bounds of the public mean-increment labeling -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Finset Balancing
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

private def cableInc (src dst : E → C) (c : C) : ℕ := (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card

private def dataInc (recv : A → C) (c : C) : ℕ := (univ.filter fun a => c = recv a).card

private theorem cable_total (src dst : E → C) (hne : ∀ e, src e ≠ dst e) :
    ∑ c, cableInc src dst c = 2*Fintype.card E := by
  simp only [cableInc,card_filter]
  rw [sum_comm]
  have each (e : E) : (∑ c : C, if c ∈ ({src e,dst e} : Finset C) then 1 else 0 : ℕ) = 2 := by
    rw [Fintype.sum_ite_mem, Finset.sum_const, Finset.card_pair (hne e)]
    rfl
  simp only [each, sum_const, card_univ, smul_eq_mul]; omega

private theorem data_total (recv : A → C) : ∑ c, dataInc recv c = Fintype.card A := by
  simp only [dataInc,card_filter]
  rw [sum_comm]; simp

omit [DecidableEq C] in
private theorem charge_le (inc : C → ℕ) (M : ℕ) (h : ∀ c, inc c ≤ M) :
    (∑ c, (inc c : ℝ)^2) ≤ (M : ℝ)*(∑ c, inc c : ℕ) := by
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum; intro c _
  rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h c) (Nat.cast_nonneg _)

/-- The full squared-incidence charge uses each endpoint of each cable and exactly one
receiving cell for each delivered bit. -/
theorem incidence_budget (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e) (he : (Fintype.card E : ℝ) ≤ 2*W) (ha : (Fintype.card A : ℝ) ≤ W)
    (hm : ∀ c, (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card ≤ M)
    (hd : ∀ c, (univ.filter fun a => c = recv a).card ≤ M) :
    (∑ c, ∑ j : Bins z, (limits src dst recv c j)^2) ≤
      (z+1 : ℝ)^2*(4*W*M)+(z+1 : ℝ)*(W*M) := by
  have hE := charge_le (cableInc src dst) M hm
  have hA := charge_le (dataInc recv) M hd
  rw [cable_total src dst hne, Nat.cast_mul, Nat.cast_ofNat] at hE
  rw [data_total recv] at hA
  have ec : (∑ c, (cableInc src dst c : ℝ)^2) ≤ 4*W*M := calc
    _ ≤ (M:ℝ)*(2*Fintype.card E) := hE
    _ ≤ (M:ℝ)*(2*(2*W)) := by gcongr
    _ = _ := by ring
  have ac : (∑ c, (dataInc recv c : ℝ)^2) ≤ W*M := calc
    _ ≤ (M:ℝ)*Fintype.card A := hA
    _ ≤ (M:ℝ)*W := by gcongr
    _ = _ := mul_comm _ _
  have hrow (c : C) : (∑ j : Bins z, (limits src dst recv c j)^2) =
      (z+1 : ℝ)^2*(cableInc src dst c : ℝ)^2+(z+1 : ℝ)*(dataInc recv c : ℝ)^2 := by
    rw [Fintype.sum_sum_type]
    simp [limits, cableInc, dataInc, sq]
  simp_rw [hrow]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ec (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ac (by positivity))

/-- The mean-increment algorithm satisfies Lemma 8.2 on any duplicate-free visiting order
covering the cells, with precisely the manuscript's volume and variance slack. -/
theorem balanced (src dst : E → C) (recv : A → C) (cs : List C) (nodup : cs.Nodup)
    (cover : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e) (he : (Fintype.card E : ℝ) ≤ 2*W) (ha : (Fintype.card A : ℝ) ≤ W)
    (hm : ∀ c, (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card ≤ M)
    (hd : ∀ c, (univ.filter fun a => c = recv a).card ≤ M)
    (slack : (z+1 : ℝ)^2*(4*W*M)+(z+1 : ℝ)*(W*M) ≤ (W/(z+1 : ℝ)^2)^2) :
    let label := follow (loads (z := z) src dst recv) cs ∅ (fun _ => 0)
    (∀ u v, Balancing.load (cable src dst u v) label ≤ 4*W/(z+1 : ℝ)^2) ∧
      ∀ u, Balancing.load (datum recv u) label ≤ 4*W/(z+1 : ℝ) := by
  intro label
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans ha
  have hr := follow_le (loads (z := z) src dst recv) cs ∅ (fun _ => 0) (target E A z)
    (limits src dst recv) (conserve src dst recv hne) (mean_jump src dst recv)
  rw [← List.sum_toFinset _ nodup,cover,union_empty,mean_univ,mean_empty src dst recv hne] at hr
  have budget := incidence_budget (z:=z) src dst recv W M hne he ha hm hd
  have herr : energy (fun j => loads src dst recv j label) (target E A z) ≤ (W/(z+1 : ℝ)^2)^2 := by
    have hz : energy (target E A z) (target E A z) = 0 := by simp [energy]
    rw [hz,zero_add] at hr
    exact hr.trans (budget.trans slack)
  have one (j : Bins z) : loads src dst recv j label ≤ target E A z j + W/(z+1 : ℝ)^2 := by
    have hs := Finset.single_le_sum (f := fun k => (loads src dst recv k label-target E A z k)^2)
      (fun k _ => sq_nonneg _) (mem_univ j)
    have hsq := hs.trans herr
    have habs : |loads src dst recv j label-target E A z j| ≤ W/(z+1 : ℝ)^2 :=
      (sq_le_sq₀ (abs_nonneg _) (div_nonneg hW (sq_nonneg _))).mp (by simpa using hsq)
    linarith only [le_abs_self (loads src dst recv j label-target E A z j), habs]
  constructor
  · intro u v
    have h := one (.inl (u,v))
    change Balancing.load (cable src dst u v) label ≤ Fintype.card E/(z+1 : ℝ)^2 + W/(z+1 : ℝ)^2 at h
    have hdiv := div_le_div_of_nonneg_right he (sq_nonneg (z+1:ℝ))
    rw [mul_div_assoc] at hdiv ⊢
    linarith only [h,hdiv,div_nonneg hW (sq_nonneg (z+1:ℝ))]
  · intro u
    have h := one (.inr u)
    change Balancing.load (datum recv u) label ≤ Fintype.card A/(z+1 : ℝ)+W/(z+1 : ℝ)^2 at h
    have hz : 1 ≤ (z+1:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) z]
    have hzpos : 0 < (z+1:ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right ha hzpos.le
    have hw : W/(z+1 : ℝ)^2 ≤ W/(z+1:ℝ) := div_le_div_of_nonneg_left hW hzpos
      (by nlinarith only [hz,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hz])
    rw [mul_div_assoc]
    linarith only [h,hdiv,hw,div_nonneg hW hzpos.le]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeLabelBinOrdinals.lean
section

/-! # Row-major numbering of cable and data bins in the public label chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice Finset
open scoped BigOperators

/-- Ordered pairs precede the single-label delivery bins. Within the first square
the source is the quotient and the destination the remainder. -/
def binOrdinal (z : ℕ) : Bins z ≃ Fin ((z+1)^2+(z+1)) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (pow_two (z+1)).symm))
    (Equiv.refl _)).trans finSumFinEquiv

/-- A directed pair occupies its row-major position in the first square. -/
theorem binOrdinal_cable {z : ℕ} (u v : Fin (z+1)) :
    (binOrdinal z (.inl (u,v))).val = u.val*(z+1)+v.val := by
  change v.val+(z+1)*u.val = _
  ac_rfl

/-- A delivery bin follows all ordered pairs. -/
theorem binOrdinal_data {z : ℕ} (u : Fin (z+1)) :
    (binOrdinal z (.inr u)).val = (z+1)^2+u.val := rfl

/-- A cable position passes the square guard and division/remainder recover both labels. -/
theorem binOrdinal_cable_decode {z : ℕ} (u v : Fin (z+1)) :
    let i := (binOrdinal z (.inl (u,v))).val
    i < (z+1)^2 ∧ i/(z+1) = u.val ∧ i%(z+1) = v.val := by
  dsimp only
  rw [binOrdinal_cable]
  have bound := (finProdFinEquiv (u,v)).isLt
  change v.val+(z+1)*u.val < (z+1)*(z+1) at bound
  rw [pow_two,Nat.mul_comm u.val (z+1)]
  refine ⟨by omega,?_,?_⟩
  · simp only [Nat.mul_add_div (Nat.zero_lt_succ z),Nat.div_eq_of_lt v.isLt,Nat.add_zero]
  · simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt v.isLt]

/-- The second region fails the cable guard, and subtraction recovers the label. -/
theorem binOrdinal_data_decode {z : ℕ} (u : Fin (z+1)) :
    let i := (binOrdinal z (.inr u)).val
    (z+1)^2 ≤ i ∧ i-(z+1)^2 = u.val := by
  dsimp only; rw [binOrdinal_data]; omega

/-- The complete native trial pass computes the finite incident-row objective
from its componentwise cache and incident contributions. -/
theorem pass_score_eq {C I : Type*} [DecidableEq C] [Fintype I] {z : ℕ}
    (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (b : PassBins) (m : ℕ → ℕ)
    (means : ∀ j, m (b.addr (binOrdinal z j).val) = cache rows s x j)
    (incident : ∀ j, b.after (binOrdinal z j).val =
      incidentSum rows c (insert c s) (Function.update x c v) j) :
    b.score m ((z+1)^2+(z+1)) = scoreNat rows s x c v := by
  unfold PassBins.score scoreNat candidate
  rw [← Fin.sum_univ_eq_sum_range (fun i => m (b.addr i)*b.after i)]
  rw [← (binOrdinal z).sum_comp (fun i => m (b.addr i.val)*b.after i.val)]
  exact sum_congr rfl (fun j _ => congrArg₂ Nat.mul (means j) (incident j))

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end
