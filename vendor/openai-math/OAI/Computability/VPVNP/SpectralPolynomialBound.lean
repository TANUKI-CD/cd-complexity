-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.UniversalCountStack
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import OAI.Computability.VPVNP.PerronRelation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import OAI.Computability.VPVNP.PerronSimplex
import OAI.Computability.VPVNP.ParseIncidenceDefs
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Degrees
import OAI.Computability.VPVNP.MonicGraphRelation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic

-- OAI/Computability/VPVNP/UniversalCountStackBounds.lean
section

/-!
# Time and space for the witness enumerator

For a verifier using at most `B` steps per witness, the counter makes exactly
one call per binary word. The bound on the height of every stack is independent
of the number of calls. This follows by restarting the space estimate at each
call boundary, where the counters have their original widths and the auxiliary
stacks have their original contents.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

open RAMTape TapeWord RAMTape.UnaryWord BurstRAM

variable {K Q : Type*} [DecidableEq K]

/-- Every stack in every intermediate configuration has length at most `cap`. -/
inductive SpaceRun (code : StackCode K Q) (cap : ℕ) : ℕ → Q → Stacks K → Q → Stacks K → Prop
  | nil (q : Q) (s : Stacks K) (hs : ∀ k, (s k).length ≤ cap) : SpaceRun code cap 0 q s q s
  | cons {q s q' s' n t u} (hs : ∀ k, (s k).length ≤ cap) :
      StackStep code q s q' s' → SpaceRun code cap n q' s' t u →
      SpaceRun code cap (n + 1) q s t u

theorem SpaceRun.runs {code : StackCode K Q} {cap n q s t u} (h : SpaceRun code cap n q s t u) :
    StackRuns code n q s t u := by
  induction h with
  | nil => exact .nil ..
  | cons _ step _ ih => exact .cons step ih

theorem SpaceRun.trans {code : StackCode K Q} {cap a b q s q' s' t u}
    (h : SpaceRun code cap a q s q' s') (g : SpaceRun code cap b q' s' t u) :
    SpaceRun code cap (a + b) q s t u := by
  induction h with
  | nil => simpa using g
  | cons hs step _ ih => simpa only [Nat.succ_add] using SpaceRun.cons hs step (ih g)

private theorem step_length {code : StackCode K Q} {q s q' s'}
    (h : StackStep code q s q' s') (k : K) : (s' k).length ≤ (s k).length + 1 := by
  cases h with
  | push =>
    rename_i j b _
    by_cases e : k = j <;> simp [e]
  | pop =>
    rename_i j f _
    by_cases e : k = j <;> simp [e]
    omega
  | goto => omega

theorem spaceRun_of_steps {code : StackCode K Q} {cap n q s t u}
    (h : StackRuns code n q s t u) (hs : ∀ k, (s k).length + n ≤ cap) : SpaceRun code cap n q s t u := by
  induction h with
  | nil => exact .nil _ _ (by simpa using hs)
  | cons step _ ih =>
    refine .cons (fun k => by have := hs k; omega) step (ih fun k => ?_)
    have := step_length step k
    have := hs k
    omega

/-- The low `w` bits in the same order as the finite Boolean witness. -/
def digits (w i : ℕ) : List Bool := wordBits (Fin.ofNat (2 ^ w) i)

@[simp] theorem length_digits (w i : ℕ) : (digits w i).length = w := length_wordBits _

@[simp] theorem value_digits (w i : ℕ) : value (digits w i) = i % (2 ^ w) := by
  rw [digits, value_wordBits, Fin.val_ofNat]

theorem digits_zero (w : ℕ) : digits w 0 = List.replicate w false :=
  eq_of_length_value (by simp) (by simp)

private theorem inc_digits (w i : ℕ) (b : Bool) (hi : i < 2^w) :
    (incScan b (digits w i)).1 = digits w (i + b.toNat) ∧
    ((incScan b (digits w i)).2 = true ↔ 2^w ≤ i + b.toNat) := by
  have h := incScan_value b (digits w i)
  rw [length_digits, value_digits, Nat.mod_eq_of_lt hi] at h
  have hlen := incScan_length b (digits w i)
  rw [length_digits] at hlen
  have hlt := value_lt (incScan b (digits w i)).1
  rw [hlen] at hlt
  constructor
  · apply eq_of_length_value (by simp [hlen])
    rw [value_digits, ← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · cases hc : (incScan b (digits w i)).2 <;> simp [hc] at h ⊢ <;> omega

/-- Applies the witness predicate to the low w bits of the given index in little-endian order. -/
def testAt {w : ℕ} (f : (Fin w → Bool) → Bool) (i : ℕ) : Bool :=
  f (RAMSerialization.wordBits w (Fin.ofNat (2 ^ w) i))

private def tally {w : ℕ} (f : (Fin w → Bool) → Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (testAt f j).toNat

private theorem tally_succ {w : ℕ} (f : (Fin w → Bool) → Bool) (i : ℕ) :
    tally f (i+1) = tally f i + (testAt f i).toNat := Finset.sum_range_succ ..

private theorem tally_le {w : ℕ} (f : (Fin w → Bool) → Bool) (i : ℕ) : tally f i ≤ i := by
  induction i with
  | zero => simp [tally]
  | succ i ih => rw [tally_succ]; cases testAt f i <;> simp <;> omega

private theorem tally_all {w : ℕ} (f : (Fin w → Bool) → Bool) :
    tally f (2^w) = ∑ bits, (f bits).toNat := by
  rw [tally, Finset.sum_range]
  have cast (i : Fin (2^w)) : Fin.ofNat (2^w) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [testAt, cast]
  exact (RAMSerialization.wordBits w).sum_comp (fun bits => (f bits).toNat)

variable {v : Routine (Port K) Q} {aux : Stacks K} {B A w : ℕ} {f : (Fin w → Bool) → Bool}

/-- A full run returns the numeric count in a `w + 1` bit register. The
control remains fixed across word lengths and verifier inputs. Each individual
stack stays within the stated space bound throughout the run. -/
theorem enumerate_runs (haux : ∀ k, (aux k).length ≤ A)
    (hv : ∀ (bits : Fin w → Bool) (count : List Bool), count.length = w + 1 →
      ∃ t ≤ B, v.Runs t (bank aux (List.ofFn bits) count [] [])
        (bank aux (List.ofFn bits) count [] [f bits])) :
    ∃ t ≤ 2 ^ w * (B + 8 * w + 9),
      SpaceRun (enumerate v).standalone (max A (w+1) + (B + 8*w + 9)) t
        (some (enumerate v).entry) (bank aux (digits w 0) (digits (w+1) 0) [] []) none
        (bank aux (digits w 0) (digits (w+1) (∑ bits, (f bits).toNat)) [] []) := by
  let bound := B + 8*w + 9
  let cap := max A (w+1) + bound
  let state (j : ℕ) := bank aux (digits w j) (digits (w+1) (tally f j)) [] []
  let pc (j : ℕ) := if j = 2^w then none else some (enumerate v).entry
  have hs (j : ℕ) (k : Port K) : (state j k).length ≤ max A (w+1) := by
    cases k with
    | aux k => exact (haux k).trans (le_max_left ..)
    | choice => simp [state, bank]
    | total => simp [state, bank]
    | scratch | flag => simp [state, bank]
  have loop (rem j : ℕ) (hr : j + rem = 2^w) :
      ∃ t ≤ rem * bound, SpaceRun (enumerate v).standalone cap t (pc j) (state j)
        none (state (2^w)) := by
    induction rem generalizing j with
    | zero =>
      simp only [Nat.add_zero] at hr
      subst j
      refine ⟨0, by simp, ?_⟩
      rw [show pc (2^w) = none by simp [pc]]
      exact .nil _ _ (fun k => (hs _ k).trans (Nat.le_add_right ..))
    | succ rem ih =>
      have hj : j < 2^w := by omega
      let bits := RAMSerialization.wordBits w (Fin.ofNat (2^w) j)
      obtain ⟨t, ht, verified⟩ := hv bits (digits (w+1) (tally f j)) (length_digits ..)
      have hfit : tally f j < 2^(w+1) := by
        have := tally_le f j
        rw [pow_succ]
        omega
      have hc := inc_digits w j true hj
      have ha := inc_digits (w+1) (tally f j) (testAt f j) hfit
      simp only [Bool.toNat_true] at hc
      have run := iteration_run verified
      have hb : List.ofFn bits = digits w j := rfl
      have he : f bits = testAt f j := rfl
      rw [hb, he, length_digits, length_digits, hc.1, ha.1, ← tally_succ] at run
      have hov : (incScan true (digits w j)).2 = true ↔ j+1 = 2^w := by
        rw [hc.2]
        omega
      simp only [hov] at run
      have step : StackRuns (enumerate v).standalone (t+4*(w+1)+4*w+5) (pc j) (state j)
          (pc (j+1)) (state (j+1)) := by simpa only [pc, ite_eq_right hj.ne, state] using run
      have hd : t+4*(w+1)+4*w+5 ≤ bound := by dsimp [bound]; omega
      have bounded := spaceRun_of_steps (cap := cap) step (fun k => Nat.add_le_add (hs j k) hd)
      obtain ⟨u, hu, rest⟩ := ih (j+1) (by omega)
      refine ⟨_, ?_, bounded.trans rest⟩
      exact (Nat.add_le_add hd hu).trans_eq ((Nat.add_comm ..).trans (Nat.succ_mul ..).symm)
  have h := loop (2^w) 0 (Nat.zero_add _)
  have hp : 0 < 2^w := pow_pos (by decide) _
  have hz : digits w (2^w) = digits w 0 := eq_of_length_value (by simp) (by simp)
  have t0 : tally f 0 = 0 := by simp [tally]
  simpa only [pc, ite_eq_right hp.ne, state, tally_all, hz, t0,
    bound, cap] using h

end UniversalCountStack

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpaceRunMonotone.lean
section

/-! # Enlarging a bound on the height of each machine stack -/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

/-- Enlarge a uniform height bound on every configuration of the same machine run. -/
theorem SpaceRun.mono_cap {K Q : Type*} [DecidableEq K] {code : RAMTape.StackCode K Q}
    {a b t q s q' s'} (h : SpaceRun code a t q s q' s') (hab : a ≤ b) :
    SpaceRun code b t q s q' s' := by
  induction h with
  | nil q s hs => exact .nil q s fun k ↦ (hs k).trans hab
  | cons hs step _ ih => exact .cons (fun k ↦ (hs k).trans hab) step ih

end UniversalCountStack

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SliceGeometryPinning.lean
section

/-!
# Finite slices from coordinate projections

For a coordinate image that is cofinite in the algebraic closure, pin that
coordinate to a base-field value in the image. Finite coordinate images only
shrink during later cuts. If each exceptional set has at most `B` elements and
`B < #K`, at most one pin per variable produces a nonempty slice with at most
`B^t` geometric points.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open Set

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {t : ℕ}

/-- Geometric points satisfying the original equations and a set of base-field
coordinate pins. -/
def pinnedPoints (V : Set (Fin t → E)) (s : Finset (Fin t)) (a : Fin t → K) : Set (Fin t → E) :=
  {x | x ∈ V ∧ ∀ i ∈ s, x i = algebraMap K E (a i)}

/-- The possible values of coordinate `i` on a geometric set. -/
def coordinateImage (V : Set (Fin t → E)) (i : Fin t) : Set E := (fun x => x i) '' V

/-- A coordinate image has at most `B` points, or its complement has at most
`B` points. The finite-set hypotheses distinguish these alternatives even when
`Set.ncard` would vanish on an infinite set. -/
def boundedOrCobounded (S : Set E) (B : ℕ) : Prop :=
  (S.Finite ∧ S.ncard ≤ B) ∨ (Sᶜ.Finite ∧ Sᶜ.ncard ≤ B)

private theorem exists_base_point [Fintype K] {S : Set E} {B : ℕ}
    (h : Sᶜ.Finite) (hc : Sᶜ.ncard ≤ B) (hB : B < Fintype.card K) :
    ∃ c : K, algebraMap K E c ∈ S := by
  by_contra! hall
  let f (c : K) : ↥(Sᶜ) := ⟨algebraMap K E c, hall c⟩
  let : Finite ↥(Sᶜ) := finite_coe_iff.mpr h
  have hle := Nat.card_le_card_of_injective f (fun _ _ he => (algebraMap K E).injective
    (congrArg Subtype.val he))
  change Nat.card K ≤ Sᶜ.ncard at hle
  exact hB.not_ge ((Nat.card_eq_fintype_card (α := K)) ▸ hle.trans hc)

private theorem insert_pin (V : Set (Fin t → E)) (s : Finset (Fin t)) (a : Fin t → K)
    (i : Fin t) (hi : i ∉ s) (c : K) :
    pinnedPoints V (insert i s) (Function.update a i c) =
      pinnedPoints V s a ∩ {x | x i = algebraMap K E c} := by
  ext x
  constructor
  · rintro ⟨hv, hx⟩
    refine ⟨⟨hv, fun j hj => ?_⟩, ?_⟩
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa only [Function.update_of_ne hji] using hx j (Finset.mem_insert_of_mem hj)
    · change x i = algebraMap K E c
      simpa only [Function.update_self] using hx i (Finset.mem_insert_self ..)
  · rintro ⟨⟨hv, hx⟩, hc⟩
    refine ⟨hv, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hs
    · change x j = algebraMap K E c at hc
      simpa only [Function.update_self] using hc
    · have hji : j ≠ i := fun e => hi (e ▸ hs)
      rw [Function.update_of_ne hji]
      exact hx j hs

omit [Field E] in
private theorem bounded_set_of_coordinate_images {W : Set (Fin t → E)} {B : ℕ}
    (h : ∀ i, (coordinateImage W i).Finite ∧ (coordinateImage W i).ncard ≤ B) :
    W.Finite ∧ W.ncard ≤ B ^ t := by
  classical
  let target (i : Fin t) := coordinateImage W i
  let (i : Fin t) : Finite (target i) := finite_coe_iff.mpr (h i).1
  let f (x : W) (i : Fin t) : target i := ⟨x.val i, ⟨x.val, x.prop, rfl⟩⟩
  have hf : Function.Injective f := fun u v he => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun he i))
  refine ⟨finite_coe_iff.mp (Finite.of_injective f hf), ?_⟩
  calc
    W.ncard ≤ Nat.card ((i : Fin t) → target i) := Nat.card_le_card_of_injective f hf
    _ = ∏ i, (coordinateImage W i).ncard := Nat.card_pi
    _ ≤ ∏ _ : Fin t, B := Finset.prod_le_prod (fun i _ => (h i).2)
    _ = B ^ t := by simp

/-- At most `t` distinct coordinate equations suffice when every projection of
a partially pinned system has a bounded exceptional set. -/
theorem exists_finite_pinned_slice [Fintype K] (V : Set (Fin t → E)) (hv : V.Nonempty)
    (B : ℕ) (hpos : 0 < B) (hB : B < Fintype.card K)
    (hproj : ∀ (s : Finset (Fin t)) (a : Fin t → K) (i : Fin t),
      boundedOrCobounded (coordinateImage (pinnedPoints V s a) i) B) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let W := pinnedPoints V s a
      W.Nonempty ∧ W.Finite ∧ W.ncard ≤ B ^ t := by
  classical
  have build (T : Finset (Fin t)) : ∃ (s : Finset (Fin t)) (a : Fin t → K), s ⊆ T ∧
      let W := pinnedPoints V s a
      W.Nonempty ∧ ∀ i ∈ T, (coordinateImage W i).Finite ∧ (coordinateImage W i).ncard ≤ B := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨∅, 0, le_rfl, by simpa [pinnedPoints] using hv, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨s, a, hs, hw, hbound⟩ := ih
      let W := pinnedPoints V s a
      rcases hproj s a i with hfin | ⟨hco, hsize⟩
      · refine ⟨s, a, hs.trans (Finset.subset_insert ..), hw, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hT
        · exact hfin
        · exact hbound j hT
      · obtain ⟨c, x, hx, he⟩ := exists_base_point hco hsize hB
        let W' := pinnedPoints V (insert i s) (Function.update a i c)
        have hW : W' = W ∩ {y | y i = algebraMap K E c} :=
          insert_pin V s a i (fun hm => hi (hs hm)) c
        refine ⟨insert i s, Function.update a i c, Finset.insert_subset_insert _ hs,
          ⟨x, (show x ∈ W' from hW.symm ▸ ⟨hx, he⟩)⟩, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hT
        · have hsub : coordinateImage W' j ⊆ {algebraMap K E c} := by
            rintro _ ⟨y, hy, rfl⟩
            exact (hW ▸ hy).2
          exact ⟨(finite_singleton _).subset hsub, (ncard_le_ncard hsub).trans (by simpa using (Nat.succ_le_of_lt hpos))⟩
        · have hsub : coordinateImage W' j ⊆ coordinateImage W j :=
            image_mono (hW.symm ▸ inter_subset_left)
          exact ⟨(hbound j hT).1.subset hsub, (ncard_le_ncard hsub (hbound j hT).1).trans (hbound j hT).2⟩
  obtain ⟨s, a, _, hn, hb⟩ := build Finset.univ
  exact ⟨s, a, hn, bounded_set_of_coordinate_images (fun i => hb i (Finset.mem_univ _))⟩

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SliceGeometryPencil.lean
section

/-!
# Exceptional parameters for matrices of affine polynomials

A maximal-rank specialization supplies a nonzero minor. Its determinant
remains nonzero off at most one exceptional scalar per column, because the
matrix entries have degree at most one. Comparing two such ranks therefore
gives a bounded or cobounded parameter set.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceGeometry

open VPVNP.Crossing VPVNP.RankQuery
open scoped Polynomial

variable {E : Type*} [Field E]

private theorem natDegree_det_le_card {q : ℕ} (M : Matrix (Fin q) (Fin q) E[X])
    (hd : ∀ i j, (M i j).natDegree ≤ 1) : M.det.natDegree ≤ q := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  calc
    _ ≤ ∑ i, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _ : Fin q, 1 := Finset.sum_le_sum (fun i _ => hd (σ i) i)
    _ = _ := by simp

/-- The rank is constant away from at most `#J` parameters. This also covers
empty matrices and finite fields. -/
theorem exists_generic_rank {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J E[X]) (hd : ∀ i j, (M i j).natDegree ≤ 1) :
    ∃ (r : ℕ) (S : Finset E), S.card ≤ Fintype.card J ∧
      ∀ c ∉ S, (M.map (Polynomial.eval c)).rank = r := by
  classical
  let ρ (c : E) := (M.map (Polynomial.eval c)).rank
  have hb : BddAbove (Set.range ρ) :=
    ⟨Fintype.card J, fun _ ⟨c, h⟩ => h ▸ (M.map (Polynomial.eval c)).rank_le_card_width⟩
  obtain ⟨c₀, hc⟩ := Nat.sSup_mem (Set.range_nonempty ρ) hb
  have hmax (c : E) : ρ c ≤ ρ c₀ := hc ▸ le_csSup hb (Set.mem_range_self c)
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let A := (M.map (Polynomial.eval c₀)).submatrix e f
  have hr : A.rank = ρ c₀ := Matrix.rank_submatrix _ _ _
  obtain ⟨U, hu, _⟩ := exists_isolatedBasis E A.row (hr.symm.trans A.rank_eq_finrank_span_row)
  obtain ⟨V, hv, _⟩ := exists_isolatedBasis E A.col (hr.symm.trans A.rank_eq_finrank_span_cols)
  have hn := (compound_ne_zero_iff A hr U V).mpr ⟨hu, hv⟩
  let rows := e ∘ Set.powersetCard.ofFinEmbEquiv.symm U
  let cols := f ∘ Set.powersetCard.ofFinEmbEquiv.symm V
  let N := M.submatrix rows cols
  let D := N.det
  have he (c : E) : D.eval c = ((M.map (Polynomial.eval c)).submatrix rows cols).det :=
    (Polynomial.evalRingHom c).map_det N
  have hD : D ≠ 0 := by
    intro h0
    apply hn
    change ((M.map (Polynomial.eval c₀)).submatrix rows cols).det = 0
    rw [← he, h0, Polynomial.eval_zero]
  refine ⟨ρ c₀, D.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans
    ((natDegree_det_le_card N (fun i j => hd (rows i) (cols j))).trans
      (M.map (Polynomial.eval c₀)).rank_le_card_width)), fun c h => ?_⟩
  apply le_antisymm (hmax c)
  have hdet : ((M.map (Polynomial.eval c)).submatrix rows cols).det ≠ 0 := by
    rw [← he]
    exact fun hz => h (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD).mpr hz))
  have hle := (M.map (Polynomial.eval c)).rank_submatrix_le rows cols
  rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle

/-- The strict rank comparison of two affine polynomial matrices with the same
column type holds at finitely many parameters or at all but finitely many. -/
theorem boundedOrCobounded_rank_lt {I L J : Type*} [Fintype I] [Fintype L] [Fintype J]
    (M : Matrix I J E[X]) (N : Matrix L J E[X])
    (hm : ∀ i j, (M i j).natDegree ≤ 1) (hn : ∀ i j, (N i j).natDegree ≤ 1) :
    boundedOrCobounded {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank}
      (2 * Fintype.card J) := by
  classical
  obtain ⟨r, S, hs, hr⟩ := exists_generic_rank M hm
  obtain ⟨q, T, ht, hq⟩ := exists_generic_rank N hn
  let U := S ∪ T
  have hU : (U : Set E).ncard ≤ 2 * Fintype.card J := by
    rw [Set.ncard_coe_finset, two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)
  have hcmp (c : E) (hc : c ∉ U) :
      (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank ↔ r < q := by
    rw [hr c (fun h => hc (Finset.mem_union_left _ h)), hq c (fun h => hc (Finset.mem_union_right _ h))]
  by_cases hlt : r < q
  · right
    have hsub : {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank}ᶜ ⊆ U := by
      intro c hc
      by_contra h
      exact hc ((hcmp c h).mpr hlt)
    exact ⟨U.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub).trans hU⟩
  · left
    have hsub : {c : E | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} ⊆ U := by
      intro c hc
      by_contra h
      exact hlt ((hcmp c h).mp hc)
    exact ⟨U.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub).trans hU⟩

end SliceGeometry

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/RadicalCertificate.lean
section

/-!
# Clearing the Rabinowitsch certificate

In Appendix D.1 of *VP and VNP differ over every field*, the auxiliary equation
`1 - y f` converts a vanishing question into a certificate of inconsistency.
Index the original variables by `Fin t` and the extra variable by zero in
`Fin (t + 1)`. Substitution of `1/f` in the fraction field clears all denominators
with a single power `f ^ P` and controls the total degree of each new multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] {t : ℕ}

private theorem univariate_rename_succ (p : MvPolynomial (Fin t) K) :
    finSuccEquiv K t (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- The coefficient of `y ^ b` is multiplied by `f ^ (P - b)` to clear its denominator. -/
noncomputable def clearedMultiplier (P : ℕ) (f : MvPolynomial (Fin t) K)
    (A : MvPolynomial (Fin (t + 1)) K) : MvPolynomial (Fin t) K :=
  let a := finSuccEquiv K t A
  ∑ b ∈ a.support, a.coeff b * f ^ (P - b)

/-- Total-degree control for the multipliers indexing the rows of the Macaulay matrix. -/
theorem clearedMultiplier_totalDegree (P : ℕ) (f : MvPolynomial (Fin t) K)
    (A : MvPolynomial (Fin (t + 1)) K) :
    (clearedMultiplier P f A).totalDegree ≤ A.totalDegree + P * f.totalDegree := by
  apply totalDegree_finsetSum_le
  intro b hb
  have h := totalDegree_coeff_finSuccEquiv_add_le A b (Polynomial.mem_support_iff.mp hb)
  apply (totalDegree_mul _ _).trans
  exact Nat.add_le_add (by omega) ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le P b)))

private theorem map_clearedMultiplier (P : ℕ) {f : MvPolynomial (Fin t) K} (hf : f ≠ 0)
    (A : MvPolynomial (Fin (t + 1)) K) (hA : A.totalDegree ≤ P) :
    let φ := algebraMap (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    φ (clearedMultiplier P f A) =
      (φ f) ^ P * (finSuccEquiv K t A).eval₂ φ (φ f)⁻¹ := by
  intro φ
  have hφ : φ f ≠ 0 := by
    exact fun h ↦ hf (IsFractionRing.injective _ _ (h.trans φ.map_zero.symm))
  rw [clearedMultiplier, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have h := totalDegree_coeff_finSuccEquiv_add_le A b (Polynomial.mem_support_iff.mp hb)
  rw [map_mul, map_pow, pow_sub₀ _ hφ (by omega), inv_pow, mul_left_comm]

/-- Bounded Rabinowitsch denominator clearing. From the identity for `1` in the extended
ring, obtain an identity for `f ^ P` in the original polynomial ring. -/
theorem clear_certificate {ι : Type*} [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (hf : f ≠ 0) (A : ι → MvPolynomial (Fin (t + 1)) K)
    (B : MvPolynomial (Fin (t + 1)) K) {H P : ℕ} (hHP : H ≤ P)
    (hA : ∀ i, (A i).totalDegree ≤ H)
    (hcert : (∑ i, A i * rename Fin.succ (F i)) + B * (1 - X 0 * rename Fin.succ f) = 1) :
    (∑ i, clearedMultiplier P f (A i) * F i = f ^ P) ∧
      ∀ i, (clearedMultiplier P f (A i)).totalDegree ≤ H + P * f.totalDegree := by
  constructor
  · let φ := algebraMap (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    have hφ : φ f ≠ 0 := fun h ↦ hf (IsFractionRing.injective _ _ (h.trans φ.map_zero.symm))
    let ψ := Polynomial.eval₂RingHom φ (φ f)⁻¹
    have h := congrArg (fun p ↦ ψ (finSuccEquiv K t p)) hcert
    simp only [map_add, map_sum, map_mul, map_sub, map_one, univariate_rename_succ,
      finSuccEquiv_X_zero] at h
    simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      inv_mul_cancel₀ hφ, sub_self, mul_zero, add_zero] at h
    apply IsFractionRing.injective (MvPolynomial (Fin t) K) (FractionRing (MvPolynomial (Fin t) K))
    change φ _ = φ _
    rw [map_sum, map_pow]
    calc
      _ = ∑ i, φ f ^ P * ((finSuccEquiv K t (A i)).eval₂ φ (φ f)⁻¹ * φ (F i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul]
        have hi := map_clearedMultiplier P hf (A i) ((hA i).trans hHP)
        change φ (clearedMultiplier P f (A i)) = _ at hi
        rw [hi, mul_assoc]
      _ = φ f ^ P := by rw [← Finset.mul_sum, h, mul_one]
  · intro i
    exact (clearedMultiplier_totalDegree _ _ _).trans (Nat.add_le_add_right (hA i) _)

/-- The certificate witnesses membership in the radical of the ideal of the original equations. -/
theorem mem_radical_of_certificate {ι : Type*} [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (A : ι → MvPolynomial (Fin (t + 1)) K)
    (B : MvPolynomial (Fin (t + 1)) K) {H P : ℕ} (hHP : H ≤ P)
    (hA : ∀ i, (A i).totalDegree ≤ H)
    (hcert : (∑ i, A i * rename Fin.succ (F i)) + B * (1 - X 0 * rename Fin.succ f) = 1) :
    f ∈ (Ideal.span (Set.range F)).radical := by
  by_cases hf : f = 0
  · exact hf ▸ Ideal.zero_mem _
  · exact Ideal.mem_radical_iff.mpr ⟨P, Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun i ↦ clearedMultiplier P f (A i), (clear_certificate F hf A B hHP hA hcert).1⟩⟩

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MacaulayRows.lean
section

/-!
# The bounded coefficient matrix of the finite slice

Appendix D.1 uses rows given by monomial multiples of the slicing equations.
The bounded Rabinowitsch certificate puts the coefficient vector of the required
power of a vanishing polynomial in this matrix's row space. Conversely, row-space
membership implies vanishing at every geometric zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K : Type*} {t : ℕ} {ι : Type*}

/-- Multi-indices of total degree at most `D` in the original `t` variables. -/
def BoundedMonomial (t D : ℕ) := {a : Fin t →₀ ℕ // a.sum (fun _ e ↦ e) ≤ D}

/-- The exponent of each variable is at most the total degree bound. -/
def BoundedMonomial.encode {t D : ℕ} (a : BoundedMonomial t D) (i : Fin t) : Fin (D + 1) :=
  ⟨a.val i, Nat.lt_succ_of_le (le_trans (by
    by_cases hi : a.val i = 0
    · exact hi ▸ Nat.zero_le _
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)) a.prop)⟩

theorem BoundedMonomial.encode_injective {t D : ℕ} :
    Function.Injective (BoundedMonomial.encode (t := t) (D := D)) := by
  intro a b hab
  exact Subtype.ext <| Finsupp.ext fun i ↦ congrArg Fin.val (congrFun hab i)

instance (t D : ℕ) : Finite (BoundedMonomial t D) :=
  Finite.of_injective _ BoundedMonomial.encode_injective

noncomputable instance (t D : ℕ) : Fintype (BoundedMonomial t D) := Fintype.ofFinite _

/-- Each of the `t` exponents admits at most `D + 1` choices. -/
theorem card_boundedMonomial_le (t D : ℕ) :
    Fintype.card (BoundedMonomial t D) ≤ (D + 1) ^ t := by
  simpa using Fintype.card_le_of_injective (BoundedMonomial.encode (t := t) (D := D))
    BoundedMonomial.encode_injective

section

variable [CommSemiring K]

/-- Coefficient row in the ordered matrix columns through degree `D`. -/
noncomputable def coefficientRow (D : ℕ) :
    MvPolynomial (Fin t) K →ₗ[K] (BoundedMonomial t D → K) :=
  LinearMap.pi fun a ↦ lcoeff K a.val

/-- The row indexed by `(i, a)` is the coefficient vector of `X^a Fᵢ`. -/
noncomputable def macaulayMatrix (F : ι → MvPolynomial (Fin t) K) (L D : ℕ) :
    Matrix (ι × BoundedMonomial t L) (BoundedMonomial t D) K :=
  fun (i, a) ↦ coefficientRow D (monomial a.val 1 * F i)

/-- The coefficient of a monomial multiple is the original coefficient with its
exponent shifted, or zero if one of the exponents is too small. -/
theorem macaulayMatrix_apply (F : ι → MvPolynomial (Fin t) K) {L D : ℕ}
    (r : ι × BoundedMonomial t L) (j : BoundedMonomial t D) :
    macaulayMatrix F L D r j =
      if r.2.val ≤ j.val then (F r.1).coeff (j.val - r.2.val) else 0 := by
  change (monomial r.2.val 1 * F r.1).coeff j.val = _
  simp [coeff_monomial_mul']

/-- For integer equations, the same absolute coefficient bound applies to every row. -/
theorem macaulayMatrix_natAbs_le (F : ι → MvPolynomial (Fin t) ℤ) {L D B : ℕ}
    (hB : ∀ i a, ((F i).coeff a).natAbs ≤ B) (r : ι × BoundedMonomial t L)
    (j : BoundedMonomial t D) : (macaulayMatrix F L D r j).natAbs ≤ B := by
  rw [macaulayMatrix_apply]
  split_ifs <;> simp [hB]

/-- The row augmenting the certificate matrix has a single nonzero coefficient, one. -/
theorem coefficientRow_one_natAbs_le {D : ℕ} (j : BoundedMonomial t D) :
    ((coefficientRow D (1 : MvPolynomial (Fin t) ℤ)) j).natAbs ≤ 1 := by
  change ((1 : MvPolynomial (Fin t) ℤ).coeff j.val).natAbs ≤ 1
  rw [coeff_one]
  split_ifs <;> decide

private noncomputable def polynomialRows (F : ι → MvPolynomial (Fin t) K) (L : ℕ) :
    Submodule K (MvPolynomial (Fin t) K) :=
  Submodule.span K (Set.range (fun p : ι × BoundedMonomial t L ↦ monomial p.2.val 1 * F p.1))

private theorem rowSpan_eq (F : ι → MvPolynomial (Fin t) K) (L D : ℕ) :
    Submodule.span K (Set.range (macaulayMatrix F L D).row) =
      (polynomialRows F L).map (coefficientRow D) := by
  rw [polynomialRows, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem mul_mem_rows (F : ι → MvPolynomial (Fin t) K) {L : ℕ} (i : ι)
    (g : MvPolynomial (Fin t) K) (hg : g.totalDegree ≤ L) : g * F i ∈ polynomialRows F L := by
  have he : g * F i = ∑ a ∈ g.support, g.coeff a • (monomial a 1 * F i) := by
    conv_lhs => rw [g.as_sum, Finset.sum_mul]
    simp only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [he]
  exact Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨(i, ⟨a, (le_totalDegree ha).trans hg⟩), rfl⟩

/-- Bounded multipliers express the coefficient row of a polynomial combination
in the span of the Macaulay rows, over any commutative semiring. -/
theorem coefficientRow_sum_mul_mem [Fintype ι] (F A : ι → MvPolynomial (Fin t) K)
    {L : ℕ} (D : ℕ) (hA : ∀ i, (A i).totalDegree ≤ L) :
    coefficientRow D (∑ i, A i * F i) ∈ Submodule.span K (Set.range (macaulayMatrix F L D).row) := by
  rw [rowSpan_eq]
  exact ⟨_, Submodule.sum_mem _ fun i _ ↦ mul_mem_rows F i _ (hA i), rfl⟩

end

variable [Field K]

/-- The row space test resulting from the bounded inconsistency certificate, with the
paper's multiplier bound `H + P * R₀` and column bound `H + P * R₀ + d`. -/
theorem coefficientRow_pow_mem [Fintype ι] (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (A : ι → MvPolynomial (Fin (t + 1)) K)
    (B : MvPolynomial (Fin (t + 1)) K) {H P R₀ d : ℕ} (hHP : H ≤ P) (hP : P ≠ 0)
    (hA : ∀ i, (A i).totalDegree ≤ H) (hf : f.totalDegree ≤ R₀)
    (hcert : (∑ i, A i * rename Fin.succ (F i)) + B * (1 - X 0 * rename Fin.succ f) = 1) :
    coefficientRow (H + P * R₀ + d) (f ^ P) ∈ Submodule.span K
      (Set.range (macaulayMatrix F (H + P * R₀) (H + P * R₀ + d)).row) := by
  by_cases hz : f = 0
  · simp [hz, zero_pow hP]
  obtain ⟨he, hb⟩ := clear_certificate F hz A B hHP hA hcert
  rw [← he]
  exact coefficientRow_sum_mul_mem F _ _ fun i ↦
    (hb i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hf) _)

private theorem eq_of_coefficientRow_eq {D : ℕ} {p q : MvPolynomial (Fin t) K}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D)
    (he : coefficientRow D p = coefficientRow D q) : p = q := by
  ext a
  by_cases ha : a.sum (fun _ e ↦ e) ≤ D
  · exact congrFun he ⟨a, ha⟩
  · have hp' : a ∉ p.support := fun h ↦ ha ((le_totalDegree h).trans hp)
    have hq' : a ∉ q.support := fun h ↦ ha ((le_totalDegree h).trans hq)
    simp_all [mem_support_iff]

private theorem rows_degree_le (F : ι → MvPolynomial (Fin t) K) {d L : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ d) :
    polynomialRows F L ≤ restrictTotalDegree (Fin t) K (L + d) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, a⟩, rfl⟩
  apply (mem_restrictTotalDegree ..).mpr
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans a.prop) (hF i))

/-- A coefficient row in the Macaulay row space vanishes at all common zeros of the
equations, including zeros in arbitrary extension fields. -/
theorem aeval_eq_zero_of_row_mem {E : Type*} [Field E] [Algebra K E]
    (F : ι → MvPolynomial (Fin t) K) {L d : ℕ} (hF : ∀ i, (F i).totalDegree ≤ d)
    (p : MvPolynomial (Fin t) K) (hp : p.totalDegree ≤ L + d)
    (hrow : coefficientRow (L + d) p ∈ Submodule.span K (Set.range (macaulayMatrix F L (L + d)).row))
    (x : Fin t → E) (hx : ∀ i, aeval x (F i) = 0) : aeval x p = 0 := by
  rw [rowSpan_eq] at hrow
  obtain ⟨q, hq, he⟩ := hrow
  have hdeg := (mem_restrictTotalDegree ..).mp (rows_degree_le F hF hq)
  have heq := eq_of_coefficientRow_eq hdeg hp he
  subst p
  have hker : polynomialRows F L ≤ LinearMap.ker (aeval x).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, a⟩, rfl⟩
    change aeval x (monomial a.val 1 * F i) = 0
    simp [hx i]
  exact hker hq

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/MacaulayRelations.lean
section

/-!
# Linear relations in the reduced slice algebra

Appendix D.1 descends a bounded coefficient row test to the field of definition.
A power of the cardinality of this finite field acts linearly on polynomials.
Thus a relation among polynomial values on the slice becomes a relation among
the powered coefficient rows modulo the Macaulay row space.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Membership of a row over the base field descends through any field extension.
Apply a base-linear retraction of the scalar inclusion to the coefficient equations. -/
theorem rowSpan_descent {I J : Type*} [Fintype I] (M : Matrix I J K) (v : J → K)
    (hv : (fun j ↦ algebraMap K E (v j)) ∈
      Submodule.span E (Set.range (M.map (algebraMap K E)).row)) :
    v ∈ Submodule.span K (Set.range M.row) := by
  let φ := Algebra.linearMap K E
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  have hfix (k : K) : ψ (algebraMap K E k) = k := DFunLike.congr_fun hψ k
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hv
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ ψ (c i), ?_⟩
  ext j
  have hj : ∑ i, (M i j) • c i = algebraMap K E (v j) := by
    simpa [Algebra.smul_def, mul_comm, Matrix.row, Matrix.map_apply,
      Finset.sum_apply] using congrFun hc j
  simpa [Finset.sum_apply, mul_comm, Matrix.row, hfix] using congrArg ψ hj

variable {t : ℕ} {ι : Type*} [Fintype ι]

/-- The bounded Rabinowitsch certificate may have coefficients in an extension field,
even though the matrix and the tested row are over the base field. -/
theorem coefficientRow_pow_mem_of_extension (F : ι → MvPolynomial (Fin t) K)
    {f : MvPolynomial (Fin t) K} (A : ι → MvPolynomial (Fin (t + 1)) E)
    (B : MvPolynomial (Fin (t + 1)) E) {H P R₀ d : ℕ} (hHP : H ≤ P) (hP : P ≠ 0)
    (hA : ∀ i, (A i).totalDegree ≤ H) (hf : f.totalDegree ≤ R₀)
    (hcert : let φ := algebraMap K E
      (∑ i, A i * rename Fin.succ (map φ (F i))) + B * (1 - X 0 * rename Fin.succ (map φ f)) = 1) :
    coefficientRow (H + P * R₀ + d) (f ^ P) ∈ Submodule.span K
      (Set.range (macaulayMatrix F (H + P * R₀) (H + P * R₀ + d)).row) := by
  let φ := algebraMap K E
  have hf' : (map φ f).totalDegree ≤ R₀ := by
    simpa only [totalDegree, support_map_of_injective f φ.injective] using hf
  have he := coefficientRow_pow_mem (fun i ↦ map φ (F i)) A B hHP hP hA hf' hcert (d := d)
  apply rowSpan_descent (E := E)
  have hm (L D : ℕ) : macaulayMatrix (fun i ↦ map φ (F i)) L D = (macaulayMatrix F L D).map φ := by
    ext ⟨i, a⟩ j
    change (monomial a.val 1 * map φ (F i)).coeff j.val = φ ((monomial a.val 1 * F i).coeff j.val)
    rw [← coeff_map, map_mul, map_monomial, φ.map_one]
  rw [hm] at he
  convert he using 1
  ext j
  change φ ((f ^ P).coeff j.val) = ((map φ f) ^ P).coeff j.val
  rw [← map_pow, coeff_map]

/-- A uniform weak Nullstellensatz certificate bound for systems of degree at most
`D` in `n` variables. The extra equation in the Rabinowitsch system has index `none`. -/
def WeakCertificateBound (E I : Type*) [Field E] [Fintype I] (n D H : ℕ) : Prop :=
  ∀ G : I → MvPolynomial (Fin n) E, (∀ i, (G i).totalDegree ≤ D) →
    (¬∃ x : Fin n → E, ∀ i, eval x (G i) = 0) →
    ∃ A : I → MvPolynomial (Fin n) E, (∀ i, (A i).totalDegree ≤ H) ∧ ∑ i, A i * G i = 1

/-- The two directions of the D.1 row-space criterion. The forward direction takes
the uniform degree bound from the effective weak Nullstellensatz as a hypothesis. -/
theorem row_test_of_weakCertificateBound (F : ι → MvPolynomial (Fin t) K)
    (f : MvPolynomial (Fin t) K) {H P R₀ d : ℕ} (hHP : H ≤ P) (hP : P ≠ 0)
    (hF : ∀ i, (F i).totalDegree ≤ d) (hf : f.totalDegree ≤ R₀)
    (bound : WeakCertificateBound E (Option ι) (t + 1) (max d (R₀ + 1)) H) :
    (∀ x : Fin t → E, (∀ i, aeval x (F i) = 0) → aeval x f = 0) ↔
      coefficientRow (H + P * R₀ + d) (f ^ P) ∈ Submodule.span K
        (Set.range (macaulayMatrix F (H + P * R₀) (H + P * R₀ + d)).row) := by
  constructor
  · intro hvan
    let φ := algebraMap K E
    let lift (p : MvPolynomial (Fin t) K) := rename Fin.succ (map φ p)
    have hlift (p : MvPolynomial (Fin t) K) : (lift p).totalDegree ≤ p.totalDegree := by
      simpa only [totalDegree, support_map_of_injective p φ.injective] using
        totalDegree_rename_le Fin.succ (map φ p)
    let G : Option ι → MvPolynomial (Fin (t + 1)) E
      | some i => lift (F i)
      | none => 1 - X 0 * lift f
    have hdeg (i : Option ι) : (G i).totalDegree ≤ max d (R₀ + 1) := by
      cases i with
      | some i => exact ((hlift _).trans (hF i)).trans (le_max_left _ _)
      | none =>
        apply le_trans _ (le_max_right _ _)
        apply (mem_restrictTotalDegree ..).mp
        apply Submodule.sub_mem
        · exact (mem_restrictTotalDegree ..).mpr (by simp)
        · apply (mem_restrictTotalDegree ..).mpr
          apply (totalDegree_mul _ _).trans
          rw [totalDegree_X, add_comm]
          exact Nat.add_le_add_right ((hlift _).trans hf) _
    have hno : ¬∃ z : Fin (t + 1) → E, ∀ i, eval z (G i) = 0 := by
      rintro ⟨z, hz⟩
      have he (p : MvPolynomial (Fin t) K) : eval z (lift p) = aeval (z ∘ Fin.succ) p := by
        simp only [lift, eval_rename, eval_map, aeval_def, φ]
      have hzero := hvan (z ∘ Fin.succ) (fun i ↦ (he _).symm.trans (hz (some i)))
      have hbad := hz none
      change eval z (1 - X 0 * lift f) = 0 at hbad
      simp [map_sub, map_mul, he, hzero] at hbad
    obtain ⟨A, hA, ha⟩ := bound G hdeg hno
    apply coefficientRow_pow_mem_of_extension F (fun i ↦ A (some i)) (A none)
      hHP hP (fun i ↦ hA (some i)) hf
    simpa only [Fintype.sum_option, G, lift, add_comm] using ha
  · intro hrow x hx
    have hdeg := (totalDegree_pow f P).trans (Nat.mul_le_mul_left _ hf)
    have he := aeval_eq_zero_of_row_mem F hF (f ^ P) (by omega) hrow x hx
    rw [map_pow] at he
    exact (pow_eq_zero_iff hP).mp he

/-- A power of the field cardinality distributes over linear combinations and fixes
their coefficients. -/
theorem linearCombination_pow_card [Fintype K] (s : ℕ) (c : ι → K)
    (p : ι → MvPolynomial (Fin t) K) :
    (∑ i, c i • p i) ^ (Fintype.card K ^ s) = ∑ i, c i • (p i ^ (Fintype.card K ^ s)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, pow_mul, ih]
    let φ := FiniteField.frobeniusAlgHom K (MvPolynomial (Fin t) K)
    change φ (∑ i, c i • _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    exact congrArg (c i • ·) (pow_mul (p i) (Fintype.card K ^ s) (Fintype.card K)).symm

/-- Coefficient rows commute with the base-linear Frobenius relation. -/
theorem poweredRows_sum [Fintype K] (s D : ℕ) (c : ι → K)
    (p : ι → MvPolynomial (Fin t) K) :
    coefficientRow D ((∑ i, c i • p i) ^ (Fintype.card K ^ s)) =
      ∑ i, c i • coefficientRow D (p i ^ (Fintype.card K ^ s)) := by
  simp [linearCombination_pow_card, map_sum]

/-- The value relation for a list of queried polynomials is exactly the corresponding
linear relation on their powered rows modulo the Macaulay row space. In particular
this applies to the monomial lists used in the prefix-rank and coordinate tests. -/
theorem poweredRows_relation_iff [Fintype K] {J : Type*} [Fintype J]
    (F : ι → MvPolynomial (Fin t) K) (p : J → MvPolynomial (Fin t) K) (c : J → K)
    {H s R₀ d : ℕ} (hHP : H ≤ Fintype.card K ^ s) (hF : ∀ i, (F i).totalDegree ≤ d)
    (hp : ∀ j, (p j).totalDegree ≤ R₀)
    (bound : WeakCertificateBound E (Option ι) (t + 1) (max d (R₀ + 1)) H) :
    let P := Fintype.card K ^ s
    let L := H + P * R₀
    (∀ x : Fin t → E, (∀ i, aeval x (F i) = 0) → ∑ j, c j • aeval x (p j) = 0) ↔
      ∑ j, c j • coefficientRow (L + d) (p j ^ P) ∈ Submodule.span K
        (Set.range (macaulayMatrix F L (L + d)).row) := by
  dsimp only
  have hdeg : (∑ j, c j • p j).totalDegree ≤ R₀ := totalDegree_finsetSum_le
    fun j _ ↦ (totalDegree_smul_le _ _).trans (hp j)
  simpa only [map_sum, map_smul, poweredRows_sum] using
    row_test_of_weakCertificateBound F (∑ j, c j • p j) hHP
      (pow_ne_zero _ Fintype.card_pos.ne') hF hdeg bound

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PerronBounds.lean
section

/-!
# Bit lengths of Perron degrees and Macaulay dimensions

The coefficient count for a Perron relation permits a degree that depends on
the number of variables. Its binary logarithm remains polynomially bounded
when the variable count and the input-degree logarithm are polynomially
bounded. The same holds for the dimensions of the resulting Macaulay matrix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- The multiplier degree allowance obtained by substituting in a Perron
relation fits the paper's bound `H(d,t) = (2d)^(4(t+2))`. -/
theorem perronSimplexBound_le_paper_envelope {d t : ℕ} (hd : 3 ≤ d) :
    2 * (d + 1) * (perronSimplexBound (t + 1) (d + 1) + 1) ^ 2 ≤
      (2 * d) ^ (4 * (t + 2)) := by
  let b := 2 * d
  have hradix : 2 * (d + 2) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hcoef : 2 * (d + 1) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hpos : 1 ≤ (2 * (d + 2)) ^ (t + 1) := one_le_pow₀ (by omega)
  have hbase : perronSimplexBound (t + 1) (d + 1) + 1 ≤ b ^ (2 * (t + 1) + 1) := calc
    _ ≤ 3 * (2 * (d + 2)) ^ (t + 1) := by
      change 2 * (2 * (d + 2)) ^ (t + 1) + 1 ≤ _
      omega
    _ ≤ b * (b ^ 2) ^ (t + 1) :=
      Nat.mul_le_mul (by dsimp [b]; omega) (Nat.pow_le_pow_left hradix _)
    _ = _ := by rw [← pow_mul, pow_succ]; ac_rfl
  calc
    _ ≤ b ^ 2 * (b ^ (2 * (t + 1) + 1)) ^ 2 :=
      Nat.mul_le_mul hcoef (Nat.pow_le_pow_left hbase _)
    _ = b ^ (4 * (t + 2)) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The Perron degree has polynomial bit length even for input degrees of
polynomial bit length. -/
theorem polynomiallyBounded_clog_perronSimplexBound {m d : ℕ → ℕ} (hm : PolynomiallyBounded m)
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (perronSimplexBound (m n) (d n))) := by
  have hc := PolynomiallyBounded.clog (PolynomiallyBounded.const 2)
  exact PolynomiallyBounded.clog_mul hc (PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul hc
    (PolynomiallyBounded.clog_add hd (PolynomiallyBounded.clog (PolynomiallyBounded.const 1)))) hm)

/-- The paper's effective Nullstellensatz multiplier allowance has polynomial bit length. -/
theorem polynomiallyBounded_clog_paperBound {t d : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 ((2 * d n) ^ (4 * (t n + 2)))) :=
  PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog (PolynomiallyBounded.const 2)) hd)
    ((PolynomiallyBounded.const 4).mul (ht.add (PolynomiallyBounded.const 2)))

/-- Bit length of the actual index set of columns in a bounded coefficient matrix. -/
theorem polynomiallyBounded_clog_boundedMonomial {t D : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hD : PolynomiallyBounded (fun n => Nat.clog 2 (D n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (BoundedMonomial (t n) (D n)))) :=
  (PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_add hD (PolynomiallyBounded.clog (PolynomiallyBounded.const 1))) ht).of_le
    fun _ => Nat.clog_mono_right _ (card_boundedMonomial_le _ _)

/-- For a Macaulay matrix formed from a certificate of multiplier degree `H`
and equations of degree `d`, both index sets have polynomial bit length. -/
theorem polynomiallyBounded_clog_macaulayDimensions {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {t H d : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hι : PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (ι n))))
    (hH : PolynomiallyBounded (fun n => Nat.clog 2 (H n)))
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (ι n × BoundedMonomial (t n) (H n)))) ∧
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (BoundedMonomial (t n) (H n + d n)))) := by
  simp only [Fintype.card_prod]
  exact ⟨PolynomiallyBounded.clog_mul hι (polynomiallyBounded_clog_boundedMonomial ht hH),
    polynomiallyBounded_clog_boundedMonomial ht (PolynomiallyBounded.clog_add hH hd)⟩

/-- The bit-length allowance for the prime in the characteristic-zero reduction
stays polynomial even if the coefficients have singly exponential bit length. -/
theorem polynomiallyBounded_good_prime_bits {t H d b : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hH : PolynomiallyBounded (fun n => Nat.clog 2 (H n)))
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n)))
    (hb : PolynomiallyBounded (fun n => Nat.clog 2 (b n))) :
    PolynomiallyBounded (fun n => let a := Nat.clog 2 (H n + d n + 1) * t n
      2 * (a + Nat.clog 2 (a + b n + 2)) + 1) := by
  have ha := (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hH hd)
    (PolynomiallyBounded.clog (PolynomiallyBounded.const 1))).mul ht
  exact ((PolynomiallyBounded.const 2).mul (ha.add
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog ha) hb)
      (PolynomiallyBounded.clog (PolynomiallyBounded.const 2))))).add (PolynomiallyBounded.const 1)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/NullstellensatzGraph.lean
section

/-! # The graph used for effective Nullstellensatz certificates

When the equations `F i` have no common zero, the functions `x_j` and
`t * F i` generate the polynomial algebra in `x,t`. A linear Noether
normalization of this generating system keeps each normalized coordinate
linear in `t` and of bounded total degree. This is the graph construction
of Jelonek's proof of the effective Nullstellensatz, specialized to affine
space.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I : Type*} [Field E] {n : ℕ}

/-- The original coordinates and the equation values multiplied by an extra variable. -/
noncomputable def graphGenerator (F : I → MvPolynomial (Fin n) E) :
    Fin n ⊕ I → MvPolynomial (Fin (n+1)) E
  | .inl j => X j.succ
  | .inr i => X 0 * rename Fin.succ (F i)

/-- Qualitative Nullstellensatz gives a certificate before any degree bound is imposed. -/
theorem exists_certificate_of_inconsistent [IsAlgClosed E] [Fintype I]
    (F : I → MvPolynomial (Fin n) E) (hno : ¬ ∃ x : Fin n → E, ∀ i, eval x (F i) = 0) :
    ∃ A : I → MvPolynomial (Fin n) E, ∑ i, A i * F i = 1 := by
  let J := Ideal.span (Set.range F)
  have hzero : zeroLocus E J = ∅ := by
    rw [zeroLocus_span]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply hno
    exact ⟨x, fun i => by simpa only [aeval_eq_eval] using hx (F i) ⟨i, rfl⟩⟩
  have hrad : (1 : MvPolynomial (Fin n) E) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := E), hzero]
    intro x hx
    exact False.elim hx
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hrad
  exact Ideal.mem_span_range_iff_exists_fun.mp (by simpa using hm : 1 ∈ J)

/-- The graph functions generate the full polynomial algebra if the system is inconsistent. -/
theorem graphGenerator_adjoin [IsAlgClosed E] [Fintype I] (F : I → MvPolynomial (Fin n) E)
    (hno : ¬ ∃ x : Fin n → E, ∀ i, eval x (F i) = 0) :
    Algebra.adjoin E (Set.range (graphGenerator F)) = ⊤ := by
  let S := Algebra.adjoin E (Set.range (graphGenerator F))
  have gen (i : Fin n ⊕ I) : graphGenerator F i ∈ S :=
    Algebra.subset_adjoin ⟨i, rfl⟩
  have hrename (p : MvPolynomial (Fin n) E) : rename Fin.succ p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using S.algebraMap_mem c
    | add p q hp hq => simpa using S.add_mem hp hq
    | mul_X p j hp => simpa [graphGenerator] using S.mul_mem hp (gen (.inl j))
  obtain ⟨u, hu⟩ := exists_certificate_of_inconsistent F hno
  have ht : X (0 : Fin (n+1)) ∈ S := by
    have h := congrArg (fun p => X (0 : Fin (n+1)) * rename Fin.succ p) hu
    simp only [map_sum, map_mul, map_one, mul_one, Finset.mul_sum] at h
    rw [← h]
    apply S.sum_mem
    intro i _
    simpa only [graphGenerator, mul_left_comm] using S.mul_mem (hrename (u i)) (gen (.inr i))
  apply top_unique
  rw [← adjoin_range_X (σ := Fin (n+1)) (R := E)]
  apply Algebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  exact Fin.cases ht (fun i => gen (.inl i)) j

/-- Every linear combination of the graph functions has the displayed affine-in-`t` form. -/
theorem graphGenerator_span_decompose [Fintype I] (F : I → MvPolynomial (Fin n) E)
    {q : MvPolynomial (Fin (n+1)) E} (hq : q ∈ Submodule.span E (Set.range (graphGenerator F))) :
    ∃ (l : Fin n → E) (c : I → E), q = (∑ j, C (l j) * X j.succ) +
      X 0 * ∑ i, C (c i) * rename Fin.succ (F i) := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hq
  refine ⟨fun j => v (.inl j), fun i => v (.inr i), ?_⟩
  rw [← hv, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [graphGenerator, smul_eq_C_mul, mul_left_comm]

/-- Normalization by linear combinations increases the equation degree by at most one. -/
theorem graphGenerator_span_degree [Fintype I] (F : I → MvPolynomial (Fin n) E) {D : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ D) {q : MvPolynomial (Fin (n+1)) E}
    (hq : q ∈ Submodule.span E (Set.range (graphGenerator F))) : q.totalDegree ≤ D + 1 := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hq
  rw [← hv]
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_smul_le ..).trans
  cases i with
  | inl j => simp [graphGenerator]
  | inr i =>
    apply (totalDegree_mul ..).trans
    have h := (totalDegree_rename_le Fin.succ (F i)).trans (hF i)
    rw [totalDegree_X]
    omega

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/GraphCertificateExtraction.lean
section

/-! # Bounded certificates from a monic graph relation

Replace the normalized graph coordinates by their linear parts. The difference
between the two substitutions is an explicit combination of the equations.
Its multipliers grow in degree by at most the maximum substitution degree for
each variable in a monomial. Taking the leading power of the graph parameter
then produces a certificate for one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I V W : Type*} [Field E] [Fintype I]

private theorem bounded_substitution_difference
    (F : I → MvPolynomial W E) (a b : V → MvPolynomial W E) (D : ℕ)
    (ha : ∀ v, (a v).totalDegree ≤ D) (hb : ∀ v, (b v).totalDegree ≤ D)
    (c : V → I → MvPolynomial W E) (hc : ∀ v i, (c v i).totalDegree ≤ D)
    (hdiff : ∀ v, ∑ i, c v i * F i = a v - b v) (p : MvPolynomial V E) :
    ∃ A : I → MvPolynomial W E, (∀ i, (A i).totalDegree ≤ D * p.totalDegree) ∧
      ∑ i, A i * F i = aeval a p - aeval b p := by
  classical
  let property (q : MvPolynomial V E) :=
    (aeval a q).totalDegree ≤ D * q.totalDegree ∧
    ∃ A : I → MvPolynomial W E, (∀ i, (A i).totalDegree ≤ D * q.totalDegree) ∧
      ∑ i, A i * F i = aeval a q - aeval b q
  have mono : ∀ s r, property (monomial s r) := by
    apply induction_on_monomial
    · intro r
      exact ⟨by simp, fun _ => 0, by simp, by simp⟩
    · intro q v hq
      by_cases hz : q = 0
      · subst q
        exact ⟨by simp, fun _ => 0, by simp, by simp⟩
      obtain ⟨hdeg, A, hA, hAsum⟩ := hq
      have htotal : (q * X v).totalDegree = q.totalDegree + 1 := by
        rw [totalDegree_mul_of_isDomain hz (X_ne_zero v), totalDegree_X]
      simp only [property, map_mul, aeval_X, htotal, Nat.mul_add, Nat.mul_one]
      refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hdeg (ha v)), ?_⟩
      refine ⟨fun i => aeval a q * c v i + A i * b v, fun i => ?_, ?_⟩
      · exact (totalDegree_add ..).trans (max_le
          ((totalDegree_mul ..).trans (Nat.add_le_add hdeg (hc v i)))
          ((totalDegree_mul ..).trans (Nat.add_le_add (hA i) (hb v))))
      · simp only [add_mul, Finset.sum_add_distrib]
        calc
          _ = aeval a q * (∑ i, c v i * F i) + (∑ i, A i * F i) * b v := by
            rw [Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
          _ = _ := by rw [hdiff, hAsum]; ring
  choose A hA heq using fun s => (mono s (p.coeff s)).2
  refine ⟨fun i => ∑ s ∈ p.support, A s i, fun i => totalDegree_finsetSum_le fun s hs => ?_, ?_⟩
  · apply (hA s i).trans
    exact Nat.mul_le_mul_left _ ((totalDegree_monomial_le s _).trans (le_totalDegree hs))
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [heq, Finset.sum_sub_distrib, ← map_sum, ← p.as_sum]

private theorem separate_parameter {n : ℕ} (p : MvPolynomial (Fin n) E) :
    finSuccEquiv E n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- Replacing the normalized coordinates by polynomials independent of the
parameter amounts to mapping the coefficients of the univariate relation. -/
private theorem specialize_parameter {n m : ℕ} (L : Fin m → MvPolynomial (Fin n) E)
    (U : MvPolynomial (Fin (m+1)) E) :
    finSuccEquiv E n (aeval (Fin.cons (X 0) (fun j => rename Fin.succ (L j))) U) =
      Polynomial.map (aeval L).toRingHom (finSuccEquiv E m U) := by
  induction U using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.map_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ, separate_parameter]

/-- Extract the bounded certificate for an inconsistent system from a monic
relation on a linear Noether normalization of its graph. -/
theorem graph_monic_certificate {n m H D : ℕ} (F : I → MvPolynomial (Fin n) E)
    (hF : ∀ i, (F i).totalDegree ≤ D)
    (Q : Fin m → MvPolynomial (Fin (n+1)) E)
    (hQ : ∀ j, Q j ∈ Submodule.span E (Set.range (graphGenerator F)))
    (U : MvPolynomial (Fin (m+1)) E) (hU : U.totalDegree ≤ H)
    (hmonic : (finSuccEquiv E m U).Monic)
    (hzero : aeval (Fin.cons (X 0) Q) U = 0) :
    ∃ A : I → MvPolynomial (Fin n) E, (∀ i, (A i).totalDegree ≤ (D+1)*H) ∧
      ∑ i, A i * F i = 1 := by
  classical
  choose l c hl using fun j => graphGenerator_span_decompose F (hQ j)
  let L (j : Fin m) : MvPolynomial (Fin n) E := ∑ i, C (l j i) * X i
  have hlift (j) : rename Fin.succ (L j) = ∑ i, C (l j i) * X i.succ := by simp [L]
  let a : Fin (m+1) → MvPolynomial (Fin (n+1)) E := Fin.cons (X 0) (fun j => rename Fin.succ (L j))
  let b : Fin (m+1) → MvPolynomial (Fin (n+1)) E := Fin.cons (X 0) Q
  let diff : Fin (m+1) → I → MvPolynomial (Fin (n+1)) E :=
    Fin.cons (fun _ => 0) (fun j i => -(X 0 * C (c j i)))
  have ha (i) : (a i).totalDegree ≤ D+1 := by
    refine Fin.cases (by simp [a]) (fun j => ?_) i
    simp only [a, Fin.cons_succ, hlift]
    apply totalDegree_finsetSum_le
    intro u _
    simpa using (totalDegree_mul (C (l j u) : MvPolynomial (Fin (n+1)) E) (X u.succ)).trans
      (by simp)
  have hb (i) : (b i).totalDegree ≤ D+1 := by
    exact Fin.cases (by simp [b]) (fun j => graphGenerator_span_degree F hF (hQ j)) i
  have hdiff (i) : ∑ v, diff i v * rename Fin.succ (F v) = a i - b i := by
    refine Fin.cases (by simp [a,b,diff]) (fun j => ?_) i
    simp only [diff, a, b, Fin.cons_succ, hl, hlift, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
    abel
  have hd (i j) : (diff i j).totalDegree ≤ D+1 := by
    refine Fin.cases (by simp [diff]) (fun u => ?_) i
    simp only [diff, Fin.cons_succ, totalDegree_neg]
    exact (totalDegree_mul ..).trans (by simp)
  obtain ⟨M, hM, he⟩ := bounded_substitution_difference (fun i => rename Fin.succ (F i))
    a b (D+1) ha hb diff hd hdiff U
  have hz : aeval b U = 0 := hzero
  rw [hz, sub_zero] at he
  let d := (finSuccEquiv E m U).natDegree
  refine ⟨fun i => (finSuccEquiv E n (M i)).coeff d, fun i => ?_, ?_⟩
  · by_cases hc : (finSuccEquiv E n (M i)).coeff d = 0
    · simp [hc]
    · have := totalDegree_coeff_finSuccEquiv_add_le (M i) d hc
      change ((finSuccEquiv E n (M i)).coeff d).totalDegree ≤ _
      exact ((Nat.le_add_right _ d).trans this).trans ((hM i).trans (Nat.mul_le_mul_left _ hU))
  · have ht := congrArg (fun p => (finSuccEquiv E n p).coeff d) he
    change _ = (finSuccEquiv E n (aeval (Fin.cons (X 0) (fun j => rename Fin.succ (L j))) U)).coeff d at ht
    rw [specialize_parameter, Polynomial.coeff_map, hmonic.coeff_natDegree, map_one] at ht
    simpa only [map_sum, map_mul, separate_parameter, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul_C] using ht

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/EffectiveNullstellensatz.lean
section

/-! # The effective weak Nullstellensatz bound for the evaluator

Section 8.2 uses the multiplier bound `(2D)^(4(n+2))` over algebraically
closed fields. We prove it using the graph of the equation values, a linear
Noether normalization, and a bounded Perron relation. Integral closedness
makes the minimal relation monic, and taking its top parameter coefficient
gives a bounded certificate. This also supplies the effective hypothesis
in the Macaulay row test of Appendix D.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

/-- Every inconsistent degree-`D` system in `n` variables has a certificate of the
explicit degree used in the paper. The equation count and the characteristic are arbitrary. -/
theorem effective_weakCertificateBound (E I : Type*) [Field E] [IsAlgClosed E] [Fintype I]
    {n D : ℕ} (hD : 3 ≤ D) :
    WeakCertificateBound E I n D ((2 * D) ^ (4 * (n + 2))) := by
  classical
  intro F hF hno
  obtain ⟨Q, hQ, hinj, hint⟩ := LinearNormalization.exists_linear_normalization
    (graphGenerator F) (graphGenerator_adjoin F hno)
  let T : MvPolynomial (Fin (n+1)) E := X 0
  let g : Fin ((n+1)+1) → MvPolynomial (Fin (n+1)) E := Fin.cons T Q
  have hd (j : Fin ((n+1)+1)) : (g j).totalDegree ≤ D+1 :=
    Fin.cases (by simp [g, T]) (fun i => graphGenerator_span_degree F hF (hQ i)) j
  obtain ⟨W, hW, hWdeg, hWzero⟩ := perron_relation g hd
  obtain ⟨U, hmonic, hzero, _, hdeg⟩ := monic_relation_of_relation Q T hinj (hint T) W hW hWzero
  obtain ⟨A, hA, hcert⟩ := graph_monic_certificate F hF Q hQ U (hdeg.trans hWdeg) hmonic hzero
  refine ⟨A, fun i => (hA i).trans ?_, hcert⟩
  apply le_trans _ (perronSimplexBound_le_paper_envelope hD)
  let B := perronSimplexBound (n + 1) (D + 1)
  change (D + 1) * B ≤ 2 * (D + 1) * (B + 1)^2
  exact Nat.mul_le_mul (by omega) (by nlinarith only [Nat.zero_le (B*B)])

/-- The actual effective bound in the evaluator's row-space test for radical membership.
The tested polynomial and the matrix may be defined over a smaller base field. -/
theorem row_test_effective {K E I : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    [Fintype I] {n d R₀ P : ℕ} (hd : 3 ≤ d) (F : I → MvPolynomial (Fin n) K)
    (f : MvPolynomial (Fin n) K) (hF : ∀ i, (F i).totalDegree ≤ d) (hf : f.totalDegree ≤ R₀)
    (hP : (2 * max d (R₀+1)) ^ (4 * (n+3)) ≤ P) (hpos : P ≠ 0) :
    let H := (2 * max d (R₀+1)) ^ (4 * (n+3))
    (∀ x : Fin n → E, (∀ i, aeval x (F i) = 0) → aeval x f = 0) ↔
      coefficientRow (H + P * R₀ + d) (f ^ P) ∈ Submodule.span K
        (Set.range (macaulayMatrix F (H + P * R₀) (H + P * R₀ + d)).row) :=
  row_test_of_weakCertificateBound F f hP hpos hF hf
    (effective_weakCertificateBound E (Option I) (hd.trans (le_max_left ..)))

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralLocalizationRational.lean
section

/-!
# Rational scalars in the localization of a spectral semiring

In characteristic zero the images of the positive natural numbers become
units when we invert the nonzero elements of the semiring. This supplies the
rational scalar action used in the algebraic separation argument. Clearing
denominators then writes each nonnegative rational as a ratio of naturals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A commutative ring in which positive natural numbers are units is a
rational algebra by the universal property of the localization of `ℤ`. -/
@[instance_reducible]
noncomputable def ratAlgebraOfUnits (A : Type*) [CommRing A]
    (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A)) : Algebra ℚ A := by
  refine (IsLocalization.lift (S := ℚ) (M := Submonoid.pos ℤ)
    (g := Int.castRingHom A) ?_).toAlgebra
  intro x
  have hx : 0 < x.val := x.property
  have hnat := hunit x.val.toNat (by omega)
  change IsUnit (x.val : A)
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg hx.le] at hnat

/-- Clearing the positive denominator of a nonnegative rational in any
rational algebra gives its natural numerator. -/
theorem den_mul_algebraMap_eq_num_toNat (A : Type*) [CommRing A] [Algebra ℚ A]
    (q : ℚ) (hq : 0 ≤ q) :
    (q.den : A) * algebraMap ℚ A q = (q.num.toNat : A) := by
  have h := congrArg (algebraMap ℚ A) (Rat.den_mul_eq_num q)
  simp only [map_mul, map_natCast, map_intCast] at h
  rw [← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  exact h

end Spectral

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/SpectralPolynomialBound.lean
section

/-!
# Contraction bounds for polynomials in tensor generators

In Theorem 2.4 of *VP and VNP differ over every field*, a contraction of
each monomial in the generators satisfies its own target bound. Expanding
the direct sums and tensor powers on the right of the comparison gives a
polynomial with natural coefficients. Subadditivity and the bound for
copies extend the monomial estimates to this whole polynomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A subadditive function with a bound on copies respects the target
bound for every natural-coefficient polynomial in the generators, provided
it respects the bound on each coefficient-one monomial. -/
theorem polynomial_target_bound {ι S : Type*} [CommSemiring S]
    (Φ : S → ℝ) (G : ι → S) (target : ι → ℝ)
    (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hcopies : ∀ (n : ℕ) (x : S), Φ ((n : S) * x) ≤ (n : ℝ) * Φ x)
    (hmonomial : ∀ d : ι →₀ ℕ,
      Φ (d.prod fun i k => G i ^ k) ≤ d.prod fun i k => target i ^ k)
    (p : MvPolynomial ι ℕ) :
    Φ (MvPolynomial.aeval G p) ≤ MvPolynomial.aeval target p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d n =>
    simp only [MvPolynomial.aeval_monomial]
    exact (hcopies n _).trans (mul_le_mul_of_nonneg_left (hmonomial d) n.cast_nonneg)
  | add p q hp hq =>
    simp only [map_add]
    exact (hadd _ _).trans (add_le_add hp hq)

end Spectral

end VPVNP
end Computability
end OAI

end
