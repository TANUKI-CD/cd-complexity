-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.VPVNP.SlotGraph
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Computability.VPVNP.QueryProgram
import OAI.Computability.VPVNP.GradedComponents
import Mathlib.RingTheory.Ideal.Operations
import OAI.Computability.VPVNP.LinearNormalizationDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import OAI.Computability.VPVNP.PerronSimplex
import OAI.Computability.VPVNP.ParseIncidenceDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.GroupTheory.Perm.Cycle.Basic

-- OAI/Computability/VPVNP/SlotPacking.lean
section

/-!
# Positions, bundles and placements for the shrinking step

Appendix C of *VP and VNP differ over every field* splits a lane into color
bits, an outgoing-slot label, a tag and an unconsumed lane. A wire whose
endpoints are both thick goes into the bundle indexed by its base arc, source
tag and remaining lane. Every other wire supplies exactly one CD demand. Its
C endpoint is thin, with ties settled by the original direction of the arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- A word of the given length with entries in the additive group of integers modulo two. -/
abbrev BitWord (c : ℕ) := Fin c → ZMod 2
/-- A packed site specified by a base vertex, a tag, and the unconsumed lane coordinate. -/
abbrev Site (V Tag L : Type*) := V × (Tag × L)
/-- An old position specified by its packed site, color-bit word, and lane coordinate used to
label a slot. -/
abbrev Position (V H Tag L : Type*) (c : ℕ) := Site V Tag L × (BitWord c × H)
/-- An old arc address consisting of a site, an incident slot number, and the color and
slot-label coordinates of its lane. -/
abbrev Arc (V H Tag L : Type*) (d c : ℕ) := (Site V Tag L × Fin d) × (BitWord c × H)

/-- Input to Appendix C after selecting the proper coloring and tag offsets.
The bijection `slotLabel` lets the lane use a binary vector group even when
the graph's outgoing slots are labeled by `Fin d`. -/
structure PackingData (V H Tag L : Type*) (d c : ℕ) where
  /-- The directed regular base graph matching outgoing and incoming slots for the shrinking
  step. -/
  slots : SlotGraph V d
  /-- The proper coloring of the base vertices used to select the bit that determines whether a
  position is thick. -/
  color : V → Fin c
  proper : ∀ p, color p.1 ≠ color (slots.target p).1
  /-- Bijection from the slot-label coordinate of a lane to the index of one of the outgoing
  slots. -/
  slotLabel : H ≃ Fin d
  /-- Tag increment at each base vertex used when assigning a thin position to its outgoing
  bundle. -/
  offset : V → Tag
  /-- Change in the color-bit word along each base arc, added to the source word when lifting
  the arc. -/
  bitShift : V × Fin d → BitWord c
  /-- Additive displacement of the slot-label coordinate along each base arc. -/
  slotShift : V × Fin d → H
  /-- Displacement of the tag and unconsumed lane coordinates along a base arc of the lifted
  site graph. -/
  siteShift : V × Fin d → Tag × L

variable {V H Tag L : Type*} {d c : ℕ}

/-- Forget the slot of an outgoing (or, dually, incoming) endpoint. -/
def sourcePosition (a : Arc V H Tag L d c) : Position V H Tag L c := (a.1.1, a.2)

namespace PackingData

variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Once the color bits and slot label are suppressed, bundles themselves
form a regular lift with only tag and remaining-lane coordinates. -/
def siteGraph : SlotGraph (Site V Tag L) d := (LiftedSlots.mk P.slots P.siteShift).actualGraph

/-- Each old arc's permutation of the complete coordinate tuple. -/
def actual : Equiv.Perm (Arc V H Tag L d c) :=
  (LiftedSlots.mk P.siteGraph (fun p ↦
    (P.bitShift (p.1.1,p.2), P.slotShift (p.1.1,p.2)))).actualTarget

@[simp] theorem actual_apply (p : Site V Tag L × Fin d) (w : BitWord c) (h : H) :
    P.actual (p,w,h) = (P.siteGraph.target p,w + P.bitShift (p.1.1,p.2),
      h + P.slotShift (p.1.1,p.2)) := rfl

@[simp] theorem actual_symm_apply (p : Site V Tag L × Fin d) (w : BitWord c) (h : H) :
    P.actual.symm (p,w,h) = (P.siteGraph.target.symm p,
      w - P.bitShift (P.slots.target.symm (p.1.1,p.2)),
      h - P.slotShift (P.slots.target.symm (p.1.1,p.2))) := rfl

/-- Test the bit belonging to the position's base color. -/
def thick (x : Position V H Tag L c) : Prop := x.2.1 (P.color x.1.1) = 1

instance (x : Position V H Tag L c) : Decidable (P.thick x) := by unfold thick; infer_instance

/-- The bundle assignment offsets the tag while preserving the unconsumed lane. -/
def offsetSite : Equiv.Perm (Site V Tag L) where
  toFun x := (x.1, x.2.1 + P.offset x.1, x.2.2)
  invFun x := (x.1, x.2.1 - P.offset x.1, x.2.2)
  left_inv := by rintro ⟨x,t,g⟩; simp
  right_inv := by rintro ⟨x,t,g⟩; simp

/-- Each thin position is assigned to its own outgoing slot at the offset tag. -/
def assignedBundle (x : Position V H Tag L c) : Site V Tag L × Fin d :=
  (P.offsetSite x.1, P.slotLabel x.2.2)

/-- The demand motifs are indexed by all actual wires outside thick–thick bundles. -/
abbrev Motif := {a : Arc V H Tag L d c //
  ¬ (P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a)))}

/-- On a thin–thin wire `C` is the outgoing endpoint. -/
def C (m : P.Motif) : Position V H Tag L c :=
  if P.thick (sourcePosition m.val) then sourcePosition (P.actual m.val) else sourcePosition m.val

/-- The old endpoint opposite `C`. -/
def D (m : P.Motif) : Position V H Tag L c :=
  if P.thick (sourcePosition m.val) then sourcePosition m.val else sourcePosition (P.actual m.val)

/-- In both possible directions the designated C endpoint is thin. -/
theorem not_thick_C (m : P.Motif) : ¬ P.thick (P.C m) := by
  unfold C
  split_ifs with h
  · exact fun ht ↦ m.property ⟨h,ht⟩
  · exact h

/-- The single bundle which receives this CD demand. -/
def bundle (m : P.Motif) : Site V Tag L × Fin d := P.assignedBundle (P.C m)

/-- The source site of the bundle assigned to a demand motif, serving as its A site. -/
def roleA (m : P.Motif) : Site V Tag L := (P.bundle m).1

/-- The target site of the bundle assigned to a demand motif, serving as its B site. -/
def roleB (m : P.Motif) : Site V Tag L := (P.siteGraph.target (P.bundle m)).1

/-- `false` puts every thin position at the source of its assigned bundle,
`true` puts it at the destination. Every thick position stays at its packed site. -/
def placement (layout : Bool) (x : Position V H Tag L c) : Site V Tag L :=
  if P.thick x then x.1 else if layout then (P.siteGraph.target (P.assignedBundle x)).1
    else (P.assignedBundle x).1

/-- A `D` map moves with the whole old factor at that position. -/
def roleD (layout : Bool) (m : P.Motif) : Site V Tag L := P.placement layout (P.D m)

@[simp] theorem placement_C_source (m : P.Motif) : P.placement false (P.C m) = P.roleA m := by
  simp [placement, P.not_thick_C, roleA, bundle]

@[simp] theorem placement_C_target (m : P.Motif) : P.placement true (P.C m) = P.roleB m := by
  simp [placement, P.not_thick_C, roleB, bundle]

end PackingData

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/BitSlotIndex.lean
section

/-!
# Binary numbering of wire slots and tags

The shrinking step in Appendix C of *VP and VNP differ over every field*
uses a fixed coordinate block to label a power-of-two set of slots. The
first coordinate is the most significant bit. Encoding and decoding recurse
on the tail, so the same numbering works for both slot and tag blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Read a binary coordinate block in decreasing order of place value. -/
def bitWordFinEquiv : (n : ℕ) → BitWord n ≃ Fin (2 ^ n)
  | 0 => ⟨fun _ ↦ 0, fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _⟩
  | n + 1 =>
    (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ZMod 2)).symm.trans
      (((Equiv.refl (Fin 2)).prodCongr (bitWordFinEquiv n)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)))

/-- Encoding the head and tail as a single ordinary binary integer. -/
theorem bitWordFinEquiv_val (n : ℕ) (w : BitWord (n + 1)) :
    (bitWordFinEquiv (n + 1) w).val =
      (bitWordFinEquiv n (Fin.tail w)).val + 2 ^ n * (w 0).val := rfl

/-- Decoding the most significant coordinate divides by the tail's range. -/
theorem bitWordFinEquiv_symm_head (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    ((bitWordFinEquiv (n + 1)).symm i 0).val = i.val / 2 ^ n := rfl

/-- The remaining coordinates decode the residue modulo the size of the tail. -/
theorem bitWordFinEquiv_symm_tail (n : ℕ) (i : Fin (2 ^ (n + 1))) :
    Fin.tail ((bitWordFinEquiv (n + 1)).symm i) =
      (bitWordFinEquiv n).symm ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := rfl

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/BalancedGrammar.lean
section

/-! # Balanced degree factors of a graded circuit grammar

Section 4.2 uses the ideal generated by states of degree between one third and
two thirds of the output degree. In a binary production above that interval, at
least one child reaches its lower endpoint. This expresses the output as a sum
of multiples of the balanced states. Homogeneous projection retains only the
complementary degree of each multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {R V H : Type*} [CommSemiring R] [Fintype V] [Fintype H] {n : ℕ}

/-- States whose declared degree lies in the balanced interval for `ℓ`. -/
abbrev BalancedIndex (n : ℕ) (H : Type*) (ℓ : ℕ) :=
  {s : Fin n × H // ℓ ≤ 3 * (s.1.val + 1) ∧ 3 * (s.1.val + 1) ≤ 2 * ℓ}

/-- The ideal generated by all balanced states. -/
noncomputable def balancedIdeal (G : ParseGrammar R V H n) (ℓ : ℕ) : Ideal (MvPolynomial V R) :=
  Ideal.span (Set.range (fun s : BalancedIndex n H ℓ => G.eval s.val.1 s.val.2))

/-- A state at or above the lower endpoint of the interval belongs to the balanced ideal. -/
theorem eval_mem_balancedIdeal (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (hdeg : ℓ ≤ 3 * (d.val + 1)) : G.eval d h ∈ G.balancedIdeal ℓ := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases upper : 3 * (d.val + 1) ≤ 2 * ℓ
    · exact Ideal.subset_span ⟨⟨(d, h), hdeg, upper⟩, rfl⟩
    · rw [G.eval_binary (by omega) h]
      refine (G.balancedIdeal ℓ).sum_mem (fun b _ => (G.balancedIdeal ℓ).sum_mem
        (fun i _ => (G.balancedIdeal ℓ).sum_mem (fun j _ => ?_)))
      have sumDeg := split_degrees d b
      by_cases left : ℓ ≤ 3 * ((leftDegree d b).val + 1)
      · exact (G.balancedIdeal ℓ).mul_mem_right _
          ((G.balancedIdeal ℓ).mul_mem_left _ (ih _ (leftDegree_lt d b) i left))
      · exact (G.balancedIdeal ℓ).mul_mem_left _ (ih _ (rightDegree_lt d b) j (by omega))

/-- Explicit linear combination indexed by the balanced states, with polynomial coefficients. -/
theorem exists_balanced_expansion (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (hdeg : ℓ ≤ 3 * (d.val + 1)) :
    ∃ m : BalancedIndex n H ℓ → MvPolynomial V R,
      G.eval d h = ∑ b, m b * G.eval b.val.1 b.val.2 := by
  obtain ⟨m, hm⟩ := Ideal.mem_span_range_iff_exists_fun.mp (G.eval_mem_balancedIdeal ℓ hℓ d h hdeg)
  exact ⟨m, hm.symm⟩

omit [Fintype V] in
private theorem component_mul_homogeneous {p q : MvPolynomial V R} {j t : ℕ}
    (hq : q.IsHomogeneous j) (hjt : j ≤ t) :
    homogeneousComponent t (p * q) = homogeneousComponent (t - j) p * q := by
  classical
  rw [homogeneousComponent_mul, Finset.sum_eq_single (t - j, j)]
  · rw [homogeneousComponent_eq_self hq]
  · rintro ⟨a, b⟩ hab hneq
    have hs : a + b = t := Finset.mem_antidiagonal.mp hab
    have hb : b ≠ j := by rintro rfl; apply hneq; congr 1; omega
    simp [homogeneousComponent_of_mem hq, hb]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (by simpa using Nat.sub_add_cancel hjt))).elim

/-- Above the balanced interval, each multiplier may be taken homogeneous of
exactly the complementary degree. -/
theorem exists_homogeneous_balanced_expansion (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (high : 2 * ℓ < 3 * (d.val + 1)) :
    ∃ m : BalancedIndex n H ℓ → MvPolynomial V R,
      (∀ b, (m b).IsHomogeneous (d.val + 1 - (b.val.1.val + 1))) ∧
      G.eval d h = ∑ b, m b * G.eval b.val.1 b.val.2 := by
  obtain ⟨m, hm⟩ := G.exists_balanced_expansion ℓ hℓ d h (by omega)
  refine ⟨fun b => homogeneousComponent (d.val + 1 - (b.val.1.val + 1)) (m b),
    fun _ => homogeneousComponent_isHomogeneous _ _, ?_⟩
  calc
    G.eval d h = homogeneousComponent (d.val + 1) (G.eval d h) :=
      (homogeneousComponent_eq_self (G.eval_isHomogeneous d h)).symm
    _ = ∑ b, homogeneousComponent (d.val + 1) (m b * G.eval b.val.1 b.val.2) := by
      rw [hm, map_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => component_mul_homogeneous (G.eval_isHomogeneous ..) ?_
      have := b.property.2
      omega

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/BalancedCircuit.lean
section

/-!
# Balanced rank decompositions of exact circuits

In Theorem 4.2 of *VP and VNP differ over every field*, a monomial selects one variable
at each of the `ℓ` parties. Its circuit may use arbitrary intermediate monomials. Taking
the queried coefficients of a balanced product expansion yields one matrix on each party
cut. The sum of these matrices recovers the coefficient tensor, and the number of graded
circuit states bounds every matrix rank.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Field k] {s : ℕ}

/-- An assignment to the selected parties, viewed as an exponent of the whole polynomial. -/
noncomputable def cutExponent (S : Finset I) (a : S → J) : (I × J) →₀ ℕ :=
  ∑ i : S, Finsupp.single (i.val, a i) 1

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem cutExponent_restrict (S : Finset I) (a : I → J) :
    cutExponent S (fun i ↦ a i.val) = partyExponent S a := by
  simpa only [cutExponent, partyExponent, ← Finset.attach_eq_univ] using
    (Finset.sum_attach S fun i ↦ Finsupp.single (i, a i) (1 : ℕ))

/-- Matrix of one cut, including the factorization through a finite state index. -/
structure CutFactors (S : Finset I) (B : Type*) (J k : Type*) where
  /-- Left factor of the cut matrix, with one row per assignment of labels in `J` to the
  parties of `S` and one column per state in `B`. -/
  left : Matrix (S → J) B k
  /-- Right factor of the cut matrix, with one row per state in `B` and one column per
  assignment of labels in `J` to the complementary parties. -/
  right : Matrix B (↥(Sᶜ : Finset I) → J) k

/-- Matrix on assignments to the two sides of the cut, obtained by multiplying the factors and
summing over the shared state index `B`. -/
noncomputable def CutFactors.matrix {S : Finset I} {B : Type*} [Fintype B]
    (F : CutFactors S B J k) : Matrix (S → J) (↥(Sᶜ : Finset I) → J) k :=
  F.left * F.right

theorem CutFactors.rank_le {S : Finset I} {B : Type*} [Fintype B]
    (F : CutFactors S B J k) : F.matrix.rank ≤ Fintype.card B :=
  (Matrix.rank_mul_le_left F.left F.right).trans F.left.rank_le_card_width

/-- The finite index of all balanced states, for a circuit on party-indexed variables. -/
abbrev Circuit.BalancedStates (I J : Type*) [Fintype I] (s : ℕ) :=
  BalancedIndex (Fintype.card I) (Circuit.GrammarSlots (I × J) s) (Fintype.card I)

theorem Circuit.card_balancedStates_le (I J : Type*) [Fintype I] [Fintype J] (s : ℕ) :
    Fintype.card (Circuit.BalancedStates I J s) ≤
      Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) := by
  classical
  simpa only [Fintype.card_prod, Fintype.card_fin, Circuit.card_grammarSlots] using
    (Fintype.card_subtype_le
      (fun u : Fin (Fintype.card I) × Circuit.GrammarSlots (I × J) s ↦
        Fintype.card I ≤ 3 * (u.1.val + 1) ∧ 3 * (u.1.val + 1) ≤ 2 * Fintype.card I))

/-- Every coefficient selecting one variable per party is the sum of factored
cut matrices. An unbalanced cut contributes the zero matrix, and each factorization
uses only the balanced graded states of the given circuit. -/
theorem Circuit.exists_balanced_cutFactors (c : Circuit k (I × J) s)
    (hI : 3 ≤ Fintype.card I) :
    ∃ F : (S : Finset I) → CutFactors S (Circuit.BalancedStates I J s) J k,
      (∀ a : I → J, c.polynomial.coeff (partyExponent Finset.univ a) =
        ∑ S : Finset I, (F S).matrix (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧
      (∀ S, ¬ (Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I) →
        (F S).matrix = 0) := by
  classical
  let ℓ := Fintype.card I
  let d : Fin ℓ := ⟨ℓ - 1, by dsimp [ℓ]; omega⟩
  have hd : d.val + 1 = ℓ := by dsimp [d, ℓ]; omega
  obtain ⟨G, hG⟩ := c.exists_parseGrammar ℓ
  obtain ⟨m, hm⟩ := G.exists_balanced_expansion ℓ hI d none (by rw [hd]; omega)
  let g (b : Circuit.BalancedStates I J s) := G.eval b.val.1 b.val.2
  let F (S : Finset I) : CutFactors S (Circuit.BalancedStates I J s) J k :=
    ⟨.of fun x b ↦ (g b).coeff (cutExponent S x),
     .of fun b y ↦ (m b).coeff (cutExponent Sᶜ y)⟩
  refine ⟨F, ?_, ?_⟩
  · intro a
    have hc := hG d
    rw [hd] at hc
    have hcoeff : (homogeneousComponent ℓ c.polynomial).coeff (partyExponent Finset.univ a) =
        c.polynomial.coeff (partyExponent Finset.univ a) := by
      simp only [coeff_homogeneousComponent, degree_partyExponent, Finset.card_univ, ℓ, ite_true]
    rw [← hcoeff, ← hc, hm, coeff_sum]
    simp_rw [mul_comm (m _) (G.eval _ _), coeff_mul_partyExponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [F, CutFactors.matrix, Matrix.mul_apply, Matrix.of_apply, cutExponent_restrict, g]
    rfl
  · intro S hS
    ext x y
    change ∑ b, (g b).coeff (cutExponent S x) * (m b).coeff (cutExponent Sᶜ y) = 0
    apply Finset.sum_eq_zero
    intro b _
    have hg := G.eval_isHomogeneous b.val.1 b.val.2
    have hdS : (cutExponent S x).degree = S.card := by
      simp [cutExponent, Finsupp.degree_single]
    have hn : S.card ≠ b.val.1.val + 1 := by
      intro h
      exact hS (h ▸ b.property)
    rw [show (g b).coeff (cutExponent S x) = 0 from
      IsWeightedHomogeneous.coeff_eq_zero hg _ (by
        change Finsupp.weight (fun _ : I × J ↦ (1 : ℕ)) (cutExponent S x) ≠ _
        rwa [← Finsupp.degree_eq_weight_one, hdS]),
      zero_mul]

/-- Grouping by cut gives the balanced flattening-rank estimate of Theorem 4.2. -/
theorem Circuit.exists_balanced_matrices (c : Circuit k (I × J) s) (hI : 3 ≤ Fintype.card I) :
    ∃ M : (S : Finset I) → Matrix (S → J) (↥(Sᶜ : Finset I) → J) k,
      (∀ a : I → J, c.polynomial.coeff (partyExponent Finset.univ a) =
        ∑ S : Finset I, M S (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧
      (∀ S, ¬ (Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I) → M S = 0) ∧
      ∀ S, (M S).rank ≤ Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) := by
  classical
  obtain ⟨F, hcoeff, hbal⟩ := c.exists_balanced_cutFactors hI
  exact ⟨fun S ↦ (F S).matrix, hcoeff, hbal,
    fun S ↦ (F S).rank_le.trans (card_balancedStates_le I J s)⟩

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExactOneFirst.lean
section

/-!
# Selecting the first satisfied literal

Each literal occurrence is indexed by its position. In a satisfied clause, the
first match is unique even when the same literal occurs at several positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

variable {m : ℕ}

/-- A true bit with no earlier true bit. -/
def firstMatch (f : Fin m → Bool) (i : Fin m) : Bool :=
  decide (f i = true ∧ ∀ j < i, f j = false)

theorem firstMatch_iff (f : Fin m → Bool) (i : Fin m) :
    firstMatch f i = true ↔ f i = true ∧ ∀ j < i, f j = false := by
  simp [firstMatch]

theorem firstMatch_unique (f : Fin m → Bool) {i j : Fin m}
    (hi : firstMatch f i = true) (hj : firstMatch f j = true) : i = j := by
  rw [firstMatch_iff] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (by simpa [hi.1] using hj.2 i h)
  · exact h
  · exact False.elim (by simpa [hj.1] using hi.2 j h)

theorem existsUnique_firstMatch (f : Fin m → Bool) (hf : ∃ i, f i = true) :
    ∃! i, firstMatch f i = true := by
  let s := Finset.univ.filter (fun i => f i = true)
  have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using hf
  let i := s.min' hs
  have hi : firstMatch f i = true := by
    rw [firstMatch_iff]
    refine ⟨by simpa [s] using s.min'_mem hs, fun j hj => ?_⟩
    cases h : f j with
    | false => rfl
    | true => exact (not_le_of_gt hj (s.min'_le j (by simp [s, h]))).elim
  exact ⟨i, hi, fun j hj => firstMatch_unique f hj hi⟩

theorem countP_finRange_eq_one (f : Fin m → Bool) :
    (List.finRange m).countP f = 1 ↔ ∃! i, f i = true := by
  have h := (List.nodup_finRange m).card_eq_countP (P := fun i => f i = true)
  simp only [Bool.decide_eq_true] at h
  rw [← h, Finset.card_eq_one_iff_existsUnique]
  simp

end ExactOne

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExactOneSolutions.lean
section

/-!
# The parsimonious conversion from CNF to exact-one constraints

For a satisfying assignment, the selector in each clause marks its first
satisfied literal. This fixes the filler of every implication. Conversely an
assignment meeting the exact-one constraints must use these same selectors
and fillers. Restricting to the input bits therefore gives a bijection.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

private def hit (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    Bool := y (φ[c][i]).1 == (φ[c][i]).2

private theorem satisfies_iff_hits (φ : CNF k) (y : Fin k → Bool) :
    Satisfies φ y ↔ ∀ c : Fin φ.length, ∃ i, hit φ y c i = true := by
  simp only [Satisfies, List.forall_mem_iff_get, List.exists_mem_iff_get, hit, beq_iff_eq]
  rfl

private theorem firstMatch_iff_needed (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i : Fin (φ[c].length)) :
    firstMatch (hit φ y c) i = true ↔ ∀ j ≤ i, needed φ y c i j = true := by
  rw [firstMatch_iff]
  constructor
  · rintro ⟨hi, hprefix⟩ j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simpa [needed, hit] using hi
    · have h := hprefix j hlt
      simpa [needed, hit, hlt.ne] using h
  · intro h
    refine ⟨by simpa [needed, hit] using h i le_rfl, fun j hj => ?_⟩
    simpa [needed, hit, hj.ne] using h j hj.le

/-- The unique extension of a satisfying assignment sets the first-match selectors
and the complementary filler in each active implication. -/
private noncomputable def encode (φ : CNF k) (y : Fin k → Bool) : Fin (width φ) → Bool :=
  fun v => ((index φ).symm v).elim y (Sum.elim
    (fun ⟨c, i⟩ => firstMatch (hit φ y c) i)
    (fun ⟨c, i, j⟩ => if j ≤ i then needed φ y c i j && !(firstMatch (hit φ y c) i) else false))

@[simp] private theorem encode_data (φ : CNF k) (y : Fin k → Bool) (v : Fin k) :
    encode φ y (data φ v) = y v := by simp [encode, data]

@[simp] private theorem original_encode (φ : CNF k) (y : Fin k → Bool) :
    original φ (encode φ y) = y := by funext i; exact encode_data _ _ i

@[simp] private theorem encode_selector (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i : Fin (φ[c].length)) : encode φ y (selector φ c i) = firstMatch (hit φ y c) i := by
  simp [encode, selector]

@[simp] private theorem encode_filler (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i j : Fin (φ[c].length)) :
    encode φ y (filler φ c i j) =
      if j ≤ i then needed φ y c i j && !(firstMatch (hit φ y c) i) else false := by
  simp [encode, filler]

private theorem holds_encode (φ : CNF k) (y : Fin k → Bool) (hy : Satisfies φ y) :
    Holds (augment φ) (encode φ y) := by
  apply (holds_augment_iff φ _).2
  refine ⟨fun c => ?_, fun c i j => ?_⟩
  · simp only [selectedOnce, encode_selector, countP_finRange_eq_one]
    exact existsUnique_firstMatch _ ((satisfies_iff_hits φ y).1 hy c)
  · simp only [original_encode, encode_selector, encode_filler]
    by_cases hji : j ≤ i
    · simp only [hji, ite_true, and_true]
      exact fun hs => (firstMatch_iff_needed φ y c i).1 hs j hji
    · simp [hji]

private theorem selector_is_first (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    x (selector φ c i) = firstMatch (hit φ (original φ x) c) i := by
  obtain ⟨honce, hpairs⟩ := (holds_augment_iff φ x).1 hx
  have hfirst (a : Fin (φ[c].length)) (ha : x (selector φ c a) = true) :
      firstMatch (hit φ (original φ x) c) a = true := by
    apply (firstMatch_iff_needed _ _ _ _).2
    intro j hj
    have hp := hpairs c a j
    simp only [hj, ite_true] at hp
    exact hp.1 ha
  apply Bool.eq_iff_iff.mpr
  refine ⟨hfirst i, fun hi => ?_⟩
  obtain ⟨a, ha, _⟩ := (countP_finRange_eq_one _).1 (honce c)
  exact firstMatch_unique _ (hfirst a ha) hi ▸ ha

private theorem satisfies_original (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) : Satisfies φ (original φ x) := by
  apply (satisfies_iff_hits _ _).2
  intro c
  obtain ⟨i, hi, _⟩ :=
    (countP_finRange_eq_one _).1 (((holds_augment_iff φ x).1 hx).1 c)
  rw [selector_is_first _ _ hx] at hi
  exact ⟨i, ((firstMatch_iff _ _).1 hi).1⟩

private theorem encode_original (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) : encode φ (original φ x) = x := by
  funext v
  obtain ⟨s, rfl⟩ := (index φ).surjective v
  rcases s with v | ⟨c, i⟩ | ⟨c, i, j⟩
  · exact encode_data φ (original φ x) v
  · exact (encode_selector φ (original φ x) c i).trans (selector_is_first φ x hx c i).symm
  · change encode φ (original φ x) (filler φ c i j) = x (filler φ c i j)
    rw [encode_filler, ← selector_is_first φ x hx]
    have hf := ((holds_augment_iff φ x).1 hx).2 c i j
    by_cases hji : j ≤ i
    · simp only [hji, ite_true] at hf ⊢
      exact hf.2.symm
    · simp only [hji, ite_false] at hf ⊢
      exact hf.symm

/-- Each satisfying input has exactly one extension to the exact-one formula. -/
noncomputable def solutionsEquiv (φ : CNF k) :
    {x : Fin (width φ) → Bool // Holds (augment φ) x} ≃
      {y : Fin k → Bool // Satisfies φ y} where
  toFun x := ⟨original φ x.val, satisfies_original _ _ x.property⟩
  invFun y := ⟨encode φ y.val, holds_encode _ _ y.property⟩
  left_inv x := Subtype.ext (encode_original _ _ x.property)
  right_inv y := Subtype.ext (original_encode φ y.val)

@[simp] theorem solutionsEquiv_apply (φ : CNF k) (x) :
    (solutionsEquiv φ x).val = original φ x.val := rfl

end ExactOne

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExactOneWeights.lean
section

/-!
# Weighted exact-one reduction

The original variables retain their weights. Every selector and filler has
weight one, so the unique extension of an assignment preserves its contribution
over any commutative semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R : Type*}

/-- Weighted generating function of assignments meeting each clause exactly once. -/
noncomputable def weightedExactOne [CommSemiring R] (φ : CNF k) (w : Fin k → R) : R :=
  ∑ x, if Holds φ x then ∏ i, if x i then w i else 1 else 0

/-- A selector or filler receives the supplied neutral label. -/
private noncomputable def extendLabels {A : Type*} (φ : CNF k) (w : Fin k → A) (neutral : A)
    (i : Fin (width φ)) : A :=
  ((index φ).symm i).elim w (fun _ => neutral)

/-- Extend the weights to all Boolean variables of the exact-one instance. -/
noncomputable def augmentWeight [One R] (φ : CNF k) (w : Fin k → R) : Fin (width φ) → R :=
  extendLabels φ w 1

/-- The extension also preserves variable-or-constant projection labels. -/
noncomputable def augmentProjection {τ : Type*} [One R] (φ : CNF k)
    (w : Projection R (Fin k) τ) : Projection R (Fin (width φ)) τ :=
  extendLabels φ w (.inr 1)

theorem augmentProjection_eval {τ : Type*} [CommSemiring R] (φ : CNF k)
    (w : Projection R (Fin k) τ) (i : Fin (width φ)) :
    (augmentProjection φ w i).elim X C = augmentWeight φ (fun j => (w j).elim X C) i := by
  obtain ⟨s, rfl⟩ := (index φ).surjective i
  cases s <;> simp [augmentProjection, augmentWeight, extendLabels]

private theorem product_augmentWeight [CommSemiring R] (φ : CNF k)
    (w : Fin k → R) (x : Fin (width φ) → Bool) :
    (∏ i, if x i then augmentWeight φ w i else 1) =
      ∏ j, if original φ x j then w j else 1 := by
  rw [← (index φ).prod_comp (fun i => if x i then augmentWeight φ w i else 1),
    Fintype.prod_sum_type]
  simp [augmentWeight, extendLabels, original, data]
  rfl

theorem weightedExactOne_eq_sum [CommSemiring R] (φ : CNF k) (w : Fin k → R) :
    weightedExactOne φ w =
      ∑ x : {x : Fin k → Bool // Holds φ x}, ∏ i, if x.val i then w i else 1 := by
  rw [weightedExactOne, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The exact-one reduction preserves the entire generating polynomial. -/
theorem weightedExactOne_augment [CommSemiring R] (φ : CNF k) (w : Fin k → R) :
    weightedExactOne (augment φ) (augmentWeight φ w) = weightedCNF φ w := by
  have hcnf : weightedCNF φ w =
      ∑ y : {y : Fin k → Bool // Satisfies φ y}, ∏ j, if y.val j then w j else 1 := by
    rw [weightedCNF, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [weightedExactOne_eq_sum, hcnf]
  rw [← (solutionsEquiv φ).sum_comp (fun y => ∏ j, if y.val j then w j else 1)]
  exact Finset.sum_congr rfl fun x _ => product_augmentWeight φ w x.val

end ExactOne

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExactOnePadding.lean
section

/-!
# A dummy variable for exact-one instances

The Hamiltonian graph needs at least one variable track. Adding a final variable
and a singleton negative clause gives each old assignment a unique extension
with the same weight, including when the original instance has no variables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R τ : Type*}

/-- Embed the old variables as the initial coordinates and force the final one to false. -/
def pad (φ : CNF k) : CNF (k + 1) :=
  [(Fin.last k, false)] :: φ.map (List.map fun l => (l.1.castSucc, l.2))

/-- The forced coordinate carries the unit label. -/
def padProjection [One R] (w : Projection R (Fin k) τ) : Projection R (Fin (k + 1)) τ :=
  Fin.snoc (α := fun _ => τ ⊕ R) w (.inr 1)

@[simp] theorem length_pad (φ : CNF k) : (pad φ).length = φ.length + 1 := by simp [pad]

@[simp] theorem literalCount_pad (φ : CNF k) : literalCount (pad φ) = literalCount φ + 1 := by
  simp [pad, literalCount, List.map_map, Function.comp_def, Nat.add_comm]

/-- The old coordinates retain all the old constraints. -/
theorem holds_pad_iff (φ : CNF k) (x : Fin (k + 1) → Bool) :
    Holds (pad φ) x ↔ x (Fin.last k) = false ∧ Holds φ (fun i => x i.castSucc) := by
  cases hx : x (Fin.last k) <;>
    simp [Holds, pad, List.countP_map, Function.comp_def, hx]

/-- The added variable has weight one in every satisfying product because it is forced false. -/
theorem weightedExactOne_pad [CommSemiring R] (φ : CNF k) (w : Fin (k + 1) → R) :
    weightedExactOne (pad φ) w = weightedExactOne φ (fun i => w i.castSucc) := by
  let e := Fin.snocEquiv (n := k) (fun _ => Bool)
  unfold weightedExactOne
  rw [← e.sum_comp (fun x => if Holds (pad φ) x then ∏ i, if x i then w i else 1 else 0),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [holds_pad_iff, e, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc,
    Bool.true_eq_false, false_and, ite_false, Finset.sum_const_zero, zero_add, true_and]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Holds φ x
  · simp [hx, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
  · simp [hx]

/-- Variable-or-constant labels of the original exact-one polynomial lift to the padded graph. -/
theorem weightedExactOne_padProjection [CommSemiring R] (φ : CNF k) (w : Projection R (Fin k) τ) :
    weightedExactOne (pad φ) (fun i => (padProjection w i).elim X C) =
      weightedExactOne φ (fun i => (w i).elim X C) := by
  simp [weightedExactOne_pad, padProjection]

end ExactOne

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExactOneSize.lean
section

/-!
# Size of the exact-one verifier

A clause with `m` occurrences has `m` selector bits and `m²` filler bits.
The selector clause has `m` literals, and each of its `m²` pair clauses has at
most three literals. Summing over the original clauses gives quadratic bounds
in the total number of literal occurrences, even in the presence of empty clauses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

/-- Sum of the clause lengths in their indexed presentation. -/
theorem sum_lengths (φ : CNF k) : (∑ c : Fin φ.length, φ[c].length) = literalCount φ := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map φ List.length)

private theorem sum_squares_le (φ : CNF k) :
    (∑ c : Fin φ.length, φ[c].length ^ 2) ≤ literalCount φ ^ 2 := by
  calc
    _ ≤ ∑ c : Fin φ.length, φ[c].length * literalCount φ := by
      apply Finset.sum_le_sum
      intro c hc
      rw [pow_two, ← sum_lengths]
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun i _ => Nat.zero_le (φ[i].length)) hc)
    _ = _ := by rw [← Finset.sum_mul, sum_lengths, pow_two]

/-- The selectors and fillers use at most `L + L²` new variables. -/
theorem width_le (φ : CNF k) : width φ ≤ k + literalCount φ + literalCount φ ^ 2 := by
  simp only [width, Slot, Occ, PairOcc, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_prod, ← pow_two, sum_lengths, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (sum_squares_le φ) _) _

private theorem rows_length (φ : CNF k) (c : Fin φ.length) :
    (rows φ c).length = 1 + φ[c].length ^ 2 := by
  simp [rows, List.length_flatMap, pow_two, Nat.add_comm]

/-- One selector clause is retained per original clause, including empty ones. -/
theorem length_augment_le (φ : CNF k) : (augment φ).length ≤ φ.length + literalCount φ ^ 2 := by
  rw [augment, List.length_flatMap, ← Fin.sum_univ_def]
  simp only [rows_length, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.add_le_add_left (sum_squares_le φ) _

private theorem literalCount_flatMap {A : Type*} (xs : List A) (f : A → CNF k) :
    literalCount (xs.flatMap f) = (xs.map fun a => literalCount (f a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [literalCount] using ih

private theorem pairClause_length_le (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    (pairClause φ c i j).length ≤ 3 := by
  by_cases h : j ≤ i <;> simp [pairClause, h]

private theorem literalCount_rows_le (φ : CNF k) (c : Fin φ.length) :
    literalCount (rows φ c) ≤ φ[c].length + 3 * φ[c].length ^ 2 := by
  change (selectorClause φ c).length + literalCount _ ≤ _
  simp only [selectorClause, List.length_map, List.length_finRange, literalCount_flatMap,
    ← Fin.sum_univ_def]
  apply Nat.add_le_add_left
  have h (i : Fin (φ[c].length)) : literalCount ((List.finRange _).map (pairClause φ c i)) ≤
      φ[c].length * 3 := by
    simp only [literalCount, List.map_map, ← Fin.sum_univ_def]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => pairClause_length_le φ c i j)
  simpa [pow_two, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- A bound depending only on literal occurrences, even with arbitrarily many empty clauses. -/
theorem literalCount_augment_le (φ : CNF k) :
    literalCount (augment φ) ≤ literalCount φ + 3 * literalCount φ ^ 2 := by
  rw [augment, literalCount_flatMap, ← Fin.sum_univ_def]
  calc
    _ ≤ ∑ c : Fin φ.length, (φ[c].length + 3 * φ[c].length ^ 2) :=
      Finset.sum_le_sum (fun c _ => literalCount_rows_le φ c)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, sum_lengths, ← Finset.mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_squares_le φ)) _

/-- Polynomially bounded families of CNF verifiers retain polynomial width and literal count. -/
theorem polynomial_bounds {k : ℕ → ℕ} (φ : ∀ n, CNF (k n))
    (hk : PolynomiallyBounded k) (hL : PolynomiallyBounded fun n => literalCount (φ n)) :
    PolynomiallyBounded (fun n => width (φ n)) ∧
      PolynomiallyBounded (fun n => literalCount (augment (φ n))) :=
  ⟨((hk.add hL).add (hL.pow 2)).of_le (fun n => width_le (φ n)),
    (hL.add ((PolynomiallyBounded.const 3).mul (hL.pow 2))).of_le
      (fun n => literalCount_augment_le (φ n))⟩

end ExactOne

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/ExactOneOccurrences.lean
section

/-!
# Flattening exact-one literal occurrences for the graph reductions

The graph for Hamiltonian cycles and the graph for cycle covers have one indexed
occurrence per literal position. Each occurrence retains its variable, clause,
and polarity. Multiple occurrences of the same literal stay distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

theorem card_occ (φ : CNF k) : Fintype.card (Occ φ) = literalCount φ := by
  simp only [Occ, Fintype.card_sigma, Fintype.card_fin, sum_lengths]

/-- The graph may number occurrences by any bijection. -/
noncomputable def occurrenceIndex (φ : CNF k) : Fin (literalCount φ) ≃ Occ φ :=
  (Fintype.equivFinOfCardEq (card_occ φ)).symm

/-- The variable, clause and satisfying bit of occurrence `j`. -/
noncomputable def occurrences (φ : CNF k) (j : Fin (literalCount φ)) :
    Fin k × Fin φ.length × Bool :=
  let z := occurrenceIndex φ j
  let lit := φ[z.1][z.2]
  (lit.1, z.1, lit.2)

private theorem countP_eq_one_iff_position {A : Type*} (c : List A) (f : A → Bool) :
    c.countP f = 1 ↔ ∃! j : Fin c.length, f c[j] = true := by
  have hc : (List.finRange c.length).map (fun i : Fin c.length => c[i]) = c := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have h := countP_finRange_eq_one (fun i : Fin c.length => f c[i])
  have eqCount := congrArg (List.countP f) hc
  rw [List.countP_map] at eqCount
  rw [← eqCount]
  exact h

private theorem existsUnique_occ_iff (φ : CNF k) (x : Fin k → Bool) (a : Fin φ.length) :
    (∃! z : Occ φ, z.1 = a ∧ x (φ[z.1][z.2]).1 = (φ[z.1][z.2]).2) ↔
      ∃! i : Fin φ[a].length, x (φ[a][i]).1 = (φ[a][i]).2 := by
  constructor
  · rintro ⟨⟨c, i⟩, ⟨rfl, hi⟩, hu⟩
    refine ⟨i, hi, fun j hj => ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hu ⟨c, j⟩ ⟨rfl, hj⟩)).2
  · rintro ⟨i, hi, hu⟩
    refine ⟨⟨a, i⟩, ⟨rfl, hi⟩, ?_⟩
    rintro ⟨c, j⟩ ⟨rfl, hj⟩
    exact congrArg (Sigma.mk c) (hu j hj)

/-- Exact-one satisfaction is equivalent to one true numbered occurrence in each clause. -/
theorem holds_iff_unique_occurrence (φ : CNF k) (x : Fin k → Bool) :
    Holds φ x ↔ ∀ a : Fin φ.length, ∃! j : Fin (literalCount φ),
      (occurrences φ j).2.1 = a ∧ x (occurrences φ j).1 = (occurrences φ j).2.2 := by
  simp only [Holds, List.forall_mem_iff_get]
  apply forall_congr'
  intro a
  rw [countP_eq_one_iff_position]
  simp only [beq_iff_eq]
  exact (existsUnique_occ_iff φ x a).symm.trans
    (occurrenceIndex φ).existsUnique_congr_right.symm

/-- Any family member containing an empty clause has zero satisfying assignments. -/
theorem not_holds_of_nil_mem {φ : CNF k} (h : [] ∈ φ) (x : Fin k → Bool) : ¬ Holds φ x := by
  intro hx
  simpa using hx [] h

/-- Without empty clauses the graph's number of clause vertices is at most the literal count. -/
theorem length_le_literalCount_of_nil_notMem {φ : CNF k} (h : [] ∉ φ) :
    φ.length ≤ literalCount φ := by
  rw [← sum_lengths]
  have hpos (c : Fin φ.length) : 1 ≤ φ[c].length := by
    have hc : φ[c] ≠ [] := fun he => h (he ▸ List.getElem_mem _)
    exact List.length_pos_iff.mpr hc
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpos c)

end ExactOne

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/CNFNormalization.lean
section

/-!
# Bounding the number of clauses by the number of literals

A single empty clause rejects every assignment. Replacing an inconsistent
formula containing an empty clause by that clause alone controls its clause
count even when the input length bound counts only literal occurrences.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

variable {k : ℕ}

/-- Keep a single empty clause when the input contains one. -/
def normalizeClauses (φ : CNF k) : CNF k :=
  if [] ∈ φ then [[]] else φ

@[simp] theorem satisfies_normalizeClauses (φ : CNF k) (x : Fin k → Bool) :
    Satisfies (normalizeClauses φ) x ↔ Satisfies φ x := by
  by_cases h : [] ∈ φ
  · have hfalse : ¬ Satisfies φ x := fun hs => by simpa using hs [] h
    rw [iff_false_intro hfalse, normalizeClauses, ite_eq_left h]
    simp [Satisfies]
  · simp [normalizeClauses, h]

@[simp] theorem weightedCNF_normalizeClauses {R : Type*} [CommSemiring R] (φ : CNF k)
    (w : Fin k → R) : weightedCNF (normalizeClauses φ) w = weightedCNF φ w := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Satisfies φ x
  · rw [ite_eq_left ((satisfies_normalizeClauses φ x).mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx ((satisfies_normalizeClauses φ x).mp h)), ite_eq_right hx]

theorem literalCount_normalizeClauses_le (φ : CNF k) :
    literalCount (normalizeClauses φ) ≤ literalCount φ := by
  by_cases h : [] ∈ φ <;> simp [normalizeClauses, h, literalCount]

theorem length_normalizeClauses_le (φ : CNF k) :
    (normalizeClauses φ).length ≤ literalCount φ + 1 := by
  by_cases h : [] ∈ φ
  · simp [normalizeClauses, h]
  · simpa [normalizeClauses, h] using (ExactOne.length_le_literalCount_of_nil_notMem h).trans (Nat.le_succ _)

/-- For a family bounded in literal occurrences, both normalized size measures
are polynomially bounded. -/
theorem normalizeClauses_polynomial_bounds {k : ℕ → ℕ} (φ : ∀ n, CNF (k n))
    (h : PolynomiallyBounded fun n => literalCount (φ n)) :
    PolynomiallyBounded (fun n => literalCount (normalizeClauses (φ n))) ∧
      PolynomiallyBounded (fun n => (normalizeClauses (φ n)).length) :=
  ⟨h.of_le (fun n => literalCount_normalizeClauses_le (φ n)),
    (h.add (.const 1)).of_le (fun n => length_normalizeClauses_le (φ n))⟩

end HardnessCNF

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/PermanentClauseChoices.lean
section

/-!
# Clause choices in the cycle-cover reduction

In an exact-one assignment each clause has a unique chosen occurrence. Conversely,
matching all chosen occurrences against the active arcs of the variable rings forces
that assignment to satisfy the exact-one conditions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open HardnessCNF ExactOne

variable {k m c : ℕ}

/-- Each clause chooses an occurrence which belongs to it. -/
def ownerOK (occ : Fin m → Fin k × Fin c × Bool) (y : Fin c → Fin m) : Prop :=
  ∀ a, (occ (y a)).2.1 = a

/-- The occurrence numbered `j` is the choice of its clause. -/
def selected (occ : Fin m → Fin k × Fin c × Bool) (y : Fin c → Fin m) (j : Fin m) : Prop :=
  y (occ j).2.1 = j

private def compatible (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool) (y : Fin c → Fin m) : Prop :=
  ownerOK occ y ∧ ∀ j, selected occ y j ↔ x (occ j).1 = (occ j).2.2

private theorem unique_in_clause (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool) (y : Fin c → Fin m) (hy : compatible occ x y) (a : Fin c) :
    ∃! j, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2 := by
  refine ⟨y a, ⟨hy.1 a, (hy.2 _).mp ?_⟩, ?_⟩
  · exact congrArg y (hy.1 a)
  · rintro j ⟨hj, h⟩
    have hs := (hy.2 j).mpr h
    simpa [selected, hj] using hs.symm

private theorem unique_selection (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool)
    (h : ∀ a, ∃! j, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2) :
    ∃! y, compatible occ x y := by
  classical
  choose y hy hu using h
  have hcomp : compatible occ x y := by
    refine ⟨fun a => (hy a).1, fun j => ?_⟩
    constructor
    · intro hj
      have ha := (hy (occ j).2.1).2
      rwa [hj] at ha
    · intro hj
      exact (hu (occ j).2.1 j ⟨rfl, hj⟩).symm
  refine ⟨y, hcomp, ?_⟩
  intro z hz
  funext a
  apply hu a (z a)
  exact ⟨hz.1 a, (hz.2 _).mp (congrArg z (hz.1 a))⟩

open scoped Classical in
/-- The clause selector contributes precisely one copy of a compatible weight. -/
theorem sum_clause_choices {R : Type*} [CommSemiring R]
    (φ : CNF k) (x : Fin k → Bool) (weight : R) :
    (∑ y : Fin φ.length → Fin (literalCount φ),
      if (∀ a, (occurrences φ (y a)).2.1 = a) ∧
          (∀ j, y (occurrences φ j).2.1 = j ↔ x (occurrences φ j).1 = (occurrences φ j).2.2)
      then weight else 0) = if Holds φ x then weight else 0 := by
  classical
  trans (∑ y, if compatible (occurrences φ) x y then weight else 0)
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : compatible (occurrences φ) x y <;>
      simp only [compatible, ownerOK, selected] at hy ⊢ <;> simp [hy]
  by_cases h : Holds φ x
  · obtain ⟨y, hy, hu⟩ := unique_selection (occurrences φ) x ((holds_iff_unique_occurrence φ x).mp h)
    have eq_choice (z : Fin φ.length → Fin (literalCount φ)) :
        compatible (occurrences φ) x z ↔ z = y := ⟨hu z, fun hz => hz ▸ hy⟩
    simp [eq_choice, h]
  · have no_choice (y : Fin φ.length → Fin (literalCount φ)) :
        ¬ compatible (occurrences φ) x y := fun hy =>
      h ((holds_iff_unique_occurrence φ x).mpr (unique_in_clause _ _ y hy))
    simp [no_choice, h]

end PermanentReduction

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HamiltonianGadget.lean
section

/-!
# Directed Hamiltonian-cycle graph for exact-one clauses

Each variable has a track with endpoints, one pair of ports per occurrence slot, and a
buffer between successive pairs. At the slot belonging to a literal, the directed
crossing for the literal's true value passes through its clause vertex. The opposite
crossing uses the edge between the ports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

/-- The Hamiltonian reduction has a track for each variable, ports for literal occurrences,
separators between tracks, and one vertex per clause. -/
inductive Vertex (k h c : ℕ) where
  | sep (i : Fin k)
  | endpoint (i : Fin k) (side : Bool)
  | buffer (i : Fin k) (j : Fin (h + 1))
  | port (i : Fin k) (j : Fin h) (side : Bool)
  | clause (a : Fin c)
  deriving DecidableEq, Fintype

variable {k h c : ℕ}

/-- Left neighbor of a buffer in the linear order on its track. -/
def prevPort (i : Fin k) (j : Fin (h + 1)) : Vertex k h c :=
  Fin.cases (.endpoint i false) (fun s => .port i s true) j

/-- Right neighbor of a buffer in the linear order on its track. -/
def nextPort (i : Fin k) (j : Fin (h + 1)) : Vertex k h c :=
  Fin.lastCases (.endpoint i true) (fun s => .port i s false) j

/-- Each port has exactly one adjacent buffer along its track. -/
def portBuffer (i : Fin k) (j : Fin h) (b : Bool) : Vertex k h c :=
  .buffer i (if b then j.succ else j.castSucc)

@[simp] theorem prevPort_zero (i : Fin k) : prevPort (h := h) (c := c) i 0 = .endpoint i false := rfl

@[simp] theorem prevPort_succ (i : Fin k) (j : Fin h) :
    prevPort (c := c) i j.succ = .port i j true := by simp [prevPort]

@[simp] theorem nextPort_last (i : Fin k) :
    nextPort (c := c) i (Fin.last h) = .endpoint i true := by simp [nextPort]

@[simp] theorem nextPort_castSucc (i : Fin k) (j : Fin h) :
    nextPort (c := c) i j.castSucc = .port i j false := by simp [nextPort]

/-- Allowed directed edges. The occurrence data give the variable, clause and
satisfying variable value of each slot. -/
inductive Allowed (occ : Fin h → Fin k × Fin c × Bool) : Vertex k h c → Vertex k h c → Prop
  | bufferPrev (i : Fin k) (j : Fin (h + 1)) : Allowed occ (.buffer i j) (prevPort i j)
  | prevBuffer (i : Fin k) (j : Fin (h + 1)) : Allowed occ (prevPort i j) (.buffer i j)
  | bufferNext (i : Fin k) (j : Fin (h + 1)) : Allowed occ (.buffer i j) (nextPort i j)
  | nextBuffer (i : Fin k) (j : Fin (h + 1)) : Allowed occ (nextPort i j) (.buffer i j)
  | enterTrack (i : Fin k) (b : Bool) : Allowed occ (.sep i) (.endpoint i b)
  | exitTrack (i : Fin k) (b : Bool) : Allowed occ (.endpoint i b) (.sep (finRotate k i))
  | cross (i : Fin k) (j : Fin h) (b : Bool) (inactive : (occ j).1 ≠ i ∨ (occ j).2.2 = b) :
      Allowed occ (.port i j b) (.port i j (!b))
  | enterClause (j : Fin h) : Allowed occ (.port (occ j).1 j (!(occ j).2.2)) (.clause (occ j).2.1)
  | exitClause (j : Fin h) : Allowed occ (.clause (occ j).2.1) (.port (occ j).1 j (occ j).2.2)

/-- The graph uses polynomially many vertices, including for empty occurrence lists. -/
theorem card_vertex (k h c : ℕ) : Fintype.card (Vertex k h c) = k * (3 * h + 4) + c := by
  rw [← Fintype.card_congr (proxy_equiv% (Vertex k h c))]
  simp
  ring


variable {occ : Fin h → Fin k × Fin c × Bool}
variable {i : Fin k} {j : Fin (h + 1)} {a : Fin c} {v : Vertex k h c}

private def isPortOrEndpoint : Vertex k h c → Bool
  | .port .. | .endpoint .. => true
  | _ => false

private theorem prevPort_kind (i : Fin k) (j : Fin (h + 1)) :
    isPortOrEndpoint (prevPort (c := c) i j) = true := by
  cases j using Fin.cases <;> simp [isPortOrEndpoint]

private theorem nextPort_kind (i : Fin k) (j : Fin (h + 1)) :
    isPortOrEndpoint (nextPort (c := c) i j) = true := by
  cases j using Fin.lastCases <;> simp [isPortOrEndpoint]

private theorem ne_prevPort_of_kind_false (u : Vertex k h c) (i : Fin k)
    (j : Fin (h + 1)) (hu : isPortOrEndpoint u = false) : u ≠ prevPort i j := by
  intro e
  have he := congrArg isPortOrEndpoint e
  simp only [hu, prevPort_kind] at he
  contradiction

private theorem ne_nextPort_of_kind_false (u : Vertex k h c) (i : Fin k)
    (j : Fin (h + 1)) (hu : isPortOrEndpoint u = false) : u ≠ nextPort i j := by
  intro e
  have he := congrArg isPortOrEndpoint e
  simp only [hu, nextPort_kind] at he
  contradiction

theorem allowed_from_buffer_iff :
    Allowed occ (.buffer i j) v ↔ v = prevPort i j ∨ v = nextPort i j := by
  constructor
  · intro e
    generalize hv : Vertex.buffer i j = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro (rfl | rfl)
    · exact .bufferPrev i j
    · exact .bufferNext i j

theorem allowed_to_buffer_iff :
    Allowed occ v (.buffer i j) ↔ v = prevPort i j ∨ v = nextPort i j := by
  constructor
  · intro e
    generalize hv : Vertex.buffer i j = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro (rfl | rfl)
    · exact .prevBuffer i j
    · exact .nextBuffer i j

theorem allowed_from_sep_iff :
    Allowed occ (.sep i) v ↔ ∃ b, v = .endpoint i b := by
  constructor
  · intro e
    generalize hv : Vertex.sep i = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨b, rfl⟩
    exact .enterTrack i b

theorem allowed_to_sep_iff :
    Allowed occ v (.sep i) ↔ ∃ b, v = .endpoint ((finRotate k).symm i) b := by
  constructor
  · intro e
    generalize hv : Vertex.sep i = u at e
    cases e <;> (try simp_all [-finRotate_apply, -finRotate_symm_apply]) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨b, rfl⟩
    simpa only [Equiv.apply_symm_apply] using Allowed.exitTrack (occ := occ) ((finRotate k).symm i) b

theorem allowed_from_clause_iff :
    Allowed occ (.clause a) v ↔ ∃ j, (occ j).2.1 = a ∧ v = .port (occ j).1 j (occ j).2.2 := by
  constructor
  · intro e
    generalize hv : Vertex.clause a = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨j, rfl, rfl⟩
    exact .exitClause j

theorem allowed_to_clause_iff :
    Allowed occ v (.clause a) ↔ ∃ j, (occ j).2.1 = a ∧ v = .port (occ j).1 j (!(occ j).2.2) := by
  constructor
  · intro e
    generalize hv : Vertex.clause a = u at e
    cases e <;> (try simp_all) <;>
      first | exact (ne_prevPort_of_kind_false _ _ _ rfl hv).elim
            | exact (ne_nextPort_of_kind_false _ _ _ rfl hv).elim
  · rintro ⟨j, rfl, rfl⟩
    exact .enterClause j

end HCGadget

end VPVNP
end Computability
end OAI

end

-- OAI/Computability/VPVNP/HCForward.lean
section

/-!
# Directed traversal determined by an exact-one assignment

The bit of each variable orients its entire track. At a satisfied occurrence
the traversal visits the clause vertex, then continues at the other port of
the same slot. The unique satisfied occurrence determines the outgoing arc
from each clause.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open Equiv

variable {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool) (x : Fin k → Bool)

/-- Occurrences are distinct slots, including repeated literals within a clause. -/
def Exact : Prop :=
  ∀ a : Fin c, ∃! j : Fin h, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2

variable (hx : Exact occ x)

/-- The unique satisfied occurrence at the clause. -/
noncomputable def chosen (a : Fin c) : Fin h := (hx a).exists.choose

theorem chosen_spec (a : Fin c) :
    (occ (chosen occ x hx a)).2.1 = a ∧
      x (occ (chosen occ x hx a)).1 = (occ (chosen occ x hx a)).2.2 :=
  (hx a).exists.choose_spec

theorem chosen_eq {a : Fin c} {j : Fin h}
    (hj : (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2) : chosen occ x hx a = j :=
  (hx a).unique (chosen_spec occ x hx a) hj

/-- The next vertex along the cycle specified by the assignment. -/
noncomputable def nextVertex : Vertex k h c → Vertex k h c
  | .sep i => .endpoint i (!x i)
  | .endpoint i b => if b = x i then .sep (finRotate k i)
      else .buffer i (if b then Fin.last h else 0)
  | .buffer i j => if x i then nextPort i j else prevPort i j
  | .port i j b => if b = x i then portBuffer i j b
      else if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1
      else .port i j (x i)
  | .clause a =>
    let j := chosen occ x hx a
    .port (occ j).1 j (occ j).2.2

theorem nextVertex_prevPort {i : Fin k} (hi : x i = true) (j : Fin (h + 1)) :
    nextVertex occ x hx (prevPort i j) = .buffer i j := by
  cases j using Fin.cases <;> simp [nextVertex, hi, portBuffer]

theorem nextVertex_nextPort {i : Fin k} (hi : x i = false) (j : Fin (h + 1)) :
    nextVertex occ x hx (nextPort i j) = .buffer i j := by
  cases j using Fin.lastCases <;> simp [nextVertex, hi, portBuffer]

theorem nextVertex_ingress (i : Fin k) (j : Fin h) :
    nextVertex occ x hx (.port i j (!x i)) =
      if (occ j).1 = i ∧ (occ j).2.2 = x i then .clause (occ j).2.1 else .port i j (x i) := by
  cases hi : x i <;> simp [nextVertex, hi]

theorem nextVertex_clause_of_active {i : Fin k} {j : Fin h}
    (ha : (occ j).1 = i ∧ (occ j).2.2 = x i) :
    nextVertex occ x hx (.clause (occ j).2.1) = .port i j (x i) := by
  have hc := chosen_eq occ x hx (a := (occ j).2.1) (j := j) ⟨rfl, by rw [ha.1, ha.2]⟩
  simp [nextVertex, hc, ha.1, ha.2]

theorem nextVertex_surjective : Function.Surjective (nextVertex occ x hx) := by
  intro v
  cases v with
  | sep i =>
    let q := (finRotate k).symm i
    exact ⟨.endpoint q (x q), by simp only [nextVertex, ite_true, q, Equiv.apply_symm_apply]⟩
  | endpoint i b =>
    cases hb : b <;> cases hi : x i
    · exact ⟨.buffer i 0, by simp [nextVertex, hi]⟩
    · exact ⟨.sep i, by simp [nextVertex, hi]⟩
    · exact ⟨.sep i, by simp [nextVertex, hi]⟩
    · exact ⟨.buffer i (Fin.last h), by simp [nextVertex, hi]⟩
  | buffer i j =>
    cases hi : x i with
    | false => exact ⟨nextPort i j, nextVertex_nextPort occ x hx hi j⟩
    | true => exact ⟨prevPort i j, nextVertex_prevPort occ x hx hi j⟩
  | port i j b =>
    by_cases hb : b = x i
    · subst b
      by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
      · exact ⟨.clause (occ j).2.1, nextVertex_clause_of_active occ x hx ha⟩
      · exact ⟨.port i j (!x i), by rw [nextVertex_ingress, ite_eq_right ha]⟩
    · cases b <;> cases hi : x i <;> simp [hi] at hb
      · exact ⟨.buffer i j.castSucc, by simp [nextVertex, hi]⟩
      · exact ⟨.buffer i j.succ, by simp [nextVertex, hi]⟩
  | clause a =>
    let j := chosen occ x hx a
    obtain ⟨hc, hp⟩ := chosen_spec occ x hx a
    refine ⟨.port (occ j).1 j (!x (occ j).1), ?_⟩
    rw [nextVertex_ingress, ite_eq_left ⟨rfl, hp.symm⟩, hc]

/-- The traversal uses every vertex once as a successor. -/
noncomputable def cycleOfAssignment : Perm (Vertex k h c) :=
  Equiv.ofBijective (nextVertex occ x hx)
    ⟨Finite.injective_iff_surjective.mpr (nextVertex_surjective occ x hx),
      nextVertex_surjective occ x hx⟩

@[simp] theorem cycleOfAssignment_apply (v : Vertex k h c) :
    cycleOfAssignment occ x hx v = nextVertex occ x hx v := rfl

theorem nextVertex_allowed (v : Vertex k h c) :
    Allowed occ v (nextVertex occ x hx v) := by
  cases v with
  | sep i => exact .enterTrack _ _
  | endpoint i b =>
    by_cases hb : b = x i
    · simpa [nextVertex, hb] using Allowed.exitTrack (occ := occ) i b
    · cases b
      · simpa [nextVertex, hb] using Allowed.prevBuffer (occ := occ) i (0 : Fin (h + 1))
      · simpa [nextVertex, hb] using Allowed.nextBuffer (occ := occ) i (Fin.last h)
  | buffer i j =>
    cases hi : x i
    · simpa [nextVertex, hi] using Allowed.bufferPrev (occ := occ) i j
    · simpa [nextVertex, hi] using Allowed.bufferNext (occ := occ) i j
  | port i j b =>
    by_cases hb : b = x i
    · rw [nextVertex, ite_eq_left hb]
      cases b
      · simpa [portBuffer] using Allowed.nextBuffer (occ := occ) i j.castSucc
      · simpa [portBuffer] using Allowed.prevBuffer (occ := occ) i j.succ
    · have hn : (!b) = x i := by cases b <;> cases hi : x i <;> simp [hi] at *
      by_cases ha : (occ j).1 = i ∧ (occ j).2.2 = x i
      · have hs : (!(occ j).2.2) = b := by rw [ha.2, ← hn]; simp
        rw [nextVertex, ite_eq_right hb, ite_eq_left ha]
        have he := Allowed.enterClause (occ := occ) j
        rw [ha.1, hs] at he
        exact he
      · have inactive : (occ j).1 ≠ i ∨ (occ j).2.2 = b := by
          by_cases he : (occ j).1 = i
          · right
            have hs : (occ j).2.2 ≠ x i := fun H => ha ⟨he, H⟩
            cases b <;> cases hp : (occ j).2.2 <;> cases hi : x i <;> simp [hi, hp] at *
          · exact Or.inl he
        simpa [nextVertex, hb, ha, hn] using Allowed.cross (occ := occ) i j b inactive
  | clause a =>
    have he := Allowed.exitClause (occ := occ) (chosen occ x hx a)
    rw [(chosen_spec occ x hx a).1] at he
    exact he

end HCGadget

end VPVNP
end Computability
end OAI

end
