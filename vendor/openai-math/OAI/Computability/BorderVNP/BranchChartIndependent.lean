-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalCubeNetwork
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import OAI.Computability.BorderVNP.CubeGroupChargeBounds
import OAI.Computability.BorderVNP.ParseBatchScalarExtension
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.CrossingJunctionCost
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import OAI.Computability.VPVNP.SpectralPolynomialBound
import OAI.Computability.VPVNP.FlatteningBlockRank
import OAI.Computability.BorderVNP.BranchChart
import OAI.Computability.BorderVNP.ParseBatchBitSum
import Mathlib.Algebra.MvPolynomial.Funext

-- OAI/Computability/BorderVNP/CubeGlobalExpansion.lean
section

/-! # Simultaneous replacement of antipodal packets

Each packet receives its own selector and internal cube cable words. Summing
over these choices enforces equality of its two original endpoint words.
All singleton bits and the tagged host factors are retained throughout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {I Sing Param Gadget E : Type*} {n b h K s : ℕ}

private abbrev EndpointWords (I : Type*) (n w : ℕ) := I → Ports (fun _ : Ends n => w)

private def commonEnds (y : I → Vertex n → Fin (h*b) → Bool) : EndpointWords I n (h*b) :=
  fun i p => y i p.1

/-- The tagged global product records the host and the multiplicities of every
gadget position selected by every packet. A failed host check propagates zero. -/
noncomputable def globalEntry [Fintype I] (pos : I → TableEntry n b h K s → Gadget) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget)
    (w : Sing → Bool) (x : I → Ports (fun _ : Ends n => h*b)) (u : I → Selector n K h)
    (z : ∀ i, (packetNetwork D b s (u i)).Assignment) : Entry Param Gadget :=
  host w x * ∏ i, assignmentEntry (packetNetwork D b s (u i))
    (packetTables (fun p => gadget (Param := Param) (pos i p)) D (u i)) (z i) (x i)

variable [Fintype I] [CommRing E]

private theorem sum_internal (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → EndpointWords I n (h*b) → Entry Param Gadget)
    (w : Sing → Bool) (x : EndpointWords I n (h*b)) :
    (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
      interpret values (globalEntry pos D host w x u z)) =
      interpret values (host w x) * ∏ i, ∏ e : Vertex n, if x i (e,false) = x i (e,true) then 1 else 0 := by
  let f (i : I) (u : Selector n K h) (z : (packetNetwork D b s u).Assignment) :=
    interpret values (assignmentEntry (packetNetwork D b s u)
      (packetTables (fun p => gadget (Param := Param) (pos i p)) D u) z (x i))
  simp only [globalEntry, map_mul, map_prod]
  change (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
    interpret values (host w x) * ∏ i, f i (u i) (z i)) = _
  simp_rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ u : I → Selector n K h, ∏ i, ∑ z, f i (u i) z :=
      Finset.sum_congr rfl fun u _ => (Fintype.prod_sum (fun i z => f i (u i) z)).symm
    _ = ∏ i, ∑ u, ∑ z, f i u z := (Fintype.prod_sum (fun i u => ∑ z, f i u z)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => packet_sum_tagged (pos i) values (ht i) D (x i)

private theorem sum_ends (host : EndpointWords I n (h*b) → MvPolynomial Param E) :
    (∑ x, host x * ∏ i, ∏ e : Vertex n, if x i (e,false) = x i (e,true) then 1 else 0) =
    ∑ y : I → Vertex n → Fin (h*b) → Bool, host (commonEnds y) := by
  symm
  apply Fintype.sum_of_injective commonEnds
  · intro a b hab
    funext i e
    exact congrFun (congrFun hab i) (e, false)
  · intro x hx
    have hd : ¬∀ i e, x i (e,false) = x i (e,true) := by
      intro hh
      apply hx
      refine ⟨fun i e => x i (e,false), ?_⟩
      funext i ⟨e,j⟩
      cases j with
      | false => rfl
      | true => exact hh i e
    push Not at hd
    obtain ⟨i,e,he⟩ := hd
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he]
  · intro y
    simp [commonEnds]

variable [Fintype Sing]

/-- The full sum over all packet selectors, internal cube assignments and
independent endpoint words equals the old sum with a single word per wire. -/
theorem packet_global_expansion (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w, ∑ x, ∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment,
      interpret values (globalEntry pos D host w x u z)) =
    ∑ w, ∑ y : I → Vertex n → Fin (h*b) → Bool, interpret values (host w (fun i p => y i p.1)) := by
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [sum_internal pos values ht D host w]
  exact sum_ends (fun x => interpret values (host w x))

/-- Reject failing global records before interpretation. Passing records whose
scalar values happen to vanish remain in the sum with their gadget counts. -/
theorem packet_global_expansion_passing (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i)) (D : ℕ)
    (host : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w, ∑ x, ∑ u : I → Selector n K h,
      ∑ z ∈ Finset.univ.filter (fun z => globalEntry pos D host w x u z ≠ 0),
        interpret values (globalEntry pos D host w x u z)) =
    ∑ w, ∑ y : I → Vertex n → Fin (h*b) → Bool, interpret values (host w (fun i p => y i p.1)) := by
  rw [← packet_global_expansion pos values ht D host]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z _ hz
  have h : globalEntry pos D host w x u z = 0 := by simpa using hz
  rw [h, map_zero]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalContraction.lean
section

/-! # The global tagged cube contraction in Sections 8 and 11

A path guesses private wire words once per cell, singleton bits once globally,
each cube's independent endpoint words and selector, and its shared internal
edge words. The product of the actual local records carries both parameter
exponents and all table-position multiplicities. Zero padding rejects extra
histories. This gives the coefficient identity (11.2) at every external input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open private passed_counters from OAI.Computability.BorderVNP.CoverFrameQuotientTopology
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {Param Gadget E : Type*} [CommRing E]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- One complete path after expanding all ordered label pairs at the
publicly chosen block width. Supply assignments depend on their actual selectors. -/
abbrev Path (n d blocks b h K s : ℕ) :=
  (∀ c, N.InsideAssignment cell c) × (SingleSlot n d blocks (h*b) → Bool) ×
    (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
    ((u : Packet n d blocks → Selector n K h) × (∀ i, (packetNetwork D b s (u i)).Assignment))

/-- Multiply every cell and cube table event for this path. This includes
tagged unary factors and distinguishes a failed check from a zero scalar. -/
noncomputable def pathTag (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (a : Path N cell n d blocks b h K s) : Entry Param Gadget :=
  globalEntry pos D (host N cell slot tags x a.1) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

private theorem sum_two {A R : Type*} [AddCommMonoid R] {l r : Fintype A} {f g : A → R}
    (h : ∀ x, f x = g x) :
    ∑ x ∈ @Finset.univ A l, f x = ∑ x ∈ @Finset.univ A r, g x :=
  Finset.sum_congr (congrArg (@Finset.univ A) (Subsingleton.elim _ _)) (fun x _ => h x)

private theorem packet_explicit {I Sing : Type} [Fintype I] [Fintype Sing]
    (ww : Fintype (Sing → Bool)) (xx : Fintype (I → Ports (fun _ : Ends n => h*b)))
    (uu : Fintype (I → Selector n K h))
    (zz : ∀ u : I → Selector n K h, Fintype (∀ i, (packetNetwork D b s (u i)).Assignment))
    (yy : Fintype (I → Vertex n → Fin (h*b) → Bool))
    (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i))
    (f : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w ∈ @Finset.univ _ ww, ∑ x ∈ @Finset.univ _ xx, ∑ u ∈ @Finset.univ _ uu,
      ∑ z ∈ @Finset.univ _ (zz u), interpret values (globalEntry pos D f w x u z)) =
    ∑ w ∈ @Finset.univ _ ww, ∑ y ∈ @Finset.univ _ yy, interpret values (f w (fun i p => y i p.1)) := by
  refine Eq.trans ?_ ((packet_global_expansion pos values ht D f).trans ?_)
  · exact sum_two fun _ => sum_two fun _ => sum_two fun _ => sum_two fun _ => rfl
  · exact sum_two fun _ => sum_two fun _ => rfl

/-- Summing the actual physical paths over all local selectors recovers the
original tagged cell network as an equality of formal polynomials. -/
theorem value_eq_physical_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a : Path N cell n d blocks b h K s, interpret values (pathTag N cell slot tags x pos a) := by
  rw [← sum_common_eq_value N cell slot tags values x]
  simp only [Path, Fintype.sum_prod_type, Fintype.sum_sigma, pathTag]
  apply Finset.sum_congr rfl
  intro inside _
  exact (packet_explicit inferInstance inferInstance inferInstance (fun _ => inferInstance)
    inferInstance pos values ht (host N cell slot tags x inside)).symm

/-- Equation (11.2) with its literal passing path condition, exponent test
and scalar multiplicity product. A zero-valued selected scalar retains its
own address and count in the path record. -/
theorem coefficient_eq_passing_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) (μ : Param →₀ ℕ) :
    let record := pathTag N cell slot tags x pos
    (N.value (fun v r p => interpret values (tags v r p)) x).coeff μ =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0 ∧ (counters (record a)).1 = μ),
        (counters (record a)).2.prod fun g m => values g ^ m := by
  intro tag
  rw [value_eq_physical_paths N cell slot tags x pos values ht, coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  change (interpret values (tag a)).coeff μ = _
  by_cases htag : tag a = 0
  · simp [htag]
  · have eq := congrArg (interpret values) (passed_counters htag)
    rw [← eq, interpret_passed, coeff_monomial]
    simp [htag, eq_comm]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalTally.lean
section

/-! # Team-owned parameter and gadget tallies for an actual cube path

A weighted host site can hold several original parameter occurrences. All
of them are read from the separated end words. The chosen cube entries add
only scalar multiplicities, at the team owning their concrete product-alphabet
label. Reconstructing the team tallies recovers the polynomial weight of
each passing path, including paths with a zero-valued selected table entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
variable (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Independent original host-site cable words read on the path. -/
noncomputable def pathEdges (a : Path N cell n d blocks b h K s) : PowerSites.LocalEdges N :=
  fun v i => siteWord N cell v i a.1 (fun dir bit => readEnd a.2.1 a.2.2.1 dir (slot bit))

/-- The chosen scalar event at one packet and one cube vertex. -/
noncomputable def pathExtra (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : Entry Param Gadget :=
  (packetNetwork D b s (a.2.2.2.1 pv.1)).read
    (packetTables (fun g => gadget (Param := Param) (pos pv.1 g)) D (a.2.2.2.1 pv.1))
    (a.2.2.2.2 pv.1) (a.2.2.1 pv.1) pv.2

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] [Fintype Gadget] in
private theorem pathExtra_scalar (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : (counters (pathExtra (Param := Param) pos a pv)).1 = 0 := rfl

omit [Fintype Param] [Fintype Gadget] in
/-- A passing path has exactly the product of its original cell factors
and the individual selected cube-position tags. -/
theorem pathTag_eq_product (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    pathTag N cell slot tags x pos a =
      (∏ v, tags v (pathEdges slot a v) (fun p => x p.val)) * ∏ pv, pathExtra pos a pv := by
  have eq : ∏ pv, pathExtra (Param := Param) pos a pv =
      ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
        (packetTables (fun g => gadget (Param := Param) (pos i g)) D (a.2.2.2.1 i))
        (a.2.2.2.2 i) (a.2.2.1 i) := Fintype.prod_prod_type _
  rw [eq]
  unfold pathTag globalEntry host at hpass ⊢
  split_ifs at hpass ⊢
  · exact congrArg (· * _) (Fintype.prod_fiberwise cell (fun v => tags v (pathEdges slot a v) (fun p => x p.val)))
  · simp at hpass

/-- Ownership of the actual physical factors for the chosen minimizing
coordinate. Both an original cell site and a cube vertex route by their
symbol in that coordinate. -/
def pathOwner (label : Cell → Label (n+1) d) (team : Fin d → Team)
    (a : Path N cell n d blocks b h K s) : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) → Team :=
  let i := chosen b s a.2.2.2.1
  Sum.elim (fun v => team (label (cell v) i)) (fun pv => team (vertexLabel pv.1 pv.2 i))

variable (words : PowerWords Team Param Gadget B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Team)

/-- Distributed tallies, using precisely one slot for each original weighted
occurrence, even when several occur in the same packed host box. -/
noncomputable def pathTally (a : Path N cell n d blocks b h K s) : Tally Team Param Gadget B :=
  words.localTally (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a) (pathOwner label team a)

/-- Each passing path's polynomial is the monomial reconstructed from its
team-owned multiplicities and original binary power choices. -/
theorem interpret_path_tally (values : Gadget → E) (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    interpret values (pathTag N cell slot tags x pos a) =
      monomial (pathTally slot tags x pos words label team a).exponents
        ((pathTally slot tags x pos words label team a).coefficient values) := by
  have eq := pathTag_eq_product slot tags x pos a hpass
  rw [eq]
  exact words.interpret_local_product (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) values (pathExtra_scalar pos a) (eq ▸ hpass)

/-- The actual polynomial contraction as the passing, team-tallied path sum. -/
theorem value_eq_tallied_paths (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => pathTag N cell slot tags x pos a ≠ 0),
        monomial (pathTally slot tags x pos words label team a).exponents
          ((pathTally slot tags x pos words label team a).coefficient values) := by
  rw [value_eq_physical_paths N cell slot tags x pos values ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hz : pathTag N cell slot tags x pos a = 0
  · simp [hz]
  · rw [ite_eq_left hz]
    exact interpret_path_tally slot tags x pos words label team values a hz

private theorem filters_same {A : Type*} (p : A → Prop) (d e : DecidablePred p) (i j : Fintype A) :
    @Finset.filter A p d (@Finset.univ A i) = @Finset.filter A p e (@Finset.univ A j) := by
  cases Subsingleton.elim d e
  cases Subsingleton.elim i j
  rfl

/-- The same expansion with the caller's enumeration of physical paths.
Enumerations arising from explicit public row orders and from abstract finite
networks agree on the finite set of accepted paths. -/
theorem value_eq_enumerated_tallies (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i))
    (paths : Fintype (Path N cell n d blocks b h K s))
    (test : DecidablePred (fun a => pathTag N cell slot tags x pos a ≠ 0)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ @Finset.filter _ (fun a => pathTag N cell slot tags x pos a ≠ 0) test (@Finset.univ _ paths),
        monomial (pathTally slot tags x pos words label team a).exponents
          ((pathTally slot tags x pos words label team a).coefficient values) := by
  refine (value_eq_tallied_paths slot tags x pos words label team values ht).trans ?_
  exact Finset.sum_congr (filters_same _ _ _ _ _) fun _ _ => rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalPublicContraction.lean
section

/-! # Publicly selected layouts and physical path tallies

The layout uses the actual conditional-moment cell-label scan and cable-order
offsets, at the rounded common capacity. A single fixed table is used in every
packet and every profile; the resulting path sum preserves formal parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d m b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {A : Type} [Fintype A] [DecidableEq A]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]

/-- For a real packed network satisfying Lemma 8.2's numerical hypotheses,
the public wire intervals, cell labels and selected coordinate give the
team-owned path expansion with no free choice of an embedding or a label.
The tag addresses may identify equal table entries, while the counts preserve
every selected position with its prescribed address. -/
theorem public_value_eq_tallied_paths (N : Network D P bits) (cell : N.Site → Cell) [DecidableEq N.Edge]
    (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b)
    {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (words : PowerWords Team Param Gadget B N tags) (team : Fin d → Team) :
    let slot := publicPackedEmbedding N cell recv dataWidth ord cs hcs n d hd hb budget
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    let record := pathTag N cell slot tags x (fun _ => pos)
    let tally := pathTally slot tags x (fun _ => pos) words label team
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0), monomial (tally a).exponents ((tally a).coefficient values) := by
  intro slot label record tally
  exact value_eq_enumerated_tallies slot tags x (fun _ => pos) words label team values (fun _ => valid)
    inferInstance inferInstance

/-- All fields admit fixed physical cube tables at arbitrarily large block
widths, with the actual least-minimizing declaration satisfying (8.1) for
every selector path and every positive product alphabet. -/
theorem exists_physical_tables (E : Type*) [Field E] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      ∃ table : TableEntry n b h K s → E, ValidTables table ∧
        ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
          (cutWidth b s select (chosen b s select) : ℝ) +
            ∑ _p : Packet n d blocks,
              (VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
            padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hid, hbudget⟩ := exists_identity_with_chosen_budget E n B η hη
  obtain ⟨table, htable⟩ := exists_validTables_iff.mpr hid
  exact ⟨b, h, K, s, hB, hb, hK, table, htable, hbudget⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalDeclaredPaths.lean
section

/-! # Broadcast length declarations on the actual cube contraction paths

The public declaration is guessed before the team-private choices. A passing
guess is forced by the path's own packet selectors. Interchanging the finite
sums therefore preserves the contraction and each individual formal coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Read the tuple of selected ordinary cube summands from a physical path. -/
abbrev pathSelectors (a : Path N cell n d blocks b h K s) : Packet n d blocks → Selector n K h :=
  a.2.2.2.1

omit [Fintype Cell] [DecidableEq Cell] in
/-- Exactly one raw length broadcast passes for this physical path, even if
other paths carry the same tuple of selectors. -/
theorem unique_path_broadcast (a : Path N cell n d blocks b h K s) :
    ∃! raw : Broadcast n d (declarationCap n d blocks b h s),
      passesBroadcast b s (pathSelectors N cell a) raw :=
  unique_passing_broadcast ..

variable {Param Gadget E : Type*} [CommRing E]

/-- The actual network value equals the sum with the public binary broadcast
guessed first, followed by the team-private path choices and their checks. -/
theorem value_eq_declared_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ raw : Broadcast n d (declarationCap n d blocks b h s),
        ∑ a : Path N cell n d blocks b h K s,
          if passesBroadcast b s (pathSelectors N cell a) raw then
            interpret values (pathTag N cell slot tags x pos a) else 0 := by
  rw [value_eq_physical_paths N cell slot tags x pos values ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (sum_passing_broadcast b s (pathSelectors N cell a) _).symm

/-- Equation (11.2) retains its passing-tag, exponent and gadget counts after
the guessed broadcast is included in the path enumeration. -/
theorem coefficient_eq_declared_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) (μ : Param →₀ ℕ) :
    let record := pathTag N cell slot tags x pos
    (N.value (fun v r p => interpret values (tags v r p)) x).coeff μ =
      ∑ raw : Broadcast n d (declarationCap n d blocks b h s),
        ∑ a ∈ Finset.univ.filter (fun a : Path N cell n d blocks b h K s =>
          record a ≠ 0 ∧ (counters (record a)).1 = μ),
          if passesBroadcast b s (pathSelectors N cell a) raw then
            (counters (record a)).2.prod fun g k => values g ^ k else 0 := by
  dsimp only
  rw [coefficient_eq_passing_paths N cell slot tags x pos values ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (sum_passing_broadcast b s (pathSelectors N cell a) _).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeHost.lean
section

/-! # The ordinary field sum after packet substitution in a placed cell network

Each branch uses the actual crossing-cable enumeration. Its bits occupy
disjoint intervals in the padded bins of ordered cell labels. A summand
retains every private bit, singleton, independently opened end, cube
selector, and internal cube wire. The public declaration is then uniquely
determined by these selectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {F : Type*} [CommRing F]

/-- The packet layout of one selected geometry history. The bin capacity
bound makes the real directory into an injection into the padded slots. -/
structure FieldPacketPlan (N : Network D P bits) (F : Type*) [CommRing F] where
  /-- The actual cells containing the host tensor sites. -/
  Cell : Type
  finiteCell : Fintype Cell
  decEqCell : DecidableEq Cell
  /-- The cell containing each site. -/
  cell : N.Site → Cell
  /-- The cube has one more direction than this index. -/
  dimension : ℕ
  /-- Number of available symbols in each coordinate. -/
  alphabet : ℕ
  /-- Number of blocks per oriented bin. -/
  blocks : ℕ
  /-- Number of demand bits in each parallel copy. -/
  bitWidth : ℕ
  /-- Number of copies in a demand block. -/
  copies : ℕ
  /-- Number of base alternatives used by the cube selector. -/
  alternatives : ℕ
  /-- Supply wire parameter of the cube tables. -/
  supply : ℕ
  /-- Publicly enumerated crossing cables. -/
  count : ℕ
  /-- Public row order of the surviving crossing cables. -/
  order : N.CrossingEdge cell ≃ Fin count
  /-- Product label of each cell. -/
  label : Cell → Label (dimension+1) alphabet
  capacity : ∀ u, load (cablePair order (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ order.symm) u ≤ blocks*(copies*bitWidth)
  /-- Each packet uses its actual scalar table. -/
  table : Packet dimension alphabet blocks → TableEntry dimension bitWidth copies alternatives supply → F
  valid : ∀ i, ValidTables (table i)

attribute [instance] FieldPacketPlan.finiteCell FieldPacketPlan.decEqCell

namespace FieldPacketPlan

variable (L : FieldPacketPlan N F)

/-- The actual slot of an original crossing bit. -/
def slot := packedSlotEmbedding N L.cell L.order L.label L.blocks (L.copies*L.bitWidth) L.capacity

/-- The exact fully assigned post-packet term. -/
abbrev Path := Physical.Path N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply

/-- The public encoded grouping coordinate and all directional row lengths. -/
abbrev Declaration := Broadcast L.dimension L.alphabet
  (declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply)

/-- One ordinary field-valued table entry contributes its scalar once. -/
noncomputable def scalarTags (T : N.Tables F) : N.Tables (Entry Empty F) :=
  fun v a x => gadget (T v a x)

private noncomputable def scalarEval : MvPolynomial Empty F →+* F :=
  eval Empty.elim

/-- Product of the host cell entries and every selected cube table entry,
including the two real zero pins on each unused bin position. -/
noncomputable def weight (T : N.Tables F) (x : Ports bits) (a : L.Path) : F :=
  scalarEval (interpret id (pathTag N L.cell L.slot (scalarTags T) x L.table a))

/-- The complete cube term sum equals the original host tensor at every input. -/
theorem value_eq_sum (T : N.Tables F) (x : Ports bits) :
    N.value T x = ∑ a : L.Path, L.weight T x a := by
  let tags := scalarTags T
  have he := value_eq_physical_paths N L.cell L.slot tags x L.table (id : F → F) L.valid
  have h := congrArg (scalarEval (F := F)) he
  simpa only [Network.value, Network.read, tags, scalarTags, scalarEval, interpret_gadget, id_eq,
    map_sum, map_prod, eval_C, weight] using h

/-- The public grouping declaration which the original row checks accept. -/
def declaration (a : L.Path) : L.Declaration :=
  broadcast L.bitWidth L.supply (pathSelectors N L.cell a)

/-- A physical declaration passes exactly at the value forced by the
assigned packet selectors. -/
theorem passes_iff (a : L.Path) (r : L.Declaration) :
    passesBroadcast L.bitWidth L.supply (pathSelectors N L.cell a) r ↔ r = L.declaration a :=
  passesBroadcast_iff ..

/-- Adding the actual checked public word array to a term preserves its
multiplicity, even when the interpreted field value vanishes. -/
def declaredEquiv : L.Path ≃ {v : L.Declaration × L.Path //
    passesBroadcast L.bitWidth L.supply (pathSelectors N L.cell v.2) v.1} where
  toFun a := ⟨(L.declaration a,a),(L.passes_iff ..).mpr rfl⟩
  invFun v := v.val.2
  left_inv _ := rfl
  right_inv v := Subtype.ext (Prod.ext ((L.passes_iff ..).mp v.property).symm rfl)

end FieldPacketPlan
end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeTerms.lean
section

/-! # The scalar field sum of all genuine cube packet assignments

The independent selectors name one finite cube network per packet. Its internal
edge words and its two external endpoint words are separate indices before the
sum. The antipodal identity collapses them to one common word for each pair.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Cube Crossing MvPolynomial
open scoped BigOperators Classical
open OAI.Computability.BorderVNP.Cube (commonEnds sum_ends)

/-- One full cube expansion term in Section 8.3, retaining the shared singleton
bits, both endpoint words, the selector of each packet and its genuine cable words. -/
abbrev CubeTerm (I Sing : Type*) (n b h K s D : ℕ) :=
  (Sing → Bool) × (I → Ends n → Fin (h*b) → Bool) ×
    ((u : I → Selector n K h) × ∀ i, (packetNetwork D b s (u i)).Assignment)

variable {I Sing F : Type*} [Fintype I] [CommRing F] {n b h K s D : ℕ}

/-- The assigned host factor times the actual cube table entry at each packet vertex. -/
noncomputable def cubeTermWeight (table : I → TableEntry n b h K s → F)
    (host : (Sing → Bool) → (I → Ends n → Fin (h*b) → Bool) → F) (a : CubeTerm I Sing n b h K s D) : F :=
  host a.1 a.2.1 * ∏ i, ∏ v : (packetNetwork D b s (a.2.2.1 i)).Site,
    (packetNetwork D b s (a.2.2.1 i)).read (packetTables (table i) D (a.2.2.1 i))
      (a.2.2.2 i) (a.2.1 i) v

/-- Summation over the entire unfiltered scalar term type gives exactly the host
sum with each antipodal pair using a single common word. -/
theorem sum_cubeTermWeight [Fintype Sing] (table : I → TableEntry n b h K s → F)
    (valid : ∀ i, ValidTables (table i))
    (host : (Sing → Bool) → (I → Ends n → Fin (h*b) → Bool) → F) (D : ℕ) :
    (∑ a : CubeTerm I Sing n b h K s D, cubeTermWeight table host a) =
      ∑ w : Sing → Bool, ∑ y : I → Vertex n → Fin (h*b) → Bool, host w (fun i e => y i e.1) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_prod_type]
  let row (x : I → Ends n → Fin (h*b) → Bool) (i : I) (u : Selector n K h)
      (z : (packetNetwork D b s u).Assignment) : F :=
    ∏ v : (packetNetwork D b s u).Site, (packetNetwork D b s u).read (packetTables (table i) D u) z (x i) v
  have contract (x : I → Ends n → Fin (h*b) → Bool) :
      (∑ q : (u : I → Selector n K h) × ∀ i, (packetNetwork D b s (u i)).Assignment,
        cubeTermWeight table host (w,x,q)) = host w x * ∏ i, ∏ e : Vertex n,
          if x i (e,false) = x i (e,true) then 1 else 0 := by
    rw [Fintype.sum_sigma]
    change (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment, host w x * ∏ i, row x i (u i) (z i)) = _
    simp_rw [← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ u : I → Selector n K h, ∏ i, ∑ z, row x i (u i) z :=
        Finset.sum_congr rfl fun u _ => (Fintype.prod_sum fun i z => row x i (u i) z).symm
      _ = ∏ i, ∑ u, ∑ z, row x i u z := (Fintype.prod_sum fun i u => ∑ z, row x i u z).symm
      _ = _ := Finset.prod_congr rfl fun i _ => packet_sum (table i) (valid i) D (x i)
  simp_rw [contract]
  have common := sum_ends (I := I) (n := n) (b := b) (h := h) (Param := Unit) (fun x => C (host w x))
  have result := congrArg (eval (fun _ : Unit => (0:F))) common
  simp only [map_sum,map_mul,map_prod,eval_C,apply_ite,map_one,map_zero] at result
  exact result

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeHostWeight.lean
section

/-! # Scalar weight of a genuine assigned field packet plan

At each original site the table is read with the true private wire word and
the oriented public endpoint. Unused slots pin both independent ends to zero.
The remaining factors are the assigned scalar entries of the selected cubes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical


variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [CommRing F] (L : FieldPacketPlan N F)

/-- The scalar host table on the private wires and two independently opened
ends of each packet, with its actual slot padding tests. -/
noncomputable def scalarHost (T : N.Tables F) (x : Ports bits) (inside : ∀ c, N.InsideAssignment L.cell c)
    (single : SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth) → Bool)
    (ends : Packet L.dimension L.alphabet L.blocks → Ends L.dimension → Fin (L.copies*L.bitWidth) → Bool) : F :=
  if ∀ z ∉ Set.range L.slot, readEnd single ends false z = false ∧ readEnd single ends true z = false then
    ∏ c, ∏ v : {v : N.Site // L.cell v = c}, T v.val
      (fun i => siteWord N L.cell v.val i inside (fun dir j => readEnd single ends dir (L.slot j)))
      (fun p => x p.val)
  else 0

/-- The per-path weight computed by the actual plan factors into its scalar
host and exactly the individual entries of the selected cube tables. -/
theorem weight_eq_cubeTermWeight (T : N.Tables F) (x : Ports bits) (a : L.Path) :
    L.weight T x a = cubeTermWeight L.table (L.scalarHost T x a.1) a.2 := by
  simp only [weight, pathTag, globalEntry, scalarEval, cubeTermWeight, map_mul, map_prod,
    assignmentEntry, Network.read, packetTables, interpret_gadget, id_eq, eval_C]
  congr 1
  unfold host scalarHost
  split <;> simp only [cellTag, scalarTags, map_prod, interpret_gadget, id_eq, eval_C, map_zero]

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBoxLayout.lean
section

/-! # Consecutive incident cable words at a paid-term site

The incident internal cables and terminal feeders each supply a consecutive word
with a fixed one-copy width. Their widths may differ. A single affine port per
one-copy lane reads all copies from this layout. The local staging array follows
the last input bit, including at sites with no copies or no lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open CellSparse Crossing Crossing.CellBox
open scoped Classical

/-- Incident cable bundles of one local tensor, including its terminal feeders. -/
abbrev Bundle {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {u : N.Edge // N.src u = v ∨ N.dst u = v} ⊕ {u : P // N.attach u = v}

private def bundleWidth {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Bundle N v → ℕ := Sum.elim (fun u => N.width u.val) (fun u => bits u.val)

/-- Fixed one-copy widths in the public site's cable order. -/
noncomputable def widths {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) (r : Fin (Fintype.card (Bundle N v))) : ℕ :=
  bundleWidth N v ((Fintype.equivFin (Bundle N v)).symm r)

/-- One-copy lane order in the staged private box. -/
noncomputable def laneOrder {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Lane N v ≃ Fin (∑ r, widths N v r) :=
  ((Equiv.sumSigmaDistrib (fun r : Bundle N v => Fin (bundleWidth N v r))).symm.trans
    (Equiv.sigmaCongrLeft' (Fintype.equivFin (Bundle N v)))).trans finSigmaFinEquiv

variable {n : ℕ} (w : Fin n → ℕ)

/-- Fixed one-copy offset of a bundle, before scaling by the histogram multiplicity. -/
def start (r : Fin n) : ℕ := ∑ t : Fin r.val, w (Fin.castLE r.isLt.le t)

/-- Position of one one-copy lane within the concatenated input cables. -/
def src (copies : ℕ) (k : Fin (∑ r, w r)) : Port :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  ⟨copies * start w b.1 + b.2.val, w b.1, 1⟩

private def inputSlot (copies : ℕ) (i : Fin copies) (k : Fin (∑ r, w r)) :
    Fin (∑ r, copies*w r) :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  finSigmaFinEquiv ⟨b.1,finProdFinEquiv (i,b.2)⟩

private theorem slot_addr {copies : ℕ} (i : Fin copies) (k : Fin (∑ r, w r)) :
    (inputSlot w copies i k).val = (src w copies k).atBit i.val 0 := by
  simp only [inputSlot,finSigmaFinEquiv_apply,src,Port.atBit,start,Finset.mul_sum,
    finProdFinEquiv_apply_val,zero_mul,add_zero]
  ac_rfl

/-- Each source read fits strictly before the start of staging. -/
theorem src_lt {copies : ℕ} (i : Fin copies) (k : Fin (∑ r, w r)) :
    (src w copies k).atBit i.val 0 < copies * ∑ r, w r := by
  simpa only [← slot_addr,Finset.mul_sum] using (inputSlot w copies i k).isLt

/-- Input-cable storage of the stipulated copy and lane data, in cable-major order. -/
def inputBank {copies : ℕ} (data : Fin copies → Fin (∑ r, w r) → Bool) (t : ℕ) : Bool :=
  if h : t < ∑ r, copies*w r then
    let b := (finSigmaFinEquiv (n := fun r => copies*w r)).symm ⟨t,h⟩
    let l := (finProdFinEquiv (m := copies) (n := w b.1)).symm b.2
    data l.1 (finSigmaFinEquiv ⟨b.1,l.2⟩)
  else false

set_option backward.isDefEq.respectTransparency false in
/-- Each public affine source port reads precisely its copy and lane. -/
theorem inputBank_read {copies : ℕ} (data : Fin copies → Fin (∑ r, w r) → Bool)
    (i : Fin copies) (k : Fin (∑ r, w r)) :
    inputBank w data ((src w copies k).atBit i.val 0) = data i k := by
  rw [← slot_addr, inputBank, dite_eq_left (inputSlot w copies i k).isLt]
  let b := (finSigmaFinEquiv (n := w)).symm k
  let x : Σ r, Fin (copies*w r) := ⟨b.1,finProdFinEquiv (i,b.2)⟩
  have hx := (finSigmaFinEquiv (n := fun r => copies*w r)).symm_apply_apply x
  have hi := (finProdFinEquiv (m := copies) (n := w b.1)).symm_apply_apply (i,b.2)
  simp only [Fin.eta]
  change data (finProdFinEquiv.symm ((finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2)).1
    (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1,
      (finProdFinEquiv.symm ((finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2)).2⟩) = _
  rw [hx]
  change data (finProdFinEquiv.symm (finProdFinEquiv (i,b.2))).1
    (finSigmaFinEquiv ⟨b.1,(finProdFinEquiv.symm (finProdFinEquiv (i,b.2))).2⟩) = _
  rw [hi]
  exact congrArg (data i) ((finSigmaFinEquiv (n := w)).apply_symm_apply k)

set_option backward.isDefEq.respectTransparency false in
/-- Every bit in the input storage is some source bit, even with zero-width bundles. -/
theorem src_cover {copies t : ℕ} (ht : t < copies * ∑ r, w r) :
    ∃ (i : Fin copies) (k : Fin (∑ r, w r)), (src w copies k).atBit i.val 0 = t := by
  rw [Finset.mul_sum] at ht
  obtain ⟨⟨r,b⟩,hb⟩ := (finSigmaFinEquiv (n := fun r => copies*w r)).surjective (⟨t,ht⟩ : Fin _)
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective b
  refine ⟨i, finSigmaFinEquiv ⟨r,l⟩, ?_⟩
  rw [← slot_addr]
  unfold inputSlot
  rw [(finSigmaFinEquiv (n := w)).symm_apply_apply ⟨r,l⟩]
  exact congrArg Fin.val hb

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankBox.lean
section

/-! # Sparse records for the repeated paid-term tensor

Every junction of a fixed paid term has one private directory entry. The local
public list stages each incident lane with one strided equality and invokes the
directory entry at all occurrences with a single box record. The reported
positions are addresses of the actual table entries of the shortening identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse
open scoped Classical

variable {D m j : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Canonical enumeration of the distinct local addresses, including zero-valued rows. -/
noncomputable def entryID (t : e.Entry) : Fin (Fintype.card e.Entry) := Fintype.equivFin e.Entry t

/-- Tag an actual table read with its position in the full gadget directory. -/
def ids (position : e.Entry → ℕ) (a : Fin e.count) : (e.net a).Tables ℕ :=
  fun v z x => position ⟨a,v,z,x⟩

variable (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- The number of one-copy lanes at this site. -/
noncomputable abbrev arity := ∑ r, widths (e.net a) v r

/-- One-copy private factor with a fixed position ID for every possible bit row. -/
noncomputable def tableFactor : Factor :=
  factor (e.net a) (ids e position a) v (laneOrder (e.net a) v) Fin.val

/-- All public rows of one repeated internal site, followed by its one private box invocation. -/
noncomputable def siteDirectory (copies : ℕ) : Directory :=
  let d := arity e a v
  let b := copies*d
  ⟨[[tableFactor e position a v]],
    stageRecords copies b (src (widths (e.net a) v) copies) ++ [.box 0 b copies d], []⟩

/-- A fixed number of records, independently of the histogram count. -/
theorem recordCount (copies : ℕ) :
    (siteDirectory e position a v copies).records.length = arity e a v + 1 := by
  simp [siteDirectory,stageRecords_length]

private theorem records_valid_iff (copies : ℕ) (bank : ℕ → Bool) :
    (∀ r ∈ (siteDirectory e position a v copies).records,
      r.Valid (siteDirectory e position a v copies).boxes bank) ↔
    ∀ r ∈ stageRecords copies (copies*arity e a v) (src (widths (e.net a) v) copies),
      r.Valid (siteDirectory e position a v copies).boxes bank := by
  simp only [siteDirectory,List.mem_append,List.mem_singleton]
  constructor
  · exact fun h r hr => h r (Or.inl hr)
  · intro h r hr
    rcases hr with hr | rfl
    · exact h r hr
    · simp [Record.Valid]

private theorem terminalBound (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by
  obtain ⟨i,b⟩ := u
  cases b <;> simp [antipodalPosition]

/-- Actual incident bits at this site in the physical paid profile's cable assignment. -/
noncomputable def data (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    Fin (p a) → Fin (arity e a v) → Bool :=
  fun i k => bankLanes e.net antipodalPosition terminalBound p y a v i
    ((laneOrder (e.net a) v).symm k)

/-- The two consecutive regions of the canonical assignment, one cable-major and one copy-major. -/
noncomputable def siteBank (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) : ℕ → Bool :=
  let w := widths (e.net a) v
  stageBank (copies := p a) (inputBank w (data e a v p y)) (p a*arity e a v) (src w (p a))

/-- The physical incident data have exactly one extension across the two allocated regions. -/
theorem valid_unique (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    let dir := siteDirectory e position a v (p a)
    let w := widths (e.net a) v
    (∀ r ∈ dir.records, r.Valid dir.boxes (siteBank e a v p y)) ∧
    ∀ bank, (∀ (i : Fin (p a)) (k : Fin (arity e a v)),
        bank ((src w (p a) k).atBit i.val 0) = data e a v p y i k) →
      (∀ r ∈ dir.records, r.Valid dir.boxes bank) →
      ∀ t < (p a*arity e a v) + (p a*arity e a v), bank t = siteBank e a v p y t := by
  dsimp only
  let w := widths (e.net a) v
  let old := inputBank w (data e a v p y)
  let base := p a * arity e a v
  let dir := siteDirectory e position a v (p a)
  have hs := stageBank_valid old base (src w (p a)) (fun i k => src_lt w i k) dir.boxes
  refine ⟨(records_valid_iff e position a v (p a) _).2 hs.2, fun bank hbits hrows => ?_⟩
  apply stageBank_unique old bank base (src w (p a)) (fun i k => src_lt w i k) _ dir.boxes
  · exact (records_valid_iff e position a v (p a) _).1 hrows
  · intro t ht
    obtain ⟨i,k,rfl⟩ := src_cover w ht
    exact (hbits i k).trans (inputBank_read w _ i k).symm

private theorem visits (copies : ℕ) :
    (siteDirectory e position a v copies).occurrences =
      List.ofFn (fun i : Fin copies => (⟨tableFactor e position a v,
        copies * arity e a v + i.val * arity e a v,i.val⟩ : Occurrence)) := by
  simp only [Directory.occurrences, siteDirectory, List.flatMap_append]
  rw [show (stageRecords copies (copies * arity e a v) (src (widths (e.net a) v) copies)).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
        rfl)]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.getD_cons_zero,
    List.map_cons,List.map_nil]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

/-- The selected actual table address for one occurrence of the internal site. -/
noncomputable def selectedEntry (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment)
    (i : Fin (p a)) : e.Entry :=
  let lanes := bankLanes e.net antipodalPosition terminalBound p y a v i
  ⟨a,v,(fun u l => lanes (.inl ⟨u,l⟩)),(fun u l => lanes (.inr ⟨u,l⟩))⟩

/-- All observations of the staged directory are exactly the selected shortening-table IDs. -/
theorem observations (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    (siteDirectory e position a v (p a)).observations (siteBank e a v p y) =
      some (List.ofFn fun i => (false,some (position (selectedEntry e a v p y i)))) := by
  rw [Directory.observations,visits,List.ofFn_eq_map,List.mapM_map,List.ofFn_eq_map]
  let result (i : Fin (p a)) := (false,some (position (selectedEntry e a v p y i)))
  have h (i : Fin (p a)) : (tableFactor e position a v).observe (siteBank e a v p y)
        (p a * arity e a v + i.val * arity e a v) i.val = some (result i) := by
    rw [tableFactor,observe_factor]
    apply congrArg (fun z => some (false,some (localRow (e.net a) (ids e position a) v z)))
    funext l
    change stageBank (copies := p a) _ _ _
      (p a * arity e a v + i.val * arity e a v + ((laneOrder (e.net a) v) l).val) = _
    rw [Nat.add_assoc]
    simp only [stageBank, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left, packedBank_read,inputBank_read,data,Equiv.symm_apply_apply]
  change (List.finRange (p a)).mapM (fun i => (tableFactor e position a v).observe
    (siteBank e a v p y) (p a * arity e a v + i.val * arity e a v) i.val) = some _
  rw [funext h]
  exact List.mapM_pure (m := Option) (f := result)

/-- Evaluating those entry IDs gives the exact field-valued physical junction table. -/
theorem profile_read (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).read (e.profileTables j p first) y x (.inr (.inr ⟨a,v⟩)) =
      ∏ i : Fin (p a), e.entry (selectedEntry e a v p y i) := rfl

/-- Per-site allocated bit count and privately expanded box visits, with no replication
of one-copy metadata. -/
theorem expandedCount (copies : ℕ) :
    (siteDirectory e position a v copies).occurrences.length +
      ((copies*arity e a v) + (copies*arity e a v)) = copies * (1 + 2*arity e a v) := by
  rw [visits,List.length_ofFn]
  ring

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchPoleBidegree.lean
section

/-! # Separate degree bounds for determinant eliminants

A matrix entry has bounded degree in the slice value and in the parameter, separately.
Swapping the two polynomial variables reduces both determinant estimates to the same
univariate estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

/-- Swapping the two variables interchanges the two coefficient indices. -/
theorem swap_coeff_coeff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add, coeff_add] using congrArg₂ (· + ·) ha hb
    | monomial n a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

/-- Coefficient degree bounds are outer degree bounds after exchanging the variables. -/
theorem swap_degree_le_iff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (d : ℕ) :
    (Bivariate.swap p).natDegree ≤ d ↔ ∀ j, (p.coeff j).natDegree ≤ d := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← swap_coeff_coeff, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [swap_coeff_coeff, h j i hi, coeff_zero]

/-- The outer degree of a determinant is bounded by the matrix order times the entry bound. -/
theorem natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial K)) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ r * d := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h (σ i) i)

/-- The parameter degrees of the determinant coefficients have the same bound. -/
theorem coeff_natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial K)))
    (h : ∀ i j k, ((M i j).coeff k).natDegree ≤ d) (k : ℕ) :
    (M.det.coeff k).natDegree ≤ r * d := by
  apply (swap_degree_le_iff _ _).mp _ k
  rw [show Bivariate.swap M.det = (M.map Bivariate.swap).det from
    Bivariate.swap.toRingHom.map_det M]
  apply natDegree_det_le
  exact fun i j ↦ (swap_degree_le_iff _ _).mpr (h i j)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchPoleMinor.lean
section

/-! # A bounded polynomial vanishing on finite rank jumps

The maximal minors of an augmented Macaulay matrix need not be recorded. We only use
one of them to find a maximal-rank specialization away from the finite zero fiber.
A minor of the original matrix at that specialization then vanishes at every point of
the fiber and has explicit bidegree bounds in the original coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial VPVNP.Crossing VPVNP.RankQuery

private theorem exists_full_minor {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : ∃ (rows : Fin M.rank → I) (cols : Fin M.rank → J),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let A := M.submatrix e f
  have hr : A.rank = M.rank := Matrix.rank_submatrix _ _ _
  obtain ⟨U, hu, _⟩ := exists_isolatedBasis K A.row (hr.symm.trans A.rank_eq_finrank_span_row)
  obtain ⟨V, hv, _⟩ := exists_isolatedBasis K A.col (hr.symm.trans A.rank_eq_finrank_span_cols)
  exact ⟨e ∘ Set.powersetCard.ofFinEmbEquiv.symm U, f ∘ Set.powersetCard.ofFinEmbEquiv.symm V,
    (compound_ne_zero_iff A hr U V).mpr ⟨hu, hv⟩⟩

private theorem rank_ge_of_minor {K I J : Type*} [Field K] [Fintype J]
    (M : Matrix I J K) {r : ℕ} (rows : Fin r → I) (cols : Fin r → J)
    (hn : (M.submatrix rows cols).det ≠ 0) : r ≤ M.rank := by
  have he := M.rank_submatrix_le rows cols
  rwa [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at he

private theorem exists_max_rank_away {K I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]
    (M : Matrix I J (Polynomial K)) (S : Set K) (hS : S.Finite) :
    ∃ a ∉ S, ∀ b, (M.map (Polynomial.eval b)).rank ≤ (M.map (Polynomial.eval a)).rank := by
  classical
  let ρ (a : K) := (M.map (Polynomial.eval a)).rank
  have hb : BddAbove (Set.range ρ) :=
    ⟨Fintype.card J, fun _ ⟨a, ha⟩ ↦ ha ▸ (M.map (Polynomial.eval a)).rank_le_card_width⟩
  obtain ⟨a₀, ha₀⟩ := Nat.sSup_mem (Set.range_nonempty ρ) hb
  have hmax (b : K) : ρ b ≤ ρ a₀ := ha₀ ▸ le_csSup hb (Set.mem_range_self b)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor (M.map (Polynomial.eval a₀))
  let D := (M.submatrix rows cols).det
  have he (a : K) : D.eval a = ((M.map (Polynomial.eval a)).submatrix rows cols).det :=
    (Polynomial.evalRingHom a).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval_zero]
  have hfin := hS.union (Polynomial.finite_setOfPred_isRoot hD)
  obtain ⟨a, ha⟩ := hfin.exists_notMem
  have has : a ∉ S := fun h ↦ ha (Or.inl h)
  have hd : D.eval a ≠ 0 := fun h ↦ ha (Or.inr h)
  refine ⟨a, has, fun b ↦ (hmax b).trans ?_⟩
  exact rank_ge_of_minor _ rows cols ((he a) ▸ hd)

/-- A finite strict rank-jump locus over the generic coefficient field is annihilated by
a nonzero determinant in the original parameter and value indeterminates. -/
theorem rank_jump_eliminant {K L I I' J : Type*} [Field K] [Field L] [Infinite L]
    [Fintype I] [Fintype I'] [Fintype J] (φ : Polynomial K →+* L)
    (M : Matrix I J (Polynomial (Polynomial K))) (N : Matrix I' J (Polynomial (Polynomial K)))
    {e : ℕ} (hw : ∀ i j, (M i j).natDegree ≤ 1)
    (ht : ∀ i j k, ((M i j).coeff k).natDegree ≤ e)
    (hfin : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite) :
    ∃ D : Polynomial (Polynomial K), D ≠ 0 ∧ D.natDegree ≤ Fintype.card J ∧
      (∀ k, (D.coeff k).natDegree ≤ Fintype.card J * e) ∧
      ∀ a : L, (M.map (Polynomial.eval₂RingHom φ a)).rank <
        (N.map (Polynomial.eval₂RingHom φ a)).rank → D.eval₂ φ a = 0 := by
  classical
  let S := {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
    (N.map (Polynomial.eval₂RingHom φ a)).rank}
  let N' := N.map (Polynomial.map φ)
  have hN (a : L) : N'.map (Polynomial.eval a) = N.map (Polynomial.eval₂RingHom φ a) := by
    ext i j
    exact Polynomial.eval_map φ a
  obtain ⟨a, ha, hmax⟩ := exists_max_rank_away N' S hfin
  simp_rw [hN] at hmax
  let A := M.map (Polynomial.eval₂RingHom φ a)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor A
  let T := M.submatrix rows cols
  let D := T.det
  have he (w : L) : D.eval₂ φ w =
      ((M.map (Polynomial.eval₂RingHom φ w)).submatrix rows cols).det :=
    (Polynomial.eval₂RingHom φ w).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval₂_zero]
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · exact (natDegree_det_le T (fun i j ↦ hw (rows i) (cols j))).trans
      (by simpa using A.rank_le_card_width)
  · exact fun k ↦ (coeff_natDegree_det_le T (fun i j ↦ ht (rows i) (cols j)) k).trans
      (Nat.mul_le_mul_right _ A.rank_le_card_width)
  · intro w hw'
    by_contra hn'
    have hle := rank_ge_of_minor (M.map (Polynomial.eval₂RingHom φ w)) rows cols ((he w) ▸ hn')
    exact ha (lt_of_le_of_lt hle (hw'.trans_le (hmax w)))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchPoleEliminant.lean
section

/-! # Bounded equations for the values on a generic finite fiber

Treat the parameter as an element of the algebraic closure of its rational function
field and the proposed target value as a second indeterminate. The effective weak
Nullstellensatz gives a single bounded Macaulay matrix. Its maximal minor supplies a
bivariate equation before specializing the parameter, including a bound for every
coefficient's degree in the parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.CertificateReduction

/-- Upper bound for the number of Macaulay columns at the effective certificate cutoff. -/
def eliminantWidth (h d : ℕ) : ℕ := ((2 * d) ^ (4 * (h + 2)) + d + 1) ^ h

private theorem row_notMem_iff_rank {L I J : Type*} [Field L] [Fintype I] [Fintype J]
    (M : Matrix I J L) (v : J → L) :
    v ∉ Submodule.span L (Set.range M.row) ↔
      M.rank < Matrix.rank (Option.elim' v M : Matrix (Option I) J L) := by
  let N : Matrix (Option I) J L := Option.elim' v M
  have he : Set.range N.row = insert v (Set.range M.row) := by
    ext a
    constructor
    · rintro ⟨(_ | i), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  change _ ↔ M.rank < N.rank
  rw [M.rank_eq_finrank_span_row, N.rank_eq_finrank_span_row, he]
  constructor
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert ..)) fun eq ↦ hv ?_
    rw [eq]
    exact Submodule.subset_span (Set.mem_insert ..)
  · intro hr hv
    rw [Submodule.span_insert_eq_span hv] at hr
    exact hr.false

/-- Existence of a generic root at `w` is exactly a rank jump of the matrix augmented by
the coefficient vector of one. -/
private theorem fiber_iff_rank_jump {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d : ℕ} (φ : Polynomial K →+* L)
    (G : I → MvPolynomial (Fin h) (Polynomial (Polynomial K))) (hd : 3 ≤ d)
    (hx : ∀ i, (G i).totalDegree ≤ d) (w : L) :
    let H := (2 * d) ^ (4 * (h + 2))
    let M := macaulayMatrix G H (H + d)
    let v := coefficientRow (H + d) (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))
    let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d))
        (Polynomial (Polynomial K)) := Option.elim' v M
    (∃ x : Fin h → L, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0) ↔
      (M.map (Polynomial.eval₂RingHom φ w)).rank < (N.map (Polynomial.eval₂RingHom φ w)).rank := by
  dsimp only
  let H := (2 * d) ^ (4 * (h + 2))
  let ρ := Polynomial.eval₂RingHom φ w
  let F := fun i ↦ map ρ (G i)
  let M := macaulayMatrix F H (H+d)
  let v := coefficientRow (H+d) (1 : MvPolynomial (Fin h) L)
  let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d)) L := Option.elim' v M
  have hm := macaulayMatrix_map ρ G H (H+d)
  have hn : Matrix.map (Option.elim' (coefficientRow (H+d)
      (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))) (macaulayMatrix G H (H+d))
      : Matrix _ _ _) ρ = N := by
    ext (i | i) j
    · change ρ ((1 : MvPolynomial (Fin h) _).coeff j.val) =
        (1 : MvPolynomial (Fin h) L).coeff j.val
      simp [MvPolynomial.coeff_one, apply_ite]
    · exact congrFun (congrFun hm.symm i) j
  rw [hn, ← hm]
  change _ ↔ M.rank < N.rank
  rw [← row_notMem_iff_rank M v]
  have hdeg (i : I) : (F i).totalDegree ≤ d := (Finset.sup_mono (support_map_subset ρ _)).trans (hx i)
  constructor
  · rintro ⟨x, hx⟩ hmem
    have hv (i : I) : aeval x (F i) = 0 := by
      simpa only [aeval_eq_eval, F, ← eval₂_eq_eval_map] using hx i
    have h := aeval_eq_zero_of_row_mem F hdeg 1 (by simp) hmem x hv
    simp at h
  · intro hmem
    obtain ⟨x, hx⟩ := commonZero_of_one_notMem (E := L) F H d hdeg hmem
      (effective_weakCertificateBound L _ hd)
    exact ⟨x, fun i ↦ by simpa only [aeval_eq_eval, F, ← eval₂_eq_eval_map] using hx i⟩

/-- A finite target-value image on the generic fiber has an eliminant over the original
coefficient field with singly exponential degree in both the target and the parameter.
The input equations may include the inverse of a denominator as an auxiliary variable. -/
theorem generic_fiber_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (G : I → MvPolynomial (Fin h) (Polynomial (Polynomial K))) (hd : 3 ≤ d)
    (hx : ∀ i, (G i).totalDegree ≤ d) (hw : ∀ i μ, ((G i).coeff μ).natDegree ≤ 1)
    (ht : ∀ i μ j, (((G i).coeff μ).coeff j).natDegree ≤ e)
    (hfinite : {w : L | ∃ x : Fin h → L, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth h d ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth h d * e) ∧
      ∀ (w : L) (x : Fin h → L), (∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0) →
        Q.eval₂ φ w = 0 := by
  let H := (2 * d) ^ (4 * (h + 2))
  let M := macaulayMatrix G H (H+d)
  let v := coefficientRow (H+d) (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))
  let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d))
      (Polynomial (Polynomial K)) := Option.elim' v M
  have hf : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite :=
    hfinite.subset (fun _ h ↦ (fiber_iff_rank_jump φ G hd hx _).mpr h)
  have hm (i j) : (M i j).natDegree ≤ 1 := by
    rw [show M = macaulayMatrix G H (H+d) from rfl, macaulayMatrix_apply]
    split_ifs <;> simp [hw]
  have he (i j k) : ((M i j).coeff k).natDegree ≤ e := by
    rw [show M = macaulayMatrix G H (H+d) from rfl, macaulayMatrix_apply]
    split_ifs <;> simp [ht]
  obtain ⟨Q, hn, hQ, hQe, hz⟩ := rank_jump_eliminant φ M N hm he hf
  have hcols : Fintype.card (BoundedMonomial h (H+d)) ≤ eliminantWidth h d :=
    card_boundedMonomial_le h (H+d)
  exact ⟨Q, hn, hQ.trans hcols, fun j ↦ (hQe j).trans (Nat.mul_le_mul_right _ hcols),
    fun w x h ↦ hz w ((fiber_iff_rank_jump φ G hd hx w).mp ⟨x, h⟩)⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/BranchChartIndependent.lean
section

/-! # The independent variables of a projective graph chart

The parameter ratios on the chart indexed by `k` contain one redundant coordinate,
equal to one. Replace the `k`th affine coordinate by the zeroth ratio, giving exactly
`h` independent coordinates. Their generic substitution preserves every nonzero
polynomial, which lets the Jacobian equation be used on the actual graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {m : ℕ} {K I : Type*} [Field K]

/-- Order the nonconstant coordinates on the chart where homogeneous coordinate `k` is one. -/
def chartIndex (k : Option (Fin m)) (j : Fin m) : Option (Fin m) :=
  if k = some j then none else some j

/-- Evaluation of any rational relation at a point off its common denominator. -/
theorem specialize_rational_relation (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (p : MvPolynomial I K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) /
      algebraMap _ _ den) p = 0) (z : Fin m → K) (hz : eval z den ≠ 0) :
    eval (fun i => eval z (num i) / eval z den) p = 0 := by
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  let n := p.totalDegree
  let F := clearedSubstitution den num n p
  have hinc := IsFractionRing.injective (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hden : inc den ≠ 0 := (map_ne_zero_iff inc hinc).mpr hd
  have hF : F = 0 := by
    apply hinc
    change inc F = inc 0
    rw [map_zero, ← eval_affineParameter]
    rw [eval_clearedSubstitution (affineParameter m K) (fun i => inc (num i) / inc den) den num
      (fun i => by rw [eval_affineParameter, eval_affineParameter]; exact div_mul_cancel₀ _ hden) p le_rfl,
      hp, zero_mul]
  have he := eval_clearedSubstitution z (fun i => eval z (num i) / eval z den) den num
    (fun i => div_mul_cancel₀ _ hz) p le_rfl
  change eval z F = eval _ p * (eval z den)^n at he
  rw [hF, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hz)

/-- The affine chart coordinates preserve formal polynomial nonvanishing under
the generic parameter substitution. -/
theorem generic_chart_nonzero [Infinite K] (k : Option (Fin m))
    (p : MvPolynomial (Fin m) K) (hp : p ≠ 0) :
    aeval (fun j => homogeneousParameters (Fin m) K (chartIndex k j) /
      homogeneousParameters (Fin m) K k) p ≠ 0 := by
  cases k with
  | none =>
    simp only [chartIndex, reduceCtorEq, ite_false, homogeneousParameters, Option.elim_some,
      Option.elim_none, div_one]
    change aeval (affineParameter m K) p ≠ 0
    rw [eval_affineParameter]
    exact (map_ne_zero_iff (algebraMap _ (ParameterField (Fin m) K)) (IsFractionRing.injective _ _)).mpr hp
  | some k =>
    have hpoint : ∃ z : Fin m → K, eval z (p * X k) ≠ 0 := by
      by_contra! h
      exact mul_ne_zero hp (X_ne_zero k) (MvPolynomial.funext fun z => by simpa using h z)
    obtain ⟨z, hz⟩ := hpoint
    rw [map_mul, eval_X, mul_ne_zero_iff] at hz
    let num (j : Fin m) : MvPolynomial (Fin m) K := if k = j then 1 else X j
    let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
    have hnum (j) : inc (num j) = homogeneousParameters (Fin m) K (chartIndex (some k) j) := by
      by_cases hj : k = j <;> simp [inc, num, chartIndex, homogeneousParameters, hj]
    intro he
    have he' : aeval (fun j => inc (num j) / inc (X k)) p = 0 := by
      simp_rw [hnum]
      exact he
    have hden : eval (chart k z) (X k) ≠ 0 := by simp [chart, hz.2]
    have h := specialize_rational_relation (X k) num (X_ne_zero k) p he' (chart k z) hden
    have eq (j) : eval (chart k z) (num j) / eval (chart k z) (X k) = chart k (chart k z) j := by
      by_cases hj : k = j
      · subst j
        simp [num, chart]
      · simp [num, chart, hj, Ne.symm hj]
    simp_rw [eq] at h
    rw [chart_involutive k z hz.2] at h
    exact hz.1 h

/-- A nonzero exceptional polynomial in the independent chart coordinates is
nonzero in the coordinate algebra of the whole projective graph. -/
theorem graphChart_rename_ne_zero [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (p : MvPolynomial (Fin m) K) (hp : p ≠ 0) :
    graphChartMap Y k (rename (Sum.inl ∘ chartIndex k) p) ≠ 0 := by
  rw [← graphChartAlgHom_toRingHom]
  change aeval (graphValues Y k) (rename (Sum.inl ∘ chartIndex k) p) ≠ 0
  rw [aeval_rename]
  exact generic_chart_nonzero k p hp

end Branch

end BorderVNP
end Computability
end OAI

end
