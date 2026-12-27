-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.CoverLorentzSiteLoad
import Mathlib.Combinatorics.SimpleGraph.Paths
import OAI.Computability.BorderVNP.PackedInitialLayout
import OAI.Computability.BorderVNP.TeamGuard
import OAI.Computability.BorderVNP.CoverFrameQuotientTopology
import OAI.Computability.BorderVNP.CoverLorentzTile
import OAI.Computability.BorderVNP.ParseBatchVerifierConjunction
import OAI.Computability.BorderVNP.ParseBatchVerifierCountRanks
import Mathlib.Data.Fin.Tuple.Sort

-- OAI/Computability/BorderVNP/PackedGridWalks.lean
section

/-! # Realizing host-graph walks as physical cable routes

The ordered vertices of each walk become equality boxes. Its first and last
boxes share the endpoint cell, so those two extra hops never add cross-cell load.
The same visit count controls the private equality records retained in a cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.WalkLayout

open BorderVNP.Crossing BorderVNP.Shortening Finset SimpleGraph
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G : Type} (graph : SimpleGraph G) (place : N.Site → G)
variable (walk : ∀ e : N.Edge, graph.Walk (place (N.src e)) (place (N.dst e)))
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- One inserted equality box for every ordered vertex in the physical route. -/
abbrev routes : N.WireRoutes where
  interior e := (walk e).length + 1
  place e i := position ((walk e).getVert i.val)

/-- Old sites retain their placement. Equality sites are placed at the visited tiles. -/
abbrev cells : (N.subdivide (routes N graph place walk position)).Site → G :=
  Sum.elim place (fun p => (walk p.1).getVert p.2.val)

/-- Each vertex is counted with its multiplicity in the ordered walk. -/
theorem sum_vertex_hits {s t : G} (w : graph.Walk s t) (g : G) :
    (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) = w.support.count g := by
  induction w with
  | @nil u =>
    change (∑ _ : Fin 1, if u = g then 1 else 0) = [u].count g
    rw [Fin.sum_univ_one]
    by_cases hu : u = g <;> simp [hu]
  | @cons x y z h w ih =>
    rw [Walk.length_cons, Fin.sum_univ_succ]
    change (if x = g then 1 else 0) + (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) =
      (x :: w.support).count g
    rw [ih,List.count_cons,add_comm]
    simp

/-- At a fixed cell, the crossing load omits all same-cell wires. -/
private theorem crossing_eq {C : Type} (c : N.Site → C) (v : C) :
    N.crossingLoad c v =
      ∑ e, if c (N.src e) ≠ c (N.dst e) then
        if c (N.src e) = v then N.width e else 0 else 0 := by
  unfold Network.crossingLoad
  symm
  rw [← sum_filter]
  exact sum_subtype _ (fun _ => by simp) _

private abbrev hopSrc (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i⟩)

private abbrev hopDst (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i⟩)

private theorem src_zero (e : N.Edge) : hopSrc N graph place walk position e 0 = place (N.src e) :=
  rfl

private theorem src_succ (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopSrc N graph place walk position e i.succ = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i.succ⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.cases_succ]

private theorem dst_cast (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopDst N graph place walk position e i.castSucc = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i.castSucc⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_castSucc]

private theorem dst_last (e : N.Edge) :
    hopDst N graph place walk position e (Fin.last ((walk e).length+1)) = place (N.dst e) := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,(Fin.last ((walk e).length+1))⟩) =
    cells N graph place walk position (.inl (N.dst e))
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_last]

private theorem dst_zero (e : N.Edge) : hopDst N graph place walk position e 0 = place (N.src e) :=
  (dst_cast N graph place walk position e 0).trans (walk e).getVert_zero

/-- The outgoing cross-cell width is at most the width-weighted number of actual visits. -/
theorem crossingLoad_le (g : G) :
    (N.subdivide (routes N graph place walk position)).crossingLoad
      (cells N graph place walk position) g ≤ ∑ e, N.width e * (walk e).support.count g := by
  rw [crossing_eq]
  erw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  change (∑ i : Fin ((walk e).length+2), if hopSrc N graph place walk position e i ≠
    hopDst N graph place walk position e i then if hopSrc N graph place walk position e i = g then N.width e else 0
    else 0) ≤ _
  rw [Fin.sum_univ_succ, src_zero, dst_zero]
  simp only [ne_self_iff_false,ite_false,zero_add,src_succ]
  apply sum_le_sum
  intro i _
  by_cases hv : (walk e).getVert i.val = g <;> simp [hv]
  split <;> omega

/-- Every actual crossing hop is one edge of the host graph. -/
theorem adjacent (e : (N.subdivide (routes N graph place walk position)).CrossingEdge
    (cells N graph place walk position)) :
    graph.Adj (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src e.val))
      (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst e.val)) := by
  rcases e with ⟨⟨e,i⟩,hc⟩
  change hopSrc N graph place walk position e i ≠ hopDst N graph place walk position e i at hc
  change graph.Adj (hopSrc N graph place walk position e i) (hopDst N graph place walk position e i)
  revert hc
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [src_zero,dst_zero]; simp
  · rw [src_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, dst_last, Fin.val_last, Walk.getVert_length]
      simp
    · rw [Fin.succ_castSucc, dst_cast]
      intro _
      exact (walk e).adj_getVert_succ k.isLt

/-- Public and expanded private equality records use the same visit bound. Every visit
costs one inserted site and two endpoint records of the original cable width. -/
theorem fine_records [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ) (g : G) :
    localRecords (N.subdivide (routes N graph place walk position)) expanded
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0))
        (fun v => cells N graph place walk position v = g) =
    localRecords N expanded prior payload (fun v => place v = g) +
      ∑ e, (1+2*recordCost expanded (N.width e)) * (walk e).support.count g := by
  rw [BorderVNP.Cover.subdivision_records_eq]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : (walk e).getVert i.val = g <;> simp [cells,h]

end Packing.WalkLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridPlacement.lean
section

/-! # Routing a degree-three bit network into a fixed public grid

The integral width bound depends on the endpoint multiplicity, the host diameter
and its site count. The same intermediate choices control the private equality
descriptions and the congestion of all public cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] (place : N.Site → G)
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (k h : ℕ)

/-- A public integer congestion bound shared by all allowed directed neighbor cables. -/
def cableWidth (G : Type) [Fintype G] (k h : ℕ) : ℕ :=
  8*k*(h+1) + Nat.clog 2 (Fintype.card G)

/-- The host and integer parameters determine the cap using only binary lengths. -/
theorem real_bound_le_cableWidth (G : Type) [Fintype G] [Nonempty G] (k h : ℕ) :
    8*(k:ℝ)*(h+1) + Real.log (Fintype.card G) ≤ cableWidth G k h := by
  simp only [cableWidth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  apply add_le_add_right
  let m := Nat.clog 2 (Fintype.card G)
  have hh : (Fintype.card G : ℝ) ≤ (2:ℝ)^m := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card G)
  have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ Real.log ((2:ℝ)^m) := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hh
    _ = m * Real.log 2 := Real.log_pow ..
    _ ≤ m := by simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)

/-- The actual ordered walks, with one common public upper bound on all visit totals. -/
structure Routed where
  /-- Sequence of adjacent host sites for every fine wire. -/
  walk : ∀ e : N.Edge, (CayleyPaths.graph step invStep).Walk (place (N.src e)) (place (N.dst e))
  /-- All inserted boxes at a tile, counting each visit separately. -/
  visits : ∀ g, (∑ e, (walk e).support.count g) ≤ cableWidth G k h

/-- Bounded endpoint multiplicity and the host word diameter suffice to choose all the
private routes simultaneously. The choice requires no table contents or scalar values. -/
theorem exists_routed
    (hs : ∀ g, (univ.filter fun e => place (N.src e) = g).card ≤ k)
    (hd : ∀ g, (univ.filter fun e => place (N.dst e) = g).card ≤ k)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N place step invStep k h) := by
  obtain ⟨walk,hw⟩ := CayleyPaths.exists_walks step invStep (fun e => place (N.src e))
    (fun e => place (N.dst e)) k h hs hd short
  refine ⟨walk,fun g => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  exact (hw g).trans (real_bound_le_cableWidth G k h)

variable {N place step invStep k h} (r : Routed N place step invStep k h)

/-- The physical subdivision used for the exact equality factors in this placement. -/
abbrev wireRoutes := WalkLayout.routes N _ place r.walk position

/-- The private site-to-cell map on all original and inserted equality boxes. -/
abbrev cell := WalkLayout.cells N _ place r.walk position

/-- For a bit network the sum of all crossing widths leaving each cell is bounded by
its total visit count. -/
theorem outgoing_le (unit : ∀ e, N.width e ≤ 1) (g : G) :
    (N.subdivide (wireRoutes position r)).crossingLoad (cell position r) g ≤ cableWidth G k h := by
  apply (WalkLayout.crossingLoad_le N _ place r.walk position g).trans
  apply le_trans _ (r.visits g)
  exact sum_le_sum fun e _ => (Nat.mul_le_mul_right _ (unit e)).trans_eq (one_mul _)

/-- Bounds on private box descriptions can charge each retained original item and at
most five extra records/bit occurrences per route visit (one site and its two one-bit ends). -/
theorem private_records_le [Fintype P] (unit : ∀ e, N.width e ≤ 1)
    (expanded : Bool) (prior payload : N.Site → ℕ) (g : G) :
    localRecords (N.subdivide (wireRoutes position r)) expanded
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun v => cell position r v = g) ≤
    localRecords N expanded prior payload (fun v => place v = g) + 5 * cableWidth G k h := by
  rw [WalkLayout.fine_records]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ e, 5 * (r.walk e).support.count g := by
      apply sum_le_sum
      intro e _
      apply Nat.mul_le_mul_right
      have hu := unit e
      cases expanded with
      | false => simp [recordCost]
      | true => simp [recordCost]; omega
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (r.visits g)

variable [Fintype J]
include r

/-- The fine routed network is realized on exactly the public equal-width grid. All
private choices occur inside its site tables. -/
theorem exists_tables {R : Type*} [CommSemiring R] (unit : ∀ e, N.width e ≤ 1) (table : N.Tables R) :
    ∃ t : (N.cayleyGrid place position step (cableWidth G k h)).Tables R,
      ∀ x, (N.cayleyGrid place position step (cableWidth G k h)).value t x = N.value table x := by
  have near (e : (N.subdivide (wireRoutes position r)).CrossingEdge (cell position r)) :=
    (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2
  exact N.exists_grid_of_routes position step (cableWidth G k h) table (wireRoutes position r)
    (cell position r) near (outgoing_le position r unit)

/-- The bottom pack on the fixed grid computes the original `b` independent batches
on the same numbered external slots. Only the internal cable widths grow by `b`. -/
theorem exists_bottom_bundle {R : Type*} [CommSemiring R] (unit : ∀ e, N.width e ≤ 1)
    (table : N.Tables R) (b : ℕ) :
    ∃ t : (N.cayleyGrid place position step (cableWidth G k h)).Tables R,
      let M := N.cayleyGrid place position step (cableWidth G k h)
      (Pack.mk (M.repeatGrid b) (M.repeatTables b t)).tensor =
        (parallelPacks (fun _ : Fin b => (⟨N,table⟩ : ValuedPack R D bits))).tensor := by
  obtain ⟨t,ht⟩ := exists_tables position r unit table
  refine ⟨t,?_⟩
  funext x
  exact ((N.cayleyGrid place position step (cableWidth G k h)).value_repeatGrid b t x).trans
    ((prod_congr rfl fun i _ => ht (fun p => x (i,p))).trans
      (Network.parallel_value (fun _ : Fin b => N) (fun _ => table) x).symm)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridInitial.lean
section

/-! # Ordered initial placement of the actual bit network

Each input leaf keeps its input ordinal. Other vertices cycle through the cells.
A tile thus sees only the incidences of its two bounded blocks, and the resulting
private routing realizes the public Cayley grid without changing its port numbering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Packing.GridPlacement Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The physical fine sites other than the attached external leaves. -/
abbrev OtherSite := {v : N.Site // v ∉ Set.range N.attach}

/-- Number the distinct input leaves in the prescribed order and then the other sites. -/
noncomputable def siteOrder {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) :
    N.Site ≃ Fin n ⊕ Fin (Fintype.card N.OtherSite) :=
  (Equiv.Set.sumCompl (Set.range N.attach)).symm.trans
    (((Equiv.ofInjective N.attach inject).symm.trans input).sumCongr (Fintype.equivFin _))

/-- The leaf numbering on each external port is exactly its specified public ordinal. -/
theorem siteOrder_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach) (p : P) :
    N.siteOrder input inject (N.attach p) = Sum.inl (input p) := by
  simp [siteOrder,Equiv.Set.sumCompl_symm_apply_of_mem]

variable {G : Type} [Group G] [Fintype G]

/-- Public block placement for the fine sites after choosing the external and tile orders. -/
noncomputable def initialPlace {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
    (N.siteOrder input inject v)).1)

/-- The public leaf slots are consecutive blocks in the given input order. -/
theorem initialPlace_attach {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (p : P) :
    N.initialPlace input inject order (N.attach p) =
      order ((leafSlot (Fintype.card_pos (α := G)) n (input p)).1) := by
  rw [initialPlace,siteOrder_attach]; rfl

/-- Each endpoint multiplicity is at most three times the two block capacities at a tile. -/
noncomputable def initialLoad {n : ℕ} (_ : P ≃ Fin n) (G : Type) [Fintype G] :=
  3 * (blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G))

/-- A bit network with distinct external leaves and internal degree at most three has
the required physical routing after the external leaf slots have been fixed. -/
theorem routed_initial {J : Type} (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)
    {n h : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.initialPlace input inject order) step invStep (N.initialLoad input G) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.siteOrder input inject
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    simpa only [← Equiv.eq_symm_apply] using degree (idx.symm v)
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.initialPlace input inject order
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e), fun g => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route
    step invStep p left right e (mid e) g))
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (N.initialLoad input G) h)
  simp only [initialLoad,Nat.cast_add,Nat.cast_one]
  rfl

end Crossing.Network

namespace ParseBatch.Layout

open Finset
open scoped Classical
variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)

/-- Distinct public input pins of the fanout network occupy distinct leaf sites. -/
theorem distinct_input_leaves : Function.Injective L.network.attach :=
  fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))

/-- The sum of source and destination counts includes both ends of loops and is bounded
by the degree bound that also charges external pins. -/
theorem internal_degree (v : L.Site) :
    (univ.filter fun e => L.network.src e = v).card + (univ.filter fun e => L.network.dst e = v).card ≤
      (univ.filter fun e => L.incident e = v).card := by
  simp only [card_eq_sum_ones,sum_filter]
  change _ ≤ ∑ e : X ⊕ (L.Edge × Bool), if L.incident e = v then 1 else 0
  conv_rhs => rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right (fun e : L.Edge × Bool => if L.incident (.inr e) = v then 1 else 0), Fintype.sum_bool]
  simp only [incident,Bool.false_eq_true,ite_false,ite_true]
  omega

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridPublic.lean
section

/-! # A public width and topology independent of the batch network

The public input ordinal fixes each external leaf's tile. A vertex budget suffices
to select a common capacity for all neighbor cables and all batch realizations
of this size, including networks with different private vertex counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable {n : ℕ} (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public endpoint-multiplicity budget depending only on the number of slots, the
host size and a common upper bound on the number of fine vertices. -/
def endpointBudget (n s V : ℕ) := 3 * (blockWidth n V + blockWidth s V)

/-- The public grid and external port directory are reconstructed without a fine
network, a choice of private routes, or any of its table entries. -/
def publicGrid (bits : P → ℕ) (s h : ℕ) : Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget n s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) n (input p)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach)

/-- The upper bound on the number of fine sites covers the actual number of internal
sites, including when some public blocks are empty. -/
theorem initialLoad_le {s : ℕ} (hv : Fintype.card N.Site ≤ s) :
    N.initialLoad input G ≤ endpointBudget n s (Fintype.card G) := by
  have ht := (Fintype.card_le_of_injective (fun x : N.OtherSite => x.val) Subtype.val_injective).trans hv
  have hh := (gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l ht
  exact Nat.mul_le_mul_left 3 (Nat.add_le_add_left hh _)

omit [Fintype J] in
/-- The private routing certifies the prescribed public cap even when its fine network
uses fewer sites than allowed by the public vertex budget. -/
theorem routed_public (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.initialPlace input inject order) step invStep
      (endpointBudget n s (Fintype.card G)) h) := by
  obtain ⟨r⟩ := N.routed_initial step invStep input inject order degree short
  refine ⟨r.walk,fun g => (r.visits g).trans ?_⟩
  have hh := initialLoad_le (G := G) input N hv
  unfold cableWidth
  gcongr

/-- Exposing just the canonical neighbor and leaf names gives exactly this public
layout. Only the private site tables depend on the actual fine circuit. -/
theorem grid_eq_public (s h : ℕ) :
    N.cayleyGrid (N.initialPlace input inject order) position step
      (cableWidth G (endpointBudget n s (Fintype.card G)) h) =
        publicGrid position step input order bits s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGrid
  congr 1
  funext p
  exact N.initialPlace_attach input inject order p

include inject in
/-- Any bounded-volume degree-three bit network is realized on the common public grid.
One local table per cell works simultaneously for every external input. -/
theorem public_tables {R : Type*} [CommSemiring R] (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)
    {s h : ℕ} (hv : Fintype.card N.Site ≤ s) (unit : ∀ e, N.width e ≤ 1)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) (table : N.Tables R) :
    ∃ t : (publicGrid position step input order bits s h).Tables R, ∀ x,
      (publicGrid position step input order bits s h).value t x = N.value table x := by
  obtain ⟨r⟩ := routed_public step input order N inject invStep hv degree short
  rw [← grid_eq_public position step input order N inject]
  exact exists_tables position r unit table

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSlots.lean
section

/-! # The paper's padded block width for the live external slots

The prewired tensor exposes only literal, exterior-link and pin positions. Nevertheless
the block width is computed from the full processor-slot budget `r*n`. Embedding the
live ordinals as an initial segment leaves the unused positions empty. In particular
it introduces neither new graph vertices nor artificial external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- Live leaves occupy the first `n` positions of the public slot space. The remaining
vertices retain their private internal numbering. -/
noncomputable def slotIndex : N.Site ↪ Fin slots ⊕ Fin (Fintype.card N.OtherSite) :=
  (N.siteOrder input inject).toEmbedding.trans
    ((Fin.castLEEmb fit).sumMap (Function.Embedding.refl _))

/-- Actual cell of each fine site using the paper's prescribed number of slots. -/
noncomputable def slotPlace (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite)
    (N.slotIndex input inject slots fit v)).1)

/-- For every live port, the public slot address uses the full block width
`ceil(slots / card G)` and the original live ordinal. -/
theorem slotPlace_attach (p : P) :
    N.slotPlace input inject order slots fit (N.attach p) =
      order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1 := by
  unfold slotPlace slotIndex
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,siteOrder_attach]
  rfl

end Crossing.Network

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G J : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public host with the exact paper block width, including empty positions at its end. -/
def publicGridSlots [Fintype J] (bits : P → ℕ) (slots : ℕ) (fit : n ≤ slots) (s h : ℕ) :
    Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget slots s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach) (slots : ℕ) (fit : n ≤ slots)

/-- A sparse initial segment of live leaves has exactly the same route guarantee as
the full initial slot layout. The vertex budget also bounds all nonleaf blocks. -/
theorem routed_public_slots (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.slotIndex input inject slots fit
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    by_cases used : v ∈ Set.range idx
    · obtain ⟨w,rfl⟩ := used
      simpa only [idx.injective.eq_iff] using degree w
    · have missing (w : N.Site) : idx w ≠ v := fun eq => used ⟨w,eq⟩
      simp [missing]
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.slotPlace input inject order slots fit
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e),fun g => ?_⟩
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  have hcap : 3*(blockWidth slots (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G)) ≤
      endpointBudget slots s (Fintype.card G) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route step invStep p left right e (mid e) g)).trans
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (endpointBudget slots s (Fintype.card G)) h)
  simp only [Nat.cast_add,Nat.cast_one]
  gcongr

/-- The final geometry, port directory and neighbor widths have precisely their
publicly prescribed values after all the choices of private paths. -/
theorem grid_eq_public_slots [Fintype J] (s h : ℕ) :
    N.cayleyGrid (N.slotPlace input inject order slots fit) position step
      (cableWidth G (endpointBudget slots s (Fintype.card G)) h) =
        publicGridSlots position step input order bits slots fit s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGridSlots
  congr 1
  funext p
  exact N.slotPlace_attach input inject order slots fit p

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridLocalBounds.lean
section

/-! # Expanded private items per initial grid cell

The original box and its bounded-degree ends cost a constant per fine vertex apart
from its supplied private table description. Each additional routing visit contributes
at most five more expanded items. The public topology charges one descriptor per
directed cable end regardless of the private use of that channel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

private theorem testedWidth_const {E : Type*} [Fintype E] (w : ℕ) (test : E → Prop) :
    testedWidth (fun _ : E => w) test = (univ.filter test).card * w := by
  unfold testedWidth
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  rfl

private theorem testedWidth_le {E : Type*} [Fintype E] (w : E → ℕ) (test : E → Prop) (cap : ℕ)
    (hw : ∀ e, w e ≤ cap) :
    testedWidth w test ≤ (univ.filter test).card * cap := by
  rw [← testedWidth_const]
  apply sum_le_sum
  intro e _
  by_cases hh : test e <;> simp [hh,hw]

/-- A single fine site has at most three wire ends and one external bit port. Its
own box and the payload of its table are charged in the expanded count. -/
theorem fine_site_records [Fintype P] (degree : ∀ v, (univ.filter fun e => N.src e = v).card +
    (univ.filter fun e => N.dst e = v).card ≤ 3) (unit : ∀ e, N.width e ≤ 1)
    (external : ∀ p, bits p ≤ 1) (distinct : Function.Injective N.attach)
    (expanded : Bool) (payload : N.Site → ℕ) (v : N.Site) :
    localRecords N expanded (fun _ => 0) payload (· = v) ≤ 9 + payload v := by
  unfold localRecords
  have hcost {w : ℕ} (hw : w ≤ 1) : recordCost expanded w ≤ 2 := by
    cases expanded with
    | false => simp [recordCost]
    | true => simp [recordCost]; omega
  have hs := testedWidth_le (fun e => recordCost expanded (N.width e)) (fun e => N.src e = v) 2
    (fun e => hcost (unit e))
  have hd := testedWidth_le (fun e => recordCost expanded (N.width e)) (fun e => N.dst e = v) 2
    (fun e => hcost (unit e))
  have hp := testedWidth_le (fun p => recordCost expanded (bits p)) (fun p => N.attach p = v) 2
    (fun p => hcost (external p))
  have h1 : (univ.filter fun p => N.attach p = v).card ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb => distinct ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hb : testedWidth (fun i => boxCost expanded 0 (payload i)) (· = v) ≤ 1+payload v := by
    simp [testedWidth,boxCost,recordCost]
    cases expanded <;> simp
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb hs) hd) hp).trans
  have hv := degree v
  omega

/-- The leaf block and the evenly distributed internal sites bound the number of
actual original fine vertices in a cell. -/
theorem occupancy_initial {G : Type} [Group G] [Fintype G] {n : ℕ} (input : P ≃ Fin n)
    (distinct : Function.Injective N.attach) (order : Fin (Fintype.card G) ≃ G) (g : G) :
    (univ.filter fun v => N.initialPlace input distinct order v = g).card ≤
      blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G) := by
  let ix := N.siteOrder input distinct
  let addr := initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
  have he : (univ.filter fun v => N.initialPlace input distinct order v = g).card =
      (univ.filter fun v => (addr v).1 = order.symm g).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [← ix.sum_comp (fun a => if (addr a).1 = order.symm g then (1:ℕ) else 0)]
    apply sum_congr rfl
    intro v _
    simp [Network.initialPlace,addr,ix,← Equiv.eq_symm_apply]
  exact he.trans_le (initial_occupancy (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite) _)

/-- With private table payloads of size at most `w`, the original records cost at most
`9+w` per fine site in the two blocks that were allocated to the cell. -/
theorem original_cell_records [Fintype P] {G : Type} [Group G] [Fintype G] {n : ℕ} (input : P ≃ Fin n)
    (distinct : Function.Injective N.attach) (order : Fin (Fintype.card G) ≃ G) (g : G)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (unit : ∀ e, N.width e ≤ 1) (external : ∀ p, bits p ≤ 1)
    (expanded : Bool) (payload : N.Site → ℕ) {w : ℕ} (hw : ∀ v, payload v ≤ w) :
    localRecords N expanded (fun _ => 0) payload (fun v => N.initialPlace input distinct order v = g) ≤
      (blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G))*(9+w) := by
  let S := univ.filter fun v => N.initialPlace input distinct order v = g
  have he : (fun v => N.initialPlace input distinct order v = g) = (fun v => id v ∈ S) := by
    funext v; simp [S]
  rw [he,localRecords_near]
  calc
    _ ≤ ∑ _v ∈ S, (9+w) := by
      apply sum_le_sum
      intro v _
      exact (fine_site_records N degree unit external distinct expanded payload v).trans
        (Nat.add_le_add_left (hw v) _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      convert! occupancy_initial N input distinct order g using 2
      congr 2
      exact Subsingleton.elim _ _

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalInitialGridRouted.lean
section

/-! # The tagged grid chosen by the ordered route placement

The hidden variables belong to the routed fine network, including its inserted
equality boxes. Public vertex identifiers and channels are the Cayley placement
of Proposition 7.2, with its certified congestion width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)

/-- A fine hidden assignment in each *actual routed* private box. -/
abbrev PrivateAssignments :=
  ∀ i, (N.subdivide (wireRoutes position r)).InsideAssignment (cell position r) i

/-- Channel numbering and the congestion certificate used by the placed grid. -/
noncomputable def routedPacking :
    ((N.subdivide (wireRoutes position r)).cellNetwork (cell position r) position).ChannelPacking
      (fun q : G × J => q.1) (fun q => q.1 * step q.2) (cableWidth G k h) :=
  (N.subdivide (wireRoutes position r)).cayleyPacking (cell position r) position step _
    (fun e => (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2)
    (outgoing_le position r unit)

variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)

/-- Each fixed private assignment gives one tagged grid table. -/
noncomputable def privateGridTags (tags : N.Tables (Entry Param Gadget)) (z : PrivateAssignments position r) :
    (N.cayleyGrid place position step (cableWidth G k h)).Tables (Entry Param Gadget) :=
  conditionedGridTags (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) z

/-- The placement supplies the true coarse owners and fine selected bits. -/
noncomputable def privateGridWords (z : PrivateAssignments position r) :
    PowerWords Team Param Gadget b (N.cayleyGrid place position step (cableWidth G k h))
      (privateGridTags position r unit tags z) :=
  ((sites.subdivision (wireRoutes position r)).toWords).gridWords (cell position r) position z
    (routedPacking position r unit)

/-- The public owner of each original occurrence is precisely its selected placement cell. -/
theorem privateGridWords_site (z : PrivateAssignments position r) (w : PowerSlot Team Param b) :
    (privateGridWords position r unit sites z).site w = place (sites.site w) := rfl

variable [CommSemiring E] (values : Gadget → E)

omit [Fintype Param] in
private theorem interpret_subdivide (routes : N.WireRoutes) (v : (N.subdivide routes).Site) (a x) :
    interpret values (N.subdivideTables routes tags v a x) =
      N.subdivideTables routes (fun i z y => interpret values (tags i z y)) v a x := by
  rcases v with old | new
  · rfl
  · simp only [Network.subdivideTables]
    split <;> simp

omit [Fintype Param] in
/-- Summing the conditioned private tables on the real public grid recovers
the fine contraction, including every equality introduced along the private routes. -/
theorem sum_privateGrid_value (x : Ports bits) :
    (∑ z : PrivateAssignments position r, (N.cayleyGrid place position step (cableWidth G k h)).value
      (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) x) =
      N.value (fun v a y => interpret values (tags v a y)) x := by
  have hs := sum_conditioned_grid_value (cell position r) position (routedPacking position r unit)
    (N.subdivideTables (wireRoutes position r) tags) values x
  simp_rw [interpret_subdivide] at hs
  exact hs.trans (N.value_subdivide (wireRoutes position r) _ x)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalInitialGridBundle.lean
section

/-! # The initial repeated public grid of the shortening history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)
    {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)
    {copies : ℕ} (z : Fin copies → PrivateAssignments position r)

/-- A separate hidden fine assignment in each slice of the repeated public grid.
Each copy retains all its original unary occurrences. -/
noncomputable def privateBundleWords :
    PowerWords (Fin copies × Team) Param Gadget b
      ((N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies)
      (repeatedTags (fun i => privateGridTags position r unit tags (z i))) :=
  PowerWords.repeated _ fun i => privateGridWords position r unit sites (z i)

/-- The public cell of a fine unary occurrence is the same on every grid slice. -/
theorem privateBundleWords_site (w : PowerSlot (Fin copies × Team) Param b) :
    (privateBundleWords position r unit sites z).site w = place (sites.site (w.1.2,w.2)) := rfl

omit [Fintype Param] in
/-- The complete bottom bundle sums one hidden assignment per copy, on top
of its public repeated-width cable words, to recover the exact product of
the fine batch tensors on all copy-indexed external ports. -/
theorem sum_privateBundle_value [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun p : Fin copies × P => bits p.2)) :
    (∑ z : Fin copies → PrivateAssignments position r,
      ((N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies).value
        (fun v a y => interpret values (repeatedTags (fun i => privateGridTags position r unit tags (z i)) v a y)) x) =
      ∏ i, N.value (fun v a y => interpret values (tags v a y)) (fun p => x (i,p)) := by
  simp_rw [value_repeatedTags]
  symm
  calc
    _ = ∏ i, ∑ z : PrivateAssignments position r,
        (N.cayleyGrid place position step (cableWidth G k h)).value
          (fun v a y => interpret values (privateGridTags position r unit tags z v a y)) (fun p => x (i,p)) :=
      Finset.prod_congr rfl fun _ _ => (sum_privateGrid_value position r unit values _).symm
    _ = _ := Fintype.prod_sum _

include r unit sites in
/-- The seed of the packing history with its finite hidden term type. Its
local tags serve in every coefficient ring and for every external input. -/
theorem exists_privateBundle_terms (copies : ℕ) :
    let M := (N.cayleyGrid place position step (cableWidth G k h)).repeatGrid copies
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Team) Param Gadget b M (term z))) ∧
      ∀ (E : Type*) [CommSemiring E] (values : Gadget → E) (x : Ports (fun p : Fin copies × P => bits p.2)),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) x) =
          ∏ i, N.value (fun v a y => interpret values (tags v a y)) (fun p => x (i,p)) := by
  refine ⟨Fin copies → PrivateAssignments position r, inferInstance,
    fun z => repeatedTags (fun i => privateGridTags position r unit tags (z i)), ?_, ?_⟩
  · exact fun z => ⟨privateBundleWords position r unit sites z⟩
  · intro E _ values x
    have hh := sum_privateBundle_value (tags := tags) position r unit values x
    exact (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans hh

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridSlotBounds.lean
section

/-! # Counting the sites retained in the paper's padded initial slots

A live input occupies just one slot in its public block, and each internal site has a
different position in its internal block. A route adds one fine site per ordered visit.
The one-copy directory therefore has at most the two block capacities plus the public
congestion width many fine factors, independently of how the private routes were chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- The public upper vertex budget and the slot budget bound the actual number of old
sites in every padded block. -/
theorem occupancy_slots {s : ℕ} (hv : Fintype.card N.Site ≤ s) (g : G) :
    (univ.filter fun v => N.slotPlace input inject order slots fit v = g).card ≤
      blockWidth slots (Fintype.card G) + blockWidth s (Fintype.card G) := by
  let addr := (N.slotIndex input inject slots fit).trans
    (initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite))
  let offset (v : {v : N.Site // N.slotPlace input inject order slots fit v = g}) := (addr v.val).2
  have hi : Function.Injective offset := by
    intro a b he
    exact Subtype.ext (addr.injective (Prod.ext (order.injective (a.property.trans b.property.symm)) he))
  have hcard := Fintype.card_le_of_injective offset hi
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  apply le_trans _ (Nat.add_le_add_left ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  simp only [Fintype.card_subtype,Fintype.card_sum,Fintype.card_fin] at hcard
  convert! hcard using 2
  simp only [blockWidth,Network.OtherSite,Fintype.card_subtype]


variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹}
variable {place : N.Site → G} {k h : ℕ} (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (r : Routed N place step invStep k h)

/-- The number of fine factors stored in a routed cell is the number of original sites
there plus the exact number of added equality sites along all the ordered walks. -/
theorem routed_site_count (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // cell position r v = g} =
      (univ.filter fun v => place v = g).card + ∑ e, (r.walk e).support.count g := by
  rw [Fintype.card_subtype]
  simp only [card_eq_sum_ones,sum_filter]
  erw [Fintype.sum_sum_type]
  congr 1
  erw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  exact WalkLayout.sum_vertex_hits _ (r.walk e) g

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochNeighbors.lean
section

/-!
# Uniformly bounded neighborhoods for the concrete output midpoints

The same finite list of relative deck moves works on every sufficiently deep
level. A source and destination within a fixed radius have tile addresses
related by one such move per surface factor. In particular, expanding a seed
into its actual paid profile changes the tile concentration by a bounded
factor independent of the number of tiles and of the wire widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover Shortening Crossing Finset
open scoped Classical

variable {I T B : Type*} [Fintype I] [Group T] [Fintype T] [Fintype B]

/-- Donor addresses for an output tile: all relative bins of any tile that can
reach the output by one of the finite list of local moves. -/
noncomputable def donorNeighbors (moves : Finset T) (o : T) : Finset (T × B) :=
  (moves.image (fun m => o*m⁻¹)) ×ˢ Finset.univ

omit [Fintype T] in
/-- The number of eligible donor addresses is uniform in the output tile. -/
theorem donorNeighbors_card (moves : Finset T) (o : T) :
    (donorNeighbors (B := B) moves o).card ≤ moves.card * Fintype.card B := by
  rw [donorNeighbors, card_product, card_univ]
  exact Nat.mul_le_mul_right _ card_image_le

omit [Fintype T] in
/-- A local move puts the donor in the destination's bounded list. -/
theorem mem_donorNeighbors (moves : Finset T) {m : T} (hm : m ∈ moves) {a : T × B} {o : T}
    (ho : o = a.1*m) : a ∈ donorNeighbors moves o :=
  mem_product.mpr ⟨mem_image.mpr ⟨m,hm,by rw [ho,mul_inv_cancel_right]⟩,mem_univ _⟩

/-- Each donor can enter at most one output tile per move. -/
theorem donorNeighbors_fanOut (moves : Finset T) (a : T × B) :
    (univ.filter fun o => a ∈ donorNeighbors moves o).card ≤ moves.card := by
  apply (card_le_card (t := moves.image (fun m => a.1*m)) ?_).trans card_image_le
  intro o ho
  obtain ⟨m,hm,ha⟩ := mem_image.mp (mem_product.mp (mem_filter.mp ho).2).1
  exact mem_image.mpr ⟨m,hm,by rw [← ha,inv_mul_cancel_right]⟩

variable {d : ℕ}

/-- The tile name of a position in the product quotient. -/
noncomputable def productTileName (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

/-- A single multiplicity bound works for the tile names of all nearby point
pairs in every cover, including product directions with zero components. -/
theorem exists_local_deck_moves (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ moves : Finset (I → Deck (d+1)), moves.card ≤ M ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
        ∃ m ∈ moves, productTileName d y = productTileName d x * m := by
  classical
  obtain ⟨_,base,_,_,h⟩ := finite_rounding_moves ρ
  refine ⟨base.card ^ Fintype.card I, ?_⟩
  intro d
  let project (f : I → ↥base) (i : I) : Deck (d+1) := ((f i).val : Deck (d+1))
  let moves := univ.image project
  refine ⟨moves,?_,?_⟩
  · exact card_image_le.trans (by simp)
  · intro x y hxy
    choose m hm he using fun i => h d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy)
    let f (i : I) : ↥base := ⟨m i,hm i⟩
    exact ⟨project f,mem_image_of_mem _ (mem_univ f),funext he⟩

variable {D : ℕ}

/-- Every inserted site, including local selector boxes, lies within one
radius of the representative crossing center in the lifted hyperbolic host. -/
theorem SeedChart.dist_atSite_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) : dist (c.atSite z) c.center ≤ c.radius := by
  rw [show c.center = shiftTo c.center (productChart 0) from (shiftTo_chart_zero _).symm]
  change dist (shiftTo c.center (productChart (c.radius • c.axes z)))
    (shiftTo c.center (productChart 0)) ≤ _
  rw [(shiftTo_isometry _).dist_eq]
  apply (productChart_dist_le _ _).trans
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,c.axes.norm_map]
  exact mul_le_of_le_one_right hr hz

/-- The intended geodesic terminal is exactly one radius from the seed center. -/
theorem SeedChart.dist_atTerminal_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (p : Fin D × Bool) : dist (c.atTerminal p) c.center = c.radius := by
  have h0 (u : PiLp 2 (fun _ : I => ℂ)) : productLine u 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (u i)) (0 * ‖u i‖) = tangentChart 0
    simp [tangentLine]
  let v := c.axes (antipodalPosition p)
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖antipodalPosition p‖ from c.axes.norm_map _]
    rcases p with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
  calc
    _ = dist (shiftTo c.center (productLine v c.radius)) (shiftTo c.center (productLine v 0)) := by
      rw [h0,shiftTo_chart_zero]; rfl
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,sub_zero,abs_of_nonneg hr,hv,mul_one]

/-- A midpoint of a new quotient cable stays within a bounded neighborhood
when both endpoints are near the representative. This needs only the two
actual endpoint distances; the network may have cycles winding in the quotient. -/
theorem midpoint_near_center {Q : Type*} [PseudoMetricSpace Q] {a b o mid : Q}
    {r err : ℝ} (ha : dist a o ≤ r) (hb : dist b o ≤ r+err)
    (hm : dist mid a ≤ dist a b / 2) :
    dist mid o ≤ 2*r + err/2 := by
  have htriangle := dist_triangle a o b
  rw [dist_comm o b] at htriangle
  linarith only [dist_triangle mid a o, htriangle,ha,hb,hm]

end Epoch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CoverLorentzSiteIncidence.lean
section

/-!
# Incidence concentration for the actual geodesic catalog

The old site count charges each original active wire at both ends. The
subdivided segment count charges each oriented hop once, in the tile of its
midpoint. The normalized ℓ² concentration of these actual counts grows by at
most the size of the fixed subdivision catalog.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Crossing BorderVNP.Shortening Finset
open scoped Classical

variable {I : Type*} [Fintype I] {d D : ℕ} {L h : ℝ} {P R : Type*} {bits : P → ℕ}
  {p : Pack D P bits R} (r : SiteRoutes p I d L)

/-- The active wire indices, preserving distinct cables between the same two sites. -/
abbrev Active := {e : p.layout.Edge // r.active e}

/-- Width of the physical active wires incident at each site, counting both ends. -/
noncomputable def incidence (b : I → Deck (d+1)) : ℝ :=
  (∑ e : r.Active, if r.sourceAddress e.val = b then (p.layout.width e.val : ℝ) else 0) +
  ∑ e : r.Active, if reduceMove d (r.origin (p.layout.dst e.val)) = b then (p.layout.width e.val : ℝ) else 0

/-- The actual quotient tile of an oriented subsegment's midpoint. -/
noncomputable def segmentAddress (hh : 0 < h) (e : r.Active) (j : Fin (hopCount L h)) : I → Deck (d+1) :=
  productAddress d (productProjection (d+1) (translatePoint (r.origin (p.layout.src e.val))
    (framedHop hh (r.step e.val e.property,j)).center))

/-- Width of the subdivided segments binned by their actual geometric midpoint tiles. -/
noncomputable def midpointBits (hh : 0 < h) (b : I → Deck (d+1)) : ℝ :=
  ∑ e : r.Active, ∑ j : Fin (hopCount L h), if r.segmentAddress hh e j = b then (p.layout.width e.val : ℝ) else 0

/-- The initial `X` in the midpoint metric is bounded by the catalog size times the initial
`Xsite`. Both expressions use exactly the same level's tile-count normalization. -/
theorem initial_midpoint_concentration (hh : 0 < h) :
    Real.sqrt (Fintype.card (I → Deck (d+1))) * Real.sqrt (∑ b, (r.midpointBits hh b)^2) ≤
      Fintype.card (Hop I L h) * (Real.sqrt (Fintype.card (I → Deck (d+1))) *
        Real.sqrt (∑ b, (r.incidence b)^2)) := by
  classical
  let start (e : r.Active) := r.sourceAddress e.val
  let kind (e : r.Active) := r.step e.val e.property
  let w (e : r.Active) : ℝ := p.layout.width e.val
  let rows := sourceRows start kind w
  let offset (t : Hop I L h) := reduceMove d (centerCarry hh t)
  have hp : ∀ a s, 0 ≤ rows a s := sourceRows_nonneg start kind (fun e => Nat.cast_nonneg _)
  have hb (b : I → Deck (d+1)) : r.midpointBits hh b = slotMass rows offset b := by
    unfold midpointBits
    change _ = slotMass (sourceRows start kind w) offset b
    rw [slotMass_rows]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro j _
    have haddr : r.segmentAddress hh e j = start e * offset (kind e,j) := centerAddress _ _ _ _
    rw [haddr]
  have hsrc (a : I → Deck (d+1)) : sourceMass rows a ≤ r.incidence a := by
    change sourceMass (sourceRows start kind w) a ≤ _
    rw [sourceMass_rows]
    unfold incidence
    apply le_add_of_nonneg_right
    exact sum_nonneg (fun e _ => by split_ifs <;> positivity)
  have henergy := slotMass_energy rows offset hp
  have he : (∑ a, sourceMass rows a^2) ≤ ∑ a, r.incidence a^2 :=
    sum_le_sum (fun a _ => pow_le_pow_left₀ (sum_nonneg (fun s _ => hp a s)) (hsrc a) 2)
  have hz := Real.sqrt_le_sqrt (henergy.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)] at hz
  simp_rw [hb]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierCountEquations.lean
section

/-! # Recovering occurrence counts from all sorted marker ranks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

/-- When the ranks are the true positions of the sorted end markers, their arithmetic
equations determine the histogram uniquely, including keys with no occurrences. -/
theorem rankEquations_markerRank_iff {U : Type*} [Fintype U] {k : ℕ}
    (label : U → Fin k) (count : Fin k → ℕ) :
    RankEquations (markerRank label) count ↔ count = useCount label := by
  cases k with
  | zero =>
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
  | succ k =>
    rw [rankEquations_succ_iff]
    simp only [markerRank_zero, markerRank_succ, Nat.add_left_cancel_iff]
    constructor
    · rintro ⟨h₀, hs⟩
      funext i
      exact Fin.cases h₀.symm (fun j => (hs j).symm) i
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVerifierCountWords.lean
section

/-! # Binary sort keys for use rows and end markers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- The standard numerical enumeration of fixed-width, most-significant-first words. -/
noncomputable def numberWords (w : ℕ) : (Fin w → Bool) ≃ Fin (2^w) :=
  Equiv.ofBijective (fun v => ⟨value v, value_lt v⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => value_injective w (congrArg Fin.val e), by simp⟩

@[simp] theorem value_encode {w : ℕ} (i : Fin (2^w)) :
    value ((numberWords w).symm i) = i.val :=
  congrArg Fin.val ((numberWords w).apply_symm_apply i)

private def cat {T : Type*} {w : ℕ} : {a : ℕ} → (Fin a → T) → (Fin w → T) → Fin (w+a) → T
  | 0, _, tail => tail
  | _+1, head, tail => Fin.cons (head 0) (cat (fun i => head i.succ) tail)

private theorem value_cat {a w : ℕ} (v : Fin a → Bool) (t : Fin w → Bool) :
    value (cat v t) = value v * 2^w + value t := by
  induction a with
  | zero => simp [value, cat]
  | succ a ih =>
    simp only [value, cat, Fin.cons_zero, Fin.cons_succ]
    change (v 0).toNat * 2^(w+a) + value (cat (fun i => v i.succ) t) = _
    rw [ih, pow_add]; ring

private def suffix {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, i => i
  | a+1, i => (suffix a i).succ

private theorem cat_suffix {T : Type*} {a w : ℕ} (v : Fin a → T) (t : Fin w → T) (j : Fin w) :
    cat v t (suffix a j) = t j := by
  induction a with
  | zero => rfl
  | succ a ih => simpa [cat, suffix] using ih (fun i => v i.succ)

private theorem cat_map {T E : Type*} (f : T → E) {a w : ℕ} (v : Fin a → T) (t : Fin w → T) :
    f ∘ cat v t = cat (f ∘ v) (f ∘ t) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [cat, Function.comp_def] using congrFun (ih (fun i => v i.succ)) j

/-- Padding tag, parameter label, end-marker tag, and claimed sorted position. -/
def word {T : Type*} {a b : ℕ} (pad : T) (label : Fin a → T) (endTag : T) (pos : Fin b → T) :
    Fin ((b+1+a)+1) → T := Fin.cons pad (cat label (Fin.cons endTag pos))

/-- The end marker bit sits just after the label. -/
def tagPin (a b : ℕ) : Fin ((b+1+a)+1) := (suffix a (0 : Fin (b+1))).succ

/-- Payload bits carry the candidate position within the complete sorted array. -/
def positionPin (a b : ℕ) (j : Fin b) : Fin ((b+1+a)+1) := (suffix a j.succ).succ

@[simp] theorem word_tag {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T) (v : Fin b → T) :
    word p l m v (tagPin a b) = m := by simp [word, tagPin, cat_suffix]

@[simp] theorem word_position {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T)
    (v : Fin b → T) (j : Fin b) : word p l m v (positionPin a b j) = v j := by
  simp [word, positionPin, cat_suffix]

/-- Reading a symbolic record through a pin assignment reads each of its fields. -/
theorem word_map {T E : Type*} (f : T → E) {a b : ℕ} (p : T) (l : Fin a → T)
    (m : T) (v : Fin b → T) : f ∘ word p l m v = word (f p) (f ∘ l) (f m) (f ∘ v) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have e := cat_map f l (Fin.cons m v)
  rw [Fin.comp_cons] at e
  exact congrFun e j

/-- Discarding the position field leaves the lexicographic label and row kind. -/
theorem word_key {a b : ℕ} (p : Bool) (l : Fin a → Bool) (m : Bool) (v : Fin b → Bool) :
    value (word p l m v) / 2^b = 2*(p.toNat * 2^a + value l) + m.toNat := by
  have h : value (word p l m v) =
      value v + (2*(p.toNat * 2^a + value l) + m.toNat) * 2^b := by
    simp only [word, value, Fin.cons_zero, Fin.cons_succ, value_cat, pow_add, pow_one]
    ring
  rw [h, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

/-- Sorting the physical rows reindexes the complete binary words by a permutation. -/
theorem phases_order {σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) : ∃ π : Equiv.Perm (Fin (2^b)), ∀ i j,
      (phases b le_rfl f).eval x (i,j) = f.eval x (π i,j) := by
  let raw (i : Fin (2^b)) := value (fun j => f.eval x (i,j))
  let sorted (i : Fin (2^b)) := value (fun j => (phases b le_rfl f).eval x (i,j))
  let π := Tuple.sort raw
  have hp : (List.ofFn sorted).Perm (List.ofFn raw) := by
    simpa only [List.map_ofFn, Function.comp_def, sorted, raw] using (phases_perm f x).map value
  have hmono : Monotone (raw ∘ π) := Tuple.monotone_sort _
  have eq : sorted = raw ∘ π := List.ofFn_injective <|
    (hp.trans (π.ofFn_comp_perm raw).symm).eq_of_pairwise'
      (phases_monotone f x).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact ⟨π, fun i j => congrFun (value_injective w (congrFun eq i)) j⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ParseBatchVertexCodes.lean
section

/-! # Short names for vertices and their truth-table rows in Lemma 2.3 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open ParseBatch ParseBatchCounts

/-- The volume bound of Lemma 2.3 permits a site and its at most three bits of
input to be addressed with only a fixed constant plus four logarithms. -/
theorem entry_address_capacity (m r : ℕ) :
    8 * (180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ≤
      2 ^ (38 + 4 * Nat.clog 2 (2*m*r)) := by
  let l := Nat.clog 2 (2*m*r)
  have hmr : m*r ≤ 2^l := (show m*r ≤ 2*m*r by nlinarith).trans (Nat.le_pow_clog (by decide) _)
  have hl : l + 3 ≤ 4 * 2^l := by have := l.lt_two_pow_self; have := Nat.two_pow_pos l; omega
  calc
    _ ≤ 8 * (180000000 * (2^l) * (4 * 2^l)^3) := by gcongr
    _ = (8*180000000*64) * (2^l)^4 := by ring
    _ ≤ (2^38) * (2^l)^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [pow_add, Nat.mul_comm 4 _, pow_mul]

/-- A truth-table row is a site with one Boolean value for each of its incident
endpoints. This includes external pins in the count. -/
abbrev Entry {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T) :=
  Σ v : L.Site, {e : L.Endpoint // L.incident e = v} → Bool

open scoped Classical in
/-- A physical table entry has an injective binary identifier of logarithmic
length, including the arguments at the site, in every batch network satisfying
the proved volume and degree bounds. -/
theorem entry_encoding {X W T : Type} [Fintype X] [Fintype W] [Fintype T] (L : Layout X W T)
    (m r : ℕ) (hvol : Fintype.card L.Site ≤ 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3)
    (hdeg : ∀ v : L.Site, (Finset.univ.filter fun e : L.Endpoint => L.incident e = v).card ≤ 3) :
    Nonempty (Entry L ↪ (Fin (38 + 4*Nat.clog 2 (2*m*r)) → Bool)) := by
  classical
  let (v : L.Site) : Fintype {e : L.Endpoint // L.incident e = v} := Fintype.ofFinite _
  have hentry : Fintype.card (Entry L) ≤ 8 * Fintype.card L.Site := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _v : L.Site, 8 := by
        apply Finset.sum_le_sum
        intro v _
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hdeg v)).trans_eq (by decide)
      _ = 8 * Fintype.card L.Site := by simp [Nat.mul_comm]
  have bound := hentry.trans ((Nat.mul_le_mul_left _ hvol).trans (entry_address_capacity m r))
  exact ⟨(Fintype.equivFin (Entry L)).toEmbedding.trans
    ((Fin.castLEEmb bound).trans (numberWords _).symm.toEmbedding)⟩

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistogramWords.lean
section

/-! # Packing a bucket-sort record and its stable return address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort

variable {α β : Type*} {k b w : ℕ}

/-- The high and low bit fields commute with evaluating or renaming every bit. -/
theorem prepend_map (f : α → β) (a : Fin k → α) (v : Fin w → α) :
    f ∘ prepend a v = prepend (f ∘ a) (f ∘ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [prepend, Function.comp_def] using congrFun (ih (fun i => a i.succ)) j

/-- Selecting a high-field bit in a packed word returns the chosen input bit. -/
@[simp] theorem prepend_high (a : Fin k → α) (v : Fin w → α) (j : Fin k) :
    prepend a v (highPin w j) = a j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases rfl (fun l => ?_) j
    simpa [prepend, highPin] using ih (fun i => a i.succ) l

/-- Selecting a low-field bit in a packed word returns the chosen input bit. -/
@[simp] theorem prepend_low (a : Fin k → α) (v : Fin w → α) (j : Fin w) :
    prepend a v (lowPin k j) = v j := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [prepend, lowPin] using ih (fun i => a i.succ)

/-- Sort key, query tag, original ordinal, and unsigned weight. -/
def record (address : Fin k → α) (query : α) (ordinal : Fin b → α) (weight : Fin w → α) :
    Fin (((w+b)+1)+k) → α := bits address query (prepend ordinal weight)

/-- Pin occupied by an address bit in a record. -/
def addressPin (b w : ℕ) (i : Fin k) : Fin (((w+b)+1)+k) := highPin ((w+b)+1) i

/-- Pin occupied by an ordinal bit in a record. -/
def ordinalPin (k w : ℕ) (i : Fin b) : Fin (((w+b)+1)+k) := lowPin k (highPin w i).succ

/-- Pin occupied by a weight bit in a record. -/
def weightPin (k b : ℕ) (i : Fin w) : Fin (((w+b)+1)+k) := lowPin k (lowPin b i).succ

@[simp] theorem record_address (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin k) :
    record a q o v (addressPin b w i) = a i := by simp [record, bits, addressPin]

@[simp] theorem record_ordinal (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin b) :
    record a q o v (ordinalPin k w i) = o i := by simp [record, bits, ordinalPin]

@[simp] theorem record_weight (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) (i : Fin w) :
    record a q o v (weightPin k b i) = v i := by simp [record, bits, weightPin]

/-- Evaluating a physical record evaluates each field separately. -/
theorem record_map (f : α → β) (a : Fin k → α) (q : α) (o : Fin b → α) (v : Fin w → α) :
    f ∘ record a q o v = record (f ∘ a) (f q) (f ∘ o) (f ∘ v) := by
  simp only [record, bits, prepend_map, Fin.comp_cons]

/-- Every pin belongs to one of the original fields, including the tag. -/
theorem record_const (x : α) :
    record (fun _ : Fin k => x) x (fun _ : Fin b => x) (fun _ : Fin w => x) = fun _ => x :=
  (record_map (fun _ : Unit => x) (fun _ => ()) () (fun _ => ()) (fun _ => ())).symm

/-- The high field of a return record is its original ordinal. -/
theorem ordinal_of_return (o : Fin b → Bool) (v : Fin w → Bool) :
    value (prepend o v) / 2^w = value o := by
  rw [value_prepend, Nat.mul_comm (value o), Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), Nat.add_zero]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end
