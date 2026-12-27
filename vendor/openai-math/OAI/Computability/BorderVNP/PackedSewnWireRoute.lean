-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.DiagonalLayoutFieldContraction
import OAI.Computability.BorderVNP.DiagonalTallyPacketBank
import OAI.Computability.BorderVNP.BranchChartIndependent
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalReadback
import OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside
import OAI.Computability.BorderVNP.DiagonalTallyOperandRead
import OAI.Computability.BorderVNP.CubeISALocalRowCleared
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.PackedBottomGridRowSize
import OAI.Computability.BorderVNP.PackedFinalTieTerminal

-- OAI/Computability/BorderVNP/FinitePrewireGrid.lean
section

/-! # Public deck-grid placement of an arbitrary proposed finite-field batch

All interior assignments are summed by the fine network before its routes
are chosen. Its public leaves follow the live field ordering and the full
processor-word address stride. Each padded channel's table is the actual
local aggregation of the routed, subdivided input factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing ParseBatch Prewire Packing Packing.GridPlacement Cover TeamContraction
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {G : Type} [Group G] [Fintype G] {J : Type} [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ j', step j' = (step j)⁻¹} {load h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (route : Routed N place step invStep load h) (unit : ∀ e, N.width e ≤ 1)

/-- Concrete polynomial or field table formed by local equality subdivision,
private cell contraction and padded packing on the certified ordered routes. -/
noncomputable def routedTables {A : Type*} [CommSemiring A] (table : N.Tables A) :
    (N.cayleyGrid place position step (cableWidth G load h)).Tables A :=
  (routedPacking position route unit).tables ((N.subdivide (wireRoutes position route)).cellTables
    (GridPlacement.cell position route) position (N.subdivideTables (wireRoutes position route) table))

omit [Fintype P] in
/-- The concrete routed grid computes the fine tensor on every retained port assignment. -/
theorem routed_value {A : Type*} [CommSemiring A] (table : N.Tables A) (x : Ports bits) :
    (N.cayleyGrid place position step (cableWidth G load h)).value (routedTables position route unit table) x =
      N.value table x := by
  exact ((routedPacking position route unit).value_uniformGrid _ x).trans
    (((N.subdivide (wireRoutes position route)).value_cellNetwork (GridPlacement.cell position route) position
      (N.subdivideTables (wireRoutes position route) table) x).trans (N.value_subdivide _ _ x))

/-- Each public padded grid entry reads its private boundary slices, then
runs the finite-field scan of the *local* routed component. The assignment
type below contains only the cables wholly inside the named cell. -/
theorem routedTables_scan {F : Type*} [Field F] [Fintype F] (table : N.Tables F) :
    let B := N.subdivide (wireRoutes position route)
    let cell := GridPlacement.cell position route
    let T := N.subdivideTables (wireRoutes position route) table
    routedTables position route unit table = (routedPacking position route unit).tables (fun c a x =>
      let L := FiniteLocalCell.network B cell c
      let sites := FiniteLocalCell.siteList B cell c
      let w := Nat.clog 2 (sites.length+1)
      ∑ z : L.Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
        FieldDirectory.scan L sites (FiniteLocalCell.tables B cell c T) w z
          (FiniteLocalCell.ports B cell c a x) report) := by
  intro B cell T
  apply congrArg (routedPacking position route unit).tables
  funext c a x
  exact (FiniteLocalCell.sum_scan_cellTables B cell c position T a x).symm

open private degree_eq from OAI.Computability.BorderVNP.PackedBankPacket

private theorem internal_degree_of_trivalent {S : Type} [Fintype S]
    (M : Network D S (fun _ => 1)) (hm : M.Trivalent) (v : M.Site) :
    (Finset.univ.filter fun e => M.src e = v).card +
      (Finset.univ.filter fun e => M.dst e = v).card ≤ 3 := by
  apply le_trans _ (hm.2 v)
  rw [degree_eq M v]
  exact Nat.le_add_right _ _

section Actual
variable {R r t d link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge)
    (B : Network D (Fin r × Fin n) (fun _ => 1))
    (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (pos : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The visible fields use their processor-major addresses in the full r*n
leaf capacity; the private tensor realization has at most the proposed
volume plus the linear sewing overhead. -/
noncomputable def fieldGrid (volume : ℕ) :
    Network D (Fin r × Fin (publicWidth T)) (fun _ => 1) :=
  publicGridSlots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (r*n) (Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits))
    (volume + 15*(r*n)) (q*(1+3*depth^3))

/-- The routed physical tables are chosen before all visible field values
and recover the interior-summed tensor on every possible public assignment. -/
theorem field_grid_queries {A : Type*} [CommSemiring A]
    (volume : ℕ) (hV : B.bitVolume ≤ volume) (tri : B.Trivalent)
    (hedge : Fintype.card Edge ≤ r*inner) (table : B.Tables A) :
    ∃ gridTable : (fieldGrid T q depth order pos volume).Tables A,
      ∀ y : (Fin r × Fin (publicWidth T)) → Bool,
        (fieldGrid T q depth order pos volume).value gridTable (fun p _ => y p) =
          ∑ int : Edge → Bool, B.value table
            (fun p _ => readInput (Function.uncurry (source T)) y int p) := by
  let f := Function.uncurry (source T)
  let M := wired f B
  have hm : M.Trivalent := wired_trivalent f B tri
  have hi := wired_attach_injective f B
  have hs : Fintype.card M.Site ≤ volume + 15*(r*n) := by
    have hv := wired_volume f B (card_public_private_le T hedge)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hv.trans (Nat.add_le_add_right hV _)))
  have fit := Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth T) inner).trans T.fits)
  obtain ⟨rt⟩ := routed_public_slots (DeckGrid.step q (depth+2)) finProdFinEquiv order M hi (r*n) fit
    (DeckGrid.inverse_letter q (depth+2)) hs (internal_degree_of_trivalent M hm) (DeckGrid.short_words q depth)
  unfold fieldGrid
  rw [← grid_eq_public_slots pos (DeckGrid.step q (depth+2)) finProdFinEquiv order M hi (r*n) fit]
  let unit : ∀ e, M.width e ≤ 1 := fun e => (hm.1 e).le
  refine ⟨routedTables pos rt unit (wiredTables f B table),?_⟩
  intro y
  exact (routed_value pos rt unit _ (fun p _ => y p)).trans (wired_value f B table y)

/-- The section's proposed arbitrary trivalent finite-field tensor is first
internally wired, then placed on the correct common grid. Every team reads
the same private tables, with its literal, exterior and pin values at the
actual public positions. -/
theorem field_grid_value {F : Type*} [Field F] [Fintype F]
    (volume : ℕ) (hV : B.bitVolume ≤ volume) (tri : B.Trivalent)
    (hedge : Fintype.card Edge ≤ r*inner) (table : B.Tables F)
    (computes : ∀ x, B.value table x = FiniteDiagonal.tensorPower F n r x) :
    ∃ gridTable : (fieldGrid T q depth order pos volume).Tables F,
      ∀ (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)),
      (fieldGrid T q depth order pos volume).value gridTable (fun p _ => publicBits T team pin ext p) =
        FieldTeam.fieldValue T F pin ext team := by
  obtain ⟨gridTable, hv⟩ := field_grid_queries T B q depth order pos volume hV tri hedge table
  refine ⟨gridTable,?_⟩
  intro pin ext team
  rw [hv]
  unfold FieldTeam.fieldValue
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro int _
  rw [computes, FiniteDiagonal.tensorPower]
  apply Finset.prod_congr (Finset.ext fun _ => by simp)
  intro j _
  exact congrArg (FPath.U F) (funext (source_read T team pin ext int j))

end Actual
end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FinitePrewireAssigned.lean
section

/-! # Assigned terms after the interior-wired finite-field substitution

Only the exterior bits are independent of the packed history. All original
within-team variables already occur inside the private cells. The remaining
indices of a shortened term are its actual history and its internal wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing Packing Shortening ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
    (T : Wiring R r t d link inner n Edge) {F : Type*} [Field F] [Fintype F]
    (e : PackPorts Unit b K h ≃ Fin (R+1))

/-- The visible inputs of each assigned term are supplied by the shared
exterior assignment and the processor fields at the fixed pin. -/
def historyPorts (pin : Fin d → Bool) (ext : Exterior R r link → Bool) :
    Ports (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h) :=
  packInputs b K h (fun u p _ => publicBits T (e u) pin ext p)

/-- The public exterior assignment, the selected actual packed history and its
internal cables. The initial private edge assignments have already been summed. -/
abbrev GridAssignedTerm (R r link : ℕ) {P : Type} {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (H.term i).1.Assignment

variable (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h)))

/-- The product of the actual local tables at the selected private assignment. -/
noncomputable def gridAssignedWeight (pin : Fin d → Bool) (a : GridAssignedTerm R r link H) : F :=
  let p := H.term a.2.1
  ∏ v, p.1.read p.2 a.2.2 (historyPorts T e pin a.1) v

/-- The full live field contraction equals the sum of the assigned adaptive
terms of the prewired grid. Exterior links are counted once and no separate
interior assignment appears outside the contracted team tables. -/
theorem field_contraction_eq_grid_assignments
    (M : ValuedPack F D (fun _ : Fin r × Fin (publicWidth T) => 1))
    (pin : Fin d → Bool)
    (computes : ∀ ext team, M.tensor (fun p _ => publicBits T team pin ext p) = fieldValue T F pin ext team)
    (expand : ∀ ports, (unshortened M b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction T F pin = ∑ a : GridAssignedTerm R r link H, gridAssignedWeight T e H pin a := by
  rw [fieldContraction_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  trans (unshortened M b K h).tensor (historyPorts T e pin ext)
  · rw [unshortened_copies,historyPorts]
    simp only [copyPorts_packInputs, computes]
    exact (e.prod_comp (fieldValue T F pin ext)).symm
  · rw [expand,Fintype.sum_sigma]
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro i _
    unfold Pack.tensor Network.value gridAssignedWeight
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro a _
    exact Finset.prod_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeGrid.lean
section

/-! # Fully assigned cube terms of the prewired finite-field grid

Within-team physical wires are contracted when the batch is prewired. The
independent indices left after packet substitution are the exterior links,
the actual adaptive history, and a private, singleton, and cube assignment
for that history's real network and slot directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (T : Wiring R r t d link inner n Edge)
  (e : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth T) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)

/-- One complete term after the section 8.2 replacement, with the copied
input bits supplied by its own shared exterior assignment. -/
abbrev GridCubeTerm (R r link : ℕ) {P : Type} {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F) :=
  (Exterior R r link → Bool) × (i : H.Index) × (plans i).Path

/-- Actual host and selected cube factors of a term with its true public input. -/
noncomputable def gridCubeWeight (pin : Fin d → Bool) (a : GridCubeTerm R r link H plans) : F :=
  (plans a.2.1).weight (H.term a.2.1).2 (historyPorts T e pin a.1) a.2.2

omit [Fintype Edge] [Fintype F] in
/-- Section 8.2 gives an equality of sums between the independent packet
assignments and the original wires of all selected histories. -/
theorem sum_gridCubeWeight (pin : Fin d → Bool) :
    (∑ a : GridCubeTerm R r link H plans, gridCubeWeight T e H plans pin a) =
      ∑ a : GridAssignedTerm R r link H, gridAssignedWeight T e H pin a := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ext _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun i _ => ?_
  exact ((plans i).value_eq_sum (H.term i).2 (historyPorts T e pin ext)).symm

/-- The field contraction equals the sum of the *post*-cube terms, each with
its real choices of selector and its own private and cube wire assignments. -/
theorem field_contraction_eq_grid_cube_terms
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth T) => 1))
    (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits T team pin ext p) = fieldValue T F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction T F pin = ∑ a : GridCubeTerm R r link H plans, gridCubeWeight T e H plans pin a :=
  (field_contraction_eq_grid_assignments T e H B pin computes expand).trans
    (sum_gridCubeWeight T e H plans pin).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeRawGrid.lean
section

/-! # The field diagonal sum on the physical evaluator's complete raw choices

The owner schedule for a profile depends on the minimum cut of its selected
packets, the actual incoming data, and their public product labels. Each
term retains its own routed payloads and all bits of each cell's flat private
vector, before filtering any checks or combining any signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F}

/-- The public numbered site rows and the incoming deliveries used by the
actual greedy assignment of groups to teams. -/
structure FieldRawLayout (L : FieldPacketPlan N F) (S : FieldSiteDirectory N T) where
  /-- Number of site slots in the public frame. -/
  sites : ℕ
  /-- Real public ordering of the inherited work regions. -/
  siteID : N.Site ↪ Fin sites
  /-- The operands delivered to cells after the incoming index checks. -/
  Operand : Type
  finiteOperand : Fintype Operand
  /-- The cell receiving each operand. -/
  recv : Operand → L.Cell
  /-- Number of incoming bits for each delivered operand. -/
  dataWidth : Operand → ℕ

attribute [instance] FieldRawLayout.finiteOperand

namespace FieldRawLayout

variable {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T} (V : FieldRawLayout L S)

/-- Team owner computed by the real first-minimum-cut and greedy group schedule. -/
def owners (R : ℕ) (select : Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) :
    Fin L.alphabet → Fin (R+1) :=
  greedyOwner R L.bitWidth L.supply L.label V.recv V.dataWidth select

/-- Raw routed payload choices and the complete private wire and work bits. -/
abbrev Raw (R : ℕ) := S.RoutedRaw L (V.owners R)

/-- Each full raw choice array reconstructs its work bits and physical cube assignment. -/
noncomputable def read (R : ℕ) : V.Raw R ≃ (S.Work × L.Path) :=
  S.routedRawEquiv L V.siteID (V.owners R)

end FieldRawLayout
end FiniteDiagonal

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (G : Wiring R r t d link inner n Edge)
  (teams : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
  (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
  (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

/-- Each complete raw term has one exterior assignment, one adaptive history
and the data choices of that history's real cell and cube layout. -/
abbrev GridRawTerm (R r link : ℕ) {P : Type} [Fintype P] {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
    (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
    (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (frames i).Raw R

/-- Product of every scalar/sign observation and every selected cube vertex on these literal bits. -/
noncomputable def rawValue (pin : Fin d → Bool) (raw : GridRawTerm R r link H plans dirs frames) : F :=
  let i := raw.2.1
  let a := (frames i).read R raw.2.2
  (dirs i).pathValue (plans i) (historyPorts G teams pin raw.1) a.2 a.1

omit [Fintype Edge] [Fintype F] in
/-- Summing all raw private bits contracts the real sparse tables at the
independently opened host ends, then sums the ordinary cube expansion. -/
theorem sum_rawValue (pin : Fin d → Bool) :
    (∑ raw : GridRawTerm R r link H plans dirs frames, rawValue G teams H plans dirs frames pin raw) =
      ∑ a : GridAssignedTerm R r link H, gridAssignedWeight G teams H pin a := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ext _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun i _ => ?_
  exact ((dirs i).value_eq_raw_sum (plans i) (frames i).siteID ((frames i).owners R)
    (historyPorts G teams pin ext)).symm

/-- The substituted tensor is the field sum on the actual layout's raw
assignments, including the complete, possibly nondeterministic private tapes. -/
theorem field_contraction_eq_raw_values
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth G) => 1)) (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits G team pin ext p) = fieldValue G F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction G F pin = ∑ raw : GridRawTerm R r link H plans dirs frames,
      rawValue G teams H plans dirs frames pin raw :=
  (field_contraction_eq_grid_assignments G teams H B pin computes expand).trans
    (sum_rawValue G teams H plans dirs frames pin).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeBanks.lean
section

/-! # Routed finite-field paths in the native packet banks

A chronological team tape, a common strict-row word, and an owned table
lookup all use the same distributed assignment. The selector and incident
wires of the lookup are read from the path reconstructed by the finite-field
diagonal bijection. A single vertex is indexed by its packet and cube corner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally Padding.Banks
open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalTallyPacketEmit
open scoped Classical

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "Packets" => Packet L.dimension L.alphabet L.blocks
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "path" => Prod.snd (V.read R raw)

/-- The true physical scatter data obtained by reading the routed raw choices. -/
noncomputable def bankData (packetBase singleBase : ℕ) :
    Padding.Banks.Data L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply :=
  Assignment.bankData raw.1.2 packetBase singleBase

/-- The table lookup for this actual packet and cube corner, using the very
selector, antipodal end words and edge words in the reconstructed field path. -/
noncomputable def visit (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  ⟨OwnedVertex.bankAt packetBase (bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply) p,
    path.2.2.2.1 p,v,path.2.2.1 p,path.2.2.2.2 p⟩

/-- Redistributing the reconstructed physical path returns exactly the original
selector tuple and all of its routed bits, including the co-located rows. -/
theorem read_routed :
    ((Assignment.adaptivePathEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth
      L.copies L.alternatives L.supply (V.owners R)) path).2 = raw.1 := by
  let E := Assignment.adaptivePathEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth
    L.copies L.alternatives L.supply (V.owners R)
  change (E (E.symm (_,raw.1))).2=raw.1
  rw [E.apply_symm_apply]

/-- Actual singleton contents are the independently assigned singleton lanes in the
same reconstructed path used for the inherited cell and packet weights. -/
theorem bank_single (packetBase singleBase : ℕ) (z : SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)) :
    (V.bankData R raw packetBase singleBase).value z.1.val z.2 = path.2.1 z :=
  SingleRowData.extendSlots_apply (fun q => Assignment.lookup raw.1.2 (.inl q)) z

/-- A successful native scatter of this vertex is the physical bank read by
the exact diagonal table visit, at all locally attached ends and incident edges. -/
theorem visit_bank (packetBase singleBase : ℕ) (m : Memory w) (p : Packets) (v : Vertex (L.dimension+1)) :
    (V.bankData R raw packetBase singleBase).Holds m (.vertex p v) ↔
    let z := V.visit R raw packetBase p v
    VertexAt m z.base z.selector z.vertex z.ends z.supply := Iff.rfl

/-- The finite-field lookup at this physical address returns the actual factor
of the selected packet network at the indexed corner. -/
theorem visit_value (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    L.table p ((V.visit R raw packetBase p v).entry D) =
      (packetNetwork D L.bitWidth L.supply (path.2.2.2.1 p)).read (packetTables (L.table p) D (path.2.2.2.1 p))
        (path.2.2.2.2 p) (path.2.2.1 p) v := rfl

/-- Exact assignment of each returned vertex word to the symbol's greedy owner. -/
theorem visit_of_owned (packetBase singleBase : ℕ) (m : Memory w) (team : Fin (R+1))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=team → (V.bankData R raw packetBase singleBase).Holds m x)
    (p : Packets) (v : Vertex (L.dimension+1)) (owned : V.owners R raw.1.1 (vertexLabel p v axis)=team) :
    let z := V.visit R raw packetBase p v
    VertexAt m z.base z.selector z.vertex z.ends z.supply :=
  (V.visit_bank R raw packetBase singleBase m p v).mp (views (.vertex p v) ((View.vertex_row_owner axis p v).symm ▸ owned))

/-- The actual native selector-dependent shared and private words of the entire
field path agree with encoding its original routed choices. -/
theorem read_tapes :
    ((pathWordsEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply (V.owners R)) path).2 =
      ⟨raw.1.1,nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1) raw.1.2⟩ := by
  let enc := Equiv.sigmaCongrRight (fun u => nativeWordsEquiv L.bitWidth L.supply u
    (chosen L.bitWidth L.supply u) (V.owners R u))
  exact congrArg enc (V.read_routed R raw)

/-- The word on each shared row contains its selected crossing wires once. -/
theorem shared_tape (pair : Symbols L.alphabet) :
    (((nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).1 pair).val =
      commonCrossings L.bitWidth axis pair raw.1.1 path.2.2.2.2 path.2.1 :=
  nativeWordsEquiv_shared raw.1.2 pair

/-- The actual native dispatcher consumes the chronological team word supplied by
the same shared/private equivalence, even if both sides are on this team. -/
theorem team_tape (team : Fin (R+1)) (l : TeamRowPrepare.Layout) (dim : l.d=L.alphabet)
    (id : l.teamID=team.val) (packetBase singleBase : ℕ) :
    (((nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).2 team).val =
      TeamRows.choices l (TeamRows.wordOwner (Fin.val ∘ V.owners R raw.1.1))
        ((V.bankData R raw packetBase singleBase).privateTapeAt l) :=
  nativeWordsEquiv_teamRows ⟨Fin.val,Fin.val_injective⟩ raw.1.2 team l dim id packetBase singleBase

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterTransmissionRoutedValue.lean
section

/-! # Field contraction over the full selector-bearing transmission and private tapes

The native row words replace the routed component of each actual cell layout.
The internal cable choices, private work slabs, exterior assignment and
profile index retain their original multiplicity. The bijection is applied
separately at each profile's true greedy team assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

set_option synthInstance.maxSize 2048

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter.Assignment
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S)

/-- Checked common transmissions and chronological team words paired with the
original complete private vectors of all cells. -/
abbrev Transmitted (R : ℕ) :=
  {z : Routed.Words L.dimension L.alphabet (Fin (R+1)) // Routed.Accepts L.bitWidth L.supply (V.owners R) z} ×
    S.FlatWork L

/-- Exact replacement of the first component of the actual routed raw cube evaluator. -/
noncomputable def transmissionEquiv (R : ℕ) : V.Raw R ≃ V.Transmitted R :=
  (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).prodCongr (Equiv.refl _)


/-- One host, at arbitrary supplied port values, contracts to the sum over
its full received words and flat cell choices. This applies directly to an
already-sewn exterior host before summing over its profile. -/
theorem value_eq_transmitted (R : ℕ) (bank : Ports bits) :
    let e := V.transmissionEquiv R
    letI := Fintype.ofEquiv _ e
    N.value T bank = ∑ z : V.Transmitted R,
      let a := V.read R (e.symm z)
      S.pathValue L bank a.2 a.1 := by
  intro e
  let : Fintype (V.Transmitted R) := Fintype.ofEquiv _ e
  rw [S.value_eq_raw_sum L V.siteID (V.owners R) bank]
  exact (e.symm.sum_comp (fun q => let a := V.read R q; S.pathValue L bank a.2 a.1)).symm

end FiniteDiagonal.FieldRawLayout

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge] {F : Type*} [Field F] [Fintype F]
variable (G : Wiring R r t d link inner n Edge) (teams : PackPorts Unit b K h ≃ Fin (R+1))
variable (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
variable (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
variable (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
variable (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

/-- Complete transmitted words on each profile of the physical exterior sum. -/
abbrev TransmittedTerm (R r link : ℕ) {P : Type} [Fintype P] {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
    (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
    (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (frames i).Transmitted R

/-- The original raw grid term and every transmitted field remain in bijection, retaining exterior and profile. -/
noncomputable def transmittedTermEquiv :
    GridRawTerm R r link H plans dirs frames ≃ TransmittedTerm R r link H plans dirs frames :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun i => (frames i).transmissionEquiv R)

/-- The original field contraction equals the sum over actual full shared
lists and independent native private tapes of the profile's greedy owners. -/
theorem field_contraction_eq_transmitted_words
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth G) => 1)) (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits G team pin ext p) = fieldValue G F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    let e := transmittedTermEquiv G H plans dirs frames
    letI := Fintype.ofEquiv _ e
    fieldContraction G F pin = ∑ z : TransmittedTerm R r link H plans dirs frames,
      rawValue G teams H plans dirs frames pin (e.symm z) := by
  intro e
  let : Fintype (TransmittedTerm R r link H plans dirs frames) := Fintype.ofEquiv _ e
  rw [field_contraction_eq_raw_values G teams H plans dirs frames B pin computes expand]
  exact (e.symm.sum_comp (rawValue G teams H plans dirs frames pin)).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeBanksTeams.lean
section

/-! # All native vertex reads on one complete routed field assignment

Each directory rank is the corresponding entry of the actual team traversal.
Its visit uses the physical packet-bank address and the assignment recovered
from the routed words. Multiplying these addressed entries recovers exactly
the cube factor in the fully opened field path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "path" => Prod.snd (V.read R raw)

/-- Packets and vertices in the exact order of this team's native triple directory. -/
noncomputable def teamPairs (team : Fin (R+1)) :=
  CubeVisits.teamList axis L.blocks (V.owners R raw.1.1) team

/-- Physical lookup on the actual local directory ordinal. -/
noncomputable def teamVisit (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  let pv := (V.teamPairs R raw team).get j
  V.visit R raw packetBase pv.1 pv.2

/-- Every lookup in the emitted directory has its true selector and incident
wire words in the team's memory after a successful owned-group traversal. -/
theorem team_banks (packetBase singleBase : ℕ) (m : Memory w) (team : Fin (R+1))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=team → (V.bankData R raw packetBase singleBase).Holds m x)
    (j : Fin (V.teamPairs R raw team).length) :
    let z := V.teamVisit R raw packetBase team j
    VertexAt m z.base z.selector z.vertex z.ends z.supply :=
  V.visit_of_owned R raw packetBase singleBase m team views _ _
    ((CubeVisits.mem_teamList ..).mp (List.get_mem (V.teamPairs R raw team) j))

/-- The actual assigned scalar of a local directory position. -/
noncomputable def teamEntry (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) : F :=
  L.table ((V.teamPairs R raw team).get j).1 ((V.teamVisit R raw packetBase team j).entry D)

/-- The product of all true local directory reads over all teams is precisely
the assigned cube product, permitting packet-dependent scalar tables. -/
theorem team_entries (packetBase : Fin (R+1) → ℕ) :
    (∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw (packetBase t) t j) =
      cubeTermWeight L.table (fun _ _ => 1) path.2 := by
  let factor (pv : Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1)) :=
    (packetNetwork D L.bitWidth L.supply (path.2.2.2.1 pv.1)).read (packetTables (L.table pv.1) D (path.2.2.2.1 pv.1))
      (path.2.2.2.2 pv.1) (path.2.2.1 pv.1) pv.2
  calc
    _ = ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, factor ((V.teamPairs R raw t).get j) :=
      Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ =>
        V.visit_value R raw (packetBase t) _ _
    _ = ∏ pv, factor pv := CubeVisits.team_product axis L.blocks (V.owners R raw.1.1) factor
    _ = _ := by rw [Fintype.prod_prod_type,cubeTermWeight,one_mul]; rfl

/-- Each complete raw path carries the sparse host value times precisely the
entries of the addressed team vertex directories. -/
theorem pathValue_team_entries (x : Ports bits) (packetBase : Fin (R+1) → ℕ) :
    S.pathValue L x path (V.read R raw).1 =
      S.hostValue L x path (V.read R raw).1 *
        ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw (packetBase t) t j := by
  rw [V.team_entries R raw packetBase,FieldSiteDirectory.pathValue]

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (cube : FixedCube F) (hd : 0 < d)
  {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Every local read in the deterministically balanced public plan uses the scalar
table of the selected finite cube identity. The same installed deck serves all packets. -/
theorem publicPlan_table (p : Packet cube.pred d (blocksFor W (cube.h*cube.b) (d^(cube.pred+1)))) :
    (publicPlan N cell recv dataWidth ord cs hcs cube hd budget).table p = cube.table := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalCubeMeanOwner.lean
section

/-! # Ownership of the finite-field terms on the true public mean-label placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d sites : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) (cell : N.Site → Cell)
  (recv : A → Cell) (width : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (distinct : cs.Nodup) (cover : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv width W M (d^(cube.pred+1)))
  {T : N.Tables F} (directory : FieldSiteDirectory N T) (siteID : N.Site ↪ Fin sites)

local notation "blocks" => blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
local notation "label" => meanPackedLabel N cell recv width cs cube.pred d hd
local notation "plan" => meanPlan N cell recv width ord cs distinct cover cube hd budget

/-- The site's real tape enumeration and the native incoming data rows form
the public field frame of the very same mean-labelled cube placement. -/
noncomputable def meanFrame : FieldRawLayout plan directory where
  sites := sites
  siteID := siteID
  Operand := A
  finiteOperand := inferInstance
  recv := recv
  dataWidth := width

/-- The actual selected cube's owner in a field term equals the deterministic
group allocator computed from the selector and its own compact data rows. -/
theorem meanFrame_owners (R : ℕ) (select : Packet cube.pred d blocks → Selector cube.pred cube.copies cube.h) :
    (meanFrame N cell recv width ord cs distinct cover cube hd budget directory siteID).owners R select =
      greedyOwner R cube.b cube.width label recv width select := rfl

/-- The words in the native owner bank name the teams used by the public
finite-field path sum, even when the physical cell numbers are permuted. -/
theorem meanFrame_owner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (cells : Cell ≃ Fin l.cells) (hg : 0 < l.groups)
    (initial : PackedLabelBudget N cell recv width W M (l.groups^(cube.pred+1)))
    (schedule : GroupWeights.ScheduleResult l teams orig mem)
    (select : Packet cube.pred l.groups (blocksFor W (cube.h*cube.b) (l.groups^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h)
    {decl : LengthDeclaration cube.pred l.groups} (pass : passesLengths cube.b cube.width select decl)
    (physical : GroupWeights.PhysicalImage l orig (blocksFor W (cube.h*cube.b) (l.groups^(cube.pred+1)))
      cube.b cube.copies cube.h decl (meanPackedLabel N cell recv width cs cube.pred l.groups hg ∘ cells.symm)
      (cells ∘ recv) width) (g : Fin l.groups) :
    mem (teams.owners+g.val) = ((meanFrame N cell recv width ord cs distinct cover cube hg initial directory siteID).owners teams.r select g).val := by
  have stored := greedyOwner_stored schedule select pass _ _ _ physical g
  rwa [CellEntries.PacketPlacement.greedyOwner_reindex cells] at stored

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalOwnedCellProduct.lean
section

/-! # The true raw field weight as the product over the owned private cells

Once the checked shared and local packet payloads are fixed, each host cell
uses only its own flat private vector. Its incoming lanes read its own end
of each delivered crossing, together with its actual supplied public ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing Packing.Inherited Packing.CellAddresses BorderVNP.Cube
open Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

private abbrev Route := Routed (b := L.bitWidth) (s := L.supply) owners

/-- The independently routed bits, which have the same values for every
choice of private inside wires and sparse work tapes. -/
def cubeInputs (q : Route L owners) :
    CubeTerm (Packet L.dimension L.alphabet L.blocks) (SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth))
      L.dimension L.bitWidth L.copies L.alternatives L.supply D :=
  let u := q.1
  let z := (payloadEquiv (D := D) (b := L.bitWidth) (s := L.supply) u).symm
    (lookup q.2)
  (z.1,z.2.1,⟨u,z.2.2⟩)

/-- Source and destination end values read by the true incidence serializer. -/
def routedEnds (q : Route L owners) (side : Bool) (bit : LiveBit N L.cell) : Bool :=
  let z := cubeInputs L owners q
  readEnd z.1 z.2.1 side (L.slot bit)

/-- A true raw assignment identifies its original sparse work words and
originally shared local wires without reconstructing any other cell. -/
theorem routed_read (q : Route L owners) (raw : S.FlatWork L) :
    S.routedRawEquiv L siteID owners (q,raw) =
      (S.workOfFlat L siteID raw,
        (Placement.insideOfRaw N L.cell S.edgeID S.site raw,cubeInputs L owners q)) := rfl

/-- The factor of one physical host cell at its flat vector and delivered ends. -/
noncomputable def rawCell (x : Ports bits) (q : Route L owners) (c : L.Cell)
    (g : Fin (externalBase N L.cell c S.workWidth) → Bool) : F :=
  let inner := privateWires N L.cell S.workWidth c g
  let incoming := Placement.endSupply N L.cell c S.edgeID S.portID x (routedEnds L owners q)
  let works := siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c g)
  ∏ v : {v : N.Site // L.cell v = c},
    ((S.site v.val).observe (Inherited.bits (works v)
      ((Placement.canonical N L.cell c S.edgeID S.portID v inner incoming) ∘ Fin.cast (S.incoming v.val)))).elim 0
        (fieldWeight S.values)

/-- Unused slot ends are checked exactly in the locations opened by the
selected packet layout. -/
def pinsPass (q : Route L owners) : Prop :=
  let z := cubeInputs L owners q
  ∀ a ∉ Set.range L.slot, readEnd z.1 z.2.1 false a = false ∧ readEnd z.1 z.2.1 true a = false

/-- At a fixed public packet and private routing choice, the full sparse
host factorizes into independent physical owned-cell operands and the cube scalars. -/
theorem pathValue_eq_cells (x : Ports bits) (q : Route L owners) (raw : S.FlatWork L) :
    let a := S.routedRawEquiv L siteID owners (q,raw)
    S.pathValue L x a.2 a.1 =
      (if pinsPass L owners q then ∏ c, S.rawCell L siteID owners x q c (raw c) else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (cubeInputs L owners q) := by
  intro a
  dsimp only [a]
  rw [S.routed_read L siteID owners q raw]
  unfold pathValue hostValue
  congr 1
  dsimp only
  unfold pinsPass
  split_ifs with ok
  · rw [← Fintype.prod_fiberwise L.cell (fun v => S.siteValue L x
      (Placement.insideOfRaw N L.cell S.edgeID S.site raw,cubeInputs L owners q) v (S.workOfFlat L siteID raw v))]
    apply Finset.prod_congr rfl
    intro c _
    unfold rawCell
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro v _
    have word := Placement.canonical_ends N L.cell c S.edgeID S.portID S.site x (routedEnds L owners q) raw v
    have work := S.workOfFlat_cell L siteID raw c v
    unfold siteValue input
    rw [work]
    exact congrArg (fun f => ((S.site v.val).observe (Inherited.bits
      (siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v)
      (f ∘ Fin.cast (S.incoming v.val)))).elim 0 (fieldWeight S.values)) word.symm
  · rfl

/-- The cells' native private computations can sum independently once
their received payloads have been fixed. -/
theorem sum_flat_cells (x : Ports bits) (q : Route L owners) :
    (∑ raw : S.FlatWork L, let a := S.routedRawEquiv L siteID owners (q,raw)
      S.pathValue L x a.2 a.1) =
      (if pinsPass L owners q then ∏ c, ∑ g, S.rawCell L siteID owners x q c g else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (cubeInputs L owners q) := by
  simp_rw [S.pathValue_eq_cells L siteID owners x q]
  rw [← Finset.sum_mul]
  by_cases ok : pinsPass L owners q
  · simp only [ite_eq_left ok]
    rw [Fintype.prod_sum]
  · simp only [ite_eq_right ok,Finset.sum_const_zero]

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalPublicTerms.lean
section

/-! # Contracting the independent private work in each received public term

Once the epoch, selector words and the delivered and co-located payloads
are fixed, the finite-field validator and scalar calls can sum each cell's
private work independently. The selected scalar table entries at cube
vertices are then read in the actual team visit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment Physical.NativeAssignments
open FiniteEvaluator.CubeVisits
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S)

/-- The checked words at the interface between routed data preparation
and the independent owned-cell private computations. -/
abbrev Public (R : ℕ) :=
  {z : Routed.Words L.dimension L.alphabet (Fin (R+1)) // Routed.Accepts L.bitWidth L.supply (V.owners R) z}

/-- Recovered selected packets and physically routed bits for a public word. -/
noncomputable def readPublic (R : ℕ) (z : V.Public R) := (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).symm z

/-- The assigned public factor after summing all genuine private cell work. -/
noncomputable def publicValue (R : ℕ) (x : Ports bits) (z : V.Public R) : F :=
  let q := V.readPublic R z
  (if FieldSiteDirectory.pinsPass L (V.owners R) q then
    ∏ c, ∑ g, S.rawCell L V.siteID (V.owners R) x q c g else 0) *
      cubeTermWeight L.table (fun _ _ => 1) (FieldSiteDirectory.cubeInputs L (V.owners R) q)

/-- Full scalar contraction over only the public and delivered choices,
with all signed and field-valued local work summed in its own physical cell. -/
theorem value_eq_public (R : ℕ) (x : Ports bits) :
    let e := Routed.wordsEquiv (V.owners R) L.bitWidth L.supply
    letI := Fintype.ofEquiv _ e
    N.value T x = ∑ z : V.Public R, V.publicValue R x z := by
  intro e
  let : Fintype (V.Public R) := Fintype.ofEquiv _ e
  rw [S.value_eq_raw_sum L V.siteID (V.owners R) x,Fintype.sum_prod_type]
  refine Eq.trans ?_ (e.symm.sum_comp (fun q =>
    (if FieldSiteDirectory.pinsPass L (V.owners R) q then
      ∏ c, ∑ g, S.rawCell L V.siteID (V.owners R) x q c g else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (FieldSiteDirectory.cubeInputs L (V.owners R) q))).symm
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro q _
  exact S.sum_flat_cells L V.siteID (V.owners R) x q

/-- The true owner of a host cell at the physically chosen coordinate. -/
noncomputable def cellOwner (R : ℕ) (z : V.Public R) (c : L.Cell) : Fin (R+1) :=
  let q := V.readPublic R z
  V.owners R q.1 (L.label c (chosen L.bitWidth L.supply q.1))

/-- Product of the contracted host cells and all cube scalar visits of one
team, in the actual owned-vertex enumeration. -/
noncomputable def ownedPublicValue (R : ℕ) (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (x : Ports bits) (z : V.Public R) (u : Fin (R+1)) : F :=
  let q := V.readPublic R z
  let a := FieldSiteDirectory.cubeInputs L (V.owners R) q
  let visits := teamList (chosen L.bitWidth L.supply q.1) L.blocks (V.owners R q.1) u
  (∏ c : {c : L.Cell // V.cellOwner R z c = u}, ∑ g, S.rawCell L V.siteID (V.owners R) x q c.val g) *
    ∏ j : Fin visits.length, selected entry a visits[j]

/-- Every physical team contributes its host cells and cube vertices once
at the selected public word. Any failing unused-bit test contributes zero. -/
theorem public_eq_owned (R : ℕ) (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (same : ∀ p, L.table p = entry) (x : Ports bits) (z : V.Public R) :
    V.publicValue R x z =
      if FieldSiteDirectory.pinsPass L (V.owners R) (V.readPublic R z) then
        ∏ u, V.ownedPublicValue R entry x z u else 0 := by
  let q := V.readPublic R z
  let a := FieldSiteDirectory.cubeInputs L (V.owners R) q
  unfold publicValue
  dsimp only
  split_ifs with hp
  · simp only [ownedPublicValue,Finset.prod_mul_distrib]
    apply congrArg₂ (· * ·)
    · exact (Fintype.prod_fiberwise (V.cellOwner R z) (fun c => ∑ g, S.rawCell L V.siteID (V.owners R) x q c g)).symm
    · have ht : L.table = fun _ => entry := funext same
      rw [ht]
      exact (cube_product (chosen L.bitWidth L.supply q.1) (V.owners R q.1) entry a).symm
  · exact zero_mul _

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPaddingField.lean
section

/-! # The native padding guard and the actual finite-field term

The completed group scans expose both physical end words of every unused
slot. The native padding caches use the same occupied intervals as the
selected sparse geometry. Their joint validity is therefore the exact pin
test in the field contraction term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open NativeIntervals RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable {interval : NativeIntervals.Layout} {before dir : ℕ → ℕ}
variable {row : Fin L.count ↪o Fin interval.count} {cells : L.Cell ↪ ℕ}
variable {hz : L.alphabet^(L.dimension+1)=interval.alphabet}
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "owner" => V.owners R (Sigma.fst (Prod.fst raw))

/-- On the actual routed assignment, all native padding passes return exactly
when both ends of every unused packed slot have the required zero bit. -/
theorem padding_valid_iff
    (physical : PhysicalRows N L.cell interval before L.order row cells L.label
      (productCode L.dimension L.alphabet interval.alphabet hz))
    (widths : interval.Image before interval.count dir) (pub : Fin (R+1) → Arg → Word w)
    (out : Fin (R+1) → Memory w) (hw : 0<w)
    (views : ∀ t (x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)),
      owner (x.row axis).1=t →
        let l := Padding.Layout.fromFrame (pub t 0).val (readings (out t))
        (V.bankData R raw l.packets l.singles).Holds (out t) x)
    (headers : ∀ t, Padding.TailHeader axis owner Fin.valEmbedding t
      (Padding.Layout.fromFrame (pub t 0).val (readings (out t))) (readings (out t))
      (fun j => dir (interval.widths+j)) L.blocks L.bitWidth L.copies L.alternatives L.supply) :
    (∀ t, (Padding.Layout.fromFrame (pub t 0).val (readings (out t))).Valid (readings (out t))) ↔
      FieldSiteDirectory.pinsPass L (V.owners R) raw.1 := by
  let l (t : Fin (R+1)) := Padding.Layout.fromFrame (pub t 0).val (readings (out t))
  let A := V.bankData R raw 0 0
  have endWords := A.endBanks_of_views hw owner (fun t => (l t).packets) (fun t => (l t).singles) out views
  have result := Padding.valid_iff_pins physical widths L.capacity endWords headers
  let z := FieldSiteDirectory.cubeInputs L (V.owners R) raw.1
  have singles : (fun q => A.value q.1.val q.2)=z.1 := funext (V.bank_single R raw 0 0)
  rw [singles] at result
  exact result

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCandidateSewHosts.lean
section

/-! # Retained exterior-interval hosts for an arbitrary finite-field candidate

The channel padding of the bottom grid uses the volume of the proposed
trivalent network, including its actual prewiring overhead. Its public
input rows and attachment to the retained grid tiles agree with the shared
processor-slot layout independently of that channel capacity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


/-- The stored cable endpoints on a genuine selected terminal with the
finite candidate's own original channel capacity. -/
noncomputable def fieldBlockHosts (q : (packHistory bottom M.epoch T).Index) :
    let terminal := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
      ((fan S)^T) copies count
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout terminal lane) (Equiv.refl (PublicPort R r (G.program.length+t) link))
      (GridHosts.inputBlockWidth r n axes gridDepth) := by
  intro terminal lane
  let groups := (fan S)^T
  let g := GridHosts.inputBlockWidth r n axes gridDepth
  let ret := (Retains.parallel fun _ : Fin groups => Retains.ofEq installed.symm).trans
    (enrichedOuterHosts M bottom q)
  refine ⟨fun z => ret.site ⟨(GridHosts.teamBlocks groups copies count z.1).1,
    GridHosts.baseHost (S := Fin axes → Deck (gridDepth+2)) order z.2⟩,?_⟩
  intro p
  change terminal.attach (lane p).1 = _
  rw [ret.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) g p =
      (p.1,(teamOrdinal p).val / g) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg ret.site (GridHosts.grouped_attach G axes gridDepth order position groups copies count p)

/-- The true sewn finite candidate terminal, using its own physical interval hosts. -/
noncomputable abbrev fieldSewnLayout (q : (packHistory bottom M.epoch T).Index) :
    Network D (FreeBlock R (GridHosts.tileCount axes gridDepth)) (fun _ => GridHosts.inputBlockWidth r n axes gridDepth) :=
  let h := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  h.bundle.freeGroups h.groupOwner

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteDiagonalSewnGrid.lean
section

/-! # The scalar contraction on the actually sewn enriched terminal history

The stored partner-field intervals are real cables of each terminal.
The only supplied lanes of the final tensor are the literal and pin fields.
This sums the original exterior variables exactly once and then opens all
ordinary cube packet and private work indices on that sewn network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- Literal, pin, and shared exterior bits supplied to every bottom-grid
lane of the flattened pack, before connecting the original exterior intervals. -/
noncomputable def fieldGridInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- The scalar table at an actual terminal with all original exterior
intervals made into internal cables and the free leaves grouped at their
retained physical grid hosts. -/
noncomputable def sewnFieldTable (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) :
    (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).Tables K :=
  let H := packHistory bottom M.epoch T
  let N := flattenPack T (H.term q).val.pack
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count
  let hosts := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  hosts.bundle.layout.externalTables (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tables (FineView.tables N.layout lane N.table))

/-- One true sewn terminal accounts for all original physical exterior wires
on its actual flattened pack, on the delivered original literal fields. -/
theorem sewnField_value (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).value
        (sewnFieldTable G axes gridDepth order position count M bottom volume installed hg q) bank =
      ∑ ext : Exterior R r link → Bool,
        (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).tensor
          (fieldGridInputs G axes gridDepth count pin ext) := by
  let hosts := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let N := flattenPack T ((packHistory bottom M.epoch T).term q).val.pack
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count
  let t₁ := FineView.tables N.layout lane N.table
  have read : Network.readExternal _ (freeLane hg room) bank = fun p _ => freeBits G pin p :=
    funext fun p => funext fun _ => delivered p
  have group := hosts.bundle.layout.value_packExternal (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tables t₁) bank
  rw [read] at group
  refine (group.trans (physical_value G hosts t₁ pin)).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  exact FineView.value N.layout lane N.table _

/-- The actual adaptive machine's selected scalar tensors after exterior sewing
sum to the proposed prewired batch on every exterior assignment. -/
theorem sum_field_sewn (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool,
      (parallelPacks (fun _ : Fin ((fan S)^T) => bottom.val.pack)).tensor
        (fieldGridInputs G axes gridDepth count pin ext)) =
    ∑ q : (packHistory bottom M.epoch T).Index,
      (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).value
        (sewnFieldTable G axes gridDepth order position count M bottom volume installed hg q) bank := by
  simp_rw [sewnField_value G axes gridDepth order position count M bottom volume installed hg _ pin bank delivered]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  exact M.repeated_tensor bottom T le_rfl (fieldGridInputs G axes gridDepth count pin ext)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteCandidateSewnRows.lean
section

/-! # Actual sparse row names and exterior lane reads of a finite candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


/-- The rectangle of four potential exterior intervals per original team and tile. -/
noncomputable abbrev fieldSewParams : FieldExport.Params :=
  ⟨R,r,G.program.length+t,link,GridHosts.inputBlockWidth r n axes gridDepth,GridHosts.tileCount axes gridDepth⟩

local notation "params" => fieldSewParams G axes gridDepth
local notation "groups" => (fan S)^T
local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth
local notation "state" q => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" q => Pack.layout (flattenPack T (EnrichedOuter.State.pack (state q)))
local notation "sewn" q => fieldSewnLayout G axes gridDepth order position count M bottom volume installed q
local notation "hosts" q => fieldBlockHosts G axes gridDepth order position count M bottom volume installed q

/-- The physical retained sites keep their names, the old cables keep their
stored IDs, and the new cables occupy exactly their live four-slot ordinals. -/
noncomputable def fieldSewnRows (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) :
    Rows ⟨(shape T).sites,(shape T).edges+(params).slots⟩ (sewn q) :=
  ⟨(state q).rows.site,FieldExport.mergedEdges params hp (state q).rows.edge⟩

/-- Read an old local incidence lane by its exact source ordinal after
sewing. A vacant old grid lane has no source and reads zero. -/
noncomputable def fieldSewnRead (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) (v : (network q).Site) :
    Fin (incoming (network q) v) → Option (Fin (incoming (sewn q) v)) :=
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
  SewnField.sewnRead (network q) lane h.bundle (fun _ : FreeBlock R tiles => block) (freeLane hp.block room)
    h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge (SelectedSchedule.fieldIncomingPorts S tiles T)
    (fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q).edge finProdFinEquiv.toEmbedding v

/-- The restored old local word and the actual sewn scalar table use the
same sources at each site. All slots are interpreted in their true physical
directories, including loops, unoccupied old lanes and padded intervals. -/
theorem fieldSewnRead_table (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) (v : (network q).Site)
    (z : ∀ a : Incident (sewn q) v, Fin ((sewn q).width a.val) → Bool)
    (x : ∀ _ : Attached (sewn q) v, Fin block → Bool) :
    let rows := fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q
    let read := fieldSewnRead G axes gridDepth order position count M bottom volume installed hp q v
    ∃ (oldZ : ∀ a : Incident (network q) v, Fin ((network q).width a.val) → Bool)
      (oldX : ∀ _ : Attached (network q) v, Fin (copies*block) → Bool),
      (∀ k, (read k).elim false (inputWords (sewn q) rows.edge finProdFinEquiv.toEmbedding v z x) =
        inputWords (network q) (state q).rows.edge (SelectedSchedule.fieldIncomingPorts S tiles T) v oldZ oldX k) ∧
      sewnFieldTable G axes gridDepth order position count M bottom volume installed hp.block q v z x =
        (flattenPack T (state q).pack).table v oldZ oldX := by
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
  let rows := fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q
  have same := SewnField.sewnRead_table (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge
    (SelectedSchedule.fieldIncomingPorts S tiles T) rows.edge finProdFinEquiv.toEmbedding (flattenPack T (state q).pack).table v z x
  exact ⟨_,_,same⟩

/-- Reinterpreting the finite candidate's real input lanes and partner
intervals preserves each scalar occurrence bound at its original vertex. -/
theorem fieldSewn_payloadBound {Owner Param Gadget : Type} [Fintype Owner] [Fintype Param] {exp : ℕ}
    (q : (packHistory bottom M.epoch T).Index) (hg : 0 < block)
    (tag : Tracked Owner Param Gadget exp (network q)) (payload : (network q).Site → ℕ)
    (old : PayloadBound tag.tags payload) :
    let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
    PayloadBound ((hosts q).grouped hg (GridHosts.gridRoom G Fintype.card_pos)
      (FineView.tracked (network q) lane tag)).tags payload :=
  fun v _ _ g => old v _ _ g

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnWireRoute.lean
section

/-! # Retained cable fragments on a real routed terminal assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Shortening Shortening.PublicCapacity Cover PackedHistoryCircuit Inherited Inherited.WorkWords
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {D q d w C b n : ℕ} {A P K : Type} [Fintype A] {I : Type} [Fintype I] {bits : A → ℕ}
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
    (L : Pack D A bits K) {dist : ℝ} (r : SiteRoutes L I d dist) {s : Shape} (rows : Rows s L.layout)
    (dummy : Fin s.edges → L.layout.Site) (ports : A ↪ Fin n) (vf : s.sites ≤ 2^w)
    (hosts widths : Fin n → ℕ) {σ : Type} [Fintype σ]
    (route : Frame σ (RouteRows.Pins (allowedMoves I dist) q (d+1) s.sites s.edges w))
    (aux : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L.layout lane) physical p.g) (name : ℕ → ℕ → ℕ)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=allowedMoves I dist) (q:=q) (d:=d) (E:=s.edges) vf cf hosts widths
local notation3 (prettyPrint := false) "source" => TerminalCells.boundFrame enum number cf route aux
local notation3 (prettyPrint := false) "after" => withSewnFields source
local notation3 (prettyPrint := false) "wire" => sewnFrame F p name FinalTies.routePresent
local notation3 (prettyPrint := false) "cell" => fun v => number (reduceMove d (r.origin v))
local notation3 (prettyPrint := false) "part" => wireInterval L.layout lane h.bundle (fun _ : FreeBlock p.R p.sites => p.g)
  h.groupOwner rows.edge ports (mergedEdges p hp rows.edge) finProdFinEquiv.toEmbedding

/-- A true physical route directory supplies both endpoint scans, the cable
presence flags and the numerical site names needed by every retained-wire fragment. -/
theorem routed_siteRuns (ready : RouteRows.Ready enum L r rows dummy (route.eval x))
    (portAddr : ∀ z, hosts (ports z) = (rows.site (L.layout.attach z)).val)
    (portWidth : ∀ z, widths (ports z) = bits z) (portRoom : ∀ i, widths i < 2^w)
    (portHole : ∀ i ∉ Set.range ports, widths i=0) (amount : L.layout.Site → ℕ)
    (covered : WorkWords.Covers rows.site amount aux x)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (rows.site (h.host (u,i))).val)
    (groupRoom : p.g < 2^w) (oldFit : ∀ v, incoming L.layout v < 2^w)
    (newFit : ∀ v, incoming (finalLayout p h) v < 2^w) (v : L.layout.Site) :
    (Fragment.siteRuns (rows.site v).val (Fragment.list ((wire).eval ((after).eval x)))).Perm
      (((Finset.univ.toList : List (Incident L.layout v)).map (part v)).filter (fun a => decide (0<a.width))) := by
  have checked := TerminalCells.route_represents enum number L r rows dummy ports vf cf hosts widths
    portAddr portWidth portRoom portHole route aux x ready amount covered.live covered.hole
  have post := frame_represents p hp L.layout lane h cell amount rows.site rows.edge ports F source x checked name host groupRoom
  have previous : (after).eval x ∘ Sum.inl = (source).eval x := by
    funext z; simp only [withSewnFields,Frame.subst_eval,constants_eval,Function.comp_apply,Sum.elim_inl]
  have data : Views.EndpointData L.layout F rows.site rows.edge ports ((after).eval x ∘ Sum.inl) := by
    rw [previous]
    exact Views.EndpointData.of_rep L.layout F rows.site rows.edge ports checked
  have used (i : Fin s.edges) : (after).eval x (.inl (FinalTies.routePresent i)) = true ↔ i ∈ Set.range rows.edge := by
    have read := congrFun previous (FinalTies.routePresent i)
    change (after).eval x (.inl (FinalTies.routePresent i)) = (source).eval x (FinalTies.routePresent i) at read
    rw [read]
    exact FinalTies.route_present enum number cf L r rows dummy route aux x ready i
  rw [List.filter_map]
  exact sewn_siteRuns L.layout rows.site rows.edge ports F p name FinalTies.routePresent hp lane h ((after).eval x)
    data (Views.EndpointData.of_rep _ _ _ _ _ post) oldFit newFit used v Finset.univ.toList
    Finset.univ.nodup_toList (fun z => by simp)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end
