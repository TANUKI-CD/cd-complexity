-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
import OAI.Computability.BorderVNP.CellPacketGeometryArrays
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins

-- OAI/Computability/BorderVNP/DiagonalSharedDeclarationCapacity.lean
section

/-! # The same cube declaration capacity on every prepared positive team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM GroupWeights RoutingISA RoutingISA.LocalRow
open scoped BigOperators
open private loads_congr from OAI.Computability.BorderVNP.CubeScatterPaddingLayout

/-- Public group and total checks expressed on the common physical cells and
delivery rows. These amounts include the chosen cube coordinate, all incident
lists, delivered data, and the raw slot charge. -/
def declarationCapacity {n d : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ) : Prop :=
  let weight := declarationWeight blocks b K h decl label recv size
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  (∀ j, TeamNative.loads R weight d j ≤ budget.teamLimit) ∧
    (∑ i ∈ Finset.range d, weight i) ≤ budget.totalLimit

/-- A native weight table representing the fixed public rows performs the two
checks on their actual, shared numerical values. Thus a successful preparation
on one team certifies the same bound at every equivalent row layout. -/
theorem declarationCapacity_iff {n blocks b K h X : ℕ} {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {input : ℕ → ℕ} {decl : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {size : A → ℕ}
    (image : PhysicalImage l input blocks b K h decl label recv size) :
    capacities l t X input ↔ declarationCapacity t.r X blocks b K h decl label recv size := by
  let weight := declarationWeight blocks b K h decl label recv size
  have words (i : ℕ) (hi : i < l.groups) : l.weight input i = weight i :=
    (image.weight_eq ⟨i,hi⟩).trans (by simp only [weight,declarationWeight,dite_eq_left hi])
  have load := loads_congr t.r l.groups (l.weight input) weight words
  have total : (∑ i ∈ Finset.range l.groups, l.weight input i) = ∑ i ∈ Finset.range l.groups, weight i :=
    Finset.sum_congr rfl (fun i hi => words i (Finset.mem_range.mp hi))
  unfold capacities declarationCapacity
  rw [load,total]
  rfl

/-- At a fixed public geometry a header is eligible exactly when its
coordinate minimizes its announced row sums and those rows fit the shared
greedy schedule. Range is checked separately on the incoming bits. -/
def broadcastAllowed {n d cap : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ)
    (raw : Broadcast n d cap) : Prop :=
  let decl : LengthDeclaration n d := (Fin.ofNat (n+1) (readCode (n+1) raw.1),
    fun pair j => readCode (cap+1) (raw.2 pair j))
  LocalRow.declaredMinimum raw ∧ declarationCapacity R X blocks b K h decl label recv size

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalHonestDeclarationBudget.lean
section

/-! # Admission of the true cube declaration before its native execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical VPVNP VPVNP.MotifBase TeamScales Filter
open scoped BigOperators
open private range_sum from OAI.Computability.BorderVNP.CubeScatterPaddingLayout

variable {l : Layout} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ}

/-- The pure row declaration satisfies both integer guards as soon as the
total cost and each individual symbol obey the paper's balancing estimates. -/
theorem declarationCapacity_of_cost {X R : ℕ}
    (total : (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(R+1) : ℕ) : ℚ)/1024)
    (maxGroup : ∀ u, jointCost blocks b K h D label recv w u ≤ (X : ℚ)/1024) :
    declarationCapacity R X blocks b K h D label recv w := by
  let weight := declarationWeight blocks b K h D label recv w
  let f := fun i => TeamNative.unscale (weight i)
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  have word (i : Fin l.groups) : f i.val = jointCost blocks b K h D label recv w i := by
    simp only [f,weight,declarationWeight,dite_eq_left i.isLt,TeamNative.unscale_scaledWeight,jointCost]
  have sum : (∑ i ∈ Finset.range l.groups, f i) = ∑ u, jointCost blocks b K h D label recv w u := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => word i)
  have mean : (∑ i ∈ Finset.range l.groups, f i)/((R : ℚ)+1) ≤ (X : ℚ)/1024 := by
    rw [sum]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at total
    linarith only [total]
  refine ⟨fun j => (budget.le_teamLimit _).mpr ?_,(budget.le_totalLimit _).mpr ?_⟩
  · have seen (v : ℚ) (hv : v ∈ (List.range l.groups).map f) : 0≤v ∧ v≤(X:ℚ)/1024 := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact ⟨by dsimp only [f,TeamNative.unscale]; positivity, (word ⟨i,List.mem_range.mp hi⟩).trans_le (maxGroup _)⟩
    have load := assigned_weight_le _ ((X:ℚ)/1024) (by positivity) seen j
    rw [range_sum] at load
    change TeamNative.unscale (TeamNative.loads R weight l.groups j) ≤ (X : ℚ)/256
    rw [congrFun (TeamNative.loads_unscale R weight l.groups) j]
    change assignGroups ((List.range l.groups).map f) (fun _ => 0) j ≤ _
    linarith only [load,mean,show (0:ℚ)≤X by positivity]
  · have additive : TeamNative.unscale (∑ i ∈ Finset.range l.groups, weight i) = ∑ i ∈ Finset.range l.groups,f i := by
      simp only [f, TeamNative.unscale, Nat.cast_sum, Finset.sum_div]
    change TeamNative.unscale (∑ i ∈ Finset.range l.groups, weight i) ≤ (X:ℚ)*((R+1 : ℕ) : ℚ)/1024
    rw [additive,sum]
    exact_mod_cast total

end Cube.GroupWeights

namespace Diagonal.FixedCube

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights VPVNP TeamScales Filter
open scoped BigOperators

/-- A single eventual range suffices for every selector of the fixed integer
family and every published network satisfying the group and delivery volume
estimates. Both integral capacity guards hold before a native run is chosen. -/
theorem eventually_declarationCapacity {F : Type*} [Field F] (cube : FixedCube F)
    {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r R : ℕ) (l : Layout) (blocks : ℕ) (A : Type*) [Fintype A]
      (decl : LengthDeclaration cube.pred l.groups) (select : Packet cube.pred l.groups blocks → Selector cube.pred cube.copies cube.h)
      (label : Fin l.cells → Label (cube.pred+1) l.groups) (recv : A → Fin l.cells) (size : A → ℕ),
      1 ≤ r → (R+1 : ℝ) ≤ (k:ℝ)^(2*α) → l.groups=alphabet α k →
      blocks=blocksFor (exterior ξ r k*(R+1) : ℕ) (cube.h*cube.b) (l.groups^(cube.pred+1)) →
      passesLengths cube.b cube.width select decl →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits size => recv j.1) u) label ≤
        4*((exterior ξ r k*(R+1) : ℕ) : ℝ)/((l.groups^(cube.pred+1) : ℕ) : ℝ)) →
      (∑ j, size j) ≤ 3*(R+1)*r*literal α k →
      declarationCapacity R (exterior ξ r k) blocks cube.b cube.copies cube.h decl label recv size := by
  let M := cube.h*cube.width+MotifWidths.selectorBits cube.copies (Fintype.card (Edge (cube.pred+1))) cube.h+1
  have gap : 8*α*((cube.pred+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (cube.pred+1) (cube.h*cube.b) M cube.block_pos gap,
    eventually_ge_atTop 1] with k room hk
  intro r R l blocks A _ decl select label recv size hr hR groups count pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (R+1) hr (by omega) (by exact_mod_cast hR)
  rw [←groups] at small localCap pad
  rw [←count] at pad
  have hd : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have packet : M ≤ M*(2^cube.pred*(cube.h*cube.b)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) cube.block_pos)
  apply declarationCapacity_of_cost (l := l)
  · exact sum_jointCost_le_cut (label := label) (recv := recv) cube.width select pass (exterior ξ r k*(R+1))
      cube.tolerance cube.scale_sqrt (cube.cost _ _ hd select) (by simpa only [Nat.cast_add,Nat.cast_one] using small)
      pad (dataCap _ data)
  · exact jointCost_le_symbol_budget cube.width select pass (exterior ξ r k) R M
      (Nat.succ_pos _) hd ((Nat.le_succ _).trans packet) balanced localCap pad

end Diagonal.FixedCube

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeDemandAdmission.lean
section

/-! # Every honest declaration of the signed seven-word packet is admitted -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Diagonal Diagonal.CellEntries
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights TeamScales Filter
open scoped BigOperators Classical
open private list_get_sum from OAI.Computability.BorderVNP.CellPacketGeometrySiteSort

open private read_write from OAI.Computability.BorderVNP.CubeGroupChargeBounds

private theorem allowed_of_canonical {n d blocks b h K s R X : ℕ} {Cell A : Type*} [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (amount : A → ℕ)
    (sel : Packet n d blocks → Selector n K h)
    (ok : declarationCapacity R X blocks b K h
      (chosen b s sel,subtotals itemRow (crossCount b s sel) (chosen b s sel)) label recv amount) :
    broadcastAllowed R X blocks b K h label recv amount (broadcast b s sel) := by
  refine ⟨(RoutingISA.LocalRow.broadcast_passes_minimum b s sel).2,?_⟩
  let raw := broadcast b s sel
  have eqn : (Fin.ofNat (n+1) (readCode (n+1) raw.1),
      fun (pair : Sym2 (Fin d)) (j : Fin (n+1)) => readCode (declarationCap n d blocks b h s+1) (raw.2 pair j)) =
      (chosen b s sel,subtotals itemRow (crossCount b s sel) (chosen b s sel)) := by
    apply Prod.ext
    · apply Fin.ext
      simp only [raw,broadcast,read_write,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (chosen b s sel).isLt]
    · funext pair j
      simp only [raw,broadcast,read_write]
  exact eqn.symm ▸ ok

/-- On the calibrated range, every selector on the physical mean-balanced
packet passes the independent public-capacity test. The rows, their
destinations and their widths come from the actual seven-word directory. -/
theorem eventually_packet_admission {F : Type} [Field F] (cube : FixedCube F)
    {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r R d C : ℕ) {netDim ne np : ℕ}
      {P : Type} [Fintype P] {bits : P → ℕ} (N : Network netDim P bits)
      (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (gap : ℕ) (bounds : dir.DestinationBounds) {Team : Type} [Fintype Team] (teams : Fin (R+1) ≃ Team)
      (hd : 0 < d) (localMass : ℕ),
      let X := exterior ξ r k
      let list := rows N cell edge port dir old live gap
      let recv := receiver N cell edge port dir old live gap bounds
      let amount := fun j : Fin list.length => list[j.val].width
      ∀ budget : PackedLabelBudget N cell recv amount ((R+1)*X : ℕ) localMass (d^(cube.pred+1)),
      let placed := packet N cell edge port dir old live gap bounds cube teams hd budget
      1 ≤ r → (R+1 : ℝ) ≤ (k:ℝ)^(2*α) → d = alphabet α k →
      dir.teams=R+1 → dir.processors=r → dir.literal=literal α k → 0<dir.fields →
      dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      ∀ select : Packet cube.pred d placed.blocks → Selector cube.pred cube.copies cube.h,
      broadcastAllowed R X placed.blocks cube.b cube.copies cube.h placed.label recv amount
        (broadcast cube.b cube.width select) := by
  filter_upwards [cube.eventually_declarationCapacity hα hξ hgap] with k charge
  intro r R d C netDim ne np P _ bits N cell edge port dir old live gap bounds Team _ teams hd localMass X list recv
    amount budget placed hr hR groups dt dp dl fields tail select
  let index := chosen cube.b cube.width select
  let decl := (index,subtotals itemRow (crossCount cube.b cube.width select) index)
  apply allowed_of_canonical placed.label recv amount select
  have written := dir.populated_width (privatePair N cell edge port dir old live gap)
    (livePair N cell edge port dir old live gap) bounds.processors fields bounds.block tail
  change (list.map Directory.Row.width).sum ≤ dir.teams*((dir.fields+1)*(dir.processors*dir.literal)) at written
  rw [list_get_sum,dt,dp,dl] at written
  have f : dir.fields+1≤3 := by have hi := bounds.fields; omega
  have total : (∑ i, amount i) ≤ 3*(R+1)*r*literal α k := by
    exact written.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f)).trans_eq (by ring))
  have bal := (meanPackedLoads N cell recv amount (List.finRange C) (List.nodup_finRange _) (by ext; simp)
    cube.pred d hd budget).2
  have block : placed.blocks=blocksFor (X*(R+1) : ℕ) (cube.h*cube.b) (d^(cube.pred+1)) := by
    rw [Nat.mul_comm X]; rfl
  -- The arithmetic estimate uses just the symbol and cell dimensions.
  let dimensions : GroupWeights.Layout := ⟨0,0,d,cube.pred+1,0,0,0,0,C,0,0,0,0,0,0⟩
  apply charge r R dimensions placed.blocks (Fin list.length) decl select placed.label recv amount hr hR groups block
    ((passesLengths_iff cube.b cube.width select decl).2 rfl)
  · rw [Nat.mul_comm X]
    exact bal
  · exact total

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPacketAdmission.lean
section

/-! # Eligible cube headers on the calibrated signed histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admit" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- The eligible header test on the one packet per attained history, with
the actual receiver and width of every delivered private or exterior field. -/
def AdmitsSignedPackets {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (count : (fan S)^T*copies=R+1)
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) α ξ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge),
  ∀ (lit : G.program.length+t = literal α n) (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D axes d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let dir := freeDirectory R r (G.program.length+t) ell tiles block ((fan S)^T*tiles) desc
    let bounds := (calibrated G lit order pos W tag sites edges ports table words ready).choose
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ (hd : 0 < BorderVNP.Cube.alphabet α n) (hp : (fieldSewParams G axes d).Valid)
      (q : (packHistory bottom M.epoch T).Index) {cells : ℕ}
      (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ),
      let state := ((packHistory bottom M.epoch T).term q).val
      let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
      let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
      let old := originalDescriptionRows M bottom q dir rfl order
      let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
      let edge := FieldExport.mergedEdges (fieldSewParams G axes d) hp state.rows.edge
      let port : FreeBlock R tiles ↪ Fin ((R+1)*tiles) := finProdFinEquiv.toEmbedding
      let list := NativeDemands.rows N cell edge port dir old live gap
      let recv := NativeDemands.receiver N cell edge port dir old live gap bounds
      let packet := plan.signedPackets count G order pos W tag sites edges ports table words ready cube α ξ
        calibrated lit hd hp number gap q
      ∀ select : BorderVNP.Cube.Packet cube.pred (BorderVNP.Cube.alphabet α n) packet.blocks →
          BorderVNP.Cube.Selector cube.pred cube.copies cube.h,
        BorderVNP.Cube.Physical.broadcastAllowed R (exterior ξ r n) packet.blocks cube.b cube.copies cube.h
          packet.label recv (fun i : Fin list.length => list[i.val].width) (BorderVNP.Cube.Physical.broadcast cube.b cube.width select)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open TeamScales Filter ExternalSew ParseBatch ParseBatchVerifier Prewire
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- All sufficiently large lengths of this single chosen schedule admit
every original routed selector on the same cube packets as the numbered
polynomial expansion, uniformly over the later rows and pin valuations. -/
theorem JointSchedule.eventually_signed_packet_admission {F : Type} [Field F] (cube : FixedCube F)
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule scales E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs scales.τ n
    let copies := width n scales.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work, ∃ count : (fan S)^T*copies=R+1,
      ∃ calibrated : plan.SignedLabelRows count (b.physical.link n) (cube.pred+1) scales.α ((scales.τ:ℝ)/5),
        plan.AdmitsSignedPackets cube scales.α ((scales.τ:ℝ)/5) count calibrated := by
  have pos : 0 < (scales.α:ℝ) := by exact_mod_cast scales.alpha_pos
  filter_upwards [b.eventually_signed_label_rows header,b.eventually_geometricSeedStorage header,b.eventually_lengths 0,
    RoutingOutputs.NativeDemands.eventually_packet_admission cube pos scales.label_slack.1
      (by simpa only [Nat.cast_add,Nat.cast_one] using scales.label_slack.2.2)]
    with n rows storage length admission
  intro r d T copies R work plan
  obtain ⟨count,calibrated⟩ := rows work plan
  refine ⟨count,calibrated,?_⟩
  intro t pins inner Edge _ G lit order pos g len st W tag ns ne np sites edges ports table words ready dir
    bounds bottom M hd hp q cells number gap state N cell old live edge port list recv packet select
  have budget := (calibrated G lit order pos W tag sites edges ports table words ready).choose_spec q number edge port gap
  have heads := (Nat.mul_comm copies ((fan S)^T)).trans count
  have tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) := by
    change _ ≤ (R+1)*r*((G.program.length+t)/2)
    rw [←heads,lit]
    exact storage.2.2.2.2
  exact admission r R (BorderVNP.Cube.alphabet scales.α n) cells N cell edge port dir old live gap bounds
    (CellEntries.SewnTape.teamNumber (fan S) T copies R count).symm hd (TeamScales.width n (1/4)) budget (stretch_one ..)
    (by simpa only [Nat.cast_add,Nat.cast_one] using length.teams.2) rfl rfl rfl lit (by decide : 0<2) tails select

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocatedSignedGrid.lean
section

/-! # The selected signed seed grid and the physical directory used by its frozen table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Shortening.PublicCapacity EnrichedOuter ExternalSew TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar FieldProcessor
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q A B j)
    (header n : ℕ)

local notation "batch" => stretch b.ρ n
local notation "axes" => Fintype.card (Epoch.Cube D)
local notation "start" => CoverScale.initialDepth (Epoch.Cube D) batch n
local notation "depth₀" => start-1
local notation "tileCount₀" => GridHosts.tileCount axes depth₀
local notation "tileBlock" => GridHosts.inputBlockWidth batch n axes depth₀
local notation "epochs₀" => epochs scales.τ n
local notation "copies₀" => width n scales.α
local notation "teams₀" => b.physical.teamsPred n
local notation "link₀" => b.physical.link n
local notation "word₀" => b.physical.word n
local notation "xi" => (scales.τ:ℝ)/5

/-- Public dimensions, source-storage ceilings and the two compatible
packet admissions on the same rounded signed grid, before any input pin. -/
structure LocatedSignedGridAt : Prop where
  /-- Reinsert the initial frozen-grid layer. -/
  depth_eq : depth₀+1 = start
  /-- The deck index enumerates precisely the initial sites. -/
  tiles_eq : tileCount₀ = CoverScale.sites (Epoch.Cube D) start
  /-- The replicated output teams fill the physical processor array. -/
  count : (fan S)^epochs₀*copies₀ = teams₀+1
  /-- Each input block has a physical address. -/
  block_pos : 0 < tileBlock
  /-- The unrounded input ports fit the chosen physical link. -/
  block_le : tileBlock ≤ link₀
  /-- At least one bit is available per public logarithm. -/
  log_pos : 1 ≤ logWidth batch n
  /-- Public word width is the phase-degree power used by the packet budget. -/
  word_eq : word₀ = (logWidth batch n)^(E+2)
  /-- The arithmetic link length agrees with the physical processor scale. -/
  link_eq : link₀ = TeamScales.link xi (teams₀+1) n
  /-- The final shape still contains a port of the initial grid. -/
  sites_pos : 0 < (boundaryShape S (depth₀+1) epochs₀).sites
  /-- The seed description and record fields fit the storage ceiling. -/
  geometricStorage : SeedStorage axes n batch depth₀ copies₀ epochs₀ (fan S) S.recordFactor header scales.α
  /-- The public seed program fits the same storage ceiling. -/
  programStorage : SeedStorage axes n batch depth₀ copies₀ epochs₀ (fan S) S.publicProgramFactor header scales.α
  /-- Original descriptor words, body capacities and the complete
  retransmitted literal volume fit the actual processor tail. -/
  literalRanges :
    let capacity := seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth n batch axes depth₀ (header*logWidth batch n) (BottomGridBank.bodyBudget capacity)
    let tail := literal scales.α n/2
    0<tail ∧ capacity≤n ∧ desc≤n ∧ desc≤tail ∧
      ((fan S)^epochs₀*tileCount₀)*desc≤(teams₀+1)*batch*tail
  /-- The native field, count vector and factor header fit on the actual
  paid/cube scalar numbering. The chosen hardware word extends the short
  chronology width in the packet input certificate. -/
  packetNumerals :
    let mass := S.publicProgramFactor^epochs₀*initialMass (D:=D) n batch depth₀ copies₀ header
    let birth := max 2 (max copies₀ (seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))))
    let coefficient := (birthWordCoefficient G+8)*(BankCharges.bound G+1)*(S.populationFactor+2)
    let scalar := max (15*mass) (boundary S (depth₀+1) epochs₀).sites +
      max (max birth (coefficient*(mass+1))) (max 1 (15*mass))+1
    let hooks := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    ∀ w ≥ 60*logWidth batch n,
      FrozenPacketNumerals G (fun z => cube.scalarNumber G (.inl z)) hooks (header*logWidth batch n) w scalar mass

  /-- The same label rows admit the boundary packets for this physical team count. -/
  packets : ∀ work, ∀ plan : SeedPlan S n batch depth₀ epochs₀ copies₀ header work,
    ∃ labels : plan.SignedLabelRows count link₀ (cube.pred+1) scales.α xi,
      plan.AdmitsSignedPackets cube scales.α xi count labels

  /-- The actual sewn private grid bounds every cell's supplied words. -/
  cellLoads : ∀ work, ∀ plan : SeedPlan S n batch depth₀ epochs₀ copies₀ header work,
    plan.SewnCellLoads count link₀
  /-- The real per-cell stride includes the original descriptors, supplied
  words, report gap and the final one-word sentinel. -/
  placementSpan :
    let bytes := seedDescriptionWidth n batch axes depth₀ (header*logWidth batch n)
      (BottomGridBank.bodyBudget (seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))))
    ∀ gap supplied, gap≤n^2 → supplied≤TeamScales.width n (1/5:ℝ) →
      supplied+gap+((fan S)^epochs₀*tileCount₀)*bytes≤3*(batch*n)^2+1

  /-- Each actual processor has a distinct slot among the initial grid tiles. -/
  processors_le_tiles : batch≤tileCount₀
  /-- The enlarged phase degree gives enough room for every actual report
  source, counted with the selected grid depth and copy multiplicity. -/
  issuedReportScale : E+2 ≤ deg → GridReportScaleAt cube b header n
  /-- The numbered grammar labels of this very batch fit its physical word. -/
  labelFit : Branch.pairedTableParameters n (stretch b.σ n) ≤ 2^word₀

/-- All of these equalities and admissions hold on the same sufficiently
large lengths. The final site bound follows directly from the original
port rectangle retained at every epoch. -/
theorem JointSchedule.eventually_located_signed_grid : ∀ᶠ n : ℕ in atTop, LocatedSignedGridAt cube b header n := by
  filter_upwards [b.eventually_signed_grid,b.eventually_signed_packet_admission cube header,
    b.eventually_geometricSeedStorage header,b.eventually_programSeedStorage header,b.eventually_seedLiteralRanges header,
    b.eventually_frozen_packet_numerals header (Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (fun z => cube.scalarNumber G (.inl z)),b.eventually_signedSewnCellLoads header,
    b.eventually_frozen_supplied_directory header,b.eventually_frozen_grid_processors,eventually_ge_atTop 1,
    b.eventually_gridReportScale cube header,b.eventually_gridMarkWidths]
    with n grid admitted geom stored literalFit numerals loads placement procs hn report marks
  let r := stretch b.ρ n
  let h := CoverScale.initialDepth (Epoch.Cube D) r n
  let d := h-1
  have depth : d+1=h := Nat.sub_add_cancel (show 1≤h from Nat.succ_pos _)
  have tiles := (seedPortCount (D:=D) d).trans (congrArg (CoverScale.sites (Epoch.Cube D)) depth)
  have log : 1 ≤ logWidth r n := by
    rw [Shortening.PublicCapacity.public_logWidth]
    have hr : 1 ≤ r := stretch_one b.ρ n
    have pair : 1 ≤ n*r := Nat.mul_le_mul hn hr
    have two : 2 ≤ 2*n*r := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 pair
    exact (Nat.clog_mono_right 2 two).trans' (by decide)
  have physical := b.sizes hn
  have link := physical.2.1.trans (congrArg (fun R => TeamScales.link ((scales.τ:ℝ)/5) R n) physical.1.symm)
  have sites := (FrozenTape.ports_fit S (d+1)).1 (epochs scales.τ n)
  have live : 0 < (S.fanIn^S.rounds)^(epochs scales.τ n)*CoverScale.sites (Epoch.Cube D) (d+1) :=
    Nat.mul_pos (pow_pos (pow_pos S.positiveFanIn _) _) Fintype.card_pos
  refine ⟨depth,tiles,grid.1,grid.2.1,grid.2.2,log,physical.2.2.1,link,live.trans_le sites,geom,stored,literalFit,numerals,?_,?_,placement,procs,report,marks.1⟩
  · intro work plan
    obtain ⟨_,labels,packets⟩ := admitted work plan
    exact ⟨labels,packets⟩
  · intro work plan
    exact (loads work plan).choose_spec

variable {cube b header n}

/-- Every original power bit uses a shift below the word width of this grid. -/
theorem LocatedSignedGridAt.wordFit (grid : LocatedSignedGridAt cube b header n) :
    logWidth (stretch b.ρ n) n ≤ b.physical.word n := by
  rw [grid.word_eq]
  exact Nat.le_self_pow (by omega) _

/-- Physical sites, cable blocks and retained source bundles in the selected
directory on a wiring whose true program-plus-literal length is known. -/
theorem LocatedSignedGridAt.directory (grid : LocatedSignedGridAt cube b header n)
    {time pins ell inner : ℕ} {Edge : Type} (wiring : Wiring teams₀ batch time pins ell inner n Edge)
    (literalSize : wiring.program.length+time = literal scales.α n) (linkEq : ell=link₀) (desc : ℕ) :
    freeDirectory teams₀ batch (wiring.program.length+time) ell tileCount₀ tileBlock
      ((fan S)^epochs₀*tileCount₀) desc = b.signedStartupDirectory n desc := by
  unfold JointSchedule.signedStartupDirectory
  unfold GridHosts.inputBlockWidth
  rw [literalSize,linkEq,grid.tiles_eq]
  rfl

/-- The emitted packet inputs for the very directory read by the frozen
table, including its actual paid-scalar numbering. This instantiates the
calendar's directory bounds through the physical wiring identity. -/
theorem LocatedSignedGridAt.packet_inputs (grid : LocatedSignedGridAt cube b header n)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor volume : ℕ)
    (checked : CalendarOutputAt cube b φ q adv c k factor volume n)
    {time pins ell inner : ℕ} {Edge : Type} (wiring : Wiring teams₀ batch time pins ell inner n Edge)
    (literalSize : wiring.program.length+time = literal scales.α n) (linkEq : ell=link₀)
    (order : Fin tileCount₀ ≃ (Fin axes → Deck (depth₀+2)))
    (position : (Fin axes → Deck (depth₀+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1}) (desc : ℕ) :
    let sites := tileCount₀
    let origins := (fan S)^epochs₀*sites
    let dir := freeDirectory teams₀ batch (wiring.program.length+time) ell sites tileBlock origins desc
    let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (depth₀+1) epochs₀)
    let g := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    SignedPacketInputBounds S (depth₀+1) epochs₀ cells ((teams₀+1)*sites) (60*logWidth batch n) word₀
      (logWidth batch n) E volume g (Boundary.seedFormat wiring order position copies₀)
      {dir with sites := sites,entries := origins} rfl (fun z => cube.scalarNumber G (.inl z)) := by
  intro sites origins dir cells g
  have eqn : dir=b.signedStartupDirectory n desc := grid.directory wiring literalSize linkEq desc
  rw [eqn]
  exact (checked.2.2 wiring order position desc (fun z => cube.scalarNumber G (.inl z))).2

/-- The actual zero-tail tape registered before the field literals has the
source program length, both cut fields, sorter setup and complete free field.
Its directory therefore uses the same description width, tile numbers, and
replicated entries as the one used for the signed startup. -/
theorem LocatedSignedGridAt.template_directory {k : ℕ} (grid : LocatedSignedGridAt cube b header (k+1))
    (pins : ℕ) :
    let n := k+1
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Epoch.Cube D) r n-1
    let tiles := GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
    let blockSize := GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube D)) d
    let T := epochs scales.τ n
    let R := b.physical.teamsPred n
    let w := b.physical.word n
    let ξ := (scales.τ:ℝ)/5
    let link := TeamScales.link ξ (R+1) n
    let ec := Wires.sortExponent (block ξ n)
    let eval := signedBody (cube.cubeID G)
    let physical := cube.signedSiteProgram G
    let len := freeWidth physical scales.α 32 64 r w n
    let tail := setupWidth (w+1) n+(prefixCapacity r 32 64 w n+1+len)
    let time := TeamContraction.cutWidth n+tail
    let cap := seedBoxCapacity n r (Fintype.card (Epoch.Cube D)) d
      (Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D))))
    let desc := seedDescriptionWidth n r (Fintype.card (Epoch.Cube D)) d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
    ∀ geo : Scale physical ((withStartup eval).slots+1) 64 32 scales.α ξ r n R w ec,
      let template := tapeTemplate (R:=R) (r:=r) (regs:=64) (w:=w) (e:=ec) (width:=w+1)
        (link:=link) (k:=k) (a:=tail) physical geo.fits pins
      template.program.length+time = literal scales.α n ∧
        freeDirectory R r (template.program.length+time) link tiles blockSize ((fan S)^T*tiles) desc =
          b.signedStartupDirectory n desc := by
  intro n r d tiles blockSize T R w ξ link ec eval physical len tail time cap desc geo template
  have length : template.program.length+time=literal scales.α n := geo.literalSize
  exact ⟨length,grid.directory template length grid.link_eq.symm desc⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocatedSignedSourceBounds.lean
section

/-! # The actual original block and retained program fit the short frozen history words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Shortening.PublicCapacity EnrichedOuter ExternalSew TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar FieldProcessor
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K F : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {cube : FixedCube K} {a E p Q A B j : ℕ} {s : EpochScales S (cube.pred+1) a}
    {b : JointSchedule.{0} s (E+1) p Q A B j} {n header : ℕ}

/-- Taking the numerical certificate at the short word bounds the entire loaded
program. It also bounds the original replicated block inside the actual base mass. -/
theorem LocatedSignedGridAt.source_bounds (grid : LocatedSignedGridAt cube b header n) :
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let copies := width n s.α
    let short := 60*logWidth r n
    let L := S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d copies header
    copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d < 2^short ∧ 15*L < 2^short := by
  intro r d copies short L
  let axes := Fintype.card (Cube D)
  let deg := Fintype.card (Direction axes)
  let K₀ := seedBoxCapacity n r axes d deg
  let H := seedChannelWidth n r axes d
  let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget K₀)
  have cap : GridHosts.inputBlockWidth r n axes d ≤ K₀ := by dsimp only [K₀,seedBoxCapacity]; omega
  have block : copies*GridHosts.inputBlockWidth r n axes d ≤ initialMass (D:=D) n r d copies header := by
    have h : GridHosts.inputBlockWidth r n axes d ≤ 2*K₀+desc+(2*deg+1)*H := by omega
    change _ ≤ seedPublicBase deg+12+810487*K₀+copies*(2*K₀+desc+(2*deg+1)*H)
    exact (Nat.mul_le_mul_left copies h).trans (Nat.le_add_left _ _)
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have loaded : initialMass (D:=D) n r d copies header ≤ L := Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
  have raw := (grid.packetNumerals short le_rfl).operands
  have lower (mass site scalar w : ℕ) (hr : max (15*mass) site+scalar+1<2^w) : 15*mass<2^w := by omega
  have room : 15*L < 2^short := lower L _ _ short raw
  exact ⟨block.trans_lt (loaded.trans_lt (by omega)),room⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarBoxHeaderRoom.lean
section

/-! # The original signed box length fits its own header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cover Epoch Packing Packing.DeckGrid Crossing Branch PackedHistoryCircuit TeamScales GeometryAdviceRate
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

private theorem description_fits_seed_header {D n r d copies header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (replicated : 0<copies) (wide : 0<header)
    (budget : 1+initialMass (D:=D) n r d copies header ≤ TeamScales.width n (1/2)) :
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
    seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap) < 2^(header*logWidth r n) := by
  intro axes cap
  let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
  let term := 2*cap+desc+(2*Fintype.card (Direction axes)+1)*seedChannelWidth n r axes d
  have upper := Nat.le_mul_of_pos_left term replicated
  have packet : desc ≤ initialMass (D:=D) n r d copies header := by
    change desc ≤ seedPublicBase (Fintype.card (Direction axes))+12+810487*cap+copies*term
    have inside : desc≤term := by dsimp only [term]; omega
    omega
  have capped : TeamScales.width n (1/2) ≤ n := by
    unfold TeamScales.width
    apply Nat.floor_le_of_le
    have root := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by exact_mod_cast hn)
      (show (1/2:ℝ)≤1 by norm_num)
    simpa only [Real.rpow_one] using root
  have log := (GeometryAdviceRate.indexWidths hr hn).2.1
  have maximum := (Nat.le_pow_clog (by decide : 1<2) (n+1)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (log.trans (Nat.le_mul_of_pos_left _ wide)))
  change desc<_
  omega

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

include cal in
/-- The original seed reserves each entire description below the true
factor-header capacity, uniformly before selecting a history or a bundle. -/
theorem SignedCalendarAt.frozenDescription_headerRoom
    (grid : LocatedSignedGridAt cube b header (l+1)) [Fact (8≤header)] :
    let r := stretch b.ρ (l+1)
    let d := CoverScale.initialDepth (Cube D) r (l+1)-1
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity (l+1) r axes d (Fintype.card (Direction axes))
    seedDescriptionWidth (l+1) r axes d (header*logWidth r (l+1)) (BottomGridBank.bodyBudget cap) <
      2^(header*logWidth r (l+1)) := by
  have copies : 0<TeamScales.width (l+1) scales.α := by
    by_contra! empty
    have zero := Nat.eq_zero_of_le_zero empty
    have count := grid.count
    simp only [zero,Nat.mul_zero] at count
    omega
  exact description_fits_seed_header (D:=D) (Nat.succ_pos l) (stretch_one b.ρ (l+1)) copies
    (by have wide : 8≤header := Fact.out; omega) cal.seed.choose_spec.choose_spec.2.2.2.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPrefixFinishCalibration.lean
section

/-! # The physical directories and word sizes used after the signed calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open GeometryAdvice Packing.RoutingOutputs CellPacketGeometry TerminalCells
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.SignedTaskArena

/-- In the public geometry output the primary descriptor sort follows the
37 scalar controls. Both fit before the routed packet bank, including the
entire padded primary payload. -/
theorem signed_finish_directories (t : Layout) (A : StartupArena)
    (candidates reserve gates originals live p d depth field w chunks : ℕ) :
    let fresh := A.next+7*candidates
    let ordinary := signedGridOutputCount t.cube.cables t.cube.cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctl := controlsBase dest t.cube.cables t.cube.cells originals live
    let start := packetBase dest t.cube.cables t.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (t.cube.cells+1) chunks ctl (Total p d) depth
    t.cube.header.header = Allocation.stop fresh reserve gates outputs field w →
      t.p.sorted = dirs.sorted → t.p.padded = dirs.padded → t.cube.cells ≤ t.p.report.cells →
      t.SparsePlacement A.frame ctl ∧ t.p.sorted+t.p.padded ≤ t.cube.header.packetBase ∧
        ctl+37 ≤ t.cube.header.packetBase := by
  intro fresh ordinary outputs dest ctl start dirs base sorted padded cells
  have frame : A.frame+112 ≤ fresh := by
    dsimp only [fresh,StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have left : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have lower : dest ≤ ctl := by dsimp only [ctl,controlsBase,bases]; omega
  have low : A.frame+112 ≤ ctl := frame.trans (left.trans lower)
  have row : start=ctl+37 := rfl
  have spread : t.p.sorted=start+(2^p+2^p) ∧ t.p.padded=2^d := ⟨sorted,padded⟩
  have region : start+((2^p+2^p)+(2^d+2^d))=dest+ordinary := by
    dsimp only [ordinary,start,signedGridOutputCount,packetBase,controlsBase,bases,count,Total]
    omega
  have high : dest+ordinary ≤ t.cube.header.header := by
    calc
      dest+ordinary ≤ dest+outputs := Nat.add_le_add_left (Nat.le_add_right ..) _
      _ ≤ t.cube.header.header := by
        rw [base]
        change dest+outputs ≤ dest+outputs+_+_
        omega
  have head : t.cube.header.header ≤ t.cube.header.packetBase := by
    unfold CubeHeaderInstall.Inputs.packetBase; omega
  have bank := t.open_table_order.1
  have split : ctl+37 ≤ t.p.sorted := by rw [spread.1,row]; exact Nat.le_add_right ..
  have full : t.p.sorted+t.p.padded ≤ t.cube.header.header := by
    apply le_trans _ (region.le.trans high)
    rw [spread.1,spread.2]; omega
  have below : ctl+37 ≤ t.cube.header.header := split.trans ((Nat.le_add_right ..).trans full)
  exact ⟨⟨low,(low.trans (Nat.le_add_right ..)).trans split,Or.inl split,below.trans bank,full.trans bank,cells⟩,
    full.trans head,below.trans head⟩

end PackedHistoryCircuit.Retained

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation
open FiniteEvaluator VPVNP.BurstRAM

/-- The physical parameters allocate a full machine word for every count and
exactly the scalar argument width for every cube table. The vertex count seen
by the lookup is bounded by the complete enumeration reserved in this arena. -/
theorem physical_finish_widths (arena : CubeArena.Layout) (dirs : GeometryDirectories)
    (n bundles marked params exponentWidth gadgets w fieldWidth bodyCap frame ctl : ℕ)
    (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ)
    (pub : Arg → Word w) (owner : Fin arena.header.d → ℕ) (team demand : ℕ)
    (data : Data arena.n arena.header.d arena.header.blocks arena.b arena.h arena.K arena.s) :
    let task : Layout := ⟨arena,id,physicalParameters arena dirs n bundles marked params exponentWidth gadgets w fieldWidth bodyCap⟩
    (reportLayout task.before task.after frame ctl params fieldWidth bodyCap arena.stop).countWidth = w ∧
      Tally.argumentWidth arena.n arena.b arena.h arena.K arena.s = task.p.report.cubeWidth ∧
      (gadgetLookup task pub owner team demand data).frame.count ≤ task.p.report.vertices :=
  ⟨rfl,rfl,CubeAllocation.team_count arena data.axis owner team⟩

/-- The high-water word bounds the team number and the report dimension,
including a team with an empty actual vertex enumeration. -/
theorem Layout.finish_word_room (t : Layout) {w u v k : ℕ} (fit : t.endAddress w u v k < 2^w) :
    0 < w ∧ t.dim < 2^w ∧ t.cube.teams < 2^w ∧ t.before.limit < 2^w := by
  have teams : t.cube.teams ≤ t.cube.hostDirectory+2*t.cube.cells := by
    unfold CubeArena.Layout.hostDirectory CubeArena.Layout.pairDirectory CubeArena.Layout.ownerBase; omega
  have before := (teams.trans t.open_table_order.2.1).trans t.open_table_order.2.2
  have extent : t.before.start ≤ t.before.limit := by rw [t.before.footprint]; omega
  have between : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have post : t.after.start ≤ t.after.fresh := by rw [t.after.footprint]; omega
  have localBase : t.after.fresh ≤ t.after.localBase := Nat.le_add_right ..
  have one : 1 < 2^w := by
    unfold endAddress entry DiagonalResidueRAM.gateBase at fit
    omega
  have pos : 0 < w := by cases w with | zero => simp at one | succ n => omega
  unfold endAddress entry valuation tallyBits DiagonalResidueRAM.gateBase at fit
  exact ⟨pos,by omega,by omega,by omega⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPrefixFinishCalibration.lean
section

/-! # The selected signed finish fits the original reader and real geometry directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open DiagonalTallyAllocation BorderVNP.Cube

/-- Length-only data for the positive finish, common to all teams, histories
and private outcomes. The two directory bounds reach the packet base because
the installed problem may read that bank after the sparse instruction. -/
structure Layout.FinishAddresses (task : Layout) (initial : StartupArena)
    (ctl reserve axes groups cap width w query guesses gates : ℕ) : Prop where
  endFit : task.endAddress w query guesses gates < 2^w
  position : initial.next ≤ task.cube.header.header
  headerSize : initial.header = PositiveFields.width reserve axes groups cap task.cube.teams task.dim width
  widthFit : width ≤ w
  wordPos : 0<w
  reportDim : task.dim<2^w
  teamsFit : task.cube.teams<2^w
  place : task.SparsePlacement initial.frame ctl
  sortedHi : task.p.sorted+task.p.padded ≤ task.cube.header.packetBase
  ctlHi : ctl+37 ≤ task.cube.header.packetBase
  reportWidth : task.p.report.countWidth = w
  digitsFit : Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s = task.p.report.cubeWidth
  vertices : task.cube.vertexCap = task.p.report.vertices
  idFit : ∀ e, task.id e < task.p.report.gadgets
  controlAbove : initial.next ≤ ctl
  geometryAbove : initial.next ≤ task.p.sorted

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- One length threshold certifies the true signed call and finish addresses
of every admitted reader on the frozen installation. The public header and
the gate ceiling are fixed before an individual report return is chosen. -/
theorem JointSchedule.eventually_frozen_finish_addresses (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc U degree field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.FinishAddresses initial ctl reserve cube.pred symbols cap W W query guesses reader.gates := by
  obtain ⟨_,_,calibrated⟩ := b.eventually_frozen_signed_task cube φ q f hf c k headerFactor
  filter_upwards [calibrated] with n selected
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc U degree field live p d depth chunks
    ceiling dir cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  have outputRoom : GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) :=
    (Nat.le_add_left ..).trans receipt.2.2.2
  have measured := selected l index seed chart reader charged desc ceiling outputs field dirs fieldPos outputRoom
  have endFit : task.endAddress W query guesses reader.gates < 2^W := measured.2.1
  have bounds := task.finish_word_room endFit
  obtain ⟨place,sortBound,ctlBound⟩ := Retained.signed_finish_directories task initial dir.candidates
    reserve ceiling entries live p d depth field W chunks rfl rfl rfl le_rfl
  have fromFresh : initial.next+7*dir.candidates ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have controlAbove : initial.next ≤ ctl := ((Nat.le_add_right ..).trans fromFresh).trans
    (by dsimp only [ctl,controlsBase,bases]; omega)
  have geometryAbove : ctl ≤ task.p.sorted := by
    change ctl ≤ (ctl+37)+(2^p+2^p)
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨endFit,measured.2.2.1,rfl,le_rfl,bounds.1,bounds.2.1,bounds.2.2.1,
    place,sortBound,ctlBound,rfl,rfl,rfl,
    fun e => (Fintype.equivFin (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width) (.inr e)).isLt,
    controlAbove,controlAbove.trans geometryAbove⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSignedPostWindows.lean
section

/-! # Post-call capacities of the selected signed geometry and reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- At one length threshold, every admitted chart and frozen signed emitter
has the same public and local work windows. The capacities refer to the
actual task above its appended bank packet, including the separate reader
and the report widths of that chosen chart. -/
theorem JointSchedule.eventually_frozen_signed_post_windows (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor U degree lg : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.FinishAddresses initial ctl reserve cube.pred symbols cap W W query guesses reader.gates ∧
            task.FinishWindows r W p d (Nat.clog 2 (r*(2*l+1)+1)) (exterior ((s.τ:ℝ)/5) r n)
              ⌈RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (R+1)⌉₊
              ⌈RoutingISA.Evaluator.localWork (cube.pred+1) lg s.α ((s.τ:ℝ)/5) r n (R+1)⌉₊ reader.charge := by
  filter_upwards [b.eventually_startup_post_rates (aux:=φ ∘ cube.table) (q:=q) cube f hf c k,
    b.eventually_frozen_finish_addresses cube φ q f hf c k headerFactor,eventually_ge_atTop 1] with n rates addresses hn
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc field live p d depth chunks
    ceiling dir cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  have room := addresses l index seed chart reader charged desc U degree field live p d depth chunks
    hist order fit emit x fieldPos receipt
  let axes := Fintype.card (Epoch.Cube D)
  have cost := rates l index chart reader charged
    (Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field W) X
    cells cables dir.candidates reserve entries (DeckGrid.seedSiteCapacity n r axes (start-1))
    (headerFactor*logWidth r n)
    (BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes))))
    (cube.cubeID G) dirs
  let bits := Nat.clog 2 (r*(2*l+1)+1)
  have slots : task.cube.teams*(task.p.parameters*bits) ≤ r := cost.1
  have emitted : Total p d ≤ outputs :=
    ((((Nat.le_add_left (Total p d) 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
      (Nat.le_add_left ..)).trans (Nat.le_add_right ..)
  have ξle : (s.τ:ℝ)/5≤1 := by linarith [s.tau_small,s.alpha_small]
  have caps := RoutingISA.Evaluator.ScheduleClock.post_window_capacities (a:=cube.pred+1) (D:=lg) (α:=s.α) (ξ:=(s.τ:ℝ)/5)
    hn (stretch_one b.ρ n) (Nat.succ_pos R) ξle room.wordPos fieldPos emitted receipt.2.2.2 slots
  exact ⟨room,slots,cost.2,caps.1,caps.2.1,caps.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedFeasiblePost.lean
section

/-! # Numerical inputs of the native post on the selected frozen signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Static inputs common to all issued arguments on one deployed signed tape.
The bounds refer both to the original startup and to the frozen geometry. -/
structure Layout.DeployedFeasiblePost (task : Layout) (A : StartupArena) (dir : Packing.Directory.Layout)
    (ctl reserve axes groups cap w query guesses gates indices r wp wd digits outside publicCost localCost reader teams parameters scalars : ℕ) : Prop where
  addresses : task.FinishAddresses A ctl reserve axes groups cap w w query guesses gates
  windows : task.FinishWindows r w wp wd digits outside publicCost localCost reader
  teamCount : task.cube.teams=teams
  dimension : task.dim=parameters+scalars
  parametersAt : task.p.parameters=parameters
  scalarsAt : task.p.report.gadgets=scalars
  positive : 0<task.cube.h*task.cube.b
  alphabet : 0<task.cube.header.d
  directories : ∀ pp lp, (dir.directory pp lp).length+task.cube.header.d.choose 2 ≤ task.cube.maxRows
  readerCopied : (6+3*gates+query)*w≤A.copied
  readerIndices : indices≤A.count
  frameRoom : A.frame+30<2^w

namespace Layout.DeployedFeasiblePost

variable {task : Layout} {A : StartupArena} {D : Packing.Directory.Layout}
    {ctl reserve axes groups cap w query guesses gates indices r wp wd digits outside publicCost localCost reader teams parameters scalars : ℕ}
    (fit : task.DeployedFeasiblePost A D ctl reserve axes groups cap w query guesses gates indices r wp wd digits
      outside publicCost localCost reader teams parameters scalars)

include fit in
/-- The true scanner uses this task's two scratch banks, the cube sentinel
and one full physical word for each submitted counter. -/
theorem report (frame : ℕ) :
    let L := reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
    L.zeroAddr=task.cube.stop ∧ L.countWidth=w ∧ L.parameters=task.p.parameters ∧ L.gadgets=task.p.report.gadgets :=
  ⟨rfl,fit.addresses.reportWidth,rfl,rfl⟩

include fit in
/-- Reading ordinary operand zero of the deployed packet bank yields the
untruncated frame address of the retained startup. -/
theorem headOfOperands {bits off : ℕ} (u : Fin A.teams) (packet : ReferencePacket w bits)
    (ordinary bank : Arg → Word w) (issued : bank=(A.operands u off packet).bank ordinary) :
    (bank 0).val=A.frame := by
  rw [issued]
  change A.frame % (2^w)=A.frame
  exact Nat.mod_eq_of_lt ((Nat.le_add_right A.frame 30).trans_lt fit.frameRoom)

end Layout.DeployedFeasiblePost
end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- One physical chart and geometry receipt supply all scalar, directory and
startup bounds needed by the issued post, uniformly over the later returned
preparations, routing selectors and report words. -/
theorem JointSchedule.eventually_deployed_feasible_post (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor U degree lg : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.DeployedFeasiblePost initial dir ctl reserve cube.pred symbols cap W query guesses reader.gates
              ((par+2)*(lim+6)) r p d (Nat.clog 2 (r*(2*l+1)+1)) (exterior ((s.τ:ℝ)/5) r n)
              ⌈RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (R+1)⌉₊
              ⌈RoutingISA.Evaluator.localWork (cube.pred+1) lg s.α ((s.τ:ℝ)/5) r n (R+1)⌉₊
              reader.charge (R+1) par scalars := by
  filter_upwards [b.eventually_frozen_signed_post_windows cube φ q f hf c k headerFactor U degree lg,
    b.physical.eventually_nativePackets (G:=G) (aux:=φ ∘ cube.table) (q:=q) f hf c k 1,
    eventually_ge_atTop 1] with n selected packets hn
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc field live p d depth chunks ceiling dir
    cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  obtain ⟨addr,windows⟩ := selected l index seed chart reader charged desc field live p d depth chunks
    hist order fit emit x fieldPos receipt
  have counted : reader.packetBitCount=W*(6+3*reader.gates+query+81)+(par+2)*(lim+6) := rfl
  let sample := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := packets chart reader charged 0 0 0 0 0 (fun _ => 0)
  change 1*(sample.bits.length+_+_+1+_) < r at budget
  let dummy : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bitCount : sample.bits.length=reader.packetBitCount := reader.packetAt_length dummy
  have copied : reader.packetBitCount≤r := by omega
  have litPos : 1 ≤ lit := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 0 ≤ 1-(s.α:ℝ)/3 by linarith [s.alpha_small]))
  have readPins : (par+2)*(lim+6) ≤ initial.count := by
    change _ ≤ r*lit
    exact ((Nat.le_add_left _ _).trans (counted ▸ copied)).trans (Nat.le_mul_of_pos_right _ litPos)
  have readEntries : (6+3*reader.gates+query)*W ≤ initial.copied := by
    change _ ≤ reader.packetBitCount
    rw [counted,Nat.mul_comm (6+3*reader.gates+query)]
    exact (Nat.mul_le_mul_left W (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  have groupPos : 0 < alphabet s.α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn : 0<(n:ℝ)) _)
  refine ⟨addr,windows,rfl,rfl,rfl,rfl,cube.block_pos,groupPos,?_,readEntries,readPins,?_⟩
  · intro pp lp
    change (dir.directory pp lp).length+symbols.choose 2 ≤ dir.candidates+symbols.choose 2
    exact Nat.add_le_add_right (dir.directory_length_le pp lp) _
  · exact (task.reader_room initial addr.position readPins readEntries addr.endFit).1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReportSupplyStride.lean
section

/-! # The returned source word and real report tail fit a single frozen cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales DiagonalTallyCellReports Packing
open scoped BigOperators

private theorem groupWeight_le_total {J C : ℕ} (home : Fin J → Fin C) (source : Fin J → ReportBundle) (c : Fin C) :
    weightedCopies ((BundleDirectory.sourceRows home c.val).map source) ≤ ∑ j, (source j).useCount := by
  let f := fun j => (source j).useCount
  have sub : (BundleDirectory.sourceRows home c.val).Sublist (List.finRange J) := List.filter_sublist
  have charge := (sub.map f).sum_le_sum (fun x _ => Nat.zero_le x)
  simpa only [weightedCopies,List.map_map,Function.comp_def,List.finRange,List.map_ofFn,List.sum_ofFn,f] using charge

/-- A single receiving team's source report fits its actual cell stride.
Only the immutable original bundle roster is counted when bounding one
bucket of locally observed multiplicities. -/
theorem Layout.FinishWindows.reportSupplyStride {t : Layout} {r w p d expBits X P L reader n J : ℕ}
    (windows : t.FinishWindows r w p d expBits X P L reader) (hr : 1≤r) (hn : 1≤n)
    (word : t.p.report.countWidth=w) (uses : t.p.report.uses=t.cube.teams*(t.p.parameters*expBits))
    (stride : 3*(r*n)^2+1 ≤ t.cube.cellStride) (source : Fin J → ReportBundle)
    (home : Fin J → Fin t.cube.cells) (expanded : ∑ j,(source j).useCount ≤ t.p.report.uses)
    (m : ℕ → ℕ) (offsets : ℕ) (c : Fin t.cube.cells)
    (supplied : m (offsets+2*t.cube.cables+c.val) ≤ width n (1/5:ℝ)) :
    m (offsets+2*t.cube.cables+c.val) +
      (t.p.report.gadgets*t.p.report.countWidth + weightedCopies ((BundleDirectory.sourceRows home c.val).map source)) ≤ t.cube.cellStride := by
  have small : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num : (1/5:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have dim : t.p.report.gadgets ≤ t.dim+1 := (Nat.le_add_left ..).trans (Nat.le_succ _)
  have rectangle := windows.rectangle
  have counts : t.p.report.gadgets*t.p.report.countWidth ≤ r := by
    rw [word]
    calc
      _ ≤ (t.dim+1)*(w+1) := Nat.mul_le_mul dim (Nat.le_succ _)
      _ ≤ (512*(t.cube.teams+1))*((t.dim+1)*(w+1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = 512*(t.cube.teams+1)*(t.dim+1)*(w+1) := by ring
      _ ≤ _ := (Nat.le_add_right ..).trans rectangle
  have bits := (groupWeight_le_total home source c).trans (expanded.trans (uses ▸ windows.slots))
  have square := Nat.le_self_pow (by decide : 2≠0) (r*n)
  have size := (Nat.le_mul_of_pos_left n hr).trans square
  have batches := (Nat.le_mul_of_pos_right r hn).trans square
  omega

end RoutingISA.SignedTaskArena

namespace Diagonal

open Crossing Branch Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open RoutingISA RoutingISA.SignedTaskArena GeometryAdvice TeamScales TeamContraction.ProcessorSlots
open DiagonalTallyCellReports
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] {D M : ℕ} [NeZero D] {G : PaidIdentity F D M}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The selected arena's width, global occurrence capacity and cell stride
are exactly those used by the emitted local allocation. The threshold data
and original roster suffice for arbitrary receiving memory. -/
theorem JointSchedule.frozenSignedTask_reportSupplyStride (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) (hn : 1≤n) :
    let r := stretch b.ρ n
    let w := b.physical.word n
    let expBits := Nat.clog 2 (r*(2*l+1)+1)
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    ∀ {p d X P L reader J : ℕ}, task.FinishWindows r w p d expBits X P L reader →
      ∀ (source : Fin J → ReportBundle) (home : Fin J → Fin task.cube.cells),
      (∑ j,(source j).useCount) ≤ task.p.report.uses → ∀ (m : ℕ → ℕ) (offsets : ℕ) (c : Fin task.cube.cells),
      m (offsets+2*task.cube.cables+c.val) ≤ width n (1/5:ℝ) →
      m (offsets+2*task.cube.cables+c.val) +
        (task.p.report.gadgets*task.p.report.countWidth + weightedCopies ((BundleDirectory.sourceRows home c.val).map source)) ≤ task.cube.cellStride := by
  intro r w expBits task p d X P L reader J windows source home expanded
  exact windows.reportSupplyStride (stretch_one b.ρ n) hn rfl rfl le_rfl source home expanded

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedDictionaryRoom.lean
section

/-! # Fitting the actual fixed cube dictionary on the selected signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover TeamScales RoutingISA PackedHistoryCircuit.Normalized

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)
    (cube : FixedCube K) {S : SiteSchedule G} {a extra E d Q A B j : ℕ}
    {s : EpochScales S a extra} (b : JointSchedule s E d Q A B j)

/-- Every literal of the actual fixed cube table fits a selected RAM word,
uniformly over its later chart, selector, raw exterior and private claims. -/
theorem JointSchedule.eventually_signed_dictionary_values :
    ∀ᶠ n : ℕ in atTop, CubeConstants.valueBound (cube.cubeID G) < 2^(b.physical.word n) := by
  let bound := CubeConstants.valueBound (cube.cubeID G)
  filter_upwards [eventually_ge_atTop (max 1 bound)] with n large
  have hn : 1 ≤ n := (le_max_left ..).trans large
  let r := stretch b.ρ n
  have fitted := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r (stretch_one ..))
  have grow : logWidth r n ≤ (logWidth r n)^(E+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [(b.sizes hn).2.2.1]
  exact ((le_max_right 1 bound).trans large).trans_lt
    (fitted.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) grow))

end Diagonal

namespace RoutingISA.SignedTaskArena

open DiagonalTallyPacketEmit
open private lookup_order from OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
open private deck_room from OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
open private payload_room from OAI.Computability.BorderVNP.DiagonalSignedPublicationPins

/-- The concrete signed arena places the full constant dictionary between
the fixed frame and the paid physical word bound. -/
theorem Layout.signed_dictionary_addresses (t : Layout) {frame w : ℕ}
    (base : frame+112 ≤ t.cube.header.header) (room : t.after.packed ≤ 2^w) :
    frame+112 ≤ t.cube.stop ∧ CubeConstants.arenaEnd t.cube.stop t.id < 2^w := by
  obtain ⟨head,pack,ends,pub,_⟩ := lookup_order t
  have vertex : t.cube.vertexBase ≤ t.cube.publicBase :=
    (Nat.le_add_right ..).trans_eq t.cube.separated.2.2.1
  refine ⟨(((base.trans head).trans pack).trans ends).trans (vertex.trans pub),?_⟩
  simpa only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn] using deck_room t room

/-- The two factors needed by the owned scanner already fit its physical
arena, including unused mixed-radix packet trials. -/
theorem Layout.signed_owned_scan_words (t : Layout) {frame w : ℕ} (fit : t.cube.ReplayRoom w frame) :
    t.cube.header.d^(t.cube.n+1) ≤ 2^w ∧
      Cube.Physical.Owned.packetTrials t.cube.n t.cube.header.d t.cube.header.blocks*(t.cube.h*t.cube.s) < 2^w := by
  have rows := t.cube.writer_order
  obtain ⟨_,_,_,_,pair,host,pairs,stop⟩ := rows
  have power : t.cube.alphabet ≤ t.cube.alphabet^2 := Nat.le_self_pow (by decide) _
  have lfit := fit.stopFit
  have first : t.cube.alphabet ≤ 2^w := by omega
  refine ⟨first,?_⟩
  obtain ⟨_,_,packets,pub,_⟩ := lookup_order t
  have vertex : t.cube.vertexBase ≤ t.cube.publicBase :=
    (Nat.le_add_right ..).trans_eq t.cube.separated.2.2.1
  have p := Nat.pow_le_pow_right (Nat.mul_pos fit.alphabet fit.alphabet) (Nat.le_succ t.cube.n)
  have count := Nat.mul_le_mul_right t.cube.header.blocks (Nat.mul_le_mul_right 2 p)
  have width := (payload_room t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s).2
  have raw := Nat.mul_le_mul count width
  have paid : Cube.Physical.Owned.packetTrials t.cube.n t.cube.header.d t.cube.header.blocks*(t.cube.h*t.cube.s) ≤ t.cube.packetEnd :=
    raw.trans (Nat.le_add_left _ _)
  exact paid.trans_lt ((packets.trans (vertex.trans pub)).trans_lt fit.stopFit)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
