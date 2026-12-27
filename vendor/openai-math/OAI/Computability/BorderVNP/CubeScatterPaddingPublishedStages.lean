-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.PackedHistogram
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedInheritedFlatValue
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.CellSparseExteriorNative
import OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.TransmissionSenderCount
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.TransmissionStartupRate
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.PackedBankProfileRowSize
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.CubeScatterPaddingBanksOutside

-- OAI/Computability/BorderVNP/PackedEnrichedTotalPayload.lean
section

/-! # Total box payload on a true selected shortening history

Expanded records charge each original or newly installed box at its physical
tile. On the calibrated cover the number of occupied tiles is at most the
bottom slot count and the propagated local cap fits within the input length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Epoch Epoch.Round Cover Shortening
open scoped Classical

/-- Sum of the payload stored in all physical boxes, counted by their reduced site. -/
theorem SiteCap.sum_payload_le {D d : ℕ} {K : Type*} {P I : Type} [Fintype P] [Fintype I]
    {bits : P → ℕ} {p : Pack D P bits K} {L : ℝ} {r : SiteRoutes p I d L}
    {fields : RecordData p.layout} {B : ℕ} (h : SiteCap r fields true B) :
    ∑ v, fields.payload v ≤ CoverScale.sites I d * B := by
  have loc (tile : I → Deck (d+1)) := h tile
  exact (payload_sum_le_tiles fields.prior fields.payload (fun v => reduceMove d (r.origin v)) B
    (fun tile => (Nat.le_add_left _ _).trans (loc tile))).trans_eq
    (congrArg (· * B) (card_eq_sites I d _))

end Packing.PhysicalEpochs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing PhysicalEpochs
open PublicCapacity Diagonal TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}
variable {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (fields : RecordData bottom.val.pack.layout)

set_option maxHeartbeats 900000 in
/-- Total physical host payload on each genuine selected history. -/
theorem historyFields_total_payload_le (B : ℕ) (hbase : SiteCap bottom.val.route fields true B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    ∑ v, (M.historyFields bottom fields t q).payload v ≤
      CoverScale.sites (Cube D) (depth S start t) * (S.recordFactor^t * B) :=
  (M.historyFields_bound bottom fields true B hbase t q).sum_payload_le

/-- The selected schedule's cover and calibrated growth give a quadratic
bound for every terminal host payload together, on the same history. -/
theorem historyFields_total_payload_at_scale {a x : ℕ} (scales : EpochScales S a x)
    {n r B : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hsite : (CoverScale.sites (Cube D) start : ℝ) ≤ r*(n : ℝ)^(9/10 : ℝ))
    (small : 1+B ≤ width n (1/2:ℝ)) (hbase : SiteCap bottom.val.route fields true B)
    (t : ℕ) (ht : t ≤ epochs scales.τ n) (q : (packHistory bottom M.epoch t).Index) :
    ∑ v, (M.historyFields bottom fields t q).payload v ≤ (r*n+1)^2 := by
  have expo : (n:ℝ)^(9/10:ℝ) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ))
      (by norm_num : (9/10:ℝ) ≤ 1)
  have hstart : CoverScale.sites (Cube D) start ≤ r*n := by
    exact_mod_cast hsite.trans (mul_le_mul_of_nonneg_left expo (Nat.cast_nonneg _))
  have tiles : CoverScale.sites (Cube D) (depth S start t) ≤ r*n :=
    (PublicCapacity.tiles_mono (Cube D) (Nat.succ_le_succ (Nat.sub_le start (S.drop*t)))).trans hstart
  have cap := (SelectedSchedule.caps_le_length S scales hn small).1 t ht
  rw [SelectedSchedule.boundary_add] at cap
  have per : S.recordFactor^t * B ≤ n := (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans cap
  have bound := (M.historyFields_total_payload_le bottom fields B hbase t q).trans (Nat.mul_le_mul tiles per)
  have rn : n ≤ r*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hr
  exact bound.trans ((Nat.mul_le_mul (Nat.le_add_right ..) (rn.trans (Nat.le_add_right ..))).trans_eq (sq _).symm)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedReaderBounds.lean
section

/-! # Numerical residue-reader bounds for the actual public program's assigned paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u v

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance readerBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype

/-- On each genuine assigned term of (11.2), every input to the chosen
residue entry lies in its physical field. The start and packet hypotheses
are precisely the measured loads of this installed profile. The uniform
length threshold is supplied by `JointSchedule.eventually_reader_tally_inputs`. -/
theorem assigned_reader_bounds {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{v} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    (degree : ℕ) :
    let t := assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift t.exponents) ∧
    (∀ l, t.exponents l < 2^b.physical.tally (k+1)) ∧
    (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits (k+1)) ∧
    (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally (k+1)) := by
  subst r s R cn cd
  intro t
  let payload := ∑ v, (M.historyFields bottom fields T u.1).payload v
  have measured := M.historyFields_total_payload_at_scale bottom fields scales
    (Nat.succ_pos k) (stretch_one b.ρ (k+1)) cover small seedCap T time u.1
  apply room k rfl occupied occupied_le Gadget degree t payload measured
  intro g
  have h := assigned_counts_bound p fit W position free count M bottom installed y hy pos hg
    packet cubePos bank fields ord i u g
  exact packed ▸ h

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedNativeRowBounds.lean
section

/-! # Native tally and multiplicity widths for the actual enriched arithmetic term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u v

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativeBoundsBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype


/-- The shared tally field can represent all current-owner rows and their
totals for this genuine assigned history. The dense multiplicity field at
each physical scalar ID stores the very same sum with its smaller width. -/
theorem native_reader_bounds {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{v} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    {U : ℕ} (scalar : Gadget ≃ Fin U) (degree : ℕ) :
    let t := assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u
    let rows := nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift t.exponents) ∧
      (∀ team j, rows team j < 2^b.physical.tally (k+1)) ∧
      (∀ j, (∑ team, rows team j) < 2^b.physical.tally (k+1)) ∧
      (∀ g : Fin U, (∑ team, rows team (Fin.natAdd (pairedTableParameters (k+1) s) g)) <
        2^b.physical.multBits (k+1)) := by
  intro t rows
  obtain ⟨fit₀,param,gmult,gcount⟩ := assigned_reader_bounds p fit W position free count M bottom installed y hy pos hg
    packet cubePos bank cube scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap
    time ord i u occupied occupied_le packed degree
  let t' := t.numberScalars scalar
  have eq (j : Fin (pairedTableParameters (k+1) s + U)) :
      (∑ team, rows team j) = ∑ team, DiagonalTallyRAM.tallyRow t' team j :=
    sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u j
  have sumFits (j : Fin (pairedTableParameters (k+1) s + U)) :
      (∑ team, rows team j) < 2^b.physical.tally (k+1) := by
    refine Fin.addCases (fun p => ?_) (fun g => ?_) j
    · exact ((eq (Fin.castAdd U p)).trans (DiagonalTallyRAM.tallyRow_parameter t' p)).le.trans_lt (param p)
    · exact ((eq (Fin.natAdd (pairedTableParameters (k+1) s) g)).trans (DiagonalTallyRAM.tallyRow_gadget t' g)).le.trans_lt
        (gcount (scalar.symm g))
  refine ⟨fit₀,fun team j => ?_,sumFits,fun g => ?_⟩
  · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (rows j _)) (Finset.mem_univ team)).trans_lt (sumFits j)
  · exact ((eq (Fin.natAdd (pairedTableParameters (k+1) s) g)).trans (DiagonalTallyRAM.tallyRow_gadget t' g)).le.trans_lt
      (gmult (scalar.symm g))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedRealization.lean
section

/-! # Realization on the common tape used by the native program and the parsed verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Branch Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ProcessorSlots ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator VPVNP.BurstRAM ResidueBox ResidueIndex ResiduePins
open scoped BigOperators Classical

universe u

variable {D m start T : ℕ} [NeZero D] {K₀ K : Type} [Field K₀] [Field K] {e : PaidIdentity K D m}
    (cube : FixedCube K₀) (φ : K₀ →+* K) {S : Normalized.SiteSchedule e}
    {shape : ℕ → Shape} {Word₀ : ℕ → Type} [∀ t, Fintype (Word₀ t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w₀ : ℕ → ℕ → ℕ}
    {R r link k axes gridDepth a regs w ec width s copies mult tally pin cd q : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    {C : CommonField e (φ ∘ cube.table) q k s ord} (chart : AdvisedBranch C)
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r mult tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => Fin ((h+2)*pin) → Bool
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits

variable (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word₀ j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w₀) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-- Row-major original team indices of the wired bottom network. -/
noncomputable local instance columnBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable (packet : ∀ hist, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cube.pred cd cube.b cube.h cube.copies (network p fit position free count M bottom installed hist))
    (bank : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))

local notation "G" => SewnTape.wiring p fit free ((h+2)*pin)
local notation "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "Y" => (chart.gadgets ∘ Sum.inl)
local notation "Paths" => assignedPath (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
  Sum.inl hg packet Sum.inr bank
local notation "Terms" => assigned (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
  Sum.inl hg packet Sum.inr bank ord

/-- Combine the true numbered expansion and the accepted wired execution on exactly
the same pins, literal data, sorter, public history and private assignments. The
producer of a live column must supply its returning physical path bijections. -/
noncomputable def realizationOfWiredRuns
    (delivered : ∀ (raw : Raw) z, let lane := freeLane hg (gridRoom G Fintype.card_pos) z
      bank raw lane.1 lane.2 = freeBits G raw z)
    (id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ) (gen : Fragment IO)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (limit burst : ℕ)
    (modes : ∀ j : Idx, signedContraction (G).slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args
          ((codec).encode j) limit burst ((k+1)^25) ext u)
    (reject : ∀ (j : Idx) ext, ¬ PositiveExterior G args ((codec).encode j) w ext →
      (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args
        ((codec).encode j) limit burst ((k+1)^25) ext u) = 0)
    (runs : ∀ j : Idx, reader.WiredPinExecution id gen G args mac pub reg limit burst Paths Terms j)
    (bounds : ∀ (raw : Raw) (a : Paths raw), let z := Terms raw a
      Fits (chart.pinRadius (R+1) r) (parameterShift z.exponents) ∧
      (∀ i, z.exponents i < 2^tally) ∧ (∀ g, ∑ u, z.counts u g < 2^mult) ∧ (∀ g, ∑ u, z.counts u g < 2^tally)) :
    reader.Realization (TeamContraction.cutWidth (k+1)+a) link (Wires.innerWidth r regs w ec width)
      (Wires.Edge r regs w ec width) where
  wiring := G
  Path i := Paths ((codec).encode i)
  pathFinite _ := inferInstance
  assigned i := Terms ((codec).encode i)
  expansion i := numbered_expansion (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
    Sum.inl hg packet Sum.inr _root_.id bank ord chart.gadgets (fun _ => rfl) (cube.chart_valid φ chart)
    ((codec).encode i) (delivered ((codec).encode i))
  column j := (runs j).column (modes j) (reject j) bounds

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeTallyClock.lean
section

/-! # Charged time of returning signed tally paths for arbitrary common guesses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA
open DiagonalTallyMaterialize (Operand)
variable {w : ℕ}

/-- A real return forces the local subtotal check, even when the other teams' claims
are arbitrary. Its trace therefore has the measured runtime of the matching local row. -/
theorem allocated_return_cost (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac allocateAndEvaluate s m es t mt) :
    traceCost es ≤ allocateTallies.slots+a.work w os := by
  obtain ⟨bs,u,mu,first,ha,image,dir,out,ptr⟩ := allocateTallies_runs a pub mac s m p h.seed h.fit h.frameFit
  have source := a.source_after_allocation pub m mu os xs p h.fit image dir out ptr h.operands h.operandsDisjoint
    h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths
  obtain ⟨v,mv,pre,tail,rfl,alloc,exec⟩ := Runs.seq_iff.mp run
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) alloc
  have matched := evaluateTallies_sound a pub mac u mu os xs p source exec
  obtain ⟨gs,z,mz,go,hg,_,_⟩ := evaluateTallies_runs a pub mac u mu os xs p source matched
  obtain ⟨eq,_,_⟩ := go.unique_of_deterministic (by decide) exec
  exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha (eq ▸ hg))

/-- The runtime record-pointer adjustment and both subsequent tally stages meet their actual
work bound on every admitted common prefix. -/
theorem aligned_return_cost (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os := by
  have room : (pub 0).val+35 < 2^w := (Nat.add_lt_add_left (by decide : 35<101) _).trans h.frameFit
  obtain ⟨bs,u,mu,first,ha,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1 room
    (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  obtain ⟨v,mv,pre,tail,rfl,align,exec⟩ := Runs.seq_iff.mp run
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) align
  have next := allocated_return_cost a pub mac u mu os xs p (h.after_align image) exec
  rw [show traceCost (bs++tail) = traceCost bs+traceCost tail from VPVNP.RAMBuckets.cost_append ..]
  omega

end DiagonalTallyRAM

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM DiagonalTallyRAM
open DiagonalTallyMaterialize (Operand)
variable {w : ℕ}

/-- The complete actual post-cell stage first resolves packet IDs, then appends the cube
operands, then runs the true aligned allocator and verifier. -/
theorem signedFinish_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (finishExpansion signedOccurrences) s m es t mt ↔
      Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs
        (.seq DiagonalTallyCubeSuffix.appendCubeOperands alignedAllocateAndEvaluate)) s m es t mt := by
  constructor
  · intro run
    obtain ⟨v,mv,pre,tail,rfl,occ,done⟩ := Runs.seq_iff.mp run
    obtain ⟨u,mu,bs,other,rfl,ids,next⟩ := Runs.seq_iff.mp occ
    obtain ⟨z,mz,gs,rest,rfl,app,prepare⟩ := Runs.seq_iff.mp next
    have final := alignedAllocateAndEvaluate_iff_finish.mpr (prepare.seq done)
    simpa only [List.append_assoc] using ids.seq (app.seq final)
  · intro run
    obtain ⟨u,mu,bs,other,rfl,ids,next⟩ := Runs.seq_iff.mp run
    obtain ⟨z,mz,gs,rest,rfl,app,go⟩ := Runs.seq_iff.mp next
    obtain ⟨v,mv,pre,tail,rfl,prepare,done⟩ := Runs.seq_iff.mp (alignedAllocateAndEvaluate_iff_finish.mp go)
    simpa only [finishExpansion,signedOccurrences,Code.block,List.append_assoc] using
      (ids.seq (app.seq prepare)).seq done

/-- Charge every real tally return from the measured ID and cube-operand prefixes and the
actual sparse arena, without assuming a correct common claim from the other teams. -/
theorem signedFinish_cost {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    {ids args : List (TeamRAM.Event w)} {u mu v mv}
    (ident : Runs pub mac DiagonalTallyPacketEmit.producePacketIDs s m ids u mu)
    (append : Runs pub mac DiagonalTallyCubeSuffix.appendCubeOperands u mu args v mv)
    (a : Arena) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (ready : AlignedAllocationInput a pub mv os xs p) (run : Runs pub mac (finishExpansion signedOccurrences) s m es t mt) :
    traceCost es ≤ traceCost ids+traceCost args+alignTallies.slots+allocateTallies.slots+a.work w os := by
  obtain ⟨s₁,m₁,ps,rest,rfl,r₁,tail⟩ := Runs.seq_iff.mp (signedFinish_iff.mp run)
  obtain ⟨rfl,rfl,rfl⟩ := ident.unique_of_deterministic (by decide) r₁
  obtain ⟨s₂,m₂,qs,endTrace,rfl,r₂,go⟩ := Runs.seq_iff.mp tail
  obtain ⟨rfl,rfl,rfl⟩ := append.unique_of_deterministic (by decide) r₂
  have cost := aligned_return_cost a pub mac v mv os xs p ready go
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at cost ⊢
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReturningOperands.lean
section

/-! # Extracting the local sum bound from the aligned tally evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter DiagonalTallyMaterialize
open private supplied_ptr_bound from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
open private supplied_fits from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
open private supplied_unchanged from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
open private resident_congr from OAI.Computability.BorderVNP.PackedDirectoryLoop
open private recordsAt_congr from OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
open private seq_tail from OAI.Computability.BorderVNP.PackedDirectoryLoop

/-- The actual operand descriptors and the genuine returning bytecode imply the
natural sum bound at every local coordinate. The supplied common claims and the
values of the verified polynomial are immaterial for this implication. -/
theorem Arena.guards_of_evaluate {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ)
    (fit : a.Fits w (pub 0).val) (resident : a.frame.resident pub m) (ptr : (m ((pub 0).val+44)).val=p)
    (source : supplied m a.fresh p os) (count : os.length=a.count) {es t mt}
    (run : Runs pub mac evaluateTallies s m es t mt) :
    (∀ o ∈ os, o.pair.1<a.dim) ∧ ∀ c<a.dim, a.localRow os c<2^w := by
  have room : a.fresh+2*a.count<2^w := fit.frameFit.2.2.1
  have lo := fit.dir
  have pi : p<2^w := ptr ▸ (m ((pub 0).val+44)).isLt
  have frame : frameAt pub m p a.fresh os.length := ⟨ptr,resident.2.2.1,resident.2.2.2.1.trans count.symm⟩
  obtain ⟨_,v,material,_,_,_⟩ := materialize_runs pub mac s m os p a.fresh a.fresh frame source le_rfl
    (by omega) (supplied_ptr_bound m _ _ os source pi (by omega)) (count ▸ room)
  have stored := resident_congr a.frame pub m (storeAll m a.fresh os) resident
    (fun j _ hj => storeAll_before m a.fresh j os (by omega))
  obtain ⟨_,u,clearRun,_⟩ := clear_runs pub mac v (storeAll m a.fresh os) a.frame stored fit.frameFit
  let initial := a.initialized m os
  have init := resident_congr a.frame pub m initial resident (fun j _ hj => a.initialized_before m os j (by omega))
  obtain ⟨_,rest⟩ := seq_tail (material.seq clearRun) (by decide) run
  obtain ⟨_,_,_,_,_,stages,_⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,z,setup,_,loaded⟩ := scatterSetup_runs pub mac initial u a.frame init fit.frameFit
  obtain ⟨_,other⟩ := seq_tail setup (by decide) stages
  obtain ⟨_,_,_,_,_,scatter,_⟩ := Runs.seq_iff.mp other
  have physical := storeAll_recordsAt m a.fresh os (supplied_fits m _ p os source)
  have recs : RecordsAt initial a.fresh (os.map Operand.pair) := recordsAt_congr _ initial _ _ physical (by
    intro j _ hj
    simp only [List.length_map,count] at hj
    have before : j<a.frame.localBase := hj
    simp [initial,Arena.initialized,cleared,Nat.not_le_of_lt before])
  obtain ⟨coords,accepted⟩ := scatter_return_guards (os.map Operand.pair) loaded
    (by simp only [List.length_map,count,Arena.frame]) (fun i _ => Or.inr (Nat.le_add_right _ i)) recs scatter
  refine ⟨fun o mem => coords o.pair (List.mem_map.mpr ⟨o,mem,rfl⟩),?_⟩
  intro c _
  exact (Nat.le_add_left _ _).trans_lt (accepted (a.frame.localBase+c))

/-- On the aligned post-operand state, the actual guard supplies every local
counter bound without any information about the other teams' private choices. -/
theorem Arena.guards_of_aligned {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ)
    (seed : a.alignedSeed pub m p) (fit : a.Fits w (pub 0).val) (frame : (pub 0).val+101<2^w)
    (ops : supplied m a.fresh p os)
    (sep : ∀ j, operandReads p os j → outsidePointers (pub 0).val j ∧ j≠(pub 0).val+34)
    (count : os.length=a.count) {es t mt}
    (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    (∀ o ∈ os, o.pair.1<a.dim) ∧ ∀ c<a.dim, a.localRow os c<2^w := by
  obtain ⟨_,u,mu,align,_,image,_⟩ := alignTallies_runs pub mac s m _ _ seed.2.1 seed.2.2.1
    (by omega) (Nat.le_add_left _ _)
  change readings mu=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  obtain ⟨_,rest⟩ := seq_tail align (by decide) run
  obtain ⟨_,q,mq,alloc,_,written,dir,_,ptr⟩ := allocateTallies_runs a pub mac u mu p
    (a.seed_after_align pub m mu p seed image) fit frame
  obtain ⟨_,ev⟩ := seq_tail alloc (by decide) rest
  refine a.guards_of_evaluate pub mac q mq os p fit dir ptr ?_ count ev
  apply supplied_unchanged m mq p a.fresh os ops
  intro j hj
  have away := sep j hj
  apply Fin.ext
  change readings mq j=readings m j
  rw [written,a.installed_outside _ _ _ _ away.1,image,Function.update_of_ne away.2]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryFlatPrivateSites.lean
section

/-! # Full private programs on the actual flat ports of an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Present the initial private banks in the nested child order of the actual history. -/
noncomputable def nestedPrivatePrograms :
    (n : ℕ) → (flat : Fin (k^n) → X) → (∀ i, Site.Programs (leaf (flat i)).layout) →
    Site.Programs (parallelLeaves leaf n (leavesEquiv k _ n flat)).layout
  | 0, _, initial => fun v => (initial 0 v).castWidth (incoming_instances _ _)
  | n+1, flat, initial => fun ⟨j,v⟩ => by
    let sub := fun i : Fin k => fun z => flat (copyIndex k n (i,z))
    let children := fun i : Fin k => (parallelLeaves leaf n (leavesEquiv k _ n (sub i))).layout
    let prior := nestedPrivatePrograms n (sub j) (fun z => initial (copyIndex k n (j,z))) v
    exact prior.castWidth ((Inherited.Parallel.incoming_eq children j v).symm.trans (incoming_instances _ _))

/-- The nested original site names resolve to the original private bank of that flat leaf. -/
theorem nestedPrivatePrograms_birth (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout)
    (v : (parallelLeaves leaf n (leavesEquiv k _ n flat)).layout.Site) :
    let u := originalNames leaf n flat v
    (nestedPrivatePrograms leaf n flat initial v).birth = (initial u.1 u.2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- The completed inner history's site programs, on the flattened ports of this output epoch. -/
noncomputable def flatPrivatePrograms : Site.Programs (flattenPack rounds (F.terminal flat q).pack).layout := by
  let src := nestedPrivatePrograms (fun z => (view 0 z).pack) rounds flat initial
  let final := F.replayPrivatePrograms store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q
  exact fun v => (final v).castWidth ((incoming_instances _ _).trans (Flat.incoming_eq rounds (F.terminal flat q).pack v).symm)

/-- The flat retained site of each original leaf still executes the private work fiber
of that leaf's very own birth program. -/
theorem flatPrivatePrograms_birth (j : Fin (k^rounds)) (v : (view 0 (flat j)).pack.layout.Site) :
    (F.flatPrivatePrograms store rows number flat initial q
      ((normalizedHosts F (namesStorage F store) flat q).site ⟨j,v⟩)).birth = (initial j v).birth := by
  let leaf := fun z => (view 0 z).pack
  let old := (originalNames leaf rounds flat).symm ⟨j,v⟩
  let src := nestedPrivatePrograms leaf rounds flat initial
  have saved : F.siteStorage store = namesStorage F store := rfl
  have h := F.replayPrivatePrograms_birth store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q old
  rw [saved] at h
  refine h.trans ?_
  have hb := nestedPrivatePrograms_birth leaf rounds flat initial old
  exact hb.trans (congrArg (fun u : (parallelPacks fun i => leaf (flat i)).layout.Site => (initial u.1 u.2).birth)
    ((originalNames leaf rounds flat).apply_symm_apply ⟨j,v⟩))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryLeafPrograms.lean
section

/-! # Initial hypotheses in the original flat copy order

The existing nested presentation takes the actual independently supplied
programs of the flat leaves. Its restriction to a child is the same nested
presentation of that child's copies, so every hypothesis can be discharged
on the original individual inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {I P K : Type} [Fintype I] [Fintype P] {bits : P → ℕ} {A : ℕ → Type*} {depth : ℕ → ℕ}
  (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))

/-- Restricting the actual nested presentation returns the programs of the
corresponding flat child block, including the original per-copy ordering. -/
theorem subInitial_nested (n : ℕ) (flat : Fin (k^(n+1)) → A 0)
    (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout) (j : Fin k) :
    subInitial (view := view) n (leavesEquiv k _ (n+1) flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) (n+1) flat initial) j =
      nestedPrivatePrograms (fun x => (view 0 x).pack) n (fun i => flat (copyIndex k n (j,i)))
        (fun i => initial (copyIndex k n (j,i))) := by
  funext v
  rfl

set_option maxHeartbeats 1200000 in
/-- Genuine field or resource properties at each original flat input imply
the corresponding base hypotheses on the nested replay. -/
theorem nestedLeaves_within (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)
    (n : ℕ) (flat : Fin (k^n) → A 0) (initial : ∀ z, Site.Programs (view 0 (flat z)).pack.layout)
    (hb : ∀ z, good 0 (flat z) (initial z)) :
    LeavesWithin (view := view) good n (leavesEquiv k _ n flat)
      (nestedPrivatePrograms (fun x => (view 0 x).pack) n flat initial) := by
  induction n with
  | zero =>
    dsimp only [LeavesWithin,nestedPrivatePrograms]
    change good 0 (flat 0) _
    refine (congrArg (good 0 (flat 0)) ?_).mpr (hb 0)
    funext v
    rfl
  | succ n ih =>
    intro j
    let sub := fun i => flat (copyIndex k n (j,i))
    let init := fun i => initial (copyIndex k n (j,i))
    change LeavesWithin (view := view) good n (leavesEquiv k _ n sub)
      (subInitial (view := view) n _ (nestedPrivatePrograms _ (n+1) flat initial) j)
    rw [subInitial_nested]
    exact ih sub init (fun i => hb (copyIndex k n (j,i)))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkFlat.lean
section

/-! # Readback on the row-major input tuple of a compiled epoch

The entire shared inner gate tree sees the canonical histogram bit tuple.
Its private programs are precisely those in the actual flattened private
replay; the per-child width witnesses follow the same copy ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork
open private leafFrames from OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1500000

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G) (read : PrivateOutput view W)

omit [NeZero D] [Field K] in
private theorem flat_leaves {σ : Type} [Fintype σ] (x : σ → Bool) (n : ℕ)
    (flat : Fin (k^n) → A 0) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (f : Fin (k^n) → Frame σ (W 0)) (hr : ∀ i, read 0 (flat i) (pr i) ((f i).eval x)) :
    PrivateLeaves read x n (leavesEquiv k _ n flat) (nestedPrivatePrograms (fun z => (view 0 z).pack) n flat pr)
      (leavesEquiv k _ n f) := by
  induction n with
  | zero =>
    dsimp only [PrivateLeaves,nestedPrivatePrograms]
    change read 0 (flat 0) _ ((f 0).eval x)
    refine (congrArg (fun s => read 0 (flat 0) s ((f 0).eval x)) ?_).mpr (hr 0)
    funext v
    rfl
  | succ n ih =>
    intro j
    let sub := fun i => flat (copyIndex k n (j,i))
    let prior := fun i => pr (copyIndex k n (j,i))
    let nested := nestedPrivatePrograms (fun z => (view 0 z).pack) (n+1) flat pr
    have eq : privateChild (leavesEquiv k _ (n+1) flat) nested j =
        nestedPrivatePrograms (fun z => (view 0 z).pack) n sub prior := subInitial_nested view n flat pr j
    change PrivateLeaves read x n (leavesEquiv k _ n sub) (privateChild (leavesEquiv k _ (n+1) flat) nested j) _
    rw [eq]
    exact ih sub prior (fun i => f (copyIndex k n (j,i))) (fun i => hr _)

/-- The flat physical gate list on the encoded local histograms has the
readback property of the exact recursively saved private programs. -/
theorem private_flat_output
    (next : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (pr : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (y : Fin k → W i.val → Bool),
      (∀ j, read i.val (c j) (pr j) (y j)) →
      read (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q pr)
        (fun z => (step i.val i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word i.val i.isLt c q)) (.inl z)))
    (flat : Fin (k^b) → A 0) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (y : Fin (k^b) × W 0 → Bool) (leaf : ∀ i, read 0 (flat i) (pr i) (fun z => y (i,z))) (q : F.Hist flat) :
    let nested := nestedPrivatePrograms (fun z => (view 0 z).pack) b flat pr
    let root := F.replayPrivatePrograms store rows number b le_rfl (leavesEquiv k _ b flat) nested q
    read b ((flatChoice F.system flat).term q) root
      (fun z => (flatEpoch step).eval (Sum.elim y (flatWord codec flat q)) (.inl z)) := by
  intro nested root
  let leafF (i : Fin (k^b)) : Frame (Fin (k^b) × W 0) (W 0) := Frame.initial fun z => (i,z)
  have readF (i) : (leafF i).eval y = fun z => y (i,z) := funext (Frame.initial_eval _ _)
  have hl := flat_leaves read y b flat pr leafF (fun i => (readF i).symm ▸ leaf i)
  exact F.private_output store rows number codec step read y next b le_rfl (leavesEquiv k _ b flat)
    nested (leavesEquiv k _ b leafF) hl q

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallySignedFinish.lean
section

/-! # The linked signed evaluator's actual post-cell execution and subtotal check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyCellReports
open private seq_assoc from OAI.Computability.BorderVNP.GeometryAdvicePrepare

/-- The linked evaluator finishes the exact cube selection and operand program, then
runs the aligned subtotal calculation, with the same trace and final RAM state. -/
theorem signedFinish_split {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt ↔
      Runs pub mac (.seq (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
        alignedAllocateAndEvaluate) s m es t mt := by
  let sel := [DiagonalTallyPacketEmit.producePacketIDs,DiagonalTallyCubeSuffix.appendCubeOperands]
  let work := [alignTallies,allocateTallies,prepareTallies]
  have split {x mx ys y my} :
      Runs pub mac Evaluator.signedOccurrences x mx ys y my ↔
        Runs pub mac (.seq (.block sel) (.block work)) x mx ys y my :=
    Runs.block_append_iff (a:=sel) (b:=work) (by decide) (by decide)
  change Runs pub mac (.seq Evaluator.signedOccurrences complete) s m es t mt ↔
    Runs pub mac (.seq (.block sel) alignedAllocateAndEvaluate) s m es t mt
  conv_lhs => rw [Runs.seq_iff]; simp only [split,← Runs.seq_iff]
  rw [← seq_assoc]
  simp only [Runs.seq_iff,alignedAllocateAndEvaluate_iff_finish,Evaluator.finishExpansion,work,Code.block]

/-- Length-only scalar seed prior to the lookup and suffix program. Their native
frame-35 update supplies the remaining realized count. -/
structure SelectedSeed {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m : Memory w)
    (raw dim teams team width : ℕ) : Prop where
  /-- Physical dimension and static local-bank endpoint. -/
  dimensions : (m ((pub 0).val+33)).val=dim ∧ (m ((pub 0).val+34)).val=post.localBase
  /-- The common raw fields and native team word. -/
  common : (m ((pub 0).val+36)).val=raw ∧ (m ((pub 0).val+38)).val=teams ∧
    (m ((pub 0).val+39)).val=team ∧ (m ((pub 0).val+40)).val=width
  /-- Physical descriptor pointer and the uniform machine word width. -/
  words : (m ((pub 0).val+44)).val=post.descriptors ∧ (m ((pub 0).val+101)).val=w

/-- Build the actual allocator inputs at the end of selected cube ID generation and
operand writing, with every common bit retained from the physically supplied old
tape and every fresh-bank inequality derived from the fixed reservation. -/
theorem SelectedSeed.alignedInput {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m mt : Memory w)
    (raw dim teams team width : ℕ) (os : List Operand) (xs : List (List Bool))
    (seed : SelectedSeed post pub m raw dim teams team width)
    (preserved : ∀ k,k<post.start → k≠(pub 0).val+35 → mt k=m k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(teams*dim)*width ≤ post.start)
    (room : post.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (validTeam : team<teams) (fitTeams : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (operands : supplied mt post.fresh post.descriptors os) (count : (mt ((pub 0).val+35)).val=os.length)
    (capacity : os.length ≤ post.bound.operands)
    (separated : ∀ k, operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (coords : ∀ o∈os,o.pair.1<dim)
    (sums : ∀ c<dim,(post.arenaFor os.length raw dim teams team width).localRow os c<2^w)
    (rawData : DiagonalTallyBits.WordsAt m raw xs) (length : xs.length=teams*dim) (sizes : ∀ b∈xs,b.length=width) :
    AlignedAllocationInput (post.arenaFor os.length raw dim teams team width) pub mt os xs post.descriptors := by
  have read (i : ℕ) (lo : i ≤ 101) (ne : i≠35) : mt ((pub 0).val+i)=m ((pub 0).val+i) :=
    preserved _ (by omega) (by omega)
  have before : post.start ≤ post.fresh := by
    rw [post.footprint]; omega
  have localBefore : post.fresh ≤ post.localBase := Nat.le_add_right ..
  have fit := post.arena_fits (frame:=(pub 0).val) (raw:=raw) (dim:=dim) (teams:=teams) (team:=team) (width:=width) (w:=w) capacity (by omega) (by omega) room validTeam fitTeams widthFit wpos
  refine ⟨post.aligned_seed pub mt raw dim teams team width os.length capacity ?_ ?_ count ?_ ?_ ?_ ?_ ?_ ?_,
    fit,by omega,supplied_mono _ (post.arena_lower capacity raw dim teams team width) _ _ operands,
    separated,?_,rfl,coords,sums,?_,length,sizes⟩
  · rw [read 33 (by decide) (by decide)]; exact seed.dimensions.1
  · rw [read 34 (by decide) (by decide)]; exact seed.dimensions.2
  · rw [read 36 (by decide) (by decide)]; exact seed.common.1
  · rw [read 38 (by decide) (by decide)]; exact seed.common.2.1
  · rw [read 39 (by decide) (by decide)]; exact seed.common.2.2.1
  · rw [read 40 (by decide) (by decide)]; exact seed.common.2.2.2
  · rw [read 44 (by decide) (by decide)]; exact seed.words.1
  · rw [read 101 (by decide) (by decide)]; exact seed.words.2
  · intro k lo _
    change raw ≤ k at lo
    unfold outsidePointers
    omega
  · apply DiagonalTallyBits.words_congr _ _ raw width _ rawData sizes
    intro k lo hi
    rw [length] at hi
    exact preserved k (by omega) (by omega)

/-- Every accepting linked native suffix verifies the actual row, even if the
common-claim tape was chosen arbitrarily. The initial selected-operand run is
unique on its original physical memory and contains no private guesses. -/
theorem signedFinish_sound {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (m mu : Memory w) (earlier : List (TeamRAM.Event w)) (os : List Operand) (xs : List (List Bool))
    (p : ℕ) (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (input : AlignedAllocationInput a pub mu os xs p)
    {es t mt} (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt) :
    ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c := by
  obtain ⟨v,mv,_,_,_,ids,tail⟩ := Runs.seq_iff.mp (signedFinish_split.mp run)
  obtain ⟨_,rfl,rfl⟩ := ids.unique_of_deterministic (by decide) prepared
  exact alignedAllocateAndEvaluate_sound a pub mac _ _ os xs p input tail

/-- Conversely, the true broadcast produces every bit of the summed natural row at
the fixed physical query location in the evaluator's linked program. -/
theorem signedFinish_runs {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (m mu : Memory w) (earlier : List (TeamRAM.Event w)) (os : List Operand) (p budget : ℕ)
    (rows : Fin a.teams → Fin a.dim → ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (cost : traceCost earlier ≤ budget) (input : AlignedAllocationInput a pub mu os (broadcast a.width rows) p)
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,input.fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t mt,Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt ∧
      traceCost es ≤ budget+(alignTallies.slots+allocateTallies.slots+a.work w os) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim,∀ j<w,mt ((a.bitFrame w).dst+(c.val*w+j))=word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨last,t,mt,run,clock,_,output⟩ := alignedAllocateAndEvaluate_natural_runs a pub mac u mu os p rows
    input.seed input.fit input.frameFit input.operands input.operandsDisjoint input.broadcastDisjoint input.count input.coords
    input.raw localCounts rowFit sumFit
  have full := signedFinish_split.mpr (prepared.seq run)
  refine ⟨_,t,mt,full,?_,ordinary_run (by decide) full,output⟩
  rw [show traceCost (earlier++last)=traceCost earlier+traceCost last from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add cost clock

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalSignedFinish.lean
section

/-! # Physical path exponents and scalar multiplicities in the linked signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)

include packets in
/-- Starting with the real selected-ID and descriptor scan, the full post-cell stage
of the linked native evaluator writes the precise parameter powers and gadget counts
of this same path. Repeated selected IDs and zero-valued scalar positions contribute
their full multiplicity. The serialized output address is length-only. -/
theorem signedFinish_physical (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (q : ReportCursor) (raw width trueAddr budget : ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected) (clock : traceCost es ≤ budget)
    (seed : SelectedSeed post pub mem raw (l.parameters+l.gadgets) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(T*(l.parameters+l.gadgets))*width ≤ post.start)
    (room : post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(l.parameters+l.gadgets)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i, (uses i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g)
    (source : UseOccurrence (teamReports tags words label team a t o reports) ≃
      {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ u, let i := (source u).val
      occurrencePair (teamReports tags words label team a t o reports) u =
        (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (digits : ∀ c g j,(reports c).counts g j=
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)) :
    let cs := teamReports tags words label team a t o reports
    let earlier := cellOperands cs q
    let f := post.suffixFrame earlier.length o.nVertex l.zeroAddr l.parameters
    let ids := fun i => (pathPacketID pos a (o.vertices i).val).val
    let os := earlier++f.packetOperands (pub 0).val trueAddr ids
    let ar := post.arenaFor os.length raw (l.parameters+l.gadgets) T t.val width
    let rows := physicalRow slot tags x pos words label team a
    supplied selected post.fresh post.descriptors os → (selected ((pub 0).val+35)).val=os.length →
    os.length ≤ post.bound.operands →
    (∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34) →
    DiagonalTallyBits.WordsAt mem raw (DiagonalTallyRAM.broadcast width rows) →
    (∀ i j,rows i j<2^width) → (∀ c, ∑ i,rows i c<2^w) →
    ∃ fs z mz, Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) state mem fs z mz ∧
      traceCost fs ≤ budget+(alignTallies.slots+allocateTallies.slots+ar.work w os) ∧
      (∀ e∈fs,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin (l.parameters+l.gadgets),∀ j<w,
        mz (post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
          (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(c.val*w+j)) =
        word w (((∑ i : Fin T,tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro cs earlier f ids os ar rows suppliedRows count cap sep rawBits rowFit sumFit
  let item (i : Fin o.nVertex) := packetOperand l.parameters (post.ids+i.val) l.zeroAddr ((pub 0).val+82) trueAddr (ids i)
  have perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair) :=
    emittedPairs_perm tags pos words label team a t o uses cells packets reports q item source align fields digits
      (fun _ => packetOperand_pair ..)
  have correct (c : Fin (l.parameters+l.gadgets)) : ar.localRow os c.val=rows t c :=
    (increment_pair_perm perm ar.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets ar.frame.localBase c useBit siteID)
  have coords (op : Operand) (hm : op∈os) : op.pair.1<l.parameters+l.gadgets := by
    obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
    rw [←eq]
    exact operands_coordinates tags pos words label team a t o uses cells packets other ho
  have sums (c : ℕ) (hc : c<l.parameters+l.gadgets) : ar.localRow os c<2^w :=
    (correct ⟨c,hc⟩) ▸ (rowFit t ⟨c,hc⟩).trans_le (Nat.pow_le_pow_right (by decide) widthFit)
  have input := seed.alignedInput post pub mem selected raw _ T t.val width os _ kept frame rawLo rawHi room
    t.isLt teamsFit widthFit wpos suppliedRows count cap sep coords sums rawBits (by simp [DiagonalTallyRAM.broadcast])
    (by intro bs hb; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb; exact length_wordBits _)
  obtain ⟨fs,z,mz,run,cost,positive,data⟩ := signedFinish_runs ar pub mac state bank mem selected es os
    post.descriptors budget rows prepared clock input (fun c => correct c) rowFit sumFit
  refine ⟨fs,z,mz,run,cost,positive,fun c j hj => ?_⟩
  have actual := data c j hj
  have dst : (ar.bitFrame w).dst = post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1 := (post.fixed_outputs cap raw _ T t.val width w).2.2.2
  rw [dst] at actual
  exact actual.trans (congrArg (fun u : ℕ => word w (u.testBit j).toNat)
    (sum_physicalRow slot tags x pos words label team a c))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalSignedClaim.lean
section

/-! # Inverting an arbitrary common claim at the physical signed native tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v=c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- On an arbitrary returning selected-operand prefix, the checked cell and packet
observations recover the actual local row of the physical path. The common tape can
still contain any claimed bits. This provides the concrete allocator inputs for the
all-team inversion of the common broadcast. -/
theorem signedClaim_source (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (raw width : ℕ) (os : List Operand) (xs : List (List Bool))
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected)
    (seed : SelectedSeed post pub mem raw (H+U) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw) (rawHi : raw+T*(H+U)*width ≤ post.start)
    (room : post.localBase+(H+U)+T*(H+U)+(H+U)+(H+U)+1+(H+U)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (suppliedRows : supplied selected post.fresh post.descriptors os) (count : (selected ((pub 0).val+35)).val=os.length)
    (capacity : os.length ≤ post.bound.operands)
    (sep : ∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (rawBits : DiagonalTallyBits.WordsAt mem raw xs) (size : xs.length=T*(H+U)) (widths : ∀ v∈xs,v.length=width)
    (perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair))
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g)
    (bounded : ∀ j,physicalRow slot tags x pos words label team a t j<2^w)
    {fs u mu} (returned : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem fs u mu) :
    let ar := post.arenaFor os.length raw (H+U) T t.val width
    AlignedAllocationInput ar pub mu os xs post.descriptors ∧
      ∀ c : Fin (H+U), ar.localRow os c.val=physicalRow slot tags x pos words label team a t c := by
  intro ar
  obtain ⟨_,_,same⟩ := returned.unique_of_deterministic (by decide) prepared
  rw [same]
  have actual (c : Fin (H+U)) : ar.localRow os c.val=physicalRow slot tags x pos words label team a t c :=
    (increment_pair_perm perm ar.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets ar.frame.localBase c useBit siteID)
  refine ⟨seed.alignedInput post pub mem selected raw (H+U) T t.val width os xs kept frame rawLo rawHi room t.isLt
    teamsFit widthFit wpos suppliedRows count capacity sep ?_ (fun c hc => (actual ⟨c,hc⟩) ▸ bounded ⟨c,hc⟩) rawBits size widths,actual⟩
  intro op hm
  obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
  rw [←eq]
  exact operands_coordinates tags pos words label team a t o uses cells packets other ho

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalGridReportSlots.lean
section

/-! # Charging every emitted unary report to its true original signed-grid power slot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))

/-- Actual original bundle row containing a one-copy source mark of a specified leaf. -/
noncomputable def weightRow (u : Fin leaves × WeightSites n g r d) : Fin N :=
  origin.symm (u.1,cell position W.route (W.routedPowerSite position u.2))

private theorem weightRow_iff (u : Fin leaves × WeightSites n g r d) (src : Fin N) :
    W.weightRow position origin u = src ↔ u.1 = (origin src).1 ∧
      cell position W.route (W.routedPowerSite position u.2) = (origin src).2 := by
  exact origin.symm_apply_eq.trans Prod.ext_iff

/-- The actual owner-cell subset of the original grid's source marks is precisely the
fiber of the original bundle table at this source ordinal. -/
noncomputable def weightFiber (src : Fin N) :
    W.OwnedSlot position (origin src).2 ≃ {u : Fin leaves × WeightSites n g r d // W.weightRow position origin u = src} where
  toFun j := ⟨((origin src).1,j.val),(W.weightRow_iff position origin _ _).mpr ⟨rfl,j.property⟩⟩
  invFun u := ⟨u.val.2,((W.weightRow_iff position origin _ _).mp u.property).2⟩
  left_inv _ := rfl
  right_inv u := Subtype.ext (Prod.ext (((W.weightRow_iff position origin _ _).mp u.property).1.symm) rfl)

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (next : Fin N → ℕ)
    (bundle : Fin N → ReportBundle)
    (sourceRead : ∀ j, (bundle j).positions = W.sidecarPositions position code siteID edgeID portID (origin j).2 (next j))

/-- Read one actual emitted source position and invert its physical one-copy sidecar. -/
noncomputable def reportMark (j : Fin N) :
    Fin (bundle j).positions.length ≃ {u : Fin leaves × WeightSites n g r d // W.weightRow position origin u = j} :=
  ((finCongr (congrArg List.length (sourceRead j))).trans (W.sidecarEquiv position code siteID edgeID portID (origin j).2 (next j))).trans
    (W.weightFiber position origin j)

/-- The one-copy report read from the source ordinal has the actual parameter, place
and relative staging address of the formal grid slot recovered at that ordinal. -/
theorem reportMark_fields (j : Fin N) (i : Fin (bundle j).positions.length) :
    let u := W.reportMark position origin code siteID edgeID portID next bundle sourceRead j i
    let p := (bundle j).positions[i]
    p.parameter = code u.val.2.1 ∧ p.place = u.val.2.2.val ∧ p.stagedReportRel = next j+i.val := by
  let ps := W.sidecarPositions position code siteID edgeID portID (origin j).2 (next j)
  let k := Fin.cast (congrArg List.length (sourceRead j)) i
  have h := W.sidecarEquiv_fields position code siteID edgeID portID (origin j).2 (next j) k
  have atIndex : (bundle j).positions[i] = ps[k] := by
    have eq := congrArg (fun z : List Position => z[i.val]?) (sourceRead j)
    change (bundle j).positions[i.val]? = ps[k.val]? at eq
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem k.isLt] at eq
    exact Option.some.inj eq
  change _ = _ ∧ _ = _ ∧ _ = _
  rw [atIndex]
  exact h

variable {C copies T H : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map bundle)
    (clone : ∀ j, (bundle j).header.copies = copies)

/-- Exact chronological reports of one routed processor correspond to an original copy,
leaf, grammar parameter and exponent bit on its own actual chosen owner row. -/
noncomputable def reportUseEquiv :
    UseOccurrence cs ≃ Fin copies × {v : Fin leaves × WeightSites n g r d // team (owner (W.weightRow position origin v)) = current} :=
  ownedUseEquiv cs owner team current cells bundle grouped (W.weightRow position origin) clone
    (W.reportMark position origin code siteID edgeID portID next bundle sourceRead)

set_option maxHeartbeats 1600000 in
/-- The compact scanner uses the recovered original parameter and exponent place on
this precise clone. The site-local prefix remains part of the physical address. -/
theorem reportUse_fields (u : UseOccurrence cs) :
    let a := W.reportUseEquiv position origin code siteID edgeID portID next bundle sourceRead
      owner team current cs cells grouped clone u
    let p := cs[u.1].bundles[u.2.1].source u.2.2
    p.parameter = code a.2.val.2.1 ∧ p.place = a.2.val.2.2.val := by
  let b := cs[u.1].bundles[u.2.1]
  let j := (ownedBundleEquiv cs owner team current cells bundle grouped ⟨u.1,u.2.1⟩).val
  have hb : b = bundle j := ownedBundleEquiv_read cs owner team current cells bundle grouped ⟨u.1,u.2.1⟩
  let ix : Fin b.positions.length := (finProdFinEquiv.symm u.2.2).1
  let k := Fin.cast (congrArg (fun z : ReportBundle => z.positions.length) hb) ix
  have h := W.reportMark_fields position origin code siteID edgeID portID next bundle sourceRead j k
  have atIndex : b.positions[ix] = (bundle j).positions[k] := by
    have eq := congrArg (fun z : ReportBundle => z.positions[ix.val]?) hb
    change b.positions[ix.val]? = (bundle j).positions[k.val]? at eq
    rw [List.getElem?_eq_getElem ix.isLt,List.getElem?_eq_getElem k.isLt] at eq
    exact Option.some.inj eq
  change b.positions[ix].parameter = _ ∧ b.positions[ix].place = _
  rw [atIndex]
  exact ⟨h.1,h.2.1⟩

variable (teams : Fin leaves × Fin copies ↪ Fin T) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)

/-- Genuine global power slot for every chronological reported copy. Its team coordinate
is the original leaf/copy, independently of the current processing team. -/
noncomputable def reportPowerEmbedding :
    UseOccurrence cs ↪ PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) :=
  (W.reportUseEquiv position origin code siteID edgeID portID next bundle sourceRead owner team current cs
    cells grouped clone).toEmbedding.trans
    { toFun := fun u => (teams (u.2.val.1,u.1),params u.2.val.2.1,u.2.val.2.2)
      inj' := by
        intro a b h
        have he := teams.injective (congrArg Prod.fst h)
        have hl := params.injective (congrArg (fun z => z.2.1) h)
        have leafEq := congrArg (fun z : Fin leaves × Fin copies => z.1) he
        exact Prod.ext (congrArg Prod.snd he) (Subtype.ext
          (Prod.ext leafEq (Prod.ext hl (congrArg (fun z => z.2.2) h)))) }

/-- The exact injection used by the native clock on an owning-cell dependent tuple.
The only change of coordinates here is the processor's actual cell enumeration. -/
noncomputable def ownedPowerEmbedding (reports : Fin C → List ReportBundle)
    (ordered : ∀ i : Fin cs.length, cs[i].bundles = reports (cells i).val) :
    ((c : {c : Fin C // team c = current}) × UsePositions (reports c.val)) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  let byCell : UseOccurrence cs ≃ ((c : {c : Fin C // team c = current}) × UsePositions (reports c.val)) :=
    (Equiv.sigmaCongrRight fun i => Equiv.cast (congrArg UsePositions (ordered i))).trans (Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // team c = current} => UsePositions (reports c.val)) cells)
  exact byCell.symm.toEmbedding.trans (W.reportPowerEmbedding position origin code siteID edgeID portID next bundle
    sourceRead owner team current cs cells grouped clone teams params)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockArguments.lean
section

/-! # Finite argument and probe charges at every actual preparing return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

private theorem constantField_slots (f : Word 8) (xs : List ℕ) : (Constants.atField f xs).unitCostPath=true := by
  have literal (bs : List Bool) : (Constants.literal bs).unitCostPath=true := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Constants.literal,Code.unitCostPath,ih]
  have words : (Constants.emitWords xs).unitCostPath=true := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [Constants.emitWords,Constants.emitWord,Code.unitCostPath,literal,ih,Bool.and_self]
  change (true && (true && (Constants.emitWords xs).unitCostPath))=true
  rw [words]; rfl

/-- Installing the fixed cube lookup table uses its static number of
instructions, even before making any assertion about the data words. -/
theorem constants_charge {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt}
    (run : Runs pub mac (CubeConstants.install id) r m es t mt) :
    traceCost es ≤ (CubeConstants.install id).slots :=
  run.cost_le_slots (by simp only [CubeConstants.install,Code.block,Code.unitCostPath,constantField_slots,Bool.and_self])

open CellPacket.Supplement.Batch CellDispatch CompactMachine CellSparse

/-- The probes budgeted for the *next* private call directory is already
controlled by the physical argument lengths in this return, even when
a later private call rejects. This is the bound required before the
private histories are enumerated. -/
theorem preparedDirectory_charge {w count table controls n : ℕ} {Site : Type}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (owned : ℕ → Owned Site) (cells : ℕ → CellInput) (frame : (pub 0).val+92 < 2^w)
    (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30)=w) (len : readings m ((pub 0).val+90)=count)
    (base : readings m ((pub 0).val+89)=table) (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls)
    (taskFit : table+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation (pub 0).val table controls count w owned) :
    let rows := fun i => (owned i).typed
    let patched := written m (fun i => (owned i).cell) count
    let f := Frame.ofMemory pub patched
    TypedBatch.PlacedRows pub patched rows count n cells → TypedBatch.ControlLayout pub patched rows count →
    ∀ {es t mt}, Runs pub mac prepareArguments s m es t mt →
      traceCost es+privateDirectoryTicks pub mt ≤ nativeCharge owned f mt count := by
  intro rows patched f placed control es t mt run
  obtain ⟨fs,u,first,cost,_,_⟩ := prepareArguments_run (pub:=pub) (mac:=mac) s m owned frame pointer width len base ctrl
    taskFit controlFit init alloc
  obtain ⟨events,_,image⟩ := run.unique_of_deterministic (by decide) first
  subst mt
  rw [events]
  have burst := placed.total_burst_le alloc.typed (fun i hi => (init i hi).typedRoom.2) control
  have survives := control.survives.1
  unfold privateDirectoryTicks
  change traceCost fs + (17+7*(Frame.ofMemory pub (TypedBatch.written patched rows count)).count+
    4*((Frame.ofMemory pub (TypedBatch.written patched rows count)).ownedRows _ 0
      (Frame.ofMemory pub (TypedBatch.written patched rows count)).count).length+
    (_ : List ℕ).sum) ≤ _
  rw [survives]
  exact Nat.add_le_add cost (Nat.add_le_add_left burst _)

/-- The preparing windows contain all public bundle and task directory
instructions, local cube work, reports and subsequent private probes. -/
theorem argument_window {w p d X R params expWidth global localCount units prep reports
    fixed owned pad host bundle controls taskDir bundles cables F U : ℕ}
    (cube : owned+pad+host ≤ 82*cables+F*U)
    (bundleCap : bundle ≤ Packing.BundleDirectory.setup.slots+16*global+30*bundles+1)
    (controlsCap : controls ≤ CellControlRows.setup.slots+global*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)
    (tasksCap : taskDir ≤ TypedTaskBuilder.setup.slots+global*(TypedTaskBuilder.body.slots+1)+2)
    (globalFit : global ≤ 2^p) (localFit : localCount ≤ global)
    (unitFit : units ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+3*X+2*(1000000*X/256)+R*(params*expWidth))
    (preparing : prep ≤ 64+11*global+100*localCount+308*units)
    (report : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(params*expWidth))) :
    fixed+owned+pad+host+bundle+controls+reports+taskDir+prep ≤
      fixed+argumentDirectory global bundles+(82*cables+F*U)+cellWork w (2^p+2^d) (R*(params*expWidth)) X := by
  have cell := signed_cell_charge globalFit localFit unitFit preparing report
  unfold argumentDirectory cellWork
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterPaddingPublishedStages.lean
section

/-! # Transporting the real boot, dynamic header, and powers images to the padding scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM Tally
open TeamContraction.JointHeader TeamContraction.ProcessorSlots

variable {w n d blocks b h K s : ℕ}

/-- The actual boot state and the two native installation results give the published
frame at the verifier. Only primary words, three secondary header cells, and the
one selected divisor must survive the subsequent native stages. -/
theorem Published.of_native_fields {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {broadcast : BroadcastFrame} {advice : AdviceLayout} {ref : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {registers : Bank w} {afterBoot : Memory w}
    (booted : BootHeaderState F broadcast advice ref pub bits registers afterBoot)
    (P : Pointers) (B : Bootstrap w) (team : ℕ) (axis : Fin (n+1))
    (pins : ref.extension = B.extension d n blocks b h s)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v)
    (publicTeam : readings pub 1 = team)
    (prior : ℕ → ℕ) (dynamic powers final : Memory w) (powerInput : ℕ → ℕ)
    (returnedHeader : readings dynamic = ((B.stat d n blocks b h s).decoder broadcast.dst).finalImage
      ((B.stat d n blocks b h s).image n (selectorWidth n K h) prior))
    (returnedAxis : readings dynamic ((B.stat d n blocks b h s).header+5) = axis.val)
    (returnedPowers : readings powers = CubePowers.image d P.powers (n+1) powerInput)
    (primaryKept : ∀ k, k=0 ∨ k ∈ fixedFields → final (readings pub 0+k) = afterBoot (readings pub 0+k))
    (headerKept : ∀ j ∈ [5,7,8], final ((B.stat d n blocks b h s).header+j) =
      dynamic ((B.stat d n blocks b h s).header+j))
    (powerKept : final (P.powers+axis.val) = powers (P.powers+axis.val)) :
    Published P B pub final team axis d blocks b h K s := by
  constructor
  · have boot := booted.core (0 : Fin 31)
    have same := primaryKept 0 (Or.inl rfl)
    change final (readings pub 0 + 0) = afterBoot (readings pub 0 + 0) at same
    change afterBoot (readings pub 0+0) = pub 1 at boot
    exact (congrArg Fin.val ((by simpa only [Nat.add_zero] using same.trans boot : final (readings pub 0) = pub 1))).trans publicTeam
  · intro j hj
    have retain := primaryKept (31+j.val) (Or.inr hj)
    exact (by simpa only [Nat.add_assoc,readings] using retain : final ((pub 0).val+31+j.val) = afterBoot ((pub 0).val+31+j.val)).trans
      ((booted.extension j).trans (congrFun pins j))
  · exact literal
  · exact (congrArg Fin.val (headerKept 5 (by simp))).trans returnedAxis
  · refine ⟨broadcast.dst,prior,?_⟩
    intro j hj
    exact (congrArg Fin.val (headerKept j (by simp_all))).trans (congrFun returnedHeader _)
  · exact ⟨powerInput,(congrArg Fin.val powerKept).trans (congrFun returnedPowers _)⟩

/-- A complete unchanged primary frame supplies the fixed fields as a special case. -/
theorem Published.of_native {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {broadcast : BroadcastFrame} {advice : AdviceLayout} {ref : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {registers : Bank w} {afterBoot : Memory w}
    (booted : BootHeaderState F broadcast advice ref pub bits registers afterBoot)
    (P : Pointers) (B : Bootstrap w) (team : ℕ) (axis : Fin (n+1))
    (pins : ref.extension = B.extension d n blocks b h s)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v)
    (publicTeam : readings pub 1 = team)
    (prior : ℕ → ℕ) (dynamic powers final : Memory w) (powerInput : ℕ → ℕ)
    (returnedHeader : readings dynamic = ((B.stat d n blocks b h s).decoder broadcast.dst).finalImage
      ((B.stat d n blocks b h s).image n (selectorWidth n K h) prior))
    (returnedAxis : readings dynamic ((B.stat d n blocks b h s).header+5) = axis.val)
    (returnedPowers : readings powers = CubePowers.image d P.powers (n+1) powerInput)
    (primaryKept : ∀ k < 112, final (readings pub 0+k) = afterBoot (readings pub 0+k))
    (headerKept : ∀ j ∈ [5,7,8], final ((B.stat d n blocks b h s).header+j) =
      dynamic ((B.stat d n blocks b h s).header+j))
    (powerKept : final (P.powers+axis.val) = powers (P.powers+axis.val)) :
    Published P B pub final team axis d blocks b h K s :=
  of_native_fields booted P B team axis pins literal publicTeam prior dynamic powers final powerInput
    returnedHeader returnedAxis returnedPowers (fun k hk => primaryKept k (by
      rcases hk with rfl | h
      · decide
      · simp [fixedFields] at h
        omega)) headerKept powerKept

end Cube.Padding

end BorderVNP
end Computability
end OAI

end
