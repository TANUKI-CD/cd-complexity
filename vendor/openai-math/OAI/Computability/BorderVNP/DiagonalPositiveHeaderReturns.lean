-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBundleGeometryHeaders
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.PackedChoiceMux
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedHistoryChosenProjectedReserved
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.PackedGridPaddingBudget
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock

-- OAI/Computability/BorderVNP/PackedBundleBankConfig.lean
section

/-! # Header configuration from the actual fixed-stride cell-bank allocator

The public circuit knows the fixed physical stride before the team chooses its
group coordinate. The later native allocation writes these same base pointers to
RAM. Only each bundle's two placement words need to survive the intervening stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Diagonal.ExternalSew
open VPVNP.VerifierNetwork ParseBatchSort PackedHistogram CellPacketGeometry
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} [Fintype σ] {w : ℕ}

private noncomputable def configPin (banks : CellBanks.Layout) (gap : ℕ) : Config banks.cells w → Expr Unit
  | .inl (c,j) => fixed (Fin.ofNat (2^w) (banks.bank c.val+gap)) j
  | .inr _ => .input ()

/-- Public fixed-stride receive-base and reserved-gap words plus the actual validity gate. -/
noncomputable def bankConfig (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    Frame σ (Config banks.cells w) := valid.step (configPin banks gap)

/-- All the hardwired configuration words have the pointers later installed by the native loop. -/
theorem bankConfig_value (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) (x : σ → Bool)
    (mid : ℕ → ℕ) (c : Fin banks.cells) (room : banks.bank c.val+gap < 2^w) :
    value (fun j => (bankConfig (w:=w) banks gap valid).eval x (.inl (c,j))) =
      banks.written mid banks.cells (banks.dest+2*c.val+1)+gap := by
  rw [(banks.written_at mid c.isLt).2]
  simp only [bankConfig,Frame.step_eval,configPin]
  exact (fixed_value (valid.eval x) (Fin.ofNat (2^w) (banks.bank c.val+gap))).trans (Nat.mod_eq_of_lt room)

/-- Bank allocation never changes the source profile validity bit. -/
theorem bankConfig_valid (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) (x : σ → Bool) :
    (bankConfig (w:=w) banks gap valid).eval x (.inr ()) = valid.eval x () := by
  simp [bankConfig,configPin,StatementCircuit.Expr.eval]

/-- One constant gate per configured pointer bit and one validity wire. -/
theorem bankConfig_size (banks : CellBanks.Layout) (gap : ℕ) (valid : Frame σ Unit) :
    (bankConfig (w:=w) banks gap valid).size ≤ valid.size+banks.cells*w+1 := by
  have h (p : Config banks.cells w) : (configPin banks gap p).size ≤ 1 := by cases p <;> rfl
  simpa only [bankConfig,Config,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,
    mul_one,Nat.add_assoc] using Frame.step_size_le valid (configPin banks gap) 1 h

variable {D s m n d k J A b : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {N M : Network D P bits} (retain : Retains N M) (banks : CellBanks.Layout)
variable (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s)
variable (edgeID : M.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (F : Fields s m n banks.cells d k w σ) {x : σ → Bool}
variable (net : Represents M cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w)

include net code fit

/-- Identify the headers with the completed native allocator's physical memory in
the actual stage order. The shared circuit is independent of these later RAM images. -/
theorem SectionSpec.of_cellBanks (head origin desc gap : ℕ)
    (original : Fin J → N.Site) (live : Fin A → P) (valid : Frame σ Unit) (shape : Fin J → Shape)
    (before placed mid mem : ℕ → ℕ) (dest : ℕ) (rect : banks.cells+6*J+banks.cells ≤ 2^b)
    (keysFit : banks.cells < 2^k) (positionsFit : 2^b ≤ 2^w)
    (baseRoom : ∀ c : Fin banks.cells, banks.bank c.val+gap < 2^w)
    (width : desc < 2^w) (scanRoom : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := RoutingOutputs.privateLayout head origin m banks.cells J desc gap
    let after := banks.written mid banks.cells
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after banks.dest original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    RoutingOutputs.Image F old (portID ∘ live) x origin before → l.Image before J placed → l.Fits w before →
    (∀ i : Fin J, mid (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧ mid (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1)) →
    (l.raw+2*J ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw) →
    (∀ i, (hs i).siteSlot < 2^w) →
    (∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source banks.cells b up)).eval x (.inl (i,j)))) →
    SectionSpec rect (cell ∘ host) hs mem dest := by
  intro host old l after hs up geom run layoutFit keep apart room result
  have preserves (i : Fin J) : after (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      after (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1) := by
    have hi := i.isLt
    exact ⟨(banks.written_outside mid banks.cells _ (by omega)).trans (keep i).1,
      (banks.written_outside mid banks.cells _ (by omega)).trans (keep i).2⟩
  exact SectionSpec.of_geometryHeaders F retain cell aux siteID edgeID portID net code fit head origin banks.dest
    desc gap original live (bankConfig banks gap valid) shape before placed after mem dest rect keysFit positionsFit
    (fun c => bankConfig_value banks gap valid x mid c (baseRoom c)) width scanRoom copies stride geom run layoutFit
    preserves room result

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleRoutingReturn.lean
section

/-! # Returning bundle-header and routing words from one shared geometry execution

The two stable-sort banks follow the ordinary routing and private-placement columns.
Further geometry output can follow them, retaining its original validity wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA ParseBatchSort PackedHistogram CellPacketGeometry CellAddressCircuit
open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} [Fintype σ] {s m n d k w J A o b u W : ℕ} (banks : CellBanks.Layout)
variable (F : Fields s m n banks.cells d k w σ)

/-- The two dense sort banks for the true original site rows, with no extra native calls. -/
noncomputable def headerBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) : Frame σ (Fin (2^b+2^b) × Fin w) :=
  (geometry (source banks.cells b (geometryHeaders F old desc (bankConfig banks gap valid) shape))).select Sum.inl

/-- Append the rest of the required geometry result after the header words. -/
noncomputable def withHeaderBanks (b : ℕ) (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rest : Frame σ (Outputs o w)) : Frame σ (Outputs ((2^b+2^b)+o) w) :=
  GeometryOutput.prepend (headerBanks banks F b old desc gap shape valid) rest

/-- The true geometry interpreter writes the routing rows, both header-sort banks,
and any additional public outputs to distinct consecutive intervals in its own RAM. -/
theorem routing_return (old : Fin J → Fin s) (ports : Fin A → Fin n) (desc gap : ℕ)
    (shape : Fin J → Shape) (valid : Frame σ Unit) (rest : Frame σ (Outputs o w))
    (hk : k ≤ w) (width : w ≤ W) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s₀ : RoutingISA.Bank W) (m₀ : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    let suff := withHeaderBanks banks F b old desc gap shape valid rest
    let t := compile (RoutingOutputs.full F hk old ports suff) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let dest := l.dest+m*3+RoutingOutputs.count m banks.cells J A
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m₀ f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s₀ m₀ es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(RoutingOutputs.count m banks.cells J A+((2^b+2^b)+o))) w ∧
      RoutingOutputs.Image F old ports input l.dest (readings mz) ∧
      (∀ i : Fin (2^b+2^b), readings mz (dest+i.val) =
        value (fun j => (geometry (source banks.cells b up)).eval input (.inl (i,j)))) ∧
      (∀ i : Fin o, mz (dest+(2^b+2^b)+i.val) = word W (value (fun j => rest.eval input (.inl (i,j))))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m₀ addr := by
  intro up suff t input dest place physical accepted
  have pass : suff.eval input (.inr ()) = true := (GeometryOutput.prepend_valid ..).trans accepted
  obtain ⟨es,z,mz,run,ticks,image,out,keep⟩ := RoutingOutputs.export_runs F hk width old ports suff pins x pub mac
    s₀ m₀ f st L P l base start src fit space place physical pass
  refine ⟨es,z,mz,run,ticks,image,fun i => ?_,fun i => ?_,keep⟩
  · have result := congrArg Fin.val (out (i.castAdd o))
    simp only [suff,withHeaderBanks,GeometryOutput.prepend_first,Fin.val_castAdd,headerBanks,Frame.select_eval] at result
    exact result.trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width)))
  · simpa only [suff,withHeaderBanks,GeometryOutput.prepend_rest,Fin.val_natAdd,dest,Nat.add_assoc] using
      out (Fin.natAdd (2^b+2^b) i)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleHeaderFit.lean
section

/-! # Word fit from the true capacity of each physical receive bank

Only descriptions placed in the same cell enter its stride bound. The fixed-stride
allocator supplies the remaining global address room.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA

variable (banks : CellBanks.Layout) (l : PrivatePlacement.Layout) {w : ℕ}
variable (bankFit : banks.Fits w) (before placed mid : ℕ → ℕ)

include bankFit

private theorem bank_end (c : Fin banks.cells) : banks.bank c.val+banks.stride < 2^w := by
  have step := Nat.mul_le_mul_right banks.stride (show c.val+1 ≤ banks.cells from c.isLt)
  rw [Nat.add_mul,one_mul] at step
  have hb := bankFit.bankRoom
  unfold CellBanks.Layout.bank
  omega

/-- The common configuration word fits whenever the reserved gap fits one stride. -/
theorem bankConfig_fits (gap : ℕ) (capacity : gap ≤ banks.stride) (c : Fin banks.cells) :
    banks.bank c.val+gap < 2^w :=
  (Nat.add_le_add_left capacity _).trans_lt (bank_end banks bankFit c)

/-- The absolute metadata slot in the actual post-allocation RAM is bounded by
the end of its owner's stride. This proves the per-header address premise of
`SectionSpec.of_cellBanks` from the native placement's own per-cell census. -/
theorem bankHeader_fits (layoutFit : l.Fits w before) (cells : l.cells = banks.cells)
    (run : l.Image before l.entries placed)
    (keep : ∀ i : Fin l.entries, mid (l.raw+2*i.val) = placed (l.raw+2*i.val) ∧
      mid (l.raw+2*i.val+1) = placed (l.raw+2*i.val+1))
    (apart : l.raw+2*l.entries ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw)
    (capacity : ∀ c : Fin banks.cells, before (l.supplied+c.val)+l.gap+
      PrivatePlacement.prefixCounts (l.owner before) l.desc l.entries c.val ≤ banks.stride)
    (i : Fin l.entries) (copies base fine incoming cap : ℕ) :
    (rawHeader (banks.written mid banks.cells) l.raw banks.dest i.val copies base fine incoming cap).siteSlot <
      2^w := by
  have hi := i.isLt
  let c : Fin banks.cells := ⟨l.owner before i.val,cells ▸ layoutFit.owners i.val hi⟩
  have hc := capacity c
  have endRoom := bank_end banks bankFit c
  have hpre : PrivatePlacement.prefixCounts (l.owner before) l.desc i.val c.val ≤
      PrivatePlacement.prefixCounts (l.owner before) l.desc l.entries c.val :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hi.le)
  let mem := banks.written mid banks.cells
  have owner : mem (l.raw+2*i.val) = c.val :=
    (banks.written_outside mid banks.cells _ (by omega)).trans ((keep i).1.trans (run.owner_eq layoutFit hi))
  have slot : mem (l.raw+2*i.val+1) = before (l.supplied+c.val)+l.gap+
      PrivatePlacement.prefixCounts (l.owner before) l.desc i.val c.val :=
    (banks.written_outside mid banks.cells _ (by omega)).trans ((keep i).2.trans (run.slots i.val hi))
  change mem (banks.dest+2*mem (l.raw+2*i.val)+1)+mem (l.raw+2*i.val+1) < _
  rw [owner,slot,show mem (banks.dest+2*c.val+1) = banks.bank c.val from (banks.written_at mid c.isLt).2]
  omega

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenSort.lean
section

/-! # The marked bundle sort in the signed joint geometry return

The signed emitter first publishes routing and private placement views, then
the 37 task controls. Its remaining geometry can place further words before
and after the two marked bundle banks. The positions and six original words
of each retained header are identified from that one physical profile and the
actual placement and receiving-cell memory images.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding ParseBatchSort
open Packing BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open CellAddressPhysical CellPacketGeometry Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z] {s edges n d k w W J A b q o D : ℕ}
variable (banks : CellBanks.Layout) (F : Fields s edges n banks.cells d k w (S ⊕ Bool)) (hk : k ≤ w)
variable (old : Fin J → Fin s) (ports : Fin A → Fin n) (desc gap : ℕ) (shape : Fin J → Shape)
variable (valid : Frame (S ⊕ Bool) Unit) (first : Frame (S ⊕ Bool) (Fin q × Fin w))
variable (rest : Frame (S ⊕ Bool) (Outputs o w)) (sewn : Frame Z S)
variable (primary : Fin 28 → Fin (2^w)) (extra : Fin 9 → Fin (2^w)) (input : Z → Bool)
variable (origin : ℕ) (profile : Memory W) (width : w ≤ W)
include width

/-- A word-addressed portion of the signed profile output contains the two
sort banks of the six original bundle scalars, after all 37 controls and
the preceding geometry words. The routing image is from the same output. -/
theorem profile_headerBanks :
    let headers := withHeaderBanks banks F b old desc gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old ports (withControls extra suffix) sewn primary
    let dest := controlsBase origin edges banks.cells J A+37+q
    let x := (withSewnFields sewn).eval input
    let up := geometryHeaders F old desc (bankConfig banks gap valid) shape
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      Image F old ports x origin (readings profile) ∧
      ∀ i : Fin (2^b+2^b), readings profile (dest+i.val)=value (fun j => (geometry (source banks.cells b up)).eval x (.inl (i,j))) := by
  intro headers suffix emit dest x up words
  obtain ⟨image,_,_⟩ := profile_controls F hk old ports (withControls extra suffix) sewn primary input origin profile width words
  obtain ⟨_,_,tail⟩ := sparse_argument_controls F hk old ports suffix sewn primary extra input origin profile width words
  refine ⟨image,fun i => ?_⟩
  have raw := tail (Fin.natAdd q (i.castAdd o))
  simpa only [suffix,headers,withHeaderBanks,GeometryOutput.prepend_rest,GeometryOutput.prepend_first,
    Fin.val_natAdd,Fin.val_castAdd,headerBanks,Frame.select_eval,Nat.add_assoc,dest,up,x] using raw

variable {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
variable (retain : Retains N M) (cell : M.Site → Fin banks.cells) (aux : M.Site → ℕ)
variable (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin edges) (portID : P ↪ Fin n)
variable (original : Fin J → N.Site) (live : Fin A → P)

/-- The actual signed profile output, native private-prefix image, and native
cell-bank directory determine the marker ranks and the ordered six-word header
groups. The absolute header slot fits by the real cell's reserved input width. -/
theorem profile_header_sections (frame : ℕ) (placed mid : ℕ → ℕ)
    (rect : banks.cells+6*J+banks.cells ≤ 2^b) (keysFit : banks.cells < 2^k)
    (positionsFit : 2^b ≤ 2^w) (fitBanks : banks.Fits w)
    (descFit : desc < 2^w) (scanFit : 2^Nat.clog 2 J*desc < 2^w) (copies : ∀ i, (shape i).copies < 2^w)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^w)
    (codes : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^w) :
    let x := (withSewnFields sewn).eval input
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let l := privateLayout frame origin edges banks.cells J desc gap
    let after := banks.written mid banks.cells
    let hs := fun i => geometryHeader retain siteID F (x:=x) l after banks.dest original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let headers := withHeaderBanks banks F b old desc gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old (portID ∘ live) (withControls extra suffix) sewn primary
    let dest := controlsBase origin edges banks.cells J A+37+q
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    l.Image (readings profile) J placed → l.Fits w (readings profile) →
    (∀ i : Fin J, mid (l.raw+2*i.val)=placed (l.raw+2*i.val) ∧ mid (l.raw+2*i.val+1)=placed (l.raw+2*i.val+1)) →
    (l.raw+2*J ≤ banks.dest ∨ banks.dest+2*banks.cells ≤ l.raw) →
    (∀ c : Fin banks.cells, readings profile (l.supplied+c.val)+gap+
      PrivatePlacement.prefixCounts (l.owner (readings profile)) desc J c.val ≤ banks.stride) →
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      SectionSpec rect (cell ∘ host) hs (readings profile) dest := by
  intro x host old l after hs headers suffix emit dest net place fit keep apart capacity words
  obtain ⟨image,sort⟩ := profile_headerBanks banks F hk old (portID ∘ live) desc gap shape valid first rest sewn
    primary extra input origin profile width words
  apply SectionSpec.of_cellBanks retain banks cell aux siteID edgeID portID F net codes room frame origin desc gap original
    live valid shape (readings profile) placed mid (readings profile) dest rect keysFit positionsFit
    (fun c => bankConfig_fits banks fitBanks gap (by have h := capacity c; omega) c) descFit scanFit copies stride image place fit keep apart _ sort
  intro i
  exact bankHeader_fits banks l fitBanks (readings profile) placed mid fit rfl place keep apart capacity i _ _ _ _ _

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleHeaderAxis.lean
section

/-! # Independence of the published bundle addresses from the declared axis -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA VPVNP.VerifierNetwork

/-- Equality of the physical receiving addresses is sufficient even if the
two bank records differ in scratch area, team frame or declared axis. -/
theorem bankConfig_eq_of_addresses {σ : Type} [Fintype σ] {w : ℕ}
    (a b : CellBanks.Layout) (cells gap : ℕ) (valid : Frame σ Unit)
    (same : ∀ c : Fin cells, a.bank c.val=b.bank c.val) :
    bankConfig (w:=w) {a with cells := cells} gap valid =
      bankConfig {b with cells := cells} gap valid := by
  unfold bankConfig
  congr 1
  funext i
  rcases i with ⟨c,k⟩ | i
  · change PackedHistogram.fixed (Fin.ofNat (2^w) (a.bank c.val+gap)) k =
      PackedHistogram.fixed (Fin.ofNat (2^w) (b.bank c.val+gap)) k
    rw [same c]
  · rfl

/-- The header table stores a fixed receiving address for each cell. The
declared axis only enters the later loop that computes owners. -/
theorem bankConfig_cellWriter_axis {σ : Type} [Fintype σ] {w : ℕ}
    (a : CubeArena.Layout) (frame control cells gap : ℕ) (u v : Fin (a.n+1)) (valid : Frame σ Unit) :
    bankConfig (w:=w) {a.cellWriter frame control u with cells := cells} gap valid =
      bankConfig {a.cellWriter frame control v with cells := cells} gap valid := by
  exact bankConfig_eq_of_addresses _ _ cells gap valid (fun _ => rfl)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleHeaderBankCost.lean
section

/-! # Cubic gate bound for the physical original-report header banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA CellAddressCircuit CellPacketGeometry CellPacketGeometry.LiveWords
open Inherited Inherited.FrozenTape ParseBatchSort PackedHistogram VPVNP.VerifierNetwork

variable {s m n C d k w J W R : ℕ} {σ : Type*} [Fintype σ]

/-- The public description scan includes the actual power-of-two padding,
both Batcher passes and the per-key prefix additions. -/
private theorem descriptionPrefix_cubic (desc : ℕ) (rows : J+1≤R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (descriptionPrefix J k w desc).size ≤ 1001*R*(W+1)^3 := by
  obtain ⟨hk,hw,hl⟩ := widths
  let b := Nat.clog 2 J
  have hb : b ≤ W := (Nat.clog_mono_right 2 (show J≤R by omega)).trans hl
  have padded : 2^b ≤ 2*R := (pow_clog_le J).trans (Nat.mul_le_mul_left 2 rows)
  let per := (k+w)+(((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) +
    w*(60*k+40*w+63) + b^2*(24*(w+b)+1))
  have bound : per ≤ 500*(W+1)^3 := by
    calc
      _ ≤ (W+W)+(((W+W)+1+W) + W^2*(24*((W+W)+1+W)+1) +
        W*(60*W+40*W+63) + W^2*(24*(W+W)+1)) := by dsimp only [per]; gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have src := descriptionPrefix_size J k w desc
  have h : (descriptionPrefix J k w desc).size ≤ 2^b*per+1 := src.trans_eq (by dsimp only [b,per]; ring)
  have charge := Nat.mul_le_mul padded bound
  have pos : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  calc
    _ ≤ 2^b*per+1 := h
    _ ≤ 2*R*(500*(W+1)^3)+1 := Nat.add_le_add_right charge 1
    _ ≤ _ := by simp only [Nat.mul_assoc,Nat.mul_left_comm R 500]; omega

private theorem viewOffsets_cubic (F : Fields s m n C d k w σ)
    (rows : 1+CellAddressCircuit.count s m n C≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (CellAddressViews.frame F).size + (SuppliedOffsets.frame F).size ≤ 8500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have views := LayerRows.cellView_cubic F rows ⟨hd,hk,hw,hl⟩
  have labelRows : s+(m+m+n)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have ptrRows : C+(m+m+n)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have logAt (v : ℕ) (fit : v ≤ R) := (Nat.clog_mono_right 2 fit).trans hl
  have label : (labels F).size ≤ 1000*R*(W+1)^3 := by
    apply (labels_size F).trans
    apply (lookupCost_cubic s (m+m+n) d k W (logAt _ (by omega)) hd hk).trans
    gcongr
  have ptr : histogramBudget C (m+m+n) k w ≤ 1000*R*(W+1)^3 := by
    apply (lookupCost_cubic C (m+m+n) k w W (logAt _ (by omega)) hk hw).trans
    gcongr
  have bit : w*(100*(w+1)) ≤ 100*(W+1)^3 := by
    calc
      _ ≤ W*(100*(W+1)) := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have word := Nat.mul_le_mul (show (m+m+n)+C ≤ R by omega) bit
  have off := SuppliedOffsets.frame_size F
  change (SuppliedOffsets.frame F).size ≤ (CellAddressViews.frame F).size + (labels F).size +
    histogramBudget C (m+m+n) k w + ((m+m+n)+C)*w*(100*(w+1)) at off
  rw [Nat.mul_assoc ((m+m+n)+C)] at off
  rw [show R*(100*(W+1)^3)=100*R*(W+1)^3 by ring] at word
  simp only [Nat.mul_assoc] at views label ptr word ⊢
  omega

variable (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w σ)

/-- The installed header banks include the cell views, marker source,
original relative and absolute pointers, actual per-row fields, and both
stable-sort output banks. The supplied validity frame is shared once. -/
theorem headerBanks_cubic (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rows : 1+CellAddressCircuit.count s m n banks.cells+J+n ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    let b := Nat.clog 2 (banks.cells+6*J+banks.cells)
    (headerBanks banks F b old desc gap shape valid).size ≤ valid.size+1000000*R*(W+1)^3 := by
  intro b
  obtain ⟨hd,hk,hw,hl⟩ := widths
  let C := banks.cells
  let U := R*(W+1)^3
  have raw : 1+CellAddressCircuit.count s m n C ≤ R := by change 1+CellAddressCircuit.count s m n C+J+n≤R at rows; omega
  have rc : C+J+1≤R := by change 1+CellAddressCircuit.count s m n C+J+n≤R at rows; unfold CellAddressCircuit.count at rows; omega
  have hr : 0<R := by omega
  have hu : 0<U := Nat.mul_pos hr (by positivity)
  have sc (a : ℕ) : a*R*(W+1)^3 = a*U := Nat.mul_assoc ..
  have cfg := bankConfig_size (w:=w) banks gap valid
  have pre := descriptionPrefix_cubic desc (show J+1≤R by omega) ⟨hk,hw,hl⟩
  have views := viewOffsets_cubic F raw ⟨hd,hk,hw,hl⟩
  have inputWords : C*w ≤ U := by
    have word : w ≤ (W+1)^3 := by nlinarith only [hw,Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact Nat.mul_le_mul (by omega) word
  have terms (j c : ℕ) (jr : j≤R) (cr : c≤R) :
      (j*(k+6*w)+(c*w+1))*(100*(w+1)) ≤ 1000*U := by
    calc
      _ ≤ (R*(W+6*W)+(R*W+R))*(100*(W+1)) := by gcongr; omega
      _ = R*((W+6*W+W+1)*(100*(W+1))) := by ring
      _ ≤ R*(1000*(W+1)^3) := by apply Nat.mul_le_mul_left; nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
      _ = _ := by unfold U; ring
  have ops := geometryOperands_size F old desc (bankConfig banks gap valid)
  have inner := terms J C (by omega) (by omega)
  have short : (J*(k+2*w)+(C*w+1))*(100*(w+1)) ≤ 1000*U := by apply le_trans _ inner; gcongr; omega
  have headers := headerFrame_size F.cells shape (geometryOperands F old desc (bankConfig banks gap valid))
  have hist : histogramBudget C J k w ≤ 1000*U := by
    apply (lookupCost_cubic C J k w W ((Nat.clog_mono_right 2 (by omega : C+J≤R)).trans hl) hk hw).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 rc)).trans_eq (sc _)
  have tail := terms J 0 (by omega) (by omega)
  have heads : (geometryHeaders F old desc (bankConfig banks gap valid) shape).size ≤ valid.size+14000*U := by
    change (headerFrame F.cells shape _).size ≤ _
    rw [sc] at pre views
    change _ ≤ valid.size+C*w+1 at cfg
    dsimp only [C] at hist short
    simp only [Nat.zero_mul,Nat.zero_add] at tail
    omega
  have marker : C+6*J+C+1 ≤ 8*R := by omega
  have pad : 2^b ≤ 16*R := (pow_clog_le _).trans ((Nat.mul_le_mul_left 2 marker).trans_eq (by ring))
  have hb : b ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have rp := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) hl)
    exact (by simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using
      (show C+6*J+C ≤ 8*2^W from (by omega : C+6*J+C≤8*R).trans (Nat.mul_le_mul_left 8 rp)))
  let h := geometryHeaders F old desc (bankConfig banks gap valid) shape
  have rawSource := source_size C b h
  have stage := sort_cubic (k:=k) (w:=w) hb (by omega) (by omega)
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have net := (Nat.mul_le_mul pad (Nat.mul_le_mul_left 500 cube)).trans_eq
    (by unfold U; ring : 16*R*(500*(64*(W+1)^3)) = 512000*U)
  have small : k+w≤2*(W+1)^3 := by nlinarith only [hk,hw,Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have wiring := (Nat.mul_le_mul pad small).trans_eq (by unfold U; ring : 16*R*(2*(W+1)^3)=32*U)
  rw [sc]
  change (geometry (source C b h)).size ≤ valid.size+1000000*U
  rw [geometry_size]
  change h.size ≤ valid.size+14000*U at heads
  omega

/-- Emitting the two complete banks charges all their physical word bits,
including the rows beyond the final real header marker. -/
theorem headerBanks_bits (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → Shape)
    (valid : Frame σ Unit) (rows : 1+CellAddressCircuit.count s m n banks.cells+J+n ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    let b := Nat.clog 2 (banks.cells+6*J+banks.cells)
    (headerBanks banks F b old desc gap shape valid).size + (2^b+2^b)*w ≤
      valid.size + 1000032*R*(W+1)^3 := by
  intro b
  have gates := headerBanks_cubic banks F old desc gap shape valid rows widths
  have marker : banks.cells+6*J+banks.cells+1 ≤ 8*R := by unfold CellAddressCircuit.count at rows; omega
  have pad : 2^b ≤ 16*R := (pow_clog_le _).trans ((Nat.mul_le_mul_left 2 marker).trans_eq (by ring))
  have word : w ≤ (W+1)^3 := by nlinarith only [widths.2.2.1,Nat.zero_le (W^2),Nat.zero_le (W^3),Nat.zero_le W]
  have bits := Nat.mul_le_mul (show 2^b+2^b≤32*R by omega) word
  change (headerBanks banks F b old desc gap shape valid).size ≤ _ at gates
  simp only [Nat.mul_assoc] at gates bits ⊢
  omega

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSignedBundleOutput.lean
section

/-! # Publishing and reading the two sorted bundle-header banks after the signed cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {Γ : Type} [Fintype Γ] {o extra w : ℕ}

/-- Consecutive output words from two frames over the same public input.
Adding the second field preserves every address of the first. -/
noncomputable def appendWords (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    Frame Γ (Fin (o+extra) × Fin w) :=
  (parallelFrame first second).select fun z =>
    Fin.addCases (fun i => Sum.inl (i,z.2)) (fun i => Sum.inr (i,z.2)) z.1

theorem appendWords_size (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w)) :
    (appendWords first second).size = first.size+second.size := by
  simp [appendWords,parallelFrame_size]

theorem appendWords_first (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w))
    (x : Γ → Bool) (i : Fin o) (b : Fin w) :
    (appendWords first second).eval x (i.castAdd extra,b) = first.eval x (i,b) := by
  simp only [appendWords,Frame.select_eval,Fin.addCases_left,parallelFrame_eval_inl]

theorem appendWords_second (first : Frame Γ (Fin o × Fin w)) (second : Frame Γ (Fin extra × Fin w))
    (x : Γ → Bool) (i : Fin extra) (b : Fin w) :
    (appendWords first second).eval x (Fin.natAdd o i,b) = second.eval x (i,b) := by
  simp only [appendWords,Frame.select_eval,Fin.addCases_right,parallelFrame_eval_inr]

end PackedHistoryCircuit.Retained

namespace PackedHistoryCircuit

open Crossing Packing Packing.BottomReports RoutingISA VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM
open RoutingISA.Evaluator GeometryFrameEncoding ParseBatchSort Packing.CellAddressCircuit
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]
    {reserve active o w J s m n d k b : ℕ} (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active)
    (fit : active≤reserve) (x : X → Bool) (word : Fin reserve → Bool)
    (first : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w Z)
    (old : Fin J → Fin s) (desc gap : ℕ) (shape : Fin J → BundleSort.Shape) (valid : Frame Z Unit)

local notation3 (prettyPrint := false) "bankWords" => (BundleSort.headerBanks banks F b old desc gap shape valid).subst src
local notation3 (prettyPrint := false) "both" => Retained.appendWords first bankWords
local notation3 (prettyPrint := false) "input" => Retained.branch hist ord fit x word
local notation3 (prettyPrint := false) "prepared" => BundleSort.source banks.cells b
  (BundleSort.geometryHeaders F old desc (BundleSort.bankConfig banks gap valid) shape)

/-- The same physical path publishes the unchanged cell packet, the sorted
header payload and its inverse marker ranks. Reconstruction has the same
running time, original private choices and preserved lower memory in both
components of this conclusion. -/
theorem ProfilePaths.split_headerBanks
    {CodeBits native time dest : ℕ} {code : Code} {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8}
    {bank : RoutingISA.Bank native} {mem : Memory native} {ok : Prop} {resident : (Fin CodeBits → Bool) → Memory native → Prop}
    (paths : ProfilePaths code CodeBits pub mac bank mem ok time dest (emittedWords hist ord fit both x word) resident) :
    ProfilePaths code CodeBits pub mac bank mem ok time dest (emittedWords hist ord fit first x word) resident ∧
      ∀ (run : Returns code pub mac bank mem) (i : Fin (2^b+2^b)),
        readings run.val.2.2 (dest+o+i.val) = value (fun t =>
          (CellPacketGeometry.geometry prepared).eval (src.eval input) (.inl (i,t))) := by
  constructor
  · refine ⟨paths.passes,fun good => ?_,paths.memory⟩
    obtain ⟨E,all⟩ := paths.outputs good
    refine ⟨E,fun g => ⟨(all g).1,(all g).2.1,(all g).2.2.1,fun i => ?_⟩⟩
    have read := (all g).2.2.2 (i.castAdd (2^b+2^b))
    simpa only [emittedWords,Fin.val_castAdd,Retained.appendWords_first] using read
  · intro path i
    have read := paths.words_of_return path (Fin.natAdd o i)
    simpa only [emittedWords,Fin.val_natAdd,Retained.appendWords_second,Frame.subst_eval,BundleSort.headerBanks,
      Frame.select_eval,Retained.branch,Nat.add_assoc] using read

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSignedBundleGateCost.lean
section

/-! # Total gate charge when the two resident bundle banks follow the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP.VerifierNetwork CellAddressCircuit

variable {Γ σ : Type} [Fintype Γ] [Fintype σ] {s m n d k w J o H E A ctl R : ℕ}
    (Fst : Frame Γ (Fin o × Fin w)) (src : Frame Γ σ)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w σ)
    (old : Fin J → Fin s) (desc gap : ℕ) (shapes : Fin J → BundleSort.Shape)
    (ready : σ)

local notation "b" => BundleSort.markedDepth banks.cells J
local notation3 (prettyPrint := false) "head₀" => BundleSort.headerBanks banks F b old desc gap shapes (Frame.initial (fun _ : Unit => ready))

/-- Joint emitted gates and bits, including the second physical evaluation
of the staged field bus used by the header banks. No previous-output lookup
is charged to the clock a second time. -/
theorem appendBundle_charge (hpos : 1 ≤ H) (sizeW : w = H^(E+2))
    (rows : 1+count s m n banks.cells+J+n ≤ R)
    (widths : d ≤ w ∧ k ≤ w ∧ Nat.clog 2 R ≤ w)
    (prefixCost : Fst.size+o*w ≤ (8*(11920000+16008100*A+ctl))*R*H^(4*(E+2)))
    (sourceCost : src.size ≤ 433004*R*(w+1)^3) :
    (appendWords Fst ((head₀).subst src)).size+(o+(2^b+2^b))*w ≤
      (8*(11920000+1500000+16008100*A+ctl))*R*H^(4*(E+2)) := by
  let u := E+2
  have bank := BundleSort.headerBanks_bits banks F old desc gap shapes (Frame.initial (fun _ : Unit => ready)) rows
    ⟨widths.1,widths.2.1,le_rfl,widths.2.2⟩
  simp only [Frame.initial_size,Nat.zero_add] at bank
  change (head₀).size+(2^b+2^b)*w ≤ 1000032*R*(w+1)^3 at bank
  have wcub : (w+1)^3 ≤ 8*H^(4*u) := by
    have room : w+1 ≤ 2*H^u := by
      change w+1 ≤ 2*H^(E+2)
      rw [sizeW]
      have positive : 1 ≤ H^(E+2) := Nat.pow_pos hpos
      omega
    apply (Nat.pow_le_pow_left room 3).trans
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hpos (by omega))
  have tail : src.size+(head₀).size+(2^b+2^b)*w ≤ 1500000*R*(w+1)^3 := by
    have slack : 433004*R*(w+1)^3+1000032*R*(w+1)^3 ≤ 1500000*R*(w+1)^3 := by
      rw [←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  have tailCost := tail.trans (Nat.mul_le_mul_left (1500000*R) wcub)
  have sum := Nat.add_le_add prefixCost tailCost
  rw [appendWords_size,Frame.subst_size,Nat.add_mul]
  calc
    _ = (Fst.size+o*w)+(src.size+(head₀).size+(2^b+2^b)*w) := by omega
    _ ≤ _ := sum.trans_eq (by dsimp only [u]; ring)

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenBundleShape.lean
section

/-! # Six scalar sort fields for an original verifier slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Cover Packing BottomReports Inherited CellSparse Diagonal.ExternalSew
open ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Static copy count, padded fine width, incoming width and reserved report
lanes used by the source site's concrete six-word header emitter. -/
noncomputable def seedBundleShape (c : Fin q → Deck (depth+2)) (copies : ℕ) : BundleSort.Shape :=
  ⟨copies,3*seedSiteCapacity n r q depth,incoming (W.seedGrouped position) c,seedSiteCapacity n r q depth⟩

/-- The source shape produces the same six words as the actual typed report. -/
theorem seedBundleShape_header (c : Fin q → Deck (depth+2)) (slots base copies : ℕ) :
    (W.seedBundleShape position c copies).header slots base = W.seedUseHeader position c slots base copies := rfl

/-- The physical sort's dimensions come from exactly the same one-copy
private slab whose individual fine and reported bits the runtime interprets. -/
theorem seedBundleShape_slab (c : Fin q → Deck (depth+2)) (copies : ℕ)
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {s m p : ℕ}
    (sid : (W.routedFine position).Site ↪ Fin s) (eid : (W.routedFine position).Edge ↪ Fin m)
    (pid : Fin r × Fin (publicWidth G) ↪ Fin p) :
    let layout := W.seedBundleShape position c copies
    let slab := W.seedSlab position code sid eid pid c
    layout.copies=copies ∧ layout.fine=slab.capFine ∧ layout.incoming=slab.incoming ∧
      layout.cap=slab.capReport ∧ bottomStride (layout.fine+layout.incoming) layout.cap=slab.stride := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Actual total header stride for a single copy fits the padded source-site
capacity including the private box and copied cable spans. -/
theorem seedBundleShape_stride (c : Fin q → Deck (depth+2)) (copies : ℕ) :
    let sh := W.seedBundleShape position c copies
    bottomStride (sh.fine+sh.incoming) sh.cap ≤ seedBoxCapacity n r q depth (Fintype.card (Direction q)) :=
  (Nat.le_add_left _ _).trans (W.seedBorn_room position c)

/-- Row-major source of one bundle per original tile in every public leaf. -/
noncomputable def frozenBundleShapes (leaves copies : ℕ)
    (j : Fin (leaves*GridHosts.tileCount q depth)) : BundleSort.Shape :=
  W.seedBundleShape position (order (finProdFinEquiv.symm j).2) copies

/-- The scanner's original report header, including its offset and absolute
description pointer, is produced at the original row-major address. -/
theorem frozenBundleShapes_header (leaves copies : ℕ) (j : Fin (leaves*GridHosts.tileCount q depth)) (slot base : ℕ) :
    (W.frozenBundleShapes position leaves copies j).header slot base =
      W.seedUseHeader position (order (finProdFinEquiv.symm j).2) slot base copies := rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedBundleSortRoom.lean
section

/-! # Dimensions of the actual six-word bundle sort and description prefix scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private theorem padded_scans {J desc h cells : ℕ} (hh : 64≤h) (volume : J*desc ≤ 3*h^2+1)
    (positive : 1≤desc) (short : desc ≤ h) (small : cells ≤ h) :
    2^Nat.clog 2 J*desc < h^3 ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ h^3 := by
  have size : J ≤ J*desc := Nat.le_mul_of_pos_right _ positive
  have sq : h ≤ h^2 := (Nat.le_mul_of_pos_left h (by omega)).trans_eq (pow_two _).symm
  have cube : 64*h^2 ≤ h^3 := (Nat.mul_le_mul_right _ hh).trans_eq (by ring)
  have cost := Nat.mul_le_mul_right desc (CellPacketGeometry.LiveWords.pow_clog_le J)
  rw [show 2*(J+1)*desc=2*(J*desc)+2*desc by ring] at cost
  have pad := CellPacketGeometry.LiveWords.pow_clog_le (cells+6*J+cells)
  omega

private theorem birth_le_field {siteMass storage birth other room : ℕ}
    (h : max (15*siteMass) storage + max (max birth other) (max 1 (15*siteMass))+1 < room) :
    birth < room := by omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- Header constituent widths, original-description scan, and the padded
sort of six fields plus two markers for every real cell all fit the very
same native word as the signed packet. -/
theorem JointSchedule.eventually_signed_bundle_sort_room (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let T := epochs s.τ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let J := (epochCopies S)^T*GridHosts.tileCount axes d
      let copies := width n s.α
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      ∀ w ≥ 60*logWidth r n, ∀ cells ≤ r*n,
        copies < 2^w ∧ cap < 2^w ∧ desc < 2^w ∧ 2^Nat.clog 2 J*desc < 2^w ∧
          cells < 2^(60*logWidth r n) ∧ 2^Nat.clog 2 (cells+6*J+cells) ≤ 2^w := by
  filter_upwards [b.eventually_signed_original_bank header,b.eventually_signed_description_fit header,
    b.eventually_frozen_operand_room header (fun _ => 0),eventually_ge_atTop 64] with n charges length operands hn
  intro r T d axes J copies cap desc w hw cells hc
  let H := logWidth r n
  let h := 2^H
  have hr := stretch_one b.ρ n
  have rn : r*n ≤ h := by
    have pos : 2*r*n ≤ 2^H := by
      rw [show 2*r*n = 2*n*r by ring]
      dsimp only [H]
      rw [Shortening.PublicCapacity.public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    have le : r*n ≤ 2*r*n := by nlinarith only
    exact le.trans pos
  have nh : n≤h := (Nat.le_mul_of_pos_left _ hr).trans rn
  have digits := operands w hw
  have low : max 2 (max copies cap) < 2^w := birth_le_field digits.1
  have charged := charges (fun _ : Fin J => (0 : Fin 1)) 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
  change 0+0+(∑ _ : Fin J, if (0 : Fin 1)=0 then desc else 0) ≤ 3*(r*n)^2+1 at charged
  have raw : J*desc ≤ 3*(r*n)^2+1 := by
    simpa only [ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.zero_add] using charged
  have bigger : 3*(r*n)^2+1 ≤ 3*h^2+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rn 2)) 1
  have lib : 0 < BottomGridBank.bodyBudget cap := by
    unfold BottomGridBank.bodyBudget
    exact Nat.mul_pos (by omega) (by omega)
  have positive : 0<desc := lib.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have fits := padded_scans (hn.trans nh) (raw.trans bigger) positive (length.trans nh) (hc.trans rn)
  have Hpos : 1≤H := (GeometryAdviceRate.indexWidths hr (by omega : 1≤n)).1
  have power : h^3 ≤ 2^(60*H) := (pow_mul 2 H 3).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have farther : 2^(60*H) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have up : h < 2^(60*H) := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  exact ⟨by omega,by omega,(length.trans nh).trans_lt (up.trans_le farther),
    fits.1.trans_le (power.trans farther),(hc.trans rn).trans_lt up,fits.2.trans (power.trans farther)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenProfileTable.lean
section

/-! # Canonical histories and returned words of the fixed-address frozen table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "w" => 60*logWidth r n
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ
local notation3 (prettyPrint := false) "geo" => (plan.execute G order position σ).choose
local notation3 (prettyPrint := false) "seed" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation "header" => WorkWords.grouped (CoverScale.sites (Cube D) (d+1))
  (copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < «m»)
    {reserve outs field : ℕ} (widths : ℕ → ℕ)
    (slots : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan S) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins S (d+1) (60*logWidth r n)
      (Boundary.seedFormat G order position copies) T) (Fin outs × Fin field))
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "steps" => plan.compiled.tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "hist" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "ord" => broadcastOrder (fan S) widths slots T
local notation3 (prettyPrint := false) "code" => (M).nativeCode seed geo x rfl widths slots fits
local notation3 (prettyPrint := false) "tab" ceiling => reservedGeometryTable hist ord fits emit x ceiling

/-- The physical fixed-address table accepts exactly one original history code.
Quantification includes every unused broadcast bit and every failed inner guard. -/
theorem frozenProfile_valid (ceiling : ℕ) (word : Fin reserve → Bool) :
    GeometryOutput.validBit (tab ceiling) (Sum.elim word Fin.elim0)=true ↔
      ∃! q : (packHistory seed (M).epoch T).Index, (code q).val=word := by
  have same := Boundary.seedTapeFrame_geometry S plan G order position geo x
  exact ((reserved_semantics hist ord fits emit x ceiling word).1).trans
    (plan.compiled.tapeCode_valid fmt header key wr hm source geo x same seed rfl widths slots fits word)

/-- On the unique accepted history, the interpreter reads the emitter on the
complete augmented terminal state for that very history. This includes all
immutable rows, private array widths and returned sparse public fields. -/
theorem frozenProfile_words (ceiling : ℕ) (q : (packHistory seed (M).epoch T).Index) :
    nativeTableWords (tab ceiling) (code q).val = fun i => ParseBatchSort.value (fun j =>
      emit.eval (Sum.elim (Sum.elim x (code q).val)
        (output steps T le_rfl (repeatLeaf (fan S) source T) x ((M).packBits seed T le_rfl q))) (i,j)) := by
  have words := (reserved_semantics hist ord fits emit x ceiling (code q).val).2
  unfold emittedWords at words
  rw [(M).nativeCode_readProfile seed geo x rfl widths slots fits q] at words
  exact words

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankWiredSeedState.lean
section

/-! # The actual signed verifier birth programs on the named bottom state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open private siteCap_instance from OAI.Computability.BorderVNP.PackedTerminalHistoryFields
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the routed grid's equality instance in the signed seed incidence directory. -/
noncomputable local instance wiredSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "bw" => fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d
local notation "lane" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "pk" => routedPacking position W.route (fun _ => le_rfl)
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "K₀" => seedBoxCapacity n r axes d degree
local notation "S₀" => seedSiteCapacity n r axes d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies
local notation3 (prettyPrint := false) "born" v => W.seedBorn position tag siteID edgeID portID channels groups v copies

/-- The signed fine program stores its staged verifier rules and native grammar
report suffix at the very beginning of each routed lineage. -/
noncomputable def wiredSeedPrograms : Site.Programs L₀ := fun v => Site.Lineage.start (born v) rfl

local notation "pr" => wiredSeedPrograms W position tag siteID edgeID portID copies

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies table words

/-- Present the signed verifier's native lineages in the saved seed state's
layer-zero port enumeration. -/
noncomputable abbrev wiredSeedStatePrograms :
    Site.Programs (seedState S G d order position copies table words).pack.layout :=
  changePrivateInstance _ (wiredSeedPrograms W position tag siteID edgeID portID copies)

/-- Public and full compiler tile budgets and the scalar invariant for the
true signed seed, including its grammar sidecar and copied verifier work. -/
theorem wiredSeedStatePrograms_bounds (dB : ℕ) :
    let programs := wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words
    SiteCap (state₀).route programs.bankFields false (seedPublicBase degree) ∧
    SiteCap (state₀).route programs.fullFields true (baseMass degree K₀ H₀ copies dB) ∧
    ∀ v, (programs v).program.ScalarBound (max (max 2 (max copies K₀)) (max 1 (programs v).program.size)) := by
  intro programs
  let route := seedRoutes S G d order position copies table
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  let fields := W.seedFields position tag siteID edgeID portID channels groups copies dB
  obtain ⟨oldPub,oldFull⟩ := W.seedFields_siteCap position tag siteID edgeID portID channels groups copies dB table route coord
    (seed_origin S G d order position copies table)
  let outer := portFintype (P := Fin tiles) (k := fan S) (b := 0)
  refine ⟨?_,?_,?_⟩
  · apply siteCap_instance (f := Fin.fintype tiles) (g := outer) route pr false false (seedPublicBase degree)
    intro tile
    have fit := publicRecords_le L₀ pr (fields false) (fun _ => le_rfl) (fun v => reduceMove (d+1) (route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (oldPub tile)
  · apply siteCap_instance (f := Fin.fintype tiles) (g := outer) route pr true true (baseMass degree K₀ H₀ copies dB)
    intro tile
    have fit := fullRecords_le L₀ pr (fields true) true (fun _ => ⟨le_rfl,Nat.le_add_right ..⟩)
      (fun v => reduceMove (d+1) (route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (oldFull tile)
  · intro v
    let fine := W.routedFine position
    let N := W.seedGrouped position
    let rules := fun u : {u : fine.Site // cell position W.route u = v} => W.routedRules position (sidecarReport tag) u.val
    let stride := bottomStride (3*S₀+incoming N v) S₀
    have h : (born v).ScalarBound (max 2 (max copies (max stride (born v).size))) := born_scalarBound fine (cell position W.route) position pk bw order lane (W.seedLane_aligned position)
      siteID edgeID portID channels groups v rules copies (3*S₀) S₀
    have room := W.seedBorn_room position v
    have bound : stride ≤ K₀ := (Nat.le_add_left _ _).trans room
    intro a ha
    change a ∈ (born v).markedWords at ha
    have z := h a ha
    change a.2 ≤ max (max 2 (max copies K₀)) (max 1 (born v).size)
    omega

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportSourcePrefix.lean
section

/-! # The use cursor of every bundle in its actual sorted reporting cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BottomReports Packing.BundleDirectory

private theorem tape_append (tape : ℕ → Bool) (p : ℕ) (left right : List ReportBundle) :
    tapeBundles tape p (left++right) =
      tapeBundles tape p left ++ tapeBundles tape (p+(left.map ReportBundle.useCount).sum) right := by
  induction left generalizing p with
  | nil => simp [tapeBundles]
  | cons h t ih => simp only [List.cons_append,tapeBundles,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- The actual use bits of an original bundle in its physical cell start
after the expanded use counts of exactly the earlier source ordinals in
that cell. This split works for all assignments to the report tape. -/
theorem source_use_prefix {J C : ℕ} (home : Fin J → Fin C) (bundle : Fin J → Bundle)
    (body : Fin J → List CellSparse.Factor) (native : Fin J → ℕ → Bool)
    (j : Fin J) (c : ℕ) (placed : (home j).val=c) (rs : List ReportBundle)
    (stored : rs=(sourceRows home c).map (fun i =>
      physicalBundle (bundle i).header (body i) (bundle i).factors (native i)))
    (tape : ℕ → Bool) (p : ℕ) :
    let source := fun i => physicalBundle (bundle i).header (body i) (bundle i).factors (native i)
    ∃ pre post : List (Fin J), sourceRows home c = pre++j::post ∧
      let offset := p+(pre.map (fun i => (bundle i).useBits)).sum
      tapeBundles tape p rs =
        tapeBundles tape p (pre.map source) ++ (source j).withTape tape offset ::
          tapeBundles tape (offset+(bundle j).useBits) (post.map source) := by
  intro source
  obtain ⟨pre,post,split⟩ := List.append_of_mem (mem_sourceRows.mpr placed)
  refine ⟨pre,post,split,?_⟩
  rw [stored,split,List.map_append,tape_append]
  simp only [List.map_cons,tapeBundles,List.map_map,Function.comp_def,source,physicalBundle,
    ReportBundle.useCount,positions_length,Bundle.useBits]

end DiagonalTallyCellReports.ReportDirectory

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The reported positions in a received one-copy seed are the original
weighted factors, with one use bit for each of its exact copies. The values
guessed in the native bank affect only the bit values. -/
@[simp] theorem seedUseBundle_useBits (slot base copies : ℕ) (bank : ℕ → Bool) :
    (W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies bank).useCount =
      (W.seedCoreBundle position code siteID edgeID portID c slot base copies).useBits := by
  simp only [seedUseBundle,physicalBundle,ReportBundle.useCount,Bundle.useBits,positions_length]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChosenSignedExtension.lean
section

/-! # Actual boot operands shared by the cube and signed residue reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.BurstRAM RoutingISA Branch Crossing TeamContraction TeamContraction.ProcessorSlots
open ResidueBox ResiduePins GeometryAdvice DiagonalResidueRAM PackedHistoryCircuit
open private PinClear.read from OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally w width : ℕ}
variable (reader : ChosenReader chart (teams+1) r multBits tally w width)
variable (l : SignedTaskArena.Layout) (A : StartupArena) (valuation entry totals raw team subtotal : ℕ)
    (old : Fin 81 → Word w) (fresh profile gates outputs bits off ell d n blocks b h t : ℕ)
local notation "signed" => l.extension raw team subtotal old
local notation "overlay" => fun v => CubeHeaderInstall.jointFields v fresh profile gates outputs bits off ell d n blocks b h t
local notation "initial" => CubeHeaderInstall.pinFields signed (Allocation.stop fresh profile gates outputs bits w)
  d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h t)
local notation "ext" => Allocation.fields initial fresh profile gates outputs bits off ell
local notation "packet" => reader.packetAt (ReaderPlacement.inArena A valuation entry totals ext)

/-- The actual stripe allocation and signed task directory define one reference
packet. On this packet the pinned cube fields have exactly the table used by
the cube checker and the residue reader has its required full extension. -/
theorem ChosenReader.signedStartup_packet :
    (packet).extension = overlay (l.cube.extension signed) ∧
    packet = reader.nativePacket valuation entry A.ibase A.hbase totals (l.extension raw team subtotal (overlay old)) := by
  constructor
  · rw [l.cube_extension_signed raw team subtotal old]
    rfl
  · exact congrArg (reader.nativePacket valuation entry A.ibase A.hbase totals)
      (l.extension_joint raw team subtotal old fresh profile gates outputs bits off ell d n blocks b h t)

/-- On every real post-boot memory the copied primary fields and common header
satisfy the cube checker and the same 81 words give all signed task controls. -/
theorem ChosenReader.signedStartup_boot {L : Pins.Layout}
    {F : Pins.ProcessorFields L} {f : BroadcastFrame} {loc : AdviceLayout}
    {pub : Arg → Word w} {header : List Bool} {reg : Bank w} {mem : Memory w}
    (boot : JointHeader.BootHeaderState F f loc packet pub header reg mem) :
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header mem ∧
    ∀ j : Fin 81, mem ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have installed := reader.signedStartup_packet l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t
  refine ⟨⟨boot.frame.broadcast.1,boot.frame.broadcast.2.1,boot.frame.broadcast.2.2.2.2.2.2,
    fun j => (boot.extension j).trans (congrFun installed.1 j),boot.header⟩,?_⟩
  intro j
  exact (boot.extension j).trans (congrArg (fun p => ReferencePacket.extension p j) installed.2)

/-- After the guessed pin writes and arbitrary successful geometry reconstruction,
the actual whole lower bank (including the residue advice), indexed cube operands
and signed tally operands still come from the one common boot. -/
theorem ChosenReader.signedStartup_afterGeometry {u : Fin A.teams} {adviceOffset : ℕ}
    {f : BroadcastFrame} {loc : AdviceLayout} {pub : Arg → Word w} {header : List Bool} {reg : Bank w}
    {F : Pins.ProcessorFields (A.operands u adviceOffset packet).layout}
    {before after : Memory w} (boot : JointHeader.BootHeaderState F f loc packet pub header reg before)
    (guess : ℕ → Bool) (sameFrame : (pub 0).val=A.frame)
    (copyEnd : f.dst+header.length ≤ A.ibase)
    (keep : ∀ i < A.next, after i = Pins.preparedMemory (A.operands u adviceOffset packet).layout guess before
      (A.operands u adviceOffset packet).layout.count i) :
    (∀ i < A.ibase, after i = before i) ∧
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header after ∧
    ∀ j : Fin 81, after ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have clear : PinClear (A.operands u adviceOffset packet).layout 0 A.ibase := by
    refine ⟨Or.inl (Nat.zero_add _).le, Or.inl ?_⟩
    change 0+A.ibase ≤ A.ibase+A.count
    omega
  have low : ∀ i < A.ibase, after i = before i := by
    intro i hi
    have room : A.ibase ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
    exact (keep i (hi.trans_le room)).trans (by simpa only [Nat.zero_add] using PinClear.read clear guess before i hi)
  have frameRoom : (pub 0).val+112 ≤ A.ibase := by
    rw [sameFrame]
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  obtain ⟨pins,fields⟩ := reader.signedStartup_boot l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t boot
  exact ⟨low,pins.below frameRoom copyEnd (fun i hi => congrArg Fin.val (low i hi)),fun j =>
    (low _ (by have := j.isLt; omega)).trans (fields j)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryFrozenPositiveSites.lean
section

/-! # The complete frozen profile validator on raw positive signed exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap claimsDim : ℕ} (physicalHeader : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally)
local notation "hdr" => JointHeader.PositiveFields.bits physicalHeader
local notation "word" => JointHeader.PositiveFields.profile physicalHeader

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3200000 in
/-- The augmented geometry program accepts precisely the original public history codes,
even on an arbitrary assignment of the other exterior wires. All its physical
pin guesses, retained boot operands and terminal RAM rows belong to the same
history as the one decoded from the common header. -/
theorem ChosenReader.frozen_profile_positive_sites
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : HeaderExterior L hdr) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire.val
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let returned := Returns (Evaluator.withStartup pinGeometry) pub mac bank initial
    let time := jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    (Nonempty returned ↔ ∃! q, (nativeCode q).val = word) ∧
    ∀ q, (nativeCode q).val = word → ∃ paths : (Fin B.layout.guessWidth → Bool) ≃ returned, ∀ guess,
      let out := paths guess
      let mem := out.val.2.2
      out.val.1.flatMap TeamRAM.Event.choices = List.ofFn guess ∧ traceCost out.val.1 ≤ time ∧ signedWeight out.val.1 = 1 ∧
      (∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, mem i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) ∧
      JointHeader.FlatAt mem f.dst hdr ∧
      (∃ passed, (nativeCode).symm ⟨profileRAM mem f.dst,passed⟩ = q) ∧
      ∀ i, readings mem (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x word) (output aug rounds le_rfl (repeatLeaf (fan sched) source rounds) x (plan.compiled.machine.packBits leaf rounds le_rfl q))) (i,j)) := by
  intro T B refPacket pub G exterior F f initial returned time dest
  let decl := DeclarationBits.spelling physicalHeader.cube
  let encoded := JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) tally physicalHeader.rawCounts) 0
  have spelling : hdr = encoded := physicalHeader.bits_eq_emitted
  have encLen : encoded.length = L.header := spelling ▸ length
  have common : ∀ t, (L.exteriorEquiv wire.val).broadcast t = JointHeader.headerBits encoded encLen := by
    intro t
    have h : JointHeader.observed L wire.val t = encoded := (wire.property t).trans spelling
    have he := JointHeader.observed_bits L wire.val t
    have same {l₁ l₂ : List Bool} {h₁ : l₁.length = L.header} {h₂ : l₂.length = L.header} (eqn : l₁=l₂) :
        JointHeader.headerBits l₁ h₁ = JointHeader.headerBits l₂ h₂ := by cases eqn; rfl
    exact he.symm.trans (same h)
  have result := reader.projected_profile_startupReservedCommonWith physical P S fit valuation entry totals old L
    M leaf bottom x rfl widths order fits (fun _ z => .inl (.inl z)) aug
    (plan.compiled.tapeSteps_project fmt hdrPorts key wr hm) source
    (Boundary.seedTapeFrame_geometry sched plan G₀ tileOrder position bottom x) emit D gateCeiling boot bootBits strings
    word decl tally 0 physicalHeader.rawCounts gateFit encLen wire.val common u pin mac bank regions copiesFit width endFits
  exact spelling.symm ▸ result

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPositiveHeaderReturns.lean
section

/-! # Per-execution physical header inversion, including zero-valued continuations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots Routing JointHeader

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
variable {L : WireLayout (R+1) r link}
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

/-- The actual initial reference word of a team is the bit in that very team's
reference-partner block. This read precedes all local path weights. -/
theorem modeTag_observed (args : Fin (R+1) → UnitAddresses) (u : Fin (R+1)) (hw : 0<w)
    {base : ℕ} (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (size : (args u).header = L.header) :
    ∃ (block : Block (R+1)) (positive : 0<L.header),
      modeTag (w:=w) G args pin ext u = ((L.exteriorEquiv ext).broadcast block ⟨0,positive⟩).toNat := by
  let f := G.transferFrame u (args u).header (args u).dst
  obtain ⟨ne,lt⟩ := f.partner_spec L.three
  let v : Fin (R+1) := ⟨f.partner,lt⟩
  have diff : u ≠ v := fun eq => ne (congrArg Fin.val eq.symm)
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  have bound := fit.branch.trans_eq size
  exact ⟨blockOf u v diff,bound,G.read_message_header L u v diff pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) hw ⟨0,bound⟩⟩

/-- Every collection of actual returning header copies on the positive branch has
one parse. The conclusion is per execution and also applies to a zero-valued
residue continuation or to opposing signs elsewhere in the same coefficient. -/
theorem positive_prefix_parsed (header : ReturnedHeaders G pin ext L w) (args : Fin (R+1) → UnitAddresses)
    (u : Fin (R+1)) (base : ℕ) (hw : 0 < w) (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (size : (args u).header = L.header) (positive : modeTag (w:=w) G args pin ext u ≠ 0)
    (exactWidth : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally) :
    ∃! p : Fields, (∀ block, JointHeader.observed L ext block = p.bits) ∧
      ∀ i, let m := (header.returned i).val.2.2
        FlatAt m (header.dest i) p.bits ∧ PackedHistoryCircuit.profileRAM m (header.dest i) = p.profile ∧
        FlatAt m (header.dest i+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
        DiagonalTallyBits.WordsAt m (header.dest i+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords := by
  obtain ⟨fixed,room,bit⟩ := modeTag_observed (G:=G) (pin:=pin) (ext:=ext) args u hw fit size
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (positive (bit.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  have tag : (JointHeader.observed L ext fixed).head? = some true := by
    change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on
  obtain ⟨common,copied⟩ := JointHeader.observed_of_returns fixed header.ibase header.hbase header.starbase header.dest
    header.args header.macros header.regs header.input hw header.physical header.resident header.room header.returned
  obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse (JointHeader.observed L ext fixed)
    ((JointHeader.observed_length ..).trans exactWidth) tag
  refine ⟨p,⟨fun b => (congrArg List.ofFn (broadcast_eq common b fixed)).trans parse.symm,?_⟩,?_⟩
  · intro i m
    have read : FlatAt m (header.dest i) p.bits := parse.symm ▸ copied i
    exact ⟨read,p.copied hw read⟩
  · intro q h
    exact unique q (h.1 fixed).symm

end TeamContraction

end BorderVNP
end Computability
end OAI

end
