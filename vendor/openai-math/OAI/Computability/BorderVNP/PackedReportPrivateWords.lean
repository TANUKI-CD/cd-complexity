-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.RoutingISACubeArenaPreserve
import OAI.Computability.BorderVNP.DiagonalTallySidecarDecode
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.ResidueEntryReaderExtension
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.PackedInheritedWorkSave
import OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
import OAI.Computability.BorderVNP.PackedSewnTileColumnReads
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport

-- OAI/Computability/BorderVNP/CellPacketGeometryOpaqueDelivery.lean
section

/-! # The physical read address of an opaque cell-packet box

The private placement pass writes a relative offset for each original row.
Frame 72 supplies its owning cell's receive-bank base, while frame 64
supplies the native row. The received literal occupies that absolute address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing Packing.Directory RoutingISA

/-- Absolute pointer read by the cell geometry for original description row `j`. -/
def opaquePointer (bank supply owners : ℕ → ℕ) (gap description j : ℕ) : ℕ :=
  bank (owners j) + supply (owners j) + gap + PrivatePlacement.prefixCounts owners description j (owners j)

/-- Read the current destination cell and relative placement from frame 64 and
its two-word receive-bank directory from frame 72. -/
def opaqueFrameSlot (mem : ℕ → ℕ) (frame j : ℕ) : ℕ :=
  let p := ISA.placement mem (mem (frame+64)) j
  mem (mem (frame+72)+2*p.1+1) + p.2

/-- The completed native pass writes both coordinates of each real description
row. Its relative offset is the supplied count, report gap, and preceding widths. -/
theorem opaquePlacement (l : PrivatePlacement.Layout) {w : ℕ} {before placed : ℕ → ℕ}
    (image : l.Image before l.entries placed) (fit : l.Fits w before) (j : Fin l.entries) :
    ISA.placement placed l.raw j =
      (l.owner before j, before (l.supplied+l.owner before j)+l.gap+
        PrivatePlacement.prefixCounts (l.owner before) l.desc j (l.owner before j)) := by
  exact Prod.ext (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using image.owner_eq fit j.isLt)
    (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using image.slots j.val j.isLt)

/-- Reading both physical frame pointers agrees with the address computed from
the bank layout and prefix of original rows. Only the two words of this real
placement row and the indicated receive-bank word are used. -/
theorem opaqueFrameSlot_eq (l : PrivatePlacement.Layout) {w : ℕ} (before placed mem : ℕ → ℕ)
    (image : l.Image before l.entries placed) (fit : l.Fits w before)
    (bank supply : ℕ → ℕ) (j : Fin l.entries) (ptr : mem (l.frame+64) = l.raw)
    (row : ISA.placement mem l.raw j = ISA.placement placed l.raw j)
    (recv : mem (mem (l.frame+72)+2*(l.owner before j)+1) = bank (l.owner before j))
    (sup : before (l.supplied+l.owner before j) = supply (l.owner before j)) :
    opaqueFrameSlot mem l.frame j = opaquePointer bank supply (l.owner before) l.gap l.desc j := by
  simp only [opaqueFrameSlot,ptr,row,opaquePlacement l image fit j,recv,sup,opaquePointer]
  ac_rfl

open Crossing Packing.CellAddresses

/-- The same pointer in the compact mathematical cell bank. The ordered
reservation consists of supplied network words, the report gap, and originals. -/
theorem opaquePointer_eq_bank {D C m n entries : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (origin : Fin entries → N.Site) (bank supply owners : ℕ → ℕ) (gap desc : ℕ)
    (names : ∀ j : Fin entries, owners j.val = (cell (origin j)).val)
    (count : ∀ c : Fin C, supply c.val = suppliedSize N cell c) (j : Fin entries) :
    let sc := Sum.elim (fun a : PrivateBank.SuppliedWord N cell => a.1) (id : Fin C → Fin C)
    let sw := Sum.elim (PrivateBank.supplyWidth N cell) (fun _ : Fin C => gap)
    let si := PrivateBank.reserveID (C := C) (PrivateBank.suppliedID N cell edgeID portID)
    opaquePointer bank supply owners gap desc j =
      bank (cell (origin j)).val + DataSlabs.base (Sum.elim sc (cell ∘ origin))
        (PrivateBank.numbered si) (Sum.elim sw (fun _ => desc)) (.inr j) := by
  intro sc sw si
  rw [PrivateBank.base_private sc (cell ∘ origin) si sw desc owners names j]
  rw [PrivateBank.reservedSize,PrivateBank.dataSlabs_size]
  simp only [opaquePointer,names,count,Function.comp_apply,Nat.add_assoc]

end CellPacketGeometry.History

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA CellPacketGeometry.History

variable {D s m n C d k w J A : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin J → N.Site) (live : Fin A → P) (frame origin desc gap : ℕ)
    (before placed mem : ℕ → ℕ)
local notation3 "l" => privateLayout frame origin m C J desc gap

include net code fit in
/-- Readback of the absolute opaque address using the physical network image.
The true owner and the supplied-word count come from the exported address
frame. The only post-placement words used are the row pair and bank pointer. -/
theorem Image.opaqueFrameSlot (geo : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (image : (l).Image before J placed) (room : (l).Fits w before)
    (bank : Fin C → ℕ) (j : Fin J) (ptr : mem (frame+64)=(l).raw)
    (row : Directory.ISA.placement mem (l).raw j = Directory.ISA.placement placed (l).raw j)
    (recv : mem (mem (frame+72)+2*(cell (original j)).val+1) = bank (cell (original j))) :
    CellPacketGeometry.History.opaqueFrameSlot mem frame j =
      bank (cell (original j)) + suppliedSize N cell (cell (original j)) + gap +
        PrivatePlacement.prefixCounts ((l).owner before) desc j (cell (original j)).val := by
  have facts := geo.placed N cell aux siteID edgeID portID F net code fit original live origin before
  have owns : (l).owner before j.val = (cell (original j)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm j.val 2]
      using congrArg Prod.fst (facts.1 j)
  have count : before ((l).supplied+(cell (original j)).val) = suppliedSize N cell (cell (original j)) := by
    simpa only [privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m]
      using facts.2.1 (cell (original j))
  simp only [CellPacketGeometry.History.opaqueFrameSlot,ptr,row,opaquePlacement (l) image room j,owns,count,recv]
  change bank _ + (suppliedSize N cell _ + gap + _) = _
  ac_rfl

end Packing.RoutingOutputs

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (header cap : ℕ) (fs : Fin D.entries → List Factor) (tally : Fin D.entries → List Bool)
variable (fit : Fits P lib r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation3 "strings" => fun j : Fin D.entries => Source.siteWithTally (description := D.description) header cap (fs j) (tally j)
local notation3 "start" => freeStart P lib r w n
local notation3 "wired" => wiring P lib (S.joint D start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable (l : PrivatePlacement.Layout) (before placed : ℕ → ℕ)
local notation3 "pp" => Packing.Directory.ISA.placement placed l.raw

/-- The true joint processor literal, including its separate tally suffix, is
received at exactly the pointer computed by the history geometry. The readback
follows the protected local copy or checked remote relay of the native directory. -/
theorem joint_opaquePointer_delivered (image : l.Image before l.entries placed) (placedFit : l.Fits w before)
    (entries : l.entries = D.entries) (desc : l.desc = D.description)
    (delivery : ReturnedDelivery (wired) pin ext wire D (pp) lp team origin stride H PL)
    (room : JointRoom D start a boot geom) (teams : D.teams = R+1)
    (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (volume : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (j : Fin D.entries) (bodyRoom : (Source.boxBody (fs j)).length ≤ cap)
    (tallyRoom : header+cap+(tally j).length ≤ D.description) :
    Source.Delivered (description := D.description) (readings (H (team (l.owner before j))).history.val.2.2)
      (opaquePointer (fun c => origin+c*stride) (fun c => before (l.supplied+c)) (l.owner before)
        l.gap D.description j) header (fs j) := by
  have coords := opaquePlacement l image placedFit (Fin.cast entries.symm j)
  change (pp) j = _ at coords
  apply (Source.siteWithTally_read _ _ header cap (fs j) (tally j) bodyRoom tallyRoom ?_).1
  intro b
  have bit := joint_private_received P lib S D pack boot geom bootBits geomBits strings fit pin ext wire
    (pp) lp team origin stride H ib hb sb delivery room teams tail short volume j b
  have ownerEq : ((pp) j).1 = l.owner before j := congrArg Prod.fst coords
  rw [ownerEq] at bit
  have word := congrArg Fin.val bit
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2)))] at word
  simpa only [coords,Fin.val_cast,desc,opaquePointer,readings,Nat.add_assoc] using word

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOpaqueRuntime.lean
section

/-! # Equality of the public opaque-address circuit and the native placement read -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing CellAddressCircuit CellAddresses CellSparse.Packet RoutingISA
open ParseBatchSort VPVNP.VerifierNetwork

private theorem count_room (l : PrivatePlacement.Layout) {w : ℕ} {before : ℕ → ℕ} (h : l.Fits w before)
    (n : ℕ) (hn : n≤l.entries) (c : ℕ) : PrivatePlacement.prefixCounts (l.owner before) l.desc n c < 2^w := by
  induction n with
  | zero => simp [PrivatePlacement.prefixCounts]
  | succ n ih =>
    by_cases key : l.owner before n=c
    · have value := (h.values n hn).2
      rw [key] at value
      simpa only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_true] using value
    · simpa only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_false,Nat.add_zero] using ih (by omega)

variable {D J a m n C d k w A : ℕ} {P σ Orig : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (F : Fields a m n C d k w σ) (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (entry : Fin J → Fin a) (host : Fin J → N.Site) (sites : ∀ i, entry i=siteID (host i))
variable (live : Fin A → P) (head origin arena stride gap desc : ℕ) (before placed mem : ℕ → ℕ)
local notation "place" => RoutingOutputs.privateLayout head origin m C J desc gap

include physical code fit sites in
/-- The Boolean slot column returns exactly the received absolute pointer in the
native frame. The placement run supplies all segmented count and description
width bounds, including for empty cells. -/
theorem fromBank_runtime (boxes : Fin a → List (Source.Box Orig))
    (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedImage : (place).Image before J placed) (placedFit : (place).Fits w before)
    (j : Fin J) (ptr : mem (head+64)=(place).raw)
    (row : Directory.ISA.placement mem (place).raw j=Directory.ISA.placement placed (place).raw j)
    (receive : mem (mem (head+72)+2*(cell (host j)).val+1)=arena+stride*(cell (host j)).val)
    (address : opaqueFrameSlot mem head j < 2^w) :
    value (fun b => (fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (j,b)) =
      opaqueFrameSlot mem head j := by
  have src := geo.placed N cell aux siteID edgeID portID F physical code fit host live origin before
  have own (i : Fin J) : (place).owner before i.val=(cell (host i)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (src.1 i)
  have totals (c : Fin C) : (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w := by
    have bound := count_room place placedFit J le_rfl c.val
    simp only [PrivatePlacement.prefixCounts,← Fin.sum_univ_eq_sum_range] at bound
    simpa only [own,Fin.val_inj,show (place).desc=desc from rfl] using bound
  have width := (placedFit.values j.val j.isLt).2
  have hd : desc < 2^w := (Nat.le_add_left _ _).trans_lt width
  have actual := geo.opaqueFrameSlot N cell aux siteID edgeID portID F physical code fit host live head origin desc gap
    before placed mem placedImage placedFit (fun c => arena+stride*c.val) j ptr row receive
  rw [actual] at address ⊢
  exact fromBank_live F N cell aux siteID edgeID portID physical fit boxes entry host sites ((place).owner before)
    own arena stride gap desc hd totals j address

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySignedMetadata.lean
section

/-! # The signed packet's original pointer word on the real native placement

The emitted field uses the original entry's true retained site to select its
receive-bank address. The same absolute word is available in the placement and
receive directory, and as the pointer in the joint processor's received literal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing CellAddressCircuit CellAddresses CellSparse CellSparse.Packet RoutingISA
open ParseBatchSort VPVNP.VerifierNetwork
open OAI.Computability.BorderVNP.CellPacketGeometry.History.Native.OpaqueSlots (count_room)

variable {D J a m n C d k w A : ℕ} {P σ Orig : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (F : Fields a m n C d k w σ) (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (boxes : Fin a → List (Source.Box Orig)) (entry : Fin J → Fin a) (host : Fin J → N.Site) (sites : ∀ i, entry i=siteID (host i))
variable (live : Fin A → P) (head origin arena stride gap desc : ℕ) (before placed mem : ℕ → ℕ) (g digits : ℕ)
local notation "place" => RoutingOutputs.privateLayout head origin m C J desc gap

include physical code fit sites in
/-- Direct equality of the emitted signed field and the subsequent pair of
native placement and receive-bank reads at frame offsets 64 and 72. -/
theorem pointer_native (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedImage : (place).Image before J placed) (placedFit : (place).Fits w before)
    (j : Fin J) (ptr : mem (head+64)=(place).raw)
    (row : Directory.ISA.placement mem (place).raw j=Directory.ISA.placement placed (place).raw j)
    (receive : mem (mem (head+72)+2*(cell (host j)).val+1)=arena+stride*(cell (host j)).val)
    (address : opaqueFrameSlot mem head j < 2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr j,b)) =
      opaqueFrameSlot mem head j := by
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_runtime F N cell aux siteID edgeID portID physical code fit entry host sites
    live head origin arena stride gap desc before placed mem boxes geo placedImage placedFit j ptr row receive address

include physical code fit sites in
/-- The actual signed field equals the address used by the transmission of
the original joint-processor literal, using the genuine exported placement
owner and supplied count before transmission begins. -/
theorem pointer_opaque (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedFit : (place).Fits w before) (j : Fin J)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((place).supplied+c))
      ((place).owner before) gap desc j < 2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr j,b)) =
      opaquePointer (fun c => arena+c*stride) (fun c => before ((place).supplied+c))
        ((place).owner before) gap desc j := by
  have src := geo.placed N cell aux siteID edgeID portID F physical code fit host live origin before
  have own (i : Fin J) : (place).owner before i.val=(cell (host i)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (src.1 i)
  have supply (c : Fin C) : before ((place).supplied+c.val) = suppliedSize N cell c := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.supplied,RoutingOutputs.bases,Nat.mul_comm 2 m]
      using src.2.1 c
  have totals (c : Fin C) : (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w := by
    have bound := count_room place placedFit J le_rfl c.val
    simp only [PrivatePlacement.prefixCounts,← Fin.sum_univ_eq_sum_range] at bound
    simpa only [own,Fin.val_inj,show (place).desc=desc from rfl] using bound
  have hd : desc < 2^w := (Nat.le_add_left _ _).trans_lt (placedFit.values j.val j.isLt).2
  simp only [opaquePointer,own,supply,Nat.mul_comm _ stride] at address ⊢
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_live F N cell aux siteID edgeID portID physical fit boxes entry host sites
    ((place).owner before) own arena stride gap desc hd totals j address

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySignedReceipt.lean
section

/-! # The signed descriptor reads the original body received by the native processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History Packing Packing.Inherited Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical CellPacketGeometry.History.Native

variable {pc reg k routines arity g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ arity g)
variable (S : SiteData R r reg k w a) (dir : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (header cap : ℕ) (fs : Fin dir.entries → List Factor) (tally : Fin dir.entries → List Bool)
variable (fit : Fits P lib r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (arena stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation3 "strings" => fun j : Fin dir.entries => Source.siteWithTally (description := dir.description) header cap (fs j) (tally j)
local notation "start" => freeStart P lib r w n
local notation3 "wired" => wiring P lib (S.joint dir start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable {D sites edges ports C levels ownerBits L : ℕ} {Port σ O : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network D Port bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin edges) (portID : Port ↪ Fin ports)
    (F : Fields sites edges ports C levels ownerBits w σ) (x : σ → Bool)
    (physical : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (boxes : Fin sites → List (Source.Box O)) (entry : Fin dir.entries → Fin sites)
    (host : Fin dir.entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (live : Fin L → Port) (frame origin gap digits : ℕ) (before placed : ℕ → ℕ)

local notation3 "l" => RoutingOutputs.privateLayout frame origin edges C dir.entries dir.description gap
local notation3 "pp" => Packing.Directory.ISA.placement placed (l).raw

include physical codes sizeFit hosts in
/-- The original pointer pin of the shared signed frame addresses the received
private literal at the correct host team. Network geometry supplies the owning
cell and the complete preceding bank width. -/
theorem joint_signedPointer_delivered
    (geo : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (image : (l).Image before dir.entries placed) (placedFit : (l).Fits w before)
    (delivery : ReturnedDelivery (wired) pin ext wire dir (pp) lp team arena stride H PL)
    (jointRoom : JointRoom dir start a boot geom) (teams : dir.teams=R+1)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    (volume : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (j : Fin dir.entries) (bodyRoom : (Source.boxBody (fs j)).length ≤ cap)
    (tallyRoom : header+cap+(tally j).length ≤ dir.description)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((l).supplied+c))
      ((l).owner before) gap dir.description j < 2^w) :
    Source.Delivered (description := dir.description) (readings (H (team (cell (host j)).val)).history.val.2.2)
      (ParseBatchSort.value fun b => (SignedFields.frame F boxes entry arena stride gap dir.description g digits).eval
        x (.inr j,b)) header (fs j) := by
  have facts := geo.placed N cell (fun v => (state v).size) sid edgeID portID F physical codes sizeFit host live origin before
  have owns : (l).owner before j.val = (cell (host j)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Packing.Directory.ISA.placement,
      Nat.mul_comm j.val 2] using congrArg Prod.fst (facts.1 j)
  rw [SignedFields.pointer_opaque F N cell (fun v => (state v).size) sid edgeID portID physical codes sizeFit
    boxes entry host hosts live frame origin arena stride gap dir.description before g digits geo placedFit j address]
  have sent := joint_opaquePointer_delivered P lib S dir pack boot geom bootBits geomBits header cap fs tally fit pin ext wire
    lp team arena stride H ib hb sb (l) before placed image placedFit rfl rfl delivery jointRoom teams tail short volume
    j bodyRoom tallyRoom
  rw [owns] at sent
  exact sent

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryChosenReceipt.lean
section

/-! # The original private tape at its emitted address on the fixed interpreter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History Packing Packing.Inherited Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical CellPacketGeometry.History.Native

section
variable {pc reg k routines R r w a d link n e : ℕ}
variable (program : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool) (fit : fitsWith program reg k r w a R link n e)
variable (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (pp lp : ℕ → ℕ × ℕ)
variable (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w)
variable (ib hb sb : Fin (R+1) → ℕ)

local notation "start" => freeStartWith program r k reg w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiringWith program P sites d link n e fit
local notation "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)
local notation "Transfer" => ReturnedDelivery (wired) pin ext wire D pp lp owner origin stride H PL

/-- A protected private row is copied from the installed source literal on its
actual local or remote route. The unused head of that literal is unconstrained. -/
theorem joint_private_received_of_row (delivery : Transfer)
    (literal : ∀ (u : Fin (R+1)) (p : Fin r),
      ((wired).processorFields u pin ext (ib u) (hb u) (sb u)).literal p =
        List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u p i))
    (teams : D.teams = R+1) (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (entry : Fin D.entries) (b : Fin D.description) :
    (H (owner (pp entry).1)).history.val.2.2 (origin+(pp entry).1*stride+(pp entry).2+b.val) =
      Fin.ofNat _ (strings entry b).toNat := by
  obtain ⟨row,mem,j,hj,field,team,proc,off,hc,hs,bit⟩ :=
    D.private_literal_row pp lp (wired).literalHead strings entry b delivery.positive tail short capacity
  let u : Fin (R+1) := ⟨row.team,teams ▸ team⟩
  have count : D.processors = r := (delivery.dimensions u).1
  let p : Fin r := ⟨row.processor,count ▸ proc⟩
  let o : Fin (PL u).literal := ⟨row.offset+j,(delivery.dimensions u).2 ▸ off⟩
  have read := (delivery.receipt row mem j hj u rfl).read
  have src := (delivery.loaded u).literal p o
  change (H u).initial (row.processor*(PL u).stride+(row.offset+j)) =
    TeamTapeInputEmit.headerWord w (((wired).processorFields u pin ext (ib u) (hb u) (sb u)).literal p) (row.offset+j) at src
  have lit := literal u p
  rw [lit] at src
  have source : row.sourceBase (PL u)+j = row.processor*(PL u).stride+(row.offset+j) := by
    rw [Packing.Directory.Row.sourceBase,ite_eq_left field,Nat.add_assoc]
  rw [source] at read
  have exactBit : TeamTapeInputEmit.headerWord w
      (List.ofFn (fun x : Fin D.literal => D.literalBit (wired).literalHead strings u p x)) (row.offset+j) =
        Fin.ofNat _ (strings entry b).toNat := by
    simp [TeamTapeInputEmit.headerWord,off,u,p,bit]
  have result := read.trans (src.trans exactBit)
  rw [hc,Nat.add_assoc (origin+(pp entry).1*stride),hs,← Nat.add_assoc (origin+(pp entry).1*stride)] at result
  exact result


/-- Every bit of the installed one-copy site description, including its
tally suffix, is present at the actual receiver of this fixed processor
program. The sorter, packet prefix and literal offset belong to that same
program. -/
theorem joint_private_received_with (delivery : Transfer) (room : JointRoom D start a boot geom)
    (teams : D.teams = R+1) (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (entry : Fin D.entries) (b : Fin D.description) :
    (H (owner (pp entry).1)).history.val.2.2 (origin+(pp entry).1*stride+(pp entry).2+b.val) =
      Fin.ofNat _ (strings entry b).toNat := by
  exact joint_private_received_of_row program P S D pack boot geom bootBits geomBits strings fit
    pin ext wire pp lp owner origin stride H ib hb sb delivery (fun u p =>
      joint_literal_with program P S D pack boot geom bootBits geomBits strings fit u pin ext (ib u) (hb u) (sb u) room p)
    teams tail short capacity entry b

end

section
variable {pc reg k routines g R r w a d link n e : ℕ}
variable (program : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
variable (S : SiteData R r reg k w a) (dir : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin dir.entries → Fin dir.description → Bool)
variable (fit : fitsWith program reg k r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (arena stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation "start" => freeStartWith program r k reg w n
local notation3 "wired" => wiringWith program P (S.joint dir start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable {D sites edges ports C levels ownerBits L : ℕ} {Port σ O : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network D Port bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin edges) (portID : Port ↪ Fin ports)
    (F : Fields sites edges ports C levels ownerBits w σ) (x : σ → Bool)
    (physical : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (boxes : Fin sites → List (Source.Box O)) (entry : Fin dir.entries → Fin sites)
    (host : Fin dir.entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (live : Fin L → Port) (frame origin gap digits : ℕ) (before placed : ℕ → ℕ)

local notation3 "l" => RoutingOutputs.privateLayout frame origin edges C dir.entries dir.description gap
local notation3 "pp" => Packing.Directory.ISA.placement placed (l).raw

include physical codes sizeFit hosts in
/-- Every charged original bit is delivered at the address selected by the
actual public pointer circuit, on this exact receiving team. These are the
original factor bytes and report sidecar even when the ensuing private
validator has zero value. -/
theorem chosen_descriptor_bits (geo : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (image : (l).Image before dir.entries placed) (placedFit : (l).Fits w before)
    (delivery : ReturnedDelivery (wired) pin ext wire dir (pp) lp team arena stride H PL)
    (jointRoom : JointRoom dir start a boot geom) (teams : dir.teams=R+1)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    (volume : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (j : Fin dir.entries)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((l).supplied+c)) ((l).owner before)
      gap dir.description j < 2^w) (b : Fin dir.description) :
    (readings (H (team (cell (host j)).val)).history.val.2.2)
      ((ParseBatchSort.value fun t => (SignedFields.frame F boxes entry arena stride gap dir.description g digits).eval
        x (.inr j,t))+b.val) = (strings j b).toNat := by
  have facts := geo.placed N cell (fun v => (state v).size) sid edgeID portID F physical codes sizeFit host live origin before
  have owns : (l).owner before j.val = (cell (host j)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Packing.Directory.ISA.placement,
      Nat.mul_comm j.val 2] using congrArg Prod.fst (facts.1 j)
  rw [SignedFields.pointer_opaque F N cell (fun v => (state v).size) sid edgeID portID physical codes sizeFit
    boxes entry host hosts live frame origin arena stride gap dir.description before g digits geo placedFit j address]
  have coords := opaquePlacement (l) image placedFit j
  change (pp) j = _ at coords
  have received := joint_private_received_with program P S dir pack boot geom bootBits geomBits strings fit pin ext wire
    (pp) lp team arena stride H ib hb sb delivery jointRoom teams tail short volume j b
  have stored := congrArg Fin.val received
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2)))] at stored
  have owner : ((pp) j.val).1 = (cell (host j)).val := (congrArg Prod.fst coords).trans owns
  rw [owner] at stored
  simpa only [coords,owns,opaquePointer,readings,show (l).gap=gap from rfl,
    show (l).desc=dir.description from rfl,Nat.add_assoc] using stored

end
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySignedPublished.lean
section

/-! # Published signed pointers and cell-local received source metadata

The original payload appears at its emitted pointer in the particular receiving
cell identified by the actual original roster. Between delivery and the typed
task builder only the addressed header and used body of a selected original
need survive, together with the three public source intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Crossing Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellAddressCircuit SiteWords LiveWords ParseBatchSort RoutingISA RoutingISA.CellPacket VPVNP.BurstRAM

section Signed

variable {a m n C d k w entries g digits s p q dest H : ℕ} {σ I Orig : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box Orig)) (entry : Fin entries → Fin a)
variable (arena stride gap desc : ℕ) (x : σ → Bool)
variable (T : Template (FinalReports.Spare.Field C g digits (Fin entries)) I (Fin entries) s (C+1))
variable (fields : Fin s → I → ℕ) (G : SiteWords.Directory (Fin s) (Fin entries) (C+1)) (mem : ℕ → ℕ)

local notation3 "signedArgs" => fun e => value (fun b => (SignedFields.frame F boxes entry arena stride gap desc g digits).eval x (e,b))
local notation3 "emittedSlot" => fun j : Fin entries => (signedArgs) (.inr j)
local notation3 "ptr" => fun j : Fin entries => (Sum.inl (Sum.inr j) : T.Fields)

/-- Every real cell's preserved public intervals have descriptors addressed
by the signed circuit's original pointer fields. The section bounds come from
the actual published marker columns. -/
theorem Published.signedCells (h : Published G p q dest H ptr (T.arguments signedArgs fields) mem) (fs : Fin entries → List Factor) :
    ∃ hf : (C+1)+G.words.length+(C+1)≤2^p,
    ∃ hs : (C+1)+(CellPacketGeometry.Schema.coords (G.referenceRows ptr).length).length+(C+1)≤2^q,
    ∀ c : Fin C, ∀ ext scratch burst external,
      let words := sectionRange mem dest (Markers.start hf c.castSucc) (Markers.stop hf c.castSucc)
      let table := sectionRange mem (descriptorBank dest p) (Markers.start hs c.castSucc) (Markers.stop hs c.castSucc)
      let placed := G.placed c.castSucc H emittedSlot fs words.1 table.1 ext scratch burst external
      let geom := words.1+((Supplement.prefixParts placed).flatMap Part.publicBuffer).length
      CellMemory placed geom (descriptorBank dest p+mem (descriptorBank dest p+(2^q+(Markers.stop hs c.castSucc).val))) mem := by
  obtain ⟨hf,hs,all⟩ := h.cells emittedSlot fs (fun _ => rfl)
  exact ⟨hf,hs,fun c => all c.castSucc⟩

end Signed

private theorem prefix_original {O : Type} (p : Placed O) (j : O) :
    Part.original j∈Supplement.prefixParts p ↔ j∈p.boxes.filterMap Sum.getRight? := by
  simp only [Supplement.prefixParts,List.mem_cons,reduceCtorEq,false_or,List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨b,hb,h⟩
    rcases b with fs|i
    · exact nomatch h
    · exact ⟨.inr i,hb,congrArg some (Part.original.inj h)⟩
  · rintro ⟨b,hb,h⟩
    rcases b with fs|i
    · exact nomatch h
    · exact ⟨.inr i,hb,congrArg Part.original (Option.some.inj h)⟩

section Received

variable {a C cap d t J w description : ℕ} {R B U V E : Type}
variable (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (entry : Fin J ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- An original present in this real cell's source prefix is owned by this
same cell according to the retained physical entry map. -/
theorem originalPrefix_receiver (c : Fin C) (p : Placed (Fin J)) (hb : p.boxes=(G₀).cellBoxes c.castSucc)
    (j : Fin J) (selected : Part.original j∈Supplement.prefixParts p) : cells (entry j)=c := by
  apply (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j).mp
  rw [←hb]
  exact (prefix_original p j).mp selected

/-- Transport the real receiving cell's literal to the memory checkpoint read
by the task builder. Only meaningful bytes of selected descriptions are read. -/
theorem delivered_at_checkpoint (c : Fin C) (p : Placed (Fin J)) (hb : p.boxes=(G₀).cellBoxes c.castSucc)
    (received : Fin C → Memory w) (m : Memory w)
    (receipt : ∀ j, Delivered (description:=description) (readings (received (cells (entry j)))) (p.slot j) p.headerWidth (p.factors j))
    (kept : ∀ j, Part.original j∈Supplement.prefixParts p → ∀ b : Fin description, b.val<(siteData p.headerWidth (p.factors j)).length →
      readings m (p.slot j+b.val)=readings (received c) (p.slot j+b.val))
    (j : Fin J) (selected : Part.original j∈Supplement.prefixParts p) :
    Delivered (description:=description) (readings m) (p.slot j) p.headerWidth (p.factors j) := by
  have h := receipt j
  rw [originalPrefix_receiver S L entry known sh lh priv rep args x y cells off box c p hb j selected] at h
  exact fun b used => (kept j selected b used).trans (h b used)

/-- Published geometry and the genuine per-owner received bytes provide the
three public source sections and private opaque chunks read from the same
post-builder memory. All preservation is restricted to those sections. -/
theorem CellMemory.metadata_received (c : Fin C) (owned : Supplement.Batch.Owned (Fin J))
    (hb : owned.placed.boxes=(G₀).cellBoxes c.castSucc) {exclusive : ℕ} {origin : ℕ → ℕ}
    (pub : CellMemory owned.placed owned.geometry exclusive origin) (received : Fin C → Memory w) (m : Memory w)
    (receipt : ∀ j, Delivered (description:=description) (readings (received (cells (entry j))))
      (owned.placed.slot j) owned.placed.headerWidth (owned.placed.factors j))
    (kept : ∀ j, Part.original j∈Supplement.prefixParts owned.placed → ∀ b : Fin description,
      b.val<(siteData owned.placed.headerWidth (owned.placed.factors j)).length →
      readings m (owned.placed.slot j+b.val)=readings (received c) (owned.placed.slot j+b.val))
    (descKept : ∀ i : Fin (descriptors (Supplement.prefixChunks owned.placed)).length,
      readings m (owned.placed.descriptorBase+i.val)=origin (owned.placed.descriptorBase+i.val))
    (pubKept : ∀ i : Fin ((Supplement.prefixParts owned.placed).flatMap Part.publicBuffer).length,
      readings m (owned.placed.publicBase+i.val)=origin (owned.placed.publicBase+i.val))
    (geomKept : ∀ i : Fin (fieldList record owned.placed.rows++fieldList vector owned.placed.reports).length,
      readings m (owned.geometry+i.val)=origin (owned.geometry+i.val))
    (room : ∀ j, owned.placed.headerWidth+(boxBody (owned.placed.factors j)).length≤description)
    (fits : ∀ j, (boxBody (owned.placed.factors j)).length<2^owned.placed.headerWidth)
    (extra : WordsAt (readings m) owned.layout.supplement (owned.extra.flatMap record)) :
    Supplement.Batch.Original owned.metadata owned.layout owned.geometry owned.extra m :=
  pub.metadata owned m descKept pubKept geomKept
    (delivered_at_checkpoint S L entry known sh lh priv rep args x y cells off box c owned.placed hb received m receipt kept)
    room fits extra

end Received
end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorGeometryFieldRuntime.lean
section

/-! # Field pointer pins on the shared saved-history input and the real placement RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports RoutingISA

variable {a m n C k w d entries A : ℕ} {σ H O : Type} [Fintype σ] [Fintype H]
    (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)

/-- The public terminal bus supplies all field pins, alongside the independently
saved historical row tape of the native geometry emitter. -/
noncomputable def liveFrame : Frame (σ ⊕ H) (Spare.Field C g digits (Fin entries) × Fin w) :=
  PackedHistoryCircuit.Retained.lift (frame F boxes entry arena stride gap desc g digits)

/-- Adding the saved-history pin bus preserves every selected field bit. -/
theorem liveFrame_eval (x : σ → Bool) (tape : H → Bool) (p : Spare.Field C g digits (Fin entries) × Fin w) :
    (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x tape) p =
      (frame F boxes entry arena stride gap desc g digits).eval x p :=
  PackedHistoryCircuit.Retained.lift_eval _ x tape p

/-- The saved-history input bus requires no further gates for the finite field words. -/
theorem liveFrame_size :
    (liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size =
      (frame F boxes entry arena stride gap desc g digits).size :=
  PackedHistoryCircuit.Retained.lift_size _

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sid : N.Site ↪ Fin a) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    {x : σ → Bool} (physical : Represents N cell aux sid edge port F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (host : Fin entries → N.Site) (sites : ∀ i, entry i=sid (host i)) (live : Fin A → P)
    (head origin : ℕ) (before placed mem : ℕ → ℕ)
local notation "pl" => RoutingOutputs.privateLayout head origin m C entries desc gap

include physical code fit sites in
/-- The finite emitter's original-site word agrees with the physical RAM reader,
including the global placement row and the absolute receiving-bank address. -/
theorem pointer_runtime (tape : H → Bool)
    (geo : RoutingOutputs.Image F (sid ∘ host) (port ∘ live) x origin before)
    (image : (pl).Image before entries placed) (bounds : (pl).Fits w before)
    (i : Fin entries) (ptr : mem (head+64)=(pl).raw)
    (row : Directory.ISA.placement mem (pl).raw i=Directory.ISA.placement placed (pl).raw i)
    (receive : mem (mem (head+72)+2*(cell (host i)).val+1)=arena+stride*(cell (host i)).val)
    (room : opaqueFrameSlot mem head i < 2^w) :
    value (fun b => (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x tape)
      (pointerField g digits i,b))=opaqueFrameSlot mem head i := by
  simpa only [liveFrame_eval,frame,Frame.select_eval,transpose,pointerField,SignedFields.pointer_bits,
    SignedFields.pointers,Frame.subst_eval] using
    OpaqueSlots.fromBank_runtime F N cell aux sid edge port physical code fit entry host sites live head origin
      arena stride gap desc before placed mem boxes geo image bounds i ptr row receive room

end CellPacketGeometry.History.Native.FiniteFields

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords VPVNP.BurstRAM RoutingISA CellPacket
open Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s : Shape} {n C d k w t J : ℕ} {Z H R B : Type} [Fintype Z] [Fintype H] [Fintype R] [Fintype B]
    (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
    (boxes : Fin s.sites → List (Source.Box (Fin J)))
    (old : Frame (Z ⊕ H) (FrozenTape.Pins R B t))
    (entry : Fin J → Fin s.sites) (arena stride gap desc g digits : ℕ) (valid : Z)
    (z : Z → Bool) (saved : H → Bool)

local notation3 (prettyPrint := false) "src" => liveFrame (H:=H) F boxes entry arena stride gap desc g digits
local notation3 (prettyPrint := false) "feed" => Terminal.feeds (s:=s) F occupied portUsed boxes old src valid
local notation3 (prettyPrint := false) "args" => (feed).arguments (Sum.elim z saved)
local notation3 (prettyPrint := false) "slot" => fun j : Fin J => value (fun b => (frame F boxes entry arena stride gap desc g digits).eval z (pointerField g digits j,b))

variable {a : ℕ} {I : Type} (T : LiveWords.Template (Spare.Field C g digits (Fin J)) I (Fin J) a (C+1))
    (read : Fin a → I → ℕ)
local notation3 (prettyPrint := false) "ref" => (fun j : Fin J => Sum.inl (Sum.inr j) : Fin J → T.Fields)

/-- The dynamic input read by each opaque reference is the actual finite-field
pointer selected by the address circuit. This identity includes zero and
does not require the factor body at this key to pass its later checks. -/
theorem sourcePointer (i : Fin J) : T.arguments args read (ref i) = slot i := by
  apply congrArg value
  funext b
  exact liveFrame_eval F boxes entry arena stride gap desc g digits z saved (pointerField g digits i,b)


open CellAddressPhysical CellAddresses RoutingOutputs

variable {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (aux : N.Site → ℕ) (sid : N.Site ↪ Fin s.sites)
    (edge : N.Edge ↪ Fin s.edges) (port : P ↪ Fin n) (physical : Represents N cell aux sid edge port F z)
    (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (host : Fin J → N.Site) (sites : ∀ i, entry i=sid (host i)) (live : Fin ports → P)
    (head origin : ℕ) (before placed mem : ℕ → ℕ)
local notation3 (prettyPrint := false) "layout" => privateLayout head origin s.edges C J desc gap

include physical code fit sites in
/-- The opaque reference in the emitted directory points to the address actually read
by the native receiver, including its physical cell bank and original row offset. -/
theorem sourcePointer_runtime (i : Fin J)
    (geo : Image F (sid ∘ host) (port ∘ live) z origin before)
    (image : (layout).Image before J placed) (bounds : (layout).Fits w before)
    (ptr : mem (head+64)=(layout).raw)
    (row : Directory.ISA.placement mem (layout).raw i=Directory.ISA.placement placed (layout).raw i)
    (receive : mem (mem (head+72)+2*(cell (host i)).val+1)=arena+stride*(cell (host i)).val)
    (room : opaqueFrameSlot mem head i < 2^w) :
    T.arguments args read (ref i) = opaqueFrameSlot mem head i := by
  have actual := pointer_runtime F boxes entry arena stride gap desc g digits N cell aux sid edge port
    physical code fit host sites live head origin before placed mem saved geo image bounds i ptr row receive room
  have reported := sourcePointer F occupied portUsed boxes old entry arena stride gap desc g digits valid z saved T read i
  exact reported.trans ((congrArg (ParseBatchSort.value (w:=w))
    (funext (fun bit => (liveFrame_eval F boxes entry arena stride gap desc g digits z saved (pointerField g digits i,bit)).symm))).trans actual)

end CellPacketGeometry.History.Native.FiniteFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSewnTrackedPowerRead.lean
section

/-! # Reading the original terminal power word from its actual sewn cube path

A routed cable may expose different bits to its two endpoint sites. The pullback
therefore extends the words at the chosen host only. It reassembles the exterior
cables and the delivered grouped free fields before zero-padding unused lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
open private extendWires from OAI.Computability.BorderVNP.PackedSewnTileColumnReads
open scoped Classical
set_option maxHeartbeats 1800000

section Sewing

variable {D n d blocks b h K s exp : ℕ} {A Fine Free Cable Group Cell Team Param Gadget : Type}
    [Fintype Cable] [DecidableEq Cell] [Fintype Team] [Fintype Param]
    {bits : A → ℕ} {cwidth : Cable → ℕ} (N : Network D A bits) (fine : Fine ↪ Σ a, Fin (bits a))
    (B : Bundle (FineView.layout N fine) Free Cable cwidth) (width : Group → ℕ)
    (lane : Free ↪ Σ g, Fin (width g)) (owner : Group → N.Site)
    (aligned : ∀ f, owner (lane f).1 = B.layout.attach f)
    (t : Tracked Team Param Gadget exp N) {cell : N.Site → Cell}

variable (slot : LiveBit (B.layout.packExternal width owner) cell ↪ Slot n d blocks (h*b)) (a : Physical.Path (B.layout.packExternal width owner) cell n d blocks b h K s)
    (bank : Ports width)

/-- The original incident cables and free words obtained from one actual sewn
host, including the chosen path's own half of every externally sewn cable. -/
noncomputable def sewnPathPowerInput (v : N.Site) : PowerInput N :=
  let z := extendWires (B.layout.packExternal width owner) v (pathEdges slot a v)
  let external := Network.readExternal width lane bank
  ⟨fun e => z (.inl e),FineView.extend fine (B.joined external (fun e => z (.inr e)))⟩

/-- Free grouping, exterior sewing and fine-slot extraction preserve the selected
unary bit on the specified path, even when the opposite endpoint has a different
value. Both readings take place at the tracked slot's own host. -/
theorem sewn_localUse (w : PowerSlot Team Param exp) :
    ((B.tracked (FineView.tracked N fine t)).packExternal width lane owner aligned).words.localUse (pathEdges slot a) (fun _ f => bank f.val) w.1 w.2.1 w.2.2 =
      t.powerRead w (sewnPathPowerInput N fine B width lane owner slot a bank (t.words.site w)) := by
  let v := t.words.site w
  let z := extendWires (B.layout.packExternal width owner) v (pathEdges slot a v)
  let free := Network.readExternal width lane bank
  have hz : (fun e : Packing.Inherited.Incident (B.layout.packExternal width owner) v => z e.val) = pathEdges slot a v := by
    funext e j
    simp only [z,extendWires,dite_eq_left e.property]
  have hl := congrArg (fun edges => ((B.tracked (FineView.tracked N fine t)).packExternal width lane owner aligned).words.selected v edges (fun f => bank f.val) w) hz
  exact hl.symm.trans (congrFun (B.read (FineView.tables N fine t.words.selected) z free v) w)

/-- Changing unused delivered words keeps the complete reconstructed terminal
input at each chosen host, with every asymmetric path endpoint held fixed. -/
theorem sewnPathPowerInput_congr (other : Ports width) (v : N.Site)
    (agree : ∀ f, bank (lane f).1 (lane f).2 = other (lane f).1 (lane f).2) :
    sewnPathPowerInput N fine B width lane owner slot a bank v =
      sewnPathPowerInput N fine B width lane owner slot a other v := by
  have same : Network.readExternal width lane bank = Network.readExternal width lane other := by
    funext f _
    exact agree f
  unfold sewnPathPowerInput
  rw [same]

end Sewing


section Enriched
open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance sewnPowerTeam {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j


set_option synthInstance.maxSize 4000
set_option maxRecDepth 6000

variable (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((fan S)^T) → Hidden) {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (enrichedSewnLayout G axes gridDepth order position count M bottom installed q).Site → Cell}
    (slot : LiveBit (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (a : Physical.Path (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))

/-- The local terminal cable and port assignments for one actually attained sewn
cube host. Its original nested external words use the inverse copy flattening. -/
noncomputable def enrichedPathPowerInput (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout :=
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let old := sewnPathPowerInput L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner slot a bank v
  ⟨old.edges,nestedPorts _ (fan S) T old.ports⟩

/-- The selected bit of the genuine enriched exterior path reads the pre-sewing
terminal's unary slot on this same path's old cables and supplied free fields. -/
theorem enrichedSewn_localUse (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let t0 := EnrichedOuterReplay.terminal M y hy pos bottom base q z
    (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).words.localUse
      (pathEdges slot a) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      t0.powerRead w0 (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a bank
        (t0.words.site w0)) := by
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base q z
  exact sewn_localUse L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner (h.groupAligned hg room)
    tag.flat slot a bank w0

omit [DecidableEq Cell] in
/-- The processor team reading the sewn unary bit is the selected owner of its
actual retained original host cell on this very cube path. -/
theorem enrichedSewn_power_owner {Owner : Type} (label : Cell → Label (cn+1) cd) (team : Fin cd → Owner)
    (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let old := portEquiv (fan S) Team T w0.1
    pathOwner label team a (.inl ((enrichedSewnTerm G axes gridDepth order position count M bottom installed
      y hy pos base hg q z).words.site w0)) =
      team (label (cell ((enrichedOuterHosts M bottom q).site ⟨old.1,(base (z old.1)).words.site (old.2,w0.2)⟩))
        (chosen cb cs a.2.2.2.1)) := by
  exact congrArg (fun v => team (label (cell v) (chosen cb cs a.2.2.2.1)))
    (EnrichedOuterReplay.terminal_power_site y hy pos M bottom base q z w0)

/-- The actual path reconstructs the same old terminal wires and grouped words
when two supplied free buffers agree on every emitted literal and pin lane. -/
theorem enrichedPathPowerInput_congr
    (other : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))
    (agree : ∀ f, let field := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) f
      bank field.1 field.2 = other field.1 field.2)
    (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a bank v =
      enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a other v := by
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  have he := sewnPathPowerInput_congr L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner slot a bank other v agree
  exact congrArg (fun inp : PowerInput L =>
    (⟨inp.edges,nestedPorts _ (fan S) T inp.ports⟩ : PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout)) he

open RoutingISA RoutingISA.Transmission RoutingISA.Pins VPVNP.BurstRAM
variable {word entries desc origin stride : ℕ} {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool}
    {wire : Routing.WireLayout (R+1) r link} {pp lp : ℕ → ℕ × ℕ} {own : ℕ → Fin (R+1)}
    {H : Fin (R+1) → TeamHistory word} {ib hb sb : Fin (R+1) → ℕ}
    (delivery : ReturnedDelivery G inputPin ext wire
      (freeDirectory R r (G.program.length+t) link (GridHosts.tileCount axes gridDepth)
        (GridHosts.inputBlockWidth r n axes gridDepth) entries desc)
      pp lp own origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u)))
    (pin : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (extendGuess pin) (H u).initial)

include delivery subst in
/-- The bit observed at this sewn path's host on the returning machine memories
is the pre-sewing terminal bit with the canonical substituted pin and literal
lanes. No equality of two distinct cable endpoint reads is required. -/
theorem enrichedSewn_received_localUse (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let t0 := EnrichedOuterReplay.terminal M y hy pos bottom base q z
    let received := receivedBank (V := GridHosts.tileCount axes gridDepth) (g := GridHosts.inputBlockWidth r n axes gridDepth)
      lp own origin stride H
    let fixedBank := canonicalBank (G := G) hg (GridHosts.gridRoom G Fintype.card_pos) pin
    (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).words.localUse
      (pathEdges slot a) (fun _ f => received f.val) w0.1 w0.2.1 w0.2.2 =
      t0.powerRead w0 (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a fixedBank
        (t0.words.site w0)) := by
  intro t0 received fixedBank
  have read := enrichedSewn_localUse G axes gridDepth order position count M bottom installed y hy pos base hg q z slot a received w0
  have same := enrichedPathPowerInput_congr G axes gridDepth order position count M bottom installed hg q slot a received fixedBank
    (received_used hg (GridHosts.gridRoom G Fintype.card_pos) delivery pin subst) (t0.words.site w0)
  exact read.trans (congrArg (t0.powerRead w0) same)

end Enriched

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedReportOwner.lean
section

/-! # The actual numbered processor of each reported original power slot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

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

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance filteredReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local notation "fan₀" => EnrichedOuter.fan S
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "batch₀" => SewnTape.teamNumber fan₀ T copies R count

/-- The actual final cell receiving the original named sidecar, obtained by
tracking this source tile through all selected public compression stages. -/
noncomputable def originalReportCell (j : Fin N) : Fin C :=
  cell ((enrichedOuterHosts M bottom q).site ⟨(origin j).1,Eq.mpr (congrArg Network.Site installed) (origin j).2⟩)

/-- The numbered tally and the actual native source map assign this occurrence
to the same processor on the current path, including selector-dependent labels. -/
theorem numbered_report_owner (i : Fin copies) (u : Fin (fan₀^T) × WeightSites (k+1) _ r (Fin.last k)) :
    let j := numberedOriginalReportSlots count param (i,u)
    let words := (tag₀).words.number batch₀ param scalar
    routedPowerOwner (numberTables param scalar (tag₀).tags) words label owners path j =
      owners (label (originalReportCell (cell := cell) p fit position free count M bottom installed q origin
        (W.weightRow position origin u)) (chosen cb cs path.2.2.2.1)) := by
  let old := originalReportSlots fan₀ T copies (Nat.clog 2 (r*(2*k+1)+1)) (i,u)
  let base₀ := base (Gadget := Gadget) p fit W position bottom installed
  let source := GridPlacement.cell position W.route (W.routedPowerSite position u.2)
  have named : origin (W.weightRow position origin u) = (u.1,source) := origin.apply_symm_apply _
  have where₀ : (base₀ (z u.1)).words.site ((i,()),u.2) = Eq.mpr (congrArg Network.Site installed) source :=
    (Tracked.castLayout_power_site installed.symm (W.bundle position copies (z u.1)) ((i,()),u.2)).trans
      (congrArg (Eq.mpr (congrArg Network.Site installed)) (W.bundle_power_site position (z u.1) i u.2))
  have here := enrichedSewn_power_owner (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos base₀ hg q z (cell := cell) path label owners old
  have idx := (portEquiv fan₀ (Fin copies × Unit) T).apply_symm_apply (u.1,i,())
  change pathOwner label owners path (.inl ((tag₀).words.site ((numberSlot batch₀ param).symm (numberSlot batch₀ param old)))) = _
  rw [Equiv.symm_apply_apply]
  let process (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :=
    owners (label (cell v) (chosen cb cs path.2.2.2.1))
  let kept := (enrichedOuterHosts M bottom q).site
  let address (b : Fin (fan₀^T) × (Fin copies × Unit)) :=
    process (kept ⟨b.1,(base₀ (z b.1)).words.site (b.2,u.2)⟩)
  let original (b : Fin (fan₀^T) × (Fin axes → Deck (gridDepth+2))) :=
    process (kept ⟨b.1,Eq.mpr (congrArg Network.Site installed) b.2⟩)
  have where' := congrArg (fun v : bottom.val.pack.layout.Site => process (kept ⟨u.1,v⟩)) where₀
  exact here.trans ((congrArg address idx).trans (where'.trans (congrArg original named).symm))


end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBottomRetainedReports.lean
section

/-! # Physical offsets and retained prefixes of bottom report operands

The supplemental equalities have one translated base for the staged reports
and another for the compact cursor. The old site's private bits retain their
addresses through every shortening layer. Final placement appends incoming
words and puts the whole site at its real prefix within the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse Inherited

private theorem links_shift (off base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    (links base stride copies cursor ps).map (fun r => r.shift off) =
      links (off+base) stride copies (off+cursor) ps := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨tag,k⟩
    simp only [links,List.map_cons]
    rw [ih]
    simp only [Record.shift,stagedPort,usePort,Port.shift,Nat.add_assoc]

/-- Relocating a complete supplemental block shifts both bank addresses and
preserves all strided copy/width fields and the final zero-padding command. -/
theorem reportRows_shift (off base orig cap copies cursor : ℕ) (fs : List Factor) :
    (reportRows base orig cap copies cursor fs).map (fun r => r.shift off) =
      reportRows (off+base) orig cap copies (off+cursor) fs := by
  simp only [reportRows,List.map_append,links_shift,List.map_cons,List.map_nil]
  simp only [padding,Record.shift,stagedPort,Port.shift,Nat.add_assoc]

/-- The actual translated supplemental block checks the original private
coordinates against the translated bank, including the unused suffix. -/
theorem reportRows_valid_shift (bank : ℕ → Bool) (boxes : List (List Factor))
    (off base orig cap copies cursor : ℕ) (fs : List Factor) :
    (∀ r ∈ reportRows (off+base) orig cap copies (off+cursor) fs,r.Valid boxes bank) ↔
      ∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes (fun k => bank (off+k)) := by
  rw [← reportRows_shift]
  simp only [List.forall_mem_map,Record.valid_shift]

/-- Source-major name lookup commutes with a translated use cursor. -/
theorem namedAt_shift (bank : ℕ → Bool) (use : Port → Bool) (off copies copy cursor : ℕ) (ps : List (Port × ℕ)) :
    NamedAt bank use copies copy (off+cursor) ps ↔
      NamedAt (fun k => bank (off+k)) use copies copy cursor ps := by
  rw [namedAt_iff,namedAt_iff]
  simp only [Nat.add_assoc]

open private bits_left from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

/-- The original complete work tape is read unchanged from any intrinsic
retained bank; input staging added at later cuts lies after that tape. -/
theorem complete_read {a s : Site} (p : a.Retention s) (x : Fin s.incoming → Bool)
    (g : Fin a.work → Bool) (k : ℕ) (hk : k < a.work) :
    bits (p.complete x g) x k = bits g (p.readInput x) k :=
  (bits_left (p.complete x g) x (Fin.castLE p.work_le ⟨k,hk⟩)).trans
    ((p.complete_prefix x g ⟨k,hk⟩).trans (bits_left g (p.readInput x) ⟨k,hk⟩).symm)

private theorem copyLane_lt {copies stride : ℕ} (i : Fin copies) (k : Fin stride) :
    i.val*stride+k.val < copies*stride := by
  have h := Nat.mul_le_mul_right stride i.isLt
  rw [Nat.succ_mul] at h
  have := k.isLt
  omega

/-- For a passing physical site, simultaneously recover a passing birth tape
and every selected/staged relative lane of every original copy. -/
theorem accepted_copy_reads {a s : Site} (p : a.Retention s) (loc : a.Local)
    (x : Fin s.incoming → Bool) (raw : Fin s.work → Bool) (obs : List (Bool × Option ℕ))
    (ok : s.observe (bits raw x) = some obs) (copies stride : ℕ) (room : copies*stride ≤ a.work) :
    ∃ g : Fin a.work → Bool, a.observe (bits g (p.readInput x)) = some obs ∧ p.complete x g = raw ∧
      ∀ (i : Fin copies) (k : Fin stride), bits raw x (i.val*stride+k.val) =
        bits g (p.readInput x) (i.val*stride+k.val) := by
  obtain ⟨g,hg,eq⟩ := (p.observe_iff loc x obs raw).mp ok
  refine ⟨g,hg,eq,?_⟩
  intro i k
  rw [← eq]
  exact complete_read p x g _ ((copyLane_lt i k).trans_le room)

end Packing.BottomReports

namespace Packing.Inherited.Placement

open Crossing CellSparse CellAddresses BottomReports
open CellMacro
open private sizes off capacity region read_prefix off_fits from OAI.Computability.BorderVNP.PackedCompleteInnerHistory
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {ext : P → ℕ} (N : Network D P ext)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site) (hs : ∀ v,(state v).incoming = incoming N v)
    (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (work : Work N cell c state)

local notation "installed₀" => install N cell c siteID edgeID portID state hs g x work
local notation "bank₀" => bank N cell c (Site.size ∘ state) g installed₀ x

/-- Read any private retained lane from the actual merged cell, with an
arbitrary supplemental bit suffix after the supplied inputs. -/
theorem installed_work_at (v : {v : N.Site // cell v = c}) (k : Fin (state v.val).work) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID (fun u => (state u).size) v+k.val) = work v k := by
  let j : Fin (state v.val).size := k.castAdd (state v.val).incoming
  have bound := (Nat.add_lt_add_left j.isLt (off N cell c siteID state v)).trans_le
    (off_fits N cell c siteID state v)
  have pre := read_prefix N cell c state g installed₀ x tail _ bound
  apply pre.trans
  apply (site_at N cell c (fun u => (state u).size) siteID g installed₀ x v j).trans
  have read := congrFun (read_install N cell c siteID edgeID portID state hs g x work v) j
  exact read.trans (Fin.append_left ..)

/-- The physical cell address of any original selected or staged bit after
installation reads exactly the same birth work bit, at its old relative address. -/
theorem installed_birth_at (v : {v : N.Site // cell v = c}) {a : Site} (p : a.Retention (state v.val))
    (input : Fin (state v.val).incoming → Bool) (birth : Fin a.work → Bool)
    (completed : work v = p.complete input birth) (k : Fin a.work) (tail : List Bool) :
    lookup (bank₀++tail) (siteBase N cell c siteID (fun u => (state u).size) v+k.val) = birth k := by
  apply (installed_work_at N cell c siteID edgeID portID state hs g x work v (k.castLE p.work_le) tail).trans
  rw [completed]
  exact p.complete_prefix input birth k

open private bits_left from OAI.Computability.BorderVNP.PackedPaidBoxWordLimit

/-- A passing staged birth row and the actual supplemental equality force the
final compact use, final staged bit and final selected fine wire to equal the
same original private bit. The compact cursor can lie anywhere in the owning
cell's report area, independently of the retained site's work base. -/
theorem installed_selected_report (v : {v : N.Site // cell v = c}) {a : Site}
    (p : a.Retention (state v.val)) (input : Fin (state v.val).incoming → Bool) (birth : Fin a.work → Bool)
    (completed : work v = p.complete input birth) (original : List Factor) (orig cap copies cursor : ℕ)
    (room : copies*bottomStride orig cap ≤ a.work) (marksFit : count original ≤ cap)
    (i : Fin copies) (r : Fin (count original)) (tail : List Bool) (boxes : List (List Factor))
    (wireFits : (selectedWires original)[r.val]'(by simpa only [selectedWires_length] using r.isLt) < bottomStride orig cap)
    (stagePass : ∀ f ∈ stage orig original, (f.observe (bits birth (p.readInput input))
      (i.val*bottomStride orig cap) i.val).isSome = true)
    (suppPass : ∀ row ∈ reportRows (siteBase N cell c siteID (fun u => (state u).size) v)
      orig cap copies cursor original, row.Valid boxes (lookup (bank₀++tail))) :
    let off := siteBase N cell c siteID (fun u => (state u).size) v
    let bank := lookup (bank₀++tail)
    let stride := bottomStride orig cap
    let wire := (selectedWires original)[r.val]'(by simpa only [selectedWires_length] using r.isLt)
    bank (cursor+r.val*copies+i.val) = bits birth (p.readInput input) (i.val*stride+wire) ∧
      bank (off+i.val*stride+orig+r.val) = bank (off+i.val*stride+wire) := by
  intro off bank stride wire
  have hr : orig+r.val < stride := by
    have h := r.isLt
    dsimp only [stride,bottomStride]
    omega
  have lane (k : Fin stride) : bank (off+i.val*stride+k.val) =
      bits birth (p.readInput input) (i.val*stride+k.val) := by
    let t : Fin a.work := ⟨i.val*stride+k.val,(BottomReports.copyLane_lt i k).trans_le room⟩
    rw [Nat.add_assoc]
    exact (installed_birth_at N cell c siteID edgeID portID state hs g x work v p input birth completed t tail).trans
      (bits_left birth (p.readInput input) t).symm
  have staged := lane ⟨orig+r.val,hr⟩
  have selected := lane ⟨wire,wireFits⟩
  have originalEq := ((stage_pass (bits birth (p.readInput input)) _ i.val orig original).mp stagePass).2 r
  have eq : bank (off+i.val*stride+orig+r.val) = bits birth (p.readInput input) (i.val*stride+wire) := by
    rw [Nat.add_assoc (off+i.val*stride)]
    apply staged.trans
    simpa only [Nat.add_assoc] using originalEq
  have linked := (reportRows_valid bank boxes off orig cap copies cursor original marksFit).mp suppPass
    i.val i.isLt r.val (r.isLt.trans_le marksFit)
  rw [stageValue,ite_eq_left r.isLt] at linked
  exact ⟨linked.symm.trans eq,eq.trans selected.symm⟩

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRetainedNativeOperand.lean
section

/-! # The selected power bit of a true native report occurrence

A physical report ordinal retains the original source site and copy through
the stable cell/bundle enumeration. Its value comes from the actual selected
wire of the surviving prewired term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BundleDirectory
open scoped Classical

private theorem uses_congr {a b : ReportBundle} (eq : a = b) (r : Fin a.positions.length) (i : Fin a.header.copies) :
    a.uses (finProdFinEquiv (r,i)) = b.uses (finProdFinEquiv
      (Fin.cast (congrArg (fun z : ReportBundle => z.positions.length) eq) r,
        Fin.cast (congrArg (fun z : ReportBundle => z.header.copies) eq) i)) := by subst b; rfl

/-- Stable grouping carries the actual stored use bit through the same
source and clone equivalence that decodes its immutable parameter fields. -/
theorem ownedUse_bit {l : ReportLayout} {N C copies : ℕ} {Team Slots : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team) (cells : Fin cs.length ≃ {c : Fin C // team c = t})
    (bundle : Fin N → ReportBundle) (grouped : ∀ i : Fin cs.length, cs[i].bundles =
      (sourceRows owner (cells i).val.val).map bundle) (slotRow : Slots → Fin N)
    (clone : ∀ j,(bundle j).header.copies = copies)
    (mark : ∀ j, Fin (bundle j).positions.length ≃ {v : Slots // slotRow v = j})
    (value : Fin copies → Slots → Bool)
    (source : ∀ j r (i : Fin (bundle j).header.copies), (bundle j).uses (finProdFinEquiv (r,i)) =
      value (i.cast (clone j)) (mark j r).val) (u : UseOccurrence cs) :
    let a := ownedUseEquiv cs owner team t cells bundle grouped slotRow clone mark u
    cs[u.1].bundles[u.2.1].uses u.2.2 = value a.1 a.2.val := by
  let b := cs[u.1].bundles[u.2.1]
  let j := (ownedBundleEquiv cs owner team t cells bundle grouped ⟨u.1,u.2.1⟩).val
  have hb : b = bundle j := ownedBundleEquiv_read cs owner team t cells bundle grouped ⟨u.1,u.2.1⟩
  let rc : Fin b.positions.length × Fin b.header.copies := finProdFinEquiv.symm u.2.2
  let rank := rc.1.cast (congrArg (fun z : ReportBundle => z.positions.length) hb)
  let copy := rc.2.cast (congrArg (fun z : ReportBundle => z.header.copies) hb)
  have read : b.uses u.2.2 = b.uses (finProdFinEquiv (rc.1,rc.2)) :=
    congrArg b.uses (finProdFinEquiv.apply_symm_apply u.2.2).symm
  apply read.trans ((uses_congr hb rc.1 rc.2).trans (source j rank copy))

end DiagonalTallyCellReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

/-- Equality on the physical deck cells used to read the original hidden assignment. -/
noncomputable local instance selectedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "rules₀" => W.routedRules position (sidecarReport code)

/-- For a surviving prewired term, its actual source-bit report reads exactly
the corresponding formal power slot at this fine vertex's routed owner. -/
theorem trueReport_selected {Gadget : Type} (z : W.Hidden position) (j : WeightSites n g r d)
    (c : Fin q → Deck (depth+2)) (here : cell position W.route (W.routedPowerSite position j) = c)
    (a x) (alive : W.seedTags (Gadget := Gadget) position z c a x ≠ 0) :
    trueReports rules₀ (cell position W.route) position z pack₀ c a x (sidecarReport code j) =
      (W.seedWords (Gadget := Gadget) position z).selected c a x ((),j) := by
  subst c
  apply W.seed_report position (sidecarReport code) z j _ a x alive
  have h := (W.seed_alive_trueReports (Gadget := Gadget) position (sidecarReport code) (sidecarReport_injective code)
    z _ a x).mp alive
  exact h.2 ⟨W.routedPowerSite position j,rfl⟩

variable (c : Fin q → Deck (depth+2)) (slot base copies : ℕ)
local notation "h₀" => W.seedUseHeader position c slot base copies
local notation "b₀" => W.seedUseBundle position code sites edges ports channels groups c slot base copies
local notation "orig₀" => 3*seedSiteCapacity n r q depth+Inherited.incoming (W.seedGrouped position) c

set_option maxHeartbeats 1000000 in
/-- A real sidecar row and physical clone give the actual selected bit of
the named original power slot, on every surviving grid term. -/
theorem seedUseBundle_selected {Gadget : Type} (z : W.Hidden position) (a x) (bank : ℕ → Bool)
    (i : Fin copies) (r : Fin (W.seedPositions position code sites edges ports c).length)
    (aligned : ∀ k,bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edges ports c a x k)
    (alive : W.seedTags (Gadget := Gadget) position z c a x ≠ 0) :
    let j := W.sidecarEquiv position code sites edges ports c orig₀ r
    (b₀ bank).uses (finProdFinEquiv (r,i)) = (W.seedWords (Gadget := Gadget) position z).selected c a x ((),j.val) := by
  intro j
  apply (W.seedUseBundle_at position code sites edges ports channels groups c slot base copies z a x bank i r aligned).trans
  exact W.trueReport_selected position code z j.val c j.property a x alive

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedReportPrivateWords.lean
section

/-! # Word readback of the private views on a report with no trailing outputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit GeometryFrameEncoding VPVNP.BurstRAM VPVNP.VerifierNetwork
open RoutingISA DiagonalResidueRAM ParseBatchSort

variable {s m n C d k w J A W : ℕ} {σ : Type*} [Fintype σ] {F : Fields s m n C d k w σ}
    {old : Fin J → Fin s} {x : σ → Bool} {origin : ℕ} {mem : Memory W}

/-- When all the appended words are private fields, the original native
readback gives the full word array used by the report continuation. -/
theorem privateWords_without_tail (rest : Frame σ (Outputs 0 w))
    (saved : ∀ i : Fin (C+(J+C)), readings mem (origin+m*3+count m C J A+i.val) =
      value (fun j => (privateViews F old).eval x (i,j))) :
    ∀ i : Fin ((C+(J+C))+0), mem (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F old rest).eval x (.inl (i,j))) := by
  intro i
  let j : Fin (C+(J+C)) := i
  change mem (origin+m*3+count m C J A+(j.castAdd 0).val) =
    word W (value fun z => (withPrivateViews F old rest).eval x (.inl (j.castAdd 0,z)))
  simp only [withPrivateViews,GeometryOutput.prepend_first,Fin.val_castAdd]
  rw [←saved j]
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (mem _).isLt).symm

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end
