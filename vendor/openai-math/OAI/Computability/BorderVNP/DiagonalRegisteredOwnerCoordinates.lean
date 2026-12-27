-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.RoutingISACallModel
import OAI.Computability.BorderVNP.CellCQFListMapCost
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.CoverDeckChildFrames
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout

-- OAI/Computability/BorderVNP/CubeRoutePinnedFrame.lean
section

/-! # Routing-array pointers in the ordinary signed boot bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

/-- The five scheduler pointers supplied by the fixed scalar bank. The count is produced later by the two writers. -/
structure TablePointers (tab : TableLayout) (mem : ℕ → ℕ) : Prop where
  records : mem (tab.frame+12) = tab.records
  widths : mem (tab.frame+16) = tab.widths
  offsets : mem (tab.frame+17) = tab.offsets
  used : mem (tab.frame+18) = tab.used
  ordinals : mem (tab.frame+20) = tab.ordinals

/-- Install the routing and task operands in the caller's public bank. The geometry and packet
encoders subsequently supply their own ordinary fields. -/
noncomputable def _root_.OAI.Computability.BorderVNP.RoutingISA.SignedTaskArena.Layout.routeBank {w : ℕ} (l : SignedTaskArena.Layout)
    (frame : ℕ) (other : Arg → Word w) (j : Arg) : Word w :=
  (l.bootOperand frame j.val).elim (other j) (TeamTapeInputEmit.word w)

variable {w : ℕ}

/-- At the five scheduler pointer positions the complete public argument bank has the
actual cube-arena values, even after the geometry and reference-packet encoders. -/
theorem pinnedTablePointers (arena : SignedTaskArena.Layout) (B : PacketOperands) (frame count : ℕ)
    (other : Arg → Word w) (origin edges cells : ℕ) (m : Memory w)
    (room : arena.cube.stop < 2^w) :
    let pub := B.bank (core (arena.routeBank frame other) origin edges cells)
    (∀ j ∈ [12,16,17,18,20], m (frame+j) = pub (Fin.ofNat 32 (j+1))) →
      TablePointers (arena.cube.table frame count) (readings m) := by
  intro pub hw
  let tab := arena.cube.table frame count
  have endRoom : arena.cube.pairBase < 2^w := by
    have low : arena.cube.pairBase ≤ arena.cube.stop := by
      unfold CubeArena.Layout.stop CubeArena.Layout.cellBank
      omega
    exact low.trans_lt room
  have fit : tab.records < 2^w ∧ tab.widths < 2^w ∧ tab.offsets < 2^w ∧ tab.used < 2^w ∧ tab.ordinals < 2^w := by
    dsimp only [tab,CubeArena.Layout.table,TableLayout.reserve]
    dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd] at endRoom
    omega
  have atArg (j : ℕ) (hj : j ∈ [12,16,17,18,20]) (ptr : ℕ)
      (key : arena.bootOperand frame (j+1) = some ptr) (bound : ptr < 2^w) :
      readings m (frame+j) = ptr := by
    have h := congrArg Fin.val (hw j hj)
    have lo : 7 ≤ (Fin.ofNat 32 (j+1)).val := by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    have hi : (Fin.ofNat 32 (j+1)).val ≤ 21 := by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    change (m (frame+j)).val = _
    rw [h,show pub _ = core (arena.routeBank frame other) origin edges cells (Fin.ofNat 32 (j+1)) from
      B.bank_passthrough _ _ lo hi]
    have no : core (arena.routeBank frame other) origin edges cells (Fin.ofNat 32 (j+1)) =
        arena.routeBank frame other (Fin.ofNat 32 (j+1)) := by
      simp at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
    have val : (Fin.ofNat 32 (j+1)).val = j+1 := Nat.mod_eq_of_lt (by simp at hj; omega)
    rw [no,SignedTaskArena.Layout.routeBank,val,key]
    exact Nat.mod_eq_of_lt bound
  exact ⟨atArg 12 (by decide) _ rfl fit.1,atArg 16 (by decide) _ rfl fit.2.1,
    atArg 17 (by decide) _ rfl fit.2.2.1,atArg 18 (by decide) _ rfl fit.2.2.2.1,
    atArg 20 (by decide) _ rfl fit.2.2.2.2⟩

/-- The allocated startup's complete pin/profile computation preserves all five encoded
pointers in the genuine reached RAM. -/
theorem pinnedTablePointers_of_profile {d : ℕ} (task : SignedTaskArena.Layout) (start : StartupArena)
    (team : Fin start.teams) (slot count : ℕ) (p : ReferencePacket w d) (other : Arg → Word w)
    (origin edges cells : ℕ) (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout}
    {bits : List Bool} {bank : Bank w} {saved after : Memory w} (room : task.cube.stop < 2^w) :
    let B := start.operands team slot p
    let pub := B.bank (core (task.routeBank start.frame other) origin edges cells)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice p pub bits bank saved →
      (∀ j < start.next, after j = Pins.preparedMemory B.layout guess saved B.layout.count j) →
        TablePointers (task.cube.table start.frame count) (readings after) := by
  intro B pub fitted F boot resident
  have base : (pub 0).val = start.frame := B.frameBase_word _ fitted
  have kept := (PackedHistoryCircuit.resident_frames start team slot p guess base boot resident).1
  apply pinnedTablePointers task B start.frame count other origin edges cells after room
  intro j hj
  have hj' : j < 31 := by simp at hj; omega
  simpa only [base] using kept ⟨j,hj'⟩

/-- Only the five indicated addresses are needed when a later native pass overwrites other core fields. -/
theorem TablePointers.transfer {tab : TableLayout} {m m' : ℕ → ℕ} (p : TablePointers tab m)
    (keep : ∀ j ∈ [12,16,17,18,20], m' (tab.frame+j) = m (tab.frame+j)) : TablePointers tab m' :=
  ⟨(keep 12 (by decide)).trans p.records,(keep 16 (by decide)).trans p.widths,
    (keep 17 (by decide)).trans p.offsets,(keep 18 (by decide)).trans p.used,(keep 20 (by decide)).trans p.ordinals⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteProfileDataFrame.lean
section

/-! # Actual scalar operands at private placement and demand publication

The pin layout, raw-delivery base and scheduler-record pointer arrive through
the ordinary public bank. The cell directory arrives through the selected
extended packet. Private placement writes above the complete boot frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing Packing.RoutingOutputs DiagonalResidueRAM GeometryAdvice CubeHeaderInstall

variable {w d : ℕ}

/-- The demand writer uses public argument nine while the routing table occupies
other arguments. The same public bank can therefore be used for both pinned-frame
theorems, in either allocation order. -/
theorem routeBank_withDemandBase (task : SignedTaskArena.Layout) (frame base : ℕ) (other : Arg → Word w) :
    task.routeBank frame (withDemandBase other base) = withDemandBase (task.routeBank frame other) base := by
  funext j
  by_cases same : j = 9
  · subst j
    change withDemandBase other base 9 = withDemandBase (task.routeBank frame other) base 9
    simp [withDemandBase]
  · simp [SignedTaskArena.Layout.routeBank,withDemandBase,Function.update_of_ne same]

/-- Slot 72 is the host-directory pointer in the genuine joint geometry and cube
extension. Both overlay stages leave its cube-arena operand in place. -/
theorem joint_hostWord (ar : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ) (fit : ar.hostDirectory < 2^w) :
    (jointFields (ar.extension old) fresh profile gates outputs width off ell ar.header.d ar.n
      ar.header.blocks ar.b ar.h ar.s (41 : Fin 81)).val = ar.hostDirectory := by
  unfold jointFields
  rw [Allocation.fields_other _ _ _ _ _ _ _ _ 41 (by decide),
    pinFields_other _ _ _ _ _ _ _ _ 41 (by decide)]
  change (TeamTapeInputEmit.word w ar.hostDirectory).val = ar.hostDirectory
  exact Nat.mod_eq_of_lt fit

/-- The signed tally allocator also forwards this cube operand in its reference
extension. Both stored unsigned words represent the same physical address. -/
theorem signed_hostWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (raw team subtotalWidth : ℕ) (fit : task.cube.hostDirectory < 2^w) :
    (task.extension raw team subtotalWidth old (41 : Fin 81)).val = task.cube.hostDirectory := by
  change (TeamTapeInputEmit.word w ((TeamTapeInputEmit.word w task.cube.hostDirectory).val)).val = _
  exact (Nat.mod_eq_of_lt (Fin.isLt _)).trans (Nat.mod_eq_of_lt fit)

/-- The pack-history routing, private-directory and geometry overlays preserve the
underlying host word in the literal selected by the signed startup. -/
theorem routed_hostWord (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells live fresh reserve gates outputs width off ell : ℕ) :
    Allocation.fields (controlsExtension (directoryFields old D) origin edges cells D.entries live)
      fresh reserve gates outputs width off ell (41 : Fin 81) = old 41 := by
  rw [Allocation.fields_other _ _ _ _ _ _ _ _ 41 (by decide),
    controlsExtension_other _ _ _ _ _ _ 41 (by decide),extension_other _ _ _ _ _ 41 (by decide)]
  rfl

/-- The four data compiler inputs at the returned private-slot memory. The selected
substitution and broadcast have already run. Their writes cannot change the ordinary
pin fields or the three physical directory pointers. -/
theorem slotted_dataFrame (task : SignedTaskArena.Layout) (start : StartupArena)
    (team : Fin start.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
    (origin edges cells entries desc gap : ℕ) {f : BroadcastFrame} {A : AdviceLayout} {bits : List Bool}
    {z : Bank w} {saved profile slotted : Memory w} (guess : ℕ → Bool)
    (room : start.next ≤ origin) (nextFit : start.next < 2^w) (outFit : task.cube.records < 2^w)
    (host : (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory) :
    let B := start.operands team slot packet
    let args := core (withDemandBase (task.routeBank start.frame other) start.next) origin edges cells
    let pub := B.bank args
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      JointHeader.BootHeaderState F f A packet pub bits z saved →
      (∀ j < start.next, profile j = Pins.preparedMemory B.layout guess saved B.layout.count j) →
      (privateLayout start.frame origin edges cells entries desc gap).Image (readings profile) entries (readings slotted) →
      Pins.Frame B.layout (readings pub) (readings slotted) ∧
      readings slotted (start.frame+8) = start.next ∧ readings slotted (start.frame+12) = task.cube.records ∧
      readings slotted (start.frame+72) = task.cube.hostDirectory := by
  intro B args pub fit F boot resident place
  have base : (pub 0).val = start.frame := B.frameBase_word args fit
  obtain ⟨ordinary,extended⟩ := resident_frames start team slot packet guess base boot resident
  have low := (routeInput_room start team slot packet F).2.1
  have kept (k : ℕ) (hk : k < 112) : slotted (start.frame+k) = profile (start.frame+k) :=
    Fin.ext (private_before_ends place _ (by dsimp [bases]; omega))
  have written (i : Fin 31) : slotted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
    have h := kept i.val (by have := i.isLt; omega)
    rw [← base] at h
    exact h.trans (ordinary i)
  have frameEq (i : ℕ) (hi : i < 31) :
      frameField (readings pub) (readings slotted) i = frameField (readings pub) (readings saved) i :=
    congrArg Fin.val ((written ⟨i,hi⟩).trans (boot.core ⟨i,hi⟩).symm)
  have field8 := written 8
  have field12 := written 12
  have field72 := extended (41 : Fin 81)
  rw [base] at field8 field12 field72
  refine ⟨(boot.frame.congr frameEq).pins,?_,?_,?_⟩
  · refine (congrArg Fin.val field8).trans ?_
    change (B.bank args 9).val = start.next
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase _ start.next 9).val = start.next
    rw [withDemandBase,Function.update_self,word_val _ _ nextFit]
  · refine (congrArg Fin.val field12).trans ?_
    change (B.bank args 13).val = task.cube.records
    rw [B.bank_passthrough args 13 (by decide) (by decide)]
    change (withDemandBase (task.routeBank start.frame other) start.next 13).val = _
    rw [withDemandBase,Function.update_of_ne (by decide : (13 : Arg) ≠ 9)]
    exact Nat.mod_eq_of_lt outFit
  · have h : profile (start.frame+72) = packet.extension 41 := by simpa only [Nat.add_assoc,show 31+(41 : Fin 81).val = 72 by decide] using field72
    exact (congrArg Fin.val ((kept 72 (by decide)).trans h)).trans host

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRoutePublishedPointers.lean
section

/-! # Pinned scheduler pointers after the actual delivery-directory publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

variable {w d : ℕ} (task : SignedTaskArena.Layout) (start : StartupArena) (team : Fin start.teams)
variable (slot : ℕ) (p : ReferencePacket w d)

/-- The true time-zero public scalar choices are still the routing table pointers at the
entry of the group schedule, after private placement and publishing the compacted delivery rows. -/
theorem BootResidence.demandPointers {k entries desc gap : ℕ} (count : ℕ) (other : Arg → Word w)
    (origin edges cells : ℕ) {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial after placed : Memory w} {g : Fin k → Bool}
    (room : task.cube.stop < 2^w) :
    let B := start.operands team slot p
    let pub := B.bank (core (task.routeBank start.frame other) origin edges cells)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F := F) start team slot p f advice pub mac bits initial bank g after →
      (privateLayout start.frame origin edges cells entries desc gap).Image (readings after) entries (readings placed) →
      start.next ≤ origin → ∀ rows : List Directory.Row,
      TablePointers (task.cube.table start.frame count) (readings (Directory.ISA.publish placed start.frame start.next rows)) := by
  intro B pub fits F history placement reserve rows
  obtain ⟨_,_,_,_,boot,resident⟩ := history
  have old := pinnedTablePointers_of_profile task start team slot count p other origin edges cells
    (Pins.extendGuess g) room fits boot resident
  apply old.transfer
  intro j hj
  have small : j < 112 ∧ j ≠ 9 := by simp at hj; omega
  have low : start.frame+j < start.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  exact congrArg Fin.val (directoryPublished_low rows placement reserve (start.frame+j) low (fun eq => small.2 (Nat.add_left_cancel eq)))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteProfileControls.lean
section

/-! # Secondary cell-bank controls in the published demand directory

The geometry circuit emits the control vector past its original and live placement
tables. The private slot writer touches only earlier counters and slots. Compaction
writes into the demand workspace reserved before the geometry output. Thus the
bank and stride read through frame 92 are the selected task arena's actual words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {W frame origin edges cells entries desc gap live next : ℕ} {before placed : Memory W}

/-- Every addressed secondary control survives private-slot assignment and publication
of the positive-width directory in its reserved interval before the geometry output. -/
theorem directoryPublished_control (rows : List Directory.Row)
    (place : (privateLayout frame origin edges cells entries desc gap).Image (readings before) entries (readings placed))
    (lower : frame+112 ≤ next) (room : next+7*rows.length ≤ origin) (j : ℕ) :
    let c := controlsBase origin edges cells entries live+j
    Directory.ISA.publish placed frame next rows c = before c := by
  intro c
  have large : origin ≤ c := by dsimp [c,controlsBase,bases]; omega
  rw [CableTriples.published_outside placed frame next rows c (by omega) (Or.inr (by omega))]
  apply Fin.ext
  apply place.outside
  · intro j' hj
    dsimp [c,controlsBase,privateLayout,bases]
    omega
  · right
    dsimp [c,controlsBase,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
    omega

/-- The original indirect pointer and every physical control word at the actual
pre-schedule memory, including both cell-bank controls. -/
theorem directoryPublished_controls (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (values : Fin 28 → ℕ) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (words : ∀ j : Fin 28, readings before (controlsBase origin edges cells D.entries (D.teams*D.sites)+j.val) = values j) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) ∧
      ∀ j : Fin 28, mem (mem (frame+92)+j.val) = values j := by
  intro mem
  have p := (congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega : next ≤ origin)
    (frame+92) (by omega) (by omega))).trans pointer
  change mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) at p
  refine ⟨p,fun j => ?_⟩
  rw [p]
  have size := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  exact (congrArg Fin.val (directoryPublished_control (live := D.teams*D.sites) (D.directory pp lp) place lower
    (by omega) j.val)).trans (words j)

/-- The selected task allocator supplies the actual finite words referenced by the
geometry control emitter. -/
noncomputable def taskControlVector (task : SignedTaskArena.Layout) (bits : ℕ)
    (fits : ∀ i : Fin 28, task.controls i.val < 2^bits) (i : Fin 28) : Fin (2^bits) :=
  ⟨task.controls i.val,fits i⟩

/-- With the real geometry evaluator's terminal words, the published directory exposes
frame 92 and its two cell-bank operands at their original physical addresses. -/
theorem profile_cellBank_controls {S Z : Type*} [Fintype S] [Fintype Z] {s n d k b o : ℕ}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (task : SignedTaskArena.Layout)
    (fits : ∀ i : Fin 28, task.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells d k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin D.entries → Fin s) (ports : Fin (D.teams*D.sites) → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (width : b ≤ W) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (out : ∀ i, readings before (origin+i.val) =
      value (fun j => (controlEmitter F hk old ports rest source (taskControlVector task b fits)).eval input (i,j))) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    let addr := controlsBase origin edges cells D.entries (D.teams*D.sites)
    mem (frame+92) = addr ∧ mem (addr+9) = task.cube.cellBank ∧ mem (addr+10) = task.cube.cellStride := by
  intro mem addr
  have words := (profile_controls F hk old ports rest source (taskControlVector task b fits) input origin before width out).2.2
  obtain ⟨ptr,read⟩ := directoryPublished_controls D pp lp (fun i => task.controls i.val) lower room place pointer words
  change ∀ i : Fin 28, mem (mem (frame+92)+i.val) = _ at read
  change mem (frame+92) = addr at ptr
  rw [ptr] at read
  exact ⟨ptr,(read 9).trans task.consumer_words.2.2.1,(read 10).trans task.consumer_words.2.2.2.1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteJointPacket.lean
section

/-! # One extended literal for signed geometry, routing, cube and tally

The chosen reader supplies one 81-word reference-packet extension. Its geometry
words and demand-directory pointers occupy positions disjoint from the cube,
lookup and tally operands. The two representations below give the same packet
word for word, so both native startup proofs apply to one physical execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

/-- The nine words that belong to routing geometry and the positive-width delivery
directory within the complete reference extension. -/
private def routingFields : List ℕ := [64,65,66,67,68,69,70,87,92]

/-- The complete placement and demand operands on an otherwise supplied reference. -/
def routingExtension (old : Fin 81 → Word w) (D : Directory.Layout) (origin edges cells : ℕ) : Fin 81 → Word w :=
  controlsExtension (directoryFields old D) origin edges cells D.entries (D.teams*D.sites)

private theorem routingExtension_other (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells : ℕ) (i : Fin 81) (h : i.val+31 ∉ routingFields) :
    routingExtension old D origin edges cells i = old i := by
  simp only [routingFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  rw [routingExtension,controlsExtension_other _ _ _ _ _ _ _ (by tauto),
    extension_other _ _ _ _ _ _ (by simp only [List.mem_cons,List.not_mem_nil,or_false]; tauto)]
  unfold directoryFields
  split <;> simp_all

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- The natural-valued tally frame already contains each original cube operand.
A second cube overlay recovers the same stored machine word, including its residue. -/
theorem cube_over_signed (task : SignedTaskArena.Layout) (raw team subtotalWidth : ℕ) (old : Fin 81 → Word w) :
    task.cube.extension (task.extension raw team subtotalWidth old) = task.extension raw team subtotalWidth old := by
  have repack (x : Word w) : TeamTapeInputEmit.word w x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  funext i
  fin_cases i <;> first | rfl | exact (repack (TeamTapeInputEmit.word w _)).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- Geometry/placement and static cube/header overlays commute on every one of
the 81 positions. This calculation depends only on the published address layout. -/
private theorem commute (ar : CubeArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells header d a bc blocks profile cap : ℕ) :
    pinFields (ar.extension (routingExtension old D origin edges cells)) header d a bc blocks profile cap =
      routingExtension (pinFields (ar.extension old) header d a bc blocks profile cap) D origin edges cells := by
  funext i
  fin_cases i <;> rfl

/-- The one literal vector used by the chosen reader in the signed profile, cube
and sparse report. The initial length-dependent values include the task windows,
report arena, host and pair directories, and the originally supplied fields. -/
noncomputable def signedProfileExtension (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    Fin 81 → Word w :=
  jointFields (task.cube.extension (routingExtension (task.extension raw team subtotalWidth old) D origin edges cells))
    fresh profile gates outputs width off ell task.cube.header.d task.cube.n task.cube.header.blocks
    task.cube.b task.cube.h task.cube.s

/-- The chosen packet is exactly the extension required by the profile's geometry,
private placement, and populated directory. Its remaining words are the same
tally/cube packet with the secondary cube bootstrap operands installed. -/
theorem signedProfileExtension_geometry (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell =
      Allocation.fields (controlsExtension (directoryFields
        (pinFields (task.extension raw team subtotalWidth old) (Allocation.stop fresh profile gates outputs width w)
          task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
          (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)) D)
        origin edges cells D.entries (D.teams*D.sites)) fresh profile gates outputs width off ell := by
  unfold signedProfileExtension jointFields
  rw [commute,cube_over_signed]
  rfl

/-- Every lookup, fixed task and tally word outside the geometry, directory and
secondary-header writes has exactly the stored signed-task value in the same vector. -/
theorem signedProfileExtension_taskWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (unused : i.val+31 ∉ [59,60,61,63,64,65,66,67,68,69,70,87,92,96,97,98,99,100,101,104,105,106,107,108,109,110,111]) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell i =
      task.extension raw team subtotalWidth old i := by
  rw [signedProfileExtension_geometry,Allocation.fields_other _ _ _ _ _ _ _ _ i (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)]
  change routingExtension _ D origin edges cells i = _
  rw [routingExtension_other _ _ _ _ _ _ (by
    simp only [routingFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)]
  exact pinFields_other _ _ _ _ _ _ _ _ i (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)

/-- The physical group budget (frame 31) stays in the caller's first
reference-extension word, including in the baseline passed to the native
cube scheduler. -/
theorem routingExtension_budgetWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth : ℕ) :
    routingExtension (task.extension raw team subtotalWidth old) D origin edges cells 0 = old 0 := by
  rw [routingExtension_other _ _ _ _ _ _ (by decide)]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (old 0).isLt

/-- The selected routing extension sets the indirect control pointer used by the
cell writer; the geometry overlay does not replace this routing slot. -/
theorem signedProfileExtension_controlPointer (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (fit : controlsBase origin edges cells D.entries (D.teams*D.sites) < 2^w) :
    (signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs
      width off ell (61 : Fin 81)).val = controlsBase origin edges cells D.entries (D.teams*D.sites) := by
  rw [signedProfileExtension_geometry,Allocation.fields_other _ _ _ _ _ _ _ _ 61 (by decide)]
  exact Nat.mod_eq_of_lt fit

/-- The five lookup operands and the four native deck operands all survive as the
same signed-task words in the selected reference packet. Indices count from zero
inside the 81-word literal, whose first word goes to frame position 31. -/
theorem signedProfileExtension_lookupWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (field : i.val ∈ [14,40,49,52,53,16,48,50,51]) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell i =
      task.extension raw team subtotalWidth old i := by
  apply signedProfileExtension_taskWord
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at field ⊢
  omega

/-- Each signed report operand at its specified position is the allocator's
actual unsigned value when it fits in the selected reader word. -/
theorem signedProfileExtension_report (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (report : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95]) :
    let previous := fun k => (task.cube.extension old ⟨min (k-31) 80,by omega⟩).val
    let value := task.reportFields raw team subtotalWidth previous (31+i.val)
    value < 2^w → (signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile
      gates outputs width off ell i).val = value := by
  intro previous value fit
  rw [signedProfileExtension_taskWord]
  · exact Nat.mod_eq_of_lt fit
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at report ⊢
    omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallySignedHeaderSeed.lean
section

/-! # The real signed reference packet and copied subtotal header at startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalResidueRAM PackedHistoryCircuit
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader Packing

variable {w reserve axes groups cap width : ℕ} (l : Layout)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable (pub : Arg → Word w) (raw team : ℕ)

/-- All post-cell reads supplied by the parsed boot image, apart from the packet
lookup tables and count published by subsequent native stages. -/
structure HeaderSeed (mem : Memory w) : Prop where
  /-- Length-only allocator words, including the machine's real word width. -/
  seed : SelectedSeed l.after pub mem raw l.dim l.cube.teams team width
  /-- The true dimension preceding the scalar positions in the cube suffix. -/
  parameters : (mem ((pub 0).val+95)).val=l.p.parameters
  /-- The entire transmitted claim in its native packed-word input format. -/
  subtotal : DiagonalTallyBits.WordsAt mem raw p.tallyWords

/-- Physical addresses read from the original signed header before the tally
evaluation. The second interval contains one RAM word per transmitted bit. -/
def headerSeedRead (frame raw length x : ℕ) : Prop :=
  (∃ i ∈ [33,34,36,38,39,40,44,95,101], x=frame+i) ∨ (raw ≤ x ∧ x<raw+length)

theorem headerSeedRead_below {frame raw length x floor : ℕ} (read : headerSeedRead frame raw length x)
    (frameFit : frame+112 ≤ floor) (rawFit : raw+length ≤ floor) : x<floor := by
  rcases read with ⟨i,hi,rfl⟩ | bounds
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  · omega

theorem headerSeedRead_other {frame raw length x j : ℕ} (read : headerSeedRead frame raw length x)
    (lower : frame+112 ≤ raw) (small : j<112) (away : j ∉ [33,34,36,38,39,40,44,95,101]) : x≠frame+j := by
  rcases read with ⟨i,hi,rfl⟩ | bounds
  · exact fun eq => away (Nat.add_left_cancel eq ▸ hi)
  · omega

/-- The retained original words suffice even on a history with an arbitrary
common claim. The last column has exactly the width in the parsed header. -/
theorem HeaderSeed.transfer {m mt : Memory w} (s : HeaderSeed l p pub raw team m)
    (kept : ∀ x,headerSeedRead (pub 0).val raw (l.cube.teams*l.dim*width) x → mt x=m x) :
    HeaderSeed l p pub raw team mt := by
  have field (i : ℕ) (hi : i ∈ [33,34,36,38,39,40,44,95,101]) :
      mt ((pub 0).val+i)=m ((pub 0).val+i) := kept _ (Or.inl ⟨i,hi,rfl⟩)
  obtain ⟨⟨dim,localAddr⟩,⟨rawAddr,teams,teamID,wid⟩,⟨descriptors,machineWidth⟩⟩ := s.seed
  refine ⟨⟨⟨field 33 (by decide) ▸ dim,field 34 (by decide) ▸ localAddr⟩,
    ⟨field 36 (by decide) ▸ rawAddr,field 38 (by decide) ▸ teams,field 39 (by decide) ▸ teamID,field 40 (by decide) ▸ wid⟩,
    ⟨field 44 (by decide) ▸ descriptors,field 101 (by decide) ▸ machineWidth⟩⟩,field 95 (by decide) ▸ s.parameters,?_⟩
  apply DiagonalTallyBits.words_congr _ _ raw width _ s.subtotal p.tallyWords_width
  intro x lo hi
  exact kept x (Or.inr ⟨lo,p.tallyWords_length ▸ hi⟩)

/-- The actual return of the positive-header boot installs all tally fields
and copies the arbitrary parsed bits from the physical reference blocks. -/
theorem headerSeed_boot {d : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L} {f : BroadcastFrame}
    {A : AdviceLayout} {ref : ReferencePacket w d} {state : Bank w} {mem : Memory w}
    (old : Fin 81 → Word w) (D : Directory.Layout) (origin edges cells fresh profile gates outputs geomWidth off ell : ℕ)
    (rawAt : raw=f.dst+1+reserve+Cube.DeclarationBits.length axes groups cap)
    (literal : ref.extension = signedProfileExtension l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell)
    (boot : BootHeaderState F f A ref pub p.bits state mem)
    (dimFit : l.dim<2^w) (localFit : l.after.localBase<2^w) (rawFit : raw<2^w)
    (teamsFit : l.cube.teams<2^w) (member : team<l.cube.teams) (widthFit : width ≤ w) (wpos : 0<w) :
    HeaderSeed l p pub raw team mem := by
  let previous := fun k => (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  have atField (i : Fin 81) (h : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95])
      (fit : l.reportFields raw team width previous (31+i.val)<2^w) :
      (mem ((pub 0).val+(31+i.val))).val=l.reportFields raw team width previous (31+i.val) := by
    rw [←Nat.add_assoc,boot.extension,literal]
    exact signedProfileExtension_report l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell i h fit
  have machine : (mem ((pub 0).val+101)).val=w := by
    change (mem ((pub 0).val+31+(70 : Fin 81).val)).val=w
    rw [boot.extension,literal,signedProfileExtension_geometry]
    exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have addr : l.after.descriptors < 2^w := by
    apply lt_of_le_of_lt _ localFit
    unfold DiagonalTallyAllocation.AfterTasks.localBase DiagonalTallyAllocation.AfterTasks.fresh
    omega
  refine ⟨⟨⟨atField 2 (by decide) dimFit,atField 3 (by decide) localFit⟩,
    ⟨atField 5 (by decide) rawFit,atField 7 (by decide) teamsFit,atField 8 (by decide) (member.trans teamsFit),
      atField 9 (by decide) (widthFit.trans_lt Nat.lt_two_pow_self)⟩,⟨atField 13 (by decide) addr,machine⟩⟩,?_,?_⟩
  · exact atField 64 (by decide) ((Nat.le_add_right l.p.parameters l.p.report.gadgets).trans_lt dimFit)
  · exact rawAt ▸ (p.copied wpos boot.header).2.2

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedTaskSource.lean
section

/-! # Persistent report operands through the actual signed-task allocation and calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyMaterialize
open CellPacket.Supplement.Batch TypedTaskBuilder

/-- The actual zero and one literal addresses are the first two words after the last
host bank. Both precede every pre-task header, counter and supplement. -/
theorem Layout.literal_bounds (a : Layout) :
    a.cube.cellBank+a.cube.cells*a.cube.cellStride=a.cube.stop ∧ a.cube.stop+1<a.before.start := by
  refine ⟨rfl,?_⟩
  apply lt_of_lt_of_le _ a.constants_le_before
  simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
  omega

/-- The three-word global calls and seven-word compact tasks begin above the merged
counters. The last burst window ends exactly at the post-task partition. -/
theorem Layout.task_bounds (a : Layout) (team frame offsets control : ℕ) :
    let task := a.tasks team frame offsets control
    a.before.merged ≤ task.calls ∧ a.before.merged ≤ task.tasks ∧
      task.bursts+task.burstStride*task.cells=a.after.start ∧ task.frame=frame := by
  have e : a.before.merged ≤ a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  exact ⟨e,e.trans (Nat.le_add_right ..),rfl,rfl⟩

/-- The native producer's exclusive descriptor endpoint is the actual sorted stop
marker. Its four reserved triples start exactly twelve words earlier, and the
merged-count output is indexed by the same global cell as the true task row. -/
theorem produced_addresses {Site : Type} {w : ℕ} (rows : CellControlRows.Layout)
    (mem : ℕ → ℕ) (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room mem w) {i : ℕ} (hi : i < rows.before mem rows.cells)
    (span : ∀ c < rows.cells, mem (rows.sorted+rows.padded+(rows.stops+c))-mem (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3)) :
    let c := globalCell rows.toLayout mem i
    let o := produced rows mem p geom extra i
    o.layout.merged=rows.merged+c ∧ o.layout.tail+12=rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c)) ∧
      o.layout.tail+12 < rows.sorted+rows.padded ∧ rows.sorted ≤ o.layout.tail := by
  intro c o
  have cn : c < rows.cells := (global_spec rows.toLayout mem hi).1
  have len := span c cn
  have atLeast : 1 ≤ (p c).parts.length := by simp [CellPacket.Placed.parts,CellSparse.Packet.Source.plan]
  have rank := (room.ranks c cn).2
  change mem (rows.sorted+rows.padded+(rows.stops+c)) < rows.padded at rank
  change rows.merged+c=rows.merged+c ∧
    rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12+12=_ ∧
    rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12+12<_ ∧
    rows.sorted ≤ rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12
  omega

/-- The concrete producer's merged-count word and all twelve patched descriptor
words are outside the persistent cell operands. Frame 14 and 15 also survive both
prepasses, so the subsequent signed call run uses its real, bounded global directory. -/
theorem Layout.supplied_after_calls {w : ℕ} {Site : Type} (a : Layout) (team frame offsets control : ℕ)
    (banks : CellBanks.Layout) (rows : CellControlRows.Layout) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (alloc : ReportAllocation a.before a.after banks l cs q) (taskLayout : rows.toLayout=a.tasks team frame offsets control)
    (reportFrame : l.frame=frame) (reportZero : l.zeroAddr=a.cube.stop)
    (bankStart : banks.bankStart=a.cube.cellBank) (bankCount : banks.cells=a.cube.cells)
    (bankStride : banks.stride=a.cube.cellStride) (merged : rows.merged=a.before.merged)
    (sortedLo : rows.frame+16 ≤ rows.sorted) (sortedHi : rows.sorted+rows.padded ≤ banks.bankStart)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (fp : (pub 0).val=rows.frame)
    (m m₁ : Memory w) (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (fields : rows.toLayout.Fields (readings m))
    (published : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3))
    (old : supplied m (cellEnd cs q) q.descriptors (cellOperands cs q)) :
    let owned := produced rows (readings m) p geom extra
    let count := rows.before (readings m) rows.cells
    let patched := written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    rows.toLayout.Arenas (readings m) w (fun i => (owned i).typed) →
      ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf →
        supplied mf (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  intro owned count patched mt ar s es t mf run
  have bounds := a.task_bounds team frame offsets control
  rw [←taskLayout] at bounds
  have frameEq : rows.frame=l.frame := bounds.2.2.2.trans reportFrame.symm
  have cellEq : rows.cells=a.cube.cells := by
    rw [taskLayout]
    rfl
  have below := a.literal_bounds
  have oldLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by
    rw [reportZero,bankStart,bankCount,bankStride,below.1]
  have oldHi : l.zeroAddr<a.before.start := by rw [reportZero]; omega
  have head := alloc.frameBefore
  have bank := alloc.bankBefore
  have lower : a.before.start ≤ a.before.merged := by
    simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  have mergedEnd : a.before.merged+a.before.bound.cells ≤ a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have post := alloc.preBefore
  have bankCells := alloc.bankCells
  have addresses (i : ℕ) (hi : i < count) := produced_addresses rows (readings m) p geom extra room hi span
  have fix (j : ℕ) (hj : j<16) : mt ((pub 0).val+j)=m₁ ((pub 0).val+j) := by
    let z := (pub 0).val+j
    have limit : z<rows.calls := by have h := room.outputs.1; change rows.frame+112 ≤ rows.calls at h; dsimp [z]; omega
    have scr : z<rows.scratch := by have h := ar.calls; change rows.calls+3*rows.cells ≤ rows.scratch at h; omega
    have hp : patched z=m₁ z := preserve m₁ _ (i:=0) (Nat.zero_le count) z (fun k _ hk => by
      obtain ⟨mrg,_,_,tail⟩ := addresses k hk
      change z≠(owned k).layout.merged ∧ (z<(owned k).layout.tail ∨ (owned k).layout.tail+12 ≤ z)
      change (owned k).layout.merged=rows.merged+_ at mrg
      change rows.sorted ≤ (owned k).layout.tail at tail
      rw [merged] at mrg
      dsimp only [z]
      omega)
    have ht : mt z=patched z := TypedBatch.preserve patched _ (i:=0) (Nat.zero_le count) z
      (fun k _ hk => TypedTaskBuilder.below rows.toLayout (readings m) ar hk scr (.inl limit))
    exact ht.trans hp
  have frameAfter : CellDispatch.Frame.ofMemory pub mt=CellDispatch.Frame.ofMemory pub m₁ := by
    simp only [CellDispatch.Frame.ofMemory,show mt (pub 0).val=m₁ (pub 0).val from fix 0 (by decide),
      fix 14 (by decide),fix 15 (by decide)]
  have actual := dispatch_frame rows.toLayout (readings m) pub m₁ fp fields room published
  have fr := room.frame
  have callRoom := room.calls
  refine alloc.supplied_after_calls pub mac m m₁ rows.toLayout owned oldLo oldHi old published ar
    bounds.1 bounds.2.1 bounds.2.2.1.le frameEq ?_ (by rw [fp]; omega) ?_ run
  · intro i hi
    obtain ⟨eqn,_,cap,_⟩ := addresses i hi
    have hc := (global_spec rows.toLayout (readings m) hi).1
    change globalCell rows.toLayout (readings m) i < rows.cells at hc
    change (owned i).layout.merged=rows.merged+globalCell rows.toLayout (readings m) i at eqn
    rw [merged] at eqn
    exact ⟨by omega,by omega,cap.le.trans sortedHi⟩
  · change (CellDispatch.Frame.ofMemory pub mt).base+3*(CellDispatch.Frame.ofMemory pub mt).count ≤ 2^w
    rw [frameAfter,actual]
    exact callRoom.le

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSupplementWords.lean
section

/-! # The delivered host and report bits through the typed producer and descriptor patches -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM CellPacket.Supplement.Batch TypedTaskBuilder

/-- Each raw word of the live host-bank interval, including its already written report
tail, survives both the seven-word task producer and the native supplemental patch loop.
The reserved descriptor positions lie below the host bank and the merged counters,
compact task table and call directory lie above it. -/
theorem supplement_cell_word {w : ℕ} {Site : Type} (rows : CellControlRows.Layout)
    (old next : Memory w) (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List CellSparse.Record) (room : rows.toLayout.Room (readings old) w)
    (image : readings next=rows.toLayout.published (readings old))
    (span : ∀ c < rows.cells, readings old (rows.sorted+rows.padded+(rows.stops+c))-readings old (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (bank stop : ℕ) (lo : rows.sorted+rows.padded ≤ bank ∧ rows.frame+91 ≤ bank)
    (hi : stop ≤ rows.merged ∧ stop ≤ rows.tasks ∧ stop ≤ rows.calls)
    {addr : ℕ} (mem : bank ≤ addr ∧ addr < stop) :
    let owned := produced rows (readings old) placed geom extra
    let count := rows.before (readings old) rows.cells
    written next (fun i => (owned i).cell) count addr = old addr := by
  intro owned count
  apply (preserve next _ (i:=0) (Nat.zero_le count) addr ?_).trans
  · apply Fin.ext
    change readings next addr = readings old addr
    rw [image,task_published_outside]
    change ¬((rows.tasks ≤ addr ∧ addr < _) ∨ (∃ c < rows.cells,addr=rows.calls+3*c) ∨ addr=rows.frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega
  · intro i _ ix
    obtain ⟨merged,_,tail,_⟩ := produced_addresses rows (readings old) placed geom extra room ix span
    change (owned i).layout.merged=rows.merged+_ at merged
    change (owned i).layout.tail+12 < rows.sorted+rows.padded at tail
    change addr ≠ (owned i).layout.merged ∧ (_ ∨ (owned i).layout.tail+12 ≤ addr)
    exact ⟨by omega,Or.inr (by omega)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeBatchArena.lean
section

/-! # Independence of all sparse exterior writes in the genuine task arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open DiagonalTallyAllocation VPVNP.BurstRAM

/-- Actual task and six-word directories, together with the controller's
published fragment arenas and the run-time number of owned cells. -/
noncomputable def batchLayout (a : SignedTaskArena.Layout) (frame control count : ℕ) : Layout :=
  ⟨frame,control,count,(a.tasks 0 0 0 0).tasks,a.before.six,a.fragments.pairs,a.fragments.triples,
    a.fragments.external,a.fragments.stride,a.fragments.counts⟩

/-- Both the true compact six-word and seven-word source headers lie above
all sparse outputs. Each later task begins beyond every earlier task row. -/
private theorem batch_regions (a : SignedTaskArena.Layout) :
    a.fragments.limit ≤ a.before.six ∧ a.before.six+6*a.p.report.cells ≤ (a.tasks 0 0 0 0).tasks := by
  constructor
  · dsimp only [SignedTaskArena.Layout.before,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,
      BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  · change a.before.six+6*a.before.bound.cells ≤ a.before.limit+3*a.cube.cells
    dsimp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]; omega

/-- The previously serialized compact fields, count words and task updates
are disjoint from the complete read footprint of each subsequent owned task. -/
theorem batch_independent (a : SignedTaskArena.Layout) (frame ctl count : ℕ) (owned : ℕ → Owned)
    (bounded : count ≤ a.p.report.cells) (global : ∀ i < count, (owned i).global<a.fragments.cells)
    (tables : ∀ i < count, (owned i).first+(owned i).field.spans.length≤a.fragments.capacity)
    (outputs : ∀ i < count, (owned i).field.bytes.length≤a.fragments.stride)
    (reports : ∀ i < count, (owned i).dense+(owned i).field.width+(owned i).field.tail.length≤a.fragments.start)
    (data : ∀ i < count, ∀ r ∈ (owned i).field.spans, r.source+r.bits.length≤a.fragments.start) :
    let l := batchLayout a frame ctl count
    ∀ i < count, ∀ j < i, ∀ addr, (owned i).Source l i addr → (owned j).Outside l j addr := by
  intro l i hi j hj addr source
  have hjc := hj.trans hi
  have gc := global i hi
  have gj := global j hjc
  have size := outputs j hjc
  have rowBound := Nat.mul_le_mul_left 3 (tables i hi)
  rw [Nat.mul_add] at rowBound
  have limit := batch_regions a
  have actual : (owned j).dest l=a.fragments.external+(owned j).global*a.fragments.stride := rfl
  have dstLow : a.fragments.external≤(owned j).dest l := by rw [actual]; omega
  have dstHigh : (owned j).dest l+(owned j).field.bytes.length≤a.fragments.counts := by
    have h := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt gj)
    rw [Nat.succ_mul] at h
    rw [actual,FragmentArena.Layout.counts]; omega
  have high : a.fragments.counts+(owned j).global < a.fragments.limit := by
    rw [FragmentArena.Layout.limit]; omega
  have early : a.fragments.start≤a.fragments.external := by
    simp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have middle : a.fragments.triples+3*a.fragments.capacity ≤ a.fragments.external := by
    simp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors]; omega
  have pair : a.fragments.pairs+2*a.fragments.cells≤a.fragments.triples := le_rfl
  have later : a.fragments.external≤a.fragments.counts := by rw [FragmentArena.Layout.counts]; omega
  change (_ ∨ _) ∧ addr≠(a.tasks 0 0 0 0).tasks+7*j+2 ∧ addr≠(a.tasks 0 0 0 0).tasks+7*j+3 ∧
    addr≠a.fragments.counts+(owned j).global
  rcases source with keys | triples | report | ⟨r,mem,lower,upper⟩
  · simp only [Owned.addresses,List.mem_cons,List.not_mem_nil,or_false] at keys
    change addr=a.before.six+6*i ∨ addr=a.before.six+6*i+2 ∨ addr=(a.tasks 0 0 0 0).tasks+7*i+2 ∨
      addr=(a.tasks 0 0 0 0).tasks+7*i+3 ∨ addr=a.fragments.pairs+2*(owned i).global ∨
      addr=a.fragments.pairs+2*(owned i).global+1 at keys
    rcases keys with h|h|h|h|h|h <;> omega
  · change _ ∧ addr<a.fragments.triples+3*((owned i).first+(owned i).field.spans.length) at triples
    rw [Nat.mul_add] at triples
    omega
  · have := reports i hi; omega
  · have := data i hi r mem; omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSparseProtection.lean
section

/-! # Physical separation for the sparse serializer's patched task and source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellDispatch


variable (a : SignedTaskArena.Layout) (frame ctl count : ℕ) (owned : ℕ → Owned)
local notation "l" => batchLayout a frame ctl count

private theorem output_windows
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride) (i : ℕ) (hi : i < count) :
    a.fragments.external ≤ (owned i).dest l ∧ (owned i).dest l+(owned i).field.bytes.length ≤ a.fragments.counts ∧
    a.fragments.counts+(owned i).global < a.fragments.limit ∧ a.fragments.limit ≤ (l).tasks := by
  have pos := global i hi
  have size := width i hi
  have last := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt pos)
  rw [Nat.succ_mul] at last
  obtain ⟨low,high⟩ := batch_regions a
  change a.fragments.external ≤ a.fragments.external+(owned i).global*a.fragments.stride ∧ _ ≤ a.fragments.counts ∧ _ < a.fragments.limit ∧ a.fragments.limit ≤ (a.tasks 0 0 0 0).tasks
  change _ ∧ a.fragments.external+(owned i).global*a.fragments.stride+(owned i).field.bytes.length ≤ a.fragments.counts ∧ _ ∧ _
  simp only [FragmentArena.Layout.counts,FragmentArena.Layout.limit] at low ⊢
  omega

/-- Immutable physical input addresses lie below the compact streams, between their
count bank and the typed task table, or beyond all patched task rows. -/
def inputRegion (a : SignedTaskArena.Layout) (count addr : ℕ) : Prop :=
  addr < a.fragments.external ∨
  (a.fragments.limit ≤ addr ∧ addr < (a.tasks 0 0 0 0).tasks) ∨
  (a.tasks 0 0 0 0).tasks+7*count ≤ addr

/-- Every sparse store avoids the complete designated input regions. -/
theorem inputRegion_outside
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    {i addr : ℕ} (hi : i < count) (region : inputRegion a count addr) :
    (owned i).Outside l i addr := by
  obtain ⟨lo,hi',top,tasks⟩ := output_windows a frame ctl count owned global width i hi
  have fc : a.fragments.external ≤ a.fragments.counts := by rw [FragmentArena.Layout.counts]; omega
  have cl : a.fragments.counts < a.fragments.limit := by rw [FragmentArena.Layout.limit]; omega
  change (_ ∨ _) ∧ addr≠(l).tasks+7*i+2 ∧ addr≠(l).tasks+7*i+3 ∧ addr≠a.fragments.counts+(owned i).global
  change addr < a.fragments.external ∨ (a.fragments.limit ≤ addr ∧ addr < (l).tasks) ∨ (l).tasks+7*count ≤ addr at region
  rcases region with lower | middle | upper <;> omega

/-- Distinct owned global ordinals place every compact byte in its own physical stride.
The two patched external words are the only stores in each real seven-word task row. -/
theorem protected_from_arena (original : ℕ → TypedBatch.Task)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (distinct : Function.Injective (fun i : Fin count => (owned i.val).global))
    (sources : ∀ i < count, ∀ addr, TypedSources (original i) addr → inputRegion a count addr) :
    Protected l owned original := by
  have W := output_windows a frame ctl count owned global width
  have cl : a.fragments.counts < a.fragments.limit := by rw [FragmentArena.Layout.limit]; omega
  have separate (i j : ℕ) (hi : i<count) (hj : j<count) (ne : j≠i) :
      (owned i).dest l+(owned i).field.bytes.length ≤ (owned j).dest l ∨
      (owned j).dest l+(owned j).field.bytes.length ≤ (owned i).dest l := by
    have different : (owned j).global ≠ (owned i).global := fun eq =>
      ne (congrArg Fin.val (distinct (show (fun z : Fin count => (owned z.val).global) ⟨j,hj⟩ =
        (fun z : Fin count => (owned z.val).global) ⟨i,hi⟩ from eq)))
    have earlier (x y : ℕ) (hx : x<count) (less : (owned x).global < (owned y).global) :
        (owned x).dest l+(owned x).field.bytes.length ≤ (owned y).dest l := by
      have hxw := width x hx
      have step := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt less)
      rw [Nat.succ_mul] at step
      change a.fragments.external+(owned x).global*a.fragments.stride+(owned x).field.bytes.length ≤ a.fragments.external+(owned y).global*a.fragments.stride
      omega
    rcases lt_or_gt_of_ne different with first | second
    · exact Or.inr (earlier j i hj first)
    · exact Or.inl (earlier i j hi second)
  constructor
  case scalar =>
    intro i hi j hj k hk
    obtain ⟨_,upper,top,tasks⟩ := W j hj
    change (_ ∨ _) ∧ (l).tasks+7*i+k≠(l).tasks+7*j+2 ∧ (l).tasks+7*i+k≠(l).tasks+7*j+3 ∧ (l).tasks+7*i+k≠a.fragments.counts+(owned j).global
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  case bytes =>
    intro i hi k hk j hj ne
    obtain ⟨_,upper,_,tasks⟩ := W i hi
    have disjoint := separate i j hi hj ne
    change (_ ∨ _) ∧ _ ≠ (l).tasks+7*j+2 ∧ _ ≠ (l).tasks+7*j+3 ∧ _ ≠ a.fragments.counts+(owned j).global
    rcases disjoint with less | less <;> omega
  case self =>
    intro i hi k hk
    obtain ⟨_,upper,_,tasks⟩ := W i hi
    change _ ≠ (l).tasks+7*i+2 ∧ _ ≠ (l).tasks+7*i+3 ∧ _ ≠ a.fragments.counts+(owned i).global
    omega
  case counter =>
    intro i hi
    obtain ⟨_,_,top,tasks⟩ := W i hi
    change a.fragments.counts+(owned i).global ≠ (l).tasks+7*i+2 ∧ a.fragments.counts+(owned i).global ≠ (l).tasks+7*i+3
    omega
  case row =>
    intro i hi j hj ne k hk
    obtain ⟨_,upper,top,tasks⟩ := W j hj
    change (_ ∨ _) ∧ (l).tasks+7*i+k≠(l).tasks+7*j+2 ∧ (l).tasks+7*i+k≠(l).tasks+7*j+3 ∧ (l).tasks+7*i+k≠a.fragments.counts+(owned j).global
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;> omega
  case original =>
    intro i hi addr source j hj
    exact inputRegion_outside a frame ctl count owned global width hj (sources i hi addr source)

/-- Both the actual scalar frame and each three-word global call owner are outside all
sparse stores. The owner bank lies between the fragment arena and the seven-word tasks. -/
theorem frame_owners_outside (f : CellDispatch.Frame)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (early : frame+112 ≤ a.fragments.external) (calls : f.base=a.before.limit) (cells : f.count ≤ a.cube.cells) :
    (∀ i < count, ∀ j < 112, (owned i).Outside l i (frame+j)) ∧
    (∀ i < count, ∀ j < f.count, (owned i).Outside l i (f.address j)) := by
  have lower : a.fragments.limit ≤ a.before.limit := by
    rw [a.before.footprint]; change a.before.start ≤ _; omega
  refine ⟨fun i hi j hj => inputRegion_outside a frame ctl count owned global width hi (.inl (by omega)),?_⟩
  intro i hi j hj
  apply inputRegion_outside a frame ctl count owned global width hi
  apply Or.inr ∘ Or.inl
  change a.fragments.limit ≤ j*3+f.base ∧ j*3+f.base < a.before.limit+3*a.cube.cells
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeCellRoster.lean
section

/-! # Physical ownership of the cell dispatch rows through private packet preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM Evaluator TypedTaskBuilder CellPacket.Supplement.Batch

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The team and row count come from the live frame. Each first word of a
three-word call row holds the original placement's owner at that global ordinal. -/
structure OwnerTable (pub : Arg → Word w) (m : Memory w) (f : Frame) (owner : ℕ → ℕ) : Prop where
  /-- All three scalar fields of the native directory. -/
  frame : Frame.ofMemory pub m = f
  /-- Its physically stored owner column. -/
  atRow : ∀ i < f.count, readings m (f.address i) = owner i

variable {m mt : Memory w} {f : Frame} {owner : ℕ → ℕ}

/-- A writer preserving the three scalars and first word of each call row
preserves the entire owner table. -/
theorem OwnerTable.kept (old : OwnerTable pub m f owner)
    (fields : ∀ k ∈ [0,14,15], mt ((pub 0).val+k)=m ((pub 0).val+k))
    (keep : ∀ i < f.count, mt (f.address i)=m (f.address i)) : OwnerTable pub mt f owner := by
  constructor
  · rw [←old.frame]
    simp only [Frame.ofMemory,show mt (pub 0).val=m (pub 0).val from fields 0 (by decide),
      fields 14 (by decide),fields 15 (by decide)]
  · intro i hi
    change (mt (f.address i)).val=_
    rw [keep i hi]; exact old.atRow i hi

/-- The native seven-word task builder emits the true owner column, including
every row assigned to a different team and each cell with no private boxes. -/
theorem ownerTable_published (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ)
    (fp : (pub 0).val=l.frame) (fields : l.Fields src) (room : l.Room src w)
    (image : readings m=l.published src) : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src) := by
  refine ⟨dispatch_frame l src pub m fp fields room image,?_⟩
  intro i hi
  have addr : (Frame.mk l.team l.calls l.cells).address i=l.call i := by
    simp [Frame.address,TypedTaskBuilder.Layout.call,Nat.add_comm,Nat.mul_comm]
  rw [addr,image,l.published_owner src room hi]

/-- Patching the four descriptor triples and merged count of each owned cell
retains the complete global dispatch directory. The native geometry's sorted
markers and the reserved merged-count interval give both write footprints. -/
theorem ownerTable_supplemented {Site : Type} (rows : CellControlRows.Layout) (src : ℕ → ℕ)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (fp : (pub 0).val=rows.frame) (fields : rows.toLayout.Fields src) (room : rows.toLayout.Room src w)
    (image : readings m=rows.toLayout.published src)
    (span : ∀ c < rows.cells, src (rows.sorted+rows.padded+(rows.stops+c))-src (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (low : rows.frame+16 ≤ rows.sorted ∧ rows.frame+16 ≤ rows.merged)
    (high : rows.sorted+rows.padded ≤ rows.calls ∧ rows.merged+rows.cells ≤ rows.calls) :
    let owned := produced rows src placed geom extra
    let count := rows.before src rows.cells
    OwnerTable pub (written m (fun i => (owned i).cell) count)
      ⟨rows.team,rows.calls,rows.cells⟩ (rows.owner src) := by
  intro owned count
  have original := ownerTable_published rows.toLayout src fp fields room image
  apply original.kept
  · intro k hk
    have small : k < 16 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    apply preserve m _ (i:=0) (Nat.zero_le count)
    intro j _ hj
    obtain ⟨merged,_,_,tail⟩ := SignedTaskArena.produced_addresses rows src placed geom extra room hj span
    change (owned j).layout.merged=rows.merged+_ at merged
    change rows.sorted ≤ (owned j).layout.tail at tail
    change _ ≠ (owned j).layout.merged ∧ (_ < (owned j).layout.tail ∨ _)
    rw [fp]; exact ⟨by omega,Or.inl (by omega)⟩
  · intro i _
    apply preserve m _ (i:=0) (Nat.zero_le count)
    intro j _ hj
    have bound := (global_spec rows.toLayout src hj).1
    obtain ⟨merged,_,endTail,_⟩ := SignedTaskArena.produced_addresses rows src placed geom extra room hj span
    change (owned j).layout.merged=rows.merged+_ at merged
    change (owned j).layout.tail+12 < rows.sorted+rows.padded at endTail
    change i*3+rows.calls ≠ (owned j).layout.merged ∧ (_ ∨ (owned j).layout.tail+12 ≤ i*3+rows.calls)
    exact ⟨by omega,Or.inr (by omega)⟩

/-- Every genuine sparse serializer return preserves the real call header and
owner words using its actual three write regions. -/
theorem OwnerTable.sparse (old : OwnerTable pub m f owner) (l : SparseExterior.Layout)
    (owned : ℕ → SparseExterior.Owned) (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (registers : ∀ i < l.count, ∀ k ∈ [0,14,15], (owned i).Outside l i (l.frame+k))
    (owners : ∀ i < l.count, ∀ j < f.count, (owned i).Outside l i (f.address j))
    {s : Bank w} (r : Returns SparseExterior.prepare pub mac s m) :
    OwnerTable pub r.val.2.2 f owner := by
  obtain ⟨es,t,next,run,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s m l owned fp
    loaded frame header initial safe
  have output := (r.property.unique_of_deterministic SparseExterior.ordinary.1 run).2.2
  rw [output]
  have keep (a : ℕ) (clear : ∀ j < l.count, (owned j).Outside l j a) : next a=m a := by
    apply Fin.ext
    change readings next a=readings m a
    rw [effect]
    exact SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) a fun j _ hj => clear j hj
  exact old.kept (fun k hk => keep _ (fp ▸ fun i hi => registers i hi k hk))
    (fun j hj => keep _ fun i hi => owners i hi j hj)

/-- The final real typed serializer leaves exactly the dispatch owner roster
given by the preceding physical writers. -/
theorem OwnerTable.typed {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO} {n : ℕ}
    (old : OwnerTable pub m f owner) (rows : TypedRowsAt gen n pub m)
    {s : Bank w} (r : Returns TypedBatch.entry pub mac s m) : OwnerTable pub r.val.2.2 f owner := by
  obtain ⟨es,t,run,_,_⟩ := TypedBatch.entry_run pub mac s m rows.tasks rows.frame rows.width rows.base rows.len
    rows.space rows.allocated rows.stored rows.taskRoom
  rw [(r.property.unique_of_deterministic (by decide) run).2.2]
  obtain ⟨frame,keep⟩ := rows.control.survives
  rw [old.frame] at keep
  refine ⟨frame.trans old.frame,fun i hi => ?_⟩
  change (TypedBatch.written m rows.tasks rows.count (f.address i)).val=_
  rw [keep i hi]; exact old.atRow i hi

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSparseOriginals.lean
section

/-! # Genuine descriptor and private-body sources remain outside the RLE stores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet

/-- The original task's descriptor prefix, opaque boxes, geometry rows and reported
count words lie in the low source region. The patched merged count and supplemental
records live between the fragment output and the call table. These bounds prove the
entire read-footprint condition of the physical sparse serializer. -/
theorem supplemental_inputRegion {Site : Type} (a : SignedTaskArena.Layout) (count : ℕ)
    (o : Supplement.Batch.Owned Site)
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (tailEnd : o.layout.tail+12 ≤ a.fragments.external)
    (inputs : ∀ c ∈ Supplement.prefixChunks o.placed, c.endSource ≤ a.fragments.external)
    (geometry : o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length ≤ a.fragments.external)
    (merged : a.fragments.limit ≤ o.layout.merged ∧ o.layout.merged+1 ≤ a.before.limit)
    (supplement : a.fragments.limit ≤ o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length ≤ a.before.limit)
    {addr : ℕ} (source : TypedSources o.typed addr) : inputRegion a count addr := by
  have calls : a.before.limit ≤ (a.tasks 0 0 0 0).tasks := Nat.le_add_right _ _
  rcases source with ⟨_,hi⟩ | ⟨c,member,lo,hi⟩
  · change addr < o.placed.descriptorBase+3*(Supplement.prefixChunks o.placed++Supplement.tailChunks o.layout o.placed o.geometry o.extra).length at hi
    rw [CellPacket.descriptors_length] at prefixEnd
    rw [List.length_append,show (Supplement.tailChunks o.layout o.placed o.geometry o.extra).length=4 from rfl,Nat.mul_add] at hi
    exact Or.inl (by omega)
  · change c ∈ Supplement.prefixChunks o.placed++Supplement.tailChunks o.layout o.placed o.geometry o.extra at member
    rcases List.mem_append.mp member with first | last
    · exact Or.inl (hi.trans_le (inputs c first))
    · simp only [Supplement.tailChunks,List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl | rfl | rfl | rfl <;> simp only [Chunk.base,Chunk.endSource,List.length_cons,List.length_nil] at lo hi
      · exact Or.inr (Or.inl ⟨merged.1.trans lo,hi.trans_le (merged.2.trans calls)⟩)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨supplement.1.trans lo,hi.trans_le (supplement.2.trans calls)⟩)
      · exact Or.inl (by omega)

/-- Distinct compact global-cell ordinals and the actual original-site windows imply
every independent typed task pointer, descriptor and data chunk survives publication. -/
theorem protected_supplemented {Site : Type} (a : SignedTaskArena.Layout) (frame ctl count : ℕ)
    (owned : ℕ → Owned) (old : ℕ → Supplement.Batch.Owned Site)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (distinct : Function.Injective (fun i : Fin count => (owned i.val).global))
    (placed : ∀ i < count, let o := old i
      o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail ∧
      o.layout.tail+12 ≤ a.fragments.external ∧
      (∀ c ∈ Supplement.prefixChunks o.placed, c.endSource ≤ a.fragments.external) ∧
      o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length ≤ a.fragments.external ∧
      (a.fragments.limit ≤ o.layout.merged ∧ o.layout.merged+1 ≤ a.before.limit) ∧
      (a.fragments.limit ≤ o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length ≤ a.before.limit)) :
    Protected (batchLayout a frame ctl count) owned (fun i => (old i).typed) := by
  apply protected_from_arena a frame ctl count owned _ global width distinct
  intro i hi addr reads
  obtain ⟨first,last,boxes,geometry,merged,extra⟩ := placed i hi
  exact supplemental_inputRegion a count (old i) first last boxes geometry merged extra reads

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeOwnedCellInputs.lean
section

/-! # Private sparse packet sources at the genuine owned global cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket CellSparse
open BorderVNP.Packing BorderVNP.Packing.Inherited CompactMachine
open private record_unique from OAI.Computability.BorderVNP.CoverDeckChildFrames

/-- Logical private input on a sparse owned row. The supplemental records extend
the original typed directory, and the private routine decodes the physical exterior. -/
def logicalCell {Site : Type} (p : Placed Site) (extra : List Record) (field : Field) : CellInput :=
  ⟨BottomReports.appendRows p.directory extra,p.privateWires,field.values⟩

/-- The exact original packet part (before the exterior delimiter) of a supplemented
task. This uses injectivity of the self-delimiting word encoder on the full payload. -/
theorem supplemented_packet {Site : Type} (p : Placed Site) (extra : List Record)
    (l : Supplement.Layout) (geom : ℕ) :
    (Supplement.task l p geom extra).packet = Packet.bits (BottomReports.appendRows p.directory extra) p.privateWires := by
  have encoded := Supplement.payload_eq l p geom extra
  exact (record_unique _ _ _ _ encoded).1

/-- Recover the real compact ordinal for an owned cell, its call row, complete
spliced directory before the exterior delimiter, and the very field read by its
private routine. The predecessor's roster is the native task builder's output. -/
theorem produced_ordinals {Site : Type} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    (l : CellControlRows.Layout) (src : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List Record) (external : ℕ → Owned)
    (table : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src))
    {i : ℕ} (hi : i < (Frame.ofMemory pub m).count)
    (mine : readings m ((Frame.ofMemory pub m).address i)=(Frame.ofMemory pub m).team) :
    let original := fun j => (Supplement.Batch.produced l src p geom extra j).typed
    let owned := fun j => external (globalCell l.toLayout src j)
    ∃ j < l.before src l.cells, (original j).callRow=(Frame.ofMemory pub m).address i ∧
      (original j).cell.packet=Packet.bits (logicalCell (p i) (extra i) (external i).field).directory (p i).privateWires ∧
      (owned j).field=(external i).field := by
  intro original owned
  rw [table.frame] at hi mine ⊢
  have h : l.owner src i=l.team := (table.atRow i hi).symm.trans mine
  let j := l.before src i
  have eqn := global_at l.toLayout src hi h
  refine ⟨j,l.before_strict src hi h,?_,?_,?_⟩
  · change l.call (globalCell l.toLayout src j) = i*3+l.calls
    rw [eqn]; simp [TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  · change (Supplement.task _ (l.atCell src p (globalCell l.toLayout src j)) _ (extra (globalCell l.toLayout src j))).packet = _
    rw [supplemented_packet,eqn]
    rfl
  · change (external (globalCell l.toLayout src j)).field=_
    rw [eqn]

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeHistoryCell.lean
section

/-! # The complete restored private cell on the physical history and incidence tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open RoutingISA RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports

variable {a C cap d t : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box
variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- The typed original-site source, actual frozen history and binding tapes determine
the complete signed private cell on any report assignment. The reported count and
weighted-use digits come from that report itself. The record suffix is the physical
weighted-source scan's binding rows for the very same original bundles. -/
theorem logical_owned_history (c : Fin C) (places : Fin (C+1) → CellPacket.Placed Orig)
    (shape : TypedBatch.SourceShape places G₀) (fs : Orig → List Factor)
    (originalTables : (places c.castSucc).factors=fs)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (reportLayout : ReportLayout) (report : ReportCell reportLayout) (cursor : LocalReportCursor)
    (privateHeader : args (priv c.castSucc)=CellAddresses.externalBase N cell c.val (fun v => (state v).size))
    (countFieldsAt : (rep c.castSucc).map (List.map args) =
      countFields (FinalCell.countBase N cell state c.val) reportLayout.gadgets reportLayout.countWidth)
    (field : SparseExterior.Field) (supply : List Bool) (restored : field.values=supply++report.bits) :
    logicalCell (places c.castSucc) (bindingRows report.bundles cursor) field =
      FinalCell.withWiring
        (FinalCell.cellInput N cell siteID edgeID portID (fun i => (cells i).val) state c.val
          reportLayout.gadgets reportLayout.countWidth (supply++report.bits))
        (bindingRows report.bundles cursor) := by
  let source := places c.castSucc
  have header : source.privateWires=FinalCell.privateBits N cell state c.val :=
    (shape.privateWires c.castSucc).trans privateHeader
  have reported : (G₀).reports c.castSucc =
      countFields (FinalCell.countBase N cell state c.val) reportLayout.gadgets reportLayout.countWidth := countFieldsAt
  have sorted := placed_directory S L boxes sh lh priv rep args x y cells off box N cell siteID edgeID portID state c
    0 (fun _ => 0) fs 0 0 0 0 0 [] historical final table bitBase boxBase
  have assembled : source.directory = ((G₀).placed c.castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (source.boxes.map (Source.factors source.factors)) source.rows source.reports =
      CellSparse.Directory.mk (((G₀).cellBoxes c.castSucc).map (Source.factors fs)) ((G₀).cellRecords c.castSucc) ((G₀).reports c.castSucc)
    simp only [source,shape.boxes,shape.records,shape.reports,originalTables]
  have physical := assembled.trans sorted
  rw [reported] at physical
  change CellInput.mk (BottomReports.appendRows source.directory _) source.privateWires field.values =
    CellInput.mk (BottomReports.appendRows _ _) _ _
  rw [physical,header,restored]
  rfl

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedScheduledPlacedCall.lean
section

/-! # Resource bounds for the actually placed sparse call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
open private load from OAI.Computability.BorderVNP.TransmissionStartupRate

/-- The native task that restored this augmented logical cell satisfies both
the word bound on the physical burst and the interpreter's time bound
on every sampled digit. -/
theorem scheduled_placed_call {order r M E w Z high T H B j R k : ℕ}
    (scheduled : Diagonal.SparseCellBudgetAt 3076 T (B+10) (j+1) H R k order r)
    (hn : 1 ≤ order) (hr : 1 ≤ r) (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5))
    (hE : E ≤ TeamScales.width order (1/4)) (hw : 0<w) (hwn : w≤order)
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (field : SparseExterior.Field)
    (howner : ∀ v, owner (siteID v)=cell v) (hin : ∀ v, (state v).incoming=incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hord : SparseExterior.Ordered field.width 0 field.spans) (hpos : ∀ span ∈ field.spans, 0 < span.bits.length)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (supplied : field.width = suppliedSize N cell c) (tail : field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum)
    (extent : field.width+field.tail.length ≤ E) (hboxes : ∀ x ∈ bundles,
      count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧ x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3)
    {Origin : Type} (placed : CellPacket.Placed Origin) (extra : List Record)
    (read : SparseExterior.logicalCell placed extra field =
      withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
        (supplements (countBase N cell state c+gadgets*digits) bundles)) :
    let input := SparseExterior.logicalCell placed extra field
    (CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)).length ≤ TeamScales.width order (1/2) ∧
      input.directory.ProfileWidths ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 := by
  intro input
  have bound := scheduled_sparse_cell scheduled hn hr hH hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits hord hpos hscalar hrows htables hfactors
    bundles hsum supplied tail extent hboxes
  have base := directory_profileWidths owner N cell siteID edgeID portID state c
    (DiagonalTallyCellReports.countFields (countBase N cell state c) gadgets digits) (fun v _ => hschema v)
  dsimp only [input]
  rw [read]
  refine ⟨bound.1,?_,bound.2.1⟩
  intro row hr
  rcases List.mem_append.mp hr with rowOld | rowNew
  · exact base row rowOld
  · exact wiring_profile (supplements_wiring _ bundles row rowNew)

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRegisteredOwnerCoordinates.lean
section

/-! # Native greedy owners on the registered planner coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube Cube.Physical

/-- The actual greedy owner remains the owner of the declared packet when
the emitter layout and its receiving cells are reindexed together. -/
theorem Layout.greedyOwner_reindex {T : Type*} [Fintype T] {R : ℕ} {physical planner : Layout}
    (same : physical=planner)
    (label : Fin physical.cube.cells → Cube.Label (physical.cube.n+1) physical.cube.header.d)
    (recv : T → Fin physical.cube.cells) (widths : T → ℕ)
    {owner : (Cube.Packet planner.cube.n planner.cube.header.d planner.cube.header.blocks →
        Cube.Selector planner.cube.n planner.cube.K planner.cube.h) → Fin planner.cube.header.d → Fin (R+1)}
    (auth : HEq owner (greedyOwner (blocks:=physical.cube.header.blocks) (K:=physical.cube.K) (h:=physical.cube.h)
      R physical.cube.b physical.cube.s label recv widths)) :
    owner=greedyOwner (blocks:=planner.cube.header.blocks) (K:=planner.cube.K) (h:=planner.cube.h)
      R planner.cube.b planner.cube.s
      (cast (congrArg (fun t : Layout => Fin t.cube.cells → Cube.Label (t.cube.n+1) t.cube.header.d) same) label)
      (cast (congrArg (fun t : Layout => T → Fin t.cube.cells) same) recv) widths := by
  subst planner
  exact eq_of_heq auth

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
