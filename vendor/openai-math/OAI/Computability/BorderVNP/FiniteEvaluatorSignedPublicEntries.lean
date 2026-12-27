-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskMatrices
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.PackedSewnWireRoute
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/FiniteEvaluatorOwnedProduct.lean
section

/-! # All-team field value at the received routing words

The complete native installer and owned-group histories have weight one.
Reindexing their bounded chronological tuples by the distributed assignment
dictionary leaves the product of the actual continuations. Each continuation
starts at its own reached memory and spends its own remaining ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical
open private owned_native from OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows

variable {n b h K s w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry n b h K s → F) (N : ℕ)

local_atom "lib" => Cells.library F
local_atom "ret" => Cells.terminals F
local_atom "fuel" => CompactMachine.nativeClock N
local_atom "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local_atom "head" => CubeTriple.installGroups table
local_atom "whole" => Code.seq (openCells table) (Code.seq prepareTasks privateReturns)

omit [Field F] in
/-- The constant deck installation and the actual owned-group scan contain
only ordinary native instructions, including the true local assignment guesses. -/
theorem installGroups_nativeOnly : (head).nativeOnly=true := by
  have fixed := (CubeDeck.install table).nativeOnly_of_unsigned (CubeConstants.install_unsigned (CubeDeck.entry table)).1
  exact Bool.and_eq_true_iff.mpr ⟨fixed,owned_native n b h K s⟩

section Codec

variable (codec : Cells.Codec)
local_atom "clib" => Cells.library F codec
local_atom "cret" => Cells.terminals F codec
local_atom "cmac" => TeamSiteEvents.macros (w:=w) clib fuel

section Preparation

variable (prep : Code)
local_atom "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)
local_atom "continuation" => codeFor prep

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum_stage (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock)
    boundedWeight pub clib cret fuel assembled bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock,
        boundedWeight pub clib cret fuel continuation p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock := by
  apply (at_owned_stage pub N bank mem codec prep table ticks burst clock).trans
  apply (reassociate_boundedWeight pub clib cret fuel [CubeDeck.install table] (TeamRows.ownedGroups n b h K s)
    continuation bank mem ticks burst clock).trans
  apply (boundedWeight_seq pub clib head continuation bank mem ticks burst clock cret fuel).trans
  apply Finset.sum_congr rfl
  intro x _
  rw [weight_native pub clib cret fuel x.val.property (installGroups_nativeOnly table),one_mul]

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local_atom "CodecHist" => (fun t => Evaluator.Returns head (pub t) cmac (bank t) (mem t))
local_atom "CodecBounded" => (fun t => Evaluator.BoundedReturns head (pub t) cmac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product_stage (dictionary : I ≃ ((t : Team) → CodecHist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) clib cret fuel assembled (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) clib cret fuel continuation p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock := by
  let (t : Team) := Fintype.ofFinite (CodecBounded t)
  let checked (i : I) (t : Team) : CodecBounded t := ⟨dictionary i t,
    ((dictionary i t).property.nativeOnly_limits (installGroups_nativeOnly table)).mono (time i t) (Nat.zero_le _) choose⟩
  let E : I ≃ ((t : Team) → CodecBounded t) := Equiv.ofBijective checked (by
    constructor
    · intro i j h
      exact dictionary.injective (funext fun t => congrArg Subtype.val (congrFun h t))
    · intro x
      obtain ⟨i,hi⟩ := dictionary.surjective (fun t => (x t).val)
      exact ⟨i,funext fun t => Subtype.ext (congrFun hi t)⟩)
  let value (t : Team) (p : CodecBounded t) := boundedWeight (pub t) clib cret fuel continuation p.val.val.2.1 p.val.val.2.2
    (ticks t-traceCost p.val.val.1) burst clock
  calc
    _ = ∏ t, ∑ p : CodecBounded t, value t p := Finset.prod_congr rfl (fun t _ => group_sum_stage table N codec prep (pub t) (bank t) (mem t) (ticks t) burst clock)
    _ = ∑ z : (t : Team) → CodecBounded t, ∏ t, value t (z t) := Fintype.prod_sum value
    _ = _ := (E.sum_comp (fun z => ∏ t, value t (z t))).symm

end Preparation

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum_for (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock)
    boundedWeight pub clib cret fuel whole bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock,
        boundedWeight pub clib cret fuel code p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock :=
  group_sum_stage table N codec prepareTasks pub bank mem ticks burst clock

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local_atom "CodecHist" => (fun t => Evaluator.Returns head (pub t) cmac (bank t) (mem t))
local_atom "CodecBounded" => (fun t => Evaluator.BoundedReturns head (pub t) cmac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product_for (dictionary : I ≃ ((t : Team) → CodecHist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) clib cret fuel whole (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) clib cret fuel code p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock :=
  routed_product_stage table N codec prepareTasks pub bank mem ticks burst clock dictionary time choose

end Codec

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub mac bank mem ticks burst clock)
    boundedWeight pub lib ret fuel whole bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub mac bank mem ticks burst clock,
        boundedWeight pub lib ret fuel code p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock :=
  group_sum_for table N .dense pub bank mem ticks burst clock

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local_atom "Hist" => (fun t => Evaluator.Returns head (pub t) mac (bank t) (mem t))
local_atom "Bounded" => (fun t => Evaluator.BoundedReturns head (pub t) mac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product (dictionary : I ≃ ((t : Team) → Hist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) lib ret fuel whole (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) lib ret fuel code p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock :=
  routed_product_for table N .dense pub bank mem ticks burst clock dictionary time choose

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedRouteProduct.lean
section

/-! # Native field contraction at a returned physical routing assignment

All teams read the actual common transmission words. Their constant installers
and owned-group scans identify the distributed private payload fiber. Each
remaining field continuation starts in its own verified memory, on the
fragment-inclusive task allocation and the true residual clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)
local_atom "ar" => planArena L R header profile cells cables maxRows stride
local_atom "sa" => signedPlanArena L R header profile cells cables maxRows stride table params
local_atom "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "group" => V.owners R (Sigma.fst (Prod.fst raw))
local_atom "number" => Fin.val ∘ group
local_atom "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local_atom "fresh" => CubeArena.Layout.stop ar
local_atom "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local_atom "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local_atom "single" => CubeArena.Layout.singleBank ar

variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
local_atom "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local_atom "mac" => fun u : Fin (R+1) => TeamHistory.macros (H u)
local_atom "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local_atom "original" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))

variable (length : ℕ) (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local_atom "lib" => Cells.library F
local_atom "ret" => Cells.terminals F
local_atom "fuel" => CompactMachine.nativeClock length
local_atom "actual" => TeamSiteEvents.macros (w:=w) lib fuel
local_atom "whole" => Code.seq (openCells table) (Code.seq prepareTasks privateReturns)

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

section Codec

variable (codec : Cells.Codec)
local_atom "clib" => Cells.library F codec
local_atom "cret" => Cells.terminals F codec
local_atom "cactual" => TeamSiteEvents.macros (w:=w) clib fuel

section Preparation

variable (prep : Code)
local_atom "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)

set_option maxHeartbeats 1800000 in
/-- Codec-specific physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product_stage
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=cactual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) cactual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) clib cret fuel assembled ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) clib cret fuel (OwnedContinuation.codeFor prep) z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) := by
  obtain ⟨E,hE⟩ := V.signed_route_dictionary R raw header profile cells cables maxRows stride table params
    writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields wide word reportCap digits fixed
  let cast (u : Fin (R+1)) : Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) ((mac) u) ((regs) u) ((original) u) ≃
      Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) cactual ((regs) u) ((original) u) :=
    Equiv.subtypeEquivRight fun _ => by change Runs _ (H u).macros _ _ _ _ _ _ ↔ Runs _ cactual _ _ _ _ _ _; rw [model u]
  let live := E.trans (Equiv.piCongrRight cast)
  refine ⟨live,?_,?_⟩
  · intro f
    obtain ⟨hs,prod⟩ := hE f
    exact ⟨fun u => ⟨(hs u).1,(hs u).2.1,(hs u).2.2.1,(hs u).2.2.2.1,(hs u).2.2.2.2.1⟩,prod⟩
  · exact OwnedContinuation.routed_product_stage table length codec prep pub regs original ticks burst clock live
      (fun f u => ((hE f).1 u).2.1.trans (roomTicks u)) choice

end Preparation

set_option maxHeartbeats 1800000 in
/-- Codec-specific physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product_for
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=cactual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) cactual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) clib cret fuel whole ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) clib cret fuel OwnedContinuation.code z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) :=
  V.signed_route_product_stage (codec:=codec) (prep:=prepareTasks) R raw header profile cells cables maxRows stride table params
    length ticks burst clock writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields
    wide word reportCap digits fixed model roomTicks choice

end Codec

set_option maxHeartbeats 1800000 in
/-- Physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=actual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) actual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) lib ret fuel whole ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) lib ret fuel OwnedContinuation.code z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) :=
  V.signed_route_product_for (codec:=.dense) R raw header profile cells cables maxRows stride table params length ticks burst clock
    writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields wide word reportCap digits
    fixed model roomTicks choice

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedRouteReceipt.lean
section

/-! # Physical input to a signed finite-field route and its exact path sum

The common returned delivery, all per-team pointers and program bounds are
recorded at the same decoded raw assignment. The conclusion derives the
distributed private fiber and the residual program weight from that evidence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F}
variable {S : FieldSiteDirectory N T}

/-- A single reached routing branch and the shared, checked operands for its
native cube and private finite-field continuation. -/
structure SignedRouteReceipt (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (codec : Cells.Codec := .dense) where
  /-- Word width of this actual machine. -/
  w : ℕ
  /-- Address of the secondary cube header. -/
  header : ℕ
  /-- Length of the geometry profile before the cube declaration. -/
  profile : ℕ
  /-- Number of receiving cells in the common arena. -/
  cells : ℕ
  /-- Number of public cable slots. -/
  cables : ℕ
  /-- Reserved capacity of the transmission row arrays. -/
  maxRows : ℕ
  /-- Word capacity of each physical receiving-cell bank. -/
  stride : ℕ
  /-- The field deck installed by all participating teams. -/
  table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F
  /-- Report, fragment, geometry and scratch dimensions in the signed task allocation. -/
  params : SignedTaskArena.Parameters
  /-- Number of processors in each team. -/
  r : ℕ
  /-- Number of literal bits following the common validator program at each site. -/
  t : ℕ
  /-- Number of pinned Boolean inputs. -/
  d : ℕ
  /-- Number of exterior bits per processor and partner block. -/
  link : ℕ
  /-- Number of processor slots for interior wires. -/
  inner : ℕ
  /-- Common processor tape length, including padding. -/
  n : ℕ
  /-- Index type of the internal wires on a team. -/
  Edge : Type
  /-- Placement of program, literal, exterior and internal wire slots. -/
  G : Wiring R r t d link inner n Edge
  /-- Values of the pinned input bits. -/
  pin : Fin d → Bool
  /-- Common exterior Boolean wire assignment. -/
  ext : Exterior R r link → Bool
  /-- Layout of the two transmission legs and the shared prefix. -/
  wire : WireLayout (R+1) r link
  /-- The private and live rows decoded by the native demand producer. -/
  dir : Packing.Directory.Layout
  /-- Private-row placement as a cell number and relative word offset. -/
  pp : ℕ → ℕ × ℕ
  /-- Live-row placement as a cell number and relative word offset. -/
  lp : ℕ → ℕ × ℕ
  /-- The team assigned to a receiving cell. -/
  owner : ℕ → Fin (R+1)
  /-- Start of the destination banks of the completed delivery. -/
  origin : ℕ
  /-- Width between consecutive banks of that delivery. -/
  sendStride : ℕ
  /-- The complete native histories and pin layouts at the routing return. -/
  H : Fin (R+1) → TeamHistory w
  /-- Each team's prepared pin layout. -/
  pins : Fin (R+1) → Pins.Layout
  /-- Actual returned histories for the physical routing table. -/
  delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins
  /-- Layout used by the common-row writer. -/
  g : SharedRows.Layout
  /-- Word memories from which the teams wrote their common rows. -/
  src : Fin (R+1) → ℕ → ℕ
  /-- Team whose reference words identify the transmitted symbols. -/
  anchor : Fin (R+1)
  /-- Number of populated transmission records. -/
  count : ℕ
  /-- Each team's pointer to the geometry offset table. -/
  offsets : Fin (R+1) → ℕ
  /-- Each team's pointer to its signed task controls. -/
  control : Fin (R+1) → ℕ
  /-- Input length determining the installed macro interpreter clock. -/
  length : ℕ
  /-- Native instruction budget of each team. -/
  ticks : Fin (R+1) → ℕ
  /-- Maximum number of addressed words in one native call burst. -/
  burst : ℕ
  /-- Maximum number of private Boolean choices at any instruction in a bounded trace. -/
  clock : ℕ
  /-- Source evidence of the two actual native writers and the common transmitted symbols. -/
  writer : SharedWriters delivery g src
  symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies
    (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1) (V.owners R raw.1.1)
  emits : sharedWords (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1)
    (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g (V.owners R raw.1.1)
  /-- Group streams, public directory and scanner words in the actual signed arena. -/
  banks : g.banks=(planArena L R header profile cells cables maxRows stride).pairBase
  spacing : g.stride=(planArena L R header profile cells cables maxRows stride).pairStride
  tab : ∀ u, delivery.table=(planArena L R header profile cells cables maxRows stride).table (readings (H u).pub 0) count
  frame : ∀ u, g.frame=readings (H u).pub 0
  room : ∀ u, (planArena L R header profile cells cables maxRows stride).ReplayRoom w (readings (H u).pub 0)
  scanner : ∀ u, (planArena L R header profile cells cables maxRows stride).ScannerWords (readings (H u).pub 0) u.val
    (chosen L.bitWidth L.supply raw.1.1).val (Fin.val ∘ V.owners R raw.1.1) (readings (H u).pub) (src u)
    (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1).2
  /-- Published lookup pointers and four field-deck words in each reached memory. -/
  pointers : let sa := signedPlanArena L R header profile cells cables maxRows stride table params
    ∀ u, LookupPointers (sa.lookupFrame (V.teamPairs R raw u).length) sa.after.ids (readings (H u).pub 0) (src u)
  fields : let sa := signedPlanArena L R header profile cells cables maxRows stride table params
    let fresh := (planArena L R header profile cells cables maxRows stride).stop
    ∀ u, let f := sa.lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings (H u).pub 0) (CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply) (src u)
  /-- Physical address, actual count and bit-width limits of the lookup. -/
  wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w
  word : (signedPlanArena L R header profile cells cables maxRows stride table params).after.packed ≤ 2^w
  reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices
  digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth
  /-- Every path uses the public packet's fixed field table. -/
  fixed : ∀ p, L.table p=table
  /-- The chosen codec and native clock install the executed team macros. -/
  model : ∀ u, (H u).macros=TeamSiteEvents.macros (w:=w) (Cells.library F codec) (CompactMachine.nativeClock length)
  /-- The whole installation and owned-group prefix fits its team's clock. -/
  roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride
    (fun j => (H j).pub) u ≤ ticks u
  choice : 1 ≤ clock

namespace SignedRouteReceipt

variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec}
variable (a : SignedRouteReceipt V R raw codec)

/-- Cube header and receiving bank layout of the actual routing history. -/
noncomputable abbrev arena := planArena L R a.header a.profile a.cells a.cables a.maxRows a.stride

/-- Complete signed allocation, including the fragment and report regions. -/
noncomputable abbrev signedArena := signedPlanArena L R a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params

/-- Public argument words, by team. -/
abbrev pub (u : Fin (R+1)) := (a.H u).pub

/-- Registers reached on the actual native route, by team. -/
abbrev regs (u : Fin (R+1)) := (a.H u).history.val.2.1

/-- Memory reached on the actual native route, by team. -/
abbrev original (u : Fin (R+1)) := (a.H u).history.val.2.2

/-- The installed macros for this route's true cell decoder and length. -/
noncomputable abbrev macros := TeamSiteEvents.macros (w:=a.w) (Cells.library F codec) (CompactMachine.nativeClock a.length)

/-- Lookup operands indexed by the actual distributed private choice. -/
noncomputable abbrev inputs (f : CubeTriple.Fiber raw.1.2) (u : Fin (R+1)) :=
  V.signedInputs R (V.withPrivate R raw f) u a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params

local_atom "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "group" => V.owners R (Sigma.fst (Prod.fst raw))
local_atom "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local_atom "lib" => Cells.library F codec
local_atom "ret" => Cells.terminals F codec
local_atom "fuel" => CompactMachine.nativeClock a.length

set_option maxHeartbeats 1800000 in
/-- The real installer and owned-group returns form exactly the private fiber.
The product of bounded machine sums uses those same histories, with each
prefix's actual cost subtracted before the private continuation. -/
noncomputable abbrev Product (prep : Code) : Prop :=
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups a.table)
        (a.pub u) a.macros (a.regs u) (a.original u)),
      ((∀ f, let next := V.withPrivate R raw f
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install a.table).slots+
              V.ownedTicks R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.pub u ∧
            CubePacket.Prepared (a.inputs f u) (a.pub u) out.val.2.2 ∧
            CubePacket.Sources (a.inputs f u) (a.signedArena.tasks u.val (readings (a.pub u) 0) (a.offsets u) (a.control u)) ∧
            ∀ x, group (x.row axis).1=u →
              (V.bankData R next a.arena.header.packetBase a.arena.singleBank).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (a.inputs f u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight (a.pub u) lib ret fuel (.seq (openCells a.table) (.seq prep privateReturns)) (a.regs u) (a.original u) (a.ticks u) a.burst a.clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) z.val.2.1 z.val.2.2
            (a.ticks u-traceCost z.val.1) a.burst a.clock)

set_option maxHeartbeats 1800000 in
/-- Split the native installation and group program from an arbitrary actual
private task stage, retaining the precise residual budgets. -/
theorem product_stage (prep : Code) : a.Product prep :=
  V.signed_route_product_stage (prep:=prep) (codec:=codec) R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params
    a.length a.ticks a.burst a.clock a.writer a.symbols a.emits a.count a.offsets a.control
    a.banks a.spacing a.tab a.frame a.room a.scanner a.pointers a.fields a.wide a.word a.reportCap a.digits
    a.fixed a.model a.roomTicks a.choice

/-- The signed product for the finite evaluator's standard task preparation. -/
theorem product : a.Product prepareTasks := a.product_stage prepareTasks

end SignedRouteReceipt

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorRouteScheduleOwners.lean
section

/-! # Advertised group ownership on the finite field network

The native histogram uses the advertised crossing lengths and the actual sparse delivery
columns. At the public cell enumeration the label scan picks the same labels as the mean
packet plan. Consequently the greedy team for each group agrees before the shared payload
has been checked. Vacant rows and deliveries of width zero make no contribution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex

variable {l : Layout} {dir : LabelIndex.Layout} {before : ℕ → ℕ} {ep : Endpoints dir before}
variable {D n : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A]

/-- Each native delivery contributes its exact width to the selected coordinate of
its original receiving cell. This includes zero-width rows with relocated dummy endpoints. -/
theorem directory_incoming_eq (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (size : A → ℕ)
    (number : C ≃ Fin dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount} (place : RowPlacement (networkRows N cell recv size)
      (fromTables dir before ep) number (edgeOrd.sumMap dataOrd)) (cells : l.cells=dir.cells)
    (positive : 0 < l.groups) (axis : Fin (n+1)) (s : Fin l.groups) :
    incomingWidth (directoryLabel cells positive ep n) (directoryRecv cells ep)
        (fun j => (deliveryAt dir before j.val).2) axis s =
      incomingWidth (meanPackedLabel N cell recv size ((List.finRange dir.cells).map number.symm) n l.groups positive)
        recv size axis s := by
  symm
  apply Fintype.sum_of_injective dataOrd dataOrd.injective
  · intro j miss
    have zero := place.unused (.inr j) (by
      rintro ⟨e|a,eq⟩
      · contradiction
      · exact miss ⟨a,Sum.inr.inj eq⟩)
    change (deliveryAt dir before j.val).2=0 at zero
    simp [zero]
  · intro a
    have row := place.live (.inr a)
    change rowEquivalent (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
      (.delivery (number (recv a)) (size a)) at row
    rcases row with eq | ⟨zs,zt⟩
    · obtain ⟨dst,sz⟩ := Traffic.delivery.inj eq
      have key : finCongr cells (directoryRecv cells ep (dataOrd a)) = number (recv a) :=
        Fin.ext (congrArg Fin.val dst)
      simp only [directoryLabel,key,sz,decoded_tableCodes N cell recv size dir before ep number place]
    · change (deliveryAt dir before (dataOrd a).val).2=0 at zs
      change size a=0 at zt
      simp [zs,zt]

end Cube.GroupWeights

namespace FiniteDiagonal.FieldRawLayout

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open RoutingISA RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader
open VPVNP.BurstRAM
open private loads_congr from OAI.Computability.BorderVNP.CubeScatterPaddingLayout

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
local_atom "ar" => planArena L R header profile cells cables maxRows stride

/-- The native schedule on any in-range advertised declaration uses exactly the greedy
teams of the finite field plan. The placement refers to the original public RAM and the
label/interval run is the one returned by the public scheduling prefix. -/
theorem pinned_declared_team (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (reg : Bank w) (mem : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : L.Declaration) {log mid selected}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg mem log mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let ext := jointFields ((ar).extension old) fresh G.length gates outputs width off ell L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let index := readCode (L.dimension+1) rawDecl.1
    let axis := Fin.ofNat (L.dimension+1) index
    let decl : LengthDeclaration L.dimension L.alphabet := (axis,fun p j => readCode ((ar).header.cap+1) (rawDecl.2 p j))
    let dir := LabelIndex.layout frame (readings mem)
    let input := powerHeaderImage ar f.dst (readings selected)
    BootPins pub f ext raw mem → (ar).header=physical → frame+112 ≤ header → f.dst+raw.length ≤ header →
      ∀ positive : 0 < L.alphabet, 0 < L.blocks → 0 < bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply →
      (ar).stop < 2^w → ∀ fit : LabelPrefixFits frame w (readings mem), readings mem (frame+11)=cells →
      declarationInRange rawDecl →
      ∀ (number : L.Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge L.cell ↪ Fin dir.cableCount)
        (dataOrd : V.Operand ↪ Fin dir.deliveryCount),
      RowPlacement (networkRows N L.cell V.recv V.dataWidth) (fromTables dir (readings mem) fit.endpoints)
        number (edgeOrd.sumMap dataOrd) →
      L.label = meanPackedLabel N L.cell V.recv V.dataWidth ((List.finRange dir.cells).map number.symm) L.dimension L.alphabet positive →
      (fun g : Fin L.alphabet => TeamNative.owner R ((weightLayout ar frame index).weight input) g.val) =
        declaredTeam ar decl L.label V.recv V.dataWidth R := by
  intro frame raw physical ext index axis decl dir input boot shape low copied positive blocks bank stop fit count
    valid number edgeOrd dataOrd placement labels
  obtain ⟨_,_,out,first,_,_,_,decoded⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell
    mac reg mem G claims pad rawDecl boot shape low copied positive blocks bank stop fit
  have same := (first.unique_of_deterministic (by decide) run).2.2
  subst out
  obtain ⟨_,endRegs,endMem,_,_,read⟩ := decoded.complete valid
  have alphabetFit : (ar).alphabet < 2^w := by
    have bound : (ar).alphabet ≤ (ar).alphabet^2 := by
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,lim⟩ := (ar).writer_order
    omega
  let wl := weightLayout ar frame axis.val
  have image := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg mem boot run
    fit stop alphabetFit count positive axis rawDecl (.ofWords endRegs endMem) read
  have weights (g : Fin L.alphabet) :
      wl.weight input g.val=declarationWeight L.blocks L.bitWidth L.alternatives L.copies decl L.label V.recv V.dataWidth g.val := by
    rw [image.weight_eq g]
    simp only [declarationWeight,dite_eq_left g.isLt,Fin.eta]
    apply congrArg (fun k => TeamNative.scaledWeight (incidentWidth L.blocks L.alternatives L.copies decl g) k
      (groupRaw (L.blocks*(L.copies*L.bitWidth)) axis g))
    exact (directory_incoming_eq N L.cell V.recv V.dataWidth number placement (l:=wl) count.symm positive axis g).trans
      (congrArg (fun lab => incomingWidth lab V.recv V.dataWidth axis g) labels.symm)
  have ordinal : axis.val=index := Nat.mod_eq_of_lt valid.1
  rw [← ordinal]
  funext g
  apply congrArg firstMinimum
  exact loads_congr R g.val _ _ (fun j hj => weights ⟨j,hj.trans g.isLt⟩)


open RoutingISA.Evaluator RoutingISA.Transmission

variable {dirLayout : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
variable {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin cells} {id : I ↪ ℕ} {sizes : I → ℕ}
local_atom "rows" => Packing.Directory.Layout.directory dirLayout pp lp
local_atom "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base rows

/-- Run the complete native scheduling and descriptor-writing program at the declared
teams of the field network. Out-of-range candidates have no schedule return, even if
some decoded coordinate is represented by a wrapped machine index. -/
theorem field_schedule (placement : SlottedWriter ar dirLayout pp lp pins pub slotted base cell id sizes)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (rawDecl : L.Declaration) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let ext := jointFields ((ar).extension old) fresh G.length gates outputs width off ell L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let index := readCode (L.dimension+1) rawDecl.1
    let axis := Fin.ofNat (L.dimension+1) index
    let decl : LengthDeclaration L.dimension L.alphabet := (axis,fun p j => readCode ((ar).header.cap+1) (rawDecl.2 p j))
    let group := declaredTeam ar decl L.label V.recv V.dataWidth R
    let dir := LabelIndex.layout frame (readings initialRAM)
    let wl := weightLayout ar frame index
    let tl := teamLayout ar R
    let ticks := ((labelPrefixCost frame (readings initialRAM)+publicBootCost ar f.dst)+(minimumCost L.dimension+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks ar frame
    BootPins pub f ext raw initialRAM → (ar).header=physical → frame+112 ≤ header → f.dst+raw.length ≤ header →
      ∀ alphabet : 2 ≤ L.alphabet, 0 < L.blocks → 0 < bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply →
      (ar).stop < 2^w → ∀ fit : LabelPrefixFits frame w (readings initialRAM), readings initialRAM (frame+11)=cells →
      f.teams=R+1 → (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w →
      controls+10 < header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=(ar).cellBank ∧
        readings initialRAM (controls+10)=(ar).cellStride →
      0 < dirLayout.processors → 0 < dirLayout.block → dirLayout.fields ≤ 2 →
      1000000*((ar).stop+3*dirLayout.teams*(dirLayout.processors*dirLayout.literal))+2*(ar).stop < 2^w →
      (rows).length+L.alphabet.choose 2 ≤ maxRows →
      ∀ (number : L.Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge L.cell ↪ Fin dir.cableCount)
        (dataOrd : V.Operand ↪ Fin dir.deliveryCount),
      RowPlacement (networkRows N L.cell V.recv V.dataWidth) (fromTables dir (readings initialRAM) fit.endpoints)
        number (edgeOrd.sumMap dataOrd) →
      L.label = meanPackedLabel N L.cell V.recv V.dataWidth ((List.finRange dir.cells).map number.symm)
        L.dimension L.alphabet (by omega) →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelPrefixCost frame (readings initialRAM) ∧
        (∀ x < (ar).publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage ar f.dst (readings selected)
        let owner := (ar).receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters L.dimension (selectorWidth L.dimension L.alternatives L.copies))) reg initialRAM
          ticks pass (fun z => WriterSources ar frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule ar dirLayout pp lp owner decl group pins pub mac reg initialRAM
          (ticks+writerTicks (rows).length L.alphabet) pass := by
  intro frame raw physical ext index axis decl group dir wl tl ticks boot shape low copied two blocks bank stop
    fit count team budget million scaled control pointers processors block fields rawRoom rowRoom number edgeOrd dataOrd
    traffic labels
  obtain ⟨tr,mid,selected,run,clock,keep,before,full⟩ := placement.raw_schedule f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank stop fit count team rfl
    budget million scaled control pointers processors block fields rawRoom rowRoom
  refine ⟨tr,mid,selected,run,clock,keep,?_⟩
  intro input owner pass
  by_cases valid : declarationInRange rawDecl
  · have same := V.pinned_declared_team R header profile cells cables maxRows stride pub mac f old fresh gates outputs
      width off ell reg initialRAM G claims pad rawDecl run boot shape low copied (by omega) blocks bank stop fit count
      valid number edgeOrd dataOrd traffic labels
    change (fun g : Fin L.alphabet => TeamNative.owner R (wl.weight input) g.val)=group at same
    rw [← same]
    exact ⟨before,full⟩
  · exact ⟨⟨fun h => (valid h.1).elim, fun h => (valid (before.sound h).1.1).elim⟩,
      fun h => (valid h.1).elim, fun h => (valid (full.2 h).1.1).elim⟩

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Diagonal

/-- The plan used by the actual ascending mean scan satisfies the label identity
in the advertised-team schedule at its original, possibly permuted cell numbers. -/
theorem meanPlan_directory_labels {D m d cells : ℕ} {P : Type} {bits : P → ℕ} {F : Type*} [Field F]
    {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] (N : Network D P bits)
    (cell : N.Site → C) (recv : A → C) (size : A → ℕ) (edgeOrd : N.CrossingEdge cell ≃ Fin m)
    (cs : List C) (unique : cs.Nodup) (cover : cs.toFinset=Finset.univ) (cube : FixedCube F)
    (positive : 0<d) {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv size W M (d^(cube.pred+1)))
    (number : C ≃ Fin cells) (ascending : (List.finRange cells).map number.symm=cs) :
    (meanPlan N cell recv size edgeOrd cs unique cover cube positive budget).label =
      meanPackedLabel N cell recv size ((List.finRange cells).map number.symm) cube.pred d positive := by
  rw [ascending]
  rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteRouteNumberedImage.lean
section

/-! # Original finite cell and delivery numbers in the public histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex RoutingISA

variable {l : Layout} {dir : LabelIndex.Layout} {before m : ℕ → ℕ} {ep : Endpoints dir before}
    {D n blocks b K h : ℕ} {P : Type*} {bits : P → ℕ} {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → Fin l.cells) (recv : A → Fin l.cells) (width : A → ℕ)
    (same : l.cells=dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount}
    (placed : RowPlacement (networkRows N cell recv width) (fromTables dir before ep)
      (finCongr same) (edgeOrd.sumMap dataOrd))

private theorem finRange_cast {x y : ℕ} (e : x=y) :
    (List.finRange y).map (finCongr e).symm = List.finRange x := by
  subst y
  exact List.map_id _

include placed in
/-- Reading the emitted fixed-order rows recovers exactly the source operands'
widths at each original numeric cell and its ascending conditional-mean label.
Slots in the native allocated directory which carry zero bits contribute zero. -/
theorem numbered_directory_image (pos : 0<l.groups) (decl : LengthDeclaration n l.groups)
    (native : PhysicalImage l m blocks b K h decl (directoryLabel same pos ep n)
      (directoryRecv same ep) (fun j => (deliveryAt dir before j.val).2)) :
    PhysicalImage l m blocks b K h decl
      (meanPackedLabel N cell recv width (List.finRange l.cells) n l.groups pos) recv width := by
  refine ⟨native.axes,native.axis,native.rows,native.selectors,native.alphabet,native.blockCount,
    native.blockWidth,?_,?_⟩
  · intro c
    have code := decoded_tableCodes N cell recv width dir before ep (finCongr same) placed n l.groups pos c
    rw [finRange_cast same] at code
    exact (native.labels c).trans (congrArg (fun value => (finFunctionFinEquiv value).val) code)
  · intro c
    rw [native.demands c]
    symm
    apply Fintype.sum_of_injective dataOrd dataOrd.injective
    · intro j unused
      have empty := placed.unused (.inr j) (by
        rintro ⟨i|a,eq⟩
        · contradiction
        · exact unused ⟨a,Sum.inr.inj eq⟩)
      change (deliveryAt dir before j.val).2=0 at empty
      simp [empty]
    · intro a
      have correct := placed.live (.inr a)
      change rowEquivalent
        (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
        (.delivery ((finCongr same) (recv a)) (width a)) at correct
      rcases correct with eq | ⟨empty,zero⟩
      · obtain ⟨dest,size⟩ := Traffic.delivery.inj eq
        have index : directoryRecv same ep (dataOrd a) = recv a := Fin.ext (congrArg (fun j : Fin dir.cells => j.val) dest)
        rw [index,size]
      · change (deliveryAt dir before (dataOrd a).val).2=0 at empty
        change width a=0 at zero
        simp only [empty,zero,ite_self]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedDeclarationImage.lean
section

/-! # The fixed signed network's capacity predicate on arbitrary copied declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex
open Cube.MeanChoice LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader Transmission
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ar : CubeArena.Layout) {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {slotted : Memory w} {base : ℕ}
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
    {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ} (N : Network dim P bits)
    (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
local_atom "m₀" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local_atom "dir₀" => LabelIndex.layout (pub 0).val (readings m₀)
local_atom "index" => readCode (ar.n+1) rawDecl.1
local_atom "axis" => Fin.ofNat (ar.n+1) index
local_atom "decl" => (axis,fun (pair : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (rawDecl.2 pair j))
local_atom "wl" => weightLayout ar (pub 0).val (axis).val

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
/-- The first two public scheduling passes on an in-range raw declaration
recover the common history's original cell labels and seven-word deliveries.
This holds for every return, before checking its least coordinate or team loads. -/
theorem pinned_declaration_image (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    PhysicalImage wl (powerHeaderImage ar f.dst (readings z.val.2.2)) ar.header.blocks ar.b ar.K ar.h decl
      (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount := by
  obtain ⟨_,_,last,first,_,_,_,read⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell mac reg
    m₀ G claims pad rawDecl room.boot room.geometry room.frameSpace room.copied hd room.blocks room.bank room.arena room.labels
  obtain rfl : last=z.val.2.2 := (first.unique_of_deterministic (by decide) z.property).2.2
  obtain ⟨_,lastReg,lastMem,_,_,decoded⟩ := read.complete valid
  have fit : ar.alphabet < 2^w := by
    have low : ar.alphabet ≤ ar.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos hd _)
    have stop := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
    omega
  have native := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg m₀ room.boot
    z.property room.labels room.arena fit room.cells hd axis rawDecl (.ofWords lastReg lastMem) decoded
  exact numbered_directory_image (l := wl) («dir» := dir₀) (before := readings m₀)
    (m := powerHeaderImage ar f.dst (readings z.val.2.2)) (ep := room.labels.endpoints) (n := ar.n)
    (blocks := ar.header.blocks) (b := ar.b) (K := ar.K) (h := ar.h)
    (edgeOrd := edgeOrd) (dataOrd := dataOrd) N cell recv amount room.cells.symm placed hd decl native

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- The eligible raw declarations are independent of the team, substituted
pin, and discarded external bits. The selected native state tests exactly
the common candidate predicate at every in-range header. -/
theorem pinned_allowed_iff (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
        (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl ↔
      declaredMinimum rawDecl ∧ capacities (weightLayout ar (pub 0).val index) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings z.val.2.2)) := by
  have img := pinned_declaration_image ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N cell recv amount hd placed valid reg z
  have bound := declarationCapacity_iff (t := teamLayout ar R) (X := X) img
  have ix : (axis).val=index := Nat.mod_eq_of_lt valid.1
  apply and_congr_right
  intro _
  simpa only [ix, weightLayout, teamLayout] using bound.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedBroadcastAdmission.lean
section

/-! # Exact checked input to the global pinned routing equivalence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit Crossing _root_.OAI.Computability.BorderVNP.Cube.GroupWeights Cube.MeanChoice Cube.LabelIndex

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local_atom "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local_atom "mac" => CompactMachine.install gen n baseMac

local_atom "layout₀" => LabelIndex.layout (pub 0).val (readings published)

include P room boot stable positive pinChoices readChoices in
/-- Every simultaneous candidate preparation in particular reaches the complete
lead-team prefix. On its genuine directory that prefix forces both the raw range
and the eligible common declaration, even when its scalar weight later vanishes. -/
theorem prepared_allowed (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v) {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published)
    {d : ℕ} {Names A : Type*} [Fintype A] {bits : Names → ℕ} (N : Network d Names bits)
    (tile : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
    {edgeOrd : N.CrossingEdge tile ↪ Fin (layout₀).cableCount} {dataOrd : A ↪ Fin (layout₀).deliveryCount}
    (placed : RowPlacement (networkRows N tile recv amount) (fromTables layout₀ (readings published) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd)) (hd : 0<ar.header.d) :
    declarationInRange rawDecl ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N tile recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl := by
  obtain ⟨range,least,tr,t,m,run,_,cap⟩ := prepared_raw_guards f boot stable positive pinRun pinChoices profile readChoices
    P old fresh gates outputs width off ell controls G claims pad rawDecl R X room table v prep directory
  have transfer := pinned_allowed_iff ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N tile recv amount hd placed range reg ⟨(tr,t,m),run⟩
  exact ⟨range,transfer.mpr ⟨least,cap⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedHeaderWriterRun.lean
section

/-! # Running the signed writer from the common geometric eligibility test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow
open private loads_congr from OAI.Computability.BorderVNP.CubeScatterPaddingLayout
open scoped Classical

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local_atom "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local_atom "dir" => LabelIndex.layout (pub 0).val (readings ram)
local_atom "ix" => readCode (ar.n+1) word.1
local_atom "axis" => Fin.ofNat (ar.n+1) ix
local_atom "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local_atom "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local_atom "wl" => weightLayout ar (pub 0).val ix
local_atom "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local_atom "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local_atom "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local_atom "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local_atom "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local_atom "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 2200000 in
/-- For each permitted raw declaration, execute the physical unsigned scheduling
prefix on this pin. Every actual receiver and symbol uses the same fixed
geometric weight and least-loaded owner. The resulting signed writer receipt
retains the reference directory, including the original live zero-width slots. -/
theorem geometric_header_writers {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg ram es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase,readings selected j=readings ram j) ∧
      (∀ j : Fin ar.header.d, TeamNative.owner R ((wl).weight (input selected)) j.val = group j) ∧
      (∀ c : Fin ar.cells, ar.receivingOwner (pub 0).val axis R (input selected) c.val = owner c.val) ∧
      ∃ events endReg out, ∃ W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg ram events endReg out,
        ReturnedWriters ar D pp' lp' owner decl group pins W ∧
        traceCost events ≤ ticks+writerTicks (D.directory pp' lp').length ar.header.d := by
  have get (p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram) :=
    pinned_allowed_iff ar f old fresh gates outputs bitWidth off ell controls G claims pad word R X room N cell recv
      size hd placed valid reg p
  obtain ⟨es,z,m,run,paid,low,_,events,endReg,out,W,report,bound⟩ :=
    admitted_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room valid
      allowed.1 (fun {es z m} run => ((get ⟨(es,z,m),run⟩).mp allowed).2)
  let p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram := ⟨(es,z,m),run⟩
  have image := pinned_declaration_image ar f old fresh gates outputs bitWidth off ell controls G claims pad word
    R X room N cell recv size hd placed valid reg p
  have read : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  let W₀ := weightLayout ar (pub 0).val (axis).val
  have groups (j : Fin ar.header.d) : TeamNative.owner R (W₀.weight (input m)) j.val = group j := by
    apply congrArg firstMinimum
    apply loads_congr
    intro i hi
    have h : i<ar.header.d := hi.trans j.isLt
    exact (image.weight_eq ⟨i,h⟩).trans (by simp only [declarationWeight,dite_eq_left h]; rfl)
  have owners (c : Fin ar.cells) : ar.receivingOwner (pub 0).val axis R (input m) c.val = owner c.val := by
    change TeamNative.owner R (W₀.weight (input m)) (W₀.symbol (input m) c.val) = if h : c.val < ar.cells then group (label ⟨c.val,h⟩ axis) else 0
    rw [dite_eq_left c.isLt]
    rw [image.symbol_eq c]
    exact groups _
  have equal := writer.placement.directory_eq ref same writer.destinations
  refine ⟨es,z,m,run,paid,low,?_,owners,events,endReg,out,W,?_,?_⟩
  · simpa only [W₀,read] using groups
  · apply report.congr_tables equal ref writer.destinations
    · intro c hc
      exact owners ⟨c,hc⟩
    · funext j
      simpa only [W₀,read] using groups j
  · simpa only [←equal] using bound

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalPreparedFinish.lean
section

/-! # The actual selected cube and checked cell arrays construct the signed finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena FiniteEvaluator
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
local_atom "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local_atom "params" => sa.p.parameters
local_atom "gadgets" => sa.p.report.gadgets
local_atom "teams" => sa.cube.teams
local_atom "PacketIndex" => Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks
local_atom "Position" => TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

variable (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Cell → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (t : Fin sa.cube.teams) (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin sa.cube.teams) (Fin sa.p.parameters) B → UseRead)
    (cells : ∀ c : Cell,CellRead {v : N.Site // cell v=c} sa.p.report.gadgets)
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)
    (reports : Cell → ReportCell (reportLayout sa.before sa.after (pub 0).val control sa.p.parameters fieldWidth bodyCap sa.cube.stop))

local_atom "ordering" => Orders.withNativeVertices tags words label team a t o
local_atom "tablePosition" => fun (_ : PacketIndex) => id
local_atom "rows" => physicalRow slot tags x tablePosition words label team a
local_atom "cs" => teamReports tags words label team a t ordering reports
local_atom "cursor" => sa.after.reportCursor
local_atom "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local_atom "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local_atom "raw" => rawAddress A reserve axes groups cap

include packets

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- The owned cube scan and cell scanner produce the exact chronological operands
for this physical term. Reading the authentic parsed header then gives the
positive finish receipt on every proposed common subtotal word. -/
theorem preparedFinish {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
    (alloc : ReportAllocation sa.before sa.after banks layout cs cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val mem)
    (selected : CubePacket.WordPrepared X sa.id pub mem)
    (report : supplied mem (cellEnd cs cursor) (cursor).descriptors (cellOperands cs cursor))
    (count : (mem ((pub 0).val+35)).val=(cellOperands cs cursor).length)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count ≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap teams sa.dim width)
    (placed : A.next ≤ sa.cube.header.header) {u v k : ℕ} (endFit : sa.endAddress w u v k<2^w)
    (teamFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ a', let i := (source a').val
      occurrencePair cs a'=(i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
      gadgets (layout).countWidth)
    (digits : ∀ c g j,(reports c).counts g j=(cells c).bank
      ((reports c).privateWires+(reports c).supplied+g.val*(layout).countWidth+j.val))
    (bounded : ∀ c,rows t c<2^w) :
    ∃ receipt : FinishInput t rows width pub mac state mem p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k = mem k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width := by
  obtain ⟨frameFit,rawLow,rawHigh,room,dimFit,localFit,_⟩ := finishSeedRoom sa A headerSize placed endFit
  rw [←frame] at frameFit rawLow
  have fresh : sa.after.fresh<2^w := (Nat.le_add_right sa.after.fresh (2*sa.after.bound.operands)).trans_lt localFit
  have actual (j : Fin (ordering).nVertex) :
      sa.id (((X).visits j).entry D)=(pathPacketID tablePosition a ((ordering).vertices j).val).val := by
    rw [codes]
    exact congrArg Fin.val (nativeVisit_id (d':=sa.cube.scanner (pub 0).val t.val (data).axis.val sa.cube.rowSelectorBits)
      sa.cube.header.packetBase sa.cube.singleBank team a label t rfl id j)
  have equalIDs : (fun j => sa.id (((X).visits j).entry D))=
      (fun j : Fin (ordering).nVertex => (pathPacketID tablePosition a ((ordering).vertices j).val).val) := funext actual
  obtain ⟨es,s,mt,prepare,clock,_,suppliedRows,total,cap,sep,kept⟩ :=
    gadgetOperands sa pub (Fin.val ∘ team) t.val D data alloc bankStart bankCount bankStride rfl rfl
      mac state mem selected report count parsed.seed.words.1 parsed.parameters vertexCap digitsFit frameFit fresh
      (fun i => (codes _).symm ▸ (id (((X).visits i).entry D)).isLt) dimFit.le
  erw [equalIDs] at suppliedRows total cap sep
  let receipt := finishReceipt slot tags x tablePosition words label team a t ordering uses cells packets reports p
    sa.after pub mac state s mem mt es cursor raw (sa.cube.stop+1) prepare parsed.seed kept frameFit rawLow rawHigh room
    teamFit widthFit wpos useBit siteID source align fields digits parsed.subtotal bounded suppliedRows total cap sep
  exact ⟨receipt,rfl,rfl,rfl,kept,clock⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedFinishSizes.lean
section

/-! # The actual owned cube vertices and original power slots charged after the private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Crossing BorderVNP.Cube Physical Padding.Banks Cube.TeamRows TeamRowClock FiniteEvaluator VPVNP.BurstRAM
open Evaluator.ScheduleClock
open scoped Classical BigOperators

variable {w : ℕ} (sa : Layout) (pub : Arg → Word w) (owner : Fin sa.cube.header.d → ℕ) (R : ℕ)
    (u : Fin (R+1)) (demand : ℕ) (data : Data sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b
        sa.cube.h sa.cube.K sa.cube.s) (before after : ℕ → ℕ)
local_atom "groups" => sa.cube.header.d
local_atom "scan" => sa.cube.scanner (Fin.val (pub 0)) u.val data.axis.val sa.cube.rowSelectorBits
local_atom "weights" => LocalRow.weightLayout sa.cube (Fin.val (pub 0)) data.axis.val
local_atom "teams" => LocalRow.teamLayout sa.cube R

/-- Every reference actually emitted for this team's signed cube tally was
visited in the physical group scan. Its local budget uses exactly the groups
assigned by the checked owner memory. -/
theorem gadgetLookup_visited_le {Operand : Type*} [Fintype Operand]
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    {label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d}
    {recv : Operand → Fin sa.cube.cells} {incoming : Operand → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams before after)
    (image : GroupWeights.PhysicalImage weights before sa.cube.header.blocks sa.cube.b sa.cube.K sa.cube.h
      decl label recv incoming) (stored : ∀ i : Fin groups, owner i = after ((teams).owners+i.val))
    (X : ℕ) (positive : 0 < sa.cube.h*sa.cube.b) (alphabet : 0<groups)
    (pass : (TeamBudget.Layout.mk (R+1) X (teams).totals).Passes after) :
    (gadgetLookup sa pub owner u.val demand data).frame.count ≤
      physicalCoefficient sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s * ((groups^(sa.cube.n+1))^2+X) := by
  let cap := groups*groups
  have seen := CubeTriple.prefix_length (l:=scan) data.axis sa.cube.header.blocks owner cap le_rfl
  have full : CubeTriple.visited data.axis sa.cube.header.blocks owner u.val cap =
      CubeVisits.teamList data.axis sa.cube.header.blocks owner u.val := by
    simp only [CubeTriple.visited,CubeVisits.teamList,List.take_of_length_le (show (List.finRange (groups*groups)).length ≤ cap by simp [cap])]
  change (CubeTriple.visited data.axis sa.cube.header.blocks owner u.val cap).length =
    vertexPrefix scan (wordOwner owner) sa.cube.n sa.cube.header.blocks cap at seen
  change (CubeVisits.teamList data.axis sa.cube.header.blocks owner u.val).length ≤ _
  rw [←full,seen]
  have names : vertexPrefix scan (wordOwner owner) sa.cube.n sa.cube.header.blocks cap =
      vertexPrefix scan (fun i => after ((teams).owners+i)) sa.cube.n sa.cube.header.blocks cap := by
    unfold vertexPrefix
    apply Finset.sum_congr rfl
    intro j hj
    let i : Fin (groups*groups) := ⟨j,Finset.mem_range.mp hj⟩
    have word : wordOwner owner (j/groups) = after ((teams).owners+j/groups) := by
      change wordOwner owner i.divNat.val = after ((teams).owners+i.divNat.val)
      simpa only [wordOwner,dite_eq_left i.divNat.isLt,Fin.eta] using stored i.divNat
    exact congrArg (fun v => if v = u.val ∧ j/groups ≠ j%groups then
      strictVertices sa.cube.n groups sa.cube.header.blocks else 0) word
  rw [names]
  exact (vertexPrefix_le_roleTicks scan (fun i => after ((teams).owners+i)) sa.cube.n sa.cube.header.blocks
    sa.cube.b sa.cube.h sa.cube.K sa.cube.s (d:=groups) rfl decl.1).trans
    (checkedTeamTicks_le_sq scheduled image u scan rfl rfl X sa.cube.s positive alphabet pass)

end RoutingISA.SignedTaskArena

namespace DiagonalTallyCellReports

open Diagonal.CellEntries
open scoped BigOperators

/-- Each unary operand occupies one cell, bundle and marked copy ordinal. -/
theorem teamWeighted_eq_card {l : ReportLayout} (cs : List (ReportCell l)) :
    teamWeighted cs = Fintype.card (UseOccurrence cs) := by
  rw [occurrence_card]
  simp only [←List.sum_ofFn]
  have inner (c : ReportCell l) :
      (List.ofFn (fun j : Fin c.bundles.length => c.bundles[j].useCount)).sum = weightedCopies c.bundles :=
    congrArg List.sum (List.ofFn_getElem_eq_map c.bundles ReportBundle.useCount)
  simp_rw [inner]
  exact (congrArg List.sum (List.ofFn_getElem_eq_map cs (fun c => weightedCopies c.bundles))).symm

/-- The expanded count of unary operands at an owning team fits the global
original slot roster, even when some unchecked shared report bits are zero. -/
theorem teamWeighted_le_powerSlots {l : ReportLayout} {Team Param : Type} [Fintype Team] [Fintype Param]
    {B : ℕ} (cs : List (ReportCell l)) (toSlot : UseOccurrence cs ↪ PowerSlot Team Param B) :
    teamWeighted cs ≤ Fintype.card (PowerSlot Team Param B) := by
  rw [teamWeighted_eq_card]
  exact Fintype.card_le_of_injective _ toSlot.injective

/-- Embed the work positions of a local returning report into its actual
reserved capacity, using the complete physical owned-cell permutation. This
counts arbitrary locally received words before any cross-team acceptance. -/
noncomputable def ReportAllocation.ownedUseSlots {l : ReportLayout} {p : DiagonalTallyAllocation.BeforeTasks}
    {a : DiagonalTallyAllocation.AfterTasks} {banks : BorderVNP.RoutingISA.CellBanks.Layout}
    {q : ReportCursor} {cs : List (ReportCell l)} (space : ReportAllocation p a banks l cs q)
    {C R H B : ℕ} (owner : Fin C → ℕ) (u : ℕ) (reports : Fin C → ReportCell l)
    (order : Fin cs.length ≃ {c : Fin C // owner c=u})
    (grouped : ∀ j, cs[j].bundles=(reports (order j).val).bundles) (reserved : a.bound.uses ≤ R*(H*B)) :
    ((c : {c : Fin C // owner c=u}) × UsePositions (reports c.val).bundles) ↪
      PowerSlot (Fin R) (Fin H) B := by
  classical
  let slots := PowerSlot (Fin R) (Fin H) B
  let retained : UseOccurrence cs ≃ ((c : {c : Fin C // owner c=u}) × UsePositions (reports c.val).bundles) :=
    (Equiv.sigmaCongrRight fun i => Equiv.cast (congrArg UsePositions (grouped i))).trans
      (Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // owner c=u} => UsePositions (reports c.val).bundles) order)
  have fits : Fintype.card (UseOccurrence cs) ≤ Fintype.card slots := by
    rw [←teamWeighted_eq_card]
    simpa only [slots,PowerSlot,Fintype.card_prod,Fintype.card_fin] using space.uses.trans reserved
  exact retained.symm.toEmbedding.trans ((Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb fits |>.trans (Fintype.equivFin slots).symm.toEmbedding))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedPublicEntries.lean
section

/-! # The scalar deck read by each team of a checked public word

On the true fragment-inclusive arena the local cube lookup returns one field
entry for each vertex that the reconstructed selectors assign to this team.
These are the same factors as the checked public word uses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Scatter.Assignment
open FiniteEvaluator CubeVisits RoutingISA VPVNP.BurstRAM
open scoped Classical BigOperators

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
local_atom "ar" => planArena L R header profile cells cables maxRows stride
local_atom "sa" => signedPlanArena L R header profile cells cables maxRows stride entry params
local_atom "base" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local_atom "Y" => V.signedInputs R raw u header profile cells cables maxRows stride entry params

/-- The published scalar-return slots agree term by term with the cube table
of the recovered packet word, including for zero entries. -/
theorem signed_public_entries (fixed : ∀ p, L.table p=entry) :
    (∏ i, (Y).scalar i) = ∏ j : Fin (V.teamPairs R raw u).length,
      selected entry (FieldSiteDirectory.cubeInputs L (V.owners R) raw.1) ((V.teamPairs R raw u).get j) := by
  let frame := (sa).lookupFrame (V.teamPairs R raw u).length
  refine (V.cubeInputs_product R raw u base frame rfl entry (ar).stop (sa).after.ids fixed).trans ?_
  apply Finset.prod_congr rfl
  intro j _
  unfold teamEntry
  rw [fixed]
  rfl

/-- On a passing branch, the physically indexed cube scalar factor and
the owned host-cell factors are precisely the checked public team value. -/
theorem ownedPublicValue_signed (fixed : ∀ p, L.table p=entry) (bank : Ports bits)
    (z : V.Public R) (decoded : V.readPublic R z=raw.1) :
    V.ownedPublicValue R entry bank z u =
      (∏ c : {c : L.Cell // V.cellOwner R z c=u},
        ∑ g, S.rawCell L V.siteID (V.owners R) bank raw.1 c.val g) * ∏ i, (Y).scalar i := by
  let host (q : Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    ∏ c : {c : L.Cell // V.cellOwner R z c=u}, ∑ g, S.rawCell L V.siteID (V.owners R) bank q c.val g
  let vertex (q : Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    let visits := teamList (chosen L.bitWidth L.supply q.1) L.blocks (V.owners R q.1) u
    ∏ j : Fin visits.length, selected entry (FieldSiteDirectory.cubeInputs L (V.owners R) q) (visits.get j)
  refine (congrArg (fun q => host q*vertex q) decoded).trans ?_
  exact congrArg (host raw.1 * ·) (V.signed_public_entries R raw u header profile cells cables maxRows stride entry params fixed).symm

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end
