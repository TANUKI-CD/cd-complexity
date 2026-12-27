-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRowFold
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.PackedGridSelectedNames
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockRawGroup.lean
section

/-! # The native owned-group clock on one processor's actual receiving intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter Padding.Banks
open TeamRows TeamRowSources TeamRowClock RoutingISA.CubeArena RoutingISA.OwnedStages VPVNP.BurstRAM
open private diagonalRoleReturn from OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows

variable {a : CubeArena.Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

set_option maxHeartbeats 1600000

/-- Measure the callback selected by the genuine quotient and remainder,
including its stores and the three cursor values required by the row induction. -/
theorem rawVisit_measured (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original) (q : Fin (a.header.d*a.header.d)) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let src := source l a.powerBase a.n
    wordOwner owner (q.val/l.d) = team → (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q.val →
    TeamRowPrepare.ReadyRow l (readings m) q.val (.ofWords r m) →
    Runs pub mac (if q.val/l.d = q.val%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1 q.val ∧
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+(if q.val/l.d = q.val%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) ∧
      readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
  intro l src owned same cursor prep run
  let v := pairAt a.header.d q
  have keyAt : key v = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have digits := key_digits v
  rw [keyAt] at digits
  change wordOwner owner (q.val/a.header.d) = team at owned
  have owns : owner v.1 = team := by simpa only [digits.1,wordOwner,dite_eq_left v.1.isLt] using owned
  have equal : q.val/l.d = q.val%l.d ↔ v.1 = v.2 := by
    change q.val/a.header.d = q.val%a.header.d ↔ _
    rw [digits.1,digits.2]
    exact ⟨Fin.ext,congrArg Fin.val⟩
  rw [physicalCostAt_pair l a.header.blocks a.b a.h a.K a.s decl.1 q]
  change traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 v.1 v.2 ∧ _
  have strict (p : Symbols a.header.d) (high : Bool) (order : oriented p high = v) (different : v.1 ≠ v.2) :
      traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 v.1 v.2 ∧
        (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
        readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
    have ho := order.symm ▸ owns
    have k : key (oriented p high) = q.val := (congrArg key order).trans keyAt
    have path := (ite_eq_right (different ∘ equal.mp)) ▸ run
    obtain ⟨cost,keep,endAt,next,limit⟩ := rawStrictRole_measured P views p high ho same (k.symm ▸ cursor) (k.symm ▸ prep) path
    rw [order] at cost
    exact ⟨cost,keep,endAt,next.trans k,limit⟩
  rcases lt_trichotomy v.1 v.2 with lo | eq | hi
  · rw [ite_eq_right (lo.ne ∘ equal.mp)]
    exact strict ⟨v,lo⟩ false rfl lo.ne
  · simp only [ite_eq_left (equal.mpr eq),Nat.add_zero]
    have k : key (v.1,v.1) = q.val := by rw [eq,show (v.2,v.2) = v from Prod.ext eq.symm rfl]; exact keyAt
    have path := (ite_eq_left (equal.mpr eq)) ▸ run
    have cost := rawDiagonalRole_cost P v.1 same (k.symm ▸ prep) path
    obtain ⟨keep,endAt,next,limit⟩ := diagonalRoleReturn P v.1 same (k.symm ▸ prep) path
    exact ⟨by rwa [← eq],keep,endAt,next.trans k,limit⟩
  · rw [ite_eq_right (hi.ne' ∘ equal.mp)]
    exact strict ⟨v.swap,hi⟩ true rfl hi.ne'

/-- Every returning native traversal at this team fits its schedule's allowance,
even when other teams' packet selectors, row claims, or histories are invalid. -/
theorem rawOwnedGroups_traceCost (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r original es t mt) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    traceCost es ≤ 4+(TeamRows.ticks l (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1)+11) := by
  intro l
  let old (m : Memory w) := ∀ x ∈ source l a.powerBase a.n, m x = original x
  let I (q : ℕ) (v : Word w) (m : Memory w) :=
    old m ∧ v.val = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
  have inv (m : Memory w) (same : old m) :=
    source_inventory (l := l) P.fields P.directory P.owners same
  have visit (q : ℕ) (hq : q < l.d*l.d)
      (owned : wordOwner owner (q/l.d) = l.teamID) (u : Bank w) (mu : Memory w) (same : old mu)
      (cursor : readings u 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q)
      (prep : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) (ys v mv)
      (path : Runs pub mac (if q/l.d=q%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) u mu ys v mv) :=
    rawVisit_measured P views ⟨q,hq⟩ owned same cursor prep path
  obtain ⟨H,zero,_⟩ := ownedGroups_return_induction a.n a.header.blocks a.b a.h a.K a.s l (wordOwner owner)
    (fun _ => old) a.vertexBase P.fits P.seed.frame (fun _ _ => rfl) (fun _ => inv) (fun _ _ _ _ same => same)
    (fun q hq owned u mu same cursor prep ys v mv path => by
      obtain ⟨_,keep,ret⟩ := visit q hq owned u mu same cursor prep ys v mv path
      exact ⟨fun x hx => (keep x hx).trans (same x hx),ret⟩) run
  apply ownedHistory_traceCost (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1) H I
  · exact ⟨fun _ _ => rfl,by simpa only [vertexPrefix,Finset.range_zero,Finset.sum_empty,Nat.mul_zero,Nat.add_zero,readings] using zero⟩
  · intro j _ k mem h miss
    exact ⟨h.1,by simpa only [vertexPrefix,Finset.sum_range_succ,miss,false_and,ite_false,Nat.add_zero] using h.2⟩
  · intro j hj k mem h
    exact (inv mem h.1).2.2 _ (pairAt l.d ⟨j,hj⟩).1.isLt
  · intro j hj u mu ys v mv h owned prep path
    obtain ⟨cost,keep,out,_⟩ := visit j hj owned u mu h.1 h.2 prep ys v mv path
    refine ⟨cost,fun x hx => (keep x hx).trans (h.1 x hx),?_⟩
    change readings v 7 = _
    have cur : readings u 7 = _ := h.2
    change readings v 7 = readings u 7+(if j/l.d=j%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) at out
    rw [out,cur]
    by_cases eqn : j/l.d=j%l.d <;> simp [vertexPrefix,Finset.sum_range_succ,owned,eqn,Nat.mul_add,Nat.add_assoc]

/-- Raw words on the incident sides and an installed finite arena suffice for
the measured physical row clock. The lengths are needed only at owned sides. -/
theorem rawOwnedGroups_of_words (a : CubeArena.Layout) (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (copies : 1 ≤ a.K) (owner : Fin a.header.d → ℕ) (room : a.ReplayRoom w frame)
    (words : a.ScannerWords frame team decl.1.val owner (readings pub) (readings original) decl.2)
    (views : LocalReceived a frame team decl owner original)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r original es t mt) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    traceCost es ≤ 4+(TeamRows.ticks l (wordOwner owner) (physicalCostAt l a.header.blocks a.b a.h a.K a.s decl.1)+11) :=
  rawOwnedGroups_traceCost (a.rawInputs_of_words frame team decl copies owner pub original
    room.axes room.alphabet room.payload room.positive room.primary room.stopFit room.fixedFit room.capFit words) views run

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockControls.lean
section

/-! # The owned and control prefix at one returning processor

The scheduling guard bounds the incidence and declared tails actually seen
by this team. Its native owned rows are charged using the received bits, and
the subsequent padding, cable scatter, bundle and control passes begin at
the same returned memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube Physical TeamRowClock TeamRowSources Finset VPVNP.BurstRAM
open BorderVNP.FiniteEvaluator.OpenSuffix
open private returning_test_cost from OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles

/-- The owned loop consults the owner word only at a valid symbol ordinal. -/
theorem ownerTicks_congr (l : TeamRowPrepare.Layout) (owner other cost : ℕ → ℕ)
    (agree : ∀ u : Fin l.d, owner u.val=other u.val) : TeamRows.ticks l owner cost=TeamRows.ticks l other cost := by
  unfold TeamRows.ticks
  congr 2
  apply sum_congr rfl
  intro j hj
  let q : Fin (l.d*l.d) := ⟨j,mem_range.mp hj⟩
  have eq := agree q.divNat
  change owner (j/l.d)=other (j/l.d) at eq
  rw [eq]

variable {w r X width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a : CubeArena.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration a.n a.header.d} {team : Fin (r+1)}
    {A : Type*} [Fintype A] {label : Fin a.cells → Label (a.n+1) a.header.d} {recv : A → Fin a.cells} {incoming : A → ℕ}
    {initial middle final : Memory w} {s u t : Bank w} {es fs : List (TeamRAM.Event w)}

set_option quotPrecheck false

local_atom "head" => (pub 0).val
local_atom "weights" => LocalRow.weightLayout a head D.1.val
local_atom "teams" => LocalRow.teamLayout a r
local_atom "owner" => (fun z : Fin a.header.d => assigned (a.ownerBase+z.val))
local_atom "host" => HostScatter.Layout.fromFrame head (readings middle)
local_atom "pad" => Padding.Layout.fromFrame head (readings middle)

/-- The two real returning fragments fit the local cube window, plus the
public six-word bundle and owned-control arrays. The source premises concern
only this processor's incoming intervals and the public schedule. -/
theorem ownedControls_charge (copies : 1 ≤ a.K) (room : a.ReplayRoom w head)
    (words : a.ScannerWords head team.val D.1.val owner (readings pub) (readings initial) D.2)
    (views : LocalReceived a head team.val D owner initial)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (positive : 0 < a.h*a.b) (alphabet : 0 < a.header.d)
    (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned) (used : ℕ → ℕ)
    (tail : Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) team.val pad (readings middle) used
      a.header.blocks a.b a.h a.K a.s)
    (site : (host).team=team.val) (cables : (host).ScheduledCables (readings middle) (a.header.blocks*(a.h*a.b)) D.1 owner)
    (H : Inputs) (ready : Ready H head (readings middle) w)
    (groups : Runs pub mac (TeamRows.ownedGroups a.n a.b a.h a.K a.s) s initial es u middle)
    (control : Runs pub mac code u middle fs t final) :
    traceCost es+traceCost fs ≤
      82*(host).count+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1)+
        (Packing.BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1)+
        (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots) ∧
      readings final=H.image head (readings middle) := by
  let l := a.scanner head team.val D.1.val a.rowSelectorBits
  let role := TeamRows.physicalCostAt l a.header.blocks a.b a.h a.K a.s D.1
  have owned := rawOwnedGroups_of_words a head team.val D copies owner room words views groups
  change traceCost es ≤ 4+(TeamRows.ticks l (TeamRows.wordOwner owner) role+11) at owned
  have same := ownerTicks_congr l (TeamRows.wordOwner owner) (fun j => assigned (a.ownerBase+j)) role
    (fun j => by have hj : j.val < a.header.d := j.isLt; simp only [TeamRows.wordOwner,dite_eq_left hj])
  rw [same] at owned
  have native := BorderVNP.FiniteEvaluator.OpenSuffix.run H (pub:=pub) (mac:=mac) (s:=u) ready
  have cap := returning_test_cost native (by decide) control
  have body := cubeTicks_le schedule image team l rfl rfl X a.s width positive alphabet pass pad (readings middle) used tail
    host (readings middle) site cables
  dsimp only at body
  rw [HostScatter.program_ticks] at body
  change 4+(TeamRows.ticks l (fun j => assigned (a.ownerBase+j)) role+11)+(pad).budget (readings middle)+
    (68+82*(host).count+22*(host).incident (readings middle))+_+_ ≤
    82*(host).count+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1) at body
  dsimp only [Inputs.cost] at cap
  exact ⟨by omega,(native.sound control).2⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedInputsPlacement.lean
section

/-! # The true one-copy private placement supplies each allocated scanner site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA Packing.BottomReports Packing.BundleDirectory

/-- The site intervals follow from the actual slot writes of the private placement pass.
The original supplied count and fixed report gap precede the cumulative private string
volume of this cell, including descriptions with identical six-word headers. -/
theorem siteIntervals_of_placement {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l))
    (place : PrivatePlacement.Layout) (before placed : ℕ → ℕ) (img : place.Image before place.entries placed)
    (fit : place.Fits w before) (receive stride : ℕ) {C : ℕ}
    (owner : Fin place.entries → Fin C) (src : Fin place.entries → ReportBundle)
    (owns : ∀ j, place.owner before j.val=(owner j).val)
    (grouped : ∀ c∈cs, c.bundles=(sourceRows owner c.number).map src)
    (physical : ∀ j, (src j).header.siteSlot =
      placed (receive+2*placed (place.raw+2*j.val)+1)+placed (place.raw+2*j.val+1))
    (banks : ∀ c∈cs, c.external=placed (receive+2*c.number+1) ∧ c.supplied=before (place.supplied+c.number))
    (tailGap : ∀ c∈cs, c.tailWidth ≤ place.gap)
    (volume : ∀ c∈cs, c.supplied+place.gap+placed (place.scratch+c.number) ≤ stride) :
    SiteIntervals cs place.desc stride := by
  intro c hc b hb
  rw [grouped c hc,List.mem_map] at hb
  obtain ⟨j,hj,rfl⟩ := hb
  have realOwner := (owns j).trans (mem_sourceRows.mp hj)
  have hn : c.number < place.cells := realOwner ▸ fit.owners j.val j.isLt
  have addr := physical j
  rw [img.owner_eq fit j.isLt,img.slots _ j.isLt,realOwner] at addr
  obtain ⟨bank,supplied⟩ := banks c hc
  rw [←bank,←supplied] at addr
  let cnt := fun i => PrivatePlacement.prefixCounts (place.owner before) place.desc i c.number
  have mono : Monotone cnt := monotone_nat_of_le_succ fun i => by
    simp [cnt,PrivatePlacement.prefixCounts,Finset.sum_range_succ]
  have succ : cnt (j.val+1)=cnt j.val+place.desc := by simp [cnt,PrivatePlacement.prefixCounts,Finset.sum_range_succ,realOwner]
  have bound := mono j.isLt
  rw [succ] at bound
  have total := img.counters c.number hn
  change placed (place.scratch+c.number)=cnt place.entries at total
  change (src j).header.siteSlot=c.external+(c.supplied+place.gap+cnt j.val) at addr
  have gap := tailGap c hc
  have endAddr := volume c hc
  omega

/-- A physical bottom bundle, including the padded grid's reportBundle, has the
native private-row arithmetic bounds from its actual original marked sources and
reserved one-copy lane capacity. -/
theorem physicalBundle_siteRoom (h : BundleHeader) (body original : List CellSparse.Factor) (bank : ℕ → Bool)
    (l : ReportLayout) (w description : ℕ)
    (bodyRoom : (CellSparse.Packet.Source.boxBody body).length ≤ l.bodyCap)
    (descriptionRoom : l.fieldWidth+l.bodyCap+(TallySidecar.bits l.fieldWidth (positions h.orig original)).length ≤ description)
    (values : TallySidecar.Fits l.fieldWidth (positions h.orig original))
    (capacity : count original ≤ h.cap) (endAddr : h.boxBase+(h.orig+h.cap)<2^w) :
    (physicalBundle h body original bank).SiteRoom l w description := by
  refine ⟨bodyRoom,descriptionRoom,values,?_,?_,?_⟩
  · simpa only [physicalBundle,positions_length] using capacity
  · simp only [physicalBundle,positions_length]
    omega
  · intro i hi
    change i < (positions h.orig original).length at hi
    have hcount : i<count original := (positions_length h.orig original) ▸ hi
    have entry := congrArg (fun xs : List ℕ => xs[i]?) (positions_ranks h.orig original)
    have hg : i < (List.range' h.orig (count original)).length := by simpa using hcount
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hg,Option.map_some,
      Option.some.injEq,List.getElem_range'] at entry
    simp only [ReportBundle.relative,physicalBundle,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,entry]
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedReportPrivateSlotBound.lean
section

/-! # The actual allocated interval of every original signed report descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses Directory Directory.PrivateBank RoutingISA
open private prefix_le from OAI.Computability.BorderVNP.PackedNativeDemandRows
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- An actual original description occupies a subinterval of its receiving
cell's private descriptor store, after both the supplied inputs and report gap. -/
theorem private_description_interval (j : Fin dir.entries) :
    let c := cell (old j)
    let offset := (destination N cell edge port dir old live gap (.inl j)).2
    suppliedSize N cell c+gap ≤ offset ∧ offset+dir.description ≤ suppliedSize N cell c+gap+dir.entries*dir.description := by
  intro c offset
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sizes := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let key := reserveID (C:=C) (suppliedID N cell edge port)
  let byRow (i : ℕ) := if h : i<dir.entries then (cell (old ⟨i,h⟩)).val else 0
  have decode (i : Fin dir.entries) : byRow i.val=(cell (old i)).val := dite_eq_left i.isLt
  have eq : offset=DataSlabs.size sc sizes c+PrivatePlacement.prefixCounts byRow dir.description j.val c.val :=
    base_private sc (cell ∘ old) key sizes dir.description byRow decode j
  have volume : DataSlabs.size sc sizes c=suppliedSize N cell c+gap := by
    rw [show DataSlabs.size sc sizes c=_ from reservedSize (fun x : SuppliedWord N cell => x.1) (supplyWidth N cell) gap c,
      dataSlabs_size]
  have prefixBound := prefix_le byRow dir.description j.val c.val
  have endBound := Nat.mul_le_mul_right dir.description (show j.val+1≤dir.entries from j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at endBound
  omega

end Packing.RoutingOutputs.NativeDemands

namespace DiagonalTallyCellReports.ReportDirectory

open Crossing Packing Packing.CellAddresses Packing.BundleDirectory RoutingISA
open Packing.RoutingOutputs.NativeDemands
open scoped Classical

/-- All compact rows of an actual routed source have disjoint report and
descriptor regions once the report tail and per-cell volume fit the native
arena. The private header address is the one from the typed native demand. -/
theorem source_description_intervals {D C ns np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ns) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap start stride : ℕ) (l : ReportLayout) (src : Fin dir.entries → ReportBundle)
    (state : N.Site → Packing.Inherited.Site) (team : ℕ) (who size : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (slots : ∀ j, (src j).header.siteSlot=start+(cell (old j)).val*stride+
      (destination N cell edge port dir old live gap (.inl j)).2)
    (strideBound : ∀ c : Fin C, suppliedSize N cell c+gap+dir.entries*dir.description ≤ stride) :
    let key := fun v => (cell v).val
    let rows := sourceCells l (cell ∘ old) src team who (fun c => start+c*stride) (fun n => suppliedSize N key n) size digits
    (∀ c∈rows,c.tailWidth≤gap) → SiteIntervals rows dir.description stride := by
  intro key rows tail c hc b hb
  have mem := hc
  change c ∈ ((List.range C).filter _).map _ at mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  change b ∈ (sourceRows (cell ∘ old) i).map src at hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have eq : (cell (old j)).val=i := mem_sourceRows.mp hj
  let home := cell (old j)
  have keyWidth : suppliedSize N key i=suppliedSize N cell home := by
    rw [←eq]
    exact (FiniteEvaluator.Merged.CellKey.bankSizes N cell Fin.valEmbedding home state).2.2
  have within := private_description_interval N cell edge port dir old live gap j
  have reportGap := tail _ hc
  have storage := strideBound home
  change start+i*stride+suppliedSize N key i+_≤(src j).header.siteSlot ∧
    (src j).header.siteSlot+dir.description ≤ start+i*stride+stride
  rw [slots,eq,keyWidth]
  dsimp only [home] at storage ⊢
  omega

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCanonicalFragmentPlacements.lean
section

/-! # Canonical private and live entries at a returned fragment bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing RoutingISA Directory CellAddresses CellAddressCircuit CellAddressPhysical
open Diagonal.ExternalSew

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
local_atom "priv" => privatePair N cell edge port dir old live gap

/-- Once the report's supplied column has been read, every canonical original cell box
starts past it. The stronger displacement includes every bit of its reserved report gap. -/
theorem private_after_returned_supply (out : ℕ → ℕ) (base : ℕ)
    (counts : ∀ c : Fin C, out (base+c.val)=suppliedSize N cell c) (j : Fin dir.entries) :
    out (base+(priv j.val).1)+gap ≤ (priv j.val).2 := by
  have hk := keyPair N cell edge port dir old live gap (.inl j)
  have owner : (priv j.val).1=(cell (old j)).val := congrArg Prod.fst hk
  have slot : (priv j.val).2=(destination N cell edge port dir old live gap (.inl j)).2 := congrArg Prod.snd hk
  rw [owner,counts,slot]
  exact (private_description_interval N cell edge port dir old live gap j).1

end Packing.RoutingOutputs.NativeDemands

namespace Diagonal.ExternalSew

open Crossing Packing Packing.RoutingOutputs Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open private reserve_val from OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords

variable {D C ne np R V g r w link J desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edge : N.Edge ↪ Fin ne) (port : FreeBlock R V ↪ Fin np) (old : Fin J ↪ N.Site) (gap : ℕ)
local_atom "dir" => freeDirectory R r w link V g J desc
local_atom "live" => Function.Embedding.refl (FreeBlock R V)

/-- The canonical signed directory locates every free block by its supplied-port slab
even if its cell has emitted no positive private description. -/
theorem live_pair_slots :
    LivePlacement N cell edge port (NativeDemands.livePair N cell edge port dir old live gap) := by
  intro a
  refine (NativeDemands.keyPair N cell edge port dir old live gap (.inr a)).trans ?_
  apply Prod.ext
  · rfl
  change DataSlabs.base
    (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) id) (cell ∘ old))
    (numbered (reserveID (C:=C) (suppliedID N cell edge port)))
    (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) (fun _ : Fin J => desc))
    (.inl (.inl (suppliedPort N cell a)))=_
  rw [base_supplied,reserve_val,base_supplied]
  exact dataSlabs_base N cell edge port _ (.inr ⟨a,rfl⟩)

/-- The signed live directory uses the actual supplied row and offset of every
free block, as measured by the original returned geometry. -/
theorem canonical_live_placement {ns levels k b rw : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ)
    (site : N.Site ↪ Fin ns) (F : Fields ns ne np C levels k b σ) (x : σ → Bool)
    (net : Represents N cell aux site edge port F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (frame origin : ℕ) (before after : ℕ → ℕ)
    (img : Image F (site ∘ old) (port ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout frame origin ne C J desc gap).Image before J after)
    (room : (privateLayout frame origin ne C J desc gap).Fits rw before) :
    LivePlacement N cell edge port (NativeDemands.livePair N cell edge port dir old live gap) := by
  have keys := NativeDemands.returned_key_placements N cell edge port dir old live gap (fun _ => rfl)
    aux site F x net ids wireFit frame origin before after img run room
  have actual := live_placement_of_image N cell edge port aux site F net ids wireFit old frame origin desc gap before after img run
  exact fun a => (keys (.inr a)).trans (actual a)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometrySignedSourceDestination.lean
section

/-! # The numerical slot of a signed template reference at its native receiving cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses Directory Directory.PrivateBank RoutingISA
open scoped Classical

/-- Every native private destination consists of the supplied prefix, the report gap,
and the earlier original rows in this cell, even for an empty description. -/
theorem private_displacement {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (host : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (old : ℕ → ℕ) (names : ∀ i : Fin dir.entries, old i.val=(cell (host i)).val) (j : Fin dir.entries) :
    (destination N cell edge port dir host live gap (.inl j)).2 =
      suppliedSize N cell (cell (host j))+gap+PrivatePlacement.prefixCounts old dir.description j.val (cell (host j)).val := by
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sizes := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let key := reserveID (C:=C) (suppliedID N cell edge port)
  have placed := base_private sc (cell ∘ host) key sizes dir.description old names j
  have volume : DataSlabs.size sc sizes (cell (host j))=suppliedSize N cell (cell (host j))+gap := by
    rw [show DataSlabs.size sc sizes _=_ from reservedSize (fun x : SuppliedWord N cell => x.1)
      (supplyWidth N cell) gap (cell (host j)),dataSlabs_size]
  exact placed.trans (congrArg (· + _) volume)

end Packing.RoutingOutputs.NativeDemands

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet
open CellSparse.Packet.Source FinalReports SiteWords RoutingISA CellPacket
open Packing.CellAddresses Packing.CellAddressPhysical Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Reading an original reference through the genuine signed template gives the
absolute bank address computed from the named terminal network's native destination.
The address is independent of the saved history bus and scalar-reader payload. -/
theorem template_native_destination {s : Shape} {n C d k w t D a : ℕ} {Z H R B I P : Type}
    [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype P] {bits : P → ℕ}
    (dir : Directory.Layout) (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z)
    (portUsed : Fin n → Bool) (boxes : Fin s.sites → List (Source.Box (Fin dir.entries)))
    (bus : Frame (Z ⊕ H) (FrozenTape.Pins R B t)) (entry : Fin dir.entries → Fin s.sites)
    (arena stride gap g digits : ℕ) (valid : Z) (z : Z → Bool) (saved : H → Bool)
    (T : LiveWords.Template (Spare.Field C g digits (Fin dir.entries)) I (Fin dir.entries) a (C+1))
    (read : Fin a → I → ℕ) (N : Network D P bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin s.sites) (eid : N.Edge ↪ Fin s.edges) (pid : P ↪ Fin n)
    (phys : Represents N cell (fun v => (state v).size) sid eid pid F z)
    (sizes : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (names : ∀ j, entry j=sid (host j)) (fits : arena+C*stride<2^w)
    (extents : ∀ c : Fin C, Nat.le (suppliedSize N cell c+gap+dir.entries*dir.description) stride) (j : Fin dir.entries) :
    let packet := liveFrame F boxes entry arena stride gap dir.description g digits
    let args := (Terminal.feeds (s:=s) F occupied portUsed boxes bus packet valid).arguments (Sum.elim z saved)
    T.arguments args read (.inl (.inr j)) =
      arena+(cell (host j)).val*stride+(RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 := by
  intro packet args
  let c := cell (host j)
  let old := fun i : ℕ => if h : i<dir.entries then (cell (host ⟨i,h⟩)).val else 0
  have owners (i : Fin dir.entries) : old i.val=(cell (host i)).val := dite_eq_left i.isLt
  have displacement := RoutingOutputs.NativeDemands.private_displacement N cell eid pid dir host live gap old owners j
  have interval := RoutingOutputs.NativeDemands.private_description_interval N cell eid pid dir host live gap j
  have offset : (RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 ≤ stride :=
    (Nat.le_add_right ..).trans (interval.2.trans (extents c))
  have endWord := Nat.mul_le_mul_right stride (show c.val+1≤C from c.isLt)
  rw [Nat.succ_mul] at endWord
  have limit : arena+stride*c.val+suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old dir.description j.val c.val<2^w := by
    rw [Nat.mul_comm stride c.val]
    change (RoutingOutputs.NativeDemands.destination N cell eid pid dir host live gap (.inl j)).2 =
      suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old dir.description j.val c.val at displacement
    omega
  have strideBound : stride < 2^w := (Nat.le_mul_of_pos_left stride (Nat.zero_lt_of_lt c.isLt)).trans_lt
    ((Nat.le_add_left ..).trans_lt fits)
  have volume : dir.entries*dir.description<2^w :=
    ((Nat.le_add_left ..).trans (extents c)).trans_lt strideBound
  have len : dir.description≤dir.entries*dir.description := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt j.isLt)
  have mask (u : Fin C) : (∑ i : Fin dir.entries, if cell (host i)=u then dir.description else 0)<2^w := by
    have bound : (∑ i : Fin dir.entries, if cell (host i)=u then dir.description else 0) ≤ dir.entries*dir.description := by
      calc
        _ ≤ ∑ _ : Fin dir.entries, dir.description := Finset.sum_le_sum fun i _ => by split <;> simp
        _ = _ := by simp
    exact bound.trans_lt volume
  have atSlot := pointer_read F boxes entry arena stride gap dir.description g digits N cell state sid eid pid z phys
    sizes host names old owners (len.trans_lt volume) mask j limit
  refine (sourcePointer F occupied portUsed boxes bus entry arena stride gap dir.description g digits valid z saved T read j).trans
    (atSlot.trans ?_)
  rw [displacement]
  simp only [Nat.mul_comm stride (cell (host j)).val,Nat.add_assoc]

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSameReportIntervals.lean
section

/-! # Reindex the physical descriptor, bank and word bounds at the report installer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports
open private from_cells from_bundles from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory

/-- Transfer the actual source's slot intervals and private-word bound to the
builder's inputs, even if a different tape is installed on its proposed rows. -/
theorem SameReportCells.physicalRoom {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {description stride w : ℕ} (intervals : SiteIntervals ds description stride)
    (words : ∀ c∈ds, c.privateWires+c.supplied+c.tailWidth<2^w) :
    SiteIntervals cs description stride ∧ ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let rows : ReportAssignments ds := ⟨cs,clear⟩
  let tape := (reportAssignmentEquiv ds).symm rows
  have eq : cellsOfTape ds tape=cs := congrArg Subtype.val ((reportAssignmentEquiv ds).apply_symm_apply rows)
  rw [←eq]
  constructor
  · intro c hc b hb
    obtain ⟨row,hr,i,rfl⟩ := from_cells _ ds 0 hc
    obtain ⟨original,hm,j,rfl⟩ := from_bundles _ row.bundles _ hb
    have seen := intervals row hr original hm
    rw [ReportCell.withTape_tailWidth]
    exact seen
  · intro c hc
    obtain ⟨row,hr,i,rfl⟩ := from_cells _ ds 0 hc
    rw [ReportCell.withTape_tailWidth]
    exact words row hr

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReportIntervals.lean
section

/-! # Physical descriptor intervals and complete word bounds of the frozen source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local_atom "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

open DiagonalTallyCellReports ReportDirectory
open BorderVNP.Cube.Physical.NativeAssignments
open CellMacro.Generator

/-- The selected task's typed original descriptor interval and the private-word
bound for every one of this team's true report candidates. The available bank
capacity can be supplied in the owner-quantified form of the joint calibration. -/
theorem signedReportIntervals (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    {J : Type} [Fintype J] (ix : J ↪ (net).Site) (boxes : J → Packing.BottomReports.Bundle) (ids : Fin cells → List J)
    (owner : Fin (B).siteRows → ℕ) {privateMax exteriorMax z high boundTable boundRows digits w : ℕ}
    (bound : ReceivedBounds (received v) net (B).cell (B).siteID owner (B).programs ix boxes ids
       privateMax exteriorMax z high boundTable boundRows digits)
    (hr : 1≤r) (hm : privateMax ≤ TeamScales.width (k+1) (1/5)) (he : exteriorMax ≤ TeamScales.width (k+1) (1/4))
    (word : 60*logWidth r (k+1) ≤ w) (reportGap : parameters.privateGap=(k+1)^2)
    (capacity : ℕ) (supplyLimit : ∀ c : Fin cells,suppliedSize net (B).cell c≤capacity)
    (storage : ∀ (f : Fin (deliveries).entries → Fin cells) (c : Fin cells) (g x : ℕ), g≤(k+1)^2 → x≤capacity →
      x+g+(∑ j, if f j=c then (deliveries).description else 0)≤3*(r*(k+1))^2+1) :
    SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride ∧
      ∀ c∈(received v).cells u, c.privateWires+c.supplied+c.tailWidth<2^w := by
  let rr := received v
  have wordAt (i : Fin (rr.cells u).length) :
      ((rr.cells u).get i).tailWidth ≤ parameters.privateGap ∧
      ((rr.cells u).get i).privateWires+((rr.cells u).get i).supplied+((rr.cells u).get i).tailWidth<2^w := by
    have sizes := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free
      count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i
    rw [reportGap]
    exact bound.reportGap_word rr net (B).cell (B).siteID owner (B).programs ix boxes ids u i (Nat.succ_pos _) hr
      hm he word sizes.1 sizes.2
  have tail (c : ReportCell (charts u)) (h : c∈rr.cells u) : c.tailWidth≤parameters.privateGap := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact (wordAt i).1
  constructor
  · apply source_description_intervals net (B).cell edge port deliveries original live parameters.privateGap (arena).cellBank
      (arena).cellStride (charts u) bundle (fun v => ((B).programs v).program) u.val
      (routedOwnerWord arena (B).owners (packed).label v) wire (fun _ _ _ => false) (fun _ => rfl) _ tail
    intro c
    have room := storage (fun _ => c) c parameters.privateGap (suppliedSize net (B).cell c) reportGap.le (supplyLimit c)
    change suppliedSize net (B).cell c+parameters.privateGap+(deliveries).entries*(deliveries).description ≤ 3*(r*(k+1))^2+1
    refine le_trans (Nat.add_le_add_left ?_ _) room
    apply le_of_eq
    calc
      _ = ∑ _j : Fin (deliveries).entries, (deliveries).description := by simp
      _ = _ := Finset.sum_congr rfl (fun _ _ => (ite_eq_left rfl).symm)
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact (wordAt i).2

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocalSelectedReportIntervals.lean
section

/-! # Physical report room on one opened selected directory before its first local report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local_atom "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

open DiagonalTallyCellReports ReportDirectory
open BorderVNP.Cube.Physical.NativeAssignments
open CellMacro.Generator

open RoutingISA.Evaluator.SignedPrep RoutingISA.SignedTaskArena FiniteEvaluator DiagonalTallyAllocation
attribute [local irreducible] UniversalMachine.programPrefix Nat.clog
local notation3 (prettyPrint := false) "tbl" uu => RoutingOutputs.bases (origin uu) (arena).cables cells (deliveries).entries
local_atom "issuedOrigin" =>
  (bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
local_atom "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((issuedOrigin j).2) (sourceSlot j) (boxStart j) copies
local_atom "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((issuedOrigin j).2)
local_atom "factors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((issuedOrigin j).2)
local notation3 (prettyPrint := false) "opening(" vv "," uu "," ww ")" =>
  (let ar := task
   let hosts : Fin (deliveries).entries → Fin ar.cube.cells := home
   SingleOpenedReport (R:=R) (J:=(deliveries).entries) ar uu (frame uu) (origin uu) ((R+1)*tiles) hosts hdr body factors
     (fun c => if h : c<cells then (plan.signedGroupOwner p fit W position code sites edges ports table words
       good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters vv ⟨c,h⟩).val else 0)
     supply wire ww)

/-- The raw compact directory of the returning team and the selected
source rows contain the same banks, supply and wire widths, original
bundle positions and six-word headers on this routed choice. -/
theorem signedDirectory_source_on_return (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) {w : ℕ}
    (opened : opening(v,u,w)) :
    SameReportCells opened.cells ((received v).cells u) := opened.same_source

/-- The selected report intervals and word bounds therefore apply before
the team's report program reads its first private choice bit. -/
theorem signedDirectory_intervals_on_return (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) {w : ℕ}
    (opened : opening(v,u,w))
    {J : Type} [Fintype J] (ix : J ↪ (net).Site) (boxes : J → Packing.BottomReports.Bundle) (ids : Fin cells → List J)
    (owner : Fin (B).siteRows → ℕ) {privateMax exteriorMax z high boundTable boundRows digits : ℕ}
    (bound : ReceivedBounds (received v) net (B).cell (B).siteID owner (B).programs ix boxes ids
       privateMax exteriorMax z high boundTable boundRows digits)
    (hr : 1≤r) (hm : privateMax ≤ TeamScales.width (k+1) (1/5)) (he : exteriorMax ≤ TeamScales.width (k+1) (1/4))
    (word : 60*logWidth r (k+1) ≤ w) (reportGap : parameters.privateGap=(k+1)^2)
    (capacity : ℕ) (supplyLimit : ∀ c : Fin cells,suppliedSize net (B).cell c≤capacity)
    (storage : ∀ (f : Fin (deliveries).entries → Fin cells) (c : Fin cells) (g x : ℕ), g≤(k+1)^2 → x≤capacity →
      x+g+(∑ j, if f j=c then (deliveries).description else 0)≤3*(r*(k+1))^2+1) :
    SiteIntervals opened.cells (deliveries).description (arena).cellStride ∧
      ∀ c∈opened.cells, c.privateWires+c.supplied+c.tailWidth<2^w := by
  have same := plan.signedDirectory_source_on_return p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    v u opened
  have physicalBounds := plan.signedReportIntervals p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    v u ix boxes ids owner bound hr hm he word reportGap capacity supplyLimit storage
  exact same.physicalRoom physicalBounds.1 physicalBounds.2

open CellSparse Packing.InheritedBank
local_atom "coreBundles" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies

/-- The published scale already bounds the selected source for each returned
route. No independently chosen team, cell assignment or accepted report
is needed to apply these bounds to the current directory. -/
theorem signedDirectory_intervals_at_scale (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) {w : ℕ}
    (opened : opening(v,u,w))
    (positive : 0 < m) (batch : 1≤r) (short : seedBlock ≤ link)
    (gadgets : 0<parameters.report.gadgets) (dictionary : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (word : 60*logWidth r (k+1) ≤ w) (reportGap : parameters.privateGap=(k+1)^2) {limit : ℕ}
    (capacity : ℕ) (supplyLimit : ∀ c : Fin cells,suppliedSize net (B).cell c≤capacity)
    (storage : ∀ (f : Fin (deliveries).entries → Fin cells) (c : Fin cells) (g x : ℕ), g≤(k+1)^2 → x≤capacity →
      x+g+(∑ j, if f j=c then (deliveries).description else 0)≤3*(r*(k+1))^2+1) :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    SignedReceivedScale (TeamScales.width (k+1) (1/5)) (TeamScales.width (k+1) (1/4)) parameters.report.countWidth
      parameters.report.gadgets size (max (tableLimit e) (max 8 seedCap)) (signedMarkedLimit copies seedCap coeff size) limit →
    SiteIntervals opened.cells (deliveries).description (arena).cellStride ∧
      ∀ c∈opened.cells, c.privateWires+c.supplied+c.tailWidth<2^w := by
  intro size coeff scale
  let owner := fun i : Fin (B).siteRows => if h : ∃ a, (B).siteID a=i then ((B).cell h.choose).val else 0
  have agrees (a) : owner ((B).siteID a)=((B).cell a).val := by
    have present : ∃ z, (B).siteID z=(B).siteID a := ⟨a,rfl⟩
    rw [show owner ((B).siteID a)=((B).cell present.choose).val by dsimp only [owner]; rw [dite_eq_left present]]
    exact congrArg (fun z => ((B).cell z).val) ((B).siteID.injective present.choose_spec)
  have bound := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    positive batch short gadgets dictionary v owner agrees scale
  exact plan.signedDirectory_intervals_on_return p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    v u opened original coreBundles
    (fun c => BundleDirectory.sourceRows home c.val) owner bound batch le_rfl le_rfl word reportGap capacity supplyLimit storage

/-- The single-threshold frozen report budget bounds this local execution
on every public seed word and routed declaration. The byte and storage
bounds come from the selected site's real directory and packet sizes. -/
theorem signedDirectory_intervals_at_frozen_budget (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) {w : ℕ}
    (opened : opening(v,u,w)) {exponent : ℕ}
    (positive : 0 < m) (loads : plan.SewnCellLoads count link)
    (paid : FrozenIntervalBudget S (k+1) r d T copies header link w exponent parameters)
    (dictionary : ∀ z, num (pos z) ≤ parameters.report.gadgets-1) :
    SiteIntervals opened.cells (deliveries).description (arena).cellStride ∧
      ∀ c∈opened.cells, c.privateWires+c.supplied+c.tailWidth<2^w := by
  have supplied := plan.supplied_width_on_source_words p fit W position code sites edges ports table words good
    free count loads q number
  exact plan.signedDirectory_intervals_at_scale p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    v u opened positive paid.batch paid.short paid.gadgets dictionary paid.word paid.gap
    (TeamScales.width (k+1) (1/5)) supplied (fun f c g x hg hx => paid.storage f c g x hg hx) paid.scale

open VPVNP.BurstRAM VPVNP.VerifierNetwork Packing.CellAddressCircuit Packing.CellAddressPhysical
open RoutingOutputs GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The two width columns required on the local original prefix are the words
actually published after private placement on the selected packet. -/
theorem signedDirectory_publishedWidths (u : Fin (R+1)) {levels ownerWidth field restWords next w₀ : ℕ} {σ : Type} [Fintype σ]
    (edgeID : (net).Edge ↪ Fin (arena).cables)
    (fields : Fields (B).siteRows (arena).cables (B).portRows cells levels ownerWidth field σ)
    {x : σ → Bool} {profile placedMem : Memory w₀} (pp lp : ℕ → ℕ × ℕ)
    (image : RoutingOutputs.Image fields ((B).siteID ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) x
      (origin u) (readings profile))
    (physical : Packing.CellAddressPhysical.Represents net (B).cell charges (B).siteID edgeID port fields x)
    (names : ∀ c, (fields.cells c).val=c.val)
    (fits : ∀ c, guessedSize net (B).cell c+siteSize net (B).cell c charges+suppliedSize net (B).cell c<2^field)
    (placement : (privateLayout (frame u) (origin u) (arena).cables cells (deliveries).entries desc gap).Image
      (readings profile) (deliveries).entries (readings placedMem))
    (below : frame u+112≤next) (reserved : next+7*(deliveries).candidates≤origin u)
    (rest : Frame σ (Outputs restWords field)) (bitsFit : field≤w₀)
    (serialized : ∀ i : Fin ((cells+((deliveries).entries+cells))+restWords),
      profile (origin u+(arena).cables*3+RoutingOutputs.count (arena).cables cells (deliveries).entries ((R+1)*tiles)+i.val)=
        word w₀ (value fun j => (withPrivateViews fields ((B).siteID ∘ original) rest).eval x (.inl (i,j)))) :
    let written := readings (Directory.ISA.publish placedMem (frame u) next ((deliveries).directory pp lp))
    ∀ c : Fin cells, written ((tbl u).ends+2*(arena).cables+c.val)=supply c.val ∧
      written ((tbl u).livePairs+2*((R+1)*tiles)+c.val)=wire c.val := by
  intro published c
  have read := image.published_reportWidths net (B).cell charges (B).siteID edgeID port fields deliveries original
    (live ∘ finProdFinEquiv.symm) pp lp physical names fits placement below reserved rest bitsFit serialized c
  obtain ⟨guessed,privateWires,supplied⟩ := Merged.CellKey.bankSizes net (B).cell Fin.valEmbedding c (fun t => ((B).programs t).program)
  exact ⟨read.1.trans supplied.symm,read.2.trans (congrArg₂ Nat.add guessed privateWires).symm⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedFundedIntervals.lean
section

/-! # Bounds at the canonical compiler input for every retained original cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local_atom "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

open DiagonalTallyCellReports ReportDirectory
open BorderVNP.Cube.Physical.NativeAssignments
open CellMacro.Generator

open RoutingISA.Evaluator.SignedPrep RoutingISA.SignedTaskArena FiniteEvaluator DiagonalTallyAllocation
attribute [local irreducible] UniversalMachine.programPrefix Nat.clog
local notation3 (prettyPrint := false) "tbl" uu => RoutingOutputs.bases (origin uu) (arena).cables cells (deliveries).entries
local_atom "issuedOrigin" =>
  (bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
local_atom "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((issuedOrigin j).2) (sourceSlot j) (boxStart j) copies
local_atom "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((issuedOrigin j).2)
local_atom "factors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((issuedOrigin j).2)
local notation3 (prettyPrint := false) "opening(" vv "," uu "," ww ")" =>
  (let ar := task
   let hosts : Fin (deliveries).entries → Fin ar.cube.cells := home
   SingleOpenedReport (R:=R) (J:=(deliveries).entries) ar uu (frame uu) (origin uu) ((R+1)*tiles) hosts hdr body factors
     (fun c => if h : c<cells then (plan.signedGroupOwner p fit W position code sites edges ports table words
       good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters vv ⟨c,h⟩).val else 0)
     supply wire ww)

open CellSparse Packing.InheritedBank
local_atom "coreBundles" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies

/-- Before opening any report directory the selected rows already obey their original site
intervals and aggregate bit-width. The same grid funds every received team. -/
theorem signedReceived_funded_intervals (v : Routed (b:=cube.b) (s:=cube.width) (B).owners)
    (u : Fin (R+1)) {w exponent : ℕ} (positive : 0 < m) (loads : plan.SewnCellLoads count link)
    (privateRoom : FrozenIntervalBudget S (k+1) r d T copies header link w exponent parameters)
    (dictionary : ∀ z, num (pos z) ≤ parameters.report.gadgets-1) :
    SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride ∧
      ∀ c∈(received v).cells u, c.privateWires+c.supplied+c.tailWidth < 2^w := by
  let owner := fun i : Fin (B).siteRows => if h : ∃ a, (B).siteID a=i then ((B).cell h.choose).val else 0
  have agrees (a) : owner ((B).siteID a)=((B).cell a).val := by
    have present : ∃ z, (B).siteID z=(B).siteID a := ⟨a,rfl⟩
    rw [show owner ((B).siteID a)=((B).cell present.choose).val by dsimp only [owner]; rw [dite_eq_left present]]
    exact congrArg (fun z => ((B).cell z).val) ((B).siteID.injective present.choose_spec)
  have bound := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    positive privateRoom.batch privateRoom.short privateRoom.gadgets dictionary v owner agrees privateRoom.scale
  have supplied := plan.supplied_width_on_source_words p fit W position code sites edges ports table words good
    free count loads q number
  exact plan.signedReportIntervals p fit W position code sites edges ports table words good seeds free count pos num
    hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u original coreBundles
    (fun c => BundleDirectory.sourceRows home c.val) owner bound privateRoom.batch le_rfl le_rfl privateRoom.word privateRoom.gap
    (TeamScales.width (k+1) (1/5)) supplied (fun f c g x hg hx => privateRoom.storage f c g x hg hx)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFundedReportIntervals.lean
section

/-! # Original report intervals on every funded routed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe u

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local_atom "r₁" => stretch b.ρ (l+1)
local_atom "size₁" => stretch b.σ (l+1)
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "ξ₁" => (scales.τ:ℝ)/5
local_atom "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local_atom "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local_atom "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local_atom "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local_atom "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes (d₁)
local_atom "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local_atom "geo₁" => cal.sites.choose
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local_atom "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local_atom "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local_atom "T₁" => epochs scales.τ (l+1)
local_atom "copies₁" => TeamScales.width (l+1) scales.α
local_atom "J₁" => (fan S)^T₁*tiles
local_atom "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local_atom "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local_atom "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local_atom "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local_atom "layout₁" => cal.frozenLayout chart reader chargeFit
local_atom "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local_atom "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local_atom "frame₁" => fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val
local_atom "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local_atom "bounds" => cal.frozenSpliceBounds grid
local_atom "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local_atom "words" => (geoSeed).eval x₁
local_atom "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local notation3 (prettyPrint := false) "rowsAt(" vs "," h "," rt "," frames ")" =>
  (plan₁).signedReceivedRows prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p arenaBase cap₁ frames (fun _ => origin₁) (Subtype.val rt)
/-- Each original roster obeys its report interval at the true frozen slot and word width. -/
theorem SignedCalendarAt.frozenFundedReportIntervals
    (funding : FrozenPrivateFundingAt cube b header (l+1)) (values : matrices) (hist : histAt(values))
    (rt : (coreAt(values,hist)).Route cube.width) (u : Fin (R₁+1)) :
    let received := rowsAt(values,hist,rt,frame₁)
    DiagonalTallyCellReports.SiteIntervals (received.cells u) description (selectedTask).cube.cellStride ∧
      ∀ cell∈received.cells u, cell.privateWires+cell.supplied+cell.tailWidth < 2^w₁ := by
  intro received
  have paidWindow := cal.frozenPrivateFunding grid qpos position chart reader chargeFit funding
  have loads : (plan₁).SewnCellLoads grid.count ℓ₁ := by
    rw [←grid.link_eq]
    exact grid.cellLoads _ _
  exact (plan₁).signedReceived_funded_intervals prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁
    values words (leafAt(values)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 hist cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p
    arenaBase cap₁ frame₁ (fun _ => origin₁) rt.val u hm loads paidWindow.1 paidWindow.2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end
