-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeISALocalRowCleared
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import Mathlib.Data.Nat.Choose.Bounds
import OAI.Computability.BorderVNP.CubeScatterRawCopy
import OAI.Computability.BorderVNP.CubeTeamRawDeclaration
import OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalReadback
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields

-- OAI/Computability/BorderVNP/CubeISALocalRowGeometrySpace.lean
section

/-! # Native row workspace and arithmetic bounds from the actual geometric arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- Row setup fields after the secondary header installation and power-table boot. -/
def rowLayout (stat : Inputs) (b h power : ℕ) : OwnedRowSetup.Layout :=
  ⟨stat.d,stat.blocks,h*b,power,stat.header,stat.packetBase⟩

/-- All fixed scalar template words that must fit regardless of the length-dependent geometry. -/
def templateLimit (n b h K s : ℕ) : ℕ :=
  max (max (n+1) s) (max (bankWidth n b h K s) (max (Fintype.card (Selector n K h)) (Fintype.card (Edge (n+1)))))

private theorem payload_room (n b h K s : ℕ) : h*b ≤ bankWidth n b h K s ∧ h*s ≤ bankWidth n b h K s := by
  have ep : 0 < Fintype.card (Ends n) := Fintype.card_pos
  have eg : 0 < Fintype.card (Edge (n+1)) := Fintype.card_pos
  have eb := Nat.mul_le_mul_right (h*b) ep
  have es := Nat.mul_le_mul_right (h*s) eg
  change 1*(h*b) ≤ _ at eb
  change 1*(h*s) ≤ _ at es
  rw [one_mul] at eb es
  unfold bankWidth supplyBase
  omega

/-- The complete concrete bank reservation and its scratch sentinel dominate
the variable machine counters, the full label count, and the padded selector
tally. The only additional numeric bound concerns the fixed cube template. -/
theorem space_of_bankStop (stat : Inputs) (w n b h K s power frame : ℕ)
    (axes : stat.a = n+1) (alphabet : 0 < stat.d) (blocks : 0 < stat.blocks)
    (primary : frame+63 < stat.header) (powerEnd : power+n < 2^w)
    (endRoom : bankStop stat n (bankWidth n b h K s)+8+h < 2^w)
    (fixedFit : templateLimit n b h K s < 2^w) (positive : 0 < bankWidth n b h K s) :
    let l := rowLayout stat b h power
    Space l w n b h K s frame (stat.header+13) (stat.header+13+stat.entries) ∧
    stat.d^(n+1) < 2^w ∧ packetTrials n stat.d stat.blocks*(h*s) < 2^w := by
  intro l
  let stride := bankWidth n b h K s
  let radix := stat.d*stat.d
  let cells := radix^(n+1)
  let volume := cells*2*stat.blocks*stride
  have hp : 0 < radix := Nat.mul_pos alphabet alphabet
  have hp' : 0 < cells := pow_pos hp _
  have dims : n+1 < 2^w ∧ s < 2^w ∧ stride < 2^w ∧
      Fintype.card (Selector n K h) < 2^w ∧ Fintype.card (Edge (n+1)) < 2^w := by
    unfold templateLimit at fixedFit
    dsimp only [stride]
    omega
  have arena : stat.packetBase+volume+8+h < 2^w := endRoom
  have volumeFit : volume < 2^w := by omega
  have cellsBound : cells ≤ volume := by
    change cells ≤ cells*2*stat.blocks*stride
    calc cells ≤ cells*2 := by omega
         _ ≤ cells*2*stat.blocks := Nat.le_mul_of_pos_right _ blocks
         _ ≤ cells*2*stat.blocks*stride := Nat.le_mul_of_pos_right _ positive
  have radices : radix^n ≤ cells := Nat.pow_le_pow_right hp (Nat.le_succ _)
  have raw : packetTrials n stat.d stat.blocks ≤ cells*2*stat.blocks :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ radices)
  have allPackets : cells*2*stat.blocks ≤ volume := Nat.le_mul_of_pos_right _ positive
  have bCount : stat.blocks ≤ cells*2*stat.blocks := by
    have u : 1 ≤ cells*2 := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right stat.blocks u
  have fitsB := (Nat.mul_le_mul bCount (payload_room n b h K s).1).trans_lt volumeFit
  have fitsS := (Nat.mul_le_mul raw (payload_room n b h K s).2).trans_lt volumeFit
  have square : radix ≤ cells := by simpa only [pow_one] using Nat.pow_le_pow_right hp (by omega : 1 ≤ n+1)
  have tail : stat.d^n*stat.d^n < 2^w := by
    rw [← mul_pow]
    exact radices.trans_lt (cellsBound.trans_lt volumeFit)
  have hd : stat.d ≤ radix := Nat.le_mul_of_pos_right _ alphabet
  have label : stat.d^(n+1) < 2^w :=
    (Nat.pow_le_pow_left hd (n+1)).trans_lt (cellsBound.trans_lt volumeFit)
  have countA : n+1 ≤ stat.entries := by
    have hh : 1*(n+1) ≤ radix*(n+1) := Nat.mul_le_mul_right (n+1) hp
    simpa only [Inputs.entries,axes,one_mul,radix] using hh
  have afterHead : stat.header+13 ≤ stat.packetBase := by unfold Inputs.packetBase; omega
  have low : stat.header+8 < 2^w := by omega
  have fits : l.Fits w n frame := ⟨by omega,low,powerEnd,square.trans_lt (cellsBound.trans_lt volumeFit),tail,fitsB⟩
  refine ⟨⟨fits,primary,by dsimp only [l,rowLayout]; omega,by omega,?_,?_,
    raw.trans_lt (allPackets.trans_lt volumeFit),(selector_room n b h K s).trans_lt dims.2.2.1,
    dims.2.2.2.1,dims.2.2.1,positive,dims.2.2.2.2,dims.1,dims.2.1⟩,label,fitsS⟩
  · change stat.header+13+stat.entries+stat.d*stat.d*(n+1) ≤ stat.packetBase
    have eq : stat.d*stat.d*(n+1) = stat.entries := by simp only [Inputs.entries,axes]
    rw [eq]
    unfold Inputs.packetBase
    omega
  · rw [head_eq]
    exact endRoom

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowArena.lean
section

/-! # Local declaration workspace within the full concrete evaluation arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- The power-table extent follows the entire local checker and lies within
the actual post-geometry cube allocation. -/
theorem arenaExtents (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.packetEnd ∧ a.singleBank ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.stop := by
  refine ⟨by simp [CubeArena.Layout.packetEnd,bankStop],?_,?_⟩
  · dsimp [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
      CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,
      CubeArena.Layout.nodes,CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase]
    omega
  · dsimp [CubeArena.Layout.stop,CubeArena.Layout.cellBank,CubeArena.Layout.pairBase,
      TableLayout.reserveEnd,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,
      CubeArena.Layout.pairDirectory,CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,
      CubeArena.Layout.groupWeights]
    omega

/-- A single high-water word bound and the fixed-template fit place all local
roles. The same bound covers both the fixed selector loops and the variable
product-label endpoint and trial counters. -/
theorem space_of_arena (a : CubeArena.Layout) (w frame : ℕ)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks)
    (primary : frame+63 < a.header.header) (endRoom : a.stop < 2^w)
    (fixedFit : templateLimit a.n a.b a.h a.K a.s < 2^w)
    (positive : 0 < bankWidth a.n a.b a.h a.K a.s) :
    let stat := a.header
    let l := rowLayout stat a.b a.h a.powerBase
    Space l w a.n a.b a.h a.K a.s frame (stat.header+13) (stat.header+13+stat.entries) ∧
    stat.d^(a.n+1) < 2^w ∧ packetTrials a.n stat.d stat.blocks*(a.h*a.s) < 2^w := by
  obtain ⟨_,ab,high⟩ := arenaExtents a
  apply space_of_bankStop a.header w a.n a.b a.h a.K a.s a.powerBase frame axes alphabet blocks primary
    (by omega)
  · change a.singleBank < 2^w
    omega
  · exact fixedFit
  · exact positive

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowDecoderRoom.lean
section

/-! # Word and address bounds of the native declaration decoder

The last compact cursor is determined by the length of the declaration in the
copied common spelling. The two dense tables begin after the whole copy. The
reservation for all ordered pair views bounds even the sum of arbitrary legal
claims, prior to the comparison with physical row lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall TeamContraction.JointHeader

/-- The decoder stops after the coordinate and the genuine upper-triangle
fields, exactly at the end of the declaration portion of the common header. -/
theorem decoderEnd_eq (stat : Inputs) (n saved : ℕ) (decl : Broadcast n stat.d stat.cap)
    (axes : stat.a = n+1) :
    (stat.decoder saved).start (stat.decoder saved).entries =
      saved+1+stat.profile+(DeclarationBits.spelling decl).length := by
  simp [HeaderDecode.Layout.start,HeaderDecode.Layout.entries,Inputs.decoder,
    DeclarationBits.fieldStart,axes,DeclarationBits.fieldsBefore_last,DeclarationBits.spelling_length,
    DeclarationBits.length,Nat.add_assoc]

/-- Static installation and the addressed extent of the common copy supply
every decoder width, counter, and disjointness condition. -/
theorem decoderFits_of_copy (stat : Inputs) (w n bits frame saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast n stat.d stat.cap)
    (axes : stat.a = n+1) (profile : stat.profile = geometry.length)
    (extent : saved+(padded (TeamContraction.JointHeader.spelling
      (geometry++DeclarationBits.spelling decl) claims) pad).length ≤ stat.header)
    (fit : stat.Fits w n bits frame) : HeaderDecode.Fits (stat.decoder saved) w := by
  have finish : (stat.decoder saved).start (stat.decoder saved).entries ≤ stat.header := by
    rw [decoderEnd_eq stat n saved decl axes,profile]
    simp [TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling] at extent
    omega
  have bank := fit.bank
  change stat.header+13+2*stat.entries+stat.a < 2^w at bank
  refine ⟨by omega,fit.cap,Nat.clog_le_of_le_pow (by change stat.a ≤ 2^w; omega),
    Nat.clog_le_of_le_pow fit.cap.le,by change 0 < stat.a; omega,?_,?_,?_,?_,?_,?_,?_⟩
  · change stat.entries < 2^w
    omega
  · change stat.header+13+stat.entries+stat.entries ≤ 2^w
    omega
  · change stat.header+5 < 2^w
    omega
  · omega
  · left
    change stat.header+5 < stat.header+13+stat.entries
    omega
  · left
    change _ ≤ stat.header+13+stat.entries
    omega
  · right
    change _ ≤ stat.header+5
    omega

/-- An arbitrary column of legal claims fits before the native checker knows
whether those claims agree with the selectors. Each ordered pair view reserves
at least the declaration cap in the actual arena. -/
theorem columnSum_room (a : CubeArena.Layout) (w : ℕ) (high : a.stop < 2^w) :
    a.header.d*a.header.d*a.header.cap < 2^w := by
  have width : a.header.cap ≤ a.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have h := Nat.mul_le_mul_left (a.header.d^2) width
  have ⟨_,_,_,_,eq,le⟩ := a.separated
  rw [pow_two] at h eq
  omega

/-- The packet bank covers all partial packet counts, even when a genuine
two-symbol choice is impossible. Ordered pair reservations cover the complete
selector prefix and exclusive declaration bound. -/
theorem staticFits_of_arena (a : CubeArena.Layout) (w frame : ℕ)
    (primary : frame+112 ≤ a.header.header) (alphabet : 0 < a.header.d)
    (stride : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s) (high : a.stop < 2^w) :
    a.header.Fits w a.n (Cube.Tally.selectorWidth a.n a.K a.h) frame := by
  let sq := a.header.d*a.header.d
  have sqpos : 0 < sq := Nat.mul_pos alphabet alphabet
  have ⟨_,_,_,_,views,cell⟩ := a.separated
  rw [pow_two] at views
  have viewsFit : sq*a.pairStride < 2^w := by dsimp [sq]; omega
  have pairPos : 0 < a.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have pairFit : a.pairStride < 2^w :=
    (Nat.le_mul_of_pos_left a.pairStride sqpos).trans_lt viewsFit
  have ⟨bank,space,powers⟩ := arenaExtents a
  have stopFit : a.packetEnd < 2^w := by
    change a.packetEnd+8+a.h ≤ a.powerBase at space
    omega
  have bankFit := bank.trans_lt stopFit
  refine ⟨?_,bankFit,(Nat.le_mul_of_pos_right sq pairPos).trans_lt viewsFit,?_,?_,?_⟩
  · unfold Inputs.packetBase at bankFit
    omega
  · have ch : a.header.d.choose 2 ≤ sq := by
      simpa only [sq,pow_two] using Nat.choose_le_pow a.header.d 2
    have power := (Nat.pow_le_pow_left ch a.n).trans (Nat.pow_le_pow_right sqpos (Nat.le_succ a.n))
    have cap : max 1 ((a.header.d.choose 2)^a.n) ≤ sq^(a.n+1) :=
      max_le (pow_pos sqpos _) power
    have room := (Nat.mul_le_mul_left (2*a.header.blocks) cap).trans
      (Nat.le_mul_of_pos_right _ stride)
    have endEq : a.packetEnd = a.header.packetBase+
        (2*a.header.blocks*sq^(a.n+1))*Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by
      unfold CubeArena.Layout.packetEnd bankStop
      dsimp only [sq]
      ring
    omega
  · unfold CubeArena.Layout.pairStride at pairFit
    omega
  · unfold CubeArena.Layout.pairStride at pairFit
    omega

/-- The singleton bank bounds the physical block width and the public mean
array reserves one entry per product label. Thus both scalar operands of the
power/header boot fit whenever the actual arena fits. -/
theorem bootScalars_of_arena (a : CubeArena.Layout) (w : ℕ)
    (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks) (high : a.stop < 2^w) :
    a.h*a.b < 2^w ∧ a.header.d^(a.n+1) < 2^w := by
  have labels : 0 < a.alphabet := pow_pos alphabet _
  have payload := (Nat.le_mul_of_pos_left (a.h*a.b) blocks).trans
    (Nat.le_mul_of_pos_left _ (pow_pos labels 2))
  have ⟨_,_,vertex,publicLe,views,cells⟩ := a.separated
  have single : a.alphabet^2*(a.header.blocks*(a.h*a.b)) ≤ a.vertexBase :=
    Nat.le_add_left _ _
  have counts := (arenaExtents a).2.2
  have table : a.alphabet ≤ a.powerBase := by
    unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  change _ ∧ a.alphabet < 2^w
  omega

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterArenaAllocation.lean
section

/-! # Concrete packet, singleton, team-row source, and checker allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources
open CubeHeaderInstall

/-- Team-row ABI with the actual native owner, powers, and directed-view arrays in this arena. -/
def Layout.scanner (a : Layout) (frame team axis selectors : ℕ) : TeamRowPrepare.Layout :=
  ⟨frame,a.header.header,a.header.d,axis,selectors,a.ownerBase,a.pairBase,a.pairStride,team⟩

/-- Order of the immutable arrays installed after the directory of owned vertices. -/
theorem Layout.source_order (a : Layout) : a.publicBase ≤ a.powerBase ∧
    a.powerBase+(a.n+1) ≤ a.ownerBase ∧ a.ownerBase+a.header.d ≤ a.pairBase := by
  simp only [powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,groupWeights,teamTotals,
    ownerBase,pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory]
  omega

/-- Genuine primary and secondary pointers produce the allocation premises of every
native owned row. The immutable arrays after the vertex directory use the high side
of the preservation bounds. -/
theorem Layout.scanner_allocation (a : Layout) (frame team axis selectors w : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (packet : A.packetBase = a.header.packetBase) (single : A.singleBase = a.singleBank)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (alphabet : 0 < a.header.d) (payload : 0 < a.header.blocks*(a.h*a.b))
    (width : 0 < bankWidth a.n a.b a.h a.K a.s) (fit : a.stop < 2^w)
    (finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w) :
    Allocation A (a.scanner frame team axis selectors) a.powerBase a.vertexBase a.publicBase w := by
  let l := a.scanner frame team axis selectors
  let row := rowLayout A l a.powerBase
  have d : l.d = a.header.d := rfl
  have packetEnd : A.packetBase+(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*bankWidth a.n a.b a.h a.K a.s ≤ A.singleBase := by
    rw [packet,single]; unfold Layout.singleBank Layout.packetEnd bankStop; omega
  have singleEnd : A.singleBase+a.header.d^(a.n+1)*a.header.d^(a.n+1)*(a.header.blocks*(a.h*a.b)) = a.vertexBase := by
    simp [single,vertexBase,Layout.alphabet,pow_two]
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = A.packetBase := by
    simp [packet,Inputs.packetBase,Inputs.entries,axes]
  obtain ⟨_,sv,_,vp,pb,cs⟩ := a.separated
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  have pv : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  have pstop : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans (pb ▸ cs)
  obtain ⟨pr,sr⟩ := bankRooms row w a.n a.b a.h a.K a.s frame A.singleBase a.stop alphabet payload width
    (show frame+112 ≤ A.packetBase by omega) (show a.header.header+13 ≤ A.packetBase by omega)
    (powerOwner.trans ((Nat.le_add_right _ _).trans (ownerLow.trans pstop))) packetEnd
    (singleEnd.le.trans (pv.trans (vp.trans pstop))) fit finiteCube
  exact ⟨pr,sr,packetEnd,singleEnd.le,(vp.trans pstop).trans_lt fit,by change frame+112 ≤ _; omega,
    by change a.header.header+13 ≤ _; omega,declaration.le,Or.inr (powerLow.trans ((Nat.le_add_right _ _).trans powerOwner)),
    Or.inr powerLow,Or.inr vp⟩

/-- Every immutable word of the scanner is outside the exact scratch intervals of
the checker. The source includes the declaration and total rows, group owners,
primary and secondary headers, alphabet powers and every directed view. -/
theorem Layout.scanner_checker_protected (a : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    {j : ℕ} (hj : j ∈ source (a.scanner frame team axis selectors) a.powerBase a.n) :
    LocalRow.Protected a.n a.h (a.header.header+13) a.packetEnd j := by
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = a.header.packetBase := by
    simp [Inputs.packetBase,Inputs.entries,axes]
  have actualLen : a.n+1 ≤ a.header.d*a.header.d*(a.n+1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos alphabet alphabet)
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨sg,sv,_,vp,_,_⟩ := a.separated
  have pv : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((decl|own)|(((prim|head)|power)|view)) <;>
    rcases ‹_ ∧ _› with ⟨lo,hi⟩ <;> unfold LocalRow.Protected <;> omega

/-- The entire protected input inventory is below the next fresh arena,
where the signed evaluator installs the fixed cube recipes and table identifiers. -/
theorem Layout.scanner_source_lt (a : Layout) (frame team axis selectors : ℕ)
    (frameLow : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    {j : ℕ} (hj : j ∈ source (a.scanner frame team axis selectors) a.powerBase a.n) : j < a.stop := by
  have declaration : a.header.header+13+2*(a.header.d*a.header.d*(a.n+1))+(a.n+1) = a.header.packetBase := by
    simp [Inputs.packetBase,Inputs.entries,axes]
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  have vertexPublic : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨sg,sv,_,vp,pb,cs⟩ := a.separated
  obtain ⟨powerLow,powerOwner,ownerLow⟩ := a.source_order
  rw [pow_two,Nat.mul_comm (a.header.d*a.header.d) a.pairStride] at pb
  simp only [source,scanner,Set.mem_union,Set.mem_Ico] at hj
  rcases hj with ((decl|own)|(((prim|head)|power)|view)) <;> rcases ‹_ ∧ _› with ⟨lo,hi⟩ <;> omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedArenaFacts.lean
section

/-! # Row directory, table, and pointer bounds for an actual evaluation arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources VPVNP.BurstRAM

/-- Native fixed-length selector spelling for every distinct symbol row of the arena. -/
def Layout.rowSelectorBits (a : Layout) := a.header.volume a.n (selectorWidth a.n a.K a.h)

/-- The true selector-prefix field equals the number of raw selector bits used
by the side iterator. -/
theorem Layout.rowSelectorBits_eq (a : Layout) : a.rowSelectorBits =
    2*a.header.blocks*(a.header.d.choose 2)^a.n*
      VPVNP.MotifWidths.selectorBits a.K (Fintype.card (Edge (a.n+1))) a.h := by
  simp [rowSelectorBits,CubeHeaderInstall.Inputs.volume,selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]

/-- The real native row inputs and the geometric local-check inputs have the
same layout when the packet base is placed at its arena address. -/
theorem Layout.rowLayout_eq (a : Layout) (frame team axis sels : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (packet : A.packetBase = a.header.packetBase) :
    TeamRowSources.rowLayout A (a.scanner frame team axis sels) a.powerBase =
      LocalRow.rowLayout a.header a.b a.h a.powerBase := by
  simp [TeamRowSources.rowLayout,LocalRow.rowLayout,scanner,packet]

/-- The allocated directory covers all triples emitted by a team, including a
team that owns both roles of every strict row. -/
theorem Layout.scanner_capacity (a : Layout) (frame team axis sels : ℕ) (owner : ℕ → ℕ) :
    let l := a.scanner frame team axis sels
    a.vertexBase+3*vertexPrefix l owner a.n a.header.blocks (l.d*l.d) ≤ a.publicBase := by
  intro l
  have each : strictVertices a.n a.header.d a.header.blocks ≤
      packetTrials a.n a.header.d a.header.blocks*2^(a.n+1) := by
    have ch : a.header.d.choose 2 ≤ a.header.d*a.header.d := by
      simpa only [pow_two] using Nat.choose_le_pow a.header.d 2
    have pow := Nat.pow_le_pow_left ch a.n
    have slots := Nat.mul_le_mul_left (2*a.header.blocks) pow
    have corners : 2^a.n ≤ 2^(a.n+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have bounds := Nat.mul_le_mul slots corners
    simpa only [strictVertices,packetTrials,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bounds
  have num : vertexPrefix l owner a.n a.header.blocks (l.d*l.d) ≤ a.vertexCap := by
    unfold vertexPrefix
    calc
      _ ≤ ∑ _k ∈ Finset.range (l.d*l.d), packetTrials a.n a.header.d a.header.blocks*2^(a.n+1) := by
        apply Finset.sum_le_sum
        intro k _
        split
        · exact each
        · exact Nat.zero_le _
      _ = a.vertexCap := by simp [vertexCap,l,scanner,pow_two,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 num) _

/-- All native outer row cursor calculations fit in the shared arena. -/
theorem Layout.scanner_fits (a : Layout) (w frame team axis : ℕ)
    (low : frame+112 ≤ a.header.header) (high : a.stop < 2^w) (square : a.header.d*a.header.d < 2^w) :
    (a.scanner frame team axis a.rowSelectorBits).Fits w := by
  let l := a.scanner frame team axis a.rowSelectorBits
  have bank := a.separated
  have pr := a.source_order
  have pairStop : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans (bank.2.2.2.2.1 ▸ bank.2.2.2.2.2)
  have header : a.header.header+13 ≤ a.packetEnd := by
    unfold packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase
    omega
  have endTo : a.packetEnd < a.publicBase := by
    have before := bank.2.1
    unfold singleBank at before
    unfold publicBase
    omega
  refine ⟨by dsimp only [scanner]; omega,by dsimp only [scanner]; omega,square,pr.2.2.trans (pairStop.trans high.le),?_⟩
  intro q hq
  change q < a.header.d*a.header.d at hq
  have iq := Nat.mul_le_mul_left a.pairStride hq
  rw [Nat.mul_succ] at iq
  have endView : a.pairBase+a.pairStride*(a.header.d*a.header.d) ≤ a.stop := by
    rw [← pow_two,Nat.mul_comm]
    exact bank.2.2.2.2.1 ▸ bank.2.2.2.2.2
  have sz : a.rowSelectorBits < a.pairStride := by unfold rowSelectorBits pairStride; omega
  change a.pairBase+a.pairStride*q+(if q/a.header.d=q%a.header.d then 0 else a.rowSelectorBits) < 2^w
  split <;> omega

/-- The actual declared table and H[0], H[1] reside in the protected sources of
the outer scan, so future row writes cannot invalidate their word addresses. -/
theorem Layout.checkImage (a : Layout) {w : ℕ} (frame team axis sels : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (m : Memory w) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1)
    (actual : readings m a.header.header = a.header.header+13)
    (claimed : readings m (a.header.header+1) = a.header.header+13+a.header.entries)
    (table : CubeLengths.StoredRows (readings m) (a.header.header+13+a.header.entries) rows) :
    let l := a.scanner frame team axis sels
    CheckImage (TeamRowSources.rowLayout A l a.powerBase) (source l a.powerBase a.n) a.n
      (a.header.header+13) (a.header.header+13+a.header.entries) rows m := by
  intro l
  refine ⟨actual,claimed,table,?_,?_⟩
  · have he (k : ℕ) (hk : k < 13) : a.header.header+k ∈ source l a.powerBase a.n :=
      Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩)))
    exact ⟨he 0 (by decide),he 1 (by decide)⟩
  · intro u v j
    have hv := (CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).isLt
    apply Or.inl
    apply Or.inl
    change _ ≤ _ ∧ _ < _
    simp only [l,scanner,TeamRowSources.rowLayout,CubeHeaderInstall.Inputs.entries,axes] at *
    omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISACubeArenaPreservePadding.lean
section

/-! # The actual padding verifier's field and table reads after native owned-group execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources

/-- Padding metadata lies above the *end* of the vertex output directory. -/
theorem Layout.padding_range (L : Layout) {a : ℕ} (hit : (arenaPointers L).Metadata L.n L.header.d a) :
    L.publicBase ≤ a ∧ a < L.records := by
  obtain ⟨_,_,_,_,wi,_,power,g,t,o,p,_⟩ := L.group_order
  constructor
  · rcases hit with h | h | h
    all_goals dsimp only [arenaPointers] at h; omega
  · exact (arena_metadata_range L _ hit).2

/-- The immutable lookup installer writes at and above the end of the entire cube arena. -/
theorem Layout.constants_before (L : Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry L.n L.b L.h L.K L.s → ℕ) (m : ℕ → ℕ) {x : ℕ} (hx : x < L.stop) :
    CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id m x = m x := by
  apply CubeConstants.image_outside
  · exact hx.ne
  · change x ≠ L.stop+1; omega
  · left; change x < L.stop+2; omega
  · left; unfold CubeConstants.idBase; omega

/-- One physical word across all stages following the public pair-directory
writer. The route lower-region equality comes from `route_before_records`;
the owned return is the native traversal's checked output, including its actual
vertex-count publication. -/
theorem Layout.padding_word {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primary : g.frame = (pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x = preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    {scanner : TeamRowPrepare.Layout} {blocks : ℕ}
    {A : Data L.n scanner.d blocks L.b L.h L.K L.s} {owner : Fin scanner.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback A owner L.powerBase L.vertexBase L.publicBase installed final)
    {x : ℕ} (below : x < L.records) (count : x ≠ (pub 0).val+13)
    (keep : (x ∈ source scanner L.powerBase L.n ∧ x ≠ scanner.frame+46) ∨ L.publicBase ≤ x) :
    final x = m x := by
  have own : final x = installed x := keep.elim (fun h => returned.sourceWords _ h.1 h.2) (returned.above x)
  have endAt : L.records ≤ L.stop := by
    unfold Layout.stop Layout.cellBank Layout.pairBase TableLayout.reserveEnd; omega
  apply own.trans
  apply Fin.ext
  change readings installed x = readings m x
  rw [written,L.constants_before f id (readings postRoute) (below.trans_le endAt)]
  exact (congrArg Fin.val (routed x below)).trans
    (emitted_before_records emit pub m shared primary records x (arena ▸ below) count)

/-- All eight literal operands and the three primary header controls are
in the protected input portion of the actual owned-row scan. -/
theorem primary_padding_read {scanner : TeamRowPrepare.Layout} {power n k : ℕ}
    (hk : k = 0 ∨ k ∈ fixedFields) :
    scanner.frame+k ∈ source scanner power n ∧ scanner.frame+k ≠ scanner.frame+46 ∧
    scanner.frame+k ≠ scanner.frame+13 := by
  have bounds : k < 112 ∧ k ≠ 46 ∧ k ≠ 13 := by
    rcases hk with rfl | h
    · decide
    · simp [fixedFields] at h
      omega
  exact ⟨primary bounds.1,by omega,by omega⟩

/-- The three metadata arrays written by genuine native producers survive
the routing, cube constants and the entire owned traversal in the actual
memory that enters `Padding.verify`. -/
theorem Layout.padding_tables {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primary : g.frame=(pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x = preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    {scanner : TeamRowPrepare.Layout} {blocks : ℕ}
    {A : Data L.n scanner.d blocks L.b L.h L.K L.s} {owner : Fin scanner.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback A owner L.powerBase L.vertexBase L.publicBase installed final)
    {team : TeamNative.Layout} {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout}
    {scheduled widths table : ℕ → ℕ}
    (metadata : TableReadback (arenaPointers L) L.header.d L.n (readings m) team scheduled interval widths pair table)
    (low : (pub 0).val+112 ≤ L.header.header) :
    TableReadback (arenaPointers L) L.header.d L.n (readings final) team scheduled interval widths pair table := by
  apply metadata.transfer
  intro x hit
  obtain ⟨hi,lo⟩ := L.padding_range hit
  have hx : (pub 0).val+112 ≤ x := low.trans (L.group_order.1.trans hi)
  exact congrArg Fin.val (L.padding_word pub emit shared primary records arena routed f id written returned
    lo (by omega) (Or.inr hi))

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeBanksAllocation.lean
section

/-! # Joint physical allocation for the finite-field cube lookup

The immutable cube deck follows the routed input arena. Report controls follow
that deck, then the signed task windows and the three cube lookup arrays.
All reservations use the original public length capacities. Only the owned
vertex prefix is written and read by the team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation DiagonalTallyPacketEmit
open private packet_end_le from OAI.Computability.BorderVNP.CubeScatterRawCopy

variable {F : Type*} [Fintype F] (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "stop" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => argumentWidth a.n a.b a.h a.K a.s
local notation "bank" => bankWidth a.n a.b a.h a.K a.s

/-- Use the true cube shape and the maximal public vertex count in the report allocation. -/
noncomputable def sizes : Bounds := {B with vertices := a.vertexCap, cubeWidth := width}

/-- The report controls and supplemental row source banks begin after the fixed field deck. -/
noncomputable def before : BeforeTasks := ⟨stop,sizes a B⟩

/-- All writable cell call, task, scratch and burst words follow the public inputs. -/
noncomputable def tasks : TypedTaskBuilder.Layout := l.windows (before a table B).limit sw bw

/-- Lookup rows, bit references and selected scalar words follow all signed task windows. -/
noncomputable def after : AfterTasks := ⟨l.windowsEnd (before a table B).limit sw bw,sizes a B⟩

/-- Frame supplied to the scalar cube lookup. The dynamic count is exactly the
published number of owned triples. -/
noncomputable def frame (count : ℕ) : Frame :=
  ⟨count,a.vertexBase,a.stop+2,(after a table B l sw bw).lookupRefs,(after a table B l sw bw).lookupRows,
    a.stop,a.stop+1,width,Fintype.card (Vertex (a.n+1))⟩

/-- Native counts of the real ordered roles fit the preallocated triple column. -/
theorem team_count (axis : Fin (a.n+1)) (owner : Fin a.header.d → ℕ) (t : ℕ) :
    (CubeVisits.teamList axis a.header.blocks owner t).length ≤ a.vertexCap := by
  let scan := a.scanner 0 t axis.val 0
  let total := scan.d*scan.d
  have c := CubeTriple.prefix_length (l:=scan) axis a.header.blocks owner total le_rfl
  have full : CubeTriple.visited axis a.header.blocks owner t total = CubeVisits.teamList axis a.header.blocks owner t := by
    simp only [CubeTriple.visited,CubeVisits.teamList,total,scan,CubeArena.Layout.scanner,
      List.take_of_length_le (show (List.finRange (a.header.d*a.header.d)).length ≤ a.header.d*a.header.d by simp)]
  have published := (congrArg List.length full).symm.trans c
  have cap := a.scanner_capacity 0 t axis.val 0 (TeamRows.wordOwner owner)
  change a.vertexBase+3*TeamRows.vertexPrefix scan (TeamRows.wordOwner owner) a.n a.header.blocks total ≤ a.vertexBase+3*a.vertexCap at cap
  exact published.le.trans (show TeamRows.vertexPrefix scan (TeamRows.wordOwner owner) a.n a.header.blocks total ≤ a.vertexCap by omega)

private theorem order : a.header.header ≤ a.header.packetBase ∧ a.header.packetBase ≤ a.packetEnd ∧
    a.packetEnd ≤ a.singleBank ∧ a.singleBank ≤ a.vertexBase ∧ a.publicBase ≤ a.stop ∧
    a.stop ≤ stop ∧ stop ≤ (before a table B).limit ∧ (before a table B).limit ≤ (after a table B l sw bw).start := by
  have sep := a.separated
  have pair : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
  refine ⟨?_,Nat.le_add_right ..,?_,sep.2.1,sep.2.2.2.1.trans (pair.trans sep.2.2.2.2.2),?_,?_,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · unfold CubeArena.Layout.singleBank; omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · rw [BeforeTasks.footprint]; dsimp only [before]; omega
  · dsimp only [after,TypedTaskBuilder.Layout.windowsEnd]; omega

/-- The deck, triple directory and every true packet-bank interval all precede
the cell call table and scratch arena, for this one fixed allocation. -/
theorem sources (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase = a.header.packetBase) {count : ℕ} (cap : count ≤ a.vertexCap) :
    let C := tasks a table B l sw bw
    C.SourceRange a.stop (stop-a.stop) ∧ C.SourceRange a.vertexBase (3*count) ∧
      ∀ p, C.SourceRange (A.packetAddr p) bank := by
  intro C
  obtain ⟨_,_,packetHi,singleHi,publicHi,deckStart,limit,_⟩ := order a table B l sw bw
  have vertexHi : a.vertexBase+3*count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have vertexLo : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have keep (base len : ℕ) (h : base+len ≤ (before a table B).limit) : C.SourceRange base len :=
    ⟨h.trans (by dsimp [C,tasks,TypedTaskBuilder.Layout.windows]; omega),.inl h⟩
  refine ⟨keep _ _ (by omega),keep _ _ (by omega),fun p => keep _ _ ?_⟩
  have row := packet_end_le A p
  rw [placed] at row
  change A.packetAddr p+bank ≤ a.packetEnd at row
  omega

/-- Every bound used by the native field lookup holds on the allocated addresses.
Only the top word needs to fit in the actual machine width. -/
theorem rooms (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase = a.header.packetBase) {w count origin : ℕ} (cap : count ≤ a.vertexCap)
    (frameRoom : origin+112 ≤ a.header.header) (space : (after a table B l sw bw).packed ≤ 2^w) :
    let f := frame a table B l sw bw count
    let dst := (after a table B l sw bw).ids
    origin+112 ≤ a.stop ∧ stop ≤ f.descriptors ∧ f.triples+3*f.count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bank ≤ f.descriptors) ∧
      f.descriptors+2*f.count ≤ f.refs ∧ f.refs+f.count*width ≤ dst ∧ dst+f.count < 2^w := by
  intro f dst
  obtain ⟨head,packetLo,packetHi,singleHi,publicHi,deckStart,limit,afterStart⟩ := order a table B l sw bw
  have vertexHi : a.vertexBase+3*count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have vertexLo : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have start : stop ≤ f.descriptors := limit.trans afterStart
  have ref : f.refs = f.descriptors+2*a.vertexCap := rfl
  have pos : dst = f.refs+a.vertexCap*width := rfl
  have words : dst+a.vertexCap+1 ≤ 2^w := space
  change origin+112 ≤ a.stop ∧ stop ≤ f.descriptors ∧ a.vertexBase+3*count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bank ≤ f.descriptors) ∧
      f.descriptors+2*count ≤ f.refs ∧ f.refs+count*width ≤ dst ∧ dst+count < 2^w
  refine ⟨by omega,start,by omega,fun p => ?_,by omega,?_,by omega⟩
  · have row := packet_end_le A p
    rw [placed] at row
    change A.packetAddr p+bank ≤ a.packetEnd at row
    omega
  · rw [pos]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISAHeaderGeometryRun.lean
section

/-! # Building the physical cube declaration after geometry reconstruction

The preceding geometry return preserves the copied physical prefix and the
reference-packet extension. Static installation writes the secondary cube
header. Dynamic decoding reads the actual transmitted coordinate and compact
row words, writing the dense table and its column sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.DeclarationBits PackedHistoryCircuit
open TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- The two consecutive native stages that materialize the public declaration
before any group loads or team assignments are computed. -/
def prepare (n selectorWidth : ℕ) : RoutingISA.Code := .seq (install n selectorWidth) HeaderDecode.program

/-- Starting from a true geometry return, the actual saved common-header bits
and pinned length metadata supply both phases of the declaration preparation. -/
theorem prepare_after_geometry {w D o : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {rp : ReferencePacket w D}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original result : Memory w}
    {r after : Bank w} {fresh dest clock : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (geometry : GeometryReturn pub mac r original fresh dest clock out trace after result)
    (old : Fin 81 → Word w) (gates outputs width off ell d n blocks B h s selectorWidth : ℕ)
    (G : List Bool) (fields : List (List Bool)) (pad : ℕ)
    (decl : Broadcast n d (declarationCap n d blocks B h s)) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) fields) pad
    let stat := geometryInputs fresh G.length gates outputs width w d n blocks B h s
    let dyn := stat.decoder f.dst
    ProfileOperands P f A rp pub raw original →
      rp.extension = jointFields old fresh G.length gates outputs width off ell d n blocks B h s →
      (pub 0).val+112 ≤ fresh → f.dst+raw.length ≤ fresh → G.length < 2^w → h*B < 2^w →
      stat.Fits w n selectorWidth (pub 0).val → HeaderDecode.Fits dyn w → d*d*stat.cap < 2^w →
      TestRun pub mac (prepare n selectorWidth) after result
        (stat.cost n selectorWidth+(HeaderDecode.cost dyn + HeaderTotals.cost (n+1) (d*d)))
        (readCode (n+1) decl.1 < n+1 ∧ ∀ pair j, readCode (stat.cap+1) (decl.2 pair j) < stat.cap+1)
        (fun z => z.mem = dyn.finalImage (stat.image n selectorWidth (readings result)) ∧
          z.mem (stat.header+5) = readCode (n+1) decl.1 ∧
          CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
          ∀ j : Fin (n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)) := by
  intro raw stat dyn data pins prim before prof bit fit room sumRoom
  have hin := install_after_geometry data geometry old G.length gates outputs width off ell d n blocks B h s
    pins prim prof bit selectorWidth fit
  have low : fresh ≤ stat.header := by
    dsimp [stat,geometryInputs,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  have hHead : stat.header+12 < 2^w := by
    have hf := fit.bank
    change stat.header+13+2*stat.entries+stat.a < 2^w at hf
    omega
  have roomTotals : dyn.totals+dyn.a ≤ 2^w := fit.bank.le
  have disjoint : dyn.dense+dyn.entries ≤ dyn.totals := by
    change stat.header+13+stat.entries+stat.entries ≤ stat.header+13+2*stat.entries
    omega
  have dhead : dyn.header+5 < dyn.totals := by
    change stat.header+5 < stat.header+13+2*stat.entries
    omega
  apply ((hin.asTest (install_deterministic ..)).seq (fun u mu hi => ?_)).mono le_rfl
    (by simp only [true_and]; exact Iff.rfl) (fun _ hh => hh)
  have hmem : readings mu = stat.image n selectorWidth (readings result) := hi.1
  have hf : FlatAt mu f.dst raw := by
    intro j
    apply Fin.ext
    change readings mu (f.dst+j.val) = _
    rw [hmem]
    have below : f.dst+j.val < fresh := by have := j.isLt; omega
    have same : stat.image n selectorWidth (readings result) (f.dst+j.val) = readings result (f.dst+j.val) := by
      simp [Inputs.image,show ¬(stat.header ≤ f.dst+j.val ∧ f.dst+j.val < stat.header+13) by omega]
    rw [same]
    exact congrArg Fin.val ((geometry.preserved _ below).trans (data.header j))
  have hw : 0 < w := by by_contra! hz; have hsmall := room.small; simp [Nat.eq_zero_of_le_zero hz] at hsmall
  have hd := program_from_copy decl G fields pad stat.header f.dst dyn.dense dyn.totals pub mac u mu hf hw room
    hi.2 (by omega) hHead roomTotals (.inl disjoint) (.inl dhead) sumRoom
  apply hd.mono le_rfl Iff.rfl
  intro z hz
  exact ⟨hz.1.trans (congrArg dyn.finalImage hmem), hz.2⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowImage.lean
section

/-! # Row setup words from the actual power-table and public-header returns

The program installs powers first and then writes the secondary header, its
decoded coordinate, the dense row words and the column totals. All these
writes have known addresses in the concrete cube arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally CubeHeaderInstall

/-- The shared-memory image of the actual secondary-header write and declaration decoding. -/
def headerImage (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  (stat.decoder saved).finalImage (stat.image n width old)

/-- Every address before the header or from the packet bank onward survives
both header phases. -/
theorem headerImage_outside (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (x : ℕ) (outside : x < stat.header ∨ stat.packetBase ≤ x) :
    headerImage stat n width saved old x = old x := by
  let l := stat.decoder saved
  have cnt : l.entries = stat.entries := rfl
  have endBank : stat.packetBase = stat.header+13+2*stat.entries+stat.a := rfl
  have high : stat.header+13 ≤ stat.packetBase := by omega
  have dense : l.dense = stat.header+13+stat.entries := rfl
  have sums : l.totals = stat.header+13+2*stat.entries := rfl
  have ah : l.a = stat.a := rfl
  change l.finalImage _ x = old x
  rw [l.finalOutside _ (by change x ≠ stat.header+5; omega) (by omega) (by omega)]
  simp [Inputs.image,show ¬(stat.header ≤ x ∧ x < stat.header+13) by omega]

/-- Static secondary fields other than the decoded grouping coordinate retain
the exact contents written by the native initializer. -/
theorem headerImage_field (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
    headerImage stat n width saved old (stat.header+k) = stat.value n width k := by
  let l := stat.decoder saved
  change l.finalImage _ _ = _
  rw [l.finalOutside _ (by change stat.header+k ≠ stat.header+5; omega)
    (.inl (by change stat.header+k < stat.header+13+stat.entries; omega))
    (.inl (by change stat.header+k < stat.header+13+2*stat.entries; omega))]
  simp [Inputs.image,hk]

/-- Compose the exact native power installation and the header return in their
actual order in the fixed public scheduling program. -/
def powerHeaderImage (a : CubeArena.Layout) (saved : ℕ) (old : ℕ → ℕ) :=
  headerImage a.header a.n (selectorWidth a.n a.K a.h) saved
    (CubePowers.image a.header.d a.powerBase (a.n+1) old)

/-- Every primary frame read, secondary header word and positional divisor of
local row setup is supplied by the two real installed images. The primary
metadata comes from the pinned physical frame before the power program. -/
theorem loaded_of_powerHeader (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ) (old : ℕ → ℕ)
    (stat : a.header.Loaded pub old) (axes : a.header.a = a.n+1)
    (bc : frameField pub old 61 = a.h*a.b) (p62 : frameField pub old 62 = a.powerBase)
    (before : pub 0+112 ≤ a.header.header) :
    let l := rowLayout a.header a.b a.h a.powerBase
    let m := powerHeaderImage a saved old
    l.Loaded a.n pub m ∧ m a.header.header = a.header.header+13 ∧
      m (a.header.header+1) = a.header.header+13+a.header.entries := by
  intro l m
  let pw := CubePowers.image a.header.d a.powerBase (a.n+1) old
  have sep := arenaExtents a
  have ep : a.header.packetBase ≤ a.powerBase := by
    have := sep.1
    have := sep.2.1
    change a.packetEnd+8+a.h ≤ a.powerBase at this
    omega
  have hp : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have primary (k : ℕ) (hk : k < 112) : frameField pub m k = frameField pub old k := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (pub 0+k) = old (pub 0+k)
    rw [headerImage_outside _ _ _ _ _ _ (.inl (by omega))]
    simp only [pw,CubePowers.image,ite_eq_right (show ¬(a.powerBase ≤ pub 0+k ∧ pub 0+k-a.powerBase < a.n+1) by omega)]
  have field (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
      m (a.header.header+k) = a.header.value a.n (selectorWidth a.n a.K a.h) k :=
    headerImage_field _ _ _ _ _ _ hk hk5
  have power (j : ℕ) (hj : j ≤ a.n) : m (a.powerBase+j) = a.header.d^j := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (a.powerBase+j) = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (by omega))]
    simp [pw,CubePowers.image,hj]
  exact ⟨⟨(primary 59 (by decide)).trans stat.d,(primary 60 (by decide)).trans (stat.a.trans axes),
    (primary 61 (by decide)).trans bc,(primary 62 (by decide)).trans p62,
    (primary 63 (by decide)).trans stat.header,field 7 (by decide) (by decide),
    field 8 (by decide) (by decide),power⟩,field 0 (by decide) (by decide),field 1 (by decide) (by decide)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowPublicBoot.lean
section

/-! # Real public power-table and declaration execution supplying the row checkers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

/-- The three consecutive native components of the public scheduling assembly
responsible for powers, static secondary fields, and the compact declaration. -/
def publicBoot (n selectorBits : ℕ) : Code := .seq CubePowers.install (prepare n selectorBits)

/-- The real power and declaration programs, starting from the addressed
primary metadata and the common broadcast. Their return directly satisfies
the physical row setup ABI and supplies the true advertised row words. -/
theorem publicBoot_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling decl) claims) pad
    let stat := a.header
    let dyn := stat.decoder saved
    let layout := rowLayout stat a.b a.h a.powerBase
    let width := selectorWidth a.n a.K a.h
    stat.Loaded (readings pub) (readings m) → stat.a = a.n+1 → stat.profile = geometry.length →
      frameField (readings pub) (readings m) 61 = a.h*a.b → frameField (readings pub) (readings m) 62 = a.powerBase →
      frameField (readings pub) (readings m) 25 = saved → FlatAt m saved raw →
      (pub 0).val+112 ≤ stat.header → saved+raw.length ≤ stat.header → 0 < stat.d →
      a.stop < 2^w → stat.d^(a.n+1) < 2^w → stat.Fits w a.n width (pub 0).val →
      HeaderDecode.Fits dyn w → stat.d*stat.d*stat.cap < 2^w →
      TestRun pub mac (publicBoot a.n width) r m
        ((16+5*(a.n+1))+(stat.cost a.n width+(HeaderDecode.cost dyn + HeaderTotals.cost (a.n+1) (stat.d*stat.d))))
        (readCode (a.n+1) decl.1 < a.n+1 ∧ ∀ pair j, readCode (stat.cap+1) (decl.2 pair j) < stat.cap+1)
        (fun z => z.mem = powerHeaderImage a saved (readings m) ∧
          layout.Loaded a.n (readings pub) z.mem ∧ z.mem stat.header = stat.header+13 ∧
          z.mem (stat.header+1) = stat.header+13+stat.entries ∧ z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
          CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
          ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)) := by
  intro raw stat dyn layout width loaded axes profile bc powerPtr savedPtr copy before endCopy alphabet endRoom labels fit room sumRoom
  let pw := CubePowers.image stat.d a.powerBase (a.n+1) (readings m)
  have ex := arenaExtents a
  have away : stat.header+13 ≤ a.powerBase := by
    have ep : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
    have sb : stat.header+13 ≤ stat.packetBase := by dsimp [stat,Inputs.packetBase]; omega
    have := ex.1
    change stat.packetBase ≤ a.packetEnd at this
    omega
  have powerRoom := ex.2.2.trans_lt endRoom
  have pri (k : ℕ) (hk : k < 112) : frameField (readings pub) pw k = frameField (readings pub) (readings m) k := by
    change pw ((pub 0).val+k) = _
    simp [pw,CubePowers.image,frameField,readings,show ¬a.powerBase ≤ (pub 0).val+k by omega]
  have state : stat.Loaded (readings pub) pw :=
    ⟨(pri 63 (by decide)).trans loaded.header,(pri 59 (by decide)).trans loaded.d,
     (pri 60 (by decide)).trans loaded.a,(pri 109 (by decide)).trans loaded.blocks,
     (pri 110 (by decide)).trans loaded.profile,(pri 111 (by decide)).trans loaded.cap⟩
  have powers := CubePowers.install_run pub mac r m stat.d (a.n+1) a.powerBase loaded.d
    (loaded.a.trans axes) powerPtr alphabet (by change (pub 0).val+62 < 2^w; have := fit.primary; omega) powerRoom labels
  apply ((powers.asTest (by decide)).seq (fun t mt eq => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mt = pw at eq
  have statLoaded : stat.Loaded (readings pub) (readings mt) := eq ▸ state
  have start : frameField (readings pub) (readings mt) 25 = saved := eq ▸ ((pri 25 (by decide)).trans savedPtr)
  have ini := install_run pub mac t mt stat statLoaded fit
  apply ((ini.asTest (install_deterministic ..)).seq (fun u mu image => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mu = stat.image a.n width (readings mt) at image
  have frame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    image ▸ stat.decoder_at a.n width saved (readings pub) (readings mt) statLoaded start before
  have actual : FlatAt mu saved raw := by
    intro j
    apply Fin.ext
    change readings mu (saved+j.val) = _
    rw [image,eq]
    have early : saved+j.val < stat.header := by have := j.isLt; omega
    simp only [Inputs.image,ite_eq_right (show ¬(stat.header ≤ saved+j.val ∧ saved+j.val < stat.header+13) by omega)]
    rw [show pw (saved+j.val) = readings m (saved+j.val) from by
      simp [pw,CubePowers.image,show ¬a.powerBase ≤ saved+j.val by omega]]
    exact congrArg Fin.val (copy j)
  have dynEq : DeclarationBits.layout a.n stat.d stat.cap stat.header (saved+1+geometry.length)
      dyn.dense dyn.totals = dyn := by
    simp [DeclarationBits.layout,dyn,Inputs.decoder,axes,profile]
  have hw : 0 < w := by by_contra! hz; have h := room.small; simp [Nat.eq_zero_of_le_zero hz] at h
  have hHead : stat.header+12 < 2^w := by
    have hb := fit.bank
    change stat.header+13+2*stat.entries+stat.a < _ at hb
    omega
  have roomTotals : dyn.totals+(a.n+1) ≤ 2^w := by rw [← axes]; exact fit.bank.le
  have disjoint : dyn.dense+dyn.entries ≤ dyn.totals := by
    change stat.header+13+stat.entries+stat.entries ≤ stat.header+13+2*stat.entries
    omega
  have dhead : dyn.header+5 < dyn.totals := by
    change stat.header+5 < stat.header+13+2*stat.entries
    omega
  have good := DeclarationBits.program_from_copy decl geometry claims pad stat.header saved dyn.dense dyn.totals
    pub mac u mu actual hw (dynEq ▸ room) (dynEq ▸ frame) (by have := fit.primary; omega)
    hHead roomTotals (.inl (dynEq ▸ disjoint)) (.inl dhead) sumRoom
  rw [dynEq] at good
  apply good.mono le_rfl Iff.rfl
  rintro z ⟨out,coord,rows,sums⟩
  have exMem : z.mem = powerHeaderImage a saved (readings m) := by
    rw [out,image,eq]
    rfl
  obtain ⟨operands,h0,h1⟩ := loaded_of_powerHeader a (readings pub) saved (readings m) loaded axes bc powerPtr before
  exact ⟨exMem,exMem ▸ operands,exMem ▸ h0,exMem ▸ h1,coord,rows,sums⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedArenaSetup.lean
section

/-! # Constructing the owned traversal input from actual native arena words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- All physically read metadata at a particular team, after scheduling and
delivery. The mutable row scratch has no prescribed contents. -/
structure Layout.ScannerWords (a : Layout) (frame team axis : ℕ)
    (owner : Fin a.header.d → ℕ) (pub : Arg → ℕ) (m : ℕ → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) : Prop where
  frameBase : pub 0 = frame
  setup : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n pub m
  actual : m a.header.header = a.header.header+13
  claimed : m (a.header.header+1) = a.header.header+13+a.header.entries
  table : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows
  teamID : m frame = team
  labelCount : m (frame+56) = a.alphabet
  ownersBase : m (frame+77) = a.ownerBase
  triples : m (frame+78) = a.vertexBase
  views : m (frame+85) = a.pairBase
  spacing : m (frame+86) = a.pairStride
  singleBase : m (frame+88) = a.singleBank
  chosen : m (a.header.header+5) = axis
  selectorCount : m (a.header.header+6) = a.rowSelectorBits
  owners : ∀ g : Fin a.header.d, m (a.ownerBase+g.val) = owner g

/-- The two oriented receiving intervals needed by a fixed team. Their bits
are the received selector and crossing parts of the honest physical row. -/
def Layout.HasViews (a : Layout) {w : ℕ} (frame team : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (owner : Fin a.header.d → ℕ) (m : Memory w) : Prop :=
  let l := a.scanner frame team A.axis.val a.rowSelectorBits
  ∀ p : Symbols a.header.d, ∀ high : Bool, owner (oriented p high).1 = team →
    let q := key (oriented p high)
    let sel := commonSelectors A.select A.axis p
    let banks := Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))
    Resident banks m (l.view q) sel ∧
      Resident banks m (l.view q+sel.length) (commonCrossings a.b A.axis p A.select A.supply (fun q => A.value q.1.val q.2))

/-- Genuine machine word readbacks and delivered views furnish the whole native
owned traversal input at once. Its resource, scratch, directory-capacity, local
row and protected-address requirements follow from the one concrete arena. -/
theorem Layout.physicalSetup_of_words (a : Layout) {w : ℕ} (frame team : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (owner : Fin a.header.d → ℕ)
    (pub : Arg → Word w) (m : Memory w)
    (packet : A.packetBase = a.header.packetBase) (single : A.singleBase = a.singleBank)
    (axis : A.axis = Physical.chosen a.b a.s A.select)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    (payload : 0 < a.header.blocks*(a.h*a.b)) (positive : 0 < bankWidth a.n a.b a.h a.K a.s)
    (primary : frame+112 ≤ a.header.header) (stopFit : a.stop < 2^w)
    (fixedFit : LocalRow.templateLimit a.n a.b a.h a.K a.s < 2^w)
    (capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w)
    (words : a.ScannerWords frame team A.axis.val owner (readings pub) (readings m) (subtotals itemRow (crossCount a.b a.s A.select) A.axis))
    (streams : a.HasViews frame team A owner m) :
    let l := a.scanner frame team A.axis.val a.rowSelectorBits
    PhysicalSetup (l := l) A owner a.powerBase a.vertexBase a.publicBase
      (a.header.header+13) (a.header.header+13+a.header.entries)
      (subtotals itemRow (crossCount a.b a.s A.select) A.axis) pub m := by
  intro l
  let row := TeamRowSources.rowLayout A l a.powerBase
  have eqLayout : row = LocalRow.rowLayout a.header a.b a.h a.powerBase :=
    a.rowLayout_eq frame team A.axis.val a.rowSelectorBits A packet
  have hblocks : 0 < a.header.blocks := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at payload
  have sp := LocalRow.space_of_arena a w frame axes alphabet hblocks (by omega) stopFit fixedFit positive
  have hdr : LocalRow.head row a.n a.b a.h a.K a.s = a.packetEnd := by
    rw [eqLayout,LocalRow.head_eq]
    rfl
  have sc := sp.1
  have finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w := by
    have edges : Fintype.card (Edge (a.n+1)) < 2^w := sc.edges
    simp [Edge,Vertex] at edges
    have lv : 2^(a.n+1) ≤ 2^(a.n+1)*(a.n+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact max_lt sc.count (lv.trans_lt edges)
  have seed : Seed A l a.powerBase pub m :=
    ⟨words.frameBase,rfl,rfl,a.rowSelectorBits_eq,(by change row.Loaded a.n _ _; rw [eqLayout]; exact words.setup),words.labelCount,single ▸ words.singleBase⟩
  have ff : l.Fields (readings m) := by
    have fr := words.frameBase
    have sd := words.setup.d
    have sh := words.setup.header
    change readings m (readings pub 0+59) = a.header.d at sd
    change readings m (readings pub 0+63) = a.header.header at sh
    rw [fr] at sd sh
    exact ⟨words.teamID,sd,sh,words.ownersBase,words.views,words.spacing,words.chosen,words.selectorCount⟩
  have auth : passesLengths a.b a.s A.select (A.axis,subtotals itemRow (crossCount a.b a.s A.select) A.axis) := by
    apply (passesLengths_iff ..).mpr
    rw [axis]
  refine ⟨seed,a.scanner_allocation frame team A.axis.val a.rowSelectorBits w A packet single primary axes
    alphabet payload positive stopFit finiteCube,a.scanner_fits w frame team A.axis.val primary stopFit sc.frameFit.square,
    ff,words.triples,words.owners,a.scanner_capacity frame team A.axis.val a.rowSelectorBits (wordOwner owner),
    a.checkImage frame team A.axis.val a.rowSelectorBits A m _ axes words.actual words.claimed words.table,
    auth,?_,sp.2.1.le,sp.2.2,capFit,?_,?_,fun p high own => (streams p high own).1,
    fun p high own => (streams p high own).2⟩
  · change LocalRow.Space row w a.n a.b a.h a.K a.s (readings pub 0) _ _
    rw [words.frameBase,eqLayout]
    exact sc
  · change LocalRow.head row a.n a.b a.h a.K a.s+8+a.h ≤ A.singleBase
    rw [hdr,single]
    rfl
  · intro x hx
    change LocalRow.Protected a.n a.h (a.header.header+13) (LocalRow.head row a.n a.b a.h a.K a.s) x
    rw [hdr]
    exact a.scanner_checker_protected frame team A.axis.val a.rowSelectorBits primary axes alphabet hx

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeISALocalRowPinnedBoot.lean
section

/-! # Resident cube pins and copied declaration through public placement

The private placement changes slots and counters. Publishing the delivery rows also
changes primary word nine. The team identifier, broadcast pointer, extended frame,
and physical copy of the common header survive these writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader TeamContraction.ProcessorSlots
open PackedHistoryCircuit

/-- Physical words needed from the original pin loader and common broadcast. -/
structure BootPins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (ext : Fin 81 → Word w) (bits : List Bool) (m : Memory w) : Prop where
  /-- The executing team's identifier. -/
  team : frameField (readings pub) (readings m) 0 = f.team
  /-- The common number of physical teams, used by group assignment. -/
  teams : frameField (readings pub) (readings m) 1 = f.teams
  /-- Address of the common broadcast copy. -/
  saved : frameField (readings pub) (readings m) 25 = f.dst
  /-- All extended words, with their original unsigned spelling. -/
  extension : ∀ j : Fin 81, m ((pub 0).val+31+j.val) = ext j
  /-- Every bit of the actual common header. -/
  copy : FlatAt m f.dst bits

variable {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {ext : Fin 81 → Word w}
variable {bits : List Bool} {m : Memory w}

/-- The real branch input already contains the chosen pins and common copy. -/
theorem BootPins.ofProfile {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {A : AdviceLayout} {rp : ReferencePacket w D} (p : ProfileOperands F f A rp pub bits m)
    (pins : rp.extension = ext) : BootPins pub f ext bits m :=
  ⟨p.frame.broadcast.1,p.frame.broadcast.2.1,p.frame.broadcast.2.2.2.2.2.2,fun j => (p.extension j).trans (congrFun pins j),p.header⟩

/-- The original boot state can be transported across writes outside its actual reads. -/
theorem BootPins.congr {m' : Memory w} (pins : BootPins pub f ext bits m)
    (fields : ∀ k ∈ [0,1,25], m' ((pub 0).val+k) = m ((pub 0).val+k))
    (extended : ∀ j : Fin 81, m' ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val))
    (copied : ∀ j : Fin bits.length, m' (f.dst+j.val) = m (f.dst+j.val)) : BootPins pub f ext bits m' :=
  ⟨(congrArg Fin.val (fields 0 (by simp))).trans pins.team,
    (congrArg Fin.val (fields 1 (by simp))).trans pins.teams,
    (congrArg Fin.val (fields 25 (by simp))).trans pins.saved,
    fun j => (extended j).trans (pins.extension j),fun j => (copied j).trans (pins.copy j)⟩

/-- Transport through a pass writing only above a common cutoff. -/
theorem BootPins.below {m' : Memory w} (pins : BootPins pub f ext bits m) {limit : ℕ}
    (frame : (pub 0).val+112 ≤ limit) (stream : f.dst+bits.length ≤ limit)
    (keep : ∀ a < limit, readings m' a = readings m a) : BootPins pub f ext bits m' := by
  apply pins.congr
  · intro k hk
    simp at hk
    exact Fin.ext (keep _ (by omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))

/-- The successful guarded geometry interpreter preserves the full pin vector and copied bits. -/
theorem BootPins.geometry {o fresh dest clock : ℕ} {output : Fin o → ℕ} {bank after : Bank w}
    {trace : List (TeamRAM.Event w)} {mac : TeamOpcode.Macros w 8} {result : Memory w}
    (pins : BootPins pub f ext bits m) (run : GeometryReturn pub mac bank m fresh dest clock output trace after result)
    (frame : (pub 0).val+112 ≤ fresh) (stream : f.dst+bits.length ≤ fresh) : BootPins pub f ext bits result :=
  pins.below frame stream fun a h => congrArg Fin.val (run.preserved a h)

/-- Private-slot placement and the compacting delivery writer preserve the joint boot
operands, including the common-header bits beyond the primary frame. -/
theorem BootPins.placedDirectory {m' : Memory w} (pins : BootPins pub f ext bits m)
    (origin cableCount cells entries desc gap deliveries : ℕ) (rows : List Packing.Directory.Row)
    (place : (Packing.RoutingOutputs.privateLayout (pub 0).val origin cableCount cells entries desc gap).Image
      (readings m) entries (readings m'))
    (frame : (pub 0).val+112 ≤ origin) (stream : f.dst+bits.length ≤ origin)
    (before : (pub 0).val+112 ≤ deliveries) (copied : f.dst+bits.length ≤ deliveries)
    (apart : (pub 0).val+9 < f.dst ∨ f.dst+bits.length ≤ (pub 0).val+9) :
    BootPins pub f ext bits (Packing.Directory.ISA.publish m' (pub 0).val deliveries rows) := by
  have low (a : ℕ) (h : a < origin) : readings m' a = readings m a :=
    Packing.RoutingOutputs.private_before_ends place a (by dsimp [Packing.RoutingOutputs.bases]; omega)
  have prev := pins.below frame stream low
  apply prev.congr
  · intro k hk
    simp at hk
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))
  · intro j
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by have := j.isLt; omega))
  · intro j
    have := j.isLt
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))

/-- Decode any native arena operand from its actual joint extension. Geometry and the
secondary-header bootstrap override disjoint fields in the same 81-word literal. -/
theorem BootPins.arenaOperand (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    {k value : ℕ} (field : a.operand k = some value) (fit : value < 2^w) :
    frameField (readings pub) (readings m) k = value := by
  have clean : 31 ≤ k ∧ k ≤ 111 ∧ k ∉ [96,97,98,99,100,101,104,105,106,107,108] ∧
      k ∉ [59,60,61,63,109,110,111] := by
    unfold CubeArena.Layout.operand at field
    split at field <;> simp_all
  let j : Fin 81 := ⟨k-31,by omega⟩
  have shift : j.val+31 = k := by dsimp [j]; omega
  have addr : (pub 0).val+31+j.val = (pub 0).val+k := by omega
  have h := pins.extension j
  unfold jointFields at h
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j (shift ▸ clean.2.2.1),
      pinFields_other _ _ _ _ _ _ _ _ j (shift ▸ clean.2.2.2),addr] at h
  have lit : (a.extension old j).val = value := by
    simp only [CubeArena.Layout.extension,Nat.add_comm 31 j.val,shift,field,Option.elim_some]
    exact Nat.mod_eq_of_lt fit
  exact (congrArg Fin.val h).trans lit


/-- The team budget scalar in primary word 31 comes from the original reference
packet. All three overlays preserve that first extension word. -/
theorem BootPins.budgetWord (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    frameField (readings pub) (readings m) 31 = (old 0).val := by
  have resident := pins.extension 0
  unfold jointFields at resident
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ 0 (by decide),
    pinFields_other _ _ _ _ _ _ _ _ 0 (by decide),a.extension_other old 0 rfl] at resident
  exact congrArg Fin.val resident

/-- All resident fields and the copied stream below the header survive native power
installation, the secondary header stores, compact decoding and column totals. -/
theorem BootPins.powerHeader {m' : Memory w} (a : CubeArena.Layout) (pins : BootPins pub f ext bits m)
    (image : readings m' = powerHeaderImage a f.dst (readings m))
    (frame : (pub 0).val+112 ≤ a.header.header) (stream : f.dst+bits.length ≤ a.header.header) :
    BootPins pub f ext bits m' := by
  have ex := arenaExtents a
  have low : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have p : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  apply pins.below frame stream
  intro addr haddr
  rw [image]
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl haddr)]
  simp [CubePowers.image,show ¬a.powerBase ≤ addr by have := ex.1; omega]

/-- Exact row operands, dense claims, and directional totals resulting from a successful
power-table and declaration run, relative to its actual starting memory. -/
def DecodedRows (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState) : Prop :=
  let stat := a.header
  let dyn := stat.decoder saved
  z.mem = powerHeaderImage a saved before ∧ (rowLayout stat a.b a.h a.powerBase).Loaded a.n pub z.mem ∧
    z.mem stat.header = stat.header+13 ∧ z.mem (stat.header+1) = stat.header+13+stat.entries ∧
    z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
    CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
    ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)

/-- Native clock for the powers, static header, compact decoder and aggregation. -/
def publicBootCost (a : CubeArena.Layout) (saved : ℕ) :=
  (16+5*(a.n+1))+(a.header.cost a.n (selectorWidth a.n a.K a.h)+
    (HeaderDecode.cost (a.header.decoder saved) + HeaderTotals.cost (a.n+1) (a.header.d*a.header.d)))

/-- Binary coordinate and row-field checks on a possibly malformed declaration. -/
def declarationInRange {n d cap : ℕ} (decl : Broadcast n d cap) : Prop :=
  readCode (n+1) decl.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (decl.2 pair j) < cap+1

/-- Recover the public boot's frame and broadcast from the actual overlaid literal,
including the separately allocated power pointer in field 62. -/
theorem publicBoot_pinned (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (r : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m →
    a.header = physical → (pub 0).val+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
    0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
    TestRun pub mac (publicBoot a.n (selectorWidth a.n a.K a.h)) r m (publicBootCost a f.dst)
      (declarationInRange decl) (DecodedRows a (readings pub) f.dst decl (readings m)) := by
  intro raw physical pins eq frame stream alphabet blocks stride endRoom
  have axes : a.header.a = a.n+1 := congrArg Inputs.a eq
  have prof : a.header.profile = G.length := congrArg Inputs.profile eq
  have fit := staticFits_of_arena a w (pub 0).val frame alphabet stride endRoom
  have room := decoderFits_of_copy a.header w a.n (selectorWidth a.n a.K a.h) (pub 0).val f.dst
    G claims pad decl axes prof stream fit
  obtain ⟨block,labels⟩ := bootScalars_of_arena a w alphabet blocks endRoom
  have sumRoom := columnSum_room a w endRoom
  have geoFit : physical.Fits w a.n (selectorWidth a.n a.K a.h) (pub 0).val := eq ▸ fit
  have plen : G.length ≤ raw.length := by
    simp only [raw,TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling,List.length_append,List.length_cons,List.length_replicate]; omega
  have bank : a.header.header < 2^w := by
    have b := fit.bank
    unfold Inputs.packetBase at b
    omega
  obtain ⟨loaded,bc⟩ := resident_inputs pub m (a.extension old) fresh G.length gates outputs width off ell
    a.header.d a.n a.header.blocks a.b a.h a.s pins.extension geoFit (by omega) block
  have powerFit : a.powerBase < 2^w := by have := (arenaExtents a).2.2; omega
  exact publicBoot_run pub mac r m a f.dst G claims pad decl (eq ▸ loaded) axes prof bc
    (pins.arenaOperand a old fresh G.length gates outputs width off ell rfl powerFit)
    pins.saved pins.copy frame stream alphabet endRoom labels fit room sumRoom

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublicationPins.lean
section

/-! # The signed scheduler's genuine boot operands on the profile memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM RoutingISA TeamContraction ProcessorSlots Packing
open RoutingISA.LocalRow RoutingOutputs
open private PinClear.read from OAI.Computability.BorderVNP.DiagonalPacketTallyBounds

variable {w d : ℕ} (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
    {f : BroadcastFrame} {A : AdviceLayout} {F : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {z : Bank w} {saved actual : Memory w}
    {bits : List Bool} (guess : ℕ → Bool)
local notation "L" => PacketOperands.layout (a.operands u slot packet)

/-- A real positive startup preserves all public scalar fields and every bit
of its parsed header on the selected pin. This holds for arbitrary payload
and padding outside the common header. -/
theorem signed_profile_pins (frame : (pub 0).val=a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, actual j=Pins.preparedMemory L guess saved (L).count j)
    (dst : f.dst=a.broadcastBase) (length : bits.length=a.header) :
    BootPins pub f packet.extension bits actual := by
  have inputs := profileRouteInputs_of_boot a u slot packet frame boot resident
  have extension := (resident_frames a u slot packet guess frame boot resident).2
  refine ⟨inputs.broadcast.1,inputs.broadcast.2.1,inputs.broadcast.2.2.2.2.2.2,extension,?_⟩
  intro i
  have bound : a.broadcastBase+a.header ≤ a.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  have fit : i.val < a.header := length ▸ i.isLt
  rw [dst]
  refine (resident _ (by omega)).trans ?_
  exact (PinClear.read (arena_pin_clear a u slot packet).2.2 guess saved i.val fit).trans (dst ▸ boot.header i)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
