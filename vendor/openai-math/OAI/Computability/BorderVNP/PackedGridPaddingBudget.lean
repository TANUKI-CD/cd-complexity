-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.PrivatePlacementProof
import OAI.Computability.BorderVNP.CubeTeamOwnedGeometryWords
import OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
import OAI.Computability.BorderVNP.CubeISALengthScan
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.CubeSharedRowsEmission
import OAI.Computability.BorderVNP.CubeISAOwnedScan
import OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
import OAI.Computability.BorderVNP.PackedBottomGridBank
import OAI.Computability.BorderVNP.DiagonalReportOrder
import OAI.Computability.BorderVNP.CellSparseExteriorNative
import OAI.Computability.BorderVNP.RoutingISATypedBudget
import OAI.Computability.BorderVNP.CubeLabelNative
import OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
import OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import Mathlib.Data.List.OfFn
import OAI.Computability.BorderVNP.GeometryAdvicePrepare
import OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
import OAI.Computability.BorderVNP.PackedGridPadding

-- OAI/Computability/BorderVNP/RoutingISASignedAssembly.lean
section

/-!
# Signed evaluation using the public rows, routed bits and owned cell tasks

The public part computes its labels from the actual delivered rows, installs
and decodes the true broadcast declaration, checks its least coordinate and
its load budget, and constructs all destination banks and routed lists.
The local part checks the real packet and singleton padding, writes the
original cable ends to the host cells, prepares their compact private tasks,
and reads only the accepted report and packet bits into the residue tally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Reconstruct the publicly encoded epoch and determine each private
description's concrete slot in its final receiving cell. -/
def epochPlacement : Code := .seq GeometryAdvice.reconstruct PrivatePlacement.program

/-- Complete public group scheduling, followed by the physical literal and
shared-range output tables consumed by `route`. The selector code width
and dimension are fixed parameters of the cube identity. -/
def scheduleGroups (n selectorBits : ℕ) : Code := .block [
  LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n selectorBits, HeaderDecode.program, CubeLengths.minimum,
  GroupWeights.checkedSchedule, CellBanks.install, PairDirectory.directory,
  Transmission.DataWriter.program, SharedRows.program]

/-- The native preparation before the last seven-word typed initializer. Every
true exterior, report, bucket and supplemental task operand is established here. -/
noncomputable def signedInputPrefix {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : List Code := [
  CubeConstants.install id, ownedGroups, Padding.verify, HostScatter.program, Packing.BundleDirectory.program,
  CellControlRows.program, DiagonalTallyCellReports.prepareCellReports, FragmentRows.program,
  FragmentBucket.program, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- Install the physical sparse inputs and publish the compact typed bursts for the
private calls. -/
noncomputable def signedInputs {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code := .block (signedInputPrefix id ownedGroups ++ [TypedBatch.entry])

/-- The typed initializer starts from exactly the state produced by the fragment,
supplement and sparse exterior writers. The split preserves every actual event. -/
theorem signedInputs_split {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) (ownedGroups : Code)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank mem es z mz} :
    Runs pub mac (signedInputs id ownedGroups) bank mem es z mz ↔
      Runs pub mac (.seq (.block (signedInputPrefix id ownedGroups)) TypedBatch.entry) bank mem es z mz :=
  Runs.block_append_iff (a := signedInputPrefix id ownedGroups) (b := [TypedBatch.entry])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- After the private calls, derive the actual cube position IDs, append
those increments, align the counters at a length-only address, allocate
the counter arrays, materialize all occurrences
and initialize the fresh counters. `evaluate` next runs the fixed tally
aggregation and invokes the matrix entry reader on team zero. -/
def signedOccurrences : Code := .block [
  DiagonalTallyPacketEmit.producePacketIDs, DiagonalTallyCubeSuffix.appendCubeOperands,
  DiagonalTallyRAM.alignTallies, DiagonalTallyRAM.allocateTallies, DiagonalTallyRAM.prepareTallies]

/-- Assemble the signed evaluator from its fixed cube format and the code
scanning assigned packet and singleton blocks on each owned group. -/
noncomputable def signedAssembly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code :=
  assemble ExtendedFrame.install epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id ownedGroups) signedOccurrences

private theorem header_returns (n bits : ℕ) : (CubeHeaderInstall.install n bits).withoutAccept = true := by
  have rep (op : VPVNP.BurstRAM.PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).withoutAccept = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.withoutAccept, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.withoutAccept,
    rep,show CubeHeaderInstall.setup.withoutAccept = true by decide,
    show HeaderInstall.width.withoutAccept = true by decide,
    show CubeHeaderInstall.nextWidth.withoutAccept = true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).withoutAccept = true by decide,Bool.and_self]

/-- The entire schedule returns to its caller on each admitted group table. -/
theorem scheduleGroups_returns (n bits : ℕ) : (scheduleGroups n bits).withoutAccept=true := by
  simp only [scheduleGroups,Code.block,Code.withoutAccept,header_returns,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,
    show NativeIntervals.prepare.withoutAccept=true by decide,show CubePowers.install.withoutAccept=true by decide,
    show HeaderDecode.program.withoutAccept=true by decide,show CubeLengths.minimum.withoutAccept=true by decide,
    show GroupWeights.checkedSchedule.withoutAccept=true by decide,show CellBanks.install.withoutAccept=true by decide,
    show PairDirectory.directory.withoutAccept=true by decide,show Transmission.DataWriter.program.withoutAccept=true by decide,
    show SharedRows.program.withoutAccept=true by decide,Bool.and_self]

/-- The compact cell inputs and their reported counts are prepared before private dispatch. -/
theorem signedInputs_returns {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) {ownedGroups : Code}
  (hg : ownedGroups.withoutAccept = true) : (signedInputs id ownedGroups).withoutAccept=true := by
  simp only [signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned id).2,hg,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,
    show DiagonalTallyCellReports.prepareCellReports.withoutAccept=true by decide,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show CellControlRows.program.withoutAccept=true by decide,show TypedTaskBuilder.program.withoutAccept=true by decide,
    show CellPacket.Supplement.Batch.entry.withoutAccept=true by decide,show TypedBatch.entry.withoutAccept=true by decide,
    show FragmentRows.program.withoutAccept=true by decide,show FragmentBucket.program.withoutAccept=true by decide,
    show SparseExterior.prepare.withoutAccept=true by decide,
    Bool.and_self]

/-- The native table accepts at its final instruction exactly when all the
linked scans return normally on the actual memory and choice tape. -/
theorem signedAssembly_execute_iff {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {ownedGroups : Code}
    (hg : ownedGroups.withoutAccept=true) {bank : Bank w} {m bits es} :
    let c := signedAssembly id ownedGroups
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c bank m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  exact execute_iff (by decide) (by decide) (scheduleGroups_returns ..) (signedInputs_returns id hg) (by decide)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedCube.lean
section

/-! # Using the ordered global reservations for the native lookup and cube suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

/-- Concrete selected-ID producer frame. The previously generated physical triples and
fixed recipes are read in place, while the two generated output arrays use the fresh arena. -/
def AfterTasks.packetFrame (a : AfterTasks) (count triples recipes zeroAddr oneAddr vertices : ℕ) : Frame :=
  ⟨count,triples,recipes,a.lookupRefs,a.lookupRows,zeroAddr,oneAddr,a.bound.cubeWidth,vertices⟩

/-- The generated lookup data and result words fit and have the ordering needed by the actual
lookup instructions. They also end below all persistent packed cell metadata. -/
theorem AfterTasks.lookup_separated (a : AfterTasks) {count : ℕ} (hv : count ≤ a.bound.vertices) :
    a.lookupRows+2*count ≤ a.lookupRefs ∧ a.lookupRefs+count*a.bound.cubeWidth ≤ a.ids ∧
    a.ids+count<a.packed ∧ a.packed<a.refs ∧ a.refs<a.descriptors ∧ a.descriptors<a.fresh := by
  have mul := Nat.mul_le_mul_right a.bound.cubeWidth hv
  simp only [lookupRows,lookupRefs,ids,packed,refs,descriptors,fresh]
  omega

/-- Every actual row and reference produced by the compiled cube lookup is within
the allocated finite table. The argument uses the real selected vertices and the
physical packet-relative addresses encoded by their recipes. -/
theorem AfterTasks.packetFits {w n b h K s : ℕ} (a : AfterTasks) (count triples recipes zeroAddr oneAddr dir : ℕ)
    (m : ℕ → ℕ) (vs : Fin count → Visit n b h K s) (countBound : count ≤ a.bound.vertices)
    (frameBelow : dir+85 ≤ a.start) (tripleBelow : triples+3*a.bound.vertices ≤ a.start)
    (recipeBelow : recipes+Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))*a.bound.cubeWidth ≤ a.start)
    (slices : Fintype.card (Selector n K h)*Fintype.card (Vertex (n+1))<2^w) (room : a.fresh<2^w)
    (hr : (a.packetFrame count triples recipes zeroAddr oneAddr (Fintype.card (Vertex (n+1)))).recipeAt m n b h K s)
    (ht : ∀ i, (vs i).tripleAt m (triples+3*i.val))
    (old : ∀ i, ∀ r∈recipe (vs i).selector (vs i).vertex b s, r.address (vs i).base zeroAddr oneAddr<a.start) :
    (a.packetFrame count triples recipes zeroAddr oneAddr (Fintype.card (Vertex (n+1)))).Fits m w dir := by
  let V := Fintype.card (Vertex (n+1))
  let S := Fintype.card (Selector n K h)
  let f := a.packetFrame count triples recipes zeroAddr oneAddr V
  change f.Fits m w dir
  obtain ⟨sep,out,idEnd,packEnd,refEnd,descEnd⟩ := a.lookup_separated countBound
  have rowBound (i : Fin count) : m (triples+3*i.val+1)*V+m (triples+3*i.val+2)<S*V := by
    obtain ⟨_,hu,hv⟩ := ht i
    rw [hu,hv]
    have su := (selectorOrder n K h (vs i).selector).isLt
    have vv := (vertexOrder _ (vs i).vertex).isLt
    change _<S at su
    change _<V at vv
    have prod := Nat.mul_le_mul_right V (Nat.succ_le_of_lt su)
    rw [Nat.succ_mul] at prod
    omega
  refine ⟨frameBelow,?_,?_,sep,?_,?_,?_⟩
  · change triples+3*count ≤ a.start
    omega
  · intro i hi j hj
    let row := m (triples+3*i+1)*V+m (triples+3*i+2)
    have hrow : row<S*V := rowBound ⟨i,hi⟩
    have mul := Nat.mul_le_mul_right a.bound.cubeWidth (Nat.succ_le_of_lt hrow)
    rw [Nat.succ_mul] at mul
    change j<a.bound.cubeWidth at hj
    change recipes+row*a.bound.cubeWidth+j<a.start
    change recipes+S*V*a.bound.cubeWidth ≤ a.start at recipeBelow
    omega
  · change a.lookupRefs+count*a.bound.cubeWidth<2^w
    omega
  · intro k hk
    change k<count*f.width at hk
    have pos : 0<f.width := by
      by_contra! bad
      have eq : f.width=0 := by omega
      simp [eq] at hk
    let i : Fin count := ⟨k/f.width,(Nat.div_lt_iff_lt_mul pos).mpr hk⟩
    have j := Nat.mod_lt k pos
    have decomp : i.val*f.width+k%f.width=k := Nat.div_add_mod' _ _
    rw [← decomp,(vs i).generatedRef f m i.val hr (ht i) j]
    apply lt_trans (old i _ (List.getElem_mem ..))
    change a.lookupRows<2^w
    omega
  · intro i hi
    exact (rowBound ⟨i,hi⟩).trans slices

/-- Concrete cube suffix shares the descriptor base with the true earlier cell operands. -/
def AfterTasks.suffixFrame (a : AfterTasks) (prior count zeroAddr parameters : ℕ) :
    DiagonalTallyCubeSuffix.Frame := ⟨prior,count,a.descriptors,a.ids,zeroAddr,parameters⟩

/-- The real suffix has space for every emitted row and cannot touch the selected ID bank. -/
theorem AfterTasks.suffix_room (a : AfterTasks) {prior count : ℕ}
    (hp : prior ≤ a.bound.cells*a.bound.gadgets+a.bound.uses) (hc : count ≤ a.bound.vertices)
    (zeroAddr parameters : ℕ) :
    let f := a.suffixFrame prior count zeroAddr parameters
    f.start+5*count<a.fresh ∧ f.ids+count<f.start := by
  intro f
  obtain ⟨_,_,ids,p,r,_⟩ := a.lookup_separated hc
  change a.descriptors+5*prior+5*count<a.fresh ∧ a.ids+count<a.descriptors+5*prior
  rw [AfterTasks.fresh,Bounds.operands]
  omega

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedReportFrame.lean
section

/-! # Installing and consuming the concrete report and lookup pointer fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

open VPVNP.BurstRAM RoutingISA DiagonalTallyCellReports

/-- The genuine owned-cell scanner layout for the two scratch partitions. -/
def reportLayout (pre : BeforeTasks) (post : AfterTasks) (frame control h H body zeroAddr : ℕ) : ReportLayout :=
  ⟨frame,control,pre.six,pre.bundleTable,h,post.bound.gadgets,post.bound.countWidth,H,body,zeroAddr,
    pre.tailWidths,pre.supplement,pre.bound.supplementStride,pre.counters⟩

/-- The initial scan always writes to the first free words of the three reserved report banks. -/
def AfterTasks.reportCursor (a : AfterTasks) : ReportCursor := ⟨a.packed,a.descriptors,a.refs,0⟩

/-- The report program reads exactly the concrete control values installed from length-only
parameters and the genuine owned count emitted by the independent header scan. -/
theorem report_seed (pre : BeforeTasks) (post : AfterTasks) (frame control h H body zeroAddr owned : ℕ)
    (m previous : ℕ → ℕ)
    (p92 : m (frame+92)=control) (p90 : m (frame+90)=owned) (p95 : m (frame+95)=h)
    (p81 : m (frame+81)=zeroAddr) (p44 : m (frame+44)=post.frameFields previous 44)
    (ctl : ∀ i < 28, m (control+i)=post.controls H body (pre.controls previous) i) :
    (reportLayout pre post frame control h H body zeroAddr).seed post.reportCursor owned m :=
  ⟨p92,p90,p95,p81,p44,ctl 17 (by decide),ctl 19 (by decide),ctl 22 (by decide),
    ctl 23 (by decide),ctl 24 (by decide),ctl 25 (by decide),ctl 26 (by decide),ctl 27 (by decide)⟩

/-- Reconstruct the concrete lookup frame from the initialized dynamic pointers and the
earlier producer's true owned count and triples base. The static finite tables and literal
words have the same addresses across all processor inputs. -/
theorem AfterTasks.packet_resident (a : AfterTasks) (pub : Arg → ℕ) (m previous : ℕ → ℕ)
    (count triples recipes zeroAddr oneAddr vertices : ℕ)
    (p46 : m (pub 0+46)=count) (p78 : m (pub 0+78)=triples) (p79 : m (pub 0+79)=recipes)
    (p80 : m (pub 0+80)=a.frameFields previous 80) (p45 : m (pub 0+45)=a.frameFields previous 45)
    (p81 : m (pub 0+81)=zeroAddr) (p82 : m (pub 0+82)=oneAddr)
    (p83 : m (pub 0+83)=a.bound.cubeWidth) (p84 : m (pub 0+84)=vertices) :
    (a.packetFrame count triples recipes zeroAddr oneAddr vertices).resident pub m :=
  ⟨p46,p78,p79,p80,p45,p81,p82,p83,p84⟩

/-- The right-aligned subtotal start installed in frame 34 is the exact endpoint needed by the
count-dependent native aligner, including counts strictly below the length ceiling. -/
theorem AfterTasks.aligned_seed {w : ℕ} (a : AfterTasks) (pub : Arg → Word w) (m : Memory w)
    (raw dim teams team width count : ℕ) (hc : count ≤ a.bound.operands)
    (p33 : (m ((pub 0).val+33)).val=dim) (p34 : (m ((pub 0).val+34)).val=a.localBase)
    (p35 : (m ((pub 0).val+35)).val=count) (p36 : (m ((pub 0).val+36)).val=raw)
    (p38 : (m ((pub 0).val+38)).val=teams) (p39 : (m ((pub 0).val+39)).val=team)
    (p40 : (m ((pub 0).val+40)).val=width) (p44 : (m ((pub 0).val+44)).val=a.descriptors)
    (p101 : (m ((pub 0).val+101)).val=w) :
    (a.arenaFor count raw dim teams team width).alignedSeed pub m a.descriptors := by
  have bound : 2*count ≤ a.localBase := by unfold localBase; omega
  refine ⟨p33,?_,p35,p36,p38,p39,p40,p44,p101⟩
  change (m ((pub 0).val+34)).val=a.localBase-2*count+2*count
  rwa [Nat.sub_add_cancel bound]

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyCubeOperands.lean
section

/-! # Materializer inputs after the selected cube ID suffix is appended -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyRAM DiagonalTallyCellReports
open private supplied_unchanged from OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun

/-- Actual source words reached by a prepared list lie below its declared exclusive bound. -/
theorem reads_below {w : ℕ} (m : Memory w) (limit p : ℕ) (os : List Operand)
    (valid : supplied m limit p os) (j : ℕ) (read : operandReads p os j) : j<limit := by
  induction os generalizing p with
  | nil => exact False.elim read
  | cons o os ih =>
    obtain ⟨hp,ho,_,_,ht⟩ := valid
    obtain ⟨off,place,digits,refs⟩ := ho
    rcases read with h | h | h | h | ⟨r,hr,eq⟩ | h
    · omega
    · simpa [h] using off
    · simpa [h] using place
    · omega
    · exact eq ▸ refs r hr
    · exact ih (p+5) ht h

/-- Concatenation of consecutive, physically validated descriptor arrays. -/
theorem supplied_append {w : ℕ} (m : Memory w) (limit p : ℕ) (xs ys : List Operand)
    (hx : supplied m limit p xs) (hy : supplied m limit (p+5*xs.length) ys) :
    supplied m limit p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa using hy
  | cons x xs ih =>
    obtain ⟨a,b,c,d,t⟩ := hx
    refine ⟨a,b,c,d,ih (p+5) t ?_⟩
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hy

/-- The one-unit operands for the actual sequence of selected table IDs. -/
def Frame.packetOperands (f : Frame) (dir trueAddr : ℕ) (ids : Fin f.count → ℕ) :=
  List.ofFn fun i => packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)

/-- The genuine suffix write updates the total count and supplies all the cell and cube operands
together. The earlier cell descriptors and their named source words remain readable. -/
theorem Frame.supplied_after_append {w : ℕ} (f : Frame) (m mt : Memory w)
    (dir limit trueAddr : ℕ) (cells : List Operand) (ids : Fin f.count → ℕ)
    (image : readings mt=f.image dir (readings m)) (length : cells.length=f.prior)
    (old : supplied m f.start f.descriptors cells)
    (noCountRead : ∀ a, operandReads f.descriptors cells a → a≠dir+35)
    (dirRoom : dir+95<f.start) (idStart : dir+35<f.ids) (idRoom : f.ids+f.count ≤ f.start)
    (zeroRoom : f.zeroAddr<f.start) (trueRoom : trueAddr<f.start)
    (zeroFrame : f.zeroAddr≠dir+35) (trueFrame : trueAddr≠dir+35)
    (literalPtr : (m (dir+82)).val=trueAddr) (zeroValue : (m f.zeroAddr).val=0) (trueValue : (m trueAddr).val=1)
    (selected : ∀ i : Fin f.count,(m (f.ids+i.val)).val=ids i)
    (rowRoom : f.start+5*f.count ≤ limit) (coordFit : ∀ i, f.parameters+ids i<2^w)
    (wpos : 0<w) :
    supplied mt limit f.descriptors (cells++f.packetOperands dir trueAddr ids) ∧
      (mt (dir+35)).val=cells.length+(f.packetOperands dir trueAddr ids).length := by
  have old' := supplied_unchanged m mt f.descriptors f.start cells old (by
    intro j hj
    apply Fin.ext
    change readings mt j=readings m j
    rw [image,f.image_before _ _ (reads_below m f.start f.descriptors cells old j hj) (noCountRead j hj)])
  have each (i : Fin f.count) :
      (packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)).resident mt
        (f.start+5*i.val) := by
    rw [← selected i]
    exact f.packetOperand_resident dir m mt image i.val i.isLt dirRoom idRoom zeroRoom trueAddr
      trueRoom (by omega) zeroFrame trueFrame literalPtr zeroValue trueValue
  have res := residents_ofFn mt f.start _ each
  have lim : f.start ≤ limit := by omega
  have new : supplied mt limit f.start (f.packetOperands dir trueAddr ids) := by
    apply supplied_of_residents mt f.start limit _ res (by simpa [packetOperands] using rowRoom)
    intro o ho
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
    constructor
    · simp only [Operand.before,packetOperand,List.length_cons,List.length_nil,Nat.zero_add,
        List.mem_singleton,forall_eq]
      have hi := i.isLt
      omega
    · rw [Operand.fits,packetOperand_pair]
      refine ⟨coordFit i,wpos,?_⟩
      change 1<2^w
      exact Nat.one_lt_two_pow wpos.ne'
  refine ⟨supplied_append mt limit f.descriptors cells _ (supplied_mono mt lim _ _ old') ?_,?_⟩
  · simpa only [length,Frame.start] using new
  · change readings mt (dir+35)=_
    rw [image]
    simp [Frame.image,length,packetOperands]

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedCellSource.lean
section

/-! # Reading the native sparse input stream from its actual physical allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyAllocation

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The first address following the genuine compact cell descriptor stream. -/
def cellEnd {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) := q.descriptors+5*(cellOperands cs q).length

theorem cellEnd_fold {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cs.foldl (fun a c => c.after a) q).descriptors=cellEnd cs q := by
  induction cs generalizing q with
  | nil => simp [cellEnd,cellOperands]
  | cons c cs ih =>
    simp [cellEnd,cellOperands,List.foldl_cons,ih,c.after_descriptors,Nat.mul_add,Nat.add_assoc]

/-- The literal and the finite cube tables between the host receiving banks and the
pre-task scratch are untouched by every actual report store. -/
theorem ReportAllocation.fixedWord (h : ReportAllocation pre post banks l cs q)
    (z : ℕ) (lower : banks.bankStart+banks.cells*banks.stride ≤ z) (to_ : z<pre.start) :
    ∀ s∈prepareWrites cs q,z<s.address ∨ s.address+s.data.length ≤ z := by
  intro s hs
  rw [prepareWrites,List.mem_append] at hs
  rcases hs with hw|last
  · rcases cellWrites_range cs q s hw with stream|⟨c,hc,cell⟩
    · have pp : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
      have rr : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
      have dd : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
      have ss : post.start ≤ post.packed := by
        simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
      have e := h.preBefore
      simp only [cursorRange,ReportWrite.within,h.initial] at stream
      omega
    · obtain ⟨base,room⟩ := h.receiving c hc
      have num : c.number<banks.cells := h.bankNumber c hc
      have bound := Nat.mul_le_mul_right banks.stride num
      rw [Nat.succ_mul] at bound
      have s₁ : pre.start ≤ pre.supplement := Nat.le_add_right ..
      have s₂ : pre.supplement ≤ pre.counters := Nat.le_add_right ..
      simp only [cellRange,ReportWrite.within,base,CellBanks.Layout.bank,h.widths,BeforeTasks.tailWidths,
        h.supplement,h.counters] at cell
      omega
  · obtain rfl := List.mem_singleton.mp last
    right
    have earlier := h.frameBefore
    simp
    omega

/-- Any actual cell operand word is past the frame, outside the typed-task windows and
cube-ID outputs, and strictly below the first word of the subsequently appended cube suffix. -/
theorem ReportAllocation.read_extent (h : ReportAllocation pre post banks l cs q)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    {a : ℕ} (read : operandReads q.descriptors (cellOperands cs q) a) :
    banks.bankStart ≤ a ∧ (a<pre.merged ∨ post.packed ≤ a) ∧ a<cellEnd cs q := by
  have p₁ : pre.start ≤ pre.merged := by
    simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  have p₂ : pre.merged ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have p₃ : post.start ≤ post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,
      AfterTasks.lookupRows]; omega
  have p₄ : post.descriptors ≤ cellEnd cs q := by simp [cellEnd,h.initial]
  have between := h.preBefore
  rcases cell_reads_covered cs q a read with ⟨s,hs,lo,hi⟩|rfl
  · have before := h.aboveBankStart s hs
    have middle := h.outsideMiddle s hs
    have end_ := h.write_zone s hs
    rw [cellEnd_fold] at end_
    omega
  · omega

/-- Immediately after real report preparation, the entire consecutive input is valid up
to its own first unused descriptor address. Only the actual immutable field and place
bounds enter the calculation of shifted increments. -/
theorem ReportAllocation.supplied (h : ReportAllocation pre post banks l cs q)
    {w : ℕ} (m mt : Memory w)
    (image : readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (zero : (m l.zeroAddr).val=0) (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs,∀ b∈c.bundles,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    DiagonalTallyMaterialize.supplied mt (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  obtain ⟨_,refs,_⟩ := h.ends
  have desc : post.descriptors ≤ cellEnd cs q := by simp [cellEnd,h.initial]
  have before := before_of_read_extent cs q (cellEnd cs q) (fun _ r => (h.read_extent zeroLo zeroHi r).2.2)
    (refs.le.trans desc)
  exact supplied_after_prepare cs q m mt _ image h.prepareWrites_pairwise zero (h.fixedWord l.zeroAddr zeroLo zeroHi)
    le_rfl (fun o mem => ⟨before o mem,cell_fits cs q w wpos dim width source o mem⟩)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportChoices.lean
section

/-! # Coordinates for the complete native stream of checked cell reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Consecutive bits of an arbitrary native guess tape. -/
def reportSlice (a : ℕ → Bool) (p n : ℕ) := List.ofFn fun i : Fin n => a (p+i.val)

private theorem slice_append (a : ℕ → Bool) (p n m : ℕ) :
    reportSlice a p n ++ reportSlice a (p+n) m=reportSlice a p (n+m) := by
  simp [reportSlice,List.ofFn_add,Nat.add_assoc]

/-- Replace only the guessed use bits of an immutable bottom site. -/
def ReportBundle.withTape (b : ReportBundle) (a : ℕ → Bool) (p : ℕ) : ReportBundle :=
  {b with uses := fun i => a (p+i.val)}

/-- Copy every site header and one-copy payload, assigning its actual expanded number
of consecutive native choice bits. -/
def tapeBundles (a : ℕ → Bool) : ℕ → List ReportBundle → List ReportBundle
  | _,[] => []
  | p,b::bs => b.withTape a p :: tapeBundles a (p+b.useCount) bs

@[simp] theorem tapeBundles_length (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).length=bs.length := by
  induction bs generalizing p <;> simp [tapeBundles, *]

@[simp] theorem tapeBundles_useCount (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).map ReportBundle.useCount=bs.map ReportBundle.useCount := by
  induction bs generalizing p <;> simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount, *]

theorem tapeBundles_bits (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=
      reportSlice a p (bs.map ReportBundle.useCount).sum := by
  induction bs generalizing p with
  | nil => simp [tapeBundles,reportSlice]
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons,ih,List.map_cons,List.sum_cons]
    exact slice_append ..

/-- Row-major gadget fields, followed by the true retained sites' expanded flags. -/
def ReportCell.withTape {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) : ReportCell l :=
  {c with counts := fun g j => a (p+(g.val*l.countWidth+j.val)),
          bundles := tapeBundles a (p+l.gadgets*l.countWidth) c.bundles}

@[simp] theorem ReportCell.withTape_tailWidth {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).tailWidth=c.tailWidth := by simp [tailWidth,withTape]

@[simp] theorem ReportCell.withTape_headerWords {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).headerWords=c.headerWords := by simp [headerWords,withTape]

theorem ReportCell.withTape_bits {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).bits=reportSlice a p c.tailWidth := by
  simp only [bits,withTape,tapeBundles_bits,tailWidth]
  rw [← slice_append]
  exact congrArg (fun xs => xs++_) (List.ofFn_mul (fun i : Fin (l.gadgets*l.countWidth) => a (p+i.val))).symm

/-- Decode the complete native choice tape against the true ordered physical cells. -/
def tapeCells {l : ReportLayout} (a : ℕ → Bool) : ℕ → List (ReportCell l) → List (ReportCell l)
  | _,[] => []
  | p,c::cs => c.withTape a p :: tapeCells a (p+c.tailWidth) cs

@[simp] theorem tapeCells_length {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) :
    (tapeCells a p cs).length=cs.length := by
  induction cs generalizing p <;> simp [tapeCells, *]

theorem tapeCells_bits {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) :
    reportBits (tapeCells a p cs)=reportSlice a p (reportBits cs).length := by
  induction cs generalizing p with
  | nil => simp [reportBits,tapeCells,reportSlice]
  | cons c cs ih =>
    change (c.withTape a p).bits++reportBits (tapeCells a (p+c.tailWidth) cs)=_
    rw [c.withTape_bits,ih]
    simp only [reportBits,List.flatMap_cons,List.length_append,c.bits_length]
    exact slice_append ..

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyReportChoiceCover.lean
section

/-! # Exhausting every native path of the sparse cell report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Every terminating native path has exactly the prescribed shape of choices, writes
the count and use bits from that very tape, and pays the sparse stage clock. The
arithmetic input condition is evaluated for each possible report tape. -/
theorem prepareCellReports_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m))
    {es t mt} (run : Runs pub mac prepareCellReports s m es t mt) :
    ∃ a : ℕ → Bool, let rows := tapeCells a 0 cs
      TraceOK es (reportBits rows) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  let n := (reportBits cs).length
  let stream := es.flatMap TeamRAM.Event.choices++List.replicate n false
  let a : ℕ → Bool := fun i => stream[i]?.getD false
  have long : n ≤ stream.length := by simp [stream]
  have exactBits : reportBits (tapeCells a 0 cs)=stream.take n := by
    rw [tapeCells_bits]
    apply List.ext_getElem
    · simp [reportSlice,n,long]
    · intro i hi hj
      have fit : i<stream.length := by simp [reportSlice] at hi; omega
      simp [reportSlice,a,fit]
  obtain ⟨fs,u,mu,r,tr,cost,mem⟩ := prepareCellReports_runs pub mac s m l (tapeCells a 0 cs) q description
    fp zero (by simpa using seed) frame ctl (by simpa using headerRoom) raw (input a)
  have same : es.flatMap TeamRAM.Event.choices++List.replicate n false=fs.flatMap TeamRAM.Event.choices++stream.drop n := by
    rw [tr.2.1,exactBits,List.take_append_drop]
  obtain ⟨rfl,_,rfl⟩ := unique_returns (c := prepareCellReports) (by decide) run r same
  exact ⟨a,tr,cost,mem⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepReports.lean
section

/-! # The finite report tape of a native owned-cell traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w : ℕ} {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Chronological gadget count digits and expanded use flags on the actual owned cells. -/
abbrev ReportTape (cs : List (ReportCell l)) := Fin (reportBits cs).length → Bool

/-- Decode only the finite stream consumed by the stage into the physically ordered cells. -/
def cellsOfTape (cs : List (ReportCell l)) (tape : ReportTape cs) :=
  tapeCells (fun i => if h : i < (reportBits cs).length then tape ⟨i,h⟩ else false) 0 cs

@[simp] theorem cellsOfTape_bits (cs : List (ReportCell l)) (tape : ReportTape cs) :
    reportBits (cellsOfTape cs tape)=List.ofFn tape := by
  rw [cellsOfTape,tapeCells_bits]
  simp [reportSlice]

/-- Physical conditions at the entry of the compiled stage. The recursive input
condition concerns only actual addresses, stored literals and numerical room. -/
structure PreparedReportInput (pub : Arg → Word w) (m : Memory w) (cs : List (ReportCell l))
    (q : ReportCursor) (description : ℕ) : Prop where
  framePointer : (pub 0).val=l.frame
  first : q.prior=0
  seeded : l.seed q cs.length (readings m)
  frameRoom : l.frame+95<2^w
  controlRoom : l.control+27<2^w
  headerRoom : l.headers+6*cs.length<2^w
  rawRoom : l.fieldWidth+l.bodyCap<2^w
  inputs : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m)

variable {m : Memory w} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- Given a tape, the report stage has a native return whose post-memory contains
the exact guess words, sidecar bindings, physical operand arrays and their count. -/
theorem exists_reportReturn (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (tape : ReportTape cs) :
    ∃ x : Returns prepareCellReports pub mac s m, let rows := cellsOfTape cs tape
      TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  obtain ⟨es,t,mt,r,tr,cost,image⟩ := prepareCellReports_runs pub mac s m l (cellsOfTape cs tape) q description
    seed.framePointer seed.first (by simpa [cellsOfTape] using seed.seeded) seed.frameRoom seed.controlRoom
    (by simpa [cellsOfTape] using seed.headerRoom) seed.rawRoom (seed.inputs _)
  exact ⟨⟨(es,t,mt),r⟩,by simpa only [cellsOfTape_bits] using tr,cost,image⟩

/-- The equivalence includes every native return, with its own chronological event
sequence, final register bank and shared memory. It works for an empty owner too. -/
noncomputable def reportReturnEquiv (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) : ReportTape cs ≃ Returns prepareCellReports pub mac s m := by
  apply Equiv.ofBijective (fun tape => (exists_reportReturn seed mac s tape).choose)
  constructor
  · intro a b same
    have ha := (exists_reportReturn seed mac s a).choose_spec.1.2.1
    have hb := (exists_reportReturn seed mac s b).choose_spec.1.2.1
    dsimp only at same
    rw [same] at ha
    exact List.ofFn_injective (ha.symm.trans hb)
  · intro x
    obtain ⟨a,tr,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description
      seed.framePointer seed.first seed.seeded seed.frameRoom seed.controlRoom seed.headerRoom seed.rawRoom
      seed.inputs x.property
    let tape : ReportTape cs := fun i => a i.val
    have bits : reportBits (tapeCells a 0 cs)=List.ofFn tape := by simp [tape,tapeCells_bits,reportSlice]
    let y := (exists_reportReturn seed mac s tape).choose
    have same := prepareCellReports_unique y.property x.property
      ((exists_reportReturn seed mac s tape).choose_spec.1.2.1.trans (tr.2.1.trans bits).symm)
    exact ⟨tape,Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))⟩

/-- Exact choice stream, charged native work and post-memory of the forward bijection. -/
theorem reportReturnEquiv_spec (tape : ReportTape cs) :
    let x := reportReturnEquiv seed mac s tape
    let rows := cellsOfTape cs tape
    TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length :=
  (exists_reportReturn seed mac s tape).choose_spec

/-- Every finite report path has positive weight, with sparse work charged to its
owned cells, original site metadata, and actual expanded weighted occurrences. -/
theorem reportReturnEquiv_weight_cost (tape : ReportTape cs) :
    let x := reportReturnEquiv seed mac s tape
    let rows := cellsOfTape cs tape
    TeamContraction.pathWeight x.val.1 = 1 ∧
      traceCost x.val.1 ≤ 54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*rows.length+
        129*teamOriginal rows*(l.fieldWidth+1)+131*teamWeighted rows := by
  obtain ⟨tr,cost,_⟩ := reportReturnEquiv_spec seed mac s tape
  refine ⟨?_,cost.trans (prepare_sparse_charge ..)⟩
  apply List.prod_eq_one
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  simp [(tr.2.2 e he),TeamRAM.Sign.value]

/-- Recover the unique finite tape directly from the chronological choices of
any native return, including one obtained by cutting a longer evaluator trace. -/
theorem reportReturnEquiv_recover (x : Returns prepareCellReports pub mac s m) :
    x.val.1.flatMap TeamRAM.Event.choices=List.ofFn ((reportReturnEquiv seed mac s).symm x) := by
  have result := (reportReturnEquiv_spec seed mac s ((reportReturnEquiv seed mac s).symm x)).1.2.1
  simpa only [Equiv.apply_symm_apply] using result

/-- Finiteness of actual report paths follows from their prescribed finite choice count. -/
noncomputable abbrev reportReturnsFintype (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) : Fintype (Returns prepareCellReports pub mac s m) :=
  Fintype.ofEquiv _ (reportReturnEquiv seed mac s)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepReportRows.lean
section

/-! # Reindexing report returns by the actual cell count and use fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

private theorem redecodeBundles (a b : ℕ → Bool) (bs : List ReportBundle) (p r : ℕ) :
    tapeBundles a p (tapeBundles b r bs)=tapeBundles a p bs := by
  induction bs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount,ih]

private theorem redecodeCell {l : ReportLayout} (a b : ℕ → Bool) (c : ReportCell l) (p r : ℕ) :
    (c.withTape b r).withTape a p=c.withTape a p := by simp [ReportCell.withTape,redecodeBundles]

private theorem redecode {l : ReportLayout} (a b : ℕ → Bool) (cs : List (ReportCell l)) (p r : ℕ) :
    tapeCells a p (tapeCells b r cs)=tapeCells a p cs := by
  induction cs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeCells,redecodeCell,ih]

private theorem recoverBundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ)
    (eqBits : (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=bs.flatMap (fun b => List.ofFn b.uses)) :
    tapeBundles a p bs=bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons] at eqBits ⊢
    have split := List.append_inj eqBits (by simp [ReportBundle.withTape])
    have uses := List.ofFn_injective split.1
    have same : b.withTape a p=b := by
      cases b
      simp only [ReportBundle.withTape,ReportBundle.mk.injEq,true_and]
      exact heq_of_eq uses
    rw [same,ih _ split.2]

private theorem countFields_injective {n d : ℕ} :
    Function.Injective (fun f : Fin n → Fin d → Bool => (List.ofFn fun i => List.ofFn (f i)).flatten) := by
  induction n with
  | zero => intro f g _; funext i; exact i.elim0
  | succ n ih =>
    intro f g h
    simp only [List.ofFn_succ,List.flatten_cons] at h
    obtain ⟨head,tail⟩ := List.append_inj h (by simp)
    have same := ih tail
    funext i
    exact Fin.cases (List.ofFn_injective head) (fun j => congrFun same j) i

private theorem recoverCell {l : ReportLayout} (a : ℕ → Bool) (c : ReportCell l) (p : ℕ)
    (eqBits : (c.withTape a p).bits=c.bits) : c.withTape a p=c := by
  unfold ReportCell.bits at eqBits
  have split := List.append_inj eqBits (by simp [List.length_flatten,List.map_ofFn,Function.comp_def])
  have counts := countFields_injective split.1
  have bundles := recoverBundles a c.bundles _ split.2
  cases c
  simp only [ReportCell.withTape,ReportCell.mk.injEq,true_and] at counts ⊢
  exact ⟨bundles,counts⟩

private theorem recover {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    (eqBits : reportBits (tapeCells a p cs)=reportBits cs) : tapeCells a p cs=cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    change (c.withTape a p).bits ++ reportBits (tapeCells a (p+c.tailWidth) cs)=c.bits ++ reportBits cs at eqBits
    obtain ⟨head,tail⟩ := List.append_inj eqBits (by simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth])
    exact congrArg₂ List.cons (recoverCell a c p head) (ih _ tail)

/-- Clear the sampled gadget digits and use flags while retaining the ordered physical
cell headers, bundle geometry, original private factor strings and marked positions. -/
def eraseReportBits {l : ReportLayout} (cs : List (ReportCell l)) := tapeCells (fun _ => false) 0 cs

/-- Exactly the count and use assignments to this list of actual received cells. -/
abbrev ReportAssignments {l : ReportLayout} (cs : List (ReportCell l)) :=
  {rows : List (ReportCell l) // eraseReportBits rows=eraseReportBits cs}

/-- The native stream is bijective with all count-digit and expanded use fields on the
given immutable cells. There is one assignment per bit sequence even for zero-width
counts, unmarked bundles, empty site lists and an owner with no cells. -/
noncomputable def reportAssignmentEquiv {l : ReportLayout} (cs : List (ReportCell l)) :
    ReportTape cs ≃ ReportAssignments cs := by
  apply Equiv.ofBijective (fun tape => ⟨cellsOfTape cs tape,redecode ..⟩)
  constructor
  · intro a b eq
    have bits := congrArg (fun r : ReportAssignments cs => reportBits r.val) eq
    exact List.ofFn_injective (by simpa only [cellsOfTape_bits] using bits)
  · intro rows
    have len := congrArg (fun xs => (reportBits xs).length) rows.property
    simp only [eraseReportBits,tapeCells_bits,reportSlice,List.length_ofFn] at len
    let tape : ReportTape cs := fun i => (reportBits rows.val)[i.val]'(i.isLt.trans_eq len.symm)
    have bits : List.ofFn tape=reportBits rows.val := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro i hi hj; simp [tape]
    let a : ℕ → Bool := fun i => if h : i<(reportBits cs).length then tape ⟨i,h⟩ else false
    have aligned : cellsOfTape cs tape=tapeCells a 0 rows.val := by
      change tapeCells a 0 cs=_
      rw [← redecode a (fun _ => false) cs 0 0]
      change tapeCells a 0 (eraseReportBits cs)=_
      exact (congrArg (tapeCells a 0) rows.property.symm).trans (redecode ..)
    have restored := recover a rows.val 0 (by rw [←aligned,cellsOfTape_bits,bits])
    exact ⟨tape,Subtype.ext (aligned.trans restored)⟩

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w}

/-- Reindex the actual program return by its chronological, physically addressed report
cells. This keeps the supplied fields in the same representation used by tallying. -/
noncomputable def assignedReportReturnEquiv (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ReportAssignments cs ≃ Returns prepareCellReports pub mac s m :=
  (reportAssignmentEquiv cs).symm.trans (reportReturnEquiv seed mac s)

/-- The post-memory and chronological choice stream for an assignment use its own
gadget bits and marked-copy flags on the original rows. -/
theorem assignedReportReturnEquiv_spec (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (rows : ReportAssignments cs) :
    let x := assignedReportReturnEquiv seed mac s rows
    TraceOK x.val.1 (reportBits rows.val) x.val.1.length ∧
      readings x.val.2.2=Function.update (cellImages rows.val q (readings m))
        (l.frame+35) (cellOperands rows.val q).length := by
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have bits := (cellsOfTape_bits cs tape).symm
  obtain ⟨tr,_,image⟩ := reportReturnEquiv_spec seed mac s tape
  rw [bits,same] at tr
  rw [same] at image
  exact ⟨tr,image⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCellReportCountChoice.lean
section

/-! # The unique native little-endian count spelling in each physical report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse VPVNP.TapeWord VPVNP.BurstRAM
open private count_bits use_bits from OAI.Computability.BorderVNP.CellSparseExteriorSupplementalSources
open private word_eq_value from OAI.Computability.BorderVNP.DiagonalTallyCountChecked
open scoped Classical

private theorem bank_words (pre tail : List Bool) :
    literalBitsAt (fun i => (lookup (pre++tail) i).toNat) pre.length tail := by
  intro i
  have hi : i.val < tail.length := by simpa using i.isLt
  simp [lookup,List.head?_drop,hi]

/-- Actual bit-bank readback of the supplemental count and use choices,
separating the RAM array address from the index in the private assignment. -/
theorem ReportCell.bankRead {l : ReportLayout} (c : ReportCell l) (pre : List Bool) :
    (∀ g j, lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val) = c.counts g j) ∧
      useBitsAt (fun i => (lookup (pre++c.bits) i).toNat) (pre.length+l.gadgets*l.countWidth) c.bundles := by
  let m := fun i => (lookup (pre++c.bits) i).toNat
  have hh : literalBitsAt m pre.length c.bits := bank_words pre c.bits
  rw [literalBitsAt,ReportCell.bits,List.map_append] at hh
  refine ⟨fun g j => ?_,use_bits m _ _ ?_⟩
  · have b := count_bits m pre.length c.counts hh.left g j
    change (lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val)).toNat = (c.counts g j).toNat at b
    cases hv : lookup (pre++c.bits) (pre.length+g.val*l.countWidth+j.val) <;>
      cases hf : c.counts g j <;> simp [hv,hf] at b ⊢
  · simpa [literalBitsAt,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] using hh.right

/-- The unique count spelling for every ID, including IDs occurring zero times. -/
noncomputable def observationCounts (obs : List (Bool × Option ℕ)) (g d : ℕ) : Fin g → Fin d → Bool :=
  fun i => VPVNP.RAMSerialization.wordBits d ⟨(obs.filterMap Prod.snd).count i.val % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem count_value (obs : List (Bool × Option ℕ)) (g d : ℕ)
    (hfit : ∀ i : Fin g, (obs.filterMap Prod.snd).count i.val < 2^d) (i : Fin g) :
    value (List.ofFn (observationCounts obs g d i)) = (obs.filterMap Prod.snd).count i.val :=
  (value_wordBits ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt (hfit i))

/-- At a fixed local observation the actual native count check passes exactly
on its canonical finite-width spelling. Range-checking includes zero-valued
gadget rows. -/
theorem ReportCell.checkedCounts {l : ReportLayout} (c : ReportCell l) (pre : List Bool)
    (obs : List (Bool × Option ℕ)) (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth) :
    countsValid (lookup (pre++c.bits)) (countFields pre.length l.gadgets l.countWidth) obs ↔
      c.counts = observationCounts obs l.gadgets l.countWidth := by
  let fields := countFields pre.length l.gadgets l.countWidth
  have hlen : fields.length = l.gadgets := countFields_length ..
  have hd (i : Fin fields.length) : word (lookup (pre++c.bits)) fields[i] =
      value (List.ofFn (c.counts (Fin.cast hlen i))) := by
    have r : fields[i] = List.ofFn (fun j : Fin l.countWidth => pre.length+i.val*l.countWidth+j.val) := by
      change (List.ofFn (fun k : Fin l.gadgets => List.ofFn (fun j : Fin l.countWidth =>
        pre.length+k.val*l.countWidth+j.val)))[i.val] = _
      rw [List.getElem_ofFn]
    rw [r,word_eq_value,List.map_ofFn]
    exact congrArg value (congrArg List.ofFn (funext fun j => (c.bankRead pre).1 (Fin.cast hlen i) j))
  constructor
  · intro h
    funext i
    apply countBits_unique
    rw [count_value _ _ _ fit i]
    let z := Fin.cast hlen.symm i
    have eq := (hd z).symm.trans (h.2 z).symm
    have cast : Fin.cast hlen z = i := Fin.ext rfl
    rw [cast] at eq
    exact eq
  · intro h
    refine ⟨fun i hi => (range i hi).trans_eq hlen.symm,fun z => ?_⟩
    rw [hd z,h,count_value _ _ _ fit]
    rfl

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedInputsCell.lean
section

/-! # Persistence of the true grouped headers and opaque sites across owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA Packing.BottomReports

/-- The per-cell read controls installed in the original frame-92 directory. -/
structure ReportLayout.ScannerControls (l : ReportLayout) (m : ℕ → ℕ) : Prop where
  supplement : m (l.control+12)=l.supplement
  stride : m (l.control+13)=l.supplementStride
  counters : m (l.control+14)=l.counters
  widths : m (l.control+7)=l.tailWidths

/-- Original grouped six-word rows and the literal one-copy private strings. -/
structure ReportCell.Received {l : ReportLayout} (c : ReportCell l) (w description : ℕ) (m : ℕ → ℕ) : Prop where
  headers : CellPacket.WordsAt m (l.bundleTable+6*c.first) (c.bundles.flatMap fun b => b.header.words)
  sites : ∀ b ∈ c.bundles, b.delivered l description m ∧ b.SiteRoom l w description

/-- Bounds on an individual global cell's actual private assignment and public arenas.
All these refer to the static input, before traversing any owned cell. -/
structure ReportCell.ScanRoom {l : ReportLayout} (c : ReportCell l) (w description packed : ℕ) : Prop where
  bundleEnd : l.bundleTable+6*(c.first+c.bundles.length)<2^w
  external : c.external+c.supplied+c.tailWidth<2^w
  privateWires : c.privateWires+c.supplied+c.tailWidth<2^w
  supplement : l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ packed
  counterEnd : l.counters+2*c.number+1 < 2^w
  widthEnd : l.tailWidths+c.number < 2^w
  sites : ∀ b ∈ c.bundles, b.header.siteSlot+description ≤ packed

/-- Terminal cursors in the three global scratch streams. -/
structure CellScanRoom {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (w : ℕ) : Prop where
  packed : (cs.foldl (fun a c => c.after a) q).packed < q.refs
  refs : (cs.foldl (fun a c => c.after a) q).refs < q.descriptors
  descriptors : (cs.foldl (fun a c => c.after a) q).descriptors < 2^w
  prior : (cs.foldl (fun a c => c.after a) q).prior < 2^w

private theorem private_fold (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).privateUse=q.privateUse+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [ih,LocalReportCursor.advance,weightedCopies,Nat.add_assoc]

private theorem rows_fold_le (bs : List ReportBundle) (q : LocalReportCursor) (h : q.previousRows ≤ q.supplement) :
    (bs.foldl LocalReportCursor.advance q).previousRows ≤ (bs.foldl LocalReportCursor.advance q).supplement := by
  induction bs generalizing q with
  | nil => exact h
  | cons b bs ih => exact ih (q.advance b) (by simp only [LocalReportCursor.advance]; omega)

/-- Every native scanner input at its actual chronological memory image is determined by
the original owned rows, grouped bundle headers, private receipts and address reservations. -/
theorem cellInputs_of_received {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (w description p : ℕ) (original m : ℕ → ℕ) (live : ℕ → Prop)
    (read : ∀ a, live a → m a=original a) (clear : ReportReadsClear live (cellWrites cs q))
    (headers : CellPacket.WordsAt original p (cs.flatMap ReportCell.headerWords))
    (headerLive : ∀ i < 6*cs.length, live (p+i))
    (received : ∀ c ∈ cs, c.Received w description original)
    (sourceLive : ∀ c ∈ cs, (∀ i < 6*c.bundles.length, live (l.bundleTable+6*c.first+i)) ∧
      ∀ b ∈ c.bundles, ∀ j : Fin description, live (b.header.siteSlot+j.val))
    (controls : l.ScannerControls original) (ctlLive : ∀ j < 28, live (l.control+j))
    (controlEnd : l.control+27<2^w) (belowCounters : l.control+27<l.counters)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (headEnd : p+6*cs.length<2^w) (cellRoom : ∀ c ∈ cs, c.ScanRoom w description q.packed)
    (room : CellScanRoom cs q w) : cellInputs w description cs q p m := by
  induction cs generalizing q p m with
  | nil => trivial
  | cons c cs ih =>
    let e := cs.foldl (fun a c => c.after a) (c.after q)
    obtain ⟨ep,er,ed,en⟩ := room
    change e.packed < q.refs at ep
    change e.refs < q.descriptors at er
    change e.descriptors < 2^w at ed
    change e.prior < 2^w at en
    obtain ⟨dp,dr,dd⟩ := cell_after_fields c q
    obtain ⟨tep,ter,ted⟩ := cells_fold_fields cs (c.after q)
    have ten := cellOperands_count cs (c.after q)
    change e.packed=_ at tep
    change e.refs=_ at ter
    change e.descriptors=_ at ted
    change e.prior=_ at ten
    have cn : (c.after q).prior=q.prior+l.gadgets+weightedCopies c.bundles := by
      simp [c.after_prior,ReportCell.operands,bundleOperands_length,ReportCell.countFrame,Nat.add_assoc]
    have hlocal := c.global_end q
    have hpack := congrArg ReportCursor.packed hlocal
    have href := congrArg ReportCursor.refs hlocal
    have hdesc := congrArg ReportCursor.descriptors hlocal
    have hprior := congrArg ReportCursor.prior hlocal
    obtain ⟨_,_,_,hsupp⟩ := bundle_fold_fields c.bundles (c.localStart q)
    change (c.localEnd q).supplement=l.supplement+c.number*l.supplementStride+supplementWords c.bundles at hsupp
    have hprivate := private_fold c.bundles (c.localStart q)
    change (c.localEnd q).privateUse=c.privateWires+c.supplied+l.gadgets*l.countWidth+weightedCopies c.bundles at hprivate
    have hrows := rows_fold_le c.bundles (c.localStart q) (Nat.zero_le _)
    change (c.localEnd q).previousRows ≤ (c.localEnd q).supplement at hrows
    have ext := c.external_end q
    have tail : c.tailWidth=l.gadgets*l.countWidth+weightedCopies c.bundles := rfl
    have g := cellRoom c List.mem_cons_self
    obtain ⟨bh,ex,pr,sup,ce,we,raw⟩ := g
    obtain ⟨rows,sites⟩ := received c List.mem_cons_self
    obtain ⟨bhLive,rawLive⟩ := sourceLive c List.mem_cons_self
    simp only [List.flatMap_cons] at headers
    simp only [List.length_cons,Nat.mul_succ] at headEnd headerLive
    have hc := clear.sublist (ss := c.writes q) (fun _ h => List.mem_append_left _ h)
    have hprefix := hc.sublist (ss := operandWrites (c.countFrame q) .count ++
        bundleWrites l c.bundles (c.localStart q)) (fun _ h => List.mem_append_left _ h)
    have hcount := hprefix.sublist (ss := operandWrites (c.countFrame q) .count)
      (fun _ h => List.mem_append_left _ h)
    have countRead (a : ℕ) (ha : live a) : (c.countFrame q).image .count m a=original a := by
      rw [operandWrites_image,hcount.read _ ha,read a ha]
    have prefixRead (j : ℕ) (hj : j<28) : c.prefixImage q m (l.control+j)=original (l.control+j) := by
      rw [ReportCell.prefixImage,bundleWrites_image,operandWrites_image]
      rw [← show ∀ x y, applyWrites m (x ++ y)=applyWrites (applyWrites m x) y from
        fun x y => by simp [applyWrites,List.foldl_append]]
      rw [hprefix.read _ (ctlLive j hj),read _ (ctlLive j hj)]
    refine ⟨⟨?_,?_⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_⟩
      · intro i
        rw [read _ (headerLive i.val (by have h : i.val<6 := i.isLt; omega))]
        exact headers.left i
      · unfold ReportCell.headerFits
        omega
      · rw [read _ (ctlLive 12 (by decide)),read _ (ctlLive 13 (by decide))]
        exact ⟨controls.supplement,controls.stride⟩
      · constructor
        all_goals try simp only [ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,
          DiagonalTallyOperandArray.Frame.nrows,Nat.mul_zero,Nat.add_zero]
        all_goals omega
      · apply bundleInputs_of_received w l description c.bundles (c.localStart q) _ original _ live countRead
          (hprefix.sublist (fun _ h => List.mem_append_right _ h)) rows bhLive
          (fun b hb => ⟨(sites b hb).1,(sites b hb).2,raw b hb,rawLive b hb⟩) width coords (by omega)
        constructor
        · change (c.localEnd q).packed < q.refs+l.gadgets*l.countWidth
          omega
        · change (c.localEnd q).refs < q.descriptors+5*l.gadgets
          omega
        · change (c.localEnd q).descriptors < 2^w
          omega
        · change (c.localEnd q).prior < 2^w
          omega
        · change (c.localEnd q).external < 2^w
          omega
        · change (c.localEnd q).privateUse < 2^w
          omega
        · change (c.localEnd q).supplement ≤ q.packed
          omega
        · change (c.localEnd q).previousRows < 2^w
          omega
    · refine ⟨(prefixRead 14 (by decide)).trans controls.counters,(prefixRead 7 (by decide)).trans controls.widths,
        by omega,ce,we,by omega,by omega,by omega,by omega⟩
    · apply ih (c.after q) (p+6) (c.image q m)
      · intro a ha
        rw [c.writes_image,hc.read _ ha,read _ ha]
      · exact clear.sublist (fun _ h => List.mem_append_right _ h)
      · exact headers.right
      · intro i hi
        simpa only [Nat.add_assoc] using headerLive (6+i) (by omega)
      · exact fun d hd => received d (.tail _ hd)
      · exact fun d hd => sourceLive d (.tail _ hd)
      · omega
      · intro d hd
        obtain ⟨bh',ex',pr',su',ce',we',raw'⟩ := cellRoom d (.tail _ hd)
        exact ⟨bh',ex',pr',by omega,ce',we',fun b hb => (raw' b hb).trans (by omega)⟩
      · exact ⟨by change e.packed < (c.after q).refs; omega,by change e.refs < (c.after q).descriptors; omega,ed,en⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyAllocatedInputs.lean
section

/-! # The native owned-cell scanner on its allocated physical inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Opaque site strings live after the supplied and report words in their own
fixed-stride receive bank, at the address named by their genuine six-word row. -/
def SiteIntervals {l : ReportLayout} (cs : List (ReportCell l)) (description stride : ℕ) :=
  ∀ c ∈ cs, ∀ b ∈ c.bundles, c.external+c.supplied+c.tailWidth ≤ b.header.siteSlot ∧
    b.header.siteSlot+description ≤ c.external+stride

private theorem number_inj (h : ReportAllocation pre post banks l cs q)
    {c d : ReportCell l} (hc : c∈cs) (hd : d∈cs) (eqn : c.number=d.number) : c=d := by
  obtain ⟨ix,num⟩ := h.owned
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
  have e := ix.injective (Fin.ext ((num ⟨i,hi⟩).symm.trans (eqn.trans (num ⟨j,hj⟩))))
  have ij : i=j := congrArg Fin.val e
  subst j
  rfl

private theorem bank_past_le (h : ReportAllocation pre post banks l cs q) {c : ReportCell l}
    (hc : c∈cs) : c.external+banks.stride ≤ pre.start := by
  have n : c.number < banks.cells := h.bankNumber c hc
  have upper := Nat.mul_le_mul_right banks.stride n
  rw [Nat.succ_mul] at upper
  have before := h.bankBefore
  rw [(h.receiving c hc).1,CellBanks.Layout.bank]
  omega

private theorem guess_apart_site (h : ReportAllocation pre post banks l cs q) {description : ℕ}
    (site : SiteIntervals cs description banks.stride)
    {c d : ReportCell l} (hc : c∈cs) (hd : d∈cs) {b : ReportBundle} (hb : b∈c.bundles) :
    d.external+d.supplied+d.tailWidth ≤ b.header.siteSlot ∨
    b.header.siteSlot+description ≤ d.external+d.supplied := by
  obtain ⟨afterTail,within⟩ := site c hc b hb
  obtain ⟨dcap,droom⟩ := h.receiving d hd
  have cbase := (h.receiving c hc).1
  rcases lt_trichotomy c.number d.number with lt|same|gt
  · have bound := Nat.mul_le_mul_right banks.stride lt
    rw [Nat.succ_mul] at bound
    simp only [cbase,dcap,CellBanks.Layout.bank] at *
    omega
  · exact (number_inj h hc hd same) ▸ Or.inl afterTail
  · have bound := Nat.mul_le_mul_right banks.stride gt
    rw [Nat.succ_mul] at bound
    simp only [cbase,dcap,CellBanks.Layout.bank] at *
    omega

private def inputAddresses {l : ReportLayout} (cs : List (ReportCell l)) (banks : CellBanks.Layout)
    (pre : BeforeTasks) (description a : ℕ) : Prop :=
  a < banks.bankStart ∨ (pre.six ≤ a ∧ a < pre.limit) ∨
    ∃ c∈cs, ∃ b∈c.bundles, b.header.siteSlot ≤ a ∧ a < b.header.siteSlot+description

private theorem partitions (h : ReportAllocation pre post banks l cs q) :
    banks.bankStart ≤ pre.start ∧ pre.start ≤ pre.supplement ∧ pre.supplement ≤ pre.counters ∧
      pre.counters+2*pre.bound.cells ≤ pre.six ∧ pre.six+6*pre.bound.cells ≤ pre.bundleTable ∧
      pre.bundleTable+6*pre.bound.bundles ≤ pre.limit ∧ pre.limit ≤ post.start ∧
      post.start ≤ post.packed ∧ post.packed < post.refs ∧ post.refs < post.descriptors ∧ post.descriptors < post.fresh := by
  have bb := h.bankBefore
  have ab := h.preBefore
  simp only [BeforeTasks.supplement,BeforeTasks.tailWidths,BeforeTasks.counters,BeforeTasks.six,BeforeTasks.four,
    BeforeTasks.merged,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.limit,AfterTasks.packed,AfterTasks.ids,
    AfterTasks.lookupRefs,AfterTasks.lookupRows,AfterTasks.refs,AfterTasks.descriptors,AfterTasks.fresh] at ab ⊢
  omega

/-- Every original control, owned and grouped header, and delivered site remains readable
through every prefix of the chronological writes, including writes to another cell's bank. -/
private theorem readsClear (h : ReportAllocation pre post banks l cs q) {description : ℕ}
    (site : SiteIntervals cs description banks.stride) :
    ReportReadsClear (inputAddresses cs banks pre description) (cellWrites cs q) := by
  intro a ha s hs
  have parts := partitions h
  have aBound : a<pre.limit := by
    rcases ha with small|interval|⟨c,hc,b,hb,_,hi⟩
    · omega
    · exact interval.2
    · have within := (site c hc b hb).2
      have bound := bank_past_le h hc
      omega
  rcases cellWrites_range cs q s hs with stream|⟨d,hd,cell⟩
  · simp only [cursorRange,ReportWrite.within,h.initial] at stream
    omega
  · have db := h.banksOrdered d hd
    have dn := h.number_lt d hd
    have dx := (h.receiving d hd).1
    simp only [ReportCell.banksOrdered,h.widths,BeforeTasks.tailWidths,h.supplement,h.stride,h.counters] at db
    simp only [cellRange,ReportWrite.within,h.widths,BeforeTasks.tailWidths,h.supplement,h.stride,h.counters] at cell
    have dxLow : banks.bankStart ≤ d.external := by rw [dx,CellBanks.Layout.bank]; omega
    rcases ha with small|interval|⟨c,hc,b,hb,lo,hi⟩
    · omega
    · omega
    · have bEnd := (site c hc b hb).2.trans (bank_past_le h hc)
      have apart := guess_apart_site h site hc hd hb
      omega

private theorem prior_le_descriptor {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (hq : 5*q.prior ≤ q.descriptors) :
    let e := cs.foldl (fun a c => c.after a) q
    5*e.prior ≤ e.descriptors := by
  induction cs generalizing q with
  | nil => exact hq
  | cons c cs ih =>
    apply ih (c.after q)
    rw [c.after_prior,(cell_after_fields c q).2.2]
    simp only [ReportCell.operands,List.length_append,List.length_ofFn,bundleOperands_length,ReportCell.countFrame]
    omega

/-- Physical preconditions for every native iteration, starting with the actual initial
cursors of the pre- and post-task allocations. All memory hypotheses are on the original
memory, before the first scanner instruction. -/
theorem ReportAllocation.cellInputs (h : ReportAllocation pre post banks l cs q) (w description : ℕ)
    (m : ℕ → ℕ) (controls : l.ScannerControls m)
    (headers : CellPacket.WordsAt m l.headers (cs.flatMap ReportCell.headerWords))
    (received : ∀ c ∈ cs, c.Received w description m)
    (site : SiteIntervals cs description banks.stride) (controlBefore : l.control+28 ≤ banks.bankStart)
    (range : ∀ c ∈ cs, c.first+c.bundles.length ≤ pre.bound.bundles)
    (privateEnd : ∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w) (room : post.fresh<2^w) :
    cellInputs w description cs q l.headers m := by
  have parts := partitions h
  have n := h.owned_le
  have heads : l.headers+6*cs.length ≤ pre.limit := by rw [h.headers]; omega
  have ep := h.ends
  have prior := prior_le_descriptor cs q (by simp [h.initial])
  refine cellInputs_of_received cs q w description l.headers m m (inputAddresses cs banks pre description)
      (fun _ _ => rfl) (readsClear h site) headers ?_ received ?_ controls ?_
      (by omega) (by rw [h.counters]; omega) width coords (by omega) ?_ ?_
  · intro i hi
    exact Or.inr (.inl ⟨by rw [h.headers]; omega,by omega⟩)
  · intro c hc
    constructor
    · intro i hi
      have bound := range c hc
      rw [h.table]
      exact Or.inr (.inl ⟨by omega,by omega⟩)
    · intro b hb j
      exact Or.inr (.inr ⟨c,hc,b,hb,by omega,by have := j.isLt; omega⟩)
  · intro j hj
    exact Or.inl (by omega)
  · intro c hc
    have g := h.banksOrdered c hc
    simp only [ReportCell.banksOrdered] at g
    have lim := range c hc
    have raw (b : ReportBundle) (hb : b∈c.bundles) :=
      (site c hc b hb).2.trans (bank_past_le h hc)
    have pq : q.packed=post.packed := h.initial ▸ rfl
    have w0 : l.tailWidths=pre.start := h.widths
    refine ⟨by rw [h.table]; omega,by omega,privateEnd c hc,by omega,by omega,?_,fun b hb => ?_⟩
    · rw [h.widths]
      have num := h.number_lt c hc
      change pre.start+c.number < 2^w
      have same : pre.supplement=pre.start+pre.bound.cells := rfl
      omega
    · exact (raw b hb).trans (by omega)
  · obtain ⟨p,r,d⟩ := ep
    refine ⟨?_,?_,d.trans room,?_⟩
    · exact h.initial ▸ p
    · exact h.initial ▸ r
    · omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridPaddingBudget.lean
section

/-! # Static charge and sparse packet fields for private neighbor padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse Finset
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)
variable (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)

/-- Padding uses a single one-bit truth table. Its scalar packet and static comparison
matrix both have length six. -/
theorem zeroFactor_size (i : ℕ) : (Packet.factor (zeroFactor i)).length = 6 ∧
    (zeroFactor i).staticMass = 6 := ⟨rfl,rfl⟩

/-- The only nonconstant raw field of a zero factor is its actual relative lane address. -/
theorem zeroFactor_fields {U i : ℕ} (h2 : 2 ≤ U) (hi : i ≤ U) :
    Packet.FactorFields (zeroFactor i) U := by
  simp [Packet.FactorFields,zeroFactor,Factor.FieldBound,Factor.TableBound,hi,h2]
  omega

/-- Every stored padding factor meets the bound when its privately stored lane address
does. This statement concerns the actual appended factor list. -/
theorem factors_fields {U : ℕ} (h2 : 2 ≤ U) (ha : ∀ l, addr l ≤ U) :
    ∀ f ∈ factors packing v addr, Packet.FactorFields f U := by
  rintro f hf
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
  exact zeroFactor_fields h2 (ha l)

/-- Summing the actual scalar word lengths and static matrix masses over the stored
padding tests gives six times their number in either metric. -/
theorem factors_cost :
    ((factors packing v addr).map (fun f => (Packet.factor f).length)).sum =
        6*(factors packing v addr).length ∧
      ((factors packing v addr).map Factor.staticMass).sum = 6*(factors packing v addr).length := by
  unfold factors
  generalize (univ.filter (unused packing v)).toList = ls
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,(zeroFactor_size _).1,
      (zeroFactor_size _).2,ih.1,ih.2,Nat.mul_succ]
    omega

/-- An actual Cayley cell sees no more than one outgoing and one incoming bit word
per generator. The private padding list costs at most that many full cable widths. -/
theorem cayley_ends {G J : Type} [Group G] [Fintype G] [Fintype J] (step : J → G) (g : G) :
    Fintype.card {q : G × J // q.1 = g ∨ q.1 * step q.2 = g} ≤ 2 * Fintype.card J := by
  simp only [Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  apply le_trans (b := ∑ q : G × J, ((if q.1 = g then 1 else 0)+(if q.1*step q.2 = g then 1 else 0)))
  · apply sum_le_sum
    intro q _
    by_cases h : q.1 = g <;> by_cases h' : q.1*step q.2 = g <;> simp [h,h']
  rw [sum_add_distrib,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  have ht (j : J) : (∑ x : G, if x*step j = g then 1 else 0) = 1 := by
    calc
      _ = ∑ x : G, if x = g then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulRight (step j)) (fun x => if x = g then 1 else 0)
      _ = _ := by simp
  simp [ht, two_mul]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI

end
