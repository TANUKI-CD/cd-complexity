-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.FragmentBucketLayout
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.CubeScatterTransmissionInventory
import OAI.Computability.BorderVNP.TransmissionTableChoices
import OAI.Computability.BorderVNP.CubeISAOwnedScan
import OAI.Computability.BorderVNP.FiniteCellCopiesScan
import OAI.Computability.BorderVNP.RoutingISALoops
import OAI.Computability.BorderVNP.CubeScatterPaddingLayout
import OAI.Computability.BorderVNP.RoutingISAScheduleClockLocalRoles
import OAI.Computability.BorderVNP.CubeTeamRowCoverage
import OAI.Computability.BorderVNP.CubeTeamRawDeclaration
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked

-- OAI/Computability/BorderVNP/RoutingISACubeArenaGuardFrame.lean
section

/-! # Protected primary, secondary and powers words of the real padding invocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources

/-- Every literal header word below the substitution and live scratch arrays survives
pin preparation, the actual geometric reconstruction, private-slot placement and
the native publication of the raw delivery directory. -/
theorem epoch_word {w o : ℕ} (pins : Pins.Layout) (guess : ℕ → Bool) (before : Memory w)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac s (Pins.preparedMemory pins guess before pins.count)
      fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) {x : ℕ}
    (inputs : x < pins.ibase ∧ x < pins.hbase) (hg : x < fresh)
    (privateSlot : x < l.raw ∧ x < l.scratch) (raw : x < base) (cnt : x ≠ (pub 0).val+9) :
    Packing.Directory.ISA.publish slotted (pub 0).val base rows x = before x := by
  rw [Packing.Directory.ISA.publish,Function.update_of_ne cnt,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl raw)]
  apply (Fin.ext (image.outside x (fun _ _ => by omega) (Or.inl privateSlot.2))).trans
  exact (geometry.preserved x hg).trans
    (Pins.preparedMemory_other pins guess before pins.count x (fun _ _ => by omega) (fun _ _ _ => by omega))

/-- The initial packet bank and all decoder writes end before the public group tables. -/
theorem Layout.packet_before_public (L : Layout) : L.header.packetBase ≤ L.publicBase := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
  omega

/-- A word in the installed power table is still its true power after both stages
of declaration preparation and the complete greedy and directory passes. -/
theorem Layout.power_after_group (L : Layout) (input : ℕ → ℕ) (bits broadcast : ℕ)
    {g : GroupWeights.Layout} {team : TeamNative.Layout} {c : CellBanks.Layout} {p : PairDirectory.Layout}
    {scheduled final : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team ((L.header.decoder broadcast).finalImage
      (L.header.image L.n bits (CubePowers.image L.header.d L.powerBase (L.n+1) input))) scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count final)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) (i : Fin (L.n+1)) :
    final (L.powerBase+i.val) = CubePowers.image L.header.d L.powerBase (L.n+1) input (L.powerBase+i.val) := by
  obtain ⟨_,_,_,_,_,_,power,group,_⟩ := L.group_order
  have high := L.packet_before_public.trans power
  unfold CubeHeaderInstall.Inputs.packetBase at high
  rw [scheduled_before L weights pairs fields (by have := i.isLt; omega),(L.header.decoder broadcast).finalOutside]
  · simp only [CubeHeaderInstall.Inputs.image,ite_eq_right (show ¬(L.header.header ≤ L.powerBase+i.val ∧
      L.powerBase+i.val < L.header.header+13) by omega)]
  · change L.powerBase+i.val ≠ L.header.header+5; omega
  · right; change L.header.header+13+L.header.entries+L.header.entries ≤ L.powerBase+i.val; omega
  · right; change L.header.header+13+2*L.header.entries+L.header.a ≤ L.powerBase+i.val; omega

/-- All consumed primary literals and selected secondary/power words survive the
row writers, complete routing, immutable table installation and the physical owned
traversal. The resulting `Published` can be passed directly to `Published.decode`. -/
theorem Layout.padding_published {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primaryFrame : g.frame=(pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x=preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    (team : ℕ) (axis : Fin (L.n+1)) (selectors : ℕ)
    {A : Data L.n L.header.d L.header.blocks L.b L.h L.K L.s} {owner : Fin L.header.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback (l := L.scanner (pub 0).val team axis.val selectors)
      A owner L.powerBase L.vertexBase L.publicBase installed final)
    (B : Bootstrap w)
    (header : B.stat L.header.d L.n L.header.blocks L.b L.h L.s = L.header)
    (pre : Published (arenaPointers L) B pub m team axis L.header.d L.header.blocks L.b L.h L.K L.s)
    (low : (pub 0).val+112 ≤ L.header.header) :
    Published (arenaPointers L) B pub final team axis L.header.d L.header.blocks L.b L.h L.K L.s := by
  let scanner := L.scanner (pub 0).val team axis.val selectors
  obtain ⟨_,_,_,_,_,_,pw,gw,gt,tot,od,ph,hr⟩ := L.group_order
  have headLo := L.packet_before_public
  unfold CubeHeaderInstall.Inputs.packetBase at headLo
  have keep (x : ℕ) (below : x < L.records) (ct : x ≠ (pub 0).val+13)
      (src : x ∈ source scanner L.powerBase L.n) (pubCt : x ≠ (pub 0).val+46) :
      final x = m x :=
    L.padding_word pub emit shared primaryFrame records arena routed f id written returned below ct (Or.inl ⟨src,pubCt⟩)
  have fixed (k : ℕ) (hk : k=0 ∨ k∈fixedFields) : final ((pub 0).val+k) = m ((pub 0).val+k) := by
    obtain ⟨src,ct46,ct13⟩ := primary_padding_read (scanner:=scanner) (power:=L.powerBase) (n:=L.n) hk
    have under : k < 112 := by rcases hk with rfl | h; decide; simp [fixedFields] at h; omega
    exact keep _ (by omega) ct13 src ct46
  have secondary (j : ℕ) (hj : j < 13) : final (L.header.header+j) = m (L.header.header+j) := by
    apply keep _ (by omega) (by omega) _ (by omega)
    exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))
  have power : final (L.powerBase+axis.val) = m (L.powerBase+axis.val) := by
    have ix := axis.isLt
    apply keep _ (by omega) (by omega) _ (by omega)
    exact Or.inr (Or.inl (Or.inr ⟨Nat.le_add_right ..,by change L.powerBase+axis.val < L.powerBase+L.n+1; omega⟩))
  constructor
  · have h : final ((pub 0).val) = m ((pub 0).val) := by simpa only [Nat.add_zero] using fixed 0 (Or.inl rfl)
    exact (congrArg Fin.val h).trans pre.core
  · intro j hj
    have h : final ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val) := by
      simpa only [Nat.add_assoc] using fixed (31+j.val) (Or.inr hj)
    exact h.trans (pre.extended j hj)
  · exact pre.literal
  · have h := secondary 5 (by decide)
    rw [← header] at h
    exact (congrArg Fin.val h).trans pre.axisWord
  · obtain ⟨dst,old,hs⟩ := pre.secondary
    refine ⟨dst,old,fun j hj => ?_⟩
    have read := hs j hj
    have keepH := secondary j (by simp at hj; omega)
    rw [← header] at keepH
    exact (congrArg Fin.val keepH).trans read
  · obtain ⟨input,h⟩ := pre.power
    exact ⟨input,(congrArg Fin.val power).trans h⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing

/-- Each genuine complete native return preserves the original public prefix.
All safety and capacity premises come from the common prepared table. -/
theorem SharedRoutePrepared.before_records {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
    {L : WireLayout (R+1) r link} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {origin stride : ℕ} {tab : TableLayout} {row : ℕ → TableRow}
    {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
    {guess : Fin (R+1) → ℕ → Bool}
    (h : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (u : Fin (R+1)) {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (z : Returns route (pub u) mac s (before u)) (a : ℕ) (ha : a < tab.records) :
    z.val.2.2 a = before u a :=
  CubeArena.route_before_records tab row (pub u) mac s (before u) h.allocated h.ordered h.rowFit
    (h.base u) (h.fields u) (h.records u) _ (h.frame u) (h.fit u) h.teams (h.capacity u) (h.written u).route z ha

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterWriterSources.lean
section

/-! # The shared row writer reads the declaration and owners of the actual group schedule

Between the native weight schedule and the shared writer, the signed evaluator
fills cell-bank records, the label-pair classification directory and data
delivery rows. Those writes leave the earlier owner words and the complete
dense declared table intact. The data writer additionally publishes its row
count in the primary frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.CubeLengths RoutingISA.Transmission BorderVNP.Cube
open BorderVNP.Cube.Physical

variable {n blocks K h w R : ℕ}

private theorem public_image_word (ar : CubeArena.Layout) (original : ℕ → ℕ) (pub : Arg → Word w)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) (rows : data.output = ar.records)
    (j : ℕ) (low : j < ar.pairDirectory) (other : j ≠ (pub 0).val+13) :
    readings (DataWriter.publish data pub afterPairs) j = original j := by
  have hostAfter : ar.pairDirectory ≤ ar.hostDirectory := Nat.le_add_right _ _
  have rowsAfter : ar.hostDirectory ≤ ar.records := Nat.le_add_right _ _
  have cc := cells.written_outside original cells.cells j (Or.inl (cellDir ▸ low.trans_le hostAfter))
  have pp := storedPairs.outside j (Or.inl (pairDir ▸ low))
  have dd : DataWriter.publish data pub afterPairs j = afterPairs j := by
    unfold DataWriter.publish
    rw [Function.update_of_ne other]
    exact Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (rows ▸ (low.trans_le hostAfter).trans_le rowsAfter))
  exact (congrArg Fin.val dd).trans (pp.trans ((congrFun storedCells j).trans cc))

/-- The post-schedule source table and owner words actually survive the three public
writer stages preceding the shared writer. The finite storage bounds come from
the same concrete arena as the native scanner. -/
theorem SymbolFrame.after_public_writers (ar : CubeArena.Layout) (g : SharedRows.Layout)
    (decl : LengthDeclaration n ar.header.d) (owners : Fin ar.header.d → Fin (R+1))
    (original : ℕ → ℕ) (symbols : SymbolFrame g original blocks K h decl owners)
    (pub : Arg → Word w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (dimensions : ar.header.a = n+1)
    (claim : g.lengths = ar.header.header+13+ar.header.entries) (ownerDir : g.owners = ar.ownerBase)
    (frame : readings pub 0+112 ≤ ar.header.header)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory)
    (rows : data.output = ar.records) :
    SymbolFrame g (readings (DataWriter.publish data pub afterPairs)) blocks K h decl owners := by
  have claimEnd : g.lengths+ar.header.d*ar.header.d*(n+1) ≤ ar.header.packetBase := by
    simp only [claim,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,dimensions]
    omega
  have headerBefore : ar.header.header+13 ≤ ar.header.packetBase := by
    unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : ar.header.packetBase ≤ ar.packetEnd := Nat.le_add_right _ _
  have vertexHigh : ar.vertexBase ≤ ar.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := ar.separated
  obtain ⟨powers,ownersHigh,_⟩ := ar.source_order
  have pairAfter : ar.ownerBase+ar.header.d = ar.pairDirectory := rfl
  have preserve (j : ℕ) (hj : (g.lengths ≤ j ∧ j < g.lengths+ar.header.d*ar.header.d*(n+1)) ∨
      (g.owners ≤ j ∧ j < g.owners+ar.header.d)) :
      readings (DataWriter.publish data pub afterPairs) j = original j := by
    have safeWord : (pub 0).val+13 < j ∧ j < ar.pairDirectory := by
      change (pub 0).val+112 ≤ _ at frame
      rcases hj with ⟨lo,hi⟩ | ⟨lo,hi⟩
      · rw [claim] at lo; omega
      · rw [ownerDir] at lo hi; omega
    exact public_image_word ar original pub cells pairs data afterCells afterPairs storedCells storedPairs
      cellDir pairDir rows j safeWord.2 (Ne.symm safeWord.1.ne)
  refine ⟨⟨symbols.groups,symbols.axes,symbols.axis,?_,symbols.selectors⟩,?_⟩
  · intro x y i
    let k := entryOrder ar.header.d (n+1) ((x,y),i)
    have cap : k.val < ar.header.d*ar.header.d*(n+1) := k.isLt
    exact (preserve _ (Or.inl ⟨Nat.le_add_right _ k.val,Nat.add_lt_add_left cap _⟩)).trans (symbols.stored x y i)
  · intro x
    exact (preserve _ (Or.inr ⟨Nat.le_add_right _ x.val,Nat.add_lt_add_left x.isLt _⟩)).trans (symbols.owners x)

/-- Read the symbol frame directly from the return of the data writer in any actual
execution of all three public stages. The proof obtains their memory images from
native runs and determinism, without assuming a formula for an intermediate RAM. -/
theorem SymbolFrame.at_shared_writer (ar : CubeArena.Layout) (g : SharedRows.Layout)
    (decl : LengthDeclaration n ar.header.d) (owners : Fin ar.header.d → Fin (R+1))
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (cells : CellBanks.Layout)
    (pairs : PairDirectory.Layout) {r₀ r₁ r₂ r₃ : Bank w} {m₀ m₁ m₂ m₃ : Memory w} {e₁ e₂ e₃}
    (symbols : SymbolFrame g (readings m₀) blocks K h decl owners)
    (cellRun : Runs pub mac CellBanks.install r₀ m₀ e₁ r₁ m₁)
    (pairRun : Runs pub mac PairDirectory.directory r₁ m₁ e₂ r₂ m₂)
    (dataRun : Runs pub mac DataWriter.program r₂ m₂ e₃ r₃ m₃)
    (cellFrame : readings pub 0 = cells.frame) (cellFields : cells.Fields (readings m₀)) (cellFit : cells.Fits w)
    (pairFrame : (pub 0).val = pairs.frame) (pairFields : pairs.Fields (readings m₁)) (pairFit : pairs.Fits w)
    (dimensions : ar.header.a = n+1)
    (claim : g.lengths = ar.header.header+13+ar.header.entries) (ownerDir : g.owners = ar.ownerBase)
    (frame : readings pub 0+112 ≤ ar.header.header)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    (pub 0).val+72 < 2^w → 0 < data.pins.teams → data.pins.stride < 2^w →
      data.output+data.count*7 < 2^w → DataWriter.Separate data (readings m₂) →
      (∀ i < data.count, DataWriter.RowFits w data (readings m₂) i) → data.output = ar.records →
      SymbolFrame g (readings m₃) blocks K h decl owners := by
  intro data field72 teams stride room separate fits rows
  have c := ((CellBanks.install_run pub mac cells r₀ m₀ cellFrame cellFields cellFit).asTest (by decide)).sound cellRun
  have p := ((PairDirectory.run_directory pub mac pairs r₁ m₁ pairFit pairFrame pairFields).asTest (by decide)).sound pairRun
  obtain ⟨_,_,rd,_⟩ := DataWriter.program_runs pub mac r₂ m₂ field72 teams stride room separate fits
  have last := (dataRun.unique_of_deterministic (by decide) rd).2.2
  rw [last]
  exact symbols.after_public_writers ar g decl owners _ pub cells pairs data m₁ m₂ c.2 p.2.image dimensions
    claim ownerDir frame cellDir pairDir rows

/-- All three actual public writer returns preserve every earlier word other than the
frame count. This includes the cube installer pointers and all native scanner operands,
independently of the declaration or selectors they encode. -/
theorem public_writer_word (ar : CubeArena.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) {r₀ r₁ r₂ r₃ : Bank w}
    {m₀ m₁ m₂ m₃ : Memory w} {e₁ e₂ e₃}
    (cellRun : Runs pub mac CellBanks.install r₀ m₀ e₁ r₁ m₁)
    (pairRun : Runs pub mac PairDirectory.directory r₁ m₁ e₂ r₂ m₂)
    (dataRun : Runs pub mac DataWriter.program r₂ m₂ e₃ r₃ m₃)
    (cellFrame : readings pub 0 = cells.frame) (cellFields : cells.Fields (readings m₀)) (cellFit : cells.Fits w)
    (pairFrame : (pub 0).val = pairs.frame) (pairFields : pairs.Fields (readings m₁)) (pairFit : pairs.Fits w)
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    (pub 0).val+72 < 2^w → 0 < data.pins.teams → data.pins.stride < 2^w →
      data.output+data.count*7 < 2^w → DataWriter.Separate data (readings m₂) →
      (∀ i < data.count, DataWriter.RowFits w data (readings m₂) i) → data.output = ar.records →
      ∀ j < ar.pairDirectory, j ≠ (pub 0).val+13 → m₃ j = m₀ j := by
  intro data field72 teams stride room separate fits rows j low other
  have c := ((CellBanks.install_run pub mac cells r₀ m₀ cellFrame cellFields cellFit).asTest (by decide)).sound cellRun
  have p := ((PairDirectory.run_directory pub mac pairs r₁ m₁ pairFit pairFrame pairFields).asTest (by decide)).sound pairRun
  obtain ⟨_,_,rd,_⟩ := DataWriter.program_runs pub mac r₂ m₂ field72 teams stride room separate fits
  rw [(dataRun.unique_of_deterministic (by decide) rd).2.2]
  exact Fin.ext (public_image_word ar _ pub cells pairs data m₁ m₂ c.2 p.2.image cellDir pairDir rows j low other)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSharedArenaLayout.lean
section

/-! # The actual shared interval emitter's ABI and word capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall CubeLengths

/-- Shared interval writer layout, directly from the native cube allocation,
the selected coordinate, and the number of preceding data records. -/
def Layout.sharedRows (a : Layout) (frame axis dataCount : ℕ) : SharedRows.Layout :=
  ⟨frame,a.header.d,a.n+1,axis,a.header.header,a.header.header+13+a.header.entries,
    a.rowSelectorBits,a.ownerBase,a.pairBase,a.pairStride,a.records,dataCount⟩

/-- The group scanner addresses exactly the directed views that this writer emits. -/
theorem Layout.shared_scanner (a : Layout) (frame team axis dataCount : ℕ) :
    TeamRowPrepare.Layout.ofShared (a.sharedRows frame axis dataCount) team =
      a.scanner frame team axis a.rowSelectorBits := rfl

/-- The record array extends over both the data prefix and the triangular symbol-pair suffix. -/
private theorem records_end (a : Layout) : a.records+7*a.maxRows ≤ a.pairBase := by
  unfold Layout.pairBase TableLayout.reserveEnd; omega

/-- A bounded physically decoded declaration and the allocated high-water word
supply all size, disjointness and word-arithmetic obligations of the seven-column writer. -/
theorem Layout.shared_fits (a : Layout) (w frame dataCount : ℕ) (axis : Fin (a.n+1))
    (mem : ℕ → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (table : StoredRows mem (a.header.header+13+a.header.entries) rows)
    (cap : ∀ p j, rows p j ≤ a.header.cap)
    (low : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (space : dataCount+a.header.d.choose 2 ≤ a.maxRows) (fit : a.stop < 2^w) :
    (a.sharedRows frame axis.val dataCount).Fits w mem := by
  let l := a.sharedRows frame axis.val dataCount
  have dec : a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes,pow_two]; omega
  have pkt : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,vp,pair,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨power,own,_⟩ := a.source_order
  have dir : a.ownerBase+a.header.d ≤ a.records := by
    unfold Layout.records Layout.hostDirectory Layout.pairDirectory; omega
  have rend := records_end a
  have plen := a.orderedViews_before_tables
  have positive : 0 < a.pairStride := by unfold Layout.pairStride; omega
  have square : a.header.d^2 < 2^w :=
    (Nat.le_mul_of_pos_left (a.header.d^2) positive).trans_lt ((Nat.le_add_left _ _).trans_lt (plen.trans_lt fit))
  have groupFit : a.header.d < 2^w := by
    rcases Nat.eq_zero_or_pos a.header.d with zero|pos
    · rw [zero]; positivity
    · rw [pow_two] at square
      exact (Nat.le_mul_of_pos_right _ pos).trans_lt square
  have ps : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans plen
  have count := Nat.mul_le_mul_left 7 space
  have idx (t : ℕ) (ht : t < a.header.d) (s : ℕ) (hs : s < t) :
      (s*a.header.d+t)*(a.n+1)+axis.val < a.header.d^2*(a.n+1) := by
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    simpa only [entryOrder_val,x,y,pow_two] using (entryOrder a.header.d (a.n+1) ((x,y),axis)).isLt
  refine ⟨⟨?_,?_⟩,groupFit,axis.isLt,square,?_,?_,?_,plen.trans fit.le,?_,?_,?_⟩
  · change frame+86 < 2^w; omega
  · change a.header.header+6 < 2^w; omega
  · change a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ _; omega
  · change a.ownerBase+a.header.d ≤ _; omega
  · intro t ht s hs
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    have row := table x y axis
    rw [entryOrder_val,ite_eq_left (show x ≤ y from hs.le),← Nat.add_assoc] at row
    change a.rowSelectorBits+mem (a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val) ≤ a.pairStride
    rw [row]
    have declared := cap (Sym2.mk x y) axis
    unfold Layout.pairStride Layout.rowSelectorBits
    omega
  · change dataCount+a.header.d.choose 2 < 2^w; omega
  · change a.records+7*(dataCount+a.header.d.choose 2) ≤ 2^w; omega
  · intro t ht s hs j hj
    have key := idx t ht s hs
    have src : j ∈ [a.ownerBase+s,a.ownerBase+t,
        a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val,frame+13] := hj
    apply Or.inl
    change j < a.records+7*dataCount
    simp only [List.mem_cons,List.not_mem_nil,or_false] at src
    change t < a.header.d at ht
    rcases src with rfl|rfl|rfl|rfl <;> omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSharedArenaFields.lean
section

/-! # Inputs of the native shared writer in the actual data writer's output RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission DiagonalResidueRAM
open OAI.Computability.BorderVNP.TeamContraction (public_image_word)

/-- The scheduled team and declaration metadata survive all preceding directory
writes. The data writer publishes its real row count at frame 13 and retains the
physical record pointer at frame 12. These are precisely the shared emitter's fields. -/
theorem Layout.shared_fields (a : Layout) {w : ℕ} (pub : Arg → Word w)
    (team axis : ℕ) (owner : Fin a.header.d → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    data.output = a.records → data.count < 2^w →
      (a.sharedRows (pub 0).val axis data.count).Fields (readings (DataWriter.publish data pub m₂)) := by
  intro data output count
  let frame := (pub 0).val
  let m := DataWriter.publish data pub m₂
  have header : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,owners,_⟩ := a.source_order
  have ownerDir : a.ownerBase+a.header.d = a.pairDirectory := rfl
  have high : a.header.header+13 ≤ a.pairDirectory := by omega
  have recs : a.pairDirectory ≤ a.records := by unfold Layout.records Layout.hostDirectory; omega
  have lower (j : ℕ) (hj : j < a.pairDirectory) (other : j ≠ frame+13) : readings m j = readings m₀ j :=
    public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output j hj other
  have primary (i : ℕ) (hi : i < 112) (ne : i ≠ 13) : readings m (frame+i) = readings m₀ (frame+i) := by
    apply lower _ _ (by omega)
    change frame+112 ≤ _ at frameLow; omega
  have secondary (i : ℕ) (hi : i < 13) : readings m (a.header.header+i) = readings m₀ (a.header.header+i) := by
    change frame+112 ≤ _ at frameLow
    exact lower _ (by omega) (by omega)
  have base : readings m (frame+12) = a.records := by
    have eq : m (frame+12) = m₂ (frame+12) := by
      unfold m DataWriter.publish
      rw [Function.update_of_ne (show frame+12 ≠ frame+13 by omega)]
      apply Packing.Directory.ISA.putWords_outside
      apply Or.inl
      rw [output]; change frame+112 ≤ _ at frameLow; omega
    exact (congrArg Fin.val eq).trans output
  have num : readings m (frame+13) = data.count := by
    change (m (frame+13)).val = _
    dsimp only [m,DataWriter.publish,frame]
    rw [Function.update_self]; exact word_val _ _ count
  refine ⟨⟨base,num⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (primary 59 (by decide) (by decide)).trans seed.setup.d
  · exact (primary 60 (by decide) (by decide)).trans seed.setup.axes
  · exact (primary 63 (by decide) (by decide)).trans seed.setup.header
  · exact (primary 77 (by decide) (by decide)).trans seed.ownersBase
  · exact (primary 85 (by decide) (by decide)).trans seed.views
  · exact (primary 86 (by decide) (by decide)).trans seed.spacing
  · exact (secondary 1 (by decide)).trans seed.claimed
  · exact (secondary 5 (by decide)).trans seed.chosen
  · exact (secondary 6 (by decide)).trans seed.selectorCount

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterSharedArenaEmission.lean
section

/-! # The real shared-range writer from scheduled rows and published data demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission CubeLengths
open OAI.Computability.BorderVNP.TeamContraction (public_image_word)

/-- The same post-data memory supplies the actual source fields, the genuine
size/disjointness bounds, and the emitted seven words of every compact strict
row. Each returning shared-emitter execution has the specified image. -/
theorem Layout.shared_emission (a : Layout) {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (team : ℕ) (axis : Fin (a.n+1)) (owner : Fin a.header.d → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis.val owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory)
    (cap : ∀ p j, rows p j ≤ a.header.cap) (high : a.stop < 2^w) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    let m := DataWriter.publish data pub m₂
    let g := a.sharedRows (pub 0).val axis.val data.count
    data.output = a.records → data.count+a.header.d.choose 2 ≤ a.maxRows →
      g.Fits w (readings m) ∧ g.Fields (readings m) ∧
        TestRun pub mac SharedRows.program bank m (SharedRows.budget a.header.d) True
          (fun z => g.Emitted (readings m) z.mem) := by
  intro data m g output space
  have table : StoredRows (readings m) (a.header.header+13+a.header.entries) rows := by
    intro x y j
    let k := entryOrder a.header.d (a.n+1) ((x,y),j)
    have key : k.val < a.header.d*a.header.d*(a.n+1) := k.isLt
    have below := a.declaration_before_schedule axes
    have low : a.header.header+13+a.header.entries+k.val < a.pairDirectory := by
      have ow := below.trans ((min_le_right ..).trans (min_le_right ..))
      unfold Layout.pairDirectory; omega
    have other : a.header.header+13+a.header.entries+k.val ≠ (pub 0).val+13 := by omega
    exact (public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output _ low other).trans
      (seed.table x y j)
  have fits := a.shared_fits w (pub 0).val data.count axis (readings m) rows table cap frameLow axes space high
  have count : data.count < 2^w := by
    have hc := fits.countFit
    change data.count+a.header.d.choose 2 < _ at hc; omega
  have fields := a.shared_fields pub team axis.val owner rows m₀ m₁ m₂ cells pairs seed cellWords pairWords
    frameLow cellDir pairDir output count
  exact ⟨fits,fields,(SharedRows.run_program pub mac g bank m fits rfl fields).asTest (by decide)⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedScannerWords.lean
section

/-! # Retaining the actual scanner inputs through shared transmission and lookup installation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM CubeHeaderInstall BorderVNP.Cube

/-- All metadata and the immutable declared row array are below the pair
directory. The shared writer may update the physical row count at frame 13. -/
theorem Layout.ScannerWords.transfer {a : Layout} {frame team axis : ℕ} {owner : Fin a.header.d → ℕ}
    {p : Arg → ℕ} {orig out : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (words : a.ScannerWords frame team axis owner p orig rows) (axes : a.header.a = a.n+1)
    (frameLow : frame+112 ≤ a.header.header)
    (same : ∀ x < a.pairDirectory, x ≠ frame+13 → out x = orig x) :
    a.ScannerWords frame team axis owner p out rows := by
  have bank := LocalRow.arenaExtents a
  have powers := a.source_order.2.1
  have dir : a.pairDirectory = a.ownerBase+a.header.d := rfl
  have cap : a.packetEnd+8+a.h ≤ a.powerBase := bank.2.1
  have H : a.header.header+13+2*a.header.entries+a.header.a = a.header.packetBase := rfl
  have primary (j : ℕ) (hj : j < 112) (different : j ≠ 13) : out (frame+j) = orig (frame+j) := by
    exact same _ (by omega) (by omega)
  have primary' (j : ℕ) (hj : j < 112) (different : j ≠ 13) :
      frameField p out j = frameField p orig j := by
    simp only [frameField,words.frameBase]
    exact primary _ hj different
  have hWord (j : ℕ) (hj : j < 13) : out (a.header.header+j) = orig (a.header.header+j) :=
    same _ (by omega) (by omega)
  have entry (s t : Fin a.header.d) (j : Fin (a.n+1)) :
      out (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) =
      orig (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) := by
    have hk := (CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).isLt
    change _ < a.header.d*a.header.d*(a.n+1) at hk
    have shape : a.header.d*a.header.d*(a.n+1) = a.header.entries := by simp [Inputs.entries,axes]
    have hke := hk.trans_le shape.le
    exact same _ (by omega) (by omega)
  have inputs := words.setup
  have loaded : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n p out :=
    ⟨(primary' 59 (by decide) (by decide)).trans inputs.d,(primary' 60 (by decide) (by decide)).trans inputs.axes,
     (primary' 61 (by decide) (by decide)).trans inputs.bc,(primary' 62 (by decide) (by decide)).trans inputs.power,
     (primary' 63 (by decide) (by decide)).trans inputs.header,(hWord 7 (by decide)).trans inputs.blocks,
     (hWord 8 (by decide)).trans inputs.bank,fun j hj =>
       (same (a.powerBase+j) (by omega) (by omega)).trans (inputs.powers j hj)⟩
  exact ⟨words.frameBase,loaded,(hWord 0 (by decide)).trans words.actual,(hWord 1 (by decide)).trans words.claimed,
    fun u v j => (entry u v j).trans (words.table u v j),(primary 0 (by decide) (by decide)).trans words.teamID,
    (primary 56 (by decide) (by decide)).trans words.labelCount,(primary 77 (by decide) (by decide)).trans words.ownersBase,
    (primary 78 (by decide) (by decide)).trans words.triples,(primary 85 (by decide) (by decide)).trans words.views,
    (primary 86 (by decide) (by decide)).trans words.spacing,(primary 88 (by decide) (by decide)).trans words.singleBase,
    (hWord 5 (by decide)).trans words.chosen,(hWord 6 (by decide)).trans words.selectorCount,
    fun g => (same (a.ownerBase+g.val) (by have := g.isLt; omega) (by omega)).trans (words.owners g)⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

/-- A real returning team delivery and the following native lookup installation
preserve all the scanner metadata of the shared writer's physical input. -/
theorem SharedWriters.scannerWords_after_install (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (frame count axis : ℕ) (u : Fin (R+1)) (group : Fin ar.header.d → ℕ)
    (rows : Sym2 (Fin ar.header.d) → Fin (ar.n+1) → ℕ) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (table : f.table = ar.table frame count)
    (physicalFrame : g.frame = frame) (frameLow : frame+112 ≤ ar.header.header)
    (axes : ar.header.a = ar.n+1)
    (source : ar.ScannerWords frame u.val axis group (readings (H u).pub) (src u) rows) :
    let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits layout w (readings (H u).pub 0) idBase id →
      CubeConstants.Fields layout (readings (H u).pub 0) idBase (readings (H u).history.val.2.2) →
      ∀ {es out mem}, Runs (H u).pub (H u).macros (CubeConstants.install id)
        (H u).history.val.2.1 (H u).history.val.2.2 es out mem →
        ar.ScannerWords frame u.val axis group (readings (H u).pub) (readings mem) rows := by
  intro layout idBase fit fields es out mem run
  apply source.transfer axes frameLow
  intro x hx different
  have records : ar.pairDirectory ≤ ar.records := by unfold CubeArena.Layout.records CubeArena.Layout.hostDirectory; omega
  have post : ar.pairDirectory ≤ ar.stop := by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
      CubeArena.Layout.records CubeArena.Layout.hostDirectory
    omega
  have kept := TeamHistory.install_before (H u) layout idBase id fit fields run x (hx.trans_le post)
  have prior := writer.returned_static ar frame count table u x (hx.trans_le records) (physicalFrame ▸ different)
  exact (congrArg Fin.val kept).trans prior

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedScheduledWords.lean
section

/-! # Scanner metadata in the returned native group schedule

The decoder writes the claimed row array and its chosen coordinate. The
minimum check is read-only. The group schedule writes only the three arrays
beginning at the end of the powers table. Consequently every earlier
scanner operand retains its decoded or pinned value, and the owner array
contains exactly the schedule's greedy owners.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Addresses below the weight array precede each of the three arrays written
by the native group schedule. -/
theorem Layout.schedule_before (a : Layout) {wl : GroupWeights.Layout} {tl : TeamNative.Layout}
    {before after : ℕ → ℕ} (run : GroupWeights.ScheduleResult wl tl before after)
    (weights : wl.weights = a.groupWeights) (totals : tl.totals = a.teamTotals)
    (owners : tl.owners = a.ownerBase) {x : ℕ} (hx : x < a.groupWeights) : after x = before x := by
  have ht : a.groupWeights ≤ a.teamTotals := Nat.le_add_right ..
  have ho : a.teamTotals ≤ a.ownerBase := Nat.le_add_right ..
  apply run.other
  · intro k _; rw [weights]; omega
  · intro k; rw [totals]; omega
  · intro k _; rw [owners]; omega

private theorem primary_image (a : Layout) (saved : ℕ) (orig : ℕ → ℕ) {x : ℕ}
    (hx : x < a.header.header) : powerHeaderImage a saved orig x = orig x := by
  have ex := arenaExtents a
  have hp : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have bank : a.header.packetBase ≤ a.packetEnd := ex.1
  have power : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]

/-- The exact native boot postcondition and the subsequent minimum and group
schedule returns supply every word needed by the team scanner. Rows and coordinate
are the actual raw broadcast readings, even before identifying a passing tuple. -/
theorem Layout.scannerWords_of_schedule {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) {final : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult wl tl (readings minMem) final)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
      (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val) (readings pub) final
      (fun p j => readCode (a.header.cap+1) (decl.2 p j)) := by
  have same : minMem = bootMem := minimum.memory_eq_of_storeFree (by decide)
  subst minMem
  obtain ⟨image,loaded,actual,claimed,axis,rows,_⟩ := decoded
  change readings bootMem = powerHeaderImage a f.dst (readings orig) at image
  have keep (x : ℕ) (hx : x < a.groupWeights) : final x = readings bootMem x :=
    a.schedule_before scheduled weights totals owners hx
  have dec := a.declaration_before_schedule axes
  have denseEnd : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.groupWeights :=
    dec.trans (min_le_left ..)
  have primaryKeep (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings bootMem ((pub 0).val+k) :=
    keep _ (by omega)
  have fieldKeep (k : ℕ) (hk : k < 13) : final (a.header.header+k) = readings bootMem (a.header.header+k) :=
    keep _ (by omega)
  have prim (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings orig ((pub 0).val+k) := by
    rw [primaryKeep k hk,image]
    exact primary_image _ _ _ (by omega)
  obtain ⟨_,single,vertex,publicLe,cell,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have views : a.pairBase ≤ a.stop := (Nat.le_add_right ..).trans (cell ▸ stop)
  have own : a.ownerBase ≤ a.pairBase := (Nat.le_add_right ..).trans a.source_order.2.2
  have strideBound : a.pairStride ≤ a.stop := by
    have lo := Nat.le_mul_of_pos_right a.pairStride (pow_pos positive 2)
    exact lo.trans ((Nat.le_add_left ..).trans a.orderedViews_before_tables)
  have pinned (k v : ℕ) (hk : k < 112) (operand : a.operand k = some v) (fits : v < 2^w) :
      final ((pub 0).val+k) = v := (prim k hk).trans
    (pins.arenaOperand a old fresh profile gates outputs width off ell operand fits)
  have setup : (rowLayout a.header a.b a.h a.powerBase).Loaded a.n (readings pub) final :=
    ⟨(primaryKeep 59 (by decide)).trans loaded.d,(primaryKeep 60 (by decide)).trans loaded.axes,
      (primaryKeep 61 (by decide)).trans loaded.bc,(primaryKeep 62 (by decide)).trans loaded.power,
      (primaryKeep 63 (by decide)).trans loaded.header,(fieldKeep 7 (by decide)).trans loaded.blocks,
      (fieldKeep 8 (by decide)).trans loaded.bank,fun j hj => (keep (a.powerBase+j) (by
        change a.powerBase+j < a.powerBase+(a.n+1); omega)).trans (loaded.powers j hj)⟩
  have static : readings bootMem (a.header.header+6) = a.rowSelectorBits := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  refine ⟨rfl,setup,(fieldKeep 0 (by decide)).trans actual,(fieldKeep 1 (by decide)).trans claimed,?_,
    (prim 0 (by decide)).trans pins.team,pinned 56 _ (by decide) rfl labelsFit,
    pinned 77 _ (by decide) rfl (own.trans_lt (views.trans_lt stopFit)),
    pinned 78 _ (by decide) rfl ((vpub.trans publicLe).trans_lt (views.trans_lt stopFit)),
    pinned 85 _ (by decide) rfl (views.trans_lt stopFit),pinned 86 _ (by decide) rfl (strideBound.trans_lt stopFit),
    pinned 88 _ (by decide) rfl ((single.trans (vpub.trans publicLe)).trans_lt (views.trans_lt stopFit)),
    (fieldKeep 5 (by decide)).trans axis,(fieldKeep 6 (by decide)).trans static,?_⟩
  · intro x y j
    let k := (CubeLengths.entryOrder a.header.d (a.n+1) ((x,y),j)).val
    have hk : k < a.header.d*a.header.d*(a.n+1) := (CubeLengths.entryOrder _ _ ((x,y),j)).isLt
    exact (keep (a.header.header+13+a.header.entries+k) (by omega)).trans (rows x y j)
  · intro g
    rw [← owners]
    exact scheduled.owners g.val (g.isLt.trans_le groups.ge)

open private read_write from OAI.Computability.BorderVNP.CubeGroupChargeBounds

private theorem canonicalRead {n d blocks b h K s cap : ℕ}
    (select : Packet n d blocks → Selector n K h) (decl : Broadcast n d cap)
    (size : cap = declarationCap n d blocks b h s)
    (spelling : (size ▸ decl : Broadcast n d (declarationCap n d blocks b h s)) = broadcast b s select) :
    readCode (n+1) decl.1 = (chosen b s select).val ∧
    (fun p j => readCode (cap+1) (decl.2 p j)) = subtotals itemRow (crossCount b s select) (chosen b s select) := by
  subst cap
  change decl = broadcast b s select at spelling
  subst decl
  simp only [broadcast,read_write,and_self]

/-- On the canonical passing broadcast, the words available at the end of scheduling
give the physical chosen coordinate and the complete array of true subtotals. -/
theorem Layout.ScannerWords.of_canonicalBroadcast (a : Layout) {frame team : ℕ}
    {owner : Fin a.header.d → ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (select : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h)
    (decl : Broadcast a.n a.header.d a.header.cap)
    (size : a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
    (spelling : (size ▸ decl : Broadcast a.n a.header.d
      (declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)) = broadcast a.b a.s select)
    (words : a.ScannerWords frame team (readCode (a.n+1) decl.1) owner pub mem
      (fun p j => readCode (a.header.cap+1) (decl.2 p j))) :
    a.ScannerWords frame team (Physical.chosen a.b a.s select).val owner pub mem
      (subtotals itemRow (crossCount a.b a.s select) (Physical.chosen a.b a.s select)) := by
  obtain ⟨axis,rows⟩ := canonicalRead select decl size spelling
  rwa [axis,rows] at words

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamOwnedCheckedWords.lean
section

/-! # Capacity and scanner metadata on the actual checked schedule

The physical histogram, greedy owner writes and native capacity comparisons
all run on the memory returned by the minimum check. Their returning traces
supply both the scheduled arrays and the scanner's public operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- From an actual checked frame, the native schedule returns precisely when
the loads it computes meet the per-team and aggregate limits. -/
theorem checked_test_of_frame {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (wl : Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : CheckedFrame wl tl (readings m) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac checkedSchedule r m
      (ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings m)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k) ≤ budget.totalLimit)
      (fun z => ScheduleResult wl tl (readings m) z.mem) := by
  intro budget
  have scheduled := run_schedule pub mac wl tl r m base frame.fields frame.setup frame.fits frame.allocated
    frame.frameFit frame.frame frame.groups frame.weights frame.keepAssign sumFits
  exact checked_test pub mac wl tl r m X scheduled budget rfl
    (base ▸ frame.budgetFields) (base ▸ frame.budgetFits) (base ▸ frame.keepBudget)

end Cube.GroupWeights

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Every returning checked schedule produces its real greedy owner array and all
scanner words for this team. Conversely, meeting the two native capacity limits
gives an execution with these same outputs at the indicated clock bound. -/
theorem Layout.checkedScanner_test {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : GroupWeights.CheckedFrame wl tl (readings minMem) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k < 2^w)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac GroupWeights.checkedSchedule minRegs minMem
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings minMem)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k) ≤ budget.totalLimit)
      (fun z => GroupWeights.ScheduleResult wl tl (readings minMem) z.mem ∧
        a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
          (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val)
          (readings pub) z.mem (fun p j => readCode (a.header.cap+1) (decl.2 p j))) := by
  intro budget
  apply (GroupWeights.checked_test_of_frame pub mac minRegs minMem wl tl X base frame sumFits).mono le_rfl Iff.rfl
  exact fun z hz => ⟨hz,a.scannerWords_of_schedule pub f old fresh profile gates outputs width off ell
    pins decl decoded minimum wl tl hz groups weights totals owners axes primary positive stopFit labelsFit⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRawArenaInputs.lean
section

/-! # Arena inputs for native row scans before the payload is validated -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- A layout-only assignment used to address the native arrays and the single scalar
orientation of a diagonal. No selector or crossing bit is read back from this value. -/
def Layout.addressData (a : Layout) (axis : Fin (a.n+1)) (copies : 1 ≤ a.K) :
    Data a.n a.header.d a.header.blocks a.b a.h a.K a.s :=
  ⟨axis,a.header.packetBase,a.singleBank,fun _ => (⟨0,copies⟩,fun _ => (0,0)),
    fun _ _ _ => false,fun _ _ _ => false,fun _ _ => false⟩

/-- Operands supplied by the actual header, owner vector and physical address allocation,
before any selector or row declaration has been validated. -/
structure Layout.RawInputs (a : Layout) {w : ℕ} (frame team : ℕ)
    (decl : LengthDeclaration a.n a.header.d) (copies : 1 ≤ a.K)
    (owner : Fin a.header.d → ℕ) (pub : Arg → Word w) (m : Memory w) : Prop where
  seed : Seed (a.addressData decl.1 copies) (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase pub m
  allocation : Allocation (a.addressData decl.1 copies) (a.scanner frame team decl.1.val a.rowSelectorBits)
    a.powerBase a.vertexBase a.publicBase w
  fits : (a.scanner frame team decl.1.val a.rowSelectorBits).Fits w
  fields : (a.scanner frame team decl.1.val a.rowSelectorBits).Fields (readings m)
  directory : readings m (frame+78) = a.vertexBase
  owners : ∀ g : Fin a.header.d, readings m (a.ownerBase+g.val) = owner g
  capacity : a.vertexBase+3*vertexPrefix (a.scanner frame team decl.1.val a.rowSelectorBits) (wordOwner owner)
    a.n a.header.blocks (a.header.d*a.header.d) ≤ a.publicBase
  image : CheckImage (LocalRow.rowLayout a.header a.b a.h a.powerBase)
    (source (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase a.n) a.n
    (a.header.header+13) (a.header.header+13+a.header.entries) decl.2 m
  checker : LocalRow.Space (LocalRow.rowLayout a.header a.b a.h a.powerBase) w a.n a.b a.h a.K a.s
    (readings pub 0) (a.header.header+13) (a.header.header+13+a.header.entries)
  labelsFit : a.header.d^(a.n+1) ≤ 2^w
  packetFit : packetTrials a.n a.header.d a.header.blocks*(a.h*a.s) < 2^w
  capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w
  afterScratch : LocalRow.head (LocalRow.rowLayout a.header a.b a.h a.powerBase) a.n a.b a.h a.K a.s+8+a.h ≤ a.singleBank
  checkSafe : ∀ x ∈ source (a.scanner frame team decl.1.val a.rowSelectorBits) a.powerBase a.n,
    LocalRow.Protected a.n a.h (a.header.header+13)
      (LocalRow.head (LocalRow.rowLayout a.header a.b a.h a.powerBase) a.n a.b a.h a.K a.s) x

/-- True readbacks of the initial machine image and one ordered arena give all raw scan operands. -/
theorem Layout.rawInputs_of_words (a : Layout) {w : ℕ} (frame team : ℕ)
    (decl : LengthDeclaration a.n a.header.d) (copies : 1 ≤ a.K)
    (owner : Fin a.header.d → ℕ) (pub : Arg → Word w) (m : Memory w)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    (payload : 0 < a.header.blocks*(a.h*a.b)) (positive : 0 < bankWidth a.n a.b a.h a.K a.s)
    (primary : frame+112 ≤ a.header.header) (stopFit : a.stop < 2^w)
    (fixedFit : LocalRow.templateLimit a.n a.b a.h a.K a.s < 2^w)
    (capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w)
    (words : a.ScannerWords frame team decl.1.val owner (readings pub) (readings m) decl.2) :
    a.RawInputs frame team decl copies owner pub m := by
  let A := a.addressData decl.1 copies
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  let row := TeamRowSources.rowLayout A l a.powerBase
  have eqLayout : row = LocalRow.rowLayout a.header a.b a.h a.powerBase := rfl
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
    ⟨words.frameBase,rfl,rfl,a.rowSelectorBits_eq,(by change row.Loaded a.n _ _; rw [eqLayout]; exact words.setup),words.labelCount,words.singleBase⟩
  have ff : l.Fields (readings m) := by
    have fr := words.frameBase
    have sd := words.setup.d
    have sh := words.setup.header
    change readings m (readings pub 0+59) = a.header.d at sd
    change readings m (readings pub 0+63) = a.header.header at sh
    rw [fr] at sd sh
    exact ⟨words.teamID,sd,sh,words.ownersBase,words.views,words.spacing,words.chosen,words.selectorCount⟩
  refine ⟨seed,a.scanner_allocation frame team decl.1.val a.rowSelectorBits w A rfl rfl primary axes
    alphabet payload positive stopFit finiteCube,a.scanner_fits w frame team decl.1.val primary stopFit sc.frameFit.square,
    ff,words.triples,words.owners,a.scanner_capacity frame team decl.1.val a.rowSelectorBits (wordOwner owner),
    a.checkImage frame team decl.1.val a.rowSelectorBits A m _ axes words.actual words.claimed words.table,
    ?_,sp.2.1.le,sp.2.2,capFit,?_,?_⟩
  · rw [words.frameBase]; exact sc
  · change LocalRow.head row a.n a.b a.h a.K a.s+8+a.h ≤ a.singleBank
    rw [hdr]
    rfl
  · intro x hx
    change LocalRow.Protected a.n a.h (a.header.header+13) (LocalRow.head row a.n a.b a.h a.K a.s) x
    rw [hdr]
    exact a.scanner_checker_protected frame team decl.1.val a.rowSelectorBits primary axes alphabet hx

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRawArenaSides.lean
section

/-! # Inverting the two raw scatter calls on an actual arena view -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter DiagonalResidueRAM OwnedStages OwnedVertex CellDispatch

/-- Physical checker pointers computed from the installed arena. -/
def Layout.checkAddresses (a : Layout) : CheckAddresses :=
  ⟨a.powerBase,a.header.header,a.header.packetBase,a.header.header+13,a.header.header+13+a.header.entries⟩

variable {a : Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mu : Memory w} {r u : Bank w} {es : List (TeamRAM.Event w)}

/-- Read the selector bank of an arbitrary returning strict call in either real directed
orientation. The prefix words and their physical interval are the only routed data required. -/
theorem Layout.RawInputs.strictSide (P : a.RawInputs frame team decl copies owner pub original)
    (p : Symbols a.header.d) (high : Bool) (raw : List Bool) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    let out := a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
    let v := a.checkAddresses
    owner (oriented p high).1 = team →
    (∀ x ∈ src, m x = original x) → readings r 7 = out →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    raw.length = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h →
    Resident src m (l.view q) raw →
    Runs pub mac (OwnedStages.strictSide a.n a.b a.h a.K a.s) r m es u mu →
    CheckWords a.header.blocks a.b a.h a.K a.s v pub decl p.val.1 p.val.2 u mu ∧
      (∀ x ∈ src, mu x = m x) ∧ (∀ j, Control j → j ≠ 7 → u j = r j) ∧
      u 36 = word w (l.view q+raw.length) ∧ readings u 7 = out+(2*a.header.blocks*(a.header.d.choose 2)^a.n)*(3*2^a.n) ∧
      ∃ S : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h,
        raw = commonSelectors S decl.1 p ∧ ∀ z : {z : Packet a.n a.header.d a.header.blocks // z.1.1 decl.1 = p},
          SelectorRead.Stored (readings mu) (v.bank+packetIndex z.val*bankWidth a.n a.b a.h a.K a.s) (S z.val) := by
  intro l q src out v owned same cursor prep len bits run
  let A := a.addressData decl.1 copies
  have room := strict_prefix_room (l := l) P.capacity p high owned
  have before : a.vertexBase ≤ out := Nat.le_add_right ..
  have baseStop : a.vertexBase ≤ a.publicBase := (Nat.le_add_right ..).trans P.capacity
  have singleLow : a.singleBank ≤ a.vertexBase := (Nat.le_add_right ..).trans P.allocation.orderSingles
  have pktLow : a.header.packetBase ≤ a.singleBank := (Nat.le_add_right ..).trans P.allocation.orderPackets
  have curr := P.seed.transfer same
  have fr : (pub 0).val = l.frame := P.seed.frame
  obtain ⟨en,group⟩ := strict_entry P.seed p high r prep
  have sel : r 36 = word w (l.view q) := by
    apply Fin.ext
    exact prep.selectorCursor.trans (word_val _ _ (prep.selectorCursor ▸ (r 36).isLt)).symm
  have space : RawSideSpace a.header.blocks a.b a.h a.K a.s v a.singleBank out decl.1 p pub src := by
    refine ⟨fr ▸ P.allocation.packets,fr ▸ P.allocation.singles,fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase),
      ⟨fr ▸ primary (by decide),fr ▸ primary (by decide)⟩,?_,fun x y j hj => (P.allocation.singleDest baseStop x y hj).1,
      P.allocation.orderPackets,P.allocation.orderPackets.trans (singleLow.trans before),room.trans_lt P.allocation.endFit,?_,P.checker⟩
    · intro z _ x hx
      by_contra! bad
      have off : x-A.packetAddr z < bankWidth a.n a.b a.h a.K a.s := by
        change x-bankAt v.bank _ z < _; omega
      have outside := (P.allocation.packetDest baseStop z off).1
      have le : A.packetAddr z ≤ x := bad.1
      exact outside ((Nat.add_sub_of_le le).symm ▸ hx)
    · intro x hx
      rcases P.allocation.outside hx with low | hi
      · exact .inl (low.trans_le (pktLow.trans (singleLow.trans before)))
      · exact .inr (room.trans hi)
  exact rawStrict_return v decl p high a.singleBank (l.view q) out src raw en group sel cursor curr.loaded
    (P.image.transfer same) (fr ▸ curr.labels) (fr ▸ curr.singles) space len bits run

/-- The real diagonal singleton scatter supplies the public table and endpoint registers
for its checker. The observed private singleton choices are unrestricted. -/
theorem Layout.RawInputs.diagonalSide (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    (∀ x ∈ source l a.powerBase a.n, m x = original x) →
    TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m) →
    Runs pub mac (OwnedStages.diagonalSide a.n) r m es u mu →
    CheckWords a.header.blocks a.b a.h a.K a.s a.checkAddresses pub decl g g u mu := by
  intro l same prep run
  let A := a.addressData decl.1 copies
  let D := A.single g g (l.view (key (g,g))) (l.crossing (key (g,g)))
  have room := (Nat.le_add_right ..).trans P.capacity
  have ready := diagonal_ready P.seed P.allocation g r room same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  exact diagonal_check_words a.checkAddresses decl g D rfl rfl rfl ready.entry ready.selector ready.crossing
    ready.loaded (fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase)) P.checker (P.image.transfer same) ready.prepared
    ready.fields.1 ready.fields.2 ready.labels ready.bank ready.room run

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRawArenaRoles.lean
section

/-! # Native returning roles preserve the raw scan's actual source and cursors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter OwnedStages CellDispatch

variable {a : Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- Actual received selector-prefix words in every directed view incident with the team. -/
def Layout.RawPrefixes (a : Layout) {w : ℕ} (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (owner : Fin a.header.d → ℕ) (raw : Symbols a.header.d → List Bool) (original : Memory w) : Prop :=
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  ∀ p high, owner (oriented p high).1 = team →
    (raw p).length = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h ∧
      Resident (source l a.powerBase a.n) original (l.view (key (oriented p high))) (raw p)

private theorem strictRoleReturn (P : a.RawInputs frame team decl copies owner pub original)
    {raw : Symbols a.header.d → List Bool} (views : a.RawPrefixes frame team decl owner raw original)
    (p : Symbols a.header.d) (high : Bool) (owned : owner (oriented p high).1 = team) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) → readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (strictRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n a.header.d a.header.blocks ∧
      readings t 22 = q ∧ readings t 23 = a.header.d*a.header.d := by
  intro l q src same cursor prep run
  obtain ⟨_,u,mu,_,_,side,checker⟩ := seq_split run
  obtain ⟨len,bits⟩ := views p high owned
  obtain ⟨z,keep,ctrl,_,out,S,_,stored⟩ := P.strictSide p high (raw p) owned same cursor prep len (bits.congr same) side
  let v := a.checkAddresses
  have test := (LocalRow.strictChecked_run pub mac u mu (v.layout a.header.d a.header.blocks a.b a.h) decl.1 p
    a.b a.h a.K a.s v.actual v.claimed S decl.2 z.loaded z.actual z.claimed z.table z.space rfl
    P.labelsFit P.packetFit P.capFit stored z.entry.zero z.entry.one z.entry.axis z.entry.left z.entry.right).sound checker
  have ret := test.2
  refine ⟨fun x hx => (Fin.ext (ret.outside x (P.checkSafe x hx))).trans (keep x hx),?_,
    ret.cursor.trans ((congrArg Fin.val (ctrl 22 (by decide) (by decide))).trans prep.cursor),
    ret.bound.trans ((congrArg Fin.val (ctrl 23 (by decide) (by decide))).trans prep.bound)⟩
  have restore : readings t 7 = readings u 7 := ret.vertex
  rw [restore,out,cursor]
  simp only [l,q,strictVertices,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem diagonalRoleReturn (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (g,g)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) → TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (diagonalRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7 ∧ readings t 22 = q ∧ readings t 23 = a.header.d*a.header.d := by
  intro l q src same prep run
  let A := a.addressData decl.1 copies
  have ready := diagonal_ready P.seed P.allocation g r ((Nat.le_add_right ..).trans P.capacity) same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  obtain ⟨_,vert,cur,bound,_,_,safe,_⟩ := diagonal_role_recover (l := l) (A := A) g ready
    (fr ▸ frame_protected (A := A) (l := l) (power := a.powerBase)) (P.image.transfer same) P.checker P.labelsFit P.capFit P.afterScratch
    P.allocation.orderSingles P.checkSafe run
  exact ⟨safe,vert,cur.trans prep.cursor,bound.trans prep.bound⟩

/-- Invert the real branch selected by the quotient and remainder. Both directed
orientations are included, even when a single team owns both symbols. -/
theorem Layout.RawInputs.visit (P : a.RawInputs frame team decl copies owner pub original)
    {raw : Symbols a.header.d → List Bool} (views : a.RawPrefixes frame team decl owner raw original)
    (q : Fin (a.header.d*a.header.d)) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let src := source l a.powerBase a.n
    wordOwner owner (q.val/l.d) = team → (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q.val →
    TeamRowPrepare.ReadyRow l (readings m) q.val (.ofWords r m) →
    Runs pub mac (if q.val/l.d = q.val%l.d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt →
    (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+(if q.val/l.d = q.val%l.d then 0 else 3*strictVertices a.n l.d a.header.blocks) ∧
      readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
  intro l src owned same cursor prep run
  let v := pairAt a.header.d q
  have keyAt : key v = q.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
  have digits := key_digits v
  rw [keyAt] at digits
  change wordOwner owner (q.val/a.header.d) = team at owned
  have owns : owner v.1 = team := by simpa only [digits.1,wordOwner,dite_eq_left v.1.isLt] using owned
  have eqn : q.val/l.d = q.val%l.d ↔ v.1 = v.2 := by
    change q.val/a.header.d = q.val%a.header.d ↔ _
    rw [digits.1,digits.2]; exact ⟨Fin.ext,congrArg Fin.val⟩
  have strict (p : Symbols a.header.d) (high : Bool) (order : oriented p high = v) (different : v.1 ≠ v.2) :
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
        readings t 22 = q.val ∧ readings t 23 = l.d*l.d := by
    have ho := order.symm ▸ owns
    have k : key (oriented p high) = q.val := (congrArg key order).trans keyAt
    have path := (ite_eq_right (different ∘ eqn.mp)) ▸ run
    have ret := strictRoleReturn P views p high ho same (k.symm ▸ cursor) (k.symm ▸ prep) path
    exact ⟨ret.1,ret.2.1,ret.2.2.1.trans k,ret.2.2.2⟩
  rcases lt_trichotomy v.1 v.2 with lo | eq | hi
  · rw [ite_eq_right (lo.ne ∘ eqn.mp)]
    exact strict ⟨v,lo⟩ false rfl lo.ne
  · rw [ite_eq_left (eqn.mpr eq),Nat.add_zero]
    have k : key (v.1,v.1) = q.val := by rw [eq,show (v.2,v.2) = v from Prod.ext eq.symm rfl]; exact keyAt
    have path := (ite_eq_left (eqn.mpr eq)) ▸ run
    have ret := diagonalRoleReturn P v.1 same (k.symm ▸ prep) path
    exact ⟨ret.1,ret.2.1,ret.2.2.1.trans k,ret.2.2.2⟩
  · rw [ite_eq_right (hi.ne' ∘ eqn.mp)]
    exact strict ⟨v.swap,hi⟩ true rfl hi.ne'

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeTeamRawPhysicalScans.lean
section

/-! # Recovering distributed selector scans from the actual returned team programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CubeArena Physical Physical.Owned Scatter TeamRowSources TeamRowPrepare VPVNP.BurstRAM

variable {a : CubeArena.Layout} {teams w : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → Fin teams} {frame : Fin teams → ℕ}
variable {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
variable {original : Fin teams → Memory w} {raw : Symbols a.header.d → List Bool}

/-- The native group returns, physical frame words and the raw delivered prefixes give
the complete distributed scan. Every preservation assertion in the row induction is
obtained from the genuine scatter and checker of the reached branch. -/
theorem RawScans.of_physical
    (input : ∀ team : Fin teams, a.RawInputs (frame team) team.val decl copies (fun g => (owner g).val) (pub team) (original team))
    (views : ∀ team : Fin teams, a.RawPrefixes (frame team) team.val decl (fun g => (owner g).val) raw (original team))
    (returns : ∀ team, ∃ r es t mt, Runs (pub team) (mac team) (ownedGroups a.n a.b a.h a.K a.s) r (original team) es t mt) :
    Nonempty (RawScans owner pub mac decl raw a.header.blocks a.b a.h a.K a.s) := by
  let l (team : Fin teams) := a.scanner (frame team) team.val decl.1.val a.rowSelectorBits
  let num := fun g : Fin a.header.d => (owner g).val
  let old (team : Fin teams) (m : Memory w) := ∀ x ∈ source (l team) a.powerBase a.n, m x = original team x
  let J (team : Fin teams) (q : ℕ) (v : Word w) (m : Memory w) :=
    old team m ∧ v.val = a.vertexBase+3*vertexPrefix (l team) (wordOwner num) a.n a.header.blocks q
  have inventory (team : Fin teams) (m : Memory w) (same : old team m) :
      (l team).Fields (readings m) ∧ readings m ((l team).frame+78) = a.vertexBase ∧
        ∀ g < (l team).d, readings m ((l team).ownerBase+g) = wordOwner num g :=
    source_inventory (l := l team) (input team).fields (input team).directory (input team).owners same
  have visit (team : Fin teams) (q : ℕ) (hq : q < (l team).d*(l team).d)
      (owned : wordOwner num (q/(l team).d) = (l team).teamID) (r : Bank w) (m : Memory w) (same : old team m)
      (cursor : readings r 7 = a.vertexBase+3*vertexPrefix (l team) (wordOwner num) a.n a.header.blocks q)
      (prep : ReadyRow (l team) (readings m) q (.ofWords r m)) (es t mt)
      (run : Runs (pub team) (mac team)
        (if q/(l team).d = q%(l team).d then diagonalRole a.n a.b a.h a.K a.s else strictRole a.n a.b a.h a.K a.s) r m es t mt) :
      old team mt ∧ readings t 7 = readings r 7+(if q/(l team).d = q%(l team).d then 0 else 3*strictVertices a.n (l team).d a.header.blocks) ∧
        readings t 22 = q ∧ readings t 23 = (l team).d*(l team).d := by
    have obs := (input team).visit (views team) ⟨q,hq⟩ owned same cursor prep run
    exact ⟨fun x hx => (obs.1 x hx).trans (same x hx),obs.2⟩
  have advance (team : Fin teams) {q r m es t mt} (hq : q < (l team).d*(l team).d) (start : J team q (r 7) m)
      (prep : ReadyRow (l team) (readings m) q (.ofWords r m))
      (run : Visit (pub team) (mac team) (l team) (strictRole a.n a.b a.h a.K a.s)
        (diagonalRole a.n a.b a.h a.K a.s) q r m es t mt) : J team (q+1) (t 7) mt := by
    have bounded : q/(l team).d < (l team).d := (pairAt (l team).d ⟨q,hq⟩).1.isLt
    have word := (inventory team m start.1).2.2 _ bounded
    cases run with
    | skip miss =>
      have foreign : wordOwner num (q/(l team).d) ≠ (l team).teamID := fun h => miss (word.trans h)
      exact ⟨start.1,by simpa only [vertexPrefix,Finset.sum_range_succ,foreign,false_and,ite_false,Nat.add_zero] using start.2⟩
    | offDiagonal mine diff run =>
      have own := word.symm.trans mine
      have ret := visit team q hq own r m start.1 start.2 prep _ _ _ (by simpa only [ite_eq_right diff] using run)
      refine ⟨ret.1,?_⟩
      have v := ret.2.1
      change readings _ 7 = _
      rw [v,ite_eq_right diff,show readings r 7 = _ from start.2]
      simp only [vertexPrefix,Finset.sum_range_succ,own,diff,true_and,ne_eq,not_false_eq_true,ite_true,Nat.mul_add,Nat.add_assoc]
    | onDiagonal mine eq run =>
      have own := word.symm.trans mine
      have ret := visit team q hq own r m start.1 start.2 prep _ _ _ (by simpa only [ite_eq_left eq] using run)
      refine ⟨ret.1,?_⟩
      change readings _ 7 = _
      rw [ret.2.1,ite_eq_left eq,Nat.add_zero,show readings r 7 = _ from start.2]
      simp only [vertexPrefix,Finset.sum_range_succ,eq,ne_self_iff_false,and_false,ite_false,Nat.add_zero]
  have history (team : Fin teams) : ∃ z m rows gs u mu, J team 0 (z 7) m ∧ ReturnedRows (pub team) (mac team) (l team)
      (strictRole a.n a.b a.h a.K a.s) (diagonalRole a.n a.b a.h a.K a.s) 0 z m rows gs u mu := by
    obtain ⟨r,es,t,mt,run⟩ := returns team
    obtain ⟨H,zero,_⟩ := ownedGroups_return_induction a.n a.header.blocks a.b a.h a.K a.s
      (l team) (wordOwner num) (fun _ => old team) a.vertexBase (input team).fits (input team).seed.frame
      (fun _ _ => rfl) (fun _ => inventory team) (fun _ _ _ _ same => same) (visit team) run
    exact ⟨H.scanStart,original team,H.rows,H.rowEvents,H.afterScan,H.pre,⟨fun _ _ => rfl,by simpa [vertexPrefix,readings] using zero⟩,H.history⟩
  refine ⟨{
    scanLayout := l
    dimension := fun _ => rfl
    resident := J
    history := history
    advance := advance
    owns := ?_
    strict := ?_
    diagonal := ?_ }⟩
  · intro x y v m hs
    simpa only [wordOwner,dite_eq_left x.isLt,num,l,CubeArena.Layout.scanner] using (inventory (owner x) m hs.1).2.2 x.val x.isLt
  · intro p r m gs u mu start prep side
    let team := owner p.val.1
    have owned : num (oriented p false).1 = team.val := rfl
    obtain ⟨len,read⟩ := views team p false owned
    obtain ⟨word,_,_,_,_,S,eqn,stored⟩ := (input team).strictSide p false (raw p) owned start.1 start.2 prep
      len (read.congr start.1) side
    exact ⟨a.checkAddresses,word,S,eqn,stored⟩
  · intro g r m gs u mu start prep side
    exact ⟨a.checkAddresses,(input (owner g)).diagonalSide g start.1 prep side⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISAScheduleClockRawRows.lean
section

/-! # Measuring a returned row from the unvalidated local receive buffer

The native packet stage recovers the selectors of the visited row. Its own
checker forces the received cut length to be the subtotal for these selectors.
This identifies every received cut bit with an actual packet lane or singleton
slot of this row, independently of declarations or guesses on other teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube BorderVNP.Cube.Tally Physical Physical.Owned Scatter Padding.Banks
open TeamRows TeamRowSources TeamRowClock RoutingISA.CubeArena RoutingISA.OwnedStages VPVNP.BurstRAM

variable {a : CubeArena.Layout} {w frame team : ℕ} {decl : LengthDeclaration a.n a.header.d} {copies : 1 ≤ a.K}
variable {owner : Fin a.header.d → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
set_option maxHeartbeats 1600000

variable {original m mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}

/-- Each owned endpoint contains a list of bits of its advertised length.
Even the two lists at a co-located pair may be supplied independently. -/
def LocalReceived (a : CubeArena.Layout) {w : ℕ} (frame team : ℕ) (decl : LengthDeclaration a.n a.header.d)
    (owner : Fin a.header.d → ℕ) (original : Memory w) : Prop :=
  let l := a.scanner frame team decl.1.val a.rowSelectorBits
  ∀ p high, owner (oriented p high).1 = team → ∃ xs : List Bool,
    xs.length = SharedRows.reserved a.header.blocks a.K a.h decl p ∧
      Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original (l.view (key (oriented p high))) xs

/-- Measure a genuine strict return from its current raw bits and decoded arena.
Only the returned checker at this endpoint is needed to recover its cut length. -/
theorem rawStrictRole_measured (P : a.RawInputs frame team decl copies owner pub original)
    (views : LocalReceived a frame team decl owner original)
    (p : Symbols a.header.d) (high : Bool) (owned : owner (oriented p high).1 = team) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    let q := key (oriented p high)
    let src := source l a.powerBase a.n
    (∀ x ∈ src, m x = original x) →
    readings r 7 = a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q →
    TeamRowPrepare.ReadyRow l (readings m) q (.ofWords r m) →
    Runs pub mac (strictRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 (oriented p high).1 (oriented p high).2 ∧
      (∀ x ∈ src, mt x = m x) ∧ readings t 7 = readings r 7+3*strictVertices a.n l.d a.header.blocks ∧
      readings t 22 = q ∧ readings t 23 = l.d*l.d := by
  intro l q src same cursor prep run
  obtain ⟨xs,size,read⟩ := views p high owned
  let width := rowSelectorBits a.n a.header.d a.header.blocks a.K a.h decl.1 (Sym2.mk p.val.1 p.val.2)
  have fit : width ≤ xs.length := size ▸ Nat.le_add_right ..
  have plen : (xs.take width).length = width := by simp only [List.length_take,Nat.min_eq_left fit]
  have count : width = 2*a.header.blocks*(a.header.d.choose 2)^a.n*selectorWidth a.n a.K a.h := by
    rw [show width = _ from strict_rowSelectorBits a.K a.h decl.1 p]
    simp [selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]
  have prefixRead : Resident src m (l.view q) (xs.take width) := by
    simpa only [rawChunk,List.drop_zero,Nat.add_zero] using
      ((resident_views (power := a.powerBase) (n := a.n) read).congr same).chunk 0 width (Nat.zero_le _)
  obtain ⟨_,u,mu,_,_,stage,checker⟩ := CellDispatch.seq_split run
  obtain ⟨words,sourceKeep,regKeep,_,vertex,S,encoded,stored⟩ :=
    P.strictSide p high (xs.take width) owned same cursor prep (plen.trans count) prefixRead stage
  let v := a.checkAddresses
  have checked := (LocalRow.strictChecked_run pub mac u mu (v.layout a.header.d a.header.blocks a.b a.h)
    decl.1 p a.b a.h a.K a.s v.actual v.claimed S decl.2 words.loaded words.actual words.claimed words.table
    words.space rfl P.labelsFit P.packetFit P.capFit stored words.entry.zero words.entry.one
    words.entry.axis words.entry.left words.entry.right).sound checker
  have slen : (xs.drop width).length = subtotals itemRow (crossCount a.b a.s S) decl.1
      (Sym2.mk p.val.1 p.val.2) decl.1 := by
    apply Eq.trans _ (checked.1 decl.1).symm
    rw [List.length_drop,size]
    exact Nat.add_sub_cancel_left ..
  let suffix := (rowCrossEquiv a.b a.s S decl.1 p).symm ⟨xs.drop width,slen⟩
  let A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s :=
    ⟨decl.1,a.header.packetBase,a.singleBank,S,fun _ _ _ => false,rowSupply suffix,
      SingleRowData.extendSlots (rowSingleton suffix)⟩
  let sel := commonSelectors A.select A.axis p
  let cut := commonCrossings a.b A.axis p A.select A.supply (fun z => A.value z.1.val z.2)
  have co : cut = xs.drop width := by
    have val : (fun z : SingleSlot a.n a.header.d a.header.blocks (a.h*a.b) => A.value z.1.val z.2) = rowSingleton suffix :=
      funext (SingleRowData.extendSlots_apply _)
    dsimp only [cut]
    rw [val]
    exact commonCrossings_decode a.b a.s S decl.1 p ⟨xs.drop width,slen⟩
  have spelling : xs = sel++cut := by rw [co,show sel = xs.take width from encoded.symm,List.take_append_drop]
  have resident : Resident (Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) original (l.view q) (sel++cut) :=
    spelling ▸ read
  let out := a.vertexBase+3*vertexPrefix l (wordOwner owner) a.n a.header.blocks q
  have before : a.vertexBase ≤ out := Nat.le_add_right ..
  have room := strict_prefix_room (l := l) P.capacity p high owned
  have seed : Seed A l a.powerBase pub original := ⟨P.seed.frame,P.seed.alphabet,P.seed.axis,P.seed.selectorCount,
    P.seed.loaded,P.seed.labels,P.seed.singles⟩
  have z := P.allocation
  have alloc : Allocation A l a.powerBase a.vertexBase a.publicBase w :=
    ⟨z.packets,z.singles,z.orderPackets,z.orderSingles,z.endFit,z.frame,z.header,z.declaration,z.owners,z.powers,z.views⟩
  have ready := strict_ready seed alloc p high r out cursor before room same prep
    (by simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] sel cut (by simpa using resident))
    (Resident.slice sel cut [] (by simpa using resident))
  have sep (x : ℕ) (hx : x ∈ src) :
      x < out ∨ out+(2*a.header.blocks*(a.header.d.choose 2)^a.n)*(3*2^a.n) ≤ x := by
    rcases alloc.outside hx with low | above
    · have first : A.packetBase ≤ A.singleBase := (Nat.le_add_right ..).trans alloc.orderPackets
      have second : A.singleBase ≤ a.vertexBase := (Nat.le_add_right ..).trans alloc.orderSingles
      exact .inl (low.trans_le (first.trans (second.trans before)))
    · exact .inr (room.trans above)
  refine ⟨?_,fun x hx => (Fin.ext (checked.2.outside x (P.checkSafe x hx))).trans (sourceKeep x hx),?_,
    checked.2.cursor.trans ((congrArg Fin.val (regKeep 22 (by decide) (by decide))).trans prep.cursor),
    checked.2.bound.trans ((congrArg Fin.val (regKeep 23 (by decide) (by decide))).trans prep.bound)⟩
  · exact strictRole_return_cost (A.packet p high (l.view q) (l.crossing q)) (A.side a.powerBase l.header out) ready
      v.actual v.claimed decl.2 (P.image.transfer same) P.checker P.labelsFit P.packetFit P.capFit sep run
  · have restore : readings t 7 = readings u 7 := checked.2.vertex
    change readings t 7 = readings r 7+3*strictVertices a.n a.header.d a.header.blocks
    rw [restore,vertex,cursor]
    simp only [l,q,strictVertices,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- A diagonal visit uses the real layout and private singleton choices. It has
no received selector or crossing input. -/
theorem rawDiagonalRole_cost (P : a.RawInputs frame team decl copies owner pub original) (g : Fin a.header.d) :
    let l := a.scanner frame team decl.1.val a.rowSelectorBits
    (∀ x ∈ source l a.powerBase a.n, m x = original x) →
    TeamRowPrepare.ReadyRow l (readings m) (key (g,g)) (.ofWords r m) →
    Runs pub mac (diagonalRole a.n a.b a.h a.K a.s) r m es t mt →
    traceCost es ≤ physicalRoleTicks a.header.blocks a.b a.h a.K a.s decl.1 g g := by
  intro l same prep run
  let A := a.addressData decl.1 copies
  have before : a.vertexBase ≤ a.publicBase := (Nat.le_add_right ..).trans P.capacity
  have ready : DiagonalReady A l a.powerBase g pub r m := diagonal_ready P.seed P.allocation g r before same prep
  have fr : (pub 0).val = l.frame := P.seed.frame
  exact diagonalRole_return_cost (l := l) (pub := pub) (mac := mac) A a.powerBase a.checkAddresses.actual a.checkAddresses.claimed decl.2 g ready
    (by rw [fr]; exact frame_protected (A := A) (l := l) (power := a.powerBase)) (P.image.transfer same)
    P.checker P.labelsFit P.capFit run

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
