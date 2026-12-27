-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily
import OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/FiniteEvaluatorSparseCellSections.lean
section

/-! # Original finite cell sections in the signed sparse arena

The genuine geometric prefix, private box chunks, patched geometry suffix
and merged count occupy their published ranges. Their endpoints protect
the metadata and supply the input bounds of the sparse finite dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator CellSparse CellSparse.Packet CellPacket CellPacket.Supplement
open DiagonalTallyAllocation FiniteEvaluator SparseExterior TypedTaskBuilder

variable {Site : Type} (a : Layout)

/-- Bounds on the actual original chunk stream and patched geometric suffix.
These are read from their published locations in the signed sparse arena. -/
structure Layout.CellSections (o : Batch.Owned Site) : Prop where
  prefixEnd : o.placed.descriptorBase+(descriptors (prefixChunks o.placed)).length=o.layout.tail
  descriptors : o.layout.tail+12≤a.fragments.external
  inputs : ∀ c ∈ prefixChunks o.placed, c.endSource≤a.fragments.external
  geometry : o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length≤a.fragments.external
  merged : a.fragments.limit≤o.layout.merged ∧ o.layout.merged+1≤a.before.limit
  supplement : a.fragments.limit≤o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length≤a.before.limit

/-- All patched descriptor, original-box, geometry and count sources end below
the typed task windows, including empty records. -/
theorem Layout.CellSections.ranges {o : Batch.Owned Site} (sections : a.CellSections o) :
    o.typed.cell.descriptorBase+3*o.typed.cell.chunks.length≤a.before.limit ∧
      ∀ c ∈ o.typed.cell.chunks, c.endSource≤a.before.limit := by
  have low : a.fragments.external≤a.before.limit := by
    rw [a.before.footprint]
    have start : a.before.start=a.fragments.limit := rfl
    have room : a.fragments.external≤a.fragments.limit := by dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
    omega
  have prefixEnd := sections.prefixEnd
  rw [descriptors_length] at prefixEnd
  constructor
  · change o.placed.descriptorBase+3*(prefixChunks o.placed++tailChunks o.layout o.placed o.geometry o.extra).length≤_
    rw [List.length_append,show (tailChunks o.layout o.placed o.geometry o.extra).length=4 from rfl,Nat.mul_add,←Nat.add_assoc,prefixEnd]
    exact sections.descriptors.trans low
  · intro c hc
    change c ∈ prefixChunks o.placed++tailChunks o.layout o.placed o.geometry o.extra at hc
    rcases List.mem_append.mp hc with before|after
    · exact (sections.inputs c before).trans low
    · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at after
      have geom := sections.geometry.trans low
      have merged := sections.merged.2
      have supplement := sections.supplement.2
      rcases after with rfl|rfl|rfl|rfl <;> simp only [Chunk.endSource,List.length_cons,List.length_nil] <;> omega

variable {w : ℕ} (team frame offsets ctl live ports : ℕ) (raw : ℕ → ℕ)
variable (placed : ℕ → Placed Site) (geometry : ℕ → ℕ) (extra : ℕ → List Record)
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "src" => Batch.produced R raw placed geometry extra
local_atom "taskCount" => TypedTaskBuilder.Layout.before (CellControlRows.Layout.toLayout R) raw (TypedTaskBuilder.Layout.cells (CellControlRows.Layout.toLayout R))

/-- All primary words, eight task controls, per-cell report tails and global
call owners are disjoint from the real merged counts and twelve patched
descriptor words of every owned cell. -/
theorem Layout.produced_meta (place : a.SparsePlacement frame ctl)
    (room : (R).toLayout.Room raw w)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=
      3*((placed c).parts.length+3)) : Reports.MetaOutside (R).toLayout taskCount src := by
  have order := a.sparse_order place.cells
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have bank : a.cube.cellBank≤a.before.merged := order.1.trans (order.2.1.trans (frag.trans order.2.2.1))
  have tails : a.before.tailWidths+a.cube.cells≤a.before.merged := by
    have cells := place.cells
    dsimp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement]
    change a.before.tailWidths+a.cube.cells≤a.before.tailWidths+a.p.report.cells+_+_
    omega
  have low : a.cube.cellBank≤a.before.tailWidths := order.1.trans (order.2.1.trans frag)
  have limit : a.before.merged+a.cube.cells≤a.before.limit :=
    order.2.2.2.1.trans ((Nat.le_add_right ..).trans order.2.2.2.2.1)
  intro i hi
  obtain ⟨merged,_,endAt,beginAt⟩ := produced_addresses R raw placed geometry extra room hi span
  have gc : globalCell (R).toLayout raw i<a.cube.cells := (global_spec (R).toLayout raw hi).1
  change (src i).layout.merged=a.before.merged+globalCell (R).toLayout raw i at merged
  change (src i).layout.tail+12<a.p.sorted+a.p.padded at endAt
  change a.p.sorted≤(src i).layout.tail at beginAt
  have before := place.beforeBank
  have primary := place.primary
  have ctlStart := place.beforeControl
  have sorted := place.sortedBank
  have away (z : ℕ) (sort : z<a.p.sorted ∨ a.p.sorted+a.p.padded≤z)
      (mrg : z<a.before.merged ∨ a.before.merged+a.cube.cells≤z) : (src i).cell.Outside z := by
    change z≠(src i).layout.merged ∧ (z<(src i).layout.tail ∨ (src i).layout.tail+12≤z)
    omega
  refine ⟨fun j hj => away (frame+j) (.inl (by omega)) (.inl (by omega)),?_,?_⟩
  · intro j hj
    have sep := place.controller
    exact away (ctl+j) (by omega) (.inl (by omega))
  · intro c hc
    change c<a.cube.cells at hc
    exact ⟨away (a.before.tailWidths+c) (.inr (by omega)) (.inl (by omega)),
      away (a.before.limit+3*c) (.inr (by omega)) (.inr (by omega))⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedProducedSections.lean
section

/-! # Source intervals of the actual signed sparse tasks

The public packet supplies the geometry beneath the sorted marker bank. Each
opaque chunk instead uses its receiving site's bounded slot. After the two
sources are concatenated, only the per-cell supplement and its merged count
address the later report allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock CellPacket CellPacket.Supplement CellSparse
open CellSparse.Packet CellSparse.Packet.Source DiagonalTallyAllocation TypedTaskBuilder
open private chunk_intervals from OAI.Computability.BorderVNP.PackedLocatedEmitterOperands

variable {Site : Type} {w : ℕ} (a : Layout) (team frame offsets ctl live ports : ℕ)
    (raw : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)

set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "src" => Batch.produced R raw p geom extra
local_atom "num" => (R).before raw (R).cells

/-- In native owner order every row of the genuine descriptor prefix and all
supplemental/merged operands lie in the sparse writer's protected source regions.
Only opaque slots that occur in a particular cell's packet require a bound. -/
theorem Layout.produced_signed_sections (place : a.SparsePlacement frame ctl)
    (room : (R).toLayout.Room raw w)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1 =
      3*((p c).parts.length+3))
    (publicEnd : ∀ c < (R).cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (p c).boxes →
      (p c).slot j+(p c).headerWidth+(boxBody ((p c).factors j)).length ≤ a.fragments.external)
    (supp : ∀ c < (R).cells, ((extra c).flatMap record).length ≤ (R).stride)
    (ends : ∀ i < num, (src i).placed.descriptorBase+(descriptors (prefixChunks (src i).placed)).length=(src i).layout.tail)
    {i : ℕ} (hi : i < num) : a.CellSections (src i) := by
  let c := globalCell (R).toLayout raw i
  have hc : c < (R).cells := (global_spec (R).toLayout raw hi).1
  have order := a.sparse_order place.cells
  have stop : a.fragments.start ≤ a.fragments.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]
    omega
  have sorted : (R).sorted+(R).padded ≤ a.fragments.external :=
    place.sortedBank.trans (order.1.trans (order.2.1.trans stop))
  have positions := produced_addresses R raw p geom extra room hi span
  have whole : (p c).parts=prefixParts (p c)++[.publicWords (fieldList record (p c).rows++fieldList vector (p c).reports)] := rfl
  have atEnd := publicEnd c hc
  rw [whole,List.flatMap_append,List.flatMap_singleton] at atEnd
  simp only [Part.publicBuffer,List.length_append] at atEnd
  have old := chunk_intervals (p c).slot (p c).headerWidth (p c).factors (prefixParts (p c)) (p c).publicBase
    (R).sorted 0 a.fragments.external (by omega) (by
      intro j member
      have inside : Sum.inr j ∈ (p c).boxes := by
        obtain h | h := List.mem_cons.mp member
        · contradiction
        · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
          cases b with
          | inl fs => contradiction
          | inr k => cases eq; exact hb
      exact ⟨Nat.zero_le _,slots c hc j inside⟩)
  have lower : a.fragments.limit ≤ a.before.supplement := Nat.le_add_right ..
  have total := Nat.mul_le_mul_right a.before.bound.supplementStride (Nat.succ_le_of_lt (hc.trans_le place.cells))
  rw [Nat.succ_mul] at total
  change c*a.before.bound.supplementStride+a.before.bound.supplementStride ≤ a.before.bound.cells*a.before.bound.supplementStride at total
  have tail : a.before.supplement+a.before.bound.cells*a.before.bound.supplementStride ≤ a.before.limit := by
    change a.before.counters ≤ a.before.limit
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged]
    omega
  have upper := supp c hc
  change ((extra c).flatMap record).length ≤ a.before.bound.supplementStride at upper
  refine ⟨ends i hi,positions.2.2.1.le.trans sorted,?_,?_,?_,?_⟩
  · intro chunk member
    rcases old chunk member with lo | ⟨_,h⟩
    · exact lo.trans ((Nat.le_add_right ..).trans sorted)
    · exact h
  · change geom c+1+((p c).rows.flatMap record).length+(fieldList vector (p c).reports).length ≤ a.fragments.external
    rw [geometry c hc]
    simp only [fieldList,List.length_cons] at atEnd ⊢
    omega
  · change a.fragments.limit ≤ a.before.merged+c ∧ a.before.merged+c+1 ≤ a.before.limit
    have bound : c+1 ≤ a.cube.cells := hc
    have merged := order.2.2.1
    have later := order.2.2.2.1
    have last := order.2.2.2.2.1
    omega
  · change a.fragments.limit ≤ a.before.supplement+a.before.bound.supplementStride*c ∧
      a.before.supplement+a.before.bound.supplementStride*c+((extra c).flatMap record).length ≤ a.before.limit
    rw [Nat.mul_comm a.before.bound.supplementStride c]
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedProducedSafety.lean
section

/-! # Disjoint signed task ranges on the native owner scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock CellPacket CellPacket.Supplement CellSparse
open CellSparse.Packet CellSparse.Packet.Source DiagonalTallyAllocation TypedTaskBuilder SparseExterior

variable {Site : Type} {w : ℕ} (a : Layout) (team frame offsets ctl live ports : ℕ)
    (raw : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (m : Memory w) (cells : ℕ → SparseExterior.Owned)

set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "num" => (R).before raw (R).cells
local_atom "src" => Batch.produced R raw p geom extra
local_atom "sl" => batchLayout a frame ctl num
local_atom "cell" => fun i => cells (globalCell (R).toLayout raw i)
local_atom "task" => fun i => ((cell) i).typed sl (src i).typed

/-- The true seven-word task row, the occupied source intervals and two real
allocator strides supply all three memory-disjointness premises of the signed
argument serializer. Rows may be empty and the same cell's two private
bursts retain their original source addresses. -/
theorem Layout.produced_sparse_safety (place : a.SparsePlacement frame ctl) (room : (R).toLayout.Room raw w)
    (image : readings m=(R).toLayout.published raw)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=
      3*((p c).parts.length+3))
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (sections : MergeSections R p geom extra)
    (rows : ∀ i < num, MergeFields (src i) (R).tasks (R).four i m)
    (bounds : ∀ i < num, a.CellSections (src i))
    (globals : ∀ c < (R).cells, (R).owner raw c=(R).team → (cells c).global=c)
    (bytes : ∀ c < (R).cells, (R).owner raw c=(R).team → (cells c).field.bytes.length ≤ a.fragments.stride)
    (fits : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride) :
    MergeRanges src num (R).tasks (R).four ∧
    (∀ i < num, ∀ addr, TypedSources (src i).typed addr → inputRegion a num addr) ∧
    (R).toLayout.Arenas raw w task := by
  have arena := MergeArena.of_signed_layout R a team frame offsets ctl rfl place.cells place.sortedBank rfl rfl rfl rfl rfl
  have merge := MergeRanges.of_sections R raw p geom extra arena sections room span rank (fun i hi => (rows i hi).prefixEnd)
  have global (i : ℕ) (hi : i < num) : ((cell) i).global<a.fragments.cells := by
    have hc := (global_spec (R).toLayout raw hi).1
    exact (globals _ hc (global_spec (R).toLayout raw hi).2.1) ▸ hc
  have lengths (i : ℕ) (hi : i < num) := bytes _ (global_spec (R).toLayout raw hi).1 (global_spec (R).toLayout raw hi).2.1
  have rectangles := a.compressed_arenas team frame offsets ctl num w raw cell src m room image rfl
    (fun i hi => (rows i hi).task) global lengths
    (fun i hi => (bounds i hi).ranges.1) (fun i hi => (bounds i hi).ranges.2) fits
  refine ⟨merge,?_,rectangles.1⟩
  intro i hi addr touched
  let b := bounds i hi
  exact supplemental_inputRegion a num (src i) b.prefixEnd b.descriptors b.inputs b.geometry b.merged b.supplement touched

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedLaunchedCells.lean
section

/-! # The signed argument source on the attained sparse emission and task return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {w n : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type} {pub : Arg → Word w} (mac : TeamOpcode.Macros w 8) (s : Bank w)

set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 1400000 in
/-- The canonical sparse argument input and its submitted logical cells are
chosen on the actual post-report RAM. Every consumed row is the one assigned
to this team's compact ordinal. The same sampled report bits, immutable
geometry, private clock and physical packed words feed the native evaluator. -/
theorem SparseEmission.signed_call_input {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (ownerOrder : ∀ i, (row i).number.val=idx i.val)
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length)
    (description : ℕ)
    (originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description)
    (sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride)
    (stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built)
    (sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride)
    (paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25) :
    ∃ arg : SparseCallInput pub patch.built, ∃ decoded : SparseArgumentCells n arg,
      decoded.rows.cells=logical ∧
      decoded.rows.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra arg ∧
      arg.count=num ∧ arg.owned=os ∧ arg.tasks=task ∧ (∀ i : Fin num, arg.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) ∧
      ∀ r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s patch.built,
        ∃ result : GeneratedCells SparseExterior.driver n pub r.val.2.2,
          result.cell=logical ∧ result.payload=decoded.rows.payload ∧
          let f := CellDispatch.Frame.ofMemory pub r.val.2.2
          f.base+3*f.count≤2^w := by
  let p := patch.placed
  let gs := patch.geometry
  let extra := patch.extra
  have bounds := e.globalCells_bounds row ownerOrder
  have receipt := e.globalCells_initial row ownerOrder patch place geo limit
  have span := patch.span
  have order := a.sparse_order place.cells
  have part : a.fragments.start ≤ a.fragments.external ∧ a.fragments.external ≤ a.fragments.limit := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.limit,FragmentArena.Layout.counts]
    omega
  have addresses : (R).sorted+(R).padded ≤ a.before.merged ∧ ctl+37 ≤ a.before.merged ∧
      ctl+37 ≤ a.fragments.start ∧ frame+112 ≤ a.fragments.start := by
    have bankStart := order.1.trans order.2.1
    have bankMerged := bankStart.trans (part.1.trans (part.2.trans order.2.2.1))
    exact ⟨place.sortedBank.trans bankMerged,place.beforeBank.trans bankMerged,
      place.beforeBank.trans bankStart,place.beforeControl.trans ((Nat.le_add_right ..).trans (place.beforeBank.trans bankStart))⟩
  have high₀ : a.before.merged+a.cube.cells ≤ a.before.limit := order.2.2.2.1.trans
    ((Nat.le_add_right ..).trans order.2.2.2.2.1)
  have calls := patch.room.calls
  change a.before.limit+3*a.cube.cells<2^w at calls
  have four : a.before.four+4*a.cube.cells≤a.before.limit := by
    have cap := Nat.mul_le_mul_left 4 place.cells
    change 4*a.cube.cells ≤ 4*a.before.bound.cells at cap
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six]
    omega
  have width : raw (frame+30)=w := by
    rw [e.original _ (by rw [geo.control]; have := place.beforeControl; omega) (.inl (by omega))]
    exact word
  have loaded (j : ℕ) (hj : j ∈ [11,17,31,32,34,35,36]) : raw (ctl+j)=a.controls j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rw [e.original _ (by rw [geo.control]; omega) (.inl (by omega))]
    exact controls ⟨j,by omega⟩
  have hiSupp : a.fragments.external ≤ (R).supplemental := part.2.trans (Nat.le_add_right ..)
  have sections := MergeSections.of_public_private R p gs extra description publicEnd geometry (fun c hc j hj => by
    obtain ⟨lo,hi,body⟩ := originals c hc j hj
    exact ⟨lo,hi.trans hiSupp,body⟩) sup
  have zones (i : ℕ) (hi : i < num) := a.produced_signed_sections team frame offsets ctl live ports raw p gs extra place patch.room span
    publicEnd geometry (fun c hc j hj => by
      obtain ⟨_,hi,body⟩ := originals c hc j hj
      dsimp only [p]
      omega) sup (fun j hj => (stored j hj).prefixEnd) hi
  obtain ⟨ranges,regions,arenas⟩ := a.produced_sparse_safety team frame offsets ctl live ports raw p gs extra
    patch.built field place patch.room patch.image span rank sections stored zones (fun c hc own => (bounds c hc own).1)
    (fun c hc own => (bounds c hc own).2.1) sizes
  have cap := produced_call_cap (w:=w) (n:=n) a R raw p gs extra field (fun c hc own => (paid c hc own).1)
  have mergedLimit : a.before.merged ≤ a.before.limit := (Nat.le_add_right _ _).trans high₀
  have frameMerged := addresses.2.2.2.trans (part.1.trans (part.2.trans order.2.2.1))
  have controlCalls := addresses.2.1.trans mergedLimit
  have controlTasks : ctl+37 ≤ (R).tasks := controlCalls.trans (Nat.le_add_right ..)
  let input := SparseCallInput.ofOwned (n:=n) pub mac s patch.built a R raw p gs extra field fp taskFields patch.room
    patch.image width (show ctl+36<2^w by omega) (four.trans (by omega)) rfl rfl rfl rfl place.cells loaded span
    ⟨place.primary,frameMerged⟩ ⟨addresses.1.trans mergedLimit,high₀⟩ place.beforeControl ⟨controlCalls,controlTasks⟩ place.controller
    (.inl addresses.2.1) (addresses.2.2.2.trans part.1) stored ranges (fun c hc own => (bounds c hc own).1)
    (fun c hc own => (bounds c hc own).2.1) (fun c hc own => (bounds c hc own).2.2.1)
    (fun c hc own => (bounds c hc own).2.2.2.1) (fun c hc own => (bounds c hc own).2.2.2.2)
    receipt regions arenas cap
  let actual : SparseArgumentCells n input :=
    SparseCallInput.ofOwnedCells pub mac s patch.built a R raw p gs extra field (fun c hc own => (paid c hc own).2)
  have roster : ProducedRoster a R raw p gs extra input := SparseCallInput.ofOwned_roster a R raw p gs extra field
  refine ⟨input,actual,rfl,rfl,roster,rfl,rfl,rfl,fun i => e.globalCells_at row i,?_⟩
  intro r
  rw [input.return_memory r]
  have packed := actual.rows.packed
  have frameKept := input.typed.control.survives.1
  refine ⟨⟨actual.rows.cells,actual.rows.payload,?_⟩,rfl,rfl,?_⟩
  · rw [frameKept]
    exact packed
  · rw [frameKept]
    exact actual.extent

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSparseVisit.lean
section

/-! # The sparse patch on the real signed argument history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (a : SignedTaskArena.Layout)
local_atom "head" => readings pub 0
local_atom "f" => FragmentRows.Layout.fromFrame (readings pub 0) (readings m)

/-- Split a genuine returning argument trace once. The emitter and the patch
obtained from its first two returns name exactly the live memory of its last
three native producers, for all original and supplemental cell descriptors. -/
theorem signed_argument_patch {ctl u v k team offsets live ports : ℕ} (x : Returns SignedPrep.arguments pub mac s m)
    (fit : (f).Fits w (readings m)) (pointer : readings m (head+92)=ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val)
    (before : head+112 ≤ ctl) (start : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count=a.cube.cables) (raw : readings m (head+9)≤a.cube.maxRows)
    (cells : readings m (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w) :
    let visits := (argumentVisitsEquiv pub mac s m).symm x
    let R := a.controlRows team head offsets ctl live ports
    ∃ e : SparseEmission a f m fit cells.symm, e.bank=visits.1.val.2.1 ∧ e.output=visits.1.val.2.2 ∧
      ∀ (Site : Type) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record),
      R.toLayout.Fields (readings e.output) → R.toLayout.Room (readings e.output) w →
      (∀ c < R.cells, readings e.output (R.sorted+R.padded+(R.stops+c))-readings e.output (R.sorted+R.padded+c)-1 =
        3*((p c).parts.length+3)) →
      ∃ patch : SparsePatch (w:=w) Site R (readings e.output), patch.placed=p ∧ patch.geometry=geom ∧ patch.extra=extra ∧
        patch.built=visits.2.1.val.2.2 ∧ ∃ last : Returns
          (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac visits.2.1.val.2.1 patch.built,
          last.val.2.2=x.val.2.2 := by
  intro visits R
  obtain ⟨e,bank,mem⟩ := emission_of_return pub mac s m a fit pointer words before start cables raw cells high visits.1.property
  refine ⟨e,bank,mem,?_⟩
  intro Site p geom extra fields room span
  have checked := TypedTaskBuilder.program_run pub mac e.bank e.output R.toLayout rfl fields room
  obtain ⟨es,t,mt,run,_,image⟩ := checked
  rw [bank,mem] at run
  have state := (visits.2.1.property.unique_of_deterministic (by decide) run).2.2
  let patch : SparsePatch (w:=w) Site R (readings e.output) :=
    ⟨visits.2.1.val.2.2,p,geom,extra,room,(congrArg readings state).trans image,span⟩
  refine ⟨patch,rfl,rfl,rfl,rfl,visits.2.2,?_⟩
  have finish := argumentVisitsEquiv_val pub mac s m visits
  rw [show argumentVisitsEquiv pub mac s m visits=x from Equiv.apply_symm_apply ..] at finish
  exact (congrArg (fun z => z.2.2) finish).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReachedReportCells.lean
section

/-! # Native sparse argument inputs before the report continuation

The fitted cells on the reached task producer supply the sparse input
for the inverse private-report construction. Their rank, descriptor and
bound conditions describe physical rows on the genuine emitted memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {w n : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

/-- Native row numbering, packed records, word extents and private call budgets
on one actual sparse task image. -/
structure ReachedReportCells (description : ℕ) : Prop where
  ownerOrder : ∀ i, (row i).number.val=idx i.val
  rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val)
  publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted
  geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length
  originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description
  sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride
  stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built
  sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride
  paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25

/-- Build the sparse source on this reached typed image before running the
last three argument programs. -/
theorem ReachedReportCells.sparseInput {description u v k : ℕ}
    (facts : ReachedReportCells (n:=n) e patch row description) {pub : Arg → Word w}
    (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (fields : (R).toLayout.Fields raw) : Nonempty (SparseCallInput pub patch.built) := by
  obtain ⟨arg,_⟩ := e.signed_call_input mac s patch row place geo limit fp word controls fields facts.ownerOrder
    facts.rank facts.publicEnd facts.geometry description facts.originals facts.sup facts.stored facts.sizes facts.paid
  exact ⟨arg⟩

end RoutingISA.FragmentRows


namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows SignedTaskArena

variable {w n u v k ctl team offsets live ports : ℕ} {Site : Type} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)

local_atom "head" => readings pub 0
local_atom "mem" => readings m
local_atom "f" => FragmentRows.Layout.fromFrame head mem
local_atom "R" => a.controlRows team head offsets ctl live ports

/-- Construct the post-report argument input from the field rows, packet
descriptors and numerical bounds on the physically reached compact task table.
These conditions can be read before the supplemental, sparse and typed passes. -/
theorem ArgumentInput.ofOwnedCells (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team)) (description : ℕ)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ (patch : SparsePatch (w:=w) Site (R) (readings e.output)), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch rows description) :
    Nonempty (ArgumentInput pub mac s m) := by
  apply ArgumentInput.ofOwnedTask pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry
  intro first e bank output next image
  obtain ⟨patch,built,data,rows,atRows⟩ := reached first e bank output next image
  rw [←built]
  exact atRows.sparseInput e patch rows mac next.val.2.1 place geo high rfl word words
    (e.task_fields ptr place outer calls tasks words)

/-- Use a fitted geometry on every cell as the geometry of the current owner. -/
theorem ArgumentInput.ofReachedCells (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem) (description : ℕ)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ (patch : SparsePatch (w:=w) Site (R) (readings e.output)), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch rows description) :
    Nonempty (ArgumentInput pub mac s m) := by
  exact ArgumentInput.ofOwnedCells (Site:=Site) (n:=n) pub mac s m a fit ptr words place geo cables raw cellCount
    high outer word calls tasks (geometry.atTeam team) description reached

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedProducerMergeRows.lean
section

/-! # The two real task headers on a returning signed report and fragment scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder

variable {w description team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}
    {source : ℕ → ℕ}
local_atom "R" => a.controlRows team frame offsets ctl live ports

/-- Both the four supplemental control words and the seven typed task words
are the physical rows for the same compact owned ordinal after an arbitrary
signed report, real fragment sort, and native task builder. -/
theorem signed_producer_merge_rows {Site : Type} (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (patch : SparsePatch (w:=w) Site (R) (readings e.output))
    (controls : (R).Room w) (image : readings m=(R).published source)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (place : a.SparsePlacement frame ctl) (geomPhysical : SparseGeometry a f offsets ctl)
    {i : ℕ} (member : i<(R).before (readings e.output) (R).cells) :
    let raw := readings e.output
    let c := globalCell (R).toLayout raw i
    let o := Batch.produced (R) raw patch.placed patch.geometry patch.extra i
    raw ((R).offsets+2*(R).cables+c)+raw ((R).tails+c)=(patch.placed c).external.length →
      o.typed.Stored patch.built (R).tasks i ∧
      WordsAt (readings patch.built) ((R).four+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords] ∧
      o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail := by
  intro src c o wires
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have returned := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r, prepareWrites_image] at returned
  have lowRead (z : ℕ) (below : z<banks.bankStart) (away : z≠rl.frame+35) : readings r.val.2.2 z=readings m z := by
    rw [returned]
    exact (alloc.tape _ _).prepare_geometry_word _ _ below away
  have midRead (z : ℕ) (lower : a.before.merged≤z) (upper : z<a.before.limit) : readings r.val.2.2 z=readings m z := by
    rw [returned]
    apply writes_outside
    intro x hx
    rw [prepareWrites,List.mem_append] at hx
    rcases hx with yes|yes
    · rcases (alloc.tape _ _).outsideMiddle x yes with lo|hi
      · exact .inr (lo.trans lower)
      · have above : a.after.start≤a.after.packed := by
          simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
        exact .inl (upper.trans_le (alloc.preBefore.trans (above.trans hi)))
    · obtain rfl := List.mem_singleton.mp yes
      have frameLo := alloc.frameBefore
      have bank := alloc.bankBefore
      have middle : a.before.start≤a.before.merged := by
        simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
      exact .inr (by change rl.frame+35+1≤z; omega)
  have writer := a.cube.writer_order
  have order := a.sparse_order place.cells
  have base := place.beforeControl
  have below := place.beforeBank
  have above : a.cube.pairBase≤a.cube.cellBank := Nat.le_add_right ..
  have owners (j : ℕ) (hj : j<(R).cells) : (R).owner src j=(R).owner source j := by
    let addr := (R).banks+2*j
    have jlt : j<a.cube.cells := hj
    have start : addr < banks.bankStart := by dsimp only [addr]; change a.cube.hostDirectory+2*j<banks.bankStart; rw [physical]; omega
    have hi : addr < a.fragments.start := (physical ▸ start).trans_le (order.1.trans order.2.1)
    have after : a.cube.header.header ≤ addr := by dsimp only [addr]; change _ ≤ a.cube.hostDirectory+2*j; omega
    have clear : addr ≠ (f).control+29 := by
      have bound := geomPhysical.controller
      rw [geomPhysical.control]
      omega
    have beforeRow : readings m addr=source addr := by
      rw [image,CellControlRows.Layout.published]
      have away := controls.inputApart j hj addr (.inl rfl)
      rw [Function.update_of_ne (fun eq => away (.inr (.inr eq))),CellControlRows.image_outside _ _ le_rfl away]
    have earlier := geomPhysical.controller
    change src addr=source addr
    exact (e.original addr clear (Or.inl hi)).trans ((lowRead addr start (by rw [frameEq]; omega)).trans beforeRow)
  have lower : a.fragments.limit≤a.before.four := by
    have off : a.fragments.limit=a.before.tailWidths := rfl
    have bounds := a.before.ordered
    omega
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have held (j : ℕ) (hj : j<(R).before source (R).cells) (k : ℕ) (hk : k<4) :
      src ((R).four+4*j+k)=(R).published source ((R).four+4*j+k) := by
    have jl : j<a.cube.cells := hj.trans_le ((R).before_le source (R).cells)
    have enough : a.cube.cells≤a.before.bound.cells := place.cells
    have bound := a.before.ordered.2.2.2.2.1
    let addr := (R).four+4*j+k
    have lo : a.before.four≤addr := by change _ ≤ a.before.four+4*j+k; omega
    have clear : addr ≠ (f).control+29 := by rw [geomPhysical.control]; omega
    change src addr=(R).published source addr
    rw [←image]
    exact (e.original addr clear (Or.inr (lower.trans lo))).trans (midRead addr (by have := a.before.ordered; omega) (by change a.before.four+4*j+k<a.before.limit; omega))
  have apart (j : ℕ) (hj : j<(R).before src (R).cells) (k : ℕ) (hk : k<4) : ¬(R).outputAt ((R).four+4*j+k) := by
    let addr := (R).four+4*j+k
    have jl : j<a.cube.cells := hj.trans_le ((R).before_le src (R).cells)
    have pay := a.before.ordered.2.2.2.2.1
    have num : a.cube.cells ≤ a.before.bound.cells := place.cells
    have lo : a.before.four≤addr := by change _ ≤ a.before.four+4*j+k; omega
    have high : addr < a.before.limit := by change a.before.four+4*j+k < _; omega
    change ¬(R).outputAt addr
    rintro (⟨x,_⟩|⟨idx,_,eqn⟩|eqn)
    · change a.before.limit+3*a.cube.cells ≤ addr at x
      omega
    · change addr=a.before.limit+3*idx at eqn
      omega
    · change addr=frame+90 at eqn
      omega
  have cellRange := (global_spec (R).toLayout src member).1
  have span : src ((R).sorted+(R).padded+((R).stops+c))-src ((R).sorted+(R).padded+c)-1=
      3*((patch.placed c).parts.length+3) := patch.span c cellRange
  exact Batch.producer_rows (R) source src patch.built patch.placed patch.geometry patch.extra controls patch.room
    patch.image owners held apart member (by change src ((R).sorted+(R).padded+c)<src ((R).sorted+(R).padded+((R).stops+c)); omega) span wires

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReachedSparseInputs.lean
section

/-! # Sparse packet submission on the exact reached public preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock CellMacro.Generator
open CellDispatch CellPacket CellSparse
open scoped Classical

variable {R n w axes b h K s : ℕ} (id : TableEntry axes b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) {u : Fin (R+1)} (p : (U u).Prefix id)

local_atom "mac" => install SparseExterior.driver n (U u).routines
local_atom "v" => visits id U p
local_atom "stages" => (argumentVisitsEquiv (U u).pub mac
  (v).reports.val.2.1 (v).reports.val.2.2).symm (v).arguments

/-- The patched memory and returned typed arguments are those of the
genuine preparation; both the originating logical row and its physical
compressed bits survive relocation along the stated native return. -/
theorem source_of_launched {built : Memory w}
    (address : built=(stages).2.1.val.2.2)
    (arg : SparseCallInput (U u).pub built) (decoded : SparseArgumentCells n arg)
    (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload) :
    ∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload := by
  change built=sparseMemory id U p at address
  subst built
  let data : SparseSource id U p := ⟨arg,decoded⟩
  exact ⟨data,rows,bits⟩

/-- The ownership, allocation, and sparse operand facts of the issued
native task survive the same memory identification. The clock can therefore
be checked on the very source used to reconstruct the private cell. -/
theorem source_of_recorded_launch {built : Memory w}
    (address : built=(stages).2.1.val.2.2)
    (arg : SparseCallInput (U u).pub built) (decoded : SparseArgumentCells n arg)
    (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload)
    {Site : Type} (arena : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (places : ℕ → Placed Site) (geometry : ℕ → ℕ) (extra : ℕ → List Record)
    (roster : ProducedRoster arena l raw places geometry extra arg)
    (saved : (m : Memory w) → SparseCallInput (U u).pub m → Prop) (more : saved built arg) :
    ∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload ∧
      ProducedRoster arena l raw places geometry extra data.source ∧ saved _ data.source := by
  change built=sparseMemory id U p at address
  subst built
  exact ⟨⟨arg,decoded⟩,rows,bits,roster,more⟩

/-- The suffix returned by the real argument patch ends at precisely the
final state of the positive prefix, even if that prefix's subsequent
private checks or reader entry reject. -/
theorem argument_returned_state : (v).arguments.val.2 = p.2.val.2 := by
  let F := SignedPrep.visitsEquiv id (U u).pub mac ((U u).pins p.1).val.2.1 ((U u).pins p.1).val.2.2
  calc
    _ = (F (F.symm p.2)).val.2 := (SignedPrep.visitsEquiv_outState id (U u).pub mac (v)).symm
    _ = _ := congrArg (fun z => z.val.2) (F.apply_symm_apply p.2)

/-- The same sparse physical submission already yields generated private
cells on the terminal prefix memory. The canonical report and sparse-word
readbacks are available before any independent private bank is selected. -/
theorem submitted_source_and_calls {built : Memory w} {bank : Bank w}
    (address : built=(stages).2.1.val.2.2) (arg : SparseCallInput (U u).pub built)
    (decoded : SparseArgumentCells n arg) (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload)
    (last : Returns (.block [Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) (U u).pub mac bank built)
    (returned : last.val.2=(v).arguments.val.2)
    (generated : ∃ c : GeneratedCells SparseExterior.driver n (U u).pub last.val.2.2,
      c.cell=input ∧ c.payload=decoded.rows.payload) :
    (∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload) ∧
    ∃ c : GeneratedCells SparseExterior.driver n (U u).pub p.2.val.2.2,
      c.cell=input ∧ c.payload=payload := by
  refine ⟨source_of_launched id U p address arg decoded input payload rows bits,?_⟩
  have ending := congrArg Prod.snd (returned.trans (argument_returned_state id U p))
  rw [←ending]
  obtain ⟨c,read,raw⟩ := generated
  exact ⟨c,read,raw.trans bits⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPrefixSparseLauncher.lean
section

/-! # The actual signed sparse task launcher at a returning native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local_atom "pub" => (U agent).pub
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "visit" => PinStart.visits id U p
local_atom "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local_atom "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 1600000 in
/-- Submit the padded geometry, immutable typed rows, source segments and
reported bits at the actual argument cut. The very same submission certifies
the source roster used by the per-team clock and the cells inspected at the
final byte of this public preparation. -/
theorem SparseEmission.launched_on_prefix {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (ownerOrder : ∀ i, (row i).number.val=idx i.val)
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length)
    (description : ℕ)
    (originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description)
    (sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride)
    (stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built)
    (sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride)
    (paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25)
    (address : patch.built=(stages).2.1.val.2.2)
    (last : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac bank patch.built)
    (returned : last.val.2=(visit).arguments.val.2) :
    (∃ data : PinStart.SparseSource id U p, data.logicalAt=logical ∧
      data.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra data.source ∧
      data.source.count=num ∧ data.source.owned=os ∧ data.source.tasks=task ∧
      (∀ i : Fin num, data.source.owned i.val=(row i).owned (fit:=fit) (cells:=cells))) ∧
    ∃ out : GeneratedCells SparseExterior.driver n pub p.2.val.2.2, out.cell=logical ∧
      out.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) := by
  obtain ⟨arg,decoded,inputs,bytes,roster,len,owners,tasks,here,runs⟩ :=
    e.signed_call_input mac bank patch row place geo limit fp word controls taskFields ownerOrder rank publicEnd geometry
      description originals sup stored sizes paid
  let saved := fun (m : Memory w) (a : SparseCallInput pub m) =>
    a.count=num ∧ a.owned=os ∧ a.tasks=task ∧ ∀ i : Fin num, a.owned i.val=(row i).owned (fit:=fit) (cells:=cells)
  refine ⟨PinStart.source_of_recorded_launch id U p address arg decoded _ _ inputs bytes a R raw patch.placed patch.geometry
    patch.extra roster saved ⟨len,owners,tasks,here⟩,?_⟩
  obtain ⟨out,localCells,bits,_⟩ := runs last
  have reached := congrArg Prod.snd (returned.trans (PinStart.argument_returned_state id U p))
  rw [←reached]
  exact ⟨out,localCells,bits.trans bytes⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalForwardReachedReportCells.lean
section

/-! # The sparse source on a returning jointly prepared team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local_atom "pub" => (U agent).pub
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "visit" => PinStart.visits id U p
local_atom "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local_atom "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 1200000 in
/-- Transfer the authentic row, report bank and ownership record from the actual
typed construction into the private generator on the same prefix. -/
theorem SparseEmission.source_at_reached {u v k description : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (facts : ReachedReportCells (n:=n) e patch row description) (address : patch.built=(stages).2.1.val.2.2) :
    ∃ native : PinStart.SparseSource id U p, native.logicalAt=logical ∧
      native.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source ∧
      native.source.count=num ∧ native.source.owned=os ∧ native.source.tasks=task ∧
      (∀ i : Fin num, native.source.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) := by
  obtain ⟨arg,decoded,inputs,bytes,roster,len,owners,tasks,here,_⟩ :=
    e.signed_call_input mac bank patch row place geo limit fp word controls taskFields facts.ownerOrder facts.rank
      facts.publicEnd facts.geometry description facts.originals facts.sup facts.stored facts.sizes facts.paid
  let saved := fun (m : Memory w) (a : SparseCallInput pub m) =>
    a.count=num ∧ a.owned=os ∧ a.tasks=task ∧ ∀ i : Fin num, a.owned i.val=(row i).owned (fit:=fit) (cells:=cells)
  exact PinStart.source_of_recorded_launch id U p address arg decoded _ _ inputs bytes a R raw patch.placed patch.geometry
    patch.extra roster saved ⟨len,owners,tasks,here⟩

end RoutingISA.FragmentRows

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube ScheduleClock SignedTaskArena FragmentRows CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {T n w dim b h K symbols : ℕ} (id : TableEntry dim b h K symbols → ℕ)
    (U : Fin (T+1) → PinStart SparseExterior.driver n w) {u : Fin (T+1)} (p : (U u).Prefix id)
    (a : SignedTaskArena.Layout) {qin qgu qg team offsets ctl live ports : ℕ} {Site : Type}
local_atom "pub" => (U u).pub
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local_atom "V" => visits id U p
local_atom "s" => (V).reports.val.2.1
local_atom "m" => (V).reports.val.2.2
local_atom "mem" => readings m
local_atom "head" => readings pub 0
local_atom "f" => FragmentRows.Layout.fromFrame head mem
local_atom "R" => a.controlRows team head offsets ctl live ports
local_atom "parts" => (argumentVisitsEquiv pub mac s m).symm (V).arguments

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3200000 in
/-- The forward source and roster use exactly the emitter, compact typed return and rows
that construct the bare report inverse. The check applies before any private-cell result. -/
theorem source_of_reached_reports (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w qin qgu qg<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team)) (description : ℕ)
    (saved : (e : SparseEmission a f m fit cellCount.symm) → SparsePatch (w:=w) Site (R) (readings e.output) →
      (data : ℕ → ℕ → Bool) → ((i : Fin ((R).before (readings e.output) (R).cells)) → SparseCell a f m data i.val) → Prop)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ patch : SparsePatch (w:=w) Site (R) (readings e.output), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (row : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch row description ∧ saved e patch data row) :
    ∃ (e : SparseEmission a f m fit cellCount.symm), e.bank=(parts).1.val.2.1 ∧ e.output=(parts).1.val.2.2 ∧
      ∃ patch : SparsePatch (w:=w) Site (R) (readings e.output), patch.built=(parts).2.1.val.2.2 ∧
      ∃ (data : ℕ → ℕ → Bool) (row : (i : Fin ((R).before (readings e.output) (R).cells)) →
          SparseCell a f m data i.val) (native : SparseSource id U p),
        let field := e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) row
        let ordinal := globalCell (R).toLayout (readings e.output)
        let inputs := Batch.produced (R) (readings e.output) patch.placed patch.geometry patch.extra
        let layout := batchLayout a head ctl ((R).before (readings e.output) (R).cells)
        let logical := fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field
        ReachedReportCells (n:=n) e patch row description ∧ saved e patch data row ∧ native.logicalAt=logical ∧
        native.bytesAt=(fun c => Packet.input (logical c).directory (logical c).privateWires (field c).field.bytes) ∧
        ProducedRoster a (R) (readings e.output) patch.placed patch.geometry patch.extra native.source ∧
        native.source.count=(R).before (readings e.output) (R).cells ∧
        native.source.owned=(fun i => field (ordinal i)) ∧
        native.source.tasks=(fun i => (field (ordinal i)).typed layout (inputs i).typed) ∧
        (∀ i, native.source.owned i.val=(row i).owned (fit:=fit) (cells:=cellCount.symm)) := by
  have order := a.sparse_order place.cells
  have low := place.beforeBank.trans (order.1.trans order.2.1)
  obtain ⟨e,hb,hm⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl low cables raw cellCount high
    (parts).1.property
  let next : Returns TypedTaskBuilder.program pub mac e.bank e.output :=
    ⟨(parts).2.1.val,by simpa only [hb,hm] using (parts).2.1.property⟩
  have fields := e.task_fields ptr place outer calls tasks words
  have room := e.task_room_owned (team:=team) ptr place geometry high
  obtain ⟨_,_,_,typed,_,image⟩ := TypedTaskBuilder.program_run pub mac e.bank e.output (R).toLayout rfl fields room
  have imageAt := (congrArg readings (next.property.unique_of_deterministic (by decide) typed).2.2).trans image
  obtain ⟨patch,built,data,row,facts,tracked⟩ := reached (parts).1 e hb hm next imageAt
  obtain ⟨native,logical,bytes,roster,count,owners,taskRows,owned⟩ := SparseEmission.source_at_reached id U p e patch row
    place geo high rfl word words fields facts built
  exact ⟨e,hb,hm,patch,built,data,row,native,facts,tracked,logical,bytes,roster,count,owners,taskRows,owned⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedEmissionAtFrame.lean
section

/-! # The fragment emitter on the original joint return's report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM FragmentRows SignedTaskArena ScheduleClock TeamContraction.ProcessorSlots
open CellMacro.Generator CompactMachine TeamContraction.JointHeader

variable {R w n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (u : Fin (R+1)) (offsets ctl rows : ℕ)
local_atom "v" => visits a.id U (active u)
local_atom "pub" => (U u).pub
local_atom "mac" => install SparseExterior.driver n (U u).routines
local_atom "m" => (v).reports.val.2.2
local_atom "f" => FragmentRows.Layout.fromFrame (pub 0).val (readings m)
local_atom "st" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 m).symm (v).arguments

/-- The reported native directory and selected bounds produce the original
emitter and identify its actual register and memory return. Neither a
previous selection of an emitter nor a later cell return is required. -/
theorem issuedEmissionAtFrame (A : StartupArena) {reserve axes groups cap width inputs guesses gates : ℕ}
    (addr : a.FinishAddresses A ctl reserve axes groups cap width w inputs guesses gates)
    (head : (pub 0).val=A.frame) (report : IssuedReportFrame a pub m offsets ctl rows)
    (count : rows≤a.cube.maxRows) :
    ∃ (fit : (f).Fits w (readings m)) (cells : a.fragments.cells=(f).cells) (e : SparseEmission a f m fit cells),
      e.bank=(st).1.val.2.1 ∧ e.output=(st).1.val.2.2 ∧ SparseGeometry a f offsets ctl ∧
      ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val := by
  obtain ⟨fr,_,compacted,_,cells,cables,_,words,geom⟩ := report
  have seen := fr.postReportWords a compacted cells cables words geom count
  have low : (pub 0).val+112≤ctl := by rw [head]; exact addr.place.beforeControl
  have below : ctl+37≤a.fragments.quads := (geom.controller.trans (arena_order a).1)
  obtain ⟨e,bank,memory⟩ := FragmentRows.emission_of_return pub mac (v).reports.val.2.1 m a seen.1 seen.2.1
    seen.2.2.1 low below seen.2.2.2.1 seen.2.2.2.2.1 seen.2.2.2.2.2 addr.endFit (st).1.property
  exact ⟨_,_,e,bank,memory,fr.loaded ▸ geom,words⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedOwnedOpaque.lean
section

/-! # The received original body on the complete signed owned and report suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open CellSparse.Packet.Source
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

/-- The actual returned transmission's opaque word range remains available
after the cube constants and local or remote owned-group computation. -/
theorem SharedWriters.owned_delivered (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (c : Fin ar.cells) (start head description : ℕ) (fs : List CellSparse.Factor)
    (room : start+description≤ar.cellStride)
    (arrived : Delivered (description:=description) (readings (H u).history.val.2.2)
      (ar.cellBank+c.val*ar.cellStride+start) head fs) :
    Delivered (description:=description) (readings (F.output u)) (ar.cellBank+c.val*ar.cellStride+start) head fs := by
  intro bit use
  let addr := ar.cellBank+c.val*ar.cellStride+start+bit.val
  have higher : ar.publicBase≤ar.cellBank := (Nat.le_add_right ..).trans (host_order ar).2.1
  have cap := Nat.mul_le_mul_right ar.cellStride c.isLt
  rw [Nat.succ_mul] at cap
  have upper : addr<ar.stop := by
    change ar.cellBank+c.val*ar.cellStride+start+bit.val<ar.cellBank+ar.cells*ar.cellStride
    have h := bit.isLt
    omega
  have eqn := writer.owned_delivery_word symbols handoff receipt u addr (by dsimp only [addr]; omega) (Or.inl upper)
  exact (congrArg Fin.val eqn).trans (arrived bit use)

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local_atom "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (old : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

open DiagonalTallyCellReports

include rep codes fit space old image retained atFrame first ready placed in
/-- On any returning opening and report trace the delivered verifier
description is readable on the owning team's actual post-report memory,
whether or not the later private check accepts. Each reported tail fits
before the offset at which the original literal was delivered. -/
theorem Layout.reported_delivered {axis : Fin (a.cube.n+1)} {reportDescription packet : ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame control axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q reportDescription)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (c : Fin a.cube.cells) (start head : ℕ) (fs : List CellSparse.Factor)
    (low : suppliedSize N cell c ≤ start) (room : start+packet ≤ a.cube.cellStride)
    (tail : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start)
    (received : Delivered (description:=packet) (readings entry) (a.cube.cellBank+c.val*a.cube.cellStride+start) head fs) :
    Delivered (description:=packet) (readings report.val.2.2) (a.cube.cellBank+c.val*a.cube.cellStride+start) head fs := by
  have atOpen := a.opened_delivered owner header N cell aux siteID edgeID portID F rep codes fit space
    atFrame old image retained first ready placed opened c start head fs low room received
  exact returned_opaque allocation seed report c start head fs room tail atOpen

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedOwnedAddress.lean
section

/-! # The original signed descriptor on the actual owned and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open CellSparse.Packet.Source
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

/-- Transfer a complete original verifier body from the actual routed
receiver to the returned team's owned-group memory at the emitted address. -/
theorem SharedWriters.owned_body_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (addr head description : ℕ) (fs : List CellSparse.Factor)
    (begins : ar.cellBank≤addr) (ends : addr+description≤ar.stop)
    (arrived : Delivered (description:=description) (readings (H u).history.val.2.2) addr head fs) :
    Delivered (description:=description) (readings (F.output u)) addr head fs := by
  intro b used
  have above : ar.publicBase≤ar.cellBank := (Nat.le_add_right ..).trans (host_order ar).2.1
  have byte := b.isLt
  have kept := writer.owned_delivery_word symbols handoff receipt u (addr+b.val) (by omega) (Or.inl (by omega))
  exact (congrArg Fin.val kept).trans (arrived b used)

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local_atom "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (oldFrame : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

open DiagonalTallyCellReports

include rep codes fit space oldFrame image retained atFrame first ready placed in
/-- A true receiving address above this cell's supplied prefix and every
emitted report choice survives the opened host controls and signed report.
Both endpoints are actual native returns, with the same original ordinal. -/
theorem Layout.reported_body_at {axis : Fin (a.cube.n+1)} {reportDescription packet : ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame control axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q reportDescription)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (c : Fin a.cube.cells) (slot head : ℕ) (fs : List CellSparse.Factor)
    (low : a.cube.cellBank+c.val*a.cube.cellStride+suppliedSize N cell c≤ slot)
    (high : slot+packet≤a.cube.cellBank+c.val*a.cube.cellStride+a.cube.cellStride)
    (tails : ∀ row∈cs, row.number=c.val → a.cube.cellBank+c.val*a.cube.cellStride+row.supplied+row.tailWidth≤ slot)
    (received : Delivered (description:=packet) (readings entry) slot head fs) :
    Delivered (description:=packet) (readings report.val.2.2) slot head fs := by
  let bank := a.cube.cellBank+c.val*a.cube.cellStride
  let start := slot-bank
  have addr : bank+start=slot := by dsimp only [bank,start]; omega
  have old : Delivered (description:=packet) (readings entry) (bank+start) head fs := addr ▸ received
  have rowBound (row : ReportCell l) (member : row∈cs) (same : row.number=c.val) : row.supplied+row.tailWidth≤ start := by
    have enough := tails row member same
    dsimp only [start,bank]
    omega
  have save := a.reported_delivered owner header N cell aux siteID edgeID portID F rep codes fit space
    atFrame oldFrame image retained first ready placed opened allocation seed report c start head fs
    (by dsimp only [start,bank]; omega) (by dsimp only [start,bank]; omega) rowBound old
  change Delivered (description:=packet) (readings report.val.2.2) (bank+start) head fs at save
  rwa [addr] at save

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReportFragmentHeader.lean
section

/-! # The occupied fragment frame on the signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports ScheduleClock
open SignedTaskArena

variable {w team offsets ctl live ports bundles b description : ℕ} (sa : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin sa.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {initial written : ℕ → ℕ}
local_atom "frame" => (pub 0).val
local_atom "H" => sa.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- The signed report changes its descriptor counter and cell banks. The
fragment launcher reads its five header fields and all thirty-seven controls
from the original fitted public profile. -/
theorem ReportArgumentCut.header_from_profile {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {banks : CellBanks.Layout} {src : ReportAssignments cs}
    (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (cut : ReportArgumentCut report src q description)
    (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (position : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (allocation : ReportAllocation sa.before sa.after banks l cs q) (start : banks.bankStart=sa.cube.cellBank)
    (before : frame+112 ≤ ctl) (last : ctl+37 ≤ sa.cube.header.header)
    (fields : sa.OpenFields team frame offsets ctl live ports bundles initial)
    (words : ∀ i : Fin 37, initial (ctl+i.val)=sa.controls i.val)
    (entries : initial (frame+9) ≤ sa.cube.maxRows) (cells : initial (frame+11)=sa.cube.cells) :
    let raw := readings report.val.2.2
    (FragmentRows.Layout.fromFrame frame raw).Fits w raw ∧ raw (frame+92)=ctl ∧
      (∀ i : Fin 37, raw (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame frame raw).host.count=sa.cube.cables ∧
      raw (frame+9) ≤ sa.cube.maxRows ∧ raw (frame+11)=sa.cube.cells := by
  intro raw
  have openImage := ((OpenSuffix.run H ready).sound opened.property).2
  have frameID : l.frame=frame := cut.seed.framePointer.symm
  have read (x : ℕ) (low : x<sa.cube.header.header) (n13 : x≠frame+13) (n35 : x≠frame+35)
      (n46 : x≠frame+46) (n90 : x≠frame+90) : raw x=initial x := by
    have small := low.trans_le sa.open_table_order.1
    have stayed := report_return_before_cells cut.seed allocation report (x:=x) (start ▸ small) (frameID ▸ n35)
    exact (congrArg Fin.val stayed).trans ((congrFun openImage x).trans
      ((sa.open_image_low owner header position x small n90).trans (keep.lower x low n13 n46)))
  have primary := keep.primary
  refine ⟨cut.fragment_fit, (read (frame+92) (by omega) (by omega) (by omega) (by omega) (by omega)).trans fields.controlWord,
    fun i => ?_,(read (frame+7) (by omega) (by omega) (by omega) (by omega) (by omega)).trans fields.cables,
    (read (frame+9) (by omega) (by omega) (by omega) (by omega) (by omega)).trans_le entries,
    (read (frame+11) (by omega) (by omega) (by omega) (by omega) (by omega)).trans cells⟩
  have := i.isLt
  exact (read (ctl+i.val) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (words i)

/-- The two remaining fragment-row header fields come from the literal
published sparse-directory length and the geometry header on this boot. -/
theorem published_fragment_counts {axis : Fin (sa.cube.n+1)} {R origin raw : ℕ}
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (placed : Memory w)
    (base : ℕ) {input output : ℕ → ℕ}
    (entry : NativeEntry sa.cube base ctl axis R input
      (readings (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp))) output)
    (primary : base+112 ≤ sa.cube.header.header)
    (hdr : Packing.RoutingOutputs.Header base origin sa.cube.cables sa.cube.cells dir.entries
      (readings (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp))))
    (capacity : (dir.directory pp lp).length ≤ sa.cube.maxRows) :
    output (base+9) ≤ sa.cube.maxRows ∧ output (base+11)=sa.cube.cells := by
  have count := entry.low (base+9) (by omega)
  have cells := entry.low (base+11) (by omega)
  refine ⟨count.trans_le ?_,cells.trans hdr.cells⟩
  change (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp) (base+9)).val ≤ _
  rw [Packing.Directory.ISA.publish,Function.update_self]
  exact (Nat.mod_le ..).trans capacity

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
