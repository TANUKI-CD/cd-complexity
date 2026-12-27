-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FragmentRows
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.CellSparseExteriorUnique
import OAI.Computability.BorderVNP.CubeHostScatterCoupling
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.TransmissionCost

-- OAI/Computability/BorderVNP/FragmentRowsArenaBounds.lean
section

/-! # The sparse fragment emitter in the signed cell and cube allocation

Every geometry operand and physical receiving-cell pointer precedes the
quad arena. The populated raw-row count controls the number of stores.
Both types of emitted intervals refer to addresses inside the true cell
bank, and control word 29 precedes the first output store.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open BorderVNP.Cube Packing RoutingOutputs Diagonal.ExternalSew.Fragments
open VPVNP.BurstRAM

/-- The public routing arrays, host directory and bank allocation all precede
the fragment output. The entire emitted capacity fits before the bucket
headers, including the reserved terminal row. -/
theorem arena_order (a : SignedTaskArena.Layout) :
    a.cube.header.header ≤ a.fragments.quads ∧ a.cube.hostDirectory+2*a.cube.cells ≤ a.fragments.quads ∧
    a.cube.stop ≤ a.fragments.quads ∧
    a.fragments.quads+4*(2*a.cube.cables+a.cube.maxRows) ≤ a.fragments.limit := by
  let c := a.cube
  have stop : c.stop ≤ a.fragments.quads := by
    change c.stop ≤ CubeConstants.arenaEnd c.stop a.id
    dsimp only [CubeConstants.arenaEnd,CubeConstants.idBase]; omega
  have pair : c.records ≤ c.pairBase := by dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd]; omega
  have low := c.group_order.1
  have mid := c.separated.2.2.2.1
  have bank := c.separated.2.2.2.2.2
  have pairBank : c.pairBase ≤ c.cellBank := by dsimp only [CubeArena.Layout.cellBank]; omega
  refine ⟨low.trans (mid.trans (pairBank.trans (bank.trans stop))),pair.trans (pairBank.trans (bank.trans stop)),stop,?_⟩
  rw [a.fragments.footprint]
  change a.fragments.start+4*(2*c.cables+c.maxRows) ≤ a.fragments.start+
    7*(2*c.cables+c.maxRows+1)+4*c.cells+c.cells*a.p.scratchStride+1
  omega

/-- The actual contiguous geometry output puts all 37 controls before the
secondary cube header, from the native count of routing and suffix words. -/
theorem controls_before_header {fresh u k o b w m C J A tail : ℕ}
    (outputs : m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(37+tail))) ≤ o) :
    let dest := GeometryAdvice.Allocation.dest fresh u k o b
    RoutingOutputs.controlsBase dest m C J A+37 ≤ GeometryAdvice.Allocation.stop fresh u k o b w := by
  intro dest
  dsimp only [controlsBase,bases,RoutingOutputs.count] at *
  unfold GeometryAdvice.Allocation.stop GeometryAdvice.Allocation.packed GeometryAdvice.Allocation.dense
  change dest+m*3+m*2+C+C+J*2+2*A+C+J+C+37 ≤ dest+o+_+_
  omega

/-- Any source within a populated cell's fixed-stride bank is below the
cube's end and therefore below the fragment output reservation. -/
theorem cell_address {a : CubeArena.Layout} {c slot : ℕ} (hc : c<a.cells) (hs : slot<a.cellStride) :
    a.cellBank+c*a.cellStride+slot < a.stop := by
  have h := Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at h
  unfold CubeArena.Layout.stop; omega

/-- Physical bound of the real per-cell pointer, obtained from the native
cell writer for every label, independently of its owner's team. -/
theorem actual_cell_source (a : CubeArena.Layout) (mem : ℕ → ℕ)
    (bank : ∀ c<a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride)
    {c slot : ℕ} (hc : c<a.cells) (hs : slot<a.cellStride) :
    mem (a.hostDirectory+2*c+1)+slot < a.stop := by
  rw [bank c hc]; exact cell_address hc hs

variable {w head origin J A : ℕ} (a : SignedTaskArena.Layout) (mem : ℕ → ℕ)
local notation "c" => a.cube
local notation "H" => HostScatter.Layout.fromFrame head mem
local notation "f" => Layout.fromFrame head mem

/-- True decoded scalar layout and real row geometry suffice for the native
fragment emission. All source-array separations are consequences of the
geometry-before-cube and cube-before-fragment reservations. -/
theorem fits_in_arena
    (header : RoutingOutputs.Header head origin (c).cables (c).cells J mem)
    (control : mem (head+92) = controlsBase origin (c).cables (c).cells J A)
    (quad : mem (mem (head+92)+28) = a.controls 28) (hosts : mem (head+72) = (c).hostDirectory)
    (base : head+112 ≤ origin) (deliveries : mem (head+8)+7*mem (head+9) ≤ origin)
    (lower : controlsBase origin (c).cables (c).cells J A+37 ≤ (c).header.header)
    (limit : a.fragments.limit < 2^w) (rows : mem (head+9) ≤ (c).maxRows)
    (ends : ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      (H).cell mem i side < (c).cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ (c).cellStride)
    (data : LabelIndex.Endpoints (LabelIndex.layout head mem) mem)
    (sizes : ∀ i<(c).cells, mem ((f).supplied+i) ≤ (c).cellStride)
    (bank : ∀ i<(c).cells, mem ((c).hostDirectory+2*i+1) = (c).cellBank+i*(c).cellStride) :
    (f).Fits w mem := by
  have headID : (f).host.frame = head := rfl
  have cable : (f).host.cables = origin := header.cables
  have cnt : (f).host.count = (c).cables := header.edges
  have cells : (f).cells = (c).cells := header.cells
  have ptr : (f).host.cells = (c).hostDirectory := hosts
  have dr : (f).deliveries+7*(f).count ≤ origin := deliveries
  have nrows : (f).count ≤ (c).maxRows := rows
  have ct : (f).control = controlsBase origin (c).cables (c).cells J A := control
  have qq : (f).quads = a.fragments.quads := quad.trans rfl
  have sup : (f).supplied = origin+(c).cables*3+2*(c).cables := by
    change (H).relative+2*(H).count = _
    rw [show (H).relative = (bases origin (c).cables (c).cells J).ends from header.ends,
      show (H).count = (c).cables from header.edges]
    rfl
  have before : (f).control+37 ≤ a.fragments.quads := ct ▸ lower.trans (arena_order a).1
  have geom : origin+(c).cables*3+2*(c).cables+(c).cells ≤ (f).control := by
    rw [ct]; dsimp only [controlsBase,bases]; omega
  have endQ := (arena_order a).2.2.2
  have quadFit : (f).quads+4*(2*(f).host.count+(f).count) ≤ 2^w := by rw [qq,cnt]; omega
  have high := (arena_order a).2.2.1
  have hostRoom := (arena_order a).2.1
  have dataCells (i : ℕ) (hi : i<(f).count) : ((f).row mem i).cell < (c).cells := by
    rw [← cells]
    simpa only [Layout.row,Layout.fromFrame,LabelIndex.layout,LabelIndex.deliveryAt,Nat.mul_comm 7 i] using data.deliveries i hi
  constructor
  · rw [headID]; omega
  · omega
  · rw [cable,cnt]; omega
  · omega
  · rw [sup,cells]; omega
  · rw [ptr,cells]; omega
  · exact quadFit
  · intro i hi side nonzero _
    rw [cells]; exact (ends i hi side nonzero).1
  · intro i hi; rw [cells]; exact dataCells i hi
  · intro i hi side nonzero _
    change (H).width mem i ≠ 0 at nonzero
    obtain ⟨ci,off⟩ := ends i hi side nonzero
    have offSmall : mem ((H).relative+2*i+side.toNat) < (c).cellStride := by omega
    change mem ((H).cells+2*((H).cell mem i side)+1)+mem ((H).relative+2*i+side.toNat) < 2^w
    rw [show (H).cells = (c).hostDirectory from hosts]
    exact (actual_cell_source (c) mem bank ci offSmall).trans_le (by omega)
  · intro i hi q hq
    let row := (f).row mem i
    have ci : row.cell < (c).cells := dataCells i hi
    change live (fun j => mem ((f).supplied+j)) (fun j => mem ((f).host.cells+2*j+1)) row = some q at hq
    unfold live at hq
    split at hq
    next h =>
      cases Option.some.inj hq
      change mem ((f).host.cells+2*row.cell+1)+row.slot < 2^w
      rw [ptr]
      have bankFit := actual_cell_source (c) mem bank ci (h.1.trans_le (sizes row.cell ci))
      exact bankFit.trans_le (by omega)
    next => contradiction
  · intro z input
    left
    rcases input with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · rw [cable,cnt] at h; omega
    · omega
    · rw [sup,cells] at h; omega
    · rw [ptr,cells] at h; omega
  · left; omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsPublishedRoom.lean
section

/-! # Native fragment allocation from the genuine routing and cell publications

The raw delivery scan uses the compacted rows at the reserved base. The
geometry supplies the cable endpoint ordinals and all cell lengths. The
cube's cell-bank writer supplies the physical pointers. Every output then
fits under the one signed-task word bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open BorderVNP.Cube Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open DiagonalTallyAllocation DiagonalResidueRAM GeometryAdvice

/-- The final signed high-water word bounds the whole sparse fragment arena. -/
theorem fragment_limit_le (a : SignedTaskArena.Layout) (w u v k : ℕ) :
    a.fragments.limit ≤ a.endAddress w u v k := by
  have pre : a.fragments.limit ≤ a.before.limit := by
    rw [a.before.footprint]; change a.before.start ≤ _; omega
  have middle : a.before.limit ≤ a.after.start := by
    change a.before.limit ≤ a.before.limit+3*a.cube.cells+7*a.cube.cells+
      a.p.scratchStride*a.cube.cells+a.p.burstStride*a.cube.cells
    omega
  have upper : a.after.start ≤ a.after.localBase := by
    rw [AfterTasks.localBase,a.after.footprint]; omega
  exact (pre.trans (middle.trans upper)).trans (by
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits]; omega)

variable {w head J A s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : SignedTaskArena.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width W tail : ℕ)

local notation "firstFree" => raw+7*dir.candidates
local notation "origin" => Allocation.dest firstFree profile gates words width
local notation "geoEnd" => Allocation.stop firstFree profile gates words width W
local notation "control" => controlsBase origin a.cube.cables a.cube.cells J A

include rep codes fits stride
set_option maxHeartbeats 700000 in
/-- The actual preserved native routing and bank images discharge all
range and data-dependent source conditions for the fragment ISA program. -/
theorem fits_of_publication {geo input scheduled written mem : ℕ → ℕ} {readerIn readerGuess readerGates teams : ℕ}
    (word : a.endAddress W readerIn readerGuess readerGates < 2^W) (cube : a.cube.header.header = geoEnd)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+tail))) ≤ words)
    (header : RoutingOutputs.Header head origin a.cube.cables a.cube.cells J mem)
    (ctrl : mem (head+92)=control) (ctrl28 : mem (control+28)=a.controls 28)
    (base : head+112 ≤ raw) (rawAt : mem (head+8)=raw)
    (count : mem (head+9)=(dir.directory pp lp).length) (capacity : (dir.directory pp lp).length ≤ a.cube.maxRows)
    (host : mem (head+72)=a.cube.hostDirectory)
    (image : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z<origin+5*a.cube.cables+a.cube.cells → mem z=geo z)
    (axis : Fin (a.cube.n+1)) (assigned : CubeArena.DirectoryImage a.cube head control axis teams input scheduled written)
    (banks : ∀ c<a.cube.cells, mem (a.cube.hostDirectory+c*2+1) = written (a.cube.hostDirectory+c*2+1))
    (endpoints : LabelIndex.Endpoints (LabelIndex.layout head mem) mem) :
    (Layout.fromFrame head mem).Fits W mem := by
  have dataRoom := dir.directory_length_le pp lp
  have rawOrigin : firstFree ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have limit := (fragment_limit_le a W readerIn readerGuess readerGates).trans_lt word
  have geometry := controls_before_header (fresh:=firstFree) (u:=profile) (k:=gates) (b:=width) (w:=W) complete
  have cable := FiniteEvaluator.CubeAllocation.host_ends_positive a.cube head mem N cell aux siteID edgeID portID F
    rep codes fits stride header image (fun z h₁ h₂ => keep z h₁ (by omega))
  apply fits_in_arena a mem header ctrl (ctrl ▸ ctrl28) host (by omega) (by rw [rawAt,count]; omega)
    (cube ▸ geometry) limit (count ▸ capacity) cable endpoints
  · intro i hi
    let j : Fin a.cube.cells := ⟨i,hi⟩
    have rel := header.ends
    have ctr := header.edges
    change mem (mem (head+87)+2*mem (head+7)+i) ≤ a.cube.cellStride
    rw [rel,ctr]
    have addr : (bases origin a.cube.cables a.cube.cells J).ends+2*a.cube.cables+i =
      (bases origin a.cube.cables a.cube.cells J).supplied+i := by dsimp only [bases]; omega
    rw [addr,keep _ (by dsimp only [bases]; omega) (by dsimp only [bases]; omega)]
    exact ((image.suppliedAt j).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F rep fits j)).le.trans (stride j)
  · intro c hc
    rw [Nat.mul_comm 2 c,banks c hc]
    exact (assigned.hostRows c hc).2

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentBucketArena.lean
section

/-! # Stable fragment bucket bounds and native control readback

The bucketer reads the populated count produced by the three native scans.
Its other operands refer to disjoint length-only reservations, which are
published by the same control vector as the fragment emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

open Diagonal.ExternalSew.Fragments FragmentRows Packing.BottomReports.Writer

/-- The physical bucket view after the emitter sets the occupied count. -/
def Layout.bucket (l : Layout) (occupied : ℕ) : FragmentBucket.Layout :=
  ⟨l.quads,occupied,l.cells,l.pairs,l.triples,l.cursors⟩

/-- The allocated capacity separates all four regions for every possible
occupied count, including the empty stream. -/
theorem Layout.bucket_fits (l : Layout) {w n : ℕ} (bound : n≤2*l.cables+l.deliveries)
    (word : l.limit<2^w) : (l.bucket n).Fits w := by
  have cap : n < l.capacity := by unfold capacity; omega
  have term := l.footprint
  have literal : 4<2^w := by
    have : 1≤l.capacity := by unfold capacity; omega
    omega
  have after : l.cursors+l.cells ≤ l.limit := by dsimp only [limit,counts,external]; omega
  have qt : l.quads+4*n ≤ l.pairs := by dsimp only [pairs]; omega
  have pt : l.pairs+2*l.cells ≤ l.triples := by rfl
  have tc : l.triples+3*n ≤ l.cursors := by dsimp only [cursors]; omega
  refine ⟨literal,?_,?_,?_,?_,?_,after.trans word.le,Or.inl qt,Or.inl ?_,Or.inl ?_,
    Or.inl pt,Or.inl ?_,Or.inl tc⟩ <;> dsimp only [bucket] <;> omega

/-- Words below the quads survive the emitter except for its single
publication at control word 29. -/
theorem image_below (f : FragmentRows.Layout) (m : ℕ → ℕ) (z : ℕ)
    (lo : z<f.quads) (ne : z≠f.control+29) : f.image m z=m z := by
  rw [FragmentRows.Layout.image,Function.update_of_ne ne,write_outside _ _ _ _ (Or.inl lo)]

/-- The native post-emitter bucket takes its count from the true compact
stream and its addresses from the preserved fixed allocation controls. -/
theorem bucket_after_emitter (a : SignedTaskArena.Layout) (m : ℕ → ℕ) {head ctl w u v k : ℕ}
    (ptr : m (head+92)=ctl) (words : ∀ i : Fin 37, m (ctl+i.val) = a.controls i.val)
    (low : head+112≤ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (FragmentRows.Layout.fromFrame head m).host.count = a.cube.cables)
    (raw : m (head+9) ≤ a.cube.maxRows) (high : a.endAddress w u v k < 2^w) :
    let f := FragmentRows.Layout.fromFrame head m
    let b := a.fragments.bucket (f.stream m).length
    b.Fits w ∧ b.Header head ctl (f.image m) ∧ head+92<2^w ∧ ctl+33<2^w := by
  intro f b
  have control : f.control=ctl := ptr
  have quad : f.quads=a.fragments.quads := by
    change m (m (head+92)+28)=_
    rw [ptr]
    exact (words (28 : Fin 37)).trans rfl
  have room := (fragment_limit_le a w u v k).trans_lt high
  have total : (f.stream m).length ≤ 2*f.host.count+f.count := by
    simpa only [FragmentRows.Layout.stream,List.length_map,List.length_range] using
      stream_length f.host m (fun c => m (f.supplied+c)) ((List.range f.count).map (f.row m))
  have cableCount : f.host.count = a.cube.cables := cables
  have cnt : f.count≤a.cube.maxRows := raw
  have real : b.Fits w := a.fragments.bucket_fits (by change _ ≤ 2*a.cube.cables+a.cube.maxRows; omega) room
  have keep (i : Fin 37) (h : i.val≠29) : f.image m (ctl+i.val) = a.controls i.val := by
    rw [image_below,words]
    · have hi := i.isLt; omega
    · omega
  have point : f.image m (head+92) = ctl := by rw [image_below,ptr] <;> omega
  have num : f.image m (ctl+29)=(f.stream m).length := control ▸ f.image_count m
  have ord := FragmentRows.arena_order a
  refine ⟨real,⟨point,(keep 28 (by decide)).trans rfl,num,(keep 30 (by decide)).trans rfl,
    (keep 31 (by decide)).trans rfl,(keep 32 (by decide)).trans rfl,(keep 33 (by decide)).trans rfl⟩,?_,?_⟩ <;> omega

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsBucketProgram.lean
section

/-! # The native sparse emitter and stable bucketer on one physical memory image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Diagonal.ExternalSew.Fragments

/-- Consecutive linked stages of the physical cell-input preparation. -/
def emitBucket : Code := program.seq FragmentBucket.program

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
variable (a : SignedTaskArena.Layout) (ctl u v k : ℕ)
local notation "mem" => readings m
local notation "head" => readings pub 0
local notation "f" => Layout.fromFrame head mem
local notation "b" => FragmentArena.Layout.bucket (SignedTaskArena.Layout.fragments a) (List.length (Layout.stream f mem))

/-- All genuine quadruples are collected and scattered on the same physical memory.
The proof exposes the actual intermediate trace and the image it produced. Its
dynamic occupied row count and the six bucketer operands come from that image. -/
theorem emitBucket_run (fit : (f).Fits w mem) (ptr : mem (head+92) = ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val) = a.controls i.val) (low : head+112 ≤ ctl)
    (below : ctl+37 ≤ a.fragments.quads) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11) = a.cube.cells)
    (high : a.endAddress w u v k < 2^w) :
    BoundedRun pub mac emitBucket s m (287+19*a.cube.cells+294*(2*a.cube.cables+a.cube.maxRows))
      (fun z => ∃ es r mr, Runs pub mac program s m es r mr ∧ readings mr=(f).image mem ∧
        traceCost es ≤ 256*(2*(f).host.count+(f).count+1) ∧
        FragmentBucket.Result b (Layout.bucketTag fit b rfl cellCount.symm)
          (fun i => fieldValue (Layout.bucketRow f mem b rfl i)) (.ofWords r mr) z) := by
  have cells : (b).cells=(f).cells := cellCount.symm
  have base : (b).quads=(f).quads := by
    change a.fragments.quads = mem (mem (head+92)+28)
    rw [ptr]
    exact (words ⟨28,by decide⟩).symm
  obtain ⟨es,r,mr,emit,et,read⟩ := program_run pub mac s m f rfl fit
  change readings mr = (f).image mem at read
  obtain ⟨bounds,header,fr,cr⟩ := FragmentArena.bucket_after_emitter a mem ptr words low below cables raw high
  have inp := Layout.bucket_input fit b base rfl cells
  obtain ⟨fs,t,mt,sc,st,result⟩ := FragmentBucket.program_runs pub mac r mr b _ _ head ctl bounds
    (read ▸ inp) rfl (read ▸ header) fr cr
  refine ⟨es++fs,t,mt,.seq emit sc,?_,es,r,mr,emit,read,et,result⟩
  have occupied : ((f).stream mem).length ≤ 2*(f).host.count+(f).count := by
    simpa only [Layout.stream,List.length_map,List.length_range] using
      stream_length (f).host mem (fun c => mem ((f).supplied+c)) ((List.range (f).count).map ((f).row mem))
  change (f).count ≤ a.cube.maxRows at raw
  change traceCost fs ≤ 31+19*a.cube.cells+38*((f).stream mem).length at st
  rw [Transmission.cost_append]
  omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsBucketStored.lean
section

/-! # Reading each cell's actual sparse exterior from the published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments

variable {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
variable (b : FragmentBucket.Layout) (count : b.rows=(l.stream m).length) (cells : b.cells=l.cells)
local notation "tag" => l.bucketTag fit b count cells
local notation "row" => l.bucketRow m b count

/-- Enumerating the physically published ordinals gives the producer's true source list. -/
theorem Layout.bucket_enumeration (l : Layout) (m : ℕ → ℕ) (b : FragmentBucket.Layout)
    (count : b.rows=(l.stream m).length) : List.ofFn (l.bucketRow m b count)=l.stream m := by
  rw [List.ofFn_congr count]
  exact List.ofFn_get (l.stream m)

/-- The actual global cell's original dense supplied pointer, width, compact header and
report suffix determine the native sparse exterior writer's row. -/
def Layout.bucketOwned (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tail : List Bool) : SparseExterior.Owned :=
  ⟨c.val,m (l.host.cells+2*c.val+1),FragmentBucket.start tag c.val,
    ⟨m (l.supplied+c.val),spans (l.stream m) data c.val,tail⟩⟩

/-- A bucket result publishes the ordinal and number of the true source spans of the cell. -/
theorem Layout.bucket_header {before z : NatState} (data : ℕ → ℕ → Bool) (c : Fin b.cells)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before z) :
    z.mem (b.pairs+2*c.val)=FragmentBucket.start tag c.val ∧
      z.mem (b.pairs+2*c.val+1)=(spans (l.stream m) data c.val).length :=
  SparseExterior.Native.cell_header row data c _ (l.bucket_enumeration m b count) (fun _ => rfl) result

/-- The sorted memory supplies every physical triple of the cell's genuine source stream.
The individual live and report bits are read from the same memory as the triples. -/
theorem Layout.bucket_stored {before : NatState} {t : Bank w} {mt : Memory w}
    (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tb : ℕ) (tail : List Bool)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before (.ofWords t mt))
    (read : ∀ q ∈ l.stream m, q.cell=c.val → ∀ j : Fin q.width, readings mt (q.source+j.val)=(data q.cell (q.start+j.val)).toNat)
    (report : CompactWrite.Source mt tb tail) :
    SparseExterior.Native.Stored mt (b.triples+3*FragmentBucket.start tag c.val) tb
      (spans (l.stream m) data c.val) tail := by
  apply SparseExterior.Native.stored_from_bucket row data c _ (l.bucket_enumeration m b count)
    (fun _ => rfl) result _ tb tail report
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,owner⟩ := List.mem_filter.mp hq
  exact Quad.span_reads _ _ _ (read q hm (of_decide_eq_true owner))

/-- The joined emitter and bucketer preserve each preceding physical word other
than the emitter's count publication. This applies to the original data lanes and the
guessed report suffix, as well as earlier header and task arrays. -/
theorem Layout.preserved_before_quads {before z : NatState} (image : before.mem=l.image m)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before z)
    (a : ℕ) (clear : a≠l.control+29) (low : a<l.quads)
    (separate : l.quads≤b.pairs ∧ l.quads≤b.triples ∧ l.quads≤b.cursors) : z.mem a=m a := by
  rw [result.other a (Or.inl (low.trans_le separate.1)) (Or.inl (low.trans_le separate.2.1))
    (Or.inl (low.trans_le separate.2.2)),image]
  exact FragmentArena.image_below l m a low clear

/-- Populate the native per-owned-cell traversal input from the actual stable bucket
result and the original dense task and header words. -/
theorem Layout.bucket_initial {before : NatState} {t : Bank w} {mt : Memory w}
    (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tail : List Bool) (batch : SparseExterior.Layout)
    (i : ℕ) (pair : batch.pairs=b.pairs) (triple : batch.triples=b.triples)
    (result : FragmentBucket.Result b tag (fun j => fieldValue (row j)) before (.ofWords t mt)) :
    let o := Layout.bucketOwned fit b count cells data c tail
    readings mt (batch.six+6*i)=c.val → readings mt (batch.six+6*i+2)=o.field.width →
    readings mt (batch.tasks+7*i+2)=o.dense → readings mt (batch.tasks+7*i+3)=o.field.width+tail.length →
    (∀ q ∈ l.stream m, q.cell=c.val → ∀ j : Fin q.width, readings mt (q.source+j.val)=(data q.cell (q.start+j.val)).toNat) →
    CompactWrite.Source mt (o.dense+o.field.width) tail → o.Fits batch i w →
    SparseExterior.Ordered o.field.width 0 o.field.spans →
    SparseExterior.Native.Room w (batch.triples+3*o.first) (o.dense+o.field.width) (o.dest batch)
      o.field.bytes.length o.field.spans o.field.tail →
    o.Initial batch i mt := by
  intro o num width base size read report bound order room
  obtain ⟨first,length⟩ := Layout.bucket_header fit b count cells data c result
  refine ⟨⟨num,width,base,size,?_,?_⟩,?_,bound,order,room⟩
  · exact pair ▸ first
  · exact pair ▸ length
  · exact triple ▸ Layout.bucket_stored fit b count cells data c (o.dense+o.field.width) tail result read report

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellSparseExteriorNativeOwned.lean
section

/-! # Initial native exterior task of a genuinely owned signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open FragmentBucket Diagonal.ExternalSew.Fragments VPVNP.BurstRAM
open private batch_regions from OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates

variable {w : ℕ} (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : ℕ → ℕ)
    (fit : f.Fits w orig) (cells : a.fragments.cells=f.cells)

local notation "B" => a.fragments.bucket (List.length (f.stream orig))
local notation "tagOf" => f.bucketTag fit B rfl cells
local notation "quadAt" => f.bucketRow orig B rfl

/-- Its true global ordinal, sorted triple start, dense bank and compact input. -/
noncomputable def emittedOwned (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool) (dense width : ℕ) (tail : List Bool) : Owned :=
  ⟨c.val,dense,start tagOf c.val,⟨width,spans (f.stream orig) data c.val,tail⟩⟩

/-- The bucket output plus the physical task and report scan supply every
precondition of the per-owned-cell writer. Only the assigned cell's data
words enter this statement. The other teams' inputs may differ. -/
theorem initial_from_emission (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool)
    (dense width : ℕ) (tail : List Bool) (frame ctl count i : ℕ) {before : NatState}
    (bankRegs : Bank w) (bucketMem m : Memory w)
    (result : Result B tagOf (fun j => FragmentRows.fieldValue (quadAt j)) before (.ofWords bankRegs bucketMem))
    (kept : ∀ addr, (a.fragments.pairs ≤ addr ∧ addr<a.fragments.pairs+2*a.fragments.cells) ∨
      (a.fragments.triples≤addr ∧ addr<a.fragments.triples+3*(f.stream orig).length) →
      readings m addr=readings bucketMem addr)
    (header : readings m (a.before.six+6*i)=c.val ∧ readings m (a.before.six+6*i+2)=width)
    (task : readings m ((a.tasks 0 0 0 0).tasks+7*i+2)=dense ∧
      readings m ((a.tasks 0 0 0 0).tasks+7*i+3)=width+tail.length)
    (ordered : Ordered width 0 (spans (f.stream orig) data c.val))
    (reads : ∀ r ∈ spans (f.stream orig) data c.val, r.Reads m)
    (reports : CompactWrite.Source m (dense+width) tail)
    (low : ∀ r ∈ spans (f.stream orig) data c.val, r.source+r.bits.length≤a.fragments.start)
    (tailLow : dense+width+tail.length≤a.fragments.start)
    (extent : (encode width tail 0 (spans (f.stream orig) data c.val)).length≤a.fragments.stride)
    (capacity : (f.stream orig).length≤a.fragments.capacity)
    (idx : i<a.cube.cells ∧ i<a.p.report.cells)
    (wide : 7<2^w) (high : (a.tasks 0 0 0 0).scratch<2^w) :
    (emittedOwned a f orig fit cells c data dense width tail).Initial (batchLayout a frame ctl count) i m := by
  let o := emittedOwned a f orig fit cells c data dense width tail
  let sp := spans (f.stream orig) data c.val
  let first := start tagOf c.val
  have enum : List.ofFn quadAt=f.stream orig := List.ofFn_getElem
  have own (j : Fin (f.stream orig).length) : (tagOf j).val=(quadAt j).cell := rfl
  obtain ⟨p,h⟩ := Native.cell_header quadAt data c (f.stream orig) enum own result
  change readings bucketMem (a.fragments.pairs+2*c.val)=first at p
  change readings bucketMem (a.fragments.pairs+2*c.val+1)=sp.length at h
  have num : FragmentBucket.count tagOf c = sp.length := (result.counts c).symm.trans h
  have past : first+sp.length≤(f.stream orig).length := by
    rw [←num]
    change start tagOf c.val+FragmentBucket.count tagOf c≤(f.stream orig).length
    exact (start_step tagOf c).symm.le.trans (start_le_rows tagOf (Nat.succ_le_of_lt c.isLt))
  have bankRows := Native.rows_from_bucket quadAt data c (f.stream orig) enum own result
  have inputRows : Native.Stored m (a.fragments.triples+3*first) (dense+width) sp tail := by
    refine ⟨?_,reads,reports⟩
    intro j
    have row := bankRows j
    have words (k : ℕ) (hk : k<3) :
        readings m (a.fragments.triples+3*first+3*j.val+k)=readings bucketMem (a.fragments.triples+3*first+3*j.val+k) := by
      have hi := j.isLt
      apply kept _ (.inr ⟨by omega,by omega⟩)
    exact ⟨(words 0 (by decide)).trans row.logical,(words 1 (by decide)).trans row.physical,
      (words 2 (by decide)).trans row.length⟩
  have layout := batch_regions a
  have scratch : (a.tasks 0 0 0 0).scratch=(a.tasks 0 0 0 0).tasks+7*a.cube.cells := rfl
  have lim : a.fragments.limit≤2^w := by omega
  have room := Native.room_from_arena a.fragments c.val first (dense+width) _ sp tail c.isLt
    (past.trans capacity) low tailLow extent lim
  have countEnd : a.fragments.counts+c.val<a.fragments.limit := by
    have := c.isLt
    dsimp only [FragmentArena.Layout.limit]; omega
  have tableFits := room.tableFits
  have tailFits := room.reportFits
  have outFits := room.outputFits
  have pairLo : a.fragments.pairs+2*a.fragments.cells≤a.fragments.triples := le_rfl
  have tripleLow : a.fragments.triples≤a.fragments.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external,
      FragmentArena.Layout.cursors]; omega
  have ci := c.isLt
  have firstKept := kept (a.fragments.pairs+2*c.val) (.inl ⟨by omega,by omega⟩)
  have secondKept := kept (a.fragments.pairs+2*c.val+1) (.inl ⟨by omega,by omega⟩)
  change o.Initial _ _ _
  refine ⟨⟨header.1,header.2,task.1,task.2,firstKept.trans p,secondKept.trans h⟩,inputRows,?_,ordered,room⟩
  refine ⟨wide,?_,?_,?_,?_,tailFits,outFits,?_,?_⟩
  · change a.before.six+6*i+2<2^w; omega
  · change (a.tasks 0 0 0 0).tasks+7*i+3<2^w; omega
  · change a.fragments.pairs+2*c.val+1<2^w; omega
  · change a.fragments.triples+3*(first+sp.length)<2^w
    rw [Nat.mul_add]; omega
  · change a.fragments.counts+c.val<2^w; omega
  · omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsOwnedFit.lean
section

/-! # Physical window bounds for an owned cell in the signed cube allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior Diagonal.ExternalSew.Fragments

private theorem ordered_stop {width pos : ℕ} {rs : List Span} (h : Ordered width pos rs)
    {r : Span} (hr : r ∈ rs) : r.stop≤width := by
  induction rs generalizing pos with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with rfl|ht
    · exact Native.ordered_bound h.2
    · exact ih h.2 ht

variable {w : ℕ} (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : ℕ → ℕ)
    (fit : f.Fits w orig) (cells : a.fragments.cells=f.cells)
local notation "B" => a.fragments.bucket (List.length (f.stream orig))
local notation "tagOf" => f.bucketTag fit B rfl cells
local notation "quadAt" => f.bucketRow orig B rfl

/-- Every stored fragment of this cell and the raw suffix lie inside its true
fixed-stride cube bank, below the fragment arena. -/
theorem owned_bank_bounds (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool) (tail : List Bool)
    (bank : orig (f.host.cells+2*c.val+1)=a.cube.cellBank+c.val*a.cube.cellStride)
    (full : orig (f.supplied+c.val)+tail.length≤a.cube.cellStride)
    (ordered : Ordered (orig (f.supplied+c.val)) 0 (spans (f.stream orig) data c.val)) :
    (∀ r ∈ spans (f.stream orig) data c.val, r.source+r.bits.length≤a.fragments.start) ∧
      orig (f.host.cells+2*c.val+1)+orig (f.supplied+c.val)+tail.length≤a.fragments.start := by
  have hmul := Nat.mul_le_mul_right a.cube.cellStride (show c.val+1≤a.cube.cells from c.isLt)
  rw [Nat.succ_mul] at hmul
  have cap := (arena_order a).2.2.1
  change a.cube.cellBank+a.cube.cells*a.cube.cellStride≤a.fragments.start at cap
  constructor
  · intro r hr
    have size := ordered_stop ordered hr
    obtain ⟨q,member,rfl⟩ := List.mem_map.mp hr
    obtain ⟨qmem,tag⟩ := List.mem_filter.mp member
    have qc : q.cell=c.val := of_decide_eq_true tag
    have pos := (stream_located f.host orig _ _ q qmem).2
    rw [qc,bank] at pos
    simp only [Span.stop,Quad.span,List.length_ofFn] at size ⊢
    omega
  · omega

private theorem scratch_below (a : SignedTaskArena.Layout) (w u v k : ℕ) :
    (a.tasks 0 0 0 0).scratch≤a.endAddress w u v k := by
  have last := (a.task_bounds 0 0 0 0).2.2.1
  have bursts : (a.tasks 0 0 0 0).scratch≤(a.tasks 0 0 0 0).bursts := Nat.le_add_right ..
  have before : a.after.start≤a.after.localBase := by
    rw [DiagonalTallyAllocation.AfterTasks.localBase,a.after.footprint]; omega
  dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
    SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits]
  omega

/-- Real source addresses, row capacity and every task fit follow from the physical
cube bank, the occupied row counts, and the signed arena's single high-water bound. -/
theorem owned_initial_in_arena (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool) (tail : List Bool)
    (frame ctl count i u v k : ℕ) {before : NatState} (regs : Bank w) (bucketMem now : Memory w)
    (result : FragmentBucket.Result B tagOf (fun j => fieldValue (quadAt j)) before (.ofWords regs bucketMem))
    (kept : ∀ addr, (a.fragments.pairs≤addr ∧ addr<a.fragments.pairs+2*a.fragments.cells) ∨
      (a.fragments.triples≤addr ∧ addr<a.fragments.triples+3*(f.stream orig).length) →
        readings now addr=readings bucketMem addr)
    (bank : orig (f.host.cells+2*c.val+1)=a.cube.cellBank+c.val*a.cube.cellStride)
    (full : orig (f.supplied+c.val)+tail.length≤a.cube.cellStride)
    (cables : f.host.count=a.cube.cables) (raw : f.count≤a.cube.maxRows)
    (idx : i<a.cube.cells ∧ i<a.p.report.cells) (high : a.endAddress w u v k<2^w) :
    let dense := orig (f.host.cells+2*c.val+1)
    let width := orig (f.supplied+c.val)
    let ss := spans (f.stream orig) data c.val
    readings now (a.before.six+6*i)=c.val → readings now (a.before.six+6*i+2)=width →
    readings now ((a.tasks 0 0 0 0).tasks+7*i+2)=dense →
    readings now ((a.tasks 0 0 0 0).tasks+7*i+3)=width+tail.length →
    Ordered width 0 ss → (∀ r ∈ ss, r.Reads now) → CompactWrite.Source now (dense+width) tail →
    (encode width tail 0 ss).length≤a.fragments.stride →
    (emittedOwned a f orig fit cells c data dense width tail).Initial (batchLayout a frame ctl count) i now := by
  intro dense width ss num wid base len ordered reads reports extent
  obtain ⟨sources,tailFits⟩ := owned_bank_bounds a f orig c data tail bank full ordered
  have rows := stream_length f.host orig (fun c => orig (f.supplied+c)) ((List.range f.count).map (f.row orig))
  simp only [List.length_map,List.length_range,cables] at rows
  change (f.stream orig).length≤2*a.cube.cables+f.count at rows
  have capacity : (f.stream orig).length≤a.fragments.capacity := by
    change (f.stream orig).length≤2*a.cube.cables+a.cube.maxRows+1; omega
  exact initial_from_emission a f orig fit cells c data dense width tail frame ctl count i regs bucketMem now
    result kept ⟨num,wid⟩ ⟨base,len⟩ ordered reads reports sources tailFits extent capacity idx
    (by have := fit.head; omega) ((scratch_below a w u v k).trans_lt high)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsSparseReadback.lean
section

/-! # Physical sparse inputs through the fragment, task and supplemental stores

The native bucket provides each row's true starting triple and span count.
The typed task and supplemental writers preserve these arrays, the compact
six-word headers, and the original cell bits and report suffix. All uses of
the bucketed memory below refer to this same emitted stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments SparseExterior SignedTaskArena
open DiagonalTallyAllocation TypedTaskBuilder


variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
variable {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
local notation "B" => a.fragments.bucket (List.length (f.stream (readings orig)))
local notation "tag" => f.bucketTag fit B rfl cells
local notation "quad" => f.bucketRow (readings orig) B rfl

/-- The two real consecutive fragment program outputs in the signed allocation. -/
structure SparseEmission (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : Memory w)
    (fit : f.Fits w (readings orig)) (cells : a.fragments.cells=f.cells) where
  /-- State immediately after the fragment emitter. -/
  middle : NatState
  /-- Registers returned by the stable bucket program. -/
  bank : Bank w
  /-- Word RAM returned by the same stable bucket program. -/
  output : Memory w
  image : middle.mem=f.image (readings orig)
  result : FragmentBucket.Result (a.fragments.bucket (f.stream (readings orig)).length)
    (f.bucketTag fit (a.fragments.bucket (f.stream (readings orig)).length) rfl cells)
    (fun i => fieldValue (f.bucketRow (readings orig) (a.fragments.bucket (f.stream (readings orig)).length) rfl i))
    middle (.ofWords bank output)
  quads : f.quads=a.fragments.quads
  cables : f.host.count=a.cube.cables
  raw : f.count≤a.cube.maxRows

variable (e : SparseEmission a f orig fit cells)
include e

/-- The two genuine cable passes and the raw directory fit the single reserved capacity. -/
theorem SparseEmission.capacity : (f.stream (readings orig)).length≤a.fragments.capacity := by
  have size := stream_length f.host (readings orig) (fun c => readings orig (f.supplied+c))
    ((List.range f.count).map (f.row (readings orig)))
  simp only [List.length_map,List.length_range] at size
  change (f.stream (readings orig)).length≤2*f.host.count+f.count at size
  rw [e.cables] at size
  change _ ≤ 2*a.cube.cables+a.cube.maxRows+1
  have := e.raw; omega

/-- A word outside the fragment reservation, except for control 29, is unchanged
by both native programs. This includes previously published six-word rows above it. -/
theorem SparseEmission.original (addr : ℕ) (clear : addr≠f.control+29)
    (outside : addr<a.fragments.start ∨ a.fragments.limit≤addr) : readings e.output addr=readings orig addr := by
  let l := a.fragments
  have ordered : l.start ≤ l.pairs ∧ l.pairs+2*l.cells ≤ l.triples ∧ l.triples+3*l.capacity ≤ l.cursors ∧
      l.cursors+l.cells ≤ l.limit := by
    simp only [FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.triples,
      FragmentArena.Layout.cursors,FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external]
    omega
  have size := e.capacity
  change (f.stream (readings orig)).length≤l.capacity at size
  have old : readings e.output addr=e.middle.mem addr := by
    apply e.result.other addr
    · change addr<l.pairs ∨ l.pairs+2*l.cells ≤ addr; change addr<l.start ∨ l.limit≤addr at outside; omega
    · change addr<l.triples ∨ l.triples+3*(f.stream (readings orig)).length ≤ addr
      change addr<l.start ∨ l.limit≤addr at outside; omega
    · change addr<l.cursors ∨ l.cursors+l.cells ≤ addr; change addr<l.start ∨ l.limit≤addr at outside; omega
  rw [old,e.image,Layout.image,Function.update_of_ne clear]
  apply Packing.BottomReports.Writer.write_outside
  rw [quadWords_length,e.quads]
  change addr<l.start ∨ l.start+4*(f.stream (readings orig)).length≤addr
  rcases outside with h|h
  · exact .inl h
  · apply Or.inr
    have pair : l.start+4*l.capacity=l.pairs := rfl
    change l.limit ≤ addr at h; omega

/-- The true occupied triple subarray of a chosen cell lies inside the allocated table. -/
theorem SparseEmission.triples_bound (data : ℕ → ℕ → Bool) (c : Fin a.fragments.cells) :
    FragmentBucket.start tag c.val + (spans (f.stream (readings orig)) data c.val).length ≤ a.fragments.capacity := by
  have h := (Layout.bucket_header fit B rfl cells data c e.result).2
  have len := (e.result.counts c).symm.trans h
  rw [←len]
  change FragmentBucket.start tag c.val+FragmentBucket.count tag c ≤ a.fragments.capacity
  rw [←FragmentBucket.start_step tag c]
  exact (FragmentBucket.start_le_rows tag (Nat.succ_le_of_lt c.isLt)).trans e.capacity

variable {team frame offsets ctl live ports : ℕ} {Site : Type}
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => readings e.output
local notation "O" => readings orig
variable (x : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output)) (place : a.SparsePlacement frame ctl)
include x place

/-- Controller operands surviving the native emitter and stable bucketer are
read in the chronological supplemental output, including the newly emitted count. -/
theorem SparseEmission.loaded (control : f.control=ctl) (fields : (R).toLayout.Fields (src))
    (controls : ∀ j : Fin 37, (O) (ctl+j.val)=a.controls j.val) :
    (batchLayout a frame ctl ((R).before (src) (R).cells)).Loaded (readings x.memory) := by
  apply x.loaded_in_arena a place fields
  intro k hk
  have order := a.sparse_order place.cells
  have before := place.beforeBank
  have small := k.isLt
  exact (e.original _ (by rw [control]; omega) (.inl (by omega))).trans (controls k)

/-- Both writers preserve the populated native fragment arrays and each actual
receiving bank, irrespective of the shapes of the other teams' sparse arguments. -/
theorem SparseEmission.patch_region (addr : ℕ) (lo : a.cube.cellBank≤addr) (hi : addr<a.fragments.limit) :
    readings x.memory addr=(src) addr := by
  have order := a.sparse_order place.cells
  have merged : addr < (R).merged := hi.trans_le order.2.2.1
  apply x.original _ (.inr (place.sortedBank.trans lo)) (.inl merged)
  have call : (R).merged ≤ (R).calls := (a.task_bounds team frame offsets ctl).1
  have tasks : (R).merged ≤ (R).tasks := (a.task_bounds team frame offsets ctl).2.1
  have before := place.beforeBank
  have head := place.beforeControl
  change ¬(((R).tasks≤addr ∧ _) ∨ (∃ c<(R).cells,addr=(R).calls+3*c) ∨ addr=frame+90)
  rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega

/-- All six native words at a valid compact ordinal survive the subsequent
fragment, task, and supplemental passes. -/
theorem SparseEmission.six_word (control : f.control=ctl) {i k : ℕ} (hi : i<a.cube.cells) (hk : k<6) :
    readings x.memory (a.before.six+6*i+k)=(O) (a.before.six+6*i+k) := by
  let addr := a.before.six+6*i+k
  have order := a.sparse_order place.cells
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have above : a.fragments.limit≤addr := by dsimp only [addr]; omega
  have bank : a.cube.cellBank≤addr := by omega
  have ctlLo := place.beforeBank
  have frameLo := place.beforeControl
  have srcWord := e.original addr (by rw [control]; omega) (.inr above)
  apply Eq.trans _ srcWord
  have full : (R).merged+(R).cells≤addr := by change a.before.merged+a.cube.cells≤addr; dsimp only [addr]; omega
  apply x.original addr (.inr (place.sortedBank.trans bank)) (.inr full)
  have last : addr < a.before.limit := by dsimp only [addr]; omega
  have calls : (R).calls=a.before.limit := rfl
  have tasks : a.before.limit ≤ (R).tasks := Nat.le_add_right ..
  change ¬(((R).tasks≤addr ∧ _) ∨ (∃ c<(R).cells,addr=(R).calls+3*c) ∨ addr=frame+90)
  rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderKeepFragments.lean
section

/-! # Reader operands through the emitted fragments and stable cell buckets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Both the live-fragment writer and the stable cell bucketer retain every physical word below their output arrays. -/
theorem afterFragments_word {w : ℕ} {before middle after : Memory w}
    (l : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {p : Fin b.rows → Fin 3 → ℕ} {s t : Bank w}
    (first : readings middle=l.image (readings before))
    (second : FragmentBucket.Result b tag p (.ofWords s middle) (.ofWords t after))
    (floor x : ℕ) (low : x<floor)
    (reserved : floor ≤ l.control ∧ floor ≤ l.quads ∧ floor ≤ b.pairs ∧ floor ≤ b.triples ∧ floor ≤ b.cursors) :
    after x=before x := by
  apply Fin.ext
  change readings after x=readings before x
  have across : readings after x=readings middle x := second.other x (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
  rw [across,first,FragmentRows.Layout.image,Function.update_of_ne (by omega : x≠l.control+29),
    Packing.BottomReports.Writer.write_outside _ _ _ _ (.inl (by omega))]

/-- The real fragment emitter updates only quadruples and control-directory slot 29.
The following stable bucketer writes only its three reserved arrays. -/
theorem afterFragments {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem before middle after : Memory w}
    (l : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {p : Fin b.rows → Fin 3 → ℕ} {s t : Bank w}
    (first : readings middle=l.image (readings before))
    (second : FragmentBucket.Result b tag p (.ofWords s middle) (.ofWords t after))
    (old : ReaderKept A entries pins boot pinMem before)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (reserved : A.next ≤ l.control ∧ A.next ≤ l.quads ∧ A.next ≤ b.pairs ∧ A.next ≤ b.triples ∧ A.next ≤ b.cursors) :
    ReaderKept A entries pins boot pinMem after := by
  apply old.advance
  intro x hx
  exact afterFragments_word l b first second A.next x (hx.below packet index) reserved

end RoutingISA.ReaderKept

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Scalar lower bounds of all later actual write regions, derived from the
single geometry placement above the physical pin arrays. The indirect geometry
controls and the sorted descriptor table have their own addressed placements. -/
theorem Layout.reader_bounds (a : Layout) (A : StartupArena) (team frame offsets control : ℕ)
    (placement : A.next ≤ a.cube.header.header) :
    let t := a.tasks team frame offsets control
    A.next ≤ a.cube.cellBank ∧ A.next ≤ a.cube.stop ∧ A.next ≤ a.fragments.quads ∧
    A.next ≤ a.fragments.pairs ∧ A.next ≤ a.fragments.triples ∧ A.next ≤ a.fragments.cursors ∧
    A.next ≤ a.fragments.external ∧ A.next ≤ a.fragments.counts ∧ A.next ≤ a.before.start ∧
    A.next ≤ a.before.merged ∧ A.next ≤ t.calls ∧ A.next ≤ t.tasks ∧ A.next ≤ a.after.start := by
  intro t
  have upper := a.cube.group_order
  have bounds := a.cube.writer_order
  have pc : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
  have cc : a.cube.cellBank ≤ a.cube.stop := Nat.le_add_right ..
  have fg : a.cube.stop ≤ a.fragments.start := by
    change a.cube.stop ≤ CubeConstants.arenaEnd a.cube.stop a.id
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have orderF : a.fragments.start ≤ a.fragments.quads ∧ a.fragments.quads ≤ a.fragments.pairs ∧
      a.fragments.pairs ≤ a.fragments.triples ∧ a.fragments.triples ≤ a.fragments.cursors ∧
      a.fragments.cursors ≤ a.fragments.external ∧ a.fragments.external ≤ a.fragments.counts :=
    ⟨le_rfl,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩
  have countEnd : a.fragments.counts ≤ a.before.start := by
    change a.fragments.counts ≤ a.fragments.counts+a.fragments.cells+1; omega
  have mb : a.before.start ≤ a.before.merged := by
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  obtain ⟨calls,tasks,endAt,_⟩ := a.task_bounds team frame offsets control
  change a.before.merged ≤ t.calls at calls
  change a.before.merged ≤ t.tasks at tasks
  have ac : t.calls ≤ a.after.start := by
    change a.before.limit ≤ a.before.limit+3*a.cube.cells+7*a.cube.cells+
      a.p.scratchStride*a.cube.cells+a.p.burstStride*a.cube.cells
    omega
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderKeepArguments.lean
section

/-! # Every true argument-building stage of the signed machine preserves the residue reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyCellReports
open CellPacket.Supplement.Batch

/-- From the report return to the end of all private calls. The intermediate
states are the native fragment and bucket output, compact task publication,
supplemental patch, sparse exterior encoding and typed serialization. -/
theorem afterArguments {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    {boot pinMem before emitted bucketed tasksAt encoded : Memory w}
    (old : ReaderKept A entries pins boot pinMem before)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (frags : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {payload : Fin b.rows → Fin 3 → ℕ} {afterEmit afterBucket : Bank w}
    (emit : readings emitted=frags.image (readings before))
    (bucket : FragmentBucket.Result b tag payload (.ofWords afterEmit emitted) (.ofWords afterBucket bucketed))
    (placedFragments : A.next ≤ frags.control ∧ A.next ≤ frags.quads ∧ A.next ≤ b.pairs ∧
      A.next ≤ b.triples ∧ A.next ≤ b.cursors)
    {Site : Type} (rows : CellControlRows.Layout) (p : ℕ → CellPacket.Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (fit : rows.toLayout.Room (readings bucketed) w)
    (taskImage : readings tasksAt=rows.toLayout.published (readings bucketed))
    (span : ∀ c < rows.cells, readings bucketed (rows.sorted+rows.padded+(rows.stops+c))-
      readings bucketed (rows.sorted+rows.padded+c)-1=3*((p c).parts.length+3))
    (frame : rows.frame=A.frame)
    (placedTasks : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (placedExterior : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts)
    (typed : ℕ → TypedBatch.Task) (arena : rows.toLayout.Arenas (readings bucketed) w typed)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} :
    let expanded := produced rows (readings bucketed) p geom extra
    let count := rows.before (readings bucketed) rows.cells
    let patched := written tasksAt (fun i => (expanded i).cell) count
    readings encoded=SparseExterior.written l owned (readings patched) l.count →
      ∀ {s es t final}, Runs pub mac callOwnedCells s (TypedBatch.written encoded typed count) es t final →
        ReaderKept A entries pins boot pinMem final := by
  intro expanded count patched sparse s es t final calls
  have bucketKeep := afterFragments frags b emit bucket old packet index placedFragments
  have supKeep := afterSupplement rows bucketed tasksAt p geom extra fit taskImage span bucketKeep frame packet index placedTasks
  have exteriorKeep := afterSparse l owned sparse supKeep packet index placedExterior
  exact afterTypedCalls rows.toLayout (readings bucketed) arena calls exteriorKeep packet index placedTasks.1

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderKeepActual.lean
section

/-! # Recovering reader words from actual returns and length-only allocation bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation DiagonalTallyRAM

/-- Any real pin return initiates the four-region preservation theorem, including
when the team has no guesses. The guess is recovered from the physical run. -/
theorem of_pin_return {w : ℕ} (A : StartupArena) (l : Pins.Layout) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (boot : Memory w) (bank : Bank w) (p : Pins.Return pub mac bank boot)
    (frame : Pins.Frame l (readings pub) (readings boot)) (frameFit : readings pub 0+24 < 2^w)
    (teams : 0 < l.teams) (stride : l.stride < 2^w) (count : l.count < 2^w)
    (width : l.width ≤ l.count) (fit : Pins.LoopFits w l)
    (entries pins : ℕ) (packet : entries*w ≤ A.copied) (row : l.ibase=A.ibase) (col : l.hbase=A.hbase) :
    ReaderKept A entries pins boot p.val.2.2 p.val.2.2 := by
  obtain ⟨E,eff⟩ := Pins.preparePins_exact l pub mac boot bank frame frameFit teams stride count width fit
  obtain ⟨bits,rfl⟩ := E.surjective p
  rw [(eff bits).2.2.2.2]
  exact of_prepared A l (Pins.extendGuess bits) boot entries pins packet row col

/-- The actual length-only fragment arena is placed above the reader's full pin
arrays, and the only low indirect store uses the geometric controls. Thus every
return of the linked row emitter and stable bucketer retains the reader image. -/
theorem after_fragment_return {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (l : SignedTaskArena.Layout) (ctl u v k : ℕ) :
    let f := FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
    f.Fits w (readings m) → readings m (readings pub 0+92)=ctl →
    (∀ i : Fin 37, readings m (ctl+i.val)=l.controls i.val) → readings pub 0+112 ≤ ctl →
    ctl+37 ≤ l.fragments.quads → f.host.count=l.cube.cables →
    readings m (readings pub 0+9) ≤ l.cube.maxRows → readings m (readings pub 0+11)=l.cube.cells →
    l.endAddress w u v k < 2^w → A.next ≤ l.cube.header.header → A.next ≤ ctl →
    entries*w ≤ A.copied → pins ≤ A.count →
    ∀ {boot pinMem es t mt}, ReaderKept A entries pins boot pinMem m →
      Runs pub mac FragmentRows.emitBucket r m es t mt → ReaderKept A entries pins boot pinMem mt := by
  intro f fit ptr words low below cables raw cells hi placed ctrl packet index boot pinMem es t mt kept run
  obtain ⟨_,_,_,rr,_,_,s,middle,_,first,_,result⟩ := FragmentRows.emitBucket_run pub mac r m l ctl u v k fit ptr words
    low below cables raw cells hi
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) rr
  have all := l.reader_bounds A 0 (pub 0).val 0 ctl placed
  have control : f.control=ctl := ptr
  have quads : f.quads=l.fragments.quads := by
    change readings m (readings m (readings pub 0+92)+28)=l.fragments.quads
    rw [ptr]
    exact words ⟨28,by decide⟩
  apply afterFragments f _ first result kept packet index
  exact ⟨control ▸ ctrl,quads ▸ all.2.2.1,all.2.2.2.1,all.2.2.2.2.1,all.2.2.2.2.2.1⟩

/-- All returns of the complete sparse external compression code preserve the
original reader words, with no condition on their values. -/
theorem after_sparse_return {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {boot pinMem : Memory w} (r : Bank w) (m : Memory w)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (frame : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frameFit : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (old : ReaderKept A entries pins boot pinMem m) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts)
    {es t mt} (path : Runs pub mac SparseExterior.prepare r m es t mt) :
    ReaderKept A entries pins boot pinMem mt := by
  obtain ⟨_,_,_,canonical,_,image,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) r m l owned frame loaded
    frameFit header initial safe
  obtain ⟨_,_,rfl⟩ := path.unique_of_deterministic (by decide) canonical
  exact afterSparse l owned image old packet index room

/-- The genuine signed subtotal suffix uses a reached, count-dependent record
interval, while the reader's original fields lie below the entire reservation
for all legal counts. This uses only the public geometry floor and the occupied
count bound to discharge the two lower-address requirements. -/
theorem after_finish {w : ℕ} (A : StartupArena) (entries pins : ℕ) (l : SignedTaskArena.Layout)
    (raw dim teams team width : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (boot pinMem m mu : Memory w) (earlier : List (TeamRAM.Event w))
    (os : List DiagonalTallyMaterialize.Operand) (xs : List (List Bool))
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (selected : ∀ x < l.after.start, x ≠ (pub 0).val+35 → mu x=m x)
    (input : AlignedAllocationInput (l.after.arenaFor os.length raw dim teams team width) pub mu os xs l.after.descriptors)
    {es t mt} (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (placement : A.next ≤ l.cube.header.header) (capacity : os.length ≤ l.after.bound.operands)
    (before : ReaderKept A entries pins boot pinMem m) : ReaderKept A entries pins boot pinMem mt := by
  have bounds := l.reader_bounds A team (pub 0).val 0 0 placement
  have reserve : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
  have fit := l.after.arena_lower capacity raw dim teams team width
  exact signedFinish_readerKept A entries pins pub mac _ s u boot pinMem m mu earlier os xs _ l.after.start
    prepared selected input run frame packet index ⟨by omega,by omega⟩ before

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderFinish.lean
section

/-! # Addressed reader sources on the chosen positive team's native finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube SignedTaskArena
open TeamContraction.ProcessorSlots DiagonalTallyRAM DiagonalTallyMaterialize DiagonalResidueRAM
open scoped BigOperators

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

/-- From the supplied records and their local subtotal, the actual positive
team's chosen returning bank keeps the original reader operands and contains
the global sums of the same physical rows. The suffix has no guess tape. -/
theorem reader_finish (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (entryCount pins raw d teams team width : ℕ)
    (os : List Operand) (rows : Fin teams → Fin d → ℕ)
    (bank : Bank w) (selected : Memory w) (events : List (TeamRAM.Event w))
    (pd : l.dim=d) (pt : l.cube.teams=teams) :
    let mac := install gen n S.routines
    let r := cellBank S.pub mac p.2.val.2.1 p.2.val.2.2
    let ar := l.after.arenaFor os.length raw d teams team width
    Runs S.pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      r p.2.val.2.2 events bank selected →
    (∀ k < l.after.start, k ≠ (S.pub 0).val+35 → selected k=p.2.val.2.2 k) →
    ∀ input : AlignedAllocationInput ar S.pub selected os (broadcast width rows) l.after.descriptors,
    (∀ c : Fin d, ar.localRow os c.val=rows ⟨team,input.fit.team⟩ c) →
    (∀ i c, rows i c<2^width) → (∀ c, ∑ i,rows i c<2^w) →
    (S.pub 0).val=A.frame → entryCount*w ≤ A.copied → pins ≤ A.count →
    A.next ≤ l.cube.header.header → os.length ≤ l.after.bound.operands →
    ReaderKept A entryCount pins S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
      ReaderKept A entryCount pins S.memory (S.pins p.1).val.2.2 (S.finish p ok).val.2.2 ∧
      ∀ c : Fin d,∀ j<w, (S.finish p ok).val.2.2 (l.tallyBits+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  intro mac r ar prep keep input localCounts rowFit sumFit frame packet ix geom cap before
  obtain ⟨es,t,mt,run,_,_,sum⟩ := signedFinish_runs ar S.pub mac r bank p.2.val.2.2 selected events
    os l.after.descriptors (traceCost events) rows prep le_rfl input localCounts rowFit sumFit
  have saved := ReaderKept.after_finish A entryCount pins l raw d teams team width S.pub mac
    r bank S.memory (S.pins p.1).val.2.2 p.2.val.2.2 selected events os (broadcast width rows)
    prep keep input run frame packet ix geom cap before
  rw [(S.finish_matches p ok run).2.2]
  refine ⟨saved,?_⟩
  have dst : (ar.bitFrame w).dst=l.tallyBits := by
    simpa only [pd,pt] using l.tallyBits_actual cap raw team width w
  intro c j hj
  rw [←dst]
  exact sum c j hj

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedReaderChosen.lean
section

/-! # The chosen lead team's typed chart entry on a genuine signed prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyMaterialize
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Build the typed chart receipt on the lead team's actual chosen finish,
starting at its real boot, its real pin choice and its checked operand rows.
Only the column sums are identified with the mathematical path tally: a
routing assignment can change which team carries an individual power bit. -/
noncomputable def readerImageOfPacketFinish {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (raw subt : ℕ) (extension : Fin 81 → Word w) (W : Wiring T sites t bits link inner length Edge)
    (star : ℕ) (ext : Exterior T sites link → Bool) (row col : Fin bits → Bool)
    (f : BroadcastFrame) (off copied : ℕ) (hdr : List Bool)
    (os : List Operand) (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (bank : Bank w) (selected : Memory w) (es : List (TeamRAM.Event w))
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let pins := W.pinLayout 0 A.ibase A.hbase star
    let mac := install gen n S.routines
    let ar := l.after.arenaFor os.length raw (par+Fintype.card J) (T+1) 0 subt
    BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f ⟨off,copied,A.dense⟩
      packet S.pub hdr S.bank S.memory →
    (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row →
    S.pub 20=word w start → (S.pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w → os.length ≤ l.after.bound.operands →
    ReaderKept A packet.entry.length bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
    Runs S.pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 es bank selected →
    (∀ a < l.after.start, a ≠ (S.pub 0).val+35 → selected a=p.2.val.2.2 a) →
    DiagonalTallyRAM.AlignedAllocationInput ar S.pub selected os (DiagonalTallyRAM.broadcast subt rows) l.after.descriptors →
    (∀ c, ar.localRow os c.val=rows 0 c) →
    (∀ i c,rows i c<2^subt) → (∀ c, ∑ i,rows i c<2^w) →
    (∀ c, (∑ i,rows i c)=∑ i, DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) →
    ReaderImage reader S.pub (S.finish p ok).val.2.2 row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a x) := by
  intro u v start packet pins mac ar loaded tape operand frame stride extent width loop separate
    geometry index advice endFit cap before prepared keep input counts small total columns
  have pk : packet.entry.length = 6+3*reader.gates+u := payload_length ..
  have room := l.reader_room A geometry index (pk ▸ advice) endFit
  have dimEq : l.dim=par+Fintype.card J := by rw [SignedTaskArena.Layout.dim,pdim,gdim]
  obtain ⟨retained,sums⟩ := S.reader_finish p ok l A packet.entry.length bits raw _ _ 0 subt os rows
    bank selected es dimEq teams prepared keep input counts small total frame advice index geometry cap before
  apply readerImageOfTypedPacketTally reader l A pdim gdim extension W star ext row col f off copied S.pub mac
    hdr S.bank S.memory (S.finish p ok).val.2.2 (S.pins p.1) tape tally loaded operand frame room.1
    stride extent width loop separate retained room.2.1 room.2.2.1 room.2.2.2 endFit
  intro c j hj
  rw [←columns]
  exact sums c j hj

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfFinish {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (raw subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfPacketFinish (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader S p ok l A pdim gdim teams raw subt (l.extension raw 0 subt old)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentRowsSparseLaunch.lean
section

/-! # Launching the physical sparse encoder from the actual report memory

Every bounded owned ordinal is decoded by the true typed-task producer.
The report memory supplies its compact cell header, live physical bits and
raw suffix. The fragment and patch images transport those words to the
sparse encoder, with explicit separation between all successive row writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments SparseExterior SignedTaskArena TypedTaskBuilder


variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
variable {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}

/-- The actual cell in the chronological report memory, before fragment emission. -/
structure SparseCell (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : Memory w)
    (data : ℕ → ℕ → Bool) (i : ℕ) where
  /-- Global cell number of the compact task. -/
  number : Fin a.fragments.cells
  /-- Raw chronological count and use bits of this report. -/
  tail : List Bool
  bank : readings orig (f.host.cells+2*number.val+1)=a.cube.cellBank+number.val*a.cube.cellStride
  full : readings orig (f.supplied+number.val)+tail.length≤a.cube.cellStride
  sixNumber : readings orig (a.before.six+6*i)=number.val
  sixWidth : readings orig (a.before.six+6*i+2)=readings orig (f.supplied+number.val)
  tailLength : readings orig (a.before.tailWidths+number.val)=tail.length
  ordered : Ordered (readings orig (f.supplied+number.val)) 0 (spans (f.stream (readings orig)) data number.val)
  sources : ∀ r ∈ spans (f.stream (readings orig)) data number.val, r.Reads orig
  reports : CompactWrite.Source orig (readings orig (f.host.cells+2*number.val+1)+readings orig (f.supplied+number.val)) tail
  extent : (encode (readings orig (f.supplied+number.val)) tail 0 (spans (f.stream (readings orig)) data number.val)).length ≤ a.fragments.stride

variable (e : SparseEmission a f orig fit cells)
variable {team frame offsets ctl live ports : ℕ} {Site : Type} {data : ℕ → ℕ → Bool}
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => readings e.output
local notation "O" => readings orig
local notation "num" => TypedTaskBuilder.Layout.before (CellControlRows.Layout.toLayout R) (readings e.output) a.cube.cells
variable (x : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output)) (place : a.SparsePlacement frame ctl)

/-- The fragment collector and task builder address the same physical bank
and the same supplied-width array in the public geometry layout. -/
structure SparseGeometry (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (offsets ctl : ℕ) : Prop where
  control : f.control=ctl
  controller : ctl+37≤a.cube.header.header
  banks : f.host.cells=a.cube.hostDirectory
  widths : f.supplied=offsets+2*a.cube.cables
  widthEnd : f.supplied+a.cube.cells≤ctl

/-- Native sparse record for the compact owned cell of the selected ordinal. -/
noncomputable def SparseCell.owned {i : ℕ} (c : SparseCell a f orig data i) : SparseExterior.Owned :=
  emittedOwned a f (O) fit cells c.number data ((O) (f.host.cells+2*c.number.val+1))
    ((O) (f.supplied+c.number.val)) c.tail

include e x place in
/-- A live cell's real six-word header, bank and raw report bits in the
post-report memory suffice for its exact native sparse-entry precondition. -/
theorem SparseEmission.initial_in_patch {u v k i : ℕ} (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) (hi : i<num) (c : SparseCell a f orig data i)
    (global : c.number.val=globalCell (R).toLayout (src) i) :
    (c.owned (fit:=fit) (cells:=cells)).Initial (batchLayout a frame ctl num) i x.memory := by
  let g := c.number.val
  let width := (O) (f.supplied+g)
  let dense := (O) (f.host.cells+2*g+1)
  have ord := a.sparse_order place.cells
  have order := arena_order a
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have gc : g<a.cube.cells := c.number.isLt
  have index : i<a.cube.cells := hi.trans_le ((R).before_le (src) (R).cells)
  have pairRoom : a.fragments.start≤a.fragments.pairs ∧ a.fragments.pairs+2*a.fragments.cells ≤ a.fragments.triples ∧
      a.fragments.triples+3*a.fragments.capacity≤a.fragments.cursors ∧ a.fragments.cursors≤a.fragments.limit := by
    simp only [FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.triples,
      FragmentArena.Layout.cursors,FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external]; omega
  have size := e.capacity
  have kept (addr : ℕ) (ht : (a.fragments.pairs≤addr ∧ addr<a.fragments.pairs+2*a.fragments.cells) ∨
      (a.fragments.triples≤addr ∧ addr<a.fragments.triples+3*(f.stream (O)).length)) : readings x.memory addr=(src) addr :=
    e.patch_region x place _ (by omega) (by omega)
  have task := x.dense_task (show (R).sorted+(R).padded ≤ (R).tasks by have sorted := place.sortedBank; change a.p.sorted+a.p.padded ≤ (a.tasks 0 0 0 0).tasks; omega)
    (show (R).merged+(R).cells≤(R).tasks by change a.before.merged+a.cube.cells≤(a.tasks 0 0 0 0).tasks; omega) hi
  rw [←global] at task
  have hdr := geo.controller
  have group := a.cube.writer_order
  have limit := place.beforeBank
  have ptr : (src) ((R).banks+2*g+1)=dense := by
    change (src) (a.cube.hostDirectory+2*g+1)=_
    dsimp only [dense]; rw [geo.banks]
    apply e.original _ (by rw [geo.control]; omega) (.inl ?_)
    change _ < a.fragments.quads; omega
  have supplied : (src) ((R).offsets+2*(R).cables+g)=width := by
    change (src) (offsets+2*a.cube.cables+g)=_
    rw [←geo.widths]
    have before := geo.widthEnd
    exact e.original _ (by rw [geo.control]; omega) (.inl (by omega))
  have tail : (src) ((R).tails+g)=c.tail.length := by
    change (src) (a.before.tailWidths+g)=_
    have reserve : a.fragments.limit ≤ a.before.tailWidths := le_rfl
    exact (e.original _ (by rw [geo.control]; omega) (.inr (by omega))).trans c.tailLength
  have beforeCell (z : ℕ) (lo : a.cube.cellBank≤z) (upper : z<a.cube.stop) : readings x.memory z=(O) z :=
    (e.patch_region x place z lo (by omega)).trans (e.original _ (by rw [geo.control]; omega) (.inl (by omega)))
  have location (r : Span) (hr : r ∈ spans (f.stream (O)) data g) : r.source=dense+r.start := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hq,tag⟩ := List.mem_filter.mp hq
    have eq : q.cell=g := of_decide_eq_true tag
    have found := (stream_located f.host (O) (fun j => (O) (f.supplied+j)) _ q hq).2
    change q.source=dense+q.start
    rwa [eq] at found
  have bank : dense=a.cube.cellBank+g*a.cube.cellStride := c.bank
  have full : width+c.tail.length≤a.cube.cellStride := c.full
  have spanReads (r : Span) (hr : r ∈ spans (f.stream (O)) data g) : r.Reads x.memory := by
    intro j hj
    have bound := ordered_stop c.ordered hr
    change r.start+r.bits.length ≤ width at bound
    have loc := location r hr
    apply (beforeCell _ (by omega) ?_).trans (c.sources r hr j hj)
    rw [loc,bank,Nat.add_assoc]
    exact cell_address gc (by omega)
  have tailReads : CompactWrite.Source x.memory (dense+width) c.tail := by
    intro j hj
    apply (beforeCell (dense+width+j) (by omega) ?_).trans (c.reports j hj)
    rw [bank,Nat.add_assoc]; exact cell_address gc (by omega)
  exact owned_initial_in_arena a f (O) fit cells c.number data c.tail frame ctl num i u v k e.bank e.output x.memory
    e.result kept c.bank c.full e.cables e.raw ⟨index,index.trans_le place.cells⟩ high
    ((e.six_word x place geo.control index (k:=0) (by decide)).trans c.sixNumber)
    ((e.six_word x place geo.control index (k:=2) (by decide)).trans c.sixWidth)
    (task.1.trans ptr) (task.2.trans (congrArg₂ Nat.add supplied tail)) c.ordered spanReads tailReads c.extent

/-- The total array used by the native loop. Its unused entries have empty fields,
so this definition also covers zero cells and zero owned rows. -/
noncomputable def SparseEmission.ownedArray {count : ℕ} (atRow : (i : Fin count) → SparseCell a f orig data i.val)
    (i : ℕ) : SparseExterior.Owned :=
  if hi : i<count then (atRow ⟨i,hi⟩).owned (fit:=fit) (cells:=cells) else ⟨0,0,0,⟨0,[],[]⟩⟩

include e x place in
/-- All actual sparse entry inputs and independence of earlier writes follow
simultaneously from the post-report owned rows and the genuine native bucket. -/
theorem SparseEmission.launch {u v k : ℕ} (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) (atRow : (i : Fin num) → SparseCell a f orig data i.val)
    (global : ∀ i, (atRow i).number.val=globalCell (R).toLayout (src) i.val) :
    let os := SparseEmission.ownedArray (fit:=fit) (cells:=cells) atRow
    let l := batchLayout a frame ctl num
    (∀ i < l.count, (os i).Initial l i x.memory) ∧
      ∀ i < l.count, ∀ j < i, ∀ addr, (os i).Source l i addr → (os j).Outside l j addr := by
  intro os l
  have row (i : ℕ) (hi : i<num) : os i=(atRow ⟨i,hi⟩).owned (fit:=fit) (cells:=cells) :=
    dite_eq_left hi
  refine ⟨fun i hi => (row i hi) ▸ e.initial_in_patch x place geo high hi (atRow ⟨i,hi⟩) (global _),?_⟩
  apply batch_independent a frame ctl num os (((R).before_le (src) (R).cells).trans place.cells)
  · intro i hi; rw [row i hi]; exact (atRow ⟨i,hi⟩).number.isLt
  · intro i hi; rw [row i hi]; exact e.triples_bound data (atRow ⟨i,hi⟩).number
  · intro i hi; rw [row i hi]; exact (atRow ⟨i,hi⟩).extent
  · intro i hi; rw [row i hi]; let c := atRow ⟨i,hi⟩
    exact (owned_bank_bounds a f (O) c.number data c.tail c.bank c.full c.ordered).2
  · intro i hi; rw [row i hi]; let c := atRow ⟨i,hi⟩
    exact (owned_bank_bounds a f (O) c.number data c.tail c.bank c.full c.ordered).1

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
