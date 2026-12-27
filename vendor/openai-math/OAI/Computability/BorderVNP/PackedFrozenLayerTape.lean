-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenEnrichedNamedProgram
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
import OAI.Computability.BorderVNP.PackedHistoryRectangleRange
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.CellPacketEncodeRecord
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover

-- OAI/Computability/BorderVNP/PackedSelectedEpochNodeFrames.lean
section

/-! # Realizing all physical combining frames in an executed epoch

At the actual starting depth, the public range theorem supplies every positive
decoder depth, selector width and allocated rectangle. Thus one compiled
family operates on the epoch's assigned named states with the common
processor word width. Its gate, flag and histogram cost is measured on the
actual joined rectangle at each stage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.Frame Epoch Shortening Shortening.Adaptive Shortening.PublicDenseReceipt
open Packing PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The template's seed count is exactly the size of the scheduled directory,
including the relative bin tag. -/
theorem stageSeeds_offset {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    (i : Fin S.rounds) :
    S.source.stageSeeds S.last (S.high (EnrichedOuter.offset S start t)) i = seedCount S start t i := by
  have hl := level_offset S deep ht (i.val+1)
  simp only [SourcePath.stageSeeds,Seed,Fintype.card_prod,seedCount,dite_eq_left i.isLt]
  change Fintype.card (Cube D → Deck (S.level (EnrichedOuter.offset S start t) (i.val+1)+1)) * _ = _
  rw [hl]

/-- The checked range at the processor's actual public word width discharges
every numerical premise of the scheduled named-node compiler. -/
theorem Ranges.nodeRange {r n start T t : ℕ} {i : Fin S.rounds} {den cut : ℕ}
    (ranges : Ranges S r n start t i den cut) (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) :
    S.source.NodeRange S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
      (fun j => (before S start t j).sites) (fun j => (before S start t j).edges)
      (fun _ => (2*n*r)^2) (60*logWidth r n) i den cut := by
  let d := EnrichedOuter.offset S start t
  have level (j : ℕ) : S.source.asPath.depth S.last (S.high d) j = stageLevel S start t j :=
    level_offset S deep ht j
  have seed := stageSeeds_offset S deep ht i
  obtain ⟨a,ha,hlev,hfloor,hcut⟩ := ranges.depth
  obtain ⟨hd,hw,hscore,hs,_he,hsd,hv',he',hc,_pad,_log⟩ := ranges.words
  refine ⟨⟨a,ha,(congrArg (·+1) (level _)).trans hlev⟩, (level _) ▸ hfloor, (level _) ▸ hcut, ?_, ?_, ?_, ?_⟩
  · rw [seed,before_next]
    rfl
  · rw [seed,before_next]
    rfl
  · refine ⟨hd,hw,?_⟩
    rw [level]
    exact hscore
  · rw [seed]
    exact ⟨hs,hsd,hv',he',hc⟩

/-- For every sufficiently large length, all executed epochs admit their
actual named frame families, uniformly in the processor count and port type.
The full measured source receipt and the joined-rectangle work bound hold
for the same frames. -/
theorem eventually_epoch_nodes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ t < epochs scales.τ n, ∀ {P : Type} {bits : P → ℕ},
        let high := S.high (EnrichedOuter.offset S start t)
        let V := fun j => (before S start t j).sites
        let E := fun j => (before S start t j).edges
        let w := 60*logWidth r n
        ∃ nodes : ∀ i : Fin S.rounds, S.source.Node S.last high V E w S.fanIn i,
          (∀ i, SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn P i.val) (bits := width bits S.fanIn i.val)
            (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn
            (S.source.catalog (i.val+1)) ((2*n*r)^2) (nodes i)) ∧
          ∀ i, (nodes i).size+(2*S.fanIn+4)+Fintype.card (Words
            (Seed (S.source.pattern i).bins (S.source.asPath.depth S.last high (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p
              ((before S start t i).parallel S.fanIn) := by
  obtain ⟨den,cut,A,p,_hden,make⟩ := SourcePath.pathNode_frames.{u,v} S.source hm
  refine ⟨receiptFactor S.fanIn (bins S) A p,p,?_⟩
  filter_upwards [eventually_ranges S scales den cut,eventually_offsets S scales] with n range offsets
  intro r hr start t ht P bits high V E w
  have deep := (offsets r hr).1
  have hi (i : Fin S.rounds) : Ranges S r n start t i (den i) (cut i) := (range r hr).2 t ht i
  have hnode (i : Fin S.rounds) := Ranges.nodeRange S (hi i) deep ht
  obtain ⟨nodes,semantics,work⟩ := make (P := P) (bits := bits) S.last high S.fanIn S.positiveFanIn
    V E (fun _ => (2*n*r)^2) w hnode
  refine ⟨nodes,semantics,?_⟩
  intro i
  obtain ⟨_hd,_hw,_hscore,hs,he,_hseed,_hv',_he',_hc,hpad,_hlog⟩ := (hi i).words
  have hcost := work i (2^w) hs he hpad
  apply receipt_rowWork S (hi i) A p _
  have hlevel : S.source.asPath.depth S.last high (i.val+1) = stageLevel S start t (i.val+1) :=
    level_offset S deep ht _
  have hseed : S.source.stageSeeds S.last high i = seedCount S start t i := stageSeeds_offset S deep ht i
  simpa only [SourcePath.nodeRows,hlevel,hseed,CoverScale.sites,V,E,w] using hcost

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSelectedHistoryWork.lean
section

/-! # Verified gates and guessed bits of all selected combining stages

The same Boolean frames carry the measured source receipts, check their
physical histogram words and meet the per-rectangle budget. Each of their
occurrences in the entire rooted history is charged at its actual level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Shortening.Adaptive Packing Diagonal Filter TeamScales
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Actual source node family at one level of the outer copy tree. -/
noncomputable abbrev Nodes (start t w : ℕ) :=
  let high := S.high (EnrichedOuter.offset S start t)
  ∀ i : Fin S.rounds, S.source.Node S.last high (fun j => (before S start t j).sites)
    (fun j => (before S start t j).edges) w S.fanIn i

/-- Cost of a physical combining kernel using the very pins read by the
normalized execution, including all child conjunctions and guessed bits. -/
noncomputable def kernelWork {start t w : ℕ} (nodes : Nodes S start t w) (i : Fin S.rounds) :=
  let high := S.high (EnrichedOuter.offset S start t)
  let steps := S.source.namedKernels S.last high (fun j => (before S start t j).sites)
    (fun j => (before S start t j).edges) w nodes
  (steps i.val i.isLt).size + (2*S.fanIn+4) + Fintype.card (EnrichedOuter.Count S start t (fun _ => w) i.val)

/-- Express the charged gates and input bits on the source path's native pins. -/
theorem kernelWork_native {start t w : ℕ} (nodes : Nodes S start t w) (i : Fin S.rounds) :
    kernelWork S nodes i = (nodes i).size + (2*S.fanIn+4) + Fintype.card (PublicDenseReceipt.Words
      (PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level (EnrichedOuter.offset S start t) (i.val+1))) e.count w) := by
  dsimp only [kernelWork]
  rw [SourcePath.namedKernels_size]
  congr 1
  exact (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
    (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (EnrichedOuter.offset S start t)) (fun _ => w) i)).symm

/-- The source-correct family is compiled at every actual epoch and kept
unchanged when its gate, guard and guess costs are charged. Uniformly in
processor count, its complete tree of combining nodes uses strictly fewer
than r times n to the power 0.915 operations and guess pins. -/
theorem eventually_selected_receipt_work (hm : 0 < m) {a x : ℕ} (s : EpochScales S a x) :
    ∃ C p : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs s.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      ∀ (P : Fin T → Type) (bits : ∀ t, P t → ℕ),
        ∃ nodes : ∀ t : Fin T, Nodes S start t w,
          (∀ (t : Fin T) (i : Fin S.rounds),
            let high := S.high (EnrichedOuter.offset S start t)
            SourceTemplate.NodeRun.{u,v} (P := Port S.fanIn (P t) i.val) (bits := width (bits t) S.fanIn i.val)
              (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn (S.source.catalog (i.val+1))
              ((2*n*r)^2) (nodes t i)) ∧
          (∀ t i, kernelWork S (nodes t) i ≤ rowWork C (CoverScale.sites (Cube D) start)
            (logWidth r n) p ((before S start t i).parallel S.fanIn)) ∧
          (treeWork S.fanIn S.rounds T (fun t i => kernelWork S (nodes t) i):ℝ) < r*(n:ℝ)^(915/1000:ℝ) := by
  obtain ⟨C,p,compile⟩ := eventually_epoch_nodes.{u,v} S hm s
  obtain ⟨ω,hω,budget⟩ := eventually_treeWork S s C p
  refine ⟨C,p,ω,hω,?_⟩
  filter_upwards [compile,budget,eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n frames charge ranges
  intro r hr hrmax T start w P bits
  choose nodes sem cost using fun t : Fin T => frames r hr t t.isLt (P := P t) (bits := bits t)
  have measured (t : Fin T) (i : Fin S.rounds) : kernelWork S (nodes t) i ≤ rowWork C
      (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn) :=
    (kernelWork_native S (nodes t) i).le.trans (cost t i)
  exact ⟨nodes,sem,measured,charge r hr hrmax (ranges r hr).1 _ measured⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenEdgeRectangle.lean
section

/-! # Cable capacity of the actual selected seeded public stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Shortening Shortening.StaticRows Packing EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T)

include deep ht in
/-- The saved cable rectangle contains exactly the statically allocated retained and seed slots. -/
theorem tapeEdgeRectangle (i : Fin S.rounds) :
    (before S start t (i.val+1)).edges = edgeCapacity e (S.fanIn*(before S start t i.val).edges)
      (Fintype.card (PublicDenseReceipt.Seed (S.source.pattern i).bins
        (S.source.asPath.depth S.last (S.high (offset S start t)) (i.val+1)))) := by
  change _ = edgeCapacity e _ (S.source.stageSeeds S.last (S.high (offset S start t)) i)
  rw [stageSeeds_offset S deep ht i,before_next]
  rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedWorkNodeRectangle.lean
section

/-! # Size and address width of one selected private-width scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The site and cable arrays, supplied port arguments, and birth histogram slots charged
by one selected width computation. -/
noncomputable def widthScanRows (start t j ports : ℕ) : ℕ :=
  let next := before S start t (j+1)
  1 + CellAddressCircuit.count next.sites next.edges ports next.sites + seedCount S start t j

/-- The fixed sewing template determines the overhead per row of the joined input. -/
noncomputable def widthScanFactor := 4*sewFactor e (bins S)+bins S+2

/-- At a grouped public input with at most one port slot per site, the successor histogram
and stable width scan occupy a constant multiple of the joined rectangle. -/
theorem widthScanRows_volume {start t j ports V : ℕ}
    (seeds : seedCount S start t j ≤ V*bins S)
    (hp : ports ≤ ((before S start t j).parallel S.fanIn).sites) :
    widthScanRows S start t j ports ≤ widthScanFactor S*((before S start t j).parallel S.fanIn).volume V := by
  let sub := (before S start t j).parallel S.fanIn
  let next := before S start t (j+1)
  have sew : next.volume V ≤ sewFactor e (bins S)*sub.volume V := by
    rw [show next = sub.sew e (seedCount S start t j) from before_next S start t j]
    exact sub.sew_volume e _ _ _ seeds
  have hv : V ≤ sub.volume V := by unfold Shape.volume; omega
  have hs := seeds.trans (Nat.mul_le_mul_right (bins S) hv)
  change ports ≤ sub.sites at hp
  have hp' : ports ≤ sub.volume V := hp.trans (by unfold Shape.volume; omega)
  have one : 1 ≤ sub.volume V := by unfold Shape.volume; omega
  change 1+CellAddressCircuit.count next.sites next.edges ports next.sites+seedCount S start t j ≤ widthScanFactor S * sub.volume V
  rw [CellAddressCircuit.count,widthScanFactor,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,mul_comm (bins S) _]
  change next.sites+next.edges+V+1 ≤ _ at sew
  omega

/-- The full scan, including its seed input, is sortable with 64 processor address logs.
This follows from the actual padded site, cable and guess ranges at this stage. -/
theorem widthScanRows_log {r n start t ports den cut : ℕ} {i : Fin S.rounds}
    (range : Ranges S r n start t i den cut) (hl : 1 ≤ logWidth r n)
    (hp : ports ≤ ((before S start t i).parallel S.fanIn).sites) :
    Nat.clog 2 (widthScanRows S start t i ports) ≤ 64*logWidth r n := by
  let L := logWidth r n
  let w := 60*L
  obtain ⟨_,_,_,site,_,seed,site',edge',_⟩ := range.words
  have port : ports ≤ 2^w := hp.trans site
  have h : widthScanRows S start t i ports ≤ 16*2^w := by
    dsimp only [widthScanRows,CellAddressCircuit.count]
    have h1 : 1 ≤ 2^w := Nat.one_le_pow _ _ (by decide)
    change _ ≤ 2^w at site' edge' seed
    omega
  have hpow : 16*2^w = 2^(4+w) := by rw [pow_add]; rfl
  have word := Nat.clog_le_of_le_pow (h.trans_eq hpow)
  exact word.trans (by dsimp only [w,L]; omega)

/-- Word operations linear in this scan and cubic in its address length fit the
paper's row-cost convention with a coefficient fixed across all lengths and processors. -/
theorem widthScanRows_cubic {r n start t j ports V : ℕ} (A : ℕ) (hl : 1 ≤ logWidth r n)
    (hs : seedCount S start t j ≤ V*bins S) (hp : ports ≤ ((before S start t j).parallel S.fanIn).sites) :
    A*(widthScanRows S start t j ports)*(64*logWidth r n+1)^3 ≤
      rowWork (A*widthScanFactor S*65^3) V (logWidth r n) 3 ((before S start t j).parallel S.fanIn) := by
  let L := logWidth r n
  have hw : 64*L+1 ≤ 65*L := by dsimp only [L]; omega
  calc
    _ ≤ A*(widthScanFactor S*((before S start t j).parallel S.fanIn).volume V)*(65*L)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A (widthScanRows_volume S hs hp)) (Nat.pow_le_pow_left hw _)
    _ = _ := by dsimp only [rowWork,L]; ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSchedule.lean
section

/-! # Concrete source receipt frames inside the simultaneous stretch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized Packing TeamScales Epoch Cover
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical

universe u v w

variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m}

/-- The actual public word and row families at every chosen history level,
their verified node evaluations and the total number of gates and guess pins. -/
def selectedReceiptAt (S : SiteSchedule e) {a extra : ℕ} (s : EpochScales S a extra)
    (C p n r : ℕ) : Prop :=
  let T := epochs s.τ n
  let start := CoverScale.initialDepth (Cube D) r n
  let width := 60*logWidth r n
  ∀ (P : Fin T → Type) (bits : ∀ t, P t → ℕ),
    ∃ nodes : ∀ t : Fin T, Nodes S start t width,
      (∀ (t : Fin T) (i : Fin S.rounds),
        let high := S.high (EnrichedOuter.offset S start t)
        SourceTemplate.NodeRun.{u,v} (P := Shortening.Adaptive.Port S.fanIn (P t) i.val)
          (bits := Shortening.Adaptive.width (bits t) S.fanIn i.val)
          (S.source.pattern i) (S.source.stepDepth S.last high i) S.positiveFanIn (S.source.catalog (i.val+1))
          ((2*n*r)^2) (nodes t i)) ∧
      (∀ t i, kernelWork S (nodes t) i ≤ PackedHistoryCircuit.rowWork C (CoverScale.sites (Cube D) start)
        (logWidth r n) p ((before S start t i).parallel S.fanIn)) ∧
      (treeWork S.fanIn S.rounds T (fun t i => kernelWork S (nodes t) i):ℝ) < r*(n:ℝ)^(915/1000:ℝ)

/-- Choose the entire schedule after accounting for the proved cost of the
physical receipt frames. At each length the same batch supports those frames,
the exact private signed cell driver and the rounded parse and epoch offsets. -/
theorem exists_selected_physical_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{w} s (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (selectedReceiptAt.{u,v} S s C p) ∧
      AdmissibleRange b.ω (PrivateCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
        LengthBudget b cut n ∧ selectedReceiptAt.{u,v} S s C p n r ∧ PrivateCellBudgetAt A T B j H R k n r := by
  obtain ⟨cube,hc,S,run,chooseScales⟩ := exists_physical_schedule.{w,v} K e hm minimum
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s,chooseBatch⟩ := chooseScales extra
  obtain ⟨C,p,v,hv,frames⟩ := eventually_selected_receipt_work.{u,v} S hm s
  have charged : AdmissibleRange v (selectedReceiptAt.{u,v} S s C p) := frames
  refine ⟨s,C,p,?_⟩
  intro E d Q A T B j H R k limit hlimit
  obtain ⟨b,cap,cell,sizes⟩ := chooseBatch E (max d p) Q A T B j H R k (min limit v) (lt_min hlimit hv)
  have nodes := charged.shrink (cap.trans (min_le_right ..))
  refine ⟨b,cap.trans (min_le_left ..),nodes,cell,?_⟩
  intro cut
  filter_upwards [sizes cut,nodes.stretched b.rho_omega.le] with n physical receipt
  exact ⟨physical.1,receipt,physical.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSparseSchedule.lean
section

/-! # Common stretched schedule for the physical sparse packet and signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine Crossing PackedHistoryCircuit.Normalized

universe u v w

/-- The real compressed private packet, its restore-and-validate clock and its
signed value for all source directories at a fixed stretched length. -/
def SparseCellBudgetAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w p U : ℕ, M ≤ TeamScales.width n (1/5) → E ≤ TeamScales.width n (1/4) → 0 < w → w ≤ n →
    ∀ (D : Directory) (f : SparseExterior.Field), f.width+f.tail.length ≤ E →
    SparseExterior.Ordered f.width 0 f.spans → (∀ s ∈ f.spans, 0<s.bits.length) →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
    (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
    (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) → D.ProfileWidths →
    (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2) ∧ SparseExterior.clock w D p f ≤ n^25 ∧
      ∑ o ∈ choices SparseExterior.driver n (CompactFrame.pack w (Packet.input D p f.bytes)), o.2.value =
        (CellInput.mk D p f.values).weight

/-- On a fixed length and processor count, the calibrated native call bounds
also give the exact signed value of the restored logical cell. -/
theorem sparseCellBudget_of_privateCalls {A T B j H R k n r : ℕ}
    (paid : SparseExterior.PrivateCallsAt A T B j H R k n r) : SparseCellBudgetAt A T B j H R k n r := by
  intro M E w p U hM hE hw hwn D f hext ord pos static compact rec counts store raw digits format tabs refs hprof
  have bound := paid M E w p U hM hE hw hwn D f hext ord pos static compact rec counts store raw digits format tabs refs
  exact ⟨bound.1,bound.2,SparseExterior.cell_value D p f hw hprof bound.2⟩

/-- A single stretching exponent works for all scalar widths, physical exterior
data and directory values satisfying the certified local geometry. -/
theorem sparse_admissible (A T B j H R k : ℕ) : ∃ ω : ℝ, 0 < ω ∧ AdmissibleRange ω (SparseCellBudgetAt A T B j H R k) := by
  obtain ⟨ω,hω,valid⟩ := SparseExterior.eventually_private_cell A T B j H R k
  refine ⟨ω,hω,?_⟩
  filter_upwards [valid] with n hn
  intro r hr stretch
  apply sparseCellBudget_of_privateCalls
  intro M E w p U
  exact hn r M E w p U hr stretch

variable {D m : ℕ} [NeZero D] {F : Type u} [Field F]

/-- The selected history receipt and the actual zero-restoring private driver
share the same prime-field cube, epochs, stretch and length threshold. -/
theorem exists_selected_sparse_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{w} s (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (selectedReceiptAt.{u,v} S s C p) ∧ AdmissibleRange b.ω (SparseCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
        LengthBudget b cut n ∧ selectedReceiptAt.{u,v} S s C p n r ∧ SparseCellBudgetAt A T B j H R k n r := by
  obtain ⟨cube,hc,S,run,scales⟩ := exists_selected_physical_schedule.{u,v,w} K e hm minimum
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s,C,p,choose⟩ := scales extra
  refine ⟨s,C,p,?_⟩
  intro E d Q A T B j H R k limit hl
  obtain ⟨ω,hω,cell⟩ := sparse_admissible A T B j H R k
  obtain ⟨b,hb,frames,_,lengths⟩ := choose E d Q A T B j H R k (min limit ω) (lt_min hl hω)
  have valid := cell.shrink (hb.trans (min_le_right ..))
  refine ⟨b,hb.trans (min_le_left ..),frames,valid,?_⟩
  intro cut
  filter_upwards [lengths cut,valid.stretched b.rho_omega.le] with n hn localBudget
  exact ⟨hn.1,hn.2.1,localBudget⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryPrivateNamedRows.lean
section

/-! # The physical named run supplies the row coherence of private-site replay

A named receipt sorts exactly the parallel child cable rectangle and stores
the emitted dense directory on its successor. Exterior port rectangles are
constructed recursively from the original leaf's public injection. These are
the row equalities consumed by the actual sparse model induction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Parallel

open Shortening.Adaptive

/-- Capacity of the nested copy-and-port rectangle. -/
def nestedCapacity (k cap : ℕ) : ℕ → ℕ
  | 0 => cap
  | n+1 => k*nestedCapacity k cap n

/-- One public row per nested free port, using the same stride as each parallel step. -/
def nestedPorts {P : Type} {np : ℕ} (k : ℕ) (port : P ↪ Fin np) :
    (n : ℕ) → Port k P n ↪ Fin (nestedCapacity k np n)
  | 0 => port
  | n+1 => portRows k (nestedPorts k port n)

end Packing.Inherited.Parallel

namespace PackedHistoryCircuit.Normalized.SourcePath

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Packing Packing.Inherited
open Epoch Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {p : SourcePath b e h H ν}
    {V E cap : ℕ → ℕ} {Extra : ℕ → Type*}
    {keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (port : P ↪ Fin np)
    (seeds : ∀ i : Fin b, ((Cube D → Deck (p.asPath.depth last high (i.val+1)+1)) × (p.pattern i).bins.Bin) → ℕ)

/-- The real serializer's site rows, the nested exterior rows, and the public seed numbering. -/
noncomputable def NamedRun.privateSiteRows : r.program.SiteRows where
  nSite i _ _ := V (i.val+1)
  sites i c q := (r.directory i c q).sites
  nPort := Parallel.nestedCapacity k np
  ports := Parallel.nestedPorts k port
  seeds := seeds

private theorem directory_cable_heq {D lev V E : ℕ} {P K : Type} {bits : P → ℕ}
    {x y : PlacedPack D P bits K (Cube D) lev} (dx : Directory x V E) (dy : Directory y V E)
    (h : x = y) (hd : HEq dx dy) : HEq dx.cables dy.cables := by
  subst y
  obtain rfl := eq_of_heq hd
  rfl

/-- A concrete named run supplies every cable, capacity and port coherence
witness required for the field semantics of the private-program history. -/
noncomputable def NamedRun.modelRows :
    r.program.SiteModelRows r.saveNames (r.privateSiteRows port seeds) where
  capacity := E
  edges _ x := x.val.names.cables
  inputCap i c := (r.installed i c).capacity
  inputRows i c := (r.installed i c).slots
  savedCap _ _ _ := rfl
  savedRows i c q := directory_cable_heq (r.program.advance i c q).val.names (r.directory i c q).dense
    (r.stored i c q) (r.saved_names i c q)
  portCap _ := rfl
  portRows _ _ := rfl

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicBottomFrame.lean
section

/-!
# Initial public route rows of the repeated physical grid

All geometric coordinates, endpoint pointers, widths and integral neighbor
steps of the bottom public layout are fixed before the profile input. Two
shared Boolean constants supply the literal bits of this routed grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Packing Cover Cover.AddressCircuit Crossing Epoch Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D q d w : ℕ} {P K I : Type*} {bits : P → ℕ} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L)
    {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A routed public layout can be installed at the bottom of the history by
two shared constant gates. All vacant route names stay inactive. -/
theorem ready_constant_frames (σ : Type*) [Fintype σ]
    (fit : s.sites ≤ 2^w) (small : ∀ e, p.layout.width e < 2^w) :
    ∃ f : Frame σ (Pins (allowedMoves I L) q (d+1) s.sites s.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready enum p r row dummy (f.eval x) := by
  let org (v : p.layout.Site) := productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))
  let data := Function.extend row.site org (fun _ _ => false)
  let names := layoutInput p.layout row.site row.edge dummy w w data
  let act := Function.extend row.edge r.active (fun _ => false)
  let chosen (e : p.layout.Edge) (t : allowedMoves I L) :=
    if he : r.active e then decide (t = r.step e he) else false
  let move := Function.extend row.edge chosen (fun _ _ => false)
  let fixed : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool :=
    Sum.elim (fun j => Sum.elim (fun _ => decide (j.1 ∈ Set.range row.edge)) (move j.1) j.2)
      (Sum.elim act names)
  let f := (constants σ).select fun j => Sum.inr (fixed j)
  refine ⟨f,by simpa [f] using constants_size σ,?_⟩
  intro x
  have eq : f.eval x = fixed := by
    funext j
    rw [show f.eval x j = (constants σ).eval x (Sum.inr (fixed j)) from Frame.select_eval _ _ _ _,constants_eval]
    rfl
  rw [eq]
  refine ⟨represents_layoutInput p.layout row.site row.edge dummy data fit small,?_,?_,?_,?_,?_⟩
  · intro v j
    change data (row.site v) j = org v j
    exact congrFun (row.site.injective.extend_apply org (fun _ _ => false) v) j
  · intro i
    change decide (i ∈ Set.range row.edge) = true ↔ i ∈ Set.range row.edge
    simp
  · intro e
    change act (row.edge e) = r.active e
    exact row.edge.injective.extend_apply r.active (fun _ => false) e
  · intro i hi
    change act i = false
    exact Function.extend_apply' r.active (fun _ => false) i hi
  · intro e he t
    change move (row.edge e) t = decide (t = r.step e he)
    exact (congrFun (row.edge.injective.extend_apply chosen (fun _ _ => false) e) t).trans (by simp only [chosen,dite_eq_left he])

variable {J : Type} [Fintype J] (coords : Fin q ≃ J)
variable {z leaves copies lanes hops : ℕ} {Port : Type} {width : Port → ℕ}
    (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (input : Port ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

/-- Bottom of the actual repeated product-cover grid, with its explicit
generator lifts, stable tile/direction names and arbitrary private factors. -/
theorem grid_constant_frames (σ : Type*) [Fintype σ] (table :
    (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).Tables K)
    (allows : ∀ a : J → gamma 1, a ≠ 1 → (∀ i, a i=1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves J L)
    (fit : Fintype.card (Fin q → Deck (z+1)) ≤ 2^w)
    (small : ∀ e, (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).width e < 2^w) :
    let N := grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let shape := gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (DeckGrid.Direction q))
    let names := gridRows position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let route := gridRoutes position input order coords table allows
    ∃ f : Frame σ (Pins (allowedMoves J L) q (z+1) shape.sites shape.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready coords (Pack.mk N table) route names (fun _ => (1 : Fin q → Deck (z+1))) (f.eval x) := by
  intro N shape names route
  exact ready_constant_frames coords (Pack.mk N table) route names (fun _ => (1 : Fin q → Deck (z+1))) σ fit small


/-- The same two-gate initializer works simultaneously for every coefficient
type and private assignment on the given public bottom grid. -/
theorem uniform_grid_constant_frames (σ : Type*) [Fintype σ]
    (allows : ∀ a : J → gamma 1, a ≠ 1 → (∀ i, a i=1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves J L)
    (fit : Fintype.card (Fin q → Deck (z+1)) ≤ 2^w)
    (small : ∀ e, (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).width e < 2^w) :
    let N := grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let shape := gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (DeckGrid.Direction q))
    let names := gridRows position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    ∃ f : Frame σ (Pins (allowedMoves J L) q (z+1) shape.sites shape.edges w),
      f.size ≤ 2 ∧ ∀ (R : Type*) (table : N.Tables R) x,
        Ready coords (Pack.mk N table) (gridRoutes position input order coords table allows)
          names (fun _ => (1 : Fin q → Deck (z+1))) (f.eval x) := by
  intro N shape names
  let zero : N.Tables Unit := default
  obtain ⟨f,cost,ready⟩ := grid_constant_frames coords position input order σ zero allows fit small
  refine ⟨f,cost,?_⟩
  intro R table x
  obtain ⟨ports,orig,present,active,hole,move⟩ := ready x
  exact ⟨ports,orig,present,active,hole,move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEnrichedNamedRowStep.lean
section

/-! # Original site row in a true named combining step

The public sparse row carried by the child is retained with that child's
rectangle offset. Both incoming and outgoing sorts operate on cables. The
saved physical names and the original-port attachment refer to exactly the
same surviving vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Shortening.PublicParallel
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem storedSiteName {D l V E : ℕ} {K P : Type} {bits : P → ℕ}
    (result saved : PlacedPack D P bits K (Cube D) l) (rows : Normalized.Directory result V E)
    (names : Normalized.Directory saved V E) (hs : saved = result.dense rows.cables)
    (hd : HEq names rows.dense) (v : result.pack.layout.Site) :
    let store : Storage result.pack.layout saved.pack.layout := by rw [hs]; exact Storage.dense _ rows.cables
    (names.sites (store.site v)).val = (rows.sites v).val := by
  subst saved
  cases eq_of_heq hd
  rfl

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {source : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ t, source.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, source.Node last high V E w k i}
variable (r : source.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (source.NamedGood last high V E w cap keep) i.val)
    (hist : (r.program.stage i c).Index e)

set_option maxHeartbeats 1200000 in
/-- The saved physical row of an arbitrary retained original vertex, including
private boxes with no live attached port. -/
theorem namedSuccessor_site (j : Fin k) (v : (c j).val.placed.pack.layout.Site) :
    let a := r.program.advance i c hist
    let s := (normalizedStage e (r.program.stage i c) hist).trans
      (Retains.store (namesStorage r.program r.saveNames i c hist))
    (a.val.names.sites (s.site ⟨j,v⟩)).val = j.val * V i.val + ((c j).val.names.sites v).val := by
  let step := r.program.stage i c
  let a := r.program.advance i c hist
  calc
    _ = ((r.directory i c hist).sites (.inl ⟨j,v⟩)).val :=
      storedSiteName (step.result e hist) a.val.placed (r.directory i c hist) a.val.names
        (r.stored i c hist) (r.saved_names i c hist) (.inl ⟨j,v⟩)
    _ = _ := (SourcePath.NamedRun.retained_sites source last high V E w cap keep hk r i c hist ⟨j,v⟩).trans (by
      change ((c j).val.names.sites v).val + V i.val*j.val = _
      ac_rfl)

/-- Row-major child offset of the host of each original external port on the
same histogram and the same named state saved by the actual step. -/
theorem namedSuccessor_row (j : Fin k) (p : Port k P i.val) :
    let a := r.program.advance i c hist
    (a.val.names.sites (a.val.placed.pack.layout.attach (j,p))).val =
      j.val * V i.val + ((c j).val.names.sites ((c j).val.placed.pack.layout.attach p)).val := by
  let s := (normalizedStage e (r.program.stage i c) hist).trans (Retains.store (namesStorage r.program r.saveNames i c hist))
  exact (congrArg (fun v => ((r.program.advance i c hist).val.names.sites v).val) (s.attach (j,p))).trans
    (namedSuccessor_site r i c hist j _)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenTapeNamed.lean
section

/-! # Immutable rows on the actual named histogram successor

The public slot of every retained site is its child slot plus the stride of the
child rectangle. The same integer is read from the true saved directory after
its edge-only dense reorder. Every inserted seed site lies beyond that retained
rectangle and begins with an empty inherited tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Shortening Shortening.Adaptive Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Epoch Epoch.Round Diagonal.ExternalSew Diagonal.CellEntries
open VPVNP.VerifierNetwork (Frame)
open OAI.Computability.BorderVNP.Diagonal.ExternalSew.RowTrace (storedSiteName)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {last high : ℕ}
variable {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type*}
variable {keep : ∀ t, path.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, path.Node last high V E w k i}
variable (run : path.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
variable (hist : (run.program.stage i c).Index e)
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B)
variable {d d' : ℕ} (oldRoom : V i.val ≤ 2^d) (newRoom : k*V i.val ≤ 2^d')
variable (f : Frame (Fin k × Pins R B d) (Fin k × Pins R B d'))
variable (carry : Carries (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f) (x : Fin k × Pins R B d → Bool)
variable (states : ∀ j : Fin k, (c j).val.placed.pack.layout.Site → Site)
variable (image : ∀ j, S.Image (fun z => x (j,z)) ((c j).val.names.sites.trans Fin.valEmbedding) (states j))

omit [Fintype R] [Fintype B] in
include image in
private theorem live_old (j : Fin k) (a : R) (ha : a ∈ S.rows) (enabled : x (j,.inl (a,.inl ())) = true) :
    ∃ u, owner (fun z => x (j,z)) a = ((Fin.castLEEmb oldRoom) u).val := by
  obtain ⟨v,hv⟩ := (image j).owners a ha enabled
  exact ⟨(c j).val.names.sites v,hv⟩

set_option maxHeartbeats 1600000 in
include carry image in
/-- At a retained site of the saved named state, the actual carried public array
contains every old record once, in the same physical order. -/
theorem retained_named (j : Fin k) (v : (c j).val.placed.pack.layout.Site) :
    let a := run.program.advance i c hist
    let store := (normalizedStage e (run.program.stage i c) hist).trans
      (Retains.store (namesStorage run.program run.saveNames i c hist))
    (S.parallel k).atSite ((f.eval x) ∘ parallelPin) (a.val.names.sites (store.site ⟨j,v⟩)).val =
      (states j v).rows.map marked := by
  intro a store
  have names := RowTrace.namedSuccessor_site run i c hist j v
  have key : (a.val.names.sites (store.site ⟨j,v⟩)).val =
      ((Fin.castLEEmb newRoom) (flat j ((c j).val.names.sites v))).val := by
    rw [names]
    change j.val*V i.val + ((c j).val.names.sites v).val = ((c j).val.names.sites v).val + V i.val*j.val
    ac_rfl
  rw [key,S.parallel_at,parallel_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x
    (live_old i c S oldRoom x states image) j ((c j).val.names.sites v)]
  exact (image j).records v

set_option maxHeartbeats 1600000 in
include carry image in
/-- A seed-bank site in the saved dense result receives only newly emitted rows.
The carried old rectangles contain no live row with that site's key. -/
theorem seed_named (z : ((Cube D → Deck (path.asPath.depth last high (i.val+1)+1)) × (path.pattern i).bins.Bin))
    (v : TemplateSite e) :
    let a := run.program.advance i c hist
    let st := namesStorage run.program run.saveNames i c hist
    (S.parallel k).atSite ((f.eval x) ∘ parallelPin) (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val = [] := by
  intro a st
  obtain ⟨_,seed,eqn⟩ := run.site_numbers i c
  have key := storedSiteName ((run.program.stage i c).result e hist) a.val.placed (run.directory i c hist)
    a.val.names (run.stored i c hist) (run.saved_names i c hist) (.inr ⟨z,v⟩)
  change (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val = ((run.directory i c hist).sites (.inr ⟨z,v⟩)).val at key
  have bound : k*V i.val ≤ (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val := by
    rw [key,eqn hist (.inr ⟨z,v⟩)]
    exact Nat.le_add_right _ _
  rw [S.parallel_at]
  apply fresh_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x
    (live_old i c S oldRoom x states image)
  intro j u
  have fit := (flat j u).isLt
  change (flat j u).val ≠ _
  omega

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenTapeSave.lean
section

/-! # Public row sections on the exact sparse name table of a named save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Shortening Shortening.Adaptive Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Epoch Epoch.Round Diagonal.ExternalSew Diagonal.CellEntries
open VPVNP.VerifierNetwork (Frame)

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {last high : ℕ}
variable {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type*}
variable {keep : ∀ t, path.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, path.Node last high V E w k i}
variable (run : path.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
variable (hist : (run.program.stage i c).Index e)
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B)
variable {d d' : ℕ} (oldRoom : V i.val ≤ 2^d) (newRoom : k*V i.val ≤ 2^d')
variable (f : Frame (Fin k × Pins R B d) (Fin k × Pins R B d'))
variable (carry : Carries (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f) (x : Fin k × Pins R B d → Bool)
variable (states : ∀ j : Fin k, (c j).val.placed.pack.layout.Site → Site)
variable (image : ∀ j, S.Image (fun z => x (j,z)) ((c j).val.names.sites.trans Fin.valEmbedding) (states j))

local notation3 "dir" => run.directory i c hist

include carry image in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The carried child tape is a complete old-row section in the very same
physical directory used to save the chosen histogram. -/
theorem carried_section :
    (S.parallel k).Section ((f.eval x) ∘ parallelPin) ((dir).sites.trans Fin.valEmbedding)
      (fun v => v.elim (fun z => (states z.1 z.2).rows) (fun _ => [])) := by
  have old := live_old i c S oldRoom x states image
  constructor
  · rintro ⟨j,a⟩ hrow alive
    have ha : a ∈ S.rows := by
      change (j,a) ∈ (List.finRange k).flatMap (fun t => S.rows.map (t,·)) at hrow
      obtain ⟨t,_,hm⟩ := List.mem_flatMap.mp hrow
      obtain ⟨u,ha,hz⟩ := List.mem_map.mp hm
      have hu : u = a := congrArg Prod.snd hz
      exact hu ▸ ha
    have present : x (j,.inl (a,.inl ())) = true := (carry.active x j a) ▸ alive
    obtain ⟨v,hv⟩ := (image j).owners a ha present
    have he := carry.owner x j a ((c j).val.names.sites v) hv
    exact ⟨.inl ⟨j,v⟩,he.trans (SourcePath.NamedRun.retained_sites path last high V E w cap keep hk run i c hist ⟨j,v⟩).symm⟩
  · rintro (⟨j,v⟩|⟨a,v⟩)
    · rw [S.parallel_at]
      change _ = ((states j v).rows.map marked)
      have key := SourcePath.NamedRun.retained_sites path last high V E w cap keep hk run i c hist ⟨j,v⟩
      change ((dir).sites (.inl ⟨j,v⟩)).val = ((Fin.castLEEmb newRoom) (flat j ((c j).val.names.sites v))).val at key
      rw [show ((dir).sites.trans Fin.valEmbedding) (.inl ⟨j,v⟩) = _ from key,
        parallel_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x old]
      exact (image j).records v
    · rw [S.parallel_at]
      change _ = []
      apply fresh_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x old
      obtain ⟨_,seed,names⟩ := run.site_numbers i c
      intro j u
      change (flat j u).val ≠ ((dir).sites (.inr ⟨a,v⟩)).val
      rw [names]
      have bound : k*V i.val ≤
          ((siteRows e (run.program.stage i c).input (parallelName fun j => (c j).val.names.sites)
            seed.toEmbedding) (.inr ⟨a,v⟩)).val := Nat.le_add_right _ _
      exact Nat.ne_of_lt ((flat j u).isLt.trans_le bound)

section Dense

variable {Q : Type} {widths : Q → ℕ} {D' lev nSite nEdge : ℕ} {K' : Type}
    {fin fin' : Fintype Q} {d₀ : ℕ} (before after : PlacedPack D' Q widths K' (Cube D') lev)
    (source : Directory before nSite nEdge) (saved : Directory after nSite nEdge)
    (st : after = before.dense source.cables) (names : HEq saved source.dense)
    (programs : @Site.Programs D' Q fin widths before.pack.layout) (bits₀ : Pins R B d₀ → Bool)

omit [Fintype R] [Fintype B] in
include names in
/-- After the stable cable sort, the saved host has the same public row fields and
the exact program transported by the concrete private history recursion. -/
theorem dense_image (h : S.Image bits₀ (source.sites.trans Fin.valEmbedding) (fun v => (programs v).program)) :
    S.Image bits₀ (saved.sites.trans Fin.valEmbedding)
      (fun v => (carryPrivatePrograms before after source.cables st (fin' := fin') programs v).program) := by
  subst after
  cases eq_of_heq names
  exact h

end Dense

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBankInheritedScalarBounds.lean
section

/-! # Scalar word bounds for retained interval records

The base of an empty clipped interval may equal the bank extent. Inclusive
endpoint bounds control that stored base as well as the other eight scalar
fields. Retaining a layer takes the maximum of the old bound and the new
extent. Final placement adds the cell's bit or box prefix once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical
open private record_fields from OAI.Computability.BorderVNP.CellDirectoryLiteralLoops

/-- Upper bound on each actual frozen scalar word, before final placement. -/
def Site.ScalarBound (s : Site) (U : ℕ) : Prop := ∀ a ∈ s.markedWords, a.2 ≤ U

/-- Erasing relocation tags gives the canonical unplaced packet words of the same row. -/
theorem marked_values (r : Record) : (marked r).map Prod.snd = Packet.record r := by
  have port (p : Port) : p.shift 0 = p := by cases p; simp [Port.shift]
  have route (t : Route) : t.shift 0 = t := by cases t; simp [Route.shift,port]
  have original : (r.shift 0).rebaseBox 0 = r := by
    cases r <;> simp [Record.shift,Record.rebaseBox,port,route]
  have tag (a : Kind × ℕ) : a.1.move 0 0 a.2 = a.2 := by rcases a with ⟨k,n⟩; cases k <;> simp [Kind.move]
  simpa only [tag,original] using marked_move 0 0 r

/-- Raw bounds on all birth records give a bound on their frozen words, including the ABI tags. -/
theorem Site.scalarBound_of_recordFields (s : Site) {U : ℕ} (h : ∀ r ∈ s.rows, Packet.RecordFields r U) :
    s.ScalarBound (max 3 U) := by
  intro a ha
  obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp ha
  apply record_fields r (h r hr)
  rw [← marked_values]
  exact List.mem_map.mpr ⟨a,hw,rfl⟩

/-- Both absolute starts and the width fit the new site extent, including an empty interval. -/
theorem Slice.bases_le (p : Slice) (s : Site) {n : ℕ}
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n) :
    s.work+p.oldStart ≤ s.size+n ∧ s.size+p.newStart ≤ s.size+n ∧ p.width ≤ s.size+n := by
  unfold Site.size
  omega

/-- Each of the nine marked command fields fits the successor extent or the unit tag. -/
theorem Slice.marked_le (p : Slice) (s : Site) {n : ℕ}
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n) :
    ∀ a ∈ marked (p.record s), a.2 ≤ max 1 (s.size+n) := by
  intro a ha
  have hb := p.bases_le s h₁ h₂
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,p.width),(.bitAddress,s.work+p.oldStart),
    (.plain,0),(.plain,1),(.bitAddress,s.size+p.newStart),(.plain,0),(.plain,1)] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- The new history preserves the old scalar bound and adds fields bounded by the
actual successor extent. The maximum introduces no multiplicative factor per retention. -/
theorem Site.scalarBound_retain (s : Site) {U n : ℕ} (old : s.ScalarBound U) {cuts : List Slice}
    (h₁ : ∀ p ∈ cuts, p.oldStart+p.width ≤ s.incoming) (h₂ : ∀ p ∈ cuts, p.newStart+p.width ≤ n) :
    (s.retain n cuts).ScalarBound (max U (max 1 (s.size+n))) := by
  intro a ha
  rw [s.markedWords_retain,List.mem_append] at ha
  rcases ha with ho | hn
  · exact (old a ho).trans (le_max_left ..)
  · obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp hn
    exact (p.marked_le s (h₁ p hp) (h₂ p hp) a ha).trans (le_max_right ..)

/-- Final placement adds at most one prefix to a marked scalar. -/
theorem Kind.move_le (tag : Kind) (off base u : ℕ) : tag.move off base u ≤ max off base+u := by
  cases tag <;> simp only [Kind.move] <;> omega

/-- Raw scalar values of all final records, with their real bit and box offsets. -/
theorem Site.placed_scalar_le (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ) :
    ∀ a ∈ (s.placedRows off base).flatMap Packet.record, a ≤ max off base+U := by
  intro a ha
  rw [← s.markedWords_move] at ha
  obtain ⟨⟨tag,n⟩,hn,rfl⟩ := List.mem_map.mp ha
  exact (tag.move_le off base n).trans (Nat.add_le_add_left (h _ hn) _)

/-- Every final sparse row meets the physical packet decoder's field bound. -/
theorem Site.placed_recordFields (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ)
    (r : Record) (hr : r ∈ s.placedRows off base) : Packet.RecordFields r (max off base+U) :=
  BankCharges.recordFields_of_words r _ fun a ha => s.placed_scalar_le h off base a (List.mem_flatMap.mpr ⟨r,hr,ha⟩)

/-- The site packet's row-count prefix also fits, together with the final placed fields. -/
theorem Site.placed_packet_le (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ) :
    ∀ a ∈ Packet.fieldList Packet.record (s.placedRows off base), a ≤ max s.rows.length (max off base+U) := by
  intro a ha
  change a ∈ (s.placedRows off base).length :: _ at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · simp [Site.placedRows]
  · exact (s.placed_scalar_le h off base a ha).trans (le_max_right ..)

namespace Layer

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (v : p.layout.Site) {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
  (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 "outN" => (output e p bin perm positive first q).layout
local notation3 "cutRow" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 "inc" => incoming outN (.inl v)

/-- Each selected physical row satisfies the two addition guards required by the
fixed-width emitter, even if the row has zero lanes and starts at the bank end. -/
theorem slice_emit_room (r : LayerRow p v) (s : Site) (hin : s.incoming = incoming p.layout v)
    {w : ℕ} (hroom : max 1 (s.size+inc) < 2^w) :
    1 < 2^w ∧ s.work+(cutRow r).oldStart < 2^w ∧ s.size+(cutRow r).newStart < 2^w := by
  have cover := layer_covers e p bin perm binName positive first q v oldID nextID portID
  have member := (mem_layerCuts e p bin perm binName positive first q v oldID nextID portID).mpr ⟨r,rfl⟩
  have bound := (cutRow r).bases_le s ((cover.oldFit _ member).trans_eq hin.symm) (cover.newFit _ member)
  have hsize : s.size+inc < 2^w := (le_max_right ..).trans_lt hroom
  exact ⟨(le_max_left ..).trans_lt hroom,bound.1.trans_lt hsize,bound.2.1.trans_lt hsize⟩

/-- Exact guard of the arithmetic command once the public operands denote this physical row.
The expanded local record capacity pays for both additions at the selected output site. -/
theorem command_room (r : LayerRow p v) (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v)) {w : ℕ}
    (hroom : localRecords outN true (nextPrior e p bin perm positive first q prior)
      (nextPayload e p bin perm positive first q payload) test < 2^w)
    (x : Arg → ℕ) (hrow : command x = (cutRow r).record s) :
    1 < 2^w ∧ x .work+(x .oldBase+x .clip) < 2^w ∧ x .extent+x .newBase < 2^w := by
  have room := (retained_extent_le e p bin perm positive first q v s prior payload hin hwork test hv).trans_lt hroom
  have bounds := slice_emit_room e p bin perm binName positive first q v oldID nextID portID r s hin room
  have left : x .work+(x .oldBase+x .clip) = s.work+(cutRow r).oldStart :=
    congrArg (fun z : Record => match z with | .equal _ _ a _ => a.base | _ => 0) hrow
  have right : x .extent+x .newBase = s.size+(cutRow r).newStart :=
    congrArg (fun z : Record => match z with | .equal _ _ _ b => b.base | _ => 0) hrow
  exact ⟨bounds.1,left ▸ bounds.2.1,right ▸ bounds.2.2⟩

/-- All previous scalar words and every newly selected equality fit the maximum of the
previous bound and the actual expanded local record load of the current tested region. -/
theorem retained_scalarBound (s : Site) {U : ℕ} (old : s.ScalarBound U) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v)) (cuts : List Slice)
    (sorted : cuts.Perm (layerCuts e p bin perm binName positive first q v oldID nextID portID)) :
    (s.retain inc cuts).ScalarBound (max U (localRecords outN true
      (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test)) := by
  have cover := covers_perm sorted (layer_covers e p bin perm binName positive first q v oldID nextID portID)
  have extent := retained_extent_le e p bin perm positive first q v s prior payload hin hwork test hv
  have h := s.scalarBound_retain old (fun c hc => (cover.oldFit c hc).trans_eq hin.symm) cover.newFit
  exact fun a ha => (h a ha).trans (max_le_max_left _ extent)

/-- On the emitted list in public row order, a common cap on old words and the
current tile suffices unchanged. Only the final placement prefix is added. -/
theorem ordered_placed_fields (s : Site) {U : ℕ} (old : s.ScalarBound U) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v))
    (cap : localRecords outN true (nextPrior e p bin perm positive first q prior)
      (nextPayload e p bin perm positive first q payload) test ≤ U) (off base : ℕ) :
    let site := s.retain inc (orderedCuts p oldID portID v e bin perm binName positive first q nextID)
    ∀ r ∈ site.placedRows off base, Packet.RecordFields r (max off base+U) := by
  intro site
  have h := retained_scalarBound e p bin perm binName positive first q v oldID nextID portID s old
    prior payload hin hwork test hv _ (ordered_perm p oldID portID v e bin perm binName positive first q nextID)
  have bound : site.ScalarBound U := fun a ha => (h a ha).trans (max_le le_rfl cap)
  exact site.placed_recordFields bound off base

end Layer
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedInheritedLayerFreeze.lean
section

/-! # Fixed circuit freezing every retained interval on a physical branch

Old interval spans and offsets come from the public cut circuit. The complete
emitted nine-word row reads the real old and successor singleton-cell starts.
A bound on the actual expanded load discharges every numerical field guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Public output of one fixed-slot inherited row. -/
abbrev Output (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "src₀" => inputs e oldF newF cut work extent occupied portUsed successor

/-- The structural source assumptions name only upstream physical fields and local
size bounds. Site tables and branch profiles remain universally quantified. -/
structure RealInputs {P : Type*} {A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool) : Prop where
  /-- The old endpoint and width pins correspond to this sparse physical presentation. -/
  previous : Views.EndpointData p.layout oldF siteID oldID portID x
  /-- The successor endpoint and width pins name the actual chosen sewn branch. -/
  current : Views.EndpointData (output e p bin perm positive first q).layout newF (siteRows e p siteID seed)
    (outputRows e p bin perm positive first q oldID seed) portID x
  /-- No virtual old-site incidence array overflows the word field. -/
  oldFits : ∀ v, incoming p.layout v < 2^w
  /-- No virtual successor incidence array overflows the field. -/
  newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w
  /-- The site-work directory stores the full persistent old work. -/
  workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work
  /-- The extent column stores the old site's work and current incidence. -/
  extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size
  /-- Values furnished by the actual clipped interval pass. -/
  cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
    a.read (priorDescriptor (m := m) p bin perm binName z b)
  /-- Occupancy of the complete successor edge directory. -/
  success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed)
  /-- The old intrinsic program has the canonical incoming extent. -/
  incomingSize : ∀ v, (states v).incoming = incoming p.layout v
  /-- Cumulative payload accounts for the old work. -/
  oldWork : ∀ v, (states v).work ≤ payload v
  /-- Every retained site belongs to a true expanded tile within the word field. -/
  room : ∀ v : p.layout.Site, ∃ test : (output e p bin perm positive first q).layout.Site → Prop,
    test (.inl v) ∧ localRecords (output e p bin perm positive first q).layout true
      (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test < 2^w

/-- One gate list freezes all old interval commands for every accepted geometric
branch. The evaluator receives only current physical registers and the two
site-prefix lookups. Each active slot emits exactly nine tagged packet fields. -/
theorem exists_frozen :
    ∃ f : Frame σ (Row old D np × Output d w),
      f.size ≤ (table e oldF newF cut work extent).size +
        Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) + 1 +
        Fintype.card (Row old D np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (src₀).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (src₀).eval x (r,.inr (.inl j))) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
        (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
        (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
        (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
        (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
        RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
          siteID oldID portID seed states prior payload x →
        ∀ (v : p.layout.Site) (r : LayerRow p v),
          let row := name p oldID portID v r
          let newID := outputRows e p bin perm positive first q oldID seed
          let slice := layerSlice e p bin perm binName positive first q v oldID newID portID r
          List.ofFn (fun i => (kind i,value (fun j => f.eval x (row,.inr (.inr (i,j)))))) =
            marked (slice.record (states v)) := by
  obtain ⟨f,hf,hactive,howner,fields⟩ := emit d w (src₀)
  refine ⟨f,?_,hactive,howner,?_⟩
  · have hs := inputs_size e oldF newF cut work extent occupied portUsed successor
    omega
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h v r row newID slice
    have hr := input_command e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
      siteID oldID portID seed h.previous h.current h.oldFits h.newFits states h.workRead h.extentRead h.cuts h.success v r
    obtain ⟨test,hv,cap⟩ := h.room v
    have fits := command_room e p bin perm binName positive first q v oldID newID portID r (states v)
      prior payload (h.incomingSize v) (h.oldWork v) test hv cap _ hr
    exact (fields x row fits.1 fits.2.1 fits.2.2).trans (congrArg marked hr)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNineWords.lean
section

/-! # Nine-word interval commands as frozen site records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.NineWords

open VPVNP.VerifierNetwork ParseBatchSort

variable {R σ : Type*} {d w : ℕ}

/-- The public source order and the nine static relocation roles of interval commands. -/
def schema (rows : List R) (w : ℕ) : Schema R (R × Fin 9 × Fin w) where
  rows := rows
  tags _ := List.ofFn Layer.kind
  width _ := w
  pin r i j := (r,i,j)

/-- Coordinate wiring from a frozen tape pin to its scalar, flag, or owner in the interval frame. -/
def pin : Pins R (R × Fin 9 × Fin w) d → R × Layer.Output d w
  | .inl (r,.inl ()) => (r,.inl ())
  | .inl (r,.inr j) => (r,.inr (.inl j))
  | .inr (r,i,j) => (r,.inr (.inr (i,j)))

variable [Fintype σ] [Fintype R] (f : Frame σ (R × Layer.Output d w))

/-- Present the nine-word emitter as a frozen tape without copying any gate. -/
noncomputable def adapt : Frame σ (Pins R (R × Fin 9 × Fin w) d) := f.select pin

/-- Relabeling the output pins adds no gates. -/
@[simp] theorem adapt_size : (adapt f).size = f.size := by simp [adapt]

/-- The frozen schema reads the nine emitted fields with their actual relocation roles. -/
theorem read (rows : List R) (x : σ → Bool) (r : R) :
    (schema rows w).read ((adapt f).eval x) r =
      List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) := by
  apply List.ext_getElem
  · simp only [Schema.read,schema,List.length_ofFn]
  · intro i _ _
    simp only [Schema.read,schema,List.getElem_ofFn,adapt,Frame.select_eval,pin]
    apply Prod.ext
    · change (List.ofFn Layer.kind)[i]'_ = _
      rw [List.getElem_ofFn]
    · rfl

private theorem filterRead {A B : Type*} (rows : List A) (en : A → Bool) (get : A → B) :
    (rows.filterMap fun r => if en r then some (get r) else none) = (rows.filter en).map get := by
  induction rows with
  | nil => rfl
  | cons r rows ih => cases h : en r <;> simp [h,ih]

/-- Filter the actual owner and enable pins and read every scalar of each resulting row.
The outer list retains all command boundaries. -/
theorem atSite (rows : List R) (x : σ → Bool) (key : ℕ) :
    (schema rows w).atSite ((adapt f).eval x) key =
      (rows.filter (fun r => f.eval x (r,.inl ()) &&
        decide (value (fun j => f.eval x (r,.inr (.inl j))) = key))).map
        (fun r => List.ofFn fun i => (Layer.kind i,value fun j => f.eval x (r,.inr (.inr (i,j))))) := by
  rw [← filterRead,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  simp only [owner,adapt,Frame.select_eval,pin,Bool.and_eq_true,decide_eq_true_eq]
  congr 2
  exact read f rows x r

end Packing.Inherited.FrozenTape.NineWords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenLayerTape.lean
section

/-! # Complete immutable tie records on a physical shortening branch

The source rectangle covers cable bands at their incident sites, including loop bands exactly
once, and attached ports. The emitter computes the nine scalars from the physical old and
successor addresses. The final site lookup names every surviving row in the successor directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "rows" => Layer.Row old D np
local notation3 "src" => Layer.inputs e oldF newF cut work extent occupied portUsed successor

/-- All reserved endpoint-band and port slots, in the public rectangle order. -/
noncomputable def rectangle (old D np : ℕ) : List (Layer.Row old D np) :=
  (List.finRange (Fintype.card (Layer.Row old D np))).map Layer.order.symm

/-- The immutable schema of the new tie block, before splicing in previous layers. -/
noncomputable def schema (old D np w : ℕ) := NineWords.schema (rectangle old D np) w

private theorem active_owner {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (x : σ → Bool)
    (h : Views.EndpointData p.layout oldF siteID oldID portID x)
    (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID)
    (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID) (r : rows) (on : (src).eval x (r,.inl ()) = true) :
    ∃ v, value (fun j => (src).eval x (r,.inr (.inl j))) = (oldF.sites (siteID v)).val := by
  have ho : value (fun j => (src).eval x (r,.inr (.inl j))) = value (x ∘ oldF.ptr (Layer.endpoint r)) := by
    simp only [Layer.inputs,Frame.subst_eval,Layer.source_owner,Layer.tableFields,Layer.table,Frame.withInput_eval_inl,
      Function.comp_def]
  rw [ho]
  rcases r with ⟨⟨i,b⟩,side⟩ | i
  · simp only [Layer.inputs,Frame.subst_eval,Layer.source_live,Layer.tableFields,Layer.table,Frame.withInput_eval_inl]
      at on
    obtain ⟨z,rfl⟩ := (used _).mp on.1
    cases side
    · exact ⟨p.layout.dst z,h.dst z⟩
    · exact ⟨p.layout.src z,h.src z⟩
  · simp only [Layer.inputs,Frame.subst_eval,Layer.source_port_live,Layer.tableFields] at on
    obtain ⟨a,rfl⟩ := (ports _).mp on
    exact ⟨p.layout.attach a,h.attach a⟩

variable [NeZero D]

/-- Contract of the physical interval emitter for all real geometric inputs. Every enabled row
has an attained owner. Its per-site records include all nine tagged scalars in source order. -/
def Realizes {z : ℕ} (code : Fin s ↪ Fin (2^z)) (f : Frame σ (Pins rows (rows × Fin 9 × Fin w) z)) : Prop :=
  ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
    Layer.RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
      siteID oldID portID seed states prior payload x →
    (∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID) →
    (∀ i, portUsed i = true ↔ i ∈ Set.range portID) →
    (schema old D np w).Block (f.eval x) (fun v => (code (siteID v)).val)
      (fun v => (Layer.orderedCuts p oldID portID v e bin perm binName positive first q
        (outputRows e p bin perm positive first q oldID seed)).map (fun sl => marked (sl.record (states v))))

/-- Total gate bound for the two site tables, branch cut lookups and the nine scalar emitters. -/
noncomputable def budget := (Layer.table e oldF newF cut work extent).size +
    Fintype.card rows*(1+d+6*w)*(30*d+16) + 1 + Fintype.card rows*(4500*(w+1)^2)

/-- One fixed physical frame freezes all inherited commands under the old site keys. -/
theorem exists_layer :
    ∃ f, f.size ≤ budget e oldF newF cut work extent ∧
      Realizes e oldF newF cut work extent occupied portUsed successor oldF.sites f := by
  obtain ⟨f,size,active,ownerBit,words⟩ := Layer.exists_frozen e oldF newF cut work extent occupied portUsed successor
  refine ⟨NineWords.adapt f,by simpa only [budget,NineWords.adapt_size] using size,?_⟩
  intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h used ports
  constructor
  · intro r _ en
    simp only [NineWords.adapt,Frame.select_eval,NineWords.pin,active] at en
    simpa only [owner,NineWords.adapt,Frame.select_eval,NineWords.pin,ownerBit] using
      active_owner e oldF newF cut work extent occupied portUsed successor p siteID oldID portID x
        h.previous used ports r en
  · intro v
    rw [schema,NineWords.atSite]
    have orderEq := Layer.selectedAt_names e oldF newF cut work extent occupied portUsed successor
      p siteID oldID portID h.previous used ports v
    simp only [rectangle,List.filter_map,Function.comp_def,active,ownerBit]
    simp only [Layer.selectedAt] at orderEq
    rw [orderEq,Layer.orderedCuts,List.map_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact words p bin perm binName positive first q siteID oldID portID seed states prior payload x h v
      (Layer.index p oldID portID v i)

/-- The successor's actual code on the prefix occupied by retained sites. -/
noncomputable def retainedCode : Fin s ↪ Fin (2^d') :=
  (Fin.castAddEmb (seeds * Fintype.card (TemplateSite e))).trans newF.sites

/-- One fixed frozen-tape frame names its nine-word records directly in the successor site
directory. The extra batch translates only owner keys and leaves the immutable fields in place. -/
theorem exists_successor_layer :
    ∃ f, f.size ≤ budget e oldF newF cut work extent + lookupCost s (Fintype.card rows) d d' ∧
      Realizes e oldF newF cut work extent occupied portUsed successor (retainedCode e newF) f := by
  obtain ⟨f,hf,real⟩ := exists_layer e oldF newF cut work extent occupied portUsed successor
  let next := retainedCode e newF
  refine ⟨(rekey oldF.sites next).subst f,?_,?_⟩
  · rw [Frame.subst_size]
    exact Nat.add_le_add hf (rekey_size _ _)
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h used ports
    have he : ((rekey oldF.sites next).subst f).eval x = (rekey oldF.sites next).eval (f.eval x) := by
      funext z; rw [Frame.subst_eval]
    rw [he]
    exact (real p bin perm binName positive first q siteID oldID portID seed states
      prior payload x h used ports).rekey _ oldF.sites next

omit [Fintype σ] [NeZero D] in
/-- A new seed-bank site has no inherited interval records in the successor tape. -/
theorem freshSeed {P : Type*} {bits : P → ℕ} {A : Type} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (seed : A ↪ Fin seeds) (a : A) (u : TemplateSite e)
    (x : Pins rows (rows × Fin 9 × Fin w) d' → Bool) (records : p.layout.Site → List (List (Kind × ℕ)))
    (h : (schema old D np w).Block x (fun v => (retainedCode e newF (siteID v)).val) records) :
    (schema old D np w).atSite x (newF.sites (siteRows e p siteID seed (.inr ⟨a,u⟩))).val = [] := by
  apply h.fresh
  intro v eqn
  have same : siteRows e p siteID seed (.inl v) = siteRows e p siteID seed (.inr ⟨a,u⟩) :=
    newF.sites.injective (Fin.ext eqn)
  cases (siteRows e p siteID seed).injective same

omit [Fintype σ] [NeZero D] in
/-- A layer block gives a whole-successor section, retaining the actual old row lists and
contributing the empty list at every newly inserted site. This section appends directly to
the prior chronological tape and to the new seed sections. -/
theorem successor_section {P : Type*} {bits : P → ℕ} {A : Type} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (seed : A ↪ Fin seeds)
    (x : Pins rows (rows × Fin 9 × Fin w) d' → Bool) (records : p.layout.Site → List CellSparse.Record)
    (h : (schema old D np w).Block x (fun v => (retainedCode e newF (siteID v)).val)
      (fun v => (records v).map marked)) :
    (schema old D np w).Section x ((siteRows e p siteID seed).trans (newF.sites.trans Fin.valEmbedding))
      (Sum.elim records (fun _ => [])) := by
  constructor
  · intro r hr live
    obtain ⟨v,hv⟩ := h.owners r hr live
    exact ⟨.inl v,hv⟩
  · rintro (v|⟨a,u⟩)
    · exact h.atSite v
    · exact freshSeed e newF p siteID seed a u x _ h

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end
