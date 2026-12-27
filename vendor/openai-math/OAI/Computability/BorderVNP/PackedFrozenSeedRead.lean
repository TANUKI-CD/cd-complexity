-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.PackedFrozenNativeRead
import OAI.Computability.BorderVNP.PackedSewnRecordCost
import OAI.Computability.BorderVNP.PackedFrozenLayerTape
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedCompleteBoundary
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.PackedFinalTieTerminal

-- OAI/Computability/BorderVNP/PackedFrozenTreeWork.lean
section

/-! # Gate budget for the complete tree of immutable command writers

The old-source mask and the selected tape writer run beside the real
width-augmented successor. All previous records use the actual selected
format's row count. The total estimate charges every occurrence of these
frames in the rooted tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

omit [NeZero D] in
/-- The old presence mask, two literals, and the immutable writer fit one public
rectangle bound. Geometry and its width extension are charged separately by
the sizes of the two source frames appearing in this very circuit. -/
theorem Shared.install_rowWork {M V L C p : ℕ} (shape : Shape) (rows : M ≤ shape.edges) (hL : 1≤L)
    {Input MeasuredInput A Widths Tape : Type} [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] [Fintype Tape]
    (O : Operands MeasuredInput A D M (60*L)) (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))
    (emit : Frame (Shared.Context Input O.Pin Widths M (60*L)) Tape) (bound : emit.size ≤ rowWork C V L p shape) :
    (Shared.install O fromGeo next emit).size ≤ O.frame.size+next.size+rowWork (C+186) V L (max 1 p) shape := by
  let v := shape.volume V
  have v₁ : 1 ≤ v := by unfold v Shape.volume; omega
  have e' : M ≤ v := rows.trans (by unfold v Shape.volume; omega)
  have unit : 1 ≤ v*L := Nat.mul_pos v₁ hL
  have mask : (M*(60*L)+2)*3 ≤ 186*v*L := by nlinarith only [unit,Nat.mul_le_mul_right L e']
  have h₁ : L ≤ L^(max 1 p) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (le_max_left 1 p)
  have hp := Nat.pow_le_pow_right hL (le_max_right 1 p)
  have both : (M*(60*L)+2)*3 + emit.size ≤ rowWork (C+186) V L (max 1 p) shape :=
    (Nat.add_le_add mask bound).trans ((Nat.add_le_add (Nat.mul_le_mul_left (186*v) h₁)
      (Nat.mul_le_mul_left (C*v) hp)).trans_eq (by unfold rowWork; dsimp only [v]; ring))
  have total := Shared.install_size O fromGeo next emit
  omega

/-- Price the selected writer on any prior format that fits the scheduled
row slots, with the actual seed and port types carried through their
cardinality equalities. -/
theorem NodeWork.on_rows {hm : 0 < m} {start baseRows t L C p : ℕ} {i : Fin S.rounds}
    (prior : Format) (rows : Fintype.card prior.Rows ≤ priorSlots S start baseRows t i)
    (bound : NodeWork S hm start t i baseRows L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  intro old w lev I A σ _ _ _ O key selectPin guess pass s np seedSize numPorts
  subst s; subst np
  intro seed oldRoom newRoom childPin cells cells' cw cw' oldF newF work extent occupied ports successor
  exact bound I A σ O key selectPin guess prior.Rows prior.Payload
    rows
    oldRoom newRoom childPin seed oldF newF work extent occupied ports successor

/-- Apply the budget to the actual carried schema and true scheduled seed and
port cardinalities, allowing the address types to use their physical names. -/
theorem NodeWork.on_format {hm : 0 < m} {start t T L C p : ℕ} {i : Fin S.rounds}
    (base : Format) (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    (bound : NodeWork S hm start t i (Fintype.card base.Rows) L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let prior := ProgramSchemas.stage S start w base t i
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  exact NodeWork.on_rows S (ProgramSchemas.stage S start (60*L) base t i)
    (ProgramSchemas.stage_slots S start (60*L) base deep ht i i.isLt.le).le bound

/-- The sum of the actual per-node ceilings, including the old presence mask,
is strictly below the paper's public-work exponent. The same fixed constants
bound the physical node circuits for every reached level and base format. -/
theorem eventually_frozen_tree_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs s.τ n
      let V := CoverScale.sites (Cube D) start
      let L := logWidth r n
      (∀ base ≤ C₀*physicalRows (bottom (D := D) start), ∀ t < T, ∀ i : Fin S.rounds, NodeWork S hm start t i base L C p) ∧
      (treeWork S.fanIn S.rounds T (fun t i => rowWork (C+186) V L (max 1 p) ((before S start t i).parallel S.fanIn)):ℝ)
        < r*(n:ℝ)^(915/1000:ℝ) := by
  obtain ⟨C,p,localWork⟩ := eventually_frozen_node_work S hm s C₀
  obtain ⟨ω,hω,tree⟩ := eventually_treeWork S s (C+186) (max 1 p)
  refine ⟨C,p,ω,hω,?_⟩
  filter_upwards [localWork,tree,eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n local' total ranges
  intro r hr hrmax start T V L
  exact ⟨local' r hr,total r hr hrmax (ranges r hr).1 _ (fun _ _ => le_rfl)⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSelectedNodeCost.lean
section

/-! # Sparse work of the selected native kernel including all immutable records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open EnrichedOuter TeamScales VPVNP.VerifierNetwork SourcePath.NamedRun
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
attribute [local irreducible] Node.frame VPVNP.VerifierNetwork.Frame.size selectedPass carryFrame
set_option maxRecDepth 5000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T)

variable {S deep ht} {P : Type} [Fintype P] {bits : P → ℕ} {n r : ℕ}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap (60*logWidth r n))
    (base : Format) (hm : 0 < m)
variable (wr : WidthRanges S start T (60*logWidth r n)) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start))

/-- The complete chronological kernel adds two copies of the true chosen geometry at
most, together with the width, histogram and immutable-record work per actual row.
The circuit in the conclusion is the one that returns every emitted word and flag. -/
theorem Compiled.tapeNative_rows (ht : t<T) (i : Fin S.rounds) (prior : Format) {C p den cut : ℕ}
    (rowCount : Fintype.card prior.Rows ≤ priorSlots S start (Fintype.card base.Rows) t i)
    (writers : NodeWork S hm start t i (Fintype.card base.Rows) (logWidth r n) C p)
    (range : Ranges S r n start t i den cut) (hL : 1≤logWidth r n)
    (hseeds : seedCount S start t i ≤ (CoverScale.sites (Cube D) start)*bins S) :
    (NativeTape.node (R.atLevel t ht).program i prior (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size + (2*S.fanIn+4) ≤
      2*((R.machine t ht).step i.val i.isLt).size +
        rowWork (C+186+widthNodeFactor S+(2*S.fanIn+4)) (CoverScale.sites (Cube D) start) (logWidth r n) (max 3 p)
          ((before S start t i).parallel S.fanIn) := by
  let tiles := CoverScale.sites (Cube D) start
  let ports := header.outer S start t
  let portID := privatePorts S leaf t
  let level := R.atLevel t ht
  let shape := (before S start t i).parallel S.fanIn
  let O := level.program.operands i
  let f := prior
  let siteRect := width_rectangle S deep ht
  let cableRect := tapeEdgeRectangle S deep ht
  let fit := wr.successor t ht
  let L := logWidth r n
  have hkey : O.keyBits = PublicDenseReceipt.operandBits D (S.source.pattern i).bins.Bin
      (stageLevel S start t (i.val+1)) := (level.program.keyBits i).trans
    (congrArg (PublicDenseReceipt.operandBits D (S.source.pattern i).bins.Bin) (level_offset S deep ht (i.val+1)))
  have hports : Parallel.nestedCapacity S.fanIn (portCapacity S tiles t) (i.val+1) = portSlots S start t (i.val+1) :=
    WorkWords.path_count S t (i.val+1)
  have seed := ProgramSchemas.stage_seeds S start deep ht i
  have emit : (NativeTape.emit level.program i f ports portID siteRect cableRect fit hm).size ≤ rowWork C tiles L p shape := by
    let V := fun j => (before S start t j).sites
    let E := fun j => (before S start t j).edges
    let high := S.high (offset S start t)
    let w := 60*L
    let Geo := S.source.StatePins S.last high V E w
    let A := ProgramSchemas.Seeds S.source S.last high i
    let Input := (Fin S.fanIn × f.Output (Geo i.val) (V i.val) w w) ⊕ PublicDenseReceipt.Words A e.count w
    let Widths := WithWidths (Geo (i.val+1)) (V (i.val+1)) w
    let σ := Shared.Context Input O.Pin Widths shape.edges w
    let sel : O.Pin → σ := Shared.selected
    let digits (a : A) (u : Fin e.count) (j : Fin w) : σ := Shared.input (.inr (a,u,j))
    let earlier (z : Fin S.fanIn × Pins f.Rows f.Payload w) : σ := Shared.input (.inl (z.1,.inr z.2))
    have room := NativeTape.rawFit e (siteRect i) (fit i)
    have charge := writers.on_rows S f rowCount (σ:=σ) O hkey sel digits seed hports
      (level.program.directorySeed i) ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans room) room earlier
      (NativeTape.oldFields level.program i f ports siteRect fit)
      (Views.literalFields (NativeTape.newFields level.program i f ports siteRect cableRect fit) Shared.literal)
      (NativeTape.oldWord level.program i f false) (NativeTape.oldWord level.program i f true)
      (sel ∘ O.col.occupied) (NativeTape.portUsed (k:=S.fanIn) i portID)
      (NativeTape.newOccupied level.program i f cableRect)
    unfold NativeTape.emit
    apply (NativeTape.keepPins_size _ _).le.trans
    exact charge
  have full := Shared.install_rowWork shape (le_refl _) hL O
    (NativeTape.geoPin (path := S.source) (last := S.last) (high := S.high (offset S start t))
      (V := fun j => (before S start t j).sites) (E := fun j => (before S start t j).edges) (k := S.fanIn) (w := (60*logWidth r n)) i f)
    (NativeTape.widthStep level.program i f ports siteRect fit) _ emit
  have widths := R.widthSteps_rowWork header le_rfl ht wr i range hL hseeds
  simp only [SourcePath.NamedRun.widthSteps,NamedKernel.scheduled_size] at widths
  have nativeWidth : (NativeTape.widthStep level.program i f ports siteRect fit).size ≤
      (R.nodes t ht i).size+rowWork (widthNodeFactor S) tiles L 3 shape := by
    simpa only [NativeTape.widthStep,Frame.subst_size,Frame.initial_size,Nat.zero_add] using widths
  have comp := level.program.operand_size i
  let W := shape.volume tiles*L^(max 3 p)
  have positive : 1≤W := Nat.mul_pos (show 1 ≤ shape.volume tiles by unfold Shape.volume; omega) (Nat.one_le_pow _ _ hL)
  have extra : (2*S.fanIn+4) ≤ (2*S.fanIn+4)*W := Nat.le_mul_of_pos_right _ positive
  have a : rowWork (C+186) tiles L (max 1 p) shape ≤ (C+186)*W :=
    (Nat.mul_le_mul_left ((C+186)*shape.volume tiles) (Nat.pow_le_pow_right hL (max_le_max_right p (by decide : 1 ≤ 3)))).trans_eq (Nat.mul_assoc ..)
  have b : rowWork (widthNodeFactor S) tiles L 3 shape ≤ widthNodeFactor S*W :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_left 3 p))).trans_eq (Nat.mul_assoc ..)
  rw [R.node_size t ht i]
  change (Shared.install O _ _ _).size + (2*S.fanIn+4) ≤ _
  apply (Nat.add_le_add_right full _).trans
  calc
    _ ≤ (R.nodes t ht i).size + ((R.nodes t ht i).size+(widthNodeFactor S)*W) + (C+186)*W + (2*S.fanIn+4)*W :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add comp (nativeWidth.trans (Nat.add_le_add_left b _))) a) extra
    _ = _ := by unfold rowWork; dsimp only [W]; ring

/-- In the attained stage format the earlier roster has exactly the number of
slots charged by the native writer. -/
theorem Compiled.tapeNative_rowWork (ht : t<T) (i : Fin S.rounds) {C p den cut : ℕ}
    (writers : NodeWork S hm start t i (Fintype.card base.Rows) (logWidth r n) C p)
    (range : Ranges S r n start t i den cut) (hL : 1≤logWidth r n)
    (hseeds : seedCount S start t i ≤ (CoverScale.sites (Cube D) start)*bins S) :
    (NativeTape.node (R.atLevel t ht).program i (ProgramSchemas.stage S start (60*logWidth r n) base t i.val)
      (header.outer S start t) (privatePorts S leaf t) (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm).size + (2*S.fanIn+4) ≤
      2*((R.machine t ht).step i.val i.isLt).size +
        rowWork (C+186+widthNodeFactor S+(2*S.fanIn+4)) (CoverScale.sites (Cube D) start) (logWidth r n) (max 3 p)
          ((before S start t i).parallel S.fanIn) :=
  R.tapeNative_rows base hm wr header leaf ht i (ProgramSchemas.stage S start (60*logWidth r n) base t i.val)
    (ProgramSchemas.stage_slots S start (60*logWidth r n) base deep ht i i.isLt.le).le writers range hL hseeds

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenPrepBudget.lean
section

/-! # Cost of the actual batched input to each augmented epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Shortening Shortening.PublicCapacity Packing
open Inherited FrozenTape ProgramSchemas WorkWords EnrichedOuter Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

private theorem log_for_subdivision {n r np V L : ℕ} (s : Shape) (extra : ℕ)
    (ports : np ≤ s.sites) (volume : s.volume V≤r*n) (hL : 1≤L) (hlog : L=logWidth r n) :
    Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ (60+Nat.clog 2 (8*(extra+1))+1)*L := by
  let c := 8*(extra+1)
  have size : s.sites+s.edges+np+1 ≤ 2*n*r := by dsimp only [Shape.volume] at volume; nlinarith only [ports,volume]
  have hU : 2*n*r ≤ 2^L := by rw [hlog,public_logWidth]; exact Nat.le_pow_clog (by decide) _
  have cfit : c ≤ 2^(Nat.clog 2 c) := Nat.le_pow_clog (by decide) _
  have logfit := Nat.le_mul_of_pos_right (Nat.clog 2 c) hL
  apply Nat.clog_le_of_le_pow
  apply (Nat.mul_le_mul cfit (size.trans hU)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by change _ ≤ (60+Nat.clog 2 c+1)*L; rw [Nat.add_mul,Nat.add_mul]; omega)

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

set_option maxHeartbeats 1400000 in
/-- All true child tapes, endpoint scans and newly installed records fit a fixed
quartic logarithm per old rectangle. The original geometric subdivision is
charged once for the entire batch. -/
theorem eventually_tape_pre {a x : ℕ} (scales : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs scales.τ n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ (base : Format), Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
        (t : ℕ) (ht : t<T) (ports : WorkWords.Ports (portSlots S start t 0))
        (fit : (before S start t 0).sites ≤ 2^w),
        (R.tapePre base t ht ports fit).size ≤ (R.machine t ht).pre.size+
          rowWork C V (logWidth r n) 4 (boundaryShape S start t) := by
  let ext := interiors S
  let Y := 60+Nat.clog 2 (8*(ext+1))+1
  let J := 15000*(8*(ext+1))*2*(Y+1)^3
  let G := 32000*(2*ext+1)*66^3
  obtain ⟨B,carry⟩ := eventually_subdivision_carry S scales C₀
  refine ⟨4+fan S*G+B+fan S*J,?_⟩
  filter_upwards [carry,eventually_boundaries S scales,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n old rooms ranges hn
  intro r hr start T V w base small deep P fp bits budget cap R t ht ports fit
  let L := logWidth r n
  let s := boundaryShape S start t
  let next := before S start t 0
  let np := portSlots S start t 0
  let fmt := epoch S start w base t
  let leafB := ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
  let fee := fun i : Fin (fan S) => PrepBatch.leafCharge (B:=leafB) (s:=s) (extra:=ext) fmt
    (priorEndpoints (S:=S) (start:=start) (w:=w) t) ports fit i
  let paid := s.volume V*L^4
  have hL : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hnp : np ≤ s.sites := by
    simpa only [np,portSlots,pow_zero,one_mul] using (ports_fit S start).1 t
  have hnp' := (ports_fit S start).2 t 0
  have first := (ranges r hr).2 t ht (⟨0,S.rounds_pos⟩ : Fin S.rounds)
  have he : next.edges ≤ 2^w := (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans first.words.2.2.2.2.1
  have width := widthCharge_cubic next.edges hnp' fit he rfl hL
  have hrows : next.sites+next.edges+1 ≤ (2*ext+1)*s.volume V := by
    apply le_trans (b:=next.volume V)
    · dsimp only [Shape.volume]; omega
    · exact s.subdivide_volume ext V
  have pow : L^3 ≤ L^4 := Nat.pow_le_pow_right hL (by decide : 3≤4)
  have wg : Prep.charge next.sites next.edges np w ≤ G*paid := by
    apply width.trans
    calc
      _ ≤ 32000*((2*ext+1)*s.volume V)*66^3*L^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrows)) pow
      _ = _ := by dsimp only [G,paid]; ring
  let W := Y*L
  have wW : w≤W := by change 60*L ≤ Y*L; exact Nat.mul_le_mul_right _ (by dsimp [Y]; omega)
  have logW := log_for_subdivision (L:=L) s ext hnp ((rooms r hr).1 t ht.le) hL rfl
  have scan (i : Fin (fan S)) := PrepBatch.leafCharge_cubic (s:=s) (extra:=ext) (B:=leafB) fmt
    (priorEndpoints (S:=S) (start:=start) (w:=w) t) ports fit i W wW logW
  have localRows : s.sites+s.edges+np+1 ≤ 2*s.volume V := by dsimp only [Shape.volume]; omega
  have plus : W+1 ≤ (Y+1)*L := by change Y*L+1 ≤ (Y+1)*L; rw [Nat.add_mul Y 1 L,one_mul]; exact Nat.add_le_add_left hL _
  have fresh : 15000*(8*(ext+1)*(s.sites+s.edges+np+1))*(W+1)^3 ≤ J*paid := by
    calc
      _ ≤ 15000*(8*(ext+1)*(2*s.volume V))*((Y+1)*L)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ localRows)) (Nat.pow_le_pow_left plus _)
      _ ≤ J*paid := by
        rw [mul_pow]
        apply le_trans (b:=J*s.volume V*L^3)
        · exact (by dsimp only [J]; ring : _ = _).le
        · simpa only [paid,Nat.mul_assoc] using Nat.mul_le_mul_left (J*s.volume V) pow
  let lookup := lookupCost s.sites (Fintype.card fmt.Rows) w w
  have each (i : Fin (fan S)) : fee i ≤ lookup+J*paid := (scan i).trans (Nat.add_le_add_left fresh _)
  have summed : (∑ i, fee i) ≤ fan S*(lookup+J*paid) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  have hlookup : fan S*lookup ≤ B*paid := by
    simpa only [paid,rowWork,Nat.mul_assoc] using old r hr base small deep t ht
  have p0 : 1≤paid := Nat.mul_pos (by dsimp [Shape.volume]; omega) (Nat.pow_pos hL)
  have measured := R.tapePre_size base t ht ports fit
  change (R.tapePre base t ht ports fit).size ≤ (R.machine t ht).pre.size+4+
    fan S*Prep.charge next.sites next.edges np w + ∑ i, fee i at measured
  apply measured.trans
  have cost := Nat.add_le_add (Nat.mul_le_mul_left (fan S) wg) summed
  rw [Nat.mul_add] at cost
  have four := Nat.le_mul_of_pos_right 4 p0
  change _ ≤ (R.machine t ht).pre.size+(4+fan S*G+B+fan S*J)*s.volume V*L^4
  rw [Nat.mul_assoc _ (s.volume V) (L^4)]
  change _ ≤ (R.machine t ht).pre.size+(4+fan S*G+B+fan S*J)*paid
  nlinarith only [cost,hlookup,four]

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeBudget.lean
section

/-! # Total gate and guess budget for the native chronological record tree -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas Diagonal TeamScales Filter EnrichedOuter
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The augmented machine's gates include every compiled frozen-row writer
and its measured state fields. The remaining inputs to this estimate are
the initial physical row count, the original selected geometric gate receipts
and the size of the actual bottom circuit. -/
theorem eventually_native_budget (hm : 0 < m) {u x : ℕ} (scales : EpochScales S u x)
    (A a B b J j C₀ Cf fExp Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      let w := 60*logWidth r n
      let V := CoverScale.sites (Cube D) start
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w),
        Machine.LocalSizes (r:=r) (n:=n) A a B b J j R.machine →
      ∀ (base : Format), Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      ∀ (header : WorkWords.Ports V) (leaf : P ↪ Fin V) (wr : WidthRanges S start T w)
        {σ : Type} [Fintype σ] (f : Frame σ (outerPins S start w base 0)),
        f.size+1 ≤ rowWork Cf V (logWidth r n) fExp (bottom (D:=D) start) →
        ((Q*(compile (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) f T)).size+
          Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨Cn,p,writer⟩ := eventually_frozen_node_work S hm scales C₀
  obtain ⟨Cp,prepare⟩ := eventually_tape_pre S scales C₀
  let C := Cf+Cp+(Cn+186+widthNodeFactor S+(2*S.fanIn+4))
  let h := max fExp (max 4 (max 3 p))
  obtain ⟨ω,hω,complete⟩ := eventually_tape_budget S A a B b J j 2 C h Q scales
  refine ⟨ω,hω,?_⟩
  filter_upwards [writer,prepare,complete,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n localNode localPre work ranges hn
  intro r hr bound T start w V deep P fp bits budget cap R sizes base rows header leaf wr σ fs f bottomSize
  have hL : 1≤logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  apply work r hr bound P bits deep budget cap R sizes base f
    (fun t ht => R.tapePre base t ht (prepHeader t header) (wr.initial t ht))
    (fun t ht => R.stageSteps base header leaf wr hm t ht)
  constructor
  · exact bottomSize.trans (rowWork_mono _ hL (by dsimp only [C]; omega) (le_max_left ..))
  · intro t ht
    have pre := localPre r hr base rows deep R t ht (prepHeader t header) (wr.initial t ht)
    exact pre.trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide : 0<2))
      (rowWork_mono _ hL (by dsimp only [C]; omega) ((le_max_left ..).trans (le_max_right ..))))
  · intro t ht i hi
    let k : Fin S.rounds := ⟨i,hi⟩
    have stages := localNode r hr (Fintype.card base.Rows) rows t ht k
    have native := R.tapeNative_rowWork base hm wr header leaf ht k stages ((ranges r hr).2 t ht k) hL ((ranges r hr).1 t k)
    change (R.stageSteps base header leaf wr hm t ht k.val k.isLt).size + _ ≤ _
    rw [R.stageSteps_size]
    exact native.trans (Nat.add_le_add_left (rowWork_mono _ hL (by dsimp only [C]; omega)
      ((le_max_right ..).trans (le_max_right ..))) _)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNativeSeed.lean
section

/-! # The actual grouped verifier grid and its complete chronological history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- One calibrated seed processor performs the full sparse immutable-record
computation, the two work scans, geometry, and all guesses within the strict
public exponent. Its cutoffs precede the arity, wiring and private witnesses. -/
theorem eventually_native_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs scales.τ n
      let copies := TeamScales.width n scales.α
      ∃ plan : SeedPlan S n r d T copies headerFactor Q, ∃ wr : WidthRanges S (d+1) T (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine ∧ plan.TapeWithin S wr hm := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,plans⟩ := eventually_measured_seed S hm scales physical headerFactor Q
  obtain ⟨v,hv,work⟩ := Compiled.eventually_native_budget S hm scales A a₀ B b J j 2 (5+64000*66^3) 3 Q
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [plans,work,eventually_native_bottom_range S scales,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n chosen all rows range hn
  intro r hr room d T copies
  let start := CoverScale.initialDepth (Cube D) r n
  let L := logWidth r n
  have depth : d+1=start := by
    have pos : 1 ≤ start := Nat.succ_pos _
    change start-1+1=start
    omega
  have stretch (z : ℝ) (le : min u v ≤ z) : (r:ℝ)≤2^((n:ℝ)^z) := room.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) le))
  obtain ⟨plan,sizes⟩ := chosen r hr (stretch u (min_le_left ..))
  have wr : WidthRanges S (d+1) T (60*L) := by rw [depth]; exact WidthRanges.of_ranges S (range r hr).2
  refine ⟨plan,wr,sizes,?_⟩
  intro teams time pins link inner Edge G order position σ fs f small fmt source
  have init := rows r hr
  dsimp only at init
  rw [←show d+1 = CoverScale.initialDepth (Cube D) r n from depth] at init
  have bound := all r hr (stretch v (min_le_right ..))
  dsimp only at bound
  rw [←show d+1 = CoverScale.initialDepth (Cube D) r n from depth] at bound
  exact bound plan.deep plan.compiled sizes fmt (Boundary.seedFormat_rows G order position copies) _ _ wr source
    (Boundary.seedTapeFrame_rowWork S plan G order position f small init.2 init.1)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSchemaLocalCost.lean
section

/-! # Local roster, scalar-tag and payload capacities of each concrete immutable block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse CellPacketGeometry.History Shortening.PublicCapacity Shortening.StaticRows
open PackedHistoryCircuit.Normalized
open scoped Classical

private theorem constant_sum {A : Type*} (L : List A) (c : ℕ) :
    (L.map fun _ => c).sum = L.length*c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul]; omega

private theorem nine_words {R : Type} (rs : List R) (w : ℕ) :
    tagWords (NineWords.schema rs w) = rs.length*9 := by
  simp only [tagWords,NineWords.schema,List.length_ofFn,constant_sum]

private theorem hook_words (old D w : ℕ) :
    tagWords (HookTape.schema old D w) = Fintype.card (InheritedHook.Row old D)*9 := by
  change ((HookTape.rows old D).map fun _ => 9).sum = _
  rw [constant_sum]
  exact congrArg (· * 9) (hook_length w old D)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- For each measurement, the actual retained, seed-main and hook block has linear
sparse volume. Only its bit-level payload introduces a factor equal to the word width. -/
theorem fresh_measure_le (M : Measure) (old : Shape) (np n w : ℕ) (A : Type) [Fintype A]
    (ports : np ≤ old.sites) (arity : Fintype.card A = n) :
    M.count (freshFormat e A old.edges np w) ≤
      roundSlots e (0,false)*physicalRows (old.sew e n)*(w+1) := by
  let cap := roundSlots e (0,false)*physicalRows (old.sew e n)
  have hr := (round_cards e (0,false) old np w n A ports arity).1
  have ht := (round_cards e (0,false) old np 1 n A ports arity).2
  have hb := (round_cards e (0,false) old np w n A ports arity).2
  have upper : cap ≤ cap*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ cap*(w+1)
  cases M with
  | slots =>
    exact hr.trans upper
  | payload =>
    exact hb.trans (Nat.mul_le_mul_left cap (Nat.le_succ w))
  | rows =>
    change (((LayerRows.schema old.edges D np w).append
      ((Birth.schema e (0,false) A w).append (HookTape.schema old.edges D w))).rows.length) ≤ _
    rw [Schema.append_length,Schema.append_length,layer_length,birth_length,hook_length]
    apply le_trans _ upper
    simpa only [RoundRows,Fintype.card_sum] using hr
  | words =>
    change tagWords ((LayerRows.schema old.edges D np w).append
      ((Birth.schema e (0,false) A w).append (HookTape.schema old.edges D w))) ≤ _
    rw [Schema.append_words,Schema.append_words,hook_words]
    have oldWords : tagWords (LayerRows.schema old.edges D np w) = Fintype.card (Layer.Row old.edges D np)*9 :=
      (nine_words _ w).trans (congrArg (· * 9) (layer_length w old.edges D np))
    rw [oldWords]
    apply (Nat.add_le_add_left (Nat.add_le_add_right (birth_tagWords_le w e (0,false) A) _) _).trans
    apply le_trans _ upper
    simpa only [RoundData,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,cap] using ht

/-- The actual subdivision emits nine tagged words per reserved endpoint, port or relay.
All four measurements are bounded by the resulting physical site and edge count. -/
theorem subdivision_measure_le (M : Measure) (s : Shape) (np extra w : ℕ) (ports : np ≤ s.sites) :
    M.count (Format.subdivision s.edges np extra w) ≤ 18*physicalRows (s.subdivide extra)*(w+1) := by
  let r := Fintype.card (Subdivision.Gates.Row s.edges np extra)
  let cap := physicalRows (s.subdivide extra)
  have h : r ≤ 2*cap := subdivision_card s np extra ports
  have words : r*9 ≤ 18*cap := (Nat.mul_le_mul_right 9 h).trans_eq (by ring)
  have upper : 18*cap ≤ 18*cap*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ 18*cap*(w+1)
  cases M with
  | slots => exact h.trans ((by omega : 2*cap ≤ 18*cap).trans upper)
  | rows => exact (subdivision_length w s.edges np extra).le.trans (h.trans ((by omega : 2*cap ≤ 18*cap).trans upper))
  | words =>
    have H : tagWords (Subdivision.Gates.tapeSchema s.edges np extra w) = r*9 :=
      (nine_words _ w).trans (congrArg (· * 9) (subdivision_length w s.edges np extra))
    exact H.le.trans (words.trans upper)
  | payload =>
    change Fintype.card (Subdivision.Gates.Row s.edges np extra × Fin 9 × Fin w) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fin,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ words).trans (Nat.mul_le_mul_left _ (Nat.le_succ w))

namespace Seed

open Cover DeckGrid Diagonal.ExternalSew

variable {q depth qe qa : ℕ} (n r : ℕ)
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
variable (copies holes w H : ℕ)
local notation3 "rs" => Seed.rows n r order position channels groups copies
local notation3 "V" => GridHosts.tileCount q depth
local notation3 "rate" => 2+2*Fintype.card (Direction q)

omit [NeZero D] in
/-- Each of the four base measurements comes from the actual routed seed tape. Only the
explicitly reserved holes add to the row count; they contain no scalar payload. -/
theorem bottom_measure_le (M : Measure) (vacant : holes ≤ H*V) :
    M.count (Format.bottom rs holes w) ≤ (9*(rate)+H)*(w+1)*V := by
  have row := row_slots n r order position channels groups copies holes
  have bits := payload_slots n r order position channels groups copies holes w
  have scalars := payload_slots n r order position channels groups copies holes 1
  have capacity : V*(rate)+holes ≤ (9*(rate)+H)*V := by
    nlinarith only [vacant,Nat.zero_le (V*(rate))]
  have full : (9*(rate)+H)*V ≤ (9*(rate)+H)*(w+1)*V :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  cases M with
  | slots => exact row.trans (capacity.trans full)
  | rows => exact (bottom_length rs holes w).le.trans (row.trans (capacity.trans full))
  | words =>
    change tagWords (Bottom.schema rs holes w) ≤ _
    rw [bottom_tagWords]
    rw [Bottom.card_payload,Nat.mul_one] at scalars
    apply scalars.trans
    nlinarith only [full,Nat.zero_le (H*V)]
  | payload =>
    apply bits.trans
    nlinarith only [Nat.zero_le (H*V),Nat.zero_le (H*w*V),Nat.zero_le ((rate)*V)]

end Seed

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenTerminalMeasure.lean
section

/-! # Physical size of the actual terminal record and payload schemas

The measurement follows the named subdivision and combining writers at every attained
stage. It includes their carried child records and the complete public payload-bit types.
At the terminal physical directory, the final binding tape contributes one additional
nine-word interval row for each of the two reserved cable ends and each supplied port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellPacketGeometry.History
open private epoch_le_logWidth from OAI.Computability.BorderVNP.PackedResources
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- One constant covers the bottom row factor, the retained/seed/hook template, and the
subdivision's endpoint and relay arity. It depends only on the fixed paid construction. -/
noncomputable def stageCoefficient (H : ℕ) := max H (max 18 (roundSlots e (0,false)))

/-- An attained epoch contains exactly the previous chronological writer's rows plus
the subdivision and all fresh nodes of its parallel tree, as measured by the actual format. -/
theorem attained_measure_le (start w T H : ℕ) (base : Format) (M : Measure)
    (deep : S.floor+1+S.drop*T ≤ start)
    (initial : M.count base ≤ H*(w+1)*physicalRows (boundaryShape S start 0)) :
    M.count (epoch S start w base T) ≤ ((T*(S.rounds+1)+1)*(stageCoefficient (e := e) H*(w+1)))*
      physicalRows (boundaryShape S start T) := by
  let C := stageCoefficient (e := e) H
  have hb : H ≤ C := le_max_left ..
  have hs : 18 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hf : roundSlots e (0,false) ≤ C := (le_max_right ..).trans (le_max_right ..)
  apply (measure_bounds S start w M base T (C*(w+1))
    (initial.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))) ?_ ?_).1 T le_rfl
  · intro t _
    let old := boundaryShape S start t
    have portRoom : portSlots S start t 0 ≤ old.sites := by
      simpa only [portSlots,pow_zero,one_mul] using (ports_fit S start).1 t
    have h := subdivision_measure_le M old _ (interiors S) w portRoom
    exact h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)).trans_eq (by
      change C*physicalRows (old.subdivide (interiors S))*(w+1) = C*(w+1)*physicalRows (old.subdivide (interiors S))
      ring))
  · intro t ht j hj
    let old := (before S start t j).parallel S.fanIn
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    have slots : portSlots S start t (j+1) ≤ old.sites := by
      change S.fanIn^(j+1)*_ ≤ S.fanIn*_
      rw [pow_succ',Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t j)
    have bound := fresh_measure_le e M old _ (seedCount S start t j) w A slots (stage_seeds S start deep ht ⟨j,hj⟩)
    rw [roundIncrement,dite_eq_left hj]
    exact bound.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)).trans_eq (by
      rw [before_next]; dsimp only [old]; ring))

/-- The true boundary's site and cable count is dominated by the terminal routing rectangle,
including unused exterior and original-source reservations. -/
theorem physicalRows_le_routing (s : Shape) (cells original live : ℕ) :
    physicalRows s ≤ routingRows s cells original live := by
  unfold physicalRows routingRows CellAddressCircuit.count
  omega

/-- Uniform terminal bounds on reserved slot type, traversed rows, immutable scalar tags
and physical payload bits. The constant precedes the length, team count and bottom geometry. -/
theorem eventually_measures {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ (base : Format) (M : Measure), M.count base ≤ H*(w+1)*physicalRows (boundaryShape S start 0) →
      ∀ cells original live : ℕ, M.count (epoch S start w base T) ≤
        C*routingRows (boundaryShape S start T) cells original live*(logWidth r n)^2 := by
  let C := (S.rounds+2)*stageCoefficient (e := e) H*61
  refine ⟨C,?_⟩
  have τ : 0 ≤ (scale.τ:ℝ) := by exact_mod_cast scale.tau_pos.le
  have τ1 : (scale.τ:ℝ) ≤ 1 := by linarith [scale.tau_small,scale.alpha_small]
  filter_upwards [eventually_offsets S scale,eventually_ge_atTop 1] with n off hn
  intro r hr start T w base M initial cells orig live
  let L := logWidth r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have time : T ≤ L := by exact_mod_cast epoch_le_logWidth τ τ1 hn hr
  have count := attained_measure_le S start w T H base M (off r hr).1 initial
  let R := routingRows (boundaryShape S start T) cells orig live
  have reg := physicalRows_le_routing (boundaryShape S start T) cells orig live
  have levels : T*(S.rounds+1)+1 ≤ (S.rounds+2)*L := by
    nlinarith only [Nat.mul_le_mul_right (S.rounds+1) time,hL]
  have word : w+1 ≤ 61*L := by change 60*L+1 ≤ _; omega
  exact count.trans ((Nat.mul_le_mul (Nat.mul_le_mul levels (Nat.mul_le_mul_left _ word)) reg).trans_eq
    (by dsimp only [C,L]; ring))

/-- The actual final binding rows use nine scalar tags each, with two cable-end slots and a
port slot for each of the terminal public row reservations. -/
theorem final_roster_le (s : Shape) (cells original live w : ℕ) :
    let L := FinalTies.tieSchema (s.edges+4*live) live w
    L.rows.length+tagWords L ≤ 10*routingRows s cells original live := by
  intro L
  have tags : tagWords L = L.rows.length*9 := by
    change ((L.rows.map fun _ => 9).sum) = L.rows.length*9
    simp [Nat.mul_comm]
  rw [tags,show L.rows.length = _ from final_length w (s.edges+4*live) live]
  unfold routingRows CellAddressCircuit.count
  omega

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenTerminalRoster.lean
section

/-! # Terminal packet-source volume of the routed seed and selected history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal Diagonal.ExternalSew TeamScales Filter CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- The row count of the routed seed grid is part of the actual bottom physical rectangle. -/
theorem seed_tiles_le (depth : ℕ) :
    GridHosts.tileCount (Fintype.card (Cube D)) depth ≤ physicalRows (boundaryShape S (depth+1) 0) := by
  have eqn : GridHosts.tileCount (Fintype.card (Cube D)) depth = CoverScale.sites (Cube D) (depth+1) := by
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  rw [eqn]
  exact Nat.le_add_right _ _

/-- Reserved bit pins of the final binding writer, including all zero-width candidates. -/
theorem final_payload_le (shape : Shape) (cells original live w : ℕ) :
    Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤
      9*routingRows shape cells original live*w := by
  have h : (shape.edges+4*live)*2+live ≤ routingRows shape cells original live := by
    unfold routingRows CellAddressCircuit.count; omega
  simp only [FinalTies.Row,Subdivision.Gates.Old,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  exact (Nat.mul_le_mul_right (9*w) h).trans_eq (by ring)

local notation3 "q" => Fintype.card (Cube D)

/-- The genuine bottom frame may reserve up to a fixed number of disabled slots per tile.
The cumulative chronological record source, all its bit pins, and the actual final binding
rows fit the terminal routing rectangle times a quadratic logarithm. The fixed constant is
chosen before the input length, number of teams, public row IDs and hidden verifier. -/
theorem eventually_seed_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
        (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount q depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+
          Fintype.card G.Payload+Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  let seedCap := 9*(2+2*Fintype.card (Direction q))+H
  obtain ⟨C,counts⟩ := eventually_measures S scale seedCap
  refine ⟨3*C+550,?_⟩
  filter_upwards [counts,eventually_ge_atTop 1] with n use hn
  intro r hr start depth T w qe qa order position channels groups copies holes vacant cells original live base G shape L
  let log := logWidth r n
  let R := routingRows shape cells original live
  have pos : 0 < start := Nat.succ_pos _
  have d : depth+1 = start := by change start-1+1 = start; omega
  have tiles : GridHosts.tileCount q depth ≤ physicalRows (boundaryShape S start 0) := d ▸ seed_tiles_le S depth
  have one : 1 ≤ log := by
    rw [show log = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have measured (M : Measure) : M.count G ≤ C*R*log^2 := by
    apply use r hr base M ?_ cells original live
    exact (Seed.bottom_measure_le n r order position channels groups copies holes w H M vacant).trans
      (Nat.mul_le_mul_left _ tiles)
  have row : G.schema.rows.length ≤ C*R*log^2 := measured .rows
  have tag : tagWords G.schema ≤ C*R*log^2 := measured .words
  have payload : Fintype.card G.Payload ≤ C*R*log^2 := measured .payload
  have front : L.rows.length+tagWords L ≤ 10*R*log^2 :=
    (final_roster_le shape cells original live w).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ one))
  have pin := final_payload_le shape cells original live w
  have square : log ≤ log^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right log one
  have last : Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤ 540*R*log^2 := by
    exact pin.trans ((Nat.mul_le_mul_left (9*R) (Nat.mul_le_mul_left 60 square)).trans_eq (by ring))
  rw [show (3*C+550)*R*log^2 = 3*(C*R*log^2)+10*R*log^2+540*R*log^2 by ring]
  omega

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSewnRoster.lean
section

/-! # The actual appended sewing interval rows in the public chronological tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellPacketGeometry.History PackedHistoryCircuit.Normalized.SelectedSchedule Shortening.PublicCapacity
open scoped BigOperators

namespace Sewn

open private tags count from OAI.Computability.BorderVNP.PackedCompilerRows

/-- Each of the two row shapes contributes once at each allocated interval
ordinal, irrespective of which physical owner is active. -/
theorem schema_scalar_volume (n w : ℕ) :
    (schema n w).rows.length + tagWords (schema n w) = 17*n := by
  have fields (xs : List (Fin n)) :
      (((xs.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum) =
        15*xs.length := by
    induction xs with
    | nil => simp
    | cons i tail ih =>
      change 6+ (9+(((tail.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum)) =
        15*(tail.length+1)
      omega
  have h := fields (List.finRange n)
  simp only [List.length_finRange] at h
  have rows : (schema n w).rows.length = 2*n := by
    simp [schema,List.length_flatMap,Nat.mul_comm]
  unfold tagWords
  rw [rows]
  change 2*n+(((List.finRange n).flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum =
    17*n
  omega

end Sewn

namespace ProgramSchemas

open Crossing Cover Epoch DeckGrid PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Both true sparse schemas consumed by the signed and field packet join:
the complete chosen history followed by its sewn endpoint intervals, then
the final absolute binding rows. The constant is uniform in processor count,
degree of padding and every realized public or private input branch. -/
theorem eventually_sewn_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ≃ (Fin (Fintype.card (Cube D)) → Deck (depth+2)))
        (position : (Fin (Fintype.card (Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin (Fintype.card (Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Cube D))) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount (Fintype.card (Cube D)) depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        F.rows.length+tagWords F+L.rows.length+tagWords L ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  obtain ⟨C,accepted⟩ := eventually_seed_roster S scale H
  refine ⟨C+17,?_⟩
  filter_upwards [accepted,eventually_ge_atTop 1] with n fit hn
  intro r hr start depth T w qe qa order position channels groups copies holes h cells original live base G shape F L
  let R := routingRows shape cells original live
  have prior := fit r hr order position channels groups copies holes h cells original live
  change G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+_+_ ≤ C*R*(logWidth r n)^2 at prior
  have slots : 2*shape.edges+6*live ≤ R := by unfold R routingRows CellAddressCircuit.count; omega
  have sew := Sewn.schema_scalar_volume (2*shape.edges+6*live) w
  have pow : 1≤(logWidth r n)^2 := Nat.succ_le_of_lt (pow_pos (GeometryAdviceRate.indexWidths hr hn).1 _)
  have newCap := Nat.mul_le_mul_left 17 (slots.trans (Nat.le_mul_of_pos_right R pow))
  dsimp only [F]
  rw [Schema.append_length,Schema.append_words]
  change _ ≤ (C+17)*R*(logWidth r n)^2
  have bound : (C+17)*R*(logWidth r n)^2 = C*R*(logWidth r n)^2+17*(R*(logWidth r n)^2) := by ring
  rw [bound]
  omega

end ProgramSchemas
end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenNamedOutput.lean
section

/-! # Full tape readback on the actual named inner histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
variable (seeds : ∀ i : Fin b, ProgramSchemas.Seeds src last high i → ℕ) (number : e.Entry → ℕ)
    (bound : ℕ → ℕ) (widths : (PortTable.mk np leaf header).Widths bits w)
    (positive : ∀ i : Fin b, 0 < bound i.val)
    (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
    (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
    (hookRoom : ∀ i : Fin b, HookTape.sourceRoom e (0,false)
      (loadMultiplier e*(src.pattern i).record*k*bound i.val)
      ((measured_population_cap (I := Cube D) (B := (src.pattern i).bins.Bin) e H).choose*
        ((src.pattern i).record*k*bound i.val)) < 2^w)
local notation3 (prettyPrint := false) "at₀" => NamedState.Admissible (src.NamedGood last high V E w cap keep) 0
local notation3 (prettyPrint := false) "frames" => steps r base header leaf rect edgeRect fits hm

include widths positive growth word hookRoom in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
/-- Executing the fixed flat inner circuit on the genuine histogram returns
the complete geometry, widths and frozen chronology of the original replay. -/
theorem flat_read (flat : Fin (k^b) → at₀) (prior : ∀ i, Site.Programs (flat i).val.placed.pack.layout)
    (x : Fin (k^b) × (pins 0) → Bool)
    (start : ∀ i, Read header leaf bound 0 (fmt 0) (flat i) (prior i) (fun z => x (i,z)))
    (q : r.program.Hist flat) :
    let codec := r.program.codec r.fits
    let nested := nestedPrivatePrograms (fun z : at₀ => z.val.placed.pack) b flat prior
    let state := (flatChoice r.program.system flat).term q
    let replay := r.program.replayPrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number
      b le_rfl (leavesEquiv k _ b flat) nested q
    Read header leaf bound b (fmt b) state replay
      (fun z => (flatEpoch frames).eval (Sum.elim x (flatWord codec flat q)) (.inl z)) := by
  let read j := Read (path := src) (keep := keep) (last := last) (high := high) (cap := cap)
    (V := V) (E := E) (w := w) (Extra := Extra) header leaf bound j (fmt j)
  apply r.program.private_flat_output r.saveNames (r.privateSiteRows leaf seeds) number
    (r.program.codec r.fits) frames read _ flat prior x start q
  intro i c q prior y previous
  apply steps_read_of_node r base header leaf rect edgeRect fits hm seeds number bound i c q prior y
  exact node_read r i (fmt i.val) header leaf rect edgeRect fits hm c q prior y seeds number bound previous
    widths positive growth word (hookRoom i)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenCompiledInner.lean
section

/-! # Complete readback on the physical selected inner tree -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter SourcePath.NamedRun InheritedBank VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (B : ℕ)

local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 (prettyPrint := false) "port" => privatePorts S leaf t
local notation3 (prettyPrint := false) "p" => header.outer S start t
local notation3 (prettyPrint := false) "rows" => C.privateSiteRows leaf seeds t ht
local notation3 (prettyPrint := false) "fit" => wr.initial t ht
local notation3 (prettyPrint := false) "pre" => C.tapePre base t ht (prepHeader t header) fit
local notation3 (prettyPrint := false) "flat" => ((A).epoch.run c).flat
local notation3 (prettyPrint := false) "pr" => (A).epoch.installedPrivatePrograms rows c old

variable (hm : 0 < m) (number : e.Entry → ℕ)
local notation3 (prettyPrint := false) "initialFmt" => ProgramSchemas.installed S start w t (ProgramSchemas.epoch S start w base t)
local notation3 (prettyPrint := false) "fmt(" n "," j ")" => ProgramSchemas.inner S.source S.last (S.high (offset S start t))
  S.fanIn (fun a => (before S start t a).edges) n w initialFmt j
local notation3 (prettyPrint := false) "geo" j => S.source.StatePins S.last (S.high (offset S start t))
  (fun a => (before S start t a).sites) (fun a => (before S start t a).edges) w j
local notation3 (prettyPrint := false) "pins(" n "," j ")" => (fmt(n,j)).Output (geo j) (before S start t j).sites w w
local notation3 (prettyPrint := false) "native" => NativeTape.steps (A).program initialFmt p port
  (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm
local notation3 (prettyPrint := false) "selected" => C.stageSteps base header leaf wr hm t ht

/-- Subdivision and every combining node of the selected epoch read the
actual attained flat histogram. Its root programs, width words and marked
tape are all indexed by the native saved row names. -/
theorem stage_root_read
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (previous : ∀ i, (ProgramSchemas.epoch S start w base t).schema.Image (fun z => x (i,.inr z))
      ((c i).val.rows.site.trans Fin.valEmbedding) (fun v => (old i v).program))
    (portOK : ∀ i, (p).Reads (c i).val.pack.layout (c i).val.rows.site port)
    (small : (PortTable.mk _ leaf header).Widths bits w)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B) (hB : 0 < B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w)
    (word : ∀ i : Fin S.rounds, 2*widthBudget S B (i.val+1) < 2^w)
    (hookRoom : ∀ i : Fin S.rounds, HookTape.sourceRoom e (0,false)
      (loadMultiplier e*(S.source.pattern i).record*S.fanIn*widthBudget S B i.val)
      ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
        ((S.source.pattern i).record*S.fanIn*widthBudget S B i.val)) < 2^w)
    (q : (A).epoch.F.Hist flat) :
    let guess := ((A).epoch.run c).word (A).epoch.room q
    let root := fun j => (flatEpoch selected).eval (Sum.elim ((pre).eval x) guess) (.inl j)
    NativeTape.Read p port (widthBudget S B) S.rounds (ProgramSchemas.stage S start w base t S.rounds)
      (((A).returned c).run.root q) ((A).rootPrivate rows c old number q) root := by
  intro guess root
  let cap₀ := portCapacity S (CoverScale.sites (Cube D) start) t
  let cap₁ := portSlots S start t 0
  have eqn : cap₀ = cap₁ := input_port_count t
  let schema := fun n => fmt(n,S.rounds)
  let F := fmt(cap₀,S.rounds)
  let G := fmt(cap₁,S.rounds)
  have same : F = G := congrArg schema eqn
  let back := cast (congrArg (fun X : Format => X.Output (geo S.rounds) (before S start t S.rounds).sites w w) same)
  have rootWire (j : pins(cap₀,S.rounds)) :
      root (back j) = (flatEpoch native).eval (Sum.elim ((pre).eval x) guess) (.inl j) :=
    resizeSteps_flat_read eqn (fun n j => pins(n,j)) (Count S start t (fun _ => w)) native
      (fun i z => (pre).eval x (i,z)) guess (.inl j)
  have atLeaf := C.tapePre_leafRead base t ht header leaf wr seeds c old x B child previous portOK small childCap leafFit one
  have read := NativeTape.flat_read (A).program initialFmt p port (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht)
    (wr.successor t ht) hm (seeds t) number (widthBudget S B) (header.outer_widths leaf S start small t)
    (fun i => widthBudget_pos S hB i.val) (widthBudget_step S B) word hookRoom flat pr ((pre).eval x) atLeaf q
  apply NativeTape.Read.of_reindex p port (widthBudget S B) S.rounds (((A).returned c).run.root q)
    ((A).rootPrivate rows c old number q) same root
  change NativeTape.Read p port (widthBudget S B) S.rounds F (((A).returned c).run.root q)
    ((A).rootPrivate rows c old number q) (fun z => root (back z))
  simp_rw [rootWire]
  exact read

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenCompiledHistory.lean
section

/-! # Reading the selected outer history's complete executable site programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.PhysicalEpochs FrozenTape EnrichedOuter
open InheritedBank VPVNP.VerifierNetwork
open private transferChoice from OAI.Computability.BorderVNP.PackedFinalTieTerminal
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation3 "admitted" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
    (shape := boundaryShape S start) (w := w) budget)

/-- The complete state read at one attained physical boundary. Its saved width columns and
immutable rows describe the same executable program at the same physical site. -/
structure TapeReads (base : Format) {t : ℕ} (a : admitted t) (p : Site.Programs a.val.pack.layout)
    (y : ProgramSchemas.outerPins S start w base t → Bool) : Prop where
  widths : Boundary.WidthReads a.val p (y ∘ Sum.inl)
  tape : (ProgramSchemas.epoch S start w base t).schema.Image (y ∘ Sum.inr)
    (a.val.rows.site.trans Fin.valEmbedding) (fun v => (p v).program)

variable (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 "outer" => ProgramSchemas.outerPins S start w base

variable (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
    (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (y : ProgramSchemas.stagePins S start w base t S.rounds → Bool)

/-- The minimizing post-frame returns the selected root's exact private program and numeric
owner keys through its port flattening and its boundary rectangle. -/
theorem tapePost_reads (rows : (A).epoch.F.SiteRows) (number : e.Entry → ℕ)
    (q : (A).epoch.F.Hist ((A).epoch.run c).flat)
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (root : (A).RootWidthReads rows number c old q (y ∘ Sum.inl))
    (image : (ProgramSchemas.stage S start w base t S.rounds).schema.Image (y ∘ Sum.inr)
      ((((A).returned c).run.root q).val.names.sites.trans Fin.valEmbedding) (fun v => ((A).rootPrivate rows c old number q v).program)) :
    TapeReads base ((A).epoch.term c q) ((A).epoch.privatePrograms rows c old number q)
      ((C.tapePost base t ht).eval (Sum.elim x y)) := by
  let previous := fun z : Fin (fan S) × Boundary.OuterWidthPins S start (boundaryShape S start) w t => x (z.1,.inl z.2)
  have hw : (C.tapePost base t ht).eval (Sum.elim x y) ∘ Sum.inl =
      (A).widthPost.eval (Sum.elim previous (y ∘ Sum.inl)) := funext (ProgramSchemas.forwardRoot_post _ x y)
  constructor
  · rw [hw]
    constructor
    · funext j
      have oldWords : (fun z : Fin (fan S) × Boundary.Pins S start (boundaryShape S start) w t =>
          previous (z.1,.inl z.2)) = childWords c := funext fun z => congrFun (child z.1).geometry z.2
      change (A).widthPost.eval (Sum.elim previous (y ∘ Sum.inl)) (.inl j) =
        (A).post.eval (Sum.elim (childWords c) (((A).returned c).run.root q).val.words) j
      rw [(A).widthPost_geo,oldWords,root.geometry]
    · exact fun b => (A).widthPost_covers rows c old number q previous (y ∘ Sum.inl) b (root.covers b)
  · have tape : (C.tapePost base t ht).eval (Sum.elim x y) ∘ Sum.inr = y ∘ Sum.inr :=
      funext (ProgramSchemas.forwardRoot_tape _ x y)
    rw [tape]
    change (ProgramSchemas.stage S start w base t S.rounds).schema.Image (y ∘ Sum.inr)
      ((((A).returned c).rows q).site.trans Fin.valEmbedding) (fun v => ((A).rootPrivate rows c old number q v).program)
    rw [((A).returned c).rows_eq q]
    exact image

variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (B : ℕ)
local notation3 (prettyPrint := false) "inv" => WidthInvariant (S := S) (bits := bits) (budget := budget)
  (start := start) (w := w) header leaf B
local notation3 (prettyPrint := false) "steps" => C.tapeSteps base header leaf wr hm
local notation3 (prettyPrint := false) "names" => C.privateSiteRows leaf seeds

variable {σ : Type} [Fintype σ] (f : Frame σ (ProgramSchemas.outerPins S start w base 0)) (input : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (initial : Site.Programs seed.val.pack.layout)
    (small : (PortTable.mk _ leaf header).Widths bits w) (room : 2*(S.publicProgramFactor^T*B) < 2^w)
    (hook : HookRoom S T w B) (basePorts : header.Reads seed.val.pack.layout seed.val.rows.site leaf)
    (baseCap : SiteCap seed.val.route initial.bankFields true B) (startRead : TapeReads base seed initial (f.eval input))

include small room hook basePorts baseCap startRead in
/-- Every native history reads its full executable program at the physical owner row,
including the returned geometry, both width columns and the ordered frozen records. -/
theorem tape_pack_read (n : ℕ) (hn : n≤T) (q : (packHistory seed C.machine.epoch n).Index) :
    TapeReads base ((packHistory seed C.machine.epoch n).term q)
      (C.machine.historyPrivatePrograms names number seed initial n hn q)
      (output steps n hn (repeatLeaf (fan S) f n) input (C.machine.packBits seed n hn q)) := by
  let read t (a : admitted t) (pr : Site.Programs a.val.pack.layout) (z : outer t → Bool) :=
    inv t a pr ∧ TapeReads base a pr z
  have bottom : read 0 seed initial (f.eval input) :=
    ⟨⟨basePorts,by simpa only [pow_zero,one_mul] using baseCap⟩,startRead⟩
  apply (C.machine.private_pack_output seed steps names number read f input initial bottom ?_ n hn q).2
  intro t ht c programs y child
  let E := C.machine t ht
  let x := fun z : Fin (fan S) × outer t => y z.1 z.2
  let test (a : admitted (t+1)) (pr : Site.Programs a.val.pack.layout)
      (g : Machine.Guess S start (fun _ _ => w) t → Bool) :=
    read (t+1) a pr (fun j => (steps t ht).eval (Sum.elim x g) (.inl j))
  have localRead (j : E.F.Hist (E.run c).flat) :
      test (E.term c j) (E.privatePrograms (names t ht) c programs number j) ((E.run c).word E.room j) := by
    let epochCompilation := C.atLevel t ht
    let mass := S.publicProgramFactor^t*B
    let bound := widthBudget S mass
    have caps (i) : SiteCap (c i).val.route (programs i).bankFields true mass := (child i).1.2
    have hmass : 0 < mass := (Nat.add_pos_left (by decide : 0<1) _).trans_le
      (caps ⟨0,pow_pos S.positiveFanIn _⟩ 1)
    have fits (i) (hi : i≤S.rounds) : 2*bound i < 2^w :=
      (Nat.mul_le_mul_left 2 (widthBudget_horizon S B ht hi)).trans_lt room
    have first := fits 0 (Nat.zero_le _)
    have one : 1 < 2^w := by
      have positive : 0<bound 0 := widthBudget_pos S hmass 0
      omega
    have leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
        Fin (hopCount S.budget S.radius)))*mass < 2^w := by
      simp only [bound,widthBudget,pow_zero,one_mul] at first
      omega
    have root := C.stage_root_read base t ht header leaf wr seeds c programs x mass hm number
      (fun i => (child i).2.widths) (fun i => (child i).2.tape) (fun i => (child i).1.1) small caps hmass
      leafFit one (fun i => fits _ i.isLt) (hook t ht) j
    let pre := C.tapePre base t ht (prepHeader t header) (wr.initial t ht)
    let nodes := C.stageSteps base header leaf wr hm t ht
    let guess := (E.run c).word E.room j
    let rootBits := fun z => (flatEpoch nodes).eval (Sum.elim (pre.eval x) guess) (.inl z)
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact epochCompilation.widthReturn_ports c j _ _ root.widths.ports
    · have next := E.privatePrograms_bankCap (names t ht) number c programs true mass caps j
      simpa only [mass,pow_succ',Nat.mul_assoc] using next
    · change TapeReads base (E.term c j) (E.privatePrograms (names t ht) c programs number j)
        (fun z => (wrappedEpoch pre nodes (C.tapePost base t ht)).eval (Sum.elim x guess) (.inl z))
      rw [wrappedEpoch_state]
      exact C.tapePost_reads base t ht c programs x rootBits (names t ht) number j
        (fun i => (child i).2.widths) ⟨root.widths.geometry,root.widths.widths⟩ root.tape
  have eqn : C.machine.epoch t c = E.choice c := dite_eq_left ht
  exact transferChoice (fun a : admitted (t+1) => Site.Programs a.val.pack.layout) test eqn
    (E.privatePrograms (names t ht) c programs number) ((E.run c).word E.room) localRead

include small room hook basePorts baseCap startRead in
/-- The flattened terminal directory on the actual chosen outer histogram reads the
complete private program of each terminal site and the zero widths of vacant rows. -/
theorem terminal_tape_read (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output steps T le_rfl (repeatLeaf (fan S) f T) input (C.machine.packBits seed T le_rfl q)
    let p := C.machine.terminalPrivatePrograms names number seed initial q
    (y ∘ Sum.inl) ∘ Sum.inl = a.words ∧
      (∀ b, Covers a.rows.flatten.site (fun v => if b then (p v).program.size else (p v).program.work)
        (assignedColumn b) (y ∘ Sum.inl)) ∧
      (ProgramSchemas.epoch S start w base T).schema.Image (y ∘ Sum.inr) (a.rows.flatten.site.trans Fin.valEmbedding)
        (fun v => (p v).program) := by
  have h := C.tape_pack_read base header leaf wr hm seeds number B f input seed initial small room hook
    basePorts baseCap startRead T le_rfl q
  exact ⟨h.widths.geometry,h.widths.covers,h.tape⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSeedRead.lean
section

/-! # Exact signed terminal readback from the augmented public seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds

/-- Every real choice of the nested processor history returns the terminal
geometry and both site widths, and every saved site has its exact ordered
immutable records in the same numbered terminal packet. -/
theorem frozen_terminal_read (room : 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory seed₀ (compiled).machine.epoch T).Index) :
    let a := ((packHistory seed₀ (compiled).machine.epoch T).term q).val
    let y := output steps T le_rfl (repeatLeaf (fan S) source T) x ((compiled).machine.packBits seed₀ T le_rfl q)
    let p := (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
    (y ∘ Sum.inl) ∘ Sum.inl = a.words ∧
      (∀ b, Covers a.rows.flatten.site (fun v => if b then (p v).program.size else (p v).program.work)
        (assignedColumn b) (y ∘ Sum.inl)) ∧
      (ProgramSchemas.epoch S (d+1) w fmt T).schema.Image (y ∘ Sum.inr)
        (a.rows.flatten.site.trans Fin.valEmbedding) (fun v => (p v).program) := by
  have widths := plan.frozenLeaf_ports G order position table x
  have b := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have pos : 0 < S.publicProgramFactor^T := Nat.pow_pos (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; positivity)
  have small := (Nat.le_mul_of_pos_left mass pos).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have read := (plan.frozenStart_reads G order position σ (small.trans_lt room) W tag sites edges ports table x).2
  exact (compiled).terminal_tape_read fmt header key wr hm seeds number mass source x seed₀ old₀ widths.1 room hook
    widths.2 b ⟨read.1,read.2⟩ q

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
